module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Fourier Analysis on
   $\mathbb{T}^m\times\mathbb{R}^n$ and Applications to Global Hypoellipticity",
   arXiv:2306.15578, https://arxiv.org/abs/2306.15578. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Papers.arxiv_2306_15578.MixedSchwartzProps

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Calculus.CoordinateDeriv

/-!
# Continuous Operators and Polynomial-Growth Multipliers on $\mathbb{T}^m \times \mathbb{R}^n$

This module develops continuous linear operators on the mixed torus–Euclidean Schwartz space
$\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$ (`TorusEuclidSchwartz m n`), weak-* sequential
completeness of the dual space $\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$
(`TorusEuclidDistrib m n`), and the algebra of smooth multipliers of uniform polynomial growth:

1. **Weak-* sequential completeness of $\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$**:
   `TorusEuclidSchwartz.baireSpace`, `TorusEuclidSchwartz.barrelledSpace`, the Banach–Steinhaus
   limit theorem `existsUnique_tendstoDistribWeakStar_of_cauchySeq`, and the series summability
   corollary `existsUnique_distrib_of_summable`.
2. **Continuous partial derivative operators**:
   `pderivTCLM`, `pderivXCLM`, `partialDerivTorusEuclidCLM`, and commutation and composition laws.
3. **Smooth multipliers of uniform polynomial growth**:
   `IsUniformTempGrowthSmooth`, algebra closure (`const`, `add`, `neg`, `mul`, `pderivT`,
   `pderivX`, `partialDerivTorusEuclid`), and the continuous multiplication map `mulTempGrowthCLM`.

Integration by parts, canonical multipliers (`phaseMultiplierCLE`, `expTorusMultiplierCLE`), and
smooth zero-mean torus primitives on $\mathbb{T}^1$ are developed in
`Papers.«arxiv-2306.15578».TorusPrimitives`.

## Main declarations

* `Papers.«arxiv-2306.15578».TendstoDistribWeakStar`,
  `Papers.«arxiv-2306.15578».existsUnique_tendstoDistribWeakStar_of_cauchySeq`,
  `Papers.«arxiv-2306.15578».existsUnique_distrib_of_summable`
* `Papers.«arxiv-2306.15578».pderivTCLM`, `Papers.«arxiv-2306.15578».pderivXCLM`,
  `Papers.«arxiv-2306.15578».partialDerivTorusEuclidCLM`
* `Papers.«arxiv-2306.15578».IsUniformTempGrowthSmooth`,
  `Papers.«arxiv-2306.15578».mulTempGrowthCLM`

## Source correspondence

* Section 2, lines 301–318 of `main_atual.tex`:
  Banach–Steinhaus weak-* sequential completeness of
  $\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$
  (`existsUnique_tendstoDistribWeakStar_of_cauchySeq`), and partial-sum series convergence
  (`existsUnique_distrib_of_summable`).
* Section 2, lines 390–395:
  smooth multipliers of uniform polynomial growth (`IsUniformTempGrowthSmooth`, `mulTempGrowthCLM`)
  and coordinate partial derivative operators (`pderivTCLM`, `pderivXCLM`,
  `partialDerivTorusEuclidCLM`).
-/

public section

namespace Papers.arxiv_2306_15578

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ContDiff ENNReal Manifold NNReal Real
open scoped Papers.arxiv_2306_15578

/-! ### Section 1: Weak-* sequential completeness of `TorusEuclidDistrib m n` -/

/-- Pointwise (weak-*) convergence of a sequence of tempered distributions in
$\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$. -/
@[expose] def TendstoDistribWeakStar {m n : ℕ} (u : ℕ → TorusEuclidDistrib m n)
    (u₀ : TorusEuclidDistrib m n) : Prop :=
  ∀ θ : TorusEuclidSchwartz m n, Tendsto (fun j ↦ u j θ) atTop (𝓝 (u₀ θ))

theorem tendstoDistribWeakStar_def {m n : ℕ} (u : ℕ → TorusEuclidDistrib m n)
    (u₀ : TorusEuclidDistrib m n) :
    TendstoDistribWeakStar u u₀ ↔
      ∀ θ : TorusEuclidSchwartz m n, Tendsto (fun j ↦ u j θ) atTop (𝓝 (u₀ θ)) :=
  Iff.rfl

@[simp, grind =]
theorem tendstoDistribWeakStar_iff {m n : ℕ} {u : ℕ → TorusEuclidDistrib m n}
    {u₀ : TorusEuclidDistrib m n} :
    TendstoDistribWeakStar u u₀ ↔
      ∀ θ : TorusEuclidSchwartz m n, Tendsto (fun j ↦ u j θ) atTop (𝓝 (u₀ θ)) :=
  Iff.rfl

instance instBaireSpaceTorusEuclidSchwartz {m n : ℕ} :
    BaireSpace (TorusEuclidSchwartz m n) :=
  TorusEuclidSchwartz.isFrechetSpace.baireSpace

instance instBarrelledSpaceTorusEuclidSchwartz {m n : ℕ} :
    BarrelledSpace ℂ (TorusEuclidSchwartz m n) :=
  TorusEuclidSchwartz.isFrechetSpace.barrelledSpace

/-- `TorusEuclidSchwartz m n` is a Baire space. -/
theorem TorusEuclidSchwartz.baireSpace (m n : ℕ) : BaireSpace (TorusEuclidSchwartz m n) :=
  inferInstance

/-- `TorusEuclidSchwartz m n` is a complex barrelled space. -/
theorem TorusEuclidSchwartz.barrelledSpace (m n : ℕ) :
    BarrelledSpace ℂ (TorusEuclidSchwartz m n) :=
  inferInstance

/-- **Weak-* sequential completeness of $\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$**:
every sequence $(u_j)$ in `TorusEuclidDistrib m n` that is pointwise Cauchy converges pointwise
to a unique `u₀ : TorusEuclidDistrib m n`. -/
theorem existsUnique_tendstoDistribWeakStar_of_cauchySeq {m n : ℕ}
    (u : ℕ → TorusEuclidDistrib m n)
    (hu : ∀ θ : TorusEuclidSchwartz m n, CauchySeq (fun j ↦ u j θ)) :
    ∃! u₀ : TorusEuclidDistrib m n, TendstoDistribWeakStar u u₀ := by
  choose lim_val hlim_val using fun θ ↦ cauchySeq_tendsto_of_complete (hu θ)
  let u₀ : TorusEuclidDistrib m n :=
    continuousLinearMapOfTendsto (l := atTop) u (f := lim_val)
      (tendsto_pi_nhds.mpr hlim_val)
  refine ⟨u₀, hlim_val, fun u₁ hu₁ ↦ ?_⟩
  ext θ
  exact tendsto_nhds_unique (hu₁ θ) (hlim_val θ)

/-- Integer frequency box `[-j, j]^m` in `Fin m → ℤ`. -/
@[expose] def cubeFinset (m j : ℕ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(j : ℤ)) (j : ℤ)

@[simp, grind =]
theorem mem_cubeFinset {m j : ℕ} {k : Fin m → ℤ} :
    k ∈ cubeFinset m j ↔ ∀ i : Fin m, |k i| ≤ (j : ℤ) := by
  simp [cubeFinset, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

/-- **Series completeness in $\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$**:
if a family $v : (\mathrm{Fin}\,m \to \mathbb{Z}) \to \mathcal{S}'(\mathbb{T}^m \times
\mathbb{R}^n)$ is pointwise summable (in fact absolutely summable in norm for every test function),
then its cube partial sums converge weak-* to a unique distribution `u₀`, which satisfies
`HasSum (fun k ↦ v k θ) (u₀ θ)` for every test function `θ`. -/
theorem existsUnique_distrib_of_summable {m n : ℕ}
    (v : (Fin m → ℤ) → TorusEuclidDistrib m n)
    (hv : ∀ θ : TorusEuclidSchwartz m n, Summable (fun k ↦ ‖v k θ‖)) :
    ∃! u₀ : TorusEuclidDistrib m n,
      TendstoDistribWeakStar (fun j ↦ ∑ k ∈ cubeFinset m j, v k) u₀ ∧
      ∀ θ : TorusEuclidSchwartz m n, HasSum (fun k ↦ v k θ) (u₀ θ) := by
  have hsum : ∀ θ : TorusEuclidSchwartz m n, Summable (fun k ↦ v k θ) := fun θ ↦
    (hv θ).of_norm
  have htend_cube : ∀ θ : TorusEuclidSchwartz m n,
      Tendsto (fun j ↦ (∑ k ∈ cubeFinset m j, v k) θ) atTop (𝓝 (∑' k, v k θ)) := by
    intro θ
    have hval : (fun j ↦ (∑ k ∈ cubeFinset m j, v k) θ) =
        fun j ↦ ∑ k ∈ cubeFinset m j, v k θ := by
      funext j; simp only [FunLike.coe_sum, Finset.sum_apply]
    rw [hval]
    have hcof : Tendsto (cubeFinset m) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro s
      have hex : ∃ N : ℕ, ∀ k ∈ s, ∀ i : Fin m, |k i| ≤ (N : ℤ) := by
        let g : (Fin m → ℤ) → ℕ := fun k ↦ Finset.univ.sup fun i ↦ (k i).natAbs
        refine ⟨s.sup g, fun k hk i ↦ ?_⟩
        have h1 : (k i).natAbs ≤ g k :=
          Finset.le_sup (f := fun i' : Fin m ↦ (k i').natAbs) (Finset.mem_univ i)
        have h2 : g k ≤ s.sup g := Finset.le_sup (f := g) hk
        have hle : ((k i).natAbs : ℤ) ≤ ((s.sup g : ℕ) : ℤ) := Int.ofNat_le.mpr (h1.trans h2)
        simpa [Int.natCast_natAbs] using hle
      obtain ⟨N, hN⟩ := hex
      refine ⟨N, fun j hj k hk ↦ ?_⟩
      rw [mem_cubeFinset]
      intro i
      exact (hN k hk i).trans (Int.ofNat_le.mpr hj)
    exact (hsum θ).hasSum.comp hcof
  have hcauchy : ∀ θ : TorusEuclidSchwartz m n,
      CauchySeq (fun j ↦ (∑ k ∈ cubeFinset m j, v k) θ) :=
    fun θ ↦ (htend_cube θ).cauchySeq
  obtain ⟨u₀, hu₀, huniq⟩ :=
    existsUnique_tendstoDistribWeakStar_of_cauchySeq (fun j ↦ ∑ k ∈ cubeFinset m j, v k) hcauchy
  refine ⟨u₀, ⟨hu₀, fun θ ↦ ?_⟩, fun u₁ hu₁ ↦ huniq u₁ hu₁.1⟩
  have heq : u₀ θ = ∑' k, v k θ := tendsto_nhds_unique (hu₀ θ) (htend_cube θ)
  rw [heq]
  exact (hsum θ).hasSum

/-! ### Section 2: Continuous Partial Derivative Operators on `TorusEuclidSchwartz m n` -/

private lemma pderivT_add_apply {m n : ℕ} {f g : Torus m × Euclid n → ℂ}
    (hf : IsSmoothTorusEuclid f) (hg : IsSmoothTorusEuclid g) (i : Fin m)
    (p : Torus m × Euclid n) :
    pderivT i (f + g) p = pderivT i f p + pderivT i g p := by
  rcases p with ⟨t, x⟩
  obtain ⟨τ, rfl⟩ := surjective_torusMk t
  have hf1 := liftTorusEuclid_pderivT_eq_fderiv hf i (τ, x)
  have hg1 := liftTorusEuclid_pderivT_eq_fderiv hg i (τ, x)
  have hfg1 := liftTorusEuclid_pderivT_eq_fderiv (hf.add hg) i (τ, x)
  rw [liftTorusEuclid_apply] at hf1 hg1 hfg1
  have hrew : liftTorusEuclid (f + g) = liftTorusEuclid f + liftTorusEuclid g := rfl
  rw [hfg1, hrew, fderiv_add ((hf.differentiable (by simp)) _) ((hg.differentiable (by simp)) _),
    add_apply, ← hf1, ← hg1]

private lemma pderivT_smul_apply {m n : ℕ} {f : Torus m × Euclid n → ℂ}
    (hf : IsSmoothTorusEuclid f) (c : ℂ) (i : Fin m) (p : Torus m × Euclid n) :
    pderivT i (c • f) p = c * pderivT i f p := by
  rcases p with ⟨t, x⟩
  obtain ⟨τ, rfl⟩ := surjective_torusMk t
  have hf1 := liftTorusEuclid_pderivT_eq_fderiv hf i (τ, x)
  have hcf1 := liftTorusEuclid_pderivT_eq_fderiv (hf.smul c) i (τ, x)
  rw [liftTorusEuclid_apply] at hf1 hcf1
  have hrew : liftTorusEuclid (c • f) = c • liftTorusEuclid f := rfl
  rw [hcf1, hrew, fderiv_const_smul ((hf.differentiable (by simp)) _),
    smul_apply, smul_eq_mul, ← hf1]

private lemma pderivX_add_apply {m n : ℕ} {f g : Torus m × Euclid n → ℂ}
    (hf : IsSmoothTorusEuclid f) (hg : IsSmoothTorusEuclid g) (j : Fin n)
    (p : Torus m × Euclid n) :
    pderivX j (f + g) p = pderivX j f p + pderivX j g p := by
  rcases p with ⟨t, x⟩
  obtain ⟨τ, rfl⟩ := surjective_torusMk t
  have hf1 := liftTorusEuclid_pderivX_eq_fderiv hf j (τ, x)
  have hg1 := liftTorusEuclid_pderivX_eq_fderiv hg j (τ, x)
  have hfg1 := liftTorusEuclid_pderivX_eq_fderiv (hf.add hg) j (τ, x)
  rw [liftTorusEuclid_apply] at hf1 hg1 hfg1
  have hrew : liftTorusEuclid (f + g) = liftTorusEuclid f + liftTorusEuclid g := rfl
  rw [hfg1, hrew, fderiv_add ((hf.differentiable (by simp)) _) ((hg.differentiable (by simp)) _),
    add_apply, ← hf1, ← hg1]

private lemma pderivX_smul_apply {m n : ℕ} {f : Torus m × Euclid n → ℂ}
    (hf : IsSmoothTorusEuclid f) (c : ℂ) (j : Fin n) (p : Torus m × Euclid n) :
    pderivX j (c • f) p = c * pderivX j f p := by
  rcases p with ⟨t, x⟩
  obtain ⟨τ, rfl⟩ := surjective_torusMk t
  have hf1 := liftTorusEuclid_pderivX_eq_fderiv hf j (τ, x)
  have hcf1 := liftTorusEuclid_pderivX_eq_fderiv (hf.smul c) j (τ, x)
  rw [liftTorusEuclid_apply] at hf1 hcf1
  have hrew : liftTorusEuclid (c • f) = c • liftTorusEuclid f := rfl
  rw [hcf1, hrew, fderiv_const_smul ((hf.differentiable (by simp)) _),
    smul_apply, smul_eq_mul, ← hf1]

theorem pderivT_eq_partialDerivTorusEuclid {m n : ℕ} {g : Torus m × Euclid n → ℂ}
    (hg : IsSmoothTorusEuclid g) (i : Fin m) :
    pderivT i g = partialDerivTorusEuclid (Pi.single i 1) 0 g := by
  ext ⟨t, x⟩
  obtain ⟨τ, rfl⟩ := surjective_torusMk t
  have h1 := liftTorusEuclid_pderivT_eq_fderiv hg i (τ, x)
  have h2 := congr_fun (liftTorusEuclid_partialDerivTorusEuclid hg (Pi.single i 1) 0) (τ, x)
  rw [liftTorusEuclid_apply] at h1 h2
  have hdir : coverDirList (m := m) (n := n) (Pi.single i 1) 0 = [torusCoverBasis i] := by
    have hperm : (coverDirList (m := m) (n := n) (Pi.single i 1) 0).Perm [torusCoverBasis i] := by
      refine List.perm_iff_count.mpr fun w ↦ ?_
      rw [coverDirList_count]
      have h0 : ∑ j : Fin n,
          (if euclidCoverBasis (m := m) j = w then (0 : Fin n → ℕ) j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp only [Pi.zero_apply]; split_ifs <;> rfl
      rw [h0, add_zero]
      have hsum : ∑ i' : Fin m,
          (if torusCoverBasis (n := n) i' = w then (Pi.single i 1 : Fin m → ℕ) i' else 0) =
          if torusCoverBasis (n := n) i = w then 1 else 0 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hi'; simp [Pi.single_eq_of_ne hi']
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hsum, List.count_cons, List.count_nil, zero_add]
      by_cases hw : torusCoverBasis (n := n) i = w
      · simp [hw]
      · simp [hw, beq_iff_eq]
    exact hperm.eq_singleton
  rw [hdir, TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_nil] at h2
  exact h1.trans h2.symm

theorem pderivX_eq_partialDerivTorusEuclid {m n : ℕ} {g : Torus m × Euclid n → ℂ}
    (hg : IsSmoothTorusEuclid g) (j : Fin n) :
    pderivX j g = partialDerivTorusEuclid 0 (Pi.single j 1) g := by
  ext ⟨t, x⟩
  obtain ⟨τ, rfl⟩ := surjective_torusMk t
  have h1 := liftTorusEuclid_pderivX_eq_fderiv hg j (τ, x)
  have h2 := congr_fun (liftTorusEuclid_partialDerivTorusEuclid hg 0 (Pi.single j 1)) (τ, x)
  rw [liftTorusEuclid_apply] at h1 h2
  have hdir : coverDirList (m := m) (n := n) 0 (Pi.single j 1) = [euclidCoverBasis j] := by
    have hperm :
        (coverDirList (m := m) (n := n) 0 (Pi.single j 1)).Perm [euclidCoverBasis j] := by
      refine List.perm_iff_count.mpr fun w ↦ ?_
      rw [coverDirList_count_zero_left]
      have hsum : ∑ j' : Fin n,
          (if euclidCoverBasis (m := m) j' = w then (Pi.single j 1 : Fin n → ℕ) j' else 0) =
          if euclidCoverBasis (m := m) j = w then 1 else 0 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      rw [hsum, List.count_cons, List.count_nil, zero_add]
      by_cases hw : euclidCoverBasis (m := m) j = w
      · simp [hw]
      · simp [hw, beq_iff_eq]
    exact hperm.eq_singleton
  rw [hdir, TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_nil] at h2
  exact h1.trans h2.symm

theorem multiIndexLen_single {k : ℕ} (i : Fin k) (c : ℕ) :
    multiIndexLen (Pi.single i c) = c := by
  rw [multiIndexLen_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact (h (Finset.mem_univ i)).elim

/-- Iterated partial differentiation operator $\partial_t^\alpha \partial_x^\beta$ as a
continuous $\mathbb{C}$-linear map on $\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$. -/
@[expose] def partialDerivTorusEuclidCLM (m n : ℕ) (α : Fin m → ℕ) (β : Fin n → ℕ) :
    TorusEuclidSchwartz m n →L[ℂ] TorusEuclidSchwartz m n :=
  let L : TorusEuclidSchwartz m n →ₗ[ℂ] TorusEuclidSchwartz m n :=
    { toFun := fun f ↦
        { toFun := partialDerivTorusEuclid α β f
          smooth' := f.smooth.partialDerivTorusEuclid α β
          decay' := fun α' β' γ' ↦ by
            obtain ⟨C, _, hC⟩ := f.decay (α' + α) (β' + β) γ'
            refine ⟨C, fun t x ↦ ?_⟩
            rw [partialDerivTorusEuclid_comp f.smooth α' α β' β]
            exact hC t x }
      map_add' := fun f g ↦ by
        ext p
        exact congr_fun (partialDerivTorusEuclid_add f.smooth g.smooth α β) p
      map_smul' := fun c f ↦ by
        ext p
        exact congr_fun (partialDerivTorusEuclid_smul f.smooth c α β) p }
  ⟨L, WithSeminorms.continuous_of_isBounded TorusEuclidSchwartz.withSeminorms_graded
    TorusEuclidSchwartz.withSeminorms_graded L fun N ↦ by
      let M := N + multiIndexLen α + multiIndexLen β
      refine ⟨{M}, ((multiIndexTriplesLE m n N).card : ℝ≥0), Seminorm.le_def.mpr fun f ↦ ?_⟩
      simp only [Seminorm.comp_apply, gradedSeminormFamily_apply, Finset.sup_singleton,
        smul_apply, NNReal.smul_def, NNReal.coe_natCast, smul_eq_mul]
      rw [gradedSeminorm_apply]
      calc ∑ q ∈ multiIndexTriplesLE m n N,
              schwartzTorusSeminorm m n q.1 q.2.1 q.2.2 (L f)
          ≤ ∑ _q ∈ multiIndexTriplesLE m n N, gradedSeminorm m n M f := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            rw [mem_multiIndexTriplesLE] at hq
            have hsem : schwartzTorusSeminorm m n q.1 q.2.1 q.2.2 (L f) ≤
                schwartzTorusSeminorm m n (q.1 + α) (q.2.1 + β) q.2.2 f := by
              refine schwartzTorusSeminorm_le_bound _ _ _ _ (apply_nonneg _ _) fun t x ↦ ?_
              change |euclidMonomial q.2.2 x| *
                  ‖partialDerivTorusEuclid q.1 q.2.1 (partialDerivTorusEuclid α β f) (t, x)‖ ≤ _
              rw [partialDerivTorusEuclid_comp f.smooth q.1 α q.2.1 β]
              exact le_schwartzTorusSeminorm (q.1 + α) (q.2.1 + β) q.2.2 f t x
            refine hsem.trans (schwartzTorusSeminorm_le_gradedSeminorm ?_ f)
            rw [multiIndexLen_add, multiIndexLen_add]
            omega
        _ = ((multiIndexTriplesLE m n N).card : ℝ) * gradedSeminorm m n M f := by
            simp [Finset.sum_const, nsmul_eq_mul]⟩

@[simp, grind =]
theorem partialDerivTorusEuclidCLM_apply (m n : ℕ) (α : Fin m → ℕ) (β : Fin n → ℕ)
    (f : TorusEuclidSchwartz m n) (p : Torus m × Euclid n) :
    partialDerivTorusEuclidCLM m n α β f p = partialDerivTorusEuclid α β f p := rfl

@[simp]
theorem partialDerivTorusEuclidCLM_zero (m n : ℕ) :
    partialDerivTorusEuclidCLM m n 0 0 = ContinuousLinearMap.id ℂ (TorusEuclidSchwartz m n) := by
  ext f p; simp

theorem partialDerivTorusEuclidCLM_comp (m n : ℕ) (α₁ α₂ : Fin m → ℕ) (β₁ β₂ : Fin n → ℕ) :
    (partialDerivTorusEuclidCLM m n α₁ β₁).comp (partialDerivTorusEuclidCLM m n α₂ β₂) =
      partialDerivTorusEuclidCLM m n (α₁ + α₂) (β₁ + β₂) := by
  ext f p
  simp only [ContinuousLinearMap.comp_apply, partialDerivTorusEuclidCLM_apply]
  change partialDerivTorusEuclid α₁ β₁ (partialDerivTorusEuclid α₂ β₂ f) p = _
  rw [partialDerivTorusEuclid_comp f.smooth]

/-- Torus coordinate partial derivative $\partial_{t_i}$ as a continuous linear map on
$\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$. -/
@[expose] def pderivTCLM (m n : ℕ) (i : Fin m) :
    TorusEuclidSchwartz m n →L[ℂ] TorusEuclidSchwartz m n :=
  partialDerivTorusEuclidCLM m n (Pi.single i 1) 0

@[simp, grind =]
theorem pderivTCLM_apply (m n : ℕ) (i : Fin m) (f : TorusEuclidSchwartz m n)
    (p : Torus m × Euclid n) :
    pderivTCLM m n i f p = pderivT i f p := by
  change partialDerivTorusEuclid (Pi.single i 1) 0 f p = pderivT i f p
  rw [← pderivT_eq_partialDerivTorusEuclid f.smooth i]

/-- Euclidean coordinate partial derivative $\partial_{x_j}$ as a continuous linear map on
$\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$. -/
@[expose] def pderivXCLM (m n : ℕ) (j : Fin n) :
    TorusEuclidSchwartz m n →L[ℂ] TorusEuclidSchwartz m n :=
  partialDerivTorusEuclidCLM m n 0 (Pi.single j 1)

@[simp, grind =]
theorem pderivXCLM_apply (m n : ℕ) (j : Fin n) (f : TorusEuclidSchwartz m n)
    (p : Torus m × Euclid n) :
    pderivXCLM m n j f p = pderivX j f p := by
  change partialDerivTorusEuclid 0 (Pi.single j 1) f p = pderivX j f p
  rw [← pderivX_eq_partialDerivTorusEuclid f.smooth j]

theorem pderivTCLM_comm (m n : ℕ) (i₁ i₂ : Fin m) :
    (pderivTCLM m n i₁).comp (pderivTCLM m n i₂) =
      (pderivTCLM m n i₂).comp (pderivTCLM m n i₁) := by
  simp only [pderivTCLM, partialDerivTorusEuclidCLM_comp, add_comm]

theorem pderivXCLM_comm (m n : ℕ) (j₁ j₂ : Fin n) :
    (pderivXCLM m n j₁).comp (pderivXCLM m n j₂) =
      (pderivXCLM m n j₂).comp (pderivXCLM m n j₁) := by
  simp only [pderivXCLM, partialDerivTorusEuclidCLM_comp, add_comm]

theorem pderivTCLM_pderivXCLM_comm (m n : ℕ) (i : Fin m) (j : Fin n) :
    (pderivTCLM m n i).comp (pderivXCLM m n j) =
      (pderivXCLM m n j).comp (pderivTCLM m n i) := by
  simp only [pderivTCLM, pderivXCLM, partialDerivTorusEuclidCLM_comp, add_zero, zero_add]

/-! ### Section 3: Smooth Multipliers of Uniform Polynomial Growth & Integration by Parts -/

/-- Smooth functions $g : \mathbb{T}^m \times \mathbb{R}^n \to \mathbb{C}$ whose partial
derivatives of every order grow at most polynomially in $x$ uniformly in $t \in \mathbb{T}^m$. -/
@[expose] def IsUniformTempGrowthSmooth {m n : ℕ} (g : Torus m × Euclid n → ℂ) : Prop :=
  IsSmoothTorusEuclid g ∧
    ∀ (α : Fin m → ℕ) (β : Fin n → ℕ), ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ (t : Torus m) (x : Euclid n),
        ‖partialDerivTorusEuclid α β g (t, x)‖ ≤ C * (1 + ‖x‖ ^ 2) ^ N

theorem isUniformTempGrowthSmooth_def {m n : ℕ} (g : Torus m × Euclid n → ℂ) :
    IsUniformTempGrowthSmooth g ↔
      IsSmoothTorusEuclid g ∧
        ∀ (α : Fin m → ℕ) (β : Fin n → ℕ), ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
          ∀ (t : Torus m) (x : Euclid n),
            ‖partialDerivTorusEuclid α β g (t, x)‖ ≤ C * (1 + ‖x‖ ^ 2) ^ N :=
  Iff.rfl

theorem IsUniformTempGrowthSmooth.smooth {m n : ℕ} {g : Torus m × Euclid n → ℂ}
    (hg : IsUniformTempGrowthSmooth g) : IsSmoothTorusEuclid g := hg.1

/-- Convert a smooth function of uniform polynomial growth into a `TempGrowthContinuous m n`. -/
@[expose] def IsUniformTempGrowthSmooth.toTempGrowthContinuous {m n : ℕ}
    {g : Torus m × Euclid n → ℂ} (hg : IsUniformTempGrowthSmooth g) :
    TempGrowthContinuous m n where
  toFun := g
  continuous' := hg.smooth.continuous
  growth' := by
    obtain ⟨C, N, hC0, hC⟩ := hg.2 0 0
    refine ⟨N, C, hC0, fun t x ↦ ?_⟩
    simpa [partialDerivTorusEuclid_zero_zero, Real.rpow_natCast] using hC t x

private lemma pderivT_mul_apply {m n : ℕ} {g₁ g₂ : Torus m × Euclid n → ℂ}
    (hg₁ : IsSmoothTorusEuclid g₁) (hg₂ : IsSmoothTorusEuclid g₂)
    (i : Fin m) (p : Torus m × Euclid n) :
    pderivT i (g₁ * g₂) p = pderivT i g₁ p * g₂ p + g₁ p * pderivT i g₂ p := by
  rcases p with ⟨t, x⟩
  obtain ⟨τ, rfl⟩ := surjective_torusMk t
  have hhas : ∀ {g : Torus m × Euclid n → ℂ}, IsSmoothTorusEuclid g →
      HasDerivAt (fun s : ℝ ↦ liftTorusEuclid g ((τ, x) + s • torusCoverBasis i))
        (pderivT i g (torusMk τ, x)) 0 := fun {g} hg ↦ by
    have h1 : HasFDerivAt (liftTorusEuclid g) (fderiv ℝ (liftTorusEuclid g) (τ, x))
        ((τ, x) + (0 : ℝ) • torusCoverBasis (n := n) i) := by
      simpa using ((hg.differentiable (by simp)) (τ, x)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ (τ, x) + s • torusCoverBasis (n := n) i)
        (torusCoverBasis i) 0 := by
      simpa using
        ((hasDerivAt_id (0 : ℝ)).smul_const (torusCoverBasis (n := n) i)).const_add (τ, x)
    have hcomp : HasDerivAt (liftTorusEuclid g ∘ fun s : ℝ ↦ (τ, x) + s • torusCoverBasis i)
        (fderiv ℝ (liftTorusEuclid g) (τ, x) (torusCoverBasis i)) 0 :=
      h1.comp_hasDerivAt (0 : ℝ) h2
    have heq := liftTorusEuclid_pderivT_eq_fderiv hg i (τ, x)
    rw [liftTorusEuclid_apply] at heq
    rw [heq]
    exact hcomp
  have hmul : HasDerivAt
      (fun s : ℝ ↦ liftTorusEuclid (g₁ * g₂) ((τ, x) + s • torusCoverBasis i))
      (pderivT i g₁ (torusMk τ, x) * g₂ (torusMk τ, x) +
        g₁ (torusMk τ, x) * pderivT i g₂ (torusMk τ, x)) 0 := by
    have hm := (hhas hg₁).mul (hhas hg₂)
    have hfun : (fun s : ℝ ↦ liftTorusEuclid g₁ ((τ, x) + s • torusCoverBasis i)) *
        (fun s : ℝ ↦ liftTorusEuclid g₂ ((τ, x) + s • torusCoverBasis i)) =
        fun s : ℝ ↦ liftTorusEuclid (g₁ * g₂) ((τ, x) + s • torusCoverBasis i) := by
      ext s; rfl
    have hval : pderivT i g₁ (torusMk τ, x) *
          liftTorusEuclid g₂ ((τ, x) + (0 : ℝ) • torusCoverBasis i) +
        liftTorusEuclid g₁ ((τ, x) + (0 : ℝ) • torusCoverBasis i) *
          pderivT i g₂ (torusMk τ, x) =
        pderivT i g₁ (torusMk τ, x) * g₂ (torusMk τ, x) +
          g₁ (torusMk τ, x) * pderivT i g₂ (torusMk τ, x) := by
      simp [liftTorusEuclid_apply]
    rwa [hfun, hval] at hm
  exact (hhas (hg₁.mul hg₂)).unique hmul

private lemma pderivX_mul_apply {m n : ℕ} {g₁ g₂ : Torus m × Euclid n → ℂ}
    (hg₁ : IsSmoothTorusEuclid g₁) (hg₂ : IsSmoothTorusEuclid g₂)
    (j : Fin n) (p : Torus m × Euclid n) :
    pderivX j (g₁ * g₂) p = pderivX j g₁ p * g₂ p + g₁ p * pderivX j g₂ p := by
  rcases p with ⟨t, x⟩
  obtain ⟨τ, rfl⟩ := surjective_torusMk t
  have hhas : ∀ {g : Torus m × Euclid n → ℂ}, IsSmoothTorusEuclid g →
      HasDerivAt (fun s : ℝ ↦ liftTorusEuclid g ((τ, x) + s • euclidCoverBasis j))
        (pderivX j g (torusMk τ, x)) 0 := fun {g} hg ↦ by
    have h1 : HasFDerivAt (liftTorusEuclid g) (fderiv ℝ (liftTorusEuclid g) (τ, x))
        ((τ, x) + (0 : ℝ) • euclidCoverBasis (m := m) j) := by
      simpa using ((hg.differentiable (by simp)) (τ, x)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ (τ, x) + s • euclidCoverBasis (m := m) j)
        (euclidCoverBasis j) 0 := by
      simpa using
        ((hasDerivAt_id (0 : ℝ)).smul_const (euclidCoverBasis (m := m) j)).const_add (τ, x)
    have hcomp : HasDerivAt (liftTorusEuclid g ∘ fun s : ℝ ↦ (τ, x) + s • euclidCoverBasis j)
        (fderiv ℝ (liftTorusEuclid g) (τ, x) (euclidCoverBasis j)) 0 :=
      h1.comp_hasDerivAt (0 : ℝ) h2
    have heq := liftTorusEuclid_pderivX_eq_fderiv hg j (τ, x)
    rw [liftTorusEuclid_apply] at heq
    rw [heq]
    exact hcomp
  have hmul : HasDerivAt
      (fun s : ℝ ↦ liftTorusEuclid (g₁ * g₂) ((τ, x) + s • euclidCoverBasis j))
      (pderivX j g₁ (torusMk τ, x) * g₂ (torusMk τ, x) +
        g₁ (torusMk τ, x) * pderivX j g₂ (torusMk τ, x)) 0 := by
    have hm := (hhas hg₁).mul (hhas hg₂)
    have hfun : (fun s : ℝ ↦ liftTorusEuclid g₁ ((τ, x) + s • euclidCoverBasis j)) *
        (fun s : ℝ ↦ liftTorusEuclid g₂ ((τ, x) + s • euclidCoverBasis j)) =
        fun s : ℝ ↦ liftTorusEuclid (g₁ * g₂) ((τ, x) + s • euclidCoverBasis j) := by
      ext s; rfl
    have hval : pderivX j g₁ (torusMk τ, x) *
          liftTorusEuclid g₂ ((τ, x) + (0 : ℝ) • euclidCoverBasis j) +
        liftTorusEuclid g₁ ((τ, x) + (0 : ℝ) • euclidCoverBasis j) *
          pderivX j g₂ (torusMk τ, x) =
        pderivX j g₁ (torusMk τ, x) * g₂ (torusMk τ, x) +
          g₁ (torusMk τ, x) * pderivX j g₂ (torusMk τ, x) := by
      simp [liftTorusEuclid_apply]
    rwa [hfun, hval] at hm
  exact (hhas (hg₁.mul hg₂)).unique hmul

theorem cover_iteratedFDeriv_mul_le {m n d : ℕ} {g₁ g₂ : Torus m × Euclid n → ℂ}
    (hg₁ : IsSmoothTorusEuclid g₁) (hg₂ : IsSmoothTorusEuclid g₂) (τ : Fin m → ℝ) (x : Euclid n) :
    ‖iteratedFDeriv ℝ d (liftTorusEuclid (g₁ * g₂)) (τ, x)‖ ≤
      ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) *
        ‖iteratedFDeriv ℝ k (liftTorusEuclid g₁) (τ, x)‖ *
          ‖iteratedFDeriv ℝ (d - k) (liftTorusEuclid g₂) (τ, x)‖ := by
  have hrew : liftTorusEuclid (g₁ * g₂) = liftTorusEuclid g₁ * liftTorusEuclid g₂ := rfl
  rw [hrew]
  exact norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞)
    (hg₁.of_le (by simp)) (hg₂.of_le (by simp)) (τ, x) (n := d) (by simp)

theorem cover_sum_elim_decomp {m n : ℕ} (v : (Fin m → ℝ) × Euclid n) :
    v = ∑ s : Fin m ⊕ Fin n,
      (Sum.elim (fun i (w : (Fin m → ℝ) × Euclid n) ↦ w.1 i)
        (fun j (w : (Fin m → ℝ) × Euclid n) ↦ w.2 j) s v) •
        (Sum.elim (torusCoverBasis (m := m) (n := n))
          (euclidCoverBasis (m := m) (n := n)) s) := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ i : Fin m, v.1 i • (Pi.single i (1 : ℝ) : Fin m → ℝ) = v.1 := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have h2 : ∑ j : Fin n, v.2 j • EuclideanSpace.single j (1 : ℝ) = v.2 := by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v.2
  have hs1 : ∑ i : Fin m, v.1 i • torusCoverBasis (m := m) (n := n) i = (v.1, 0) := by
    refine Prod.ext ?_ ?_
    · simpa [torusCoverBasis_def, Prod.fst_sum] using h1
    · simp [torusCoverBasis_def, Prod.snd_sum]
  have hs2 : ∑ j : Fin n, v.2 j • euclidCoverBasis (m := m) (n := n) j = (0, v.2) := by
    refine Prod.ext ?_ ?_
    · simp [euclidCoverBasis_def, Prod.fst_sum]
    · simpa [euclidCoverBasis_def, Prod.snd_sum] using h2
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [hs1, hs2, Prod.mk_add_mk, add_zero, zero_add]

theorem coverDirList_perm_ofFn {m n d : ℕ} (r : Fin d → Fin m ⊕ Fin n) :
    let α : Fin m → ℕ := fun i ↦ (Finset.univ.filter fun u ↦ r u = Sum.inl i).card
    let β : Fin n → ℕ := fun j ↦ (Finset.univ.filter fun u ↦ r u = Sum.inr j).card
    (List.ofFn fun u ↦ Sum.elim torusCoverBasis euclidCoverBasis (r u)).Perm
      (coverDirList α β) := by
  classical
  intro α β
  let dirOf : Fin m ⊕ Fin n → (Fin m → ℝ) × Euclid n :=
    Sum.elim torusCoverBasis euclidCoverBasis
  refine List.perm_iff_count.mpr fun w ↦ ?_
  rw [List.count_ofFn, coverDirList_count]
  let S := Finset.univ.filter fun u : Fin d ↦ dirOf (r u) = w
  have hbij : S.card = ∑ s : Fin m ⊕ Fin n, (S.filter fun u ↦ r u = s).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext u; simp [S]
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      exact hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
  have hpart : S.card =
      (∑ i : Fin m, if torusCoverBasis (n := n) i = w then α i else 0) +
      (∑ j : Fin n, if euclidCoverBasis (m := m) j = w then β j else 0) := by
    rw [hbij, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : torusCoverBasis (n := n) i = w
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
        congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simp [dirOf, h, hi], h⟩⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro u hu hru
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hu
        simp only [dirOf, hru] at hu; exact hi hu
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : euclidCoverBasis (m := m) j = w
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
        congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simp [dirOf, h, hj], h⟩⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro u hu hru
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hu
        simp only [dirOf, hru] at hu; exact hj hu
  simpa [S, beq_iff_eq] using hpart

theorem coordOf_abs_prod_le {m n d : ℕ} (r : Fin d → Fin m ⊕ Fin n)
    (v : Fin d → (Fin m → ℝ) × Euclid n) :
    ∏ u : Fin d, |Sum.elim (fun i (w : (Fin m → ℝ) × Euclid n) ↦ w.1 i)
        (fun j (w : (Fin m → ℝ) × Euclid n) ↦ w.2 j) (r u) (v u)| ≤
      ∏ u : Fin d, ‖v u‖ := by
  gcongr with u _
  cases hru : r u with
  | inl i =>
    calc |Sum.elim (fun i' (w : (Fin m → ℝ) × Euclid n) ↦ w.1 i')
            (fun j' (w : (Fin m → ℝ) × Euclid n) ↦ w.2 j') (Sum.inl i) (v u)|
        = ‖(v u).1 i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(v u).1‖ := norm_le_pi_norm (v u).1 i
      _ ≤ ‖v u‖ := norm_fst_le (v u)
  | inr j =>
    calc |Sum.elim (fun i' (w : (Fin m → ℝ) × Euclid n) ↦ w.1 i')
            (fun j' (w : (Fin m → ℝ) × Euclid n) ↦ w.2 j') (Sum.inr j) (v u)|
        = ‖(v u).2 j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(v u).2‖ := PiLp.norm_apply_le (v u).2 j
      _ ≤ ‖v u‖ := norm_snd_le (v u)

theorem norm_iteratedFDeriv_le_of_uniformTempGrowth {m n : ℕ}
    {g : Torus m × Euclid n → ℂ} (hg : IsUniformTempGrowthSmooth g) (d : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (τ : Fin m → ℝ) (x : Euclid n),
      ‖iteratedFDeriv ℝ d (liftTorusEuclid g) (τ, x)‖ ≤ C * (1 + ‖x‖ ^ 2) ^ N := by
  let dirOf : Fin m ⊕ Fin n → (Fin m → ℝ) × Euclid n :=
    Sum.elim torusCoverBasis euclidCoverBasis
  let coordOf : Fin m ⊕ Fin n → (Fin m → ℝ) × Euclid n → ℝ :=
    Sum.elim (fun i v ↦ v.1 i) (fun j v ↦ v.2 j)
  have hsingle : ∀ (r : Fin d → Fin m ⊕ Fin n),
      ∃ (Cr : ℝ) (Nr : ℕ), 0 ≤ Cr ∧ ∀ (τ : Fin m → ℝ) (x : Euclid n),
        ‖iteratedFDeriv ℝ d (liftTorusEuclid g) (τ, x) (fun u ↦ dirOf (r u))‖ ≤
          Cr * (1 + ‖x‖ ^ 2) ^ Nr := by
    intro r
    let α : Fin m → ℕ := fun i ↦ (Finset.univ.filter fun u ↦ r u = Sum.inl i).card
    let β : Fin n → ℕ := fun j ↦ (Finset.univ.filter fun u ↦ r u = Sum.inr j).card
    obtain ⟨C, N, hC0, hC⟩ := hg.2 α β
    refine ⟨C, N, hC0, fun τ x ↦ ?_⟩
    have hperm : (List.ofFn fun u ↦ dirOf (r u)).Perm (coverDirList α β) :=
      coverDirList_perm_ofFn r
    have hm_val : iteratedFDeriv ℝ d (liftTorusEuclid g) (τ, x) (fun u ↦ dirOf (r u)) =
        partialDerivTorusEuclid α β g (torusMk τ, x) := by
      have h1 := (TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
        (ContDiff.of_le hg.smooth (by simp)) (fun u ↦ dirOf (r u)) (τ, x)).symm
      have h2 := congr_fun (hperm.iteratedFDerivAlong_eq (ContDiff.of_le hg.smooth le_rfl)
        (by simp)) (τ, x)
      have h3 := congr_fun (liftTorusEuclid_partialDerivTorusEuclid hg.smooth α β) (τ, x)
      rw [liftTorusEuclid_apply] at h3
      exact h1.trans (h2.trans h3.symm)
    rw [hm_val]
    exact hC (torusMk τ) x
  let C_fn : (Fin d → Fin m ⊕ Fin n) → ℝ := fun r ↦ (hsingle r).choose
  let N_fn : (Fin d → Fin m ⊕ Fin n) → ℕ := fun r ↦ (hsingle r).choose_spec.choose
  let Nmax : ℕ := Finset.univ.sup N_fn
  have hsum_nonneg : 0 ≤ ∑ r : Fin d → Fin m ⊕ Fin n, C_fn r :=
    Finset.sum_nonneg fun r _ ↦ (hsingle r).choose_spec.choose_spec.1
  refine ⟨∑ r : Fin d → Fin m ⊕ Fin n, C_fn r, Nmax, hsum_nonneg, fun τ x ↦ ?_⟩
  let M := iteratedFDeriv ℝ d (liftTorusEuclid g) (τ, x)
  refine M.opNorm_le_bound (mul_nonneg hsum_nonneg (by positivity)) fun v ↦ ?_
  have hv : v = fun u : Fin d ↦ ∑ s : Fin m ⊕ Fin n, coordOf s (v u) • dirOf s :=
    funext fun u ↦ cover_sum_elim_decomp (v u)
  conv_lhs => rw [hv, M.map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [M.map_smul_univ, norm_smul, Real.norm_eq_abs, Finset.abs_prod]
  have hval := (hsingle r).choose_spec.choose_spec.2 τ x
  have hCr0 : 0 ≤ C_fn r := (hsingle r).choose_spec.choose_spec.1
  have hpow : (1 + ‖x‖ ^ 2) ^ (N_fn r) ≤ (1 + ‖x‖ ^ 2) ^ Nmax :=
    pow_le_pow_right₀ (by linarith [sq_nonneg ‖x‖])
      (Finset.le_sup (f := N_fn) (Finset.mem_univ r))
  have hcoord : ∏ u : Fin d, |coordOf (r u) (v u)| ≤ ∏ u : Fin d, ‖v u‖ :=
    coordOf_abs_prod_le r v
  rw [mul_comm (∏ u : Fin d, |coordOf (r u) (v u)|) _]
  calc ‖M (fun u ↦ dirOf (r u))‖ * ∏ u : Fin d, |coordOf (r u) (v u)|
      ≤ (C_fn r * (1 + ‖x‖ ^ 2) ^ (N_fn r)) * ∏ u : Fin d, ‖v u‖ :=
        mul_le_mul hval hcoord (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
          (mul_nonneg hCr0 (by positivity))
    _ ≤ (C_fn r * (1 + ‖x‖ ^ 2) ^ Nmax) * ∏ u : Fin d, ‖v u‖ := by gcongr

theorem isUniformTempGrowthSmooth_of_iteratedFDeriv {m n : ℕ}
    {g : Torus m × Euclid n → ℂ} (hg : IsSmoothTorusEuclid g)
    (hbound : ∀ d : ℕ, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (τ : Fin m → ℝ) (x : Euclid n),
      ‖iteratedFDeriv ℝ d (liftTorusEuclid g) (τ, x)‖ ≤ C * (1 + ‖x‖ ^ 2) ^ N) :
    IsUniformTempGrowthSmooth g := by
  refine ⟨hg, fun α β ↦ ?_⟩
  obtain ⟨C, N, hC0, hC⟩ := hbound (multiIndexLen α + multiIndexLen β)
  refine ⟨C, N, hC0, fun t x ↦ ?_⟩
  obtain ⟨τ, rfl⟩ := surjective_torusMk t
  exact (norm_partialDerivTorusEuclid_le_iteratedFDeriv hg α β τ x).trans (hC τ x)

theorem isUniformTempGrowthSmooth_const {m n : ℕ} (c : ℂ) :
    IsUniformTempGrowthSmooth (fun _ : Torus m × Euclid n ↦ c) := by
  refine isUniformTempGrowthSmooth_of_iteratedFDeriv contDiff_const fun d ↦ ?_
  cases d with
  | zero =>
    refine ⟨‖c‖, 0, norm_nonneg c, fun τ x ↦ ?_⟩
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.norm_map,
      liftTorusEuclid_apply, pow_zero, mul_one]
  | succ d =>
    refine ⟨0, 0, le_rfl, fun τ x ↦ ?_⟩
    change ‖iteratedFDeriv ℝ (d + 1) (fun _ : (Fin m → ℝ) × Euclid n ↦ c) (τ, x)‖ ≤ _
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero d)]
    simp

theorem IsUniformTempGrowthSmooth.add {m n : ℕ} {g₁ g₂ : Torus m × Euclid n → ℂ}
    (hg₁ : IsUniformTempGrowthSmooth g₁) (hg₂ : IsUniformTempGrowthSmooth g₂) :
    IsUniformTempGrowthSmooth (g₁ + g₂) := by
  refine ⟨hg₁.smooth.add hg₂.smooth, fun α β ↦ ?_⟩
  obtain ⟨C₁, N₁, hC₁0, hC₁⟩ := hg₁.2 α β
  obtain ⟨C₂, N₂, hC₂0, hC₂⟩ := hg₂.2 α β
  refine ⟨C₁ + C₂, max N₁ N₂, add_nonneg hC₁0 hC₂0, fun t x ↦ ?_⟩
  rw [partialDerivTorusEuclid_add hg₁.smooth hg₂.smooth, Pi.add_apply, add_mul]
  have hpow₁ : (1 + ‖x‖ ^ 2) ^ N₁ ≤ (1 + ‖x‖ ^ 2) ^ max N₁ N₂ :=
    pow_le_pow_right₀ (by linarith [sq_nonneg ‖x‖]) (le_max_left _ _)
  have hpow₂ : (1 + ‖x‖ ^ 2) ^ N₂ ≤ (1 + ‖x‖ ^ 2) ^ max N₁ N₂ :=
    pow_le_pow_right₀ (by linarith [sq_nonneg ‖x‖]) (le_max_right _ _)
  calc ‖partialDerivTorusEuclid α β g₁ (t, x) + partialDerivTorusEuclid α β g₂ (t, x)‖
      ≤ ‖partialDerivTorusEuclid α β g₁ (t, x)‖ + ‖partialDerivTorusEuclid α β g₂ (t, x)‖ :=
        norm_add_le _ _
    _ ≤ C₁ * (1 + ‖x‖ ^ 2) ^ N₁ + C₂ * (1 + ‖x‖ ^ 2) ^ N₂ :=
        add_le_add (hC₁ t x) (hC₂ t x)
    _ ≤ C₁ * (1 + ‖x‖ ^ 2) ^ max N₁ N₂ + C₂ * (1 + ‖x‖ ^ 2) ^ max N₁ N₂ := by gcongr

theorem IsUniformTempGrowthSmooth.neg {m n : ℕ} {g : Torus m × Euclid n → ℂ}
    (hg : IsUniformTempGrowthSmooth g) : IsUniformTempGrowthSmooth (-g) := by
  refine ⟨hg.smooth.neg, fun α β ↦ ?_⟩
  obtain ⟨C, N, hC0, hC⟩ := hg.2 α β
  refine ⟨C, N, hC0, fun t x ↦ ?_⟩
  rw [partialDerivTorusEuclid_neg, Pi.neg_apply, norm_neg]
  exact hC t x

theorem IsUniformTempGrowthSmooth.sub {m n : ℕ} {g₁ g₂ : Torus m × Euclid n → ℂ}
    (hg₁ : IsUniformTempGrowthSmooth g₁) (hg₂ : IsUniformTempGrowthSmooth g₂) :
    IsUniformTempGrowthSmooth (g₁ - g₂) := by
  rw [sub_eq_add_neg]; exact hg₁.add hg₂.neg

theorem IsUniformTempGrowthSmooth.smul {m n : ℕ} {g : Torus m × Euclid n → ℂ} (c : ℂ)
    (hg : IsUniformTempGrowthSmooth g) : IsUniformTempGrowthSmooth (c • g) := by
  refine ⟨hg.smooth.smul c, fun α β ↦ ?_⟩
  obtain ⟨C, N, hC0, hC⟩ := hg.2 α β
  refine ⟨‖c‖ * C, N, mul_nonneg (norm_nonneg c) hC0, fun t x ↦ ?_⟩
  rw [partialDerivTorusEuclid_smul hg.smooth, Pi.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC t x) (norm_nonneg c)

theorem IsUniformTempGrowthSmooth.mul {m n : ℕ} {g₁ g₂ : Torus m × Euclid n → ℂ}
    (hg₁ : IsUniformTempGrowthSmooth g₁) (hg₂ : IsUniformTempGrowthSmooth g₂) :
    IsUniformTempGrowthSmooth (g₁ * g₂) := by
  refine isUniformTempGrowthSmooth_of_iteratedFDeriv (hg₁.smooth.mul hg₂.smooth) fun d ↦ ?_
  have h1 := fun k ↦ norm_iteratedFDeriv_le_of_uniformTempGrowth hg₁ k
  have h2 := fun k ↦ norm_iteratedFDeriv_le_of_uniformTempGrowth hg₂ k
  let C₁ : ℕ → ℝ := fun k ↦ (h1 k).choose
  let N₁ : ℕ → ℕ := fun k ↦ (h1 k).choose_spec.choose
  let C₂ : ℕ → ℝ := fun k ↦ (h2 k).choose
  let N₂ : ℕ → ℕ := fun k ↦ (h2 k).choose_spec.choose
  let Nmax : ℕ := (Finset.range (d + 1)).sup fun k ↦ N₁ k + N₂ (d - k)
  refine ⟨∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * C₁ k * C₂ (d - k), Nmax,
    Finset.sum_nonneg fun k _ ↦ by
      have h10 := (h1 k).choose_spec.choose_spec.1
      have h20 := (h2 (d - k)).choose_spec.choose_spec.1
      positivity, fun τ x ↦ ?_⟩
  refine (cover_iteratedFDeriv_mul_le hg₁.smooth hg₂.smooth τ x).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk1 := (h1 k).choose_spec.choose_spec.2 τ x
  have hk2 := (h2 (d - k)).choose_spec.choose_spec.2 τ x
  have h10 := (h1 k).choose_spec.choose_spec.1
  have h20 := (h2 (d - k)).choose_spec.choose_spec.1
  have hpow : (1 + ‖x‖ ^ 2) ^ N₁ k * (1 + ‖x‖ ^ 2) ^ N₂ (d - k) ≤ (1 + ‖x‖ ^ 2) ^ Nmax := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by linarith [sq_nonneg ‖x‖])
      (Finset.le_sup (f := fun k ↦ N₁ k + N₂ (d - k)) hk)
  calc (d.choose k : ℝ) * ‖iteratedFDeriv ℝ k (liftTorusEuclid g₁) (τ, x)‖ *
          ‖iteratedFDeriv ℝ (d - k) (liftTorusEuclid g₂) (τ, x)‖
      ≤ (d.choose k : ℝ) * (C₁ k * (1 + ‖x‖ ^ 2) ^ N₁ k) *
          (C₂ (d - k) * (1 + ‖x‖ ^ 2) ^ N₂ (d - k)) := by gcongr
    _ = ((d.choose k : ℝ) * C₁ k * C₂ (d - k)) *
          ((1 + ‖x‖ ^ 2) ^ N₁ k * (1 + ‖x‖ ^ 2) ^ N₂ (d - k)) := by ring
    _ ≤ ((d.choose k : ℝ) * C₁ k * C₂ (d - k)) * (1 + ‖x‖ ^ 2) ^ Nmax := by gcongr

theorem IsUniformTempGrowthSmooth.partialDerivTorusEuclid {m n : ℕ}
    {g : Torus m × Euclid n → ℂ} (hg : IsUniformTempGrowthSmooth g)
    (α : Fin m → ℕ) (β : Fin n → ℕ) :
    IsUniformTempGrowthSmooth (partialDerivTorusEuclid α β g) := by
  refine ⟨hg.smooth.partialDerivTorusEuclid α β, fun α' β' ↦ ?_⟩
  obtain ⟨C, N, hC0, hC⟩ := hg.2 (α' + α) (β' + β)
  refine ⟨C, N, hC0, fun t x ↦ ?_⟩
  rw [partialDerivTorusEuclid_comp hg.smooth α' α β' β]
  exact hC t x

theorem IsUniformTempGrowthSmooth.pderivT {m n : ℕ} {g : Torus m × Euclid n → ℂ}
    (hg : IsUniformTempGrowthSmooth g) (i : Fin m) :
    IsUniformTempGrowthSmooth (pderivT i g) := by
  rw [pderivT_eq_partialDerivTorusEuclid hg.smooth i]
  exact hg.partialDerivTorusEuclid _ _

theorem IsUniformTempGrowthSmooth.pderivX {m n : ℕ} {g : Torus m × Euclid n → ℂ}
    (hg : IsUniformTempGrowthSmooth g) (j : Fin n) :
    IsUniformTempGrowthSmooth (pderivX j g) := by
  rw [pderivX_eq_partialDerivTorusEuclid hg.smooth j]
  exact hg.partialDerivTorusEuclid _ _

private lemma mulTempGrowth_seminorm_bound {m n : ℕ} {g : Torus m × Euclid n → ℂ}
    (hg : IsUniformTempGrowthSmooth g) (α : Fin m → ℕ) (β γ : Fin n → ℕ) :
    ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ (f : TorusEuclidSchwartz m n) (t : Torus m) (x : Euclid n),
      |euclidMonomial γ x| * ‖partialDerivTorusEuclid α β (g * (f : Torus m × Euclid n → ℂ))
        (t, x)‖ ≤ C * gradedSeminorm m n M f := by
  classical
  let d := multiIndexLen α + multiIndexLen β
  have hg_bounds := fun k ↦ norm_iteratedFDeriv_le_of_uniformTempGrowth hg k
  let Cg : ℕ → ℝ := fun k ↦ (hg_bounds k).choose
  let Ng : ℕ → ℕ := fun k ↦ (hg_bounds k).choose_spec.choose
  let Nmax : ℕ := (Finset.range (d + 1)).sup Ng
  let boxG := Fintype.piFinset (fun _ : Fin n ↦ Finset.range (4 * Nmax + 1))
  let Kpoly : ℝ := (2 : ℝ) ^ (Nmax + 1) * (1 + (n : ℝ) ^ (2 * Nmax))
  refine ⟨∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * Cg k *
      ((m + n : ℝ) ^ (d - k)) * Kpoly * (boxG.card : ℝ),
    (d + 4 * Nmax * n + multiIndexLen γ), by
      refine Finset.sum_nonneg fun k _ ↦ ?_
      have hk0 := (hg_bounds k).choose_spec.choose_spec.1
      positivity, fun f t x ↦ ?_⟩
  obtain ⟨τ, rfl⟩ := surjective_torusMk t
  have hnorm1 : ‖partialDerivTorusEuclid α β (g * (f : Torus m × Euclid n → ℂ))
      (torusMk τ, x)‖ ≤
      ‖iteratedFDeriv ℝ d (liftTorusEuclid (g * (f : Torus m × Euclid n → ℂ))) (τ, x)‖ :=
    norm_partialDerivTorusEuclid_le_iteratedFDeriv (hg.smooth.mul f.smooth) α β τ x
  have hleib := cover_iteratedFDeriv_mul_le hg.smooth f.smooth τ x (d := d)
  have hpoly_bound : ∀ k ∈ Finset.range (d + 1),
      |euclidMonomial γ x| * ((d.choose k : ℝ) *
        ‖iteratedFDeriv ℝ k (liftTorusEuclid g) (τ, x)‖ *
        ‖iteratedFDeriv ℝ (d - k) (liftTorusEuclid f) (τ, x)‖) ≤
      ((d.choose k : ℝ) * Cg k * ((m + n : ℝ) ^ (d - k)) * Kpoly * (boxG.card : ℝ)) *
        gradedSeminorm m n (d + 4 * Nmax * n + multiIndexLen γ) f := by
    intro k hk
    have hgk := (hg_bounds k).choose_spec.choose_spec.2 τ x
    have hk0 := (hg_bounds k).choose_spec.choose_spec.1
    have hpow_le : (1 + ‖x‖ ^ 2) ^ Ng k ≤ (1 + ‖x‖ ^ 2) ^ Nmax :=
      pow_le_pow_right₀ (by linarith [sq_nonneg ‖x‖])
        (Finset.le_sup (f := Ng) hk)
    have h1pow : (1 + ‖x‖ ^ 2) ^ Nmax ≤
        Kpoly * ∑ γ' ∈ boxG, |euclidMonomial γ' x| := by
      have h1 : (1 + ‖x‖ ^ 2) ^ Nmax ≤ (2 : ℝ) ^ Nmax * (1 + ‖x‖ ^ (2 * Nmax)) := by
        by_cases hx : ‖x‖ ≤ 1
        · have hle : 1 + ‖x‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg x]
          calc (1 + ‖x‖ ^ 2) ^ Nmax ≤ 2 ^ Nmax := pow_le_pow_left₀ (by positivity) hle Nmax
            _ ≤ 2 ^ Nmax * (1 + ‖x‖ ^ (2 * Nmax)) :=
                le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
        · push Not at hx
          have hle : 1 + ‖x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by nlinarith
          calc (1 + ‖x‖ ^ 2) ^ Nmax ≤ (2 * ‖x‖ ^ 2) ^ Nmax :=
                pow_le_pow_left₀ (by positivity) hle Nmax
            _ = 2 ^ Nmax * ‖x‖ ^ (2 * Nmax) := by rw [mul_pow, ← pow_mul, mul_comm 2 Nmax]
            _ ≤ 2 ^ Nmax * (1 + ‖x‖ ^ (2 * Nmax)) := by gcongr; linarith
      have hpow_m := norm_pow_le_one_add_sum_monomial (2 * Nmax) x
      have hzero : (1 : ℝ) ≤ ∑ γ' ∈ boxG, |euclidMonomial γ' x| := by
        have hmem : (0 : Fin n → ℕ) ∈ boxG := by rw [Fintype.mem_piFinset]; intro i; simp
        simpa using Finset.single_le_sum (f := fun γ' : Fin n → ℕ ↦ |euclidMonomial γ' x|)
          (fun _ _ ↦ abs_nonneg _) hmem
      have hle1 : (1 : ℝ) ≤ (1 + (n : ℝ) ^ (2 * Nmax)) * ∑ γ' ∈ boxG, |euclidMonomial γ' x| :=
        one_le_mul_of_one_le_of_one_le
          (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) (2 * Nmax)]) hzero
      have hpow_m' : ‖x‖ ^ (2 * Nmax) ≤
          (1 + (n : ℝ) ^ (2 * Nmax)) * ∑ γ' ∈ boxG, |euclidMonomial γ' x| := by
        simpa only [boxG, show 2 * (2 * Nmax) + 1 = 4 * Nmax + 1 by omega] using hpow_m
      calc (1 + ‖x‖ ^ 2) ^ Nmax ≤ (2 : ℝ) ^ Nmax * (1 + ‖x‖ ^ (2 * Nmax)) := h1
        _ ≤ (2 : ℝ) ^ Nmax *
              (2 * (1 + (n : ℝ) ^ (2 * Nmax)) * ∑ γ' ∈ boxG, |euclidMonomial γ' x|) := by
            gcongr; linarith
        _ = Kpoly * ∑ γ' ∈ boxG, |euclidMonomial γ' x| := by dsimp only [Kpoly]; ring
    have hderiv_f_mon : ∀ γ' ∈ boxG,
        |euclidMonomial (γ' + γ) x| * ‖iteratedFDeriv ℝ (d - k) (liftTorusEuclid f) (τ, x)‖ ≤
          ((m + n : ℝ) ^ (d - k)) *
            gradedSeminorm m n (d + 4 * Nmax * n + multiIndexLen γ) f := by
      intro γ' hγ'
      rw [Fintype.mem_piFinset] at hγ'
      have hlen_γ' : multiIndexLen γ' ≤ 4 * Nmax * n := by
        calc multiIndexLen γ' = ∑ j : Fin n, γ' j := rfl
          _ ≤ ∑ _j : Fin n, 4 * Nmax := Finset.sum_le_sum fun j _ ↦
              Nat.le_of_lt_succ (Finset.mem_range.mp (hγ' j))
          _ = n * (4 * Nmax) := by simp
          _ = 4 * Nmax * n := mul_comm _ _
      let M := iteratedFDeriv ℝ (d - k) (liftTorusEuclid f) (τ, x)
      let dirOf : Fin m ⊕ Fin n → (Fin m → ℝ) × Euclid n :=
        Sum.elim torusCoverBasis euclidCoverBasis
      let coordOf : Fin m ⊕ Fin n → (Fin m → ℝ) × Euclid n → ℝ :=
        Sum.elim (fun i v ↦ v.1 i) (fun j v ↦ v.2 j)
      have hM_op : |euclidMonomial (γ' + γ) x| * ‖M‖ ≤
          ∑ r : Fin (d - k) → Fin m ⊕ Fin n,
            |euclidMonomial (γ' + γ) x| * ‖M (fun u ↦ dirOf (r u))‖ := by
        have hM_sum : ‖M‖ ≤ ∑ r : Fin (d - k) → Fin m ⊕ Fin n,
            ‖M (fun u ↦ dirOf (r u))‖ := by
          refine M.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
          have hv : v = fun u : Fin (d - k) ↦
              ∑ s : Fin m ⊕ Fin n, coordOf s (v u) • dirOf s :=
            funext fun u ↦ cover_sum_elim_decomp (v u)
          conv_lhs => rw [hv, M.map_sum]
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [M.map_smul_univ, norm_smul, Real.norm_eq_abs, Finset.abs_prod, mul_comm]
          refine mul_le_mul_of_nonneg_left (coordOf_abs_prod_le r v) (norm_nonneg _)
        calc |euclidMonomial (γ' + γ) x| * ‖M‖
            ≤ |euclidMonomial (γ' + γ) x| *
                ∑ r : Fin (d - k) → Fin m ⊕ Fin n, ‖M (fun u ↦ dirOf (r u))‖ :=
              mul_le_mul_of_nonneg_left hM_sum (abs_nonneg _)
          _ = _ := Finset.mul_sum _ _ _
      refine hM_op.trans ?_
      calc ∑ r : Fin (d - k) → Fin m ⊕ Fin n,
              |euclidMonomial (γ' + γ) x| * ‖M (fun u ↦ dirOf (r u))‖
          ≤ ∑ _r : Fin (d - k) → Fin m ⊕ Fin n,
              gradedSeminorm m n (d + 4 * Nmax * n + multiIndexLen γ) f := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            let αr : Fin m → ℕ := fun i ↦ (Finset.univ.filter fun u ↦ r u = Sum.inl i).card
            let βr : Fin n → ℕ := fun j ↦ (Finset.univ.filter fun u ↦ r u = Sum.inr j).card
            have hperm : (List.ofFn fun u ↦ dirOf (r u)).Perm (coverDirList αr βr) :=
              coverDirList_perm_ofFn r
            have hlen : multiIndexLen αr + multiIndexLen βr = d - k := by
              have hl := hperm.length_eq
              rw [List.length_ofFn, coverDirList_length] at hl
              exact hl.symm
            have hm_val : M (fun u ↦ dirOf (r u)) =
                partialDerivTorusEuclid αr βr f (torusMk τ, x) := by
              have h1 := (TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
                (ContDiff.of_le f.smooth (by simp)) (fun u ↦ dirOf (r u)) (τ, x)).symm
              have h2 := congr_fun (hperm.iteratedFDerivAlong_eq (ContDiff.of_le f.smooth le_rfl)
                (by simp)) (τ, x)
              have h3 := congr_fun (liftTorusEuclid_partialDerivTorusEuclid f.smooth αr βr) (τ, x)
              rw [liftTorusEuclid_apply] at h3
              exact h1.trans (h2.trans h3.symm)
            rw [hm_val]
            refine (le_schwartzTorusSeminorm αr βr (γ' + γ) f (torusMk τ) x).trans
              (schwartzTorusSeminorm_le_gradedSeminorm ?_ f)
            rw [hlen, multiIndexLen_add]
            omega
        _ = ((m + n : ℝ) ^ (d - k)) *
              gradedSeminorm m n (d + 4 * Nmax * n + multiIndexLen γ) f := by
            simp [Finset.sum_const, Fintype.card_sum, nsmul_eq_mul]
    have hsum_bd : ∑ γ' ∈ boxG, |euclidMonomial γ' x| *
          (|euclidMonomial γ x| * ‖iteratedFDeriv ℝ (d - k) (liftTorusEuclid f) (τ, x)‖) ≤
        (boxG.card : ℝ) * ((m + n : ℝ) ^ (d - k)) *
          gradedSeminorm m n (d + 4 * Nmax * n + multiIndexLen γ) f := by
      calc ∑ γ' ∈ boxG, |euclidMonomial γ' x| *
              (|euclidMonomial γ x| * ‖iteratedFDeriv ℝ (d - k) (liftTorusEuclid f) (τ, x)‖)
          = ∑ γ' ∈ boxG, |euclidMonomial (γ' + γ) x| *
              ‖iteratedFDeriv ℝ (d - k) (liftTorusEuclid f) (τ, x)‖ := by
            refine Finset.sum_congr rfl fun γ' _ ↦ ?_
            have hmon_mul : |euclidMonomial γ' x| * |euclidMonomial γ x| =
                |euclidMonomial (γ' + γ) x| := by
              rw [← abs_mul]; congr 1
              simp only [euclidMonomial_def, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
            rw [← mul_assoc, hmon_mul]
        _ ≤ ∑ _γ' ∈ boxG, ((m + n : ℝ) ^ (d - k)) *
              gradedSeminorm m n (d + 4 * Nmax * n + multiIndexLen γ) f :=
            Finset.sum_le_sum hderiv_f_mon
        _ = (boxG.card : ℝ) * ((m + n : ℝ) ^ (d - k)) *
              gradedSeminorm m n (d + 4 * Nmax * n + multiIndexLen γ) f := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hmul_sum_eq : |euclidMonomial γ x| * ((d.choose k : ℝ) * (Cg k *
          (Kpoly * ∑ γ' ∈ boxG, |euclidMonomial γ' x|)) *
          ‖iteratedFDeriv ℝ (d - k) (liftTorusEuclid f) (τ, x)‖) =
        ((d.choose k : ℝ) * Cg k * Kpoly) *
          ∑ γ' ∈ boxG, |euclidMonomial γ' x| *
            (|euclidMonomial γ x| * ‖iteratedFDeriv ℝ (d - k) (liftTorusEuclid f) (τ, x)‖) := by
      have hLHS : |euclidMonomial γ x| * ((d.choose k : ℝ) * (Cg k *
            (Kpoly * ∑ γ' ∈ boxG, |euclidMonomial γ' x|)) *
            ‖iteratedFDeriv ℝ (d - k) (liftTorusEuclid f) (τ, x)‖) =
          ∑ γ' ∈ boxG, ((d.choose k : ℝ) * Cg k * Kpoly) *
            (|euclidMonomial γ' x| *
              (|euclidMonomial γ x| * ‖iteratedFDeriv ℝ (d - k) (liftTorusEuclid f) (τ, x)‖)) := by
        rw [show |euclidMonomial γ x| * ((d.choose k : ℝ) * (Cg k *
            (Kpoly * ∑ γ' ∈ boxG, |euclidMonomial γ' x|)) *
            ‖iteratedFDeriv ℝ (d - k) (liftTorusEuclid f) (τ, x)‖) =
            (|euclidMonomial γ x| * ((d.choose k : ℝ) * Cg k * Kpoly *
              ‖iteratedFDeriv ℝ (d - k) (liftTorusEuclid f) (τ, x)‖)) *
              ∑ γ' ∈ boxG, |euclidMonomial γ' x| by ring]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ' _ ↦ by ring
      rw [hLHS, ← Finset.mul_sum]
    calc |euclidMonomial γ x| * ((d.choose k : ℝ) *
            ‖iteratedFDeriv ℝ k (liftTorusEuclid g) (τ, x)‖ *
            ‖iteratedFDeriv ℝ (d - k) (liftTorusEuclid f) (τ, x)‖)
        ≤ |euclidMonomial γ x| * ((d.choose k : ℝ) * (Cg k * (1 + ‖x‖ ^ 2) ^ Ng k) *
            ‖iteratedFDeriv ℝ (d - k) (liftTorusEuclid f) (τ, x)‖) := by gcongr
      _ ≤ |euclidMonomial γ x| * ((d.choose k : ℝ) * (Cg k * (1 + ‖x‖ ^ 2) ^ Nmax) *
            ‖iteratedFDeriv ℝ (d - k) (liftTorusEuclid f) (τ, x)‖) := by gcongr
      _ ≤ |euclidMonomial γ x| * ((d.choose k : ℝ) * (Cg k *
            (Kpoly * ∑ γ' ∈ boxG, |euclidMonomial γ' x|)) *
            ‖iteratedFDeriv ℝ (d - k) (liftTorusEuclid f) (τ, x)‖) := by gcongr
      _ = ((d.choose k : ℝ) * Cg k * Kpoly) *
            ∑ γ' ∈ boxG, |euclidMonomial γ' x| *
              (|euclidMonomial γ x| * ‖iteratedFDeriv ℝ (d - k) (liftTorusEuclid f) (τ, x)‖) :=
          hmul_sum_eq
      _ ≤ ((d.choose k : ℝ) * Cg k * Kpoly) *
            ((boxG.card : ℝ) * ((m + n : ℝ) ^ (d - k)) *
              gradedSeminorm m n (d + 4 * Nmax * n + multiIndexLen γ) f) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = ((d.choose k : ℝ) * Cg k * ((m + n : ℝ) ^ (d - k)) * Kpoly * (boxG.card : ℝ)) *
            gradedSeminorm m n (d + 4 * Nmax * n + multiIndexLen γ) f := by ring
  calc |euclidMonomial γ x| *
          ‖partialDerivTorusEuclid α β (g * (f : Torus m × Euclid n → ℂ)) (torusMk τ, x)‖
      ≤ |euclidMonomial γ x| *
          ‖iteratedFDeriv ℝ d (liftTorusEuclid (g * (f : Torus m × Euclid n → ℂ))) (τ, x)‖ :=
        mul_le_mul_of_nonneg_left hnorm1 (abs_nonneg _)
    _ ≤ |euclidMonomial γ x| *
          ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) *
            ‖iteratedFDeriv ℝ k (liftTorusEuclid g) (τ, x)‖ *
            ‖iteratedFDeriv ℝ (d - k) (liftTorusEuclid f) (τ, x)‖ :=
        mul_le_mul_of_nonneg_left hleib (abs_nonneg _)
    _ = ∑ k ∈ Finset.range (d + 1), |euclidMonomial γ x| *
          ((d.choose k : ℝ) * ‖iteratedFDeriv ℝ k (liftTorusEuclid g) (τ, x)‖ *
            ‖iteratedFDeriv ℝ (d - k) (liftTorusEuclid f) (τ, x)‖) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ Finset.range (d + 1),
          ((d.choose k : ℝ) * Cg k * ((m + n : ℝ) ^ (d - k)) * Kpoly * (boxG.card : ℝ)) *
            gradedSeminorm m n (d + 4 * Nmax * n + multiIndexLen γ) f :=
        Finset.sum_le_sum hpoly_bound
    _ = _ := by rw [← Finset.sum_mul]

/-- Continuous multiplication operator $f \mapsto g \cdot f$ on
$\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$ for a smooth multiplier $g$ of uniform
polynomial growth. -/
@[expose] def mulTempGrowthCLM {m n : ℕ} (g : Torus m × Euclid n → ℂ)
    (hg : IsUniformTempGrowthSmooth g) :
    TorusEuclidSchwartz m n →L[ℂ] TorusEuclidSchwartz m n :=
  let L : TorusEuclidSchwartz m n →ₗ[ℂ] TorusEuclidSchwartz m n :=
    { toFun := fun f ↦
        { toFun := g * (f : Torus m × Euclid n → ℂ)
          smooth' := hg.smooth.mul f.smooth
          decay' := fun α β γ ↦ by
            obtain ⟨C, M, _, hC⟩ := mulTempGrowth_seminorm_bound hg α β γ
            exact ⟨C * gradedSeminorm m n M f, fun t x ↦ hC f t x⟩ }
      map_add' := fun f₁ f₂ ↦ by ext p; simp [mul_add]
      map_smul' := fun c f ↦ by ext p; simp }
  ⟨L, WithSeminorms.continuous_of_isBounded TorusEuclidSchwartz.withSeminorms_graded
    TorusEuclidSchwartz.withSeminorms_graded L fun N ↦ by
      classical
      let C_fn : ((Fin m → ℕ) × (Fin n → ℕ) × (Fin n → ℕ)) → ℝ :=
        fun q ↦ (mulTempGrowth_seminorm_bound hg q.1 q.2.1 q.2.2).choose
      let M_fn : ((Fin m → ℕ) × (Fin n → ℕ) × (Fin n → ℕ)) → ℕ :=
        fun q ↦ (mulTempGrowth_seminorm_bound hg q.1 q.2.1 q.2.2).choose_spec.choose
      let Mmax : ℕ := (multiIndexTriplesLE m n N).sup M_fn
      refine ⟨{Mmax},
        ⟨∑ q ∈ multiIndexTriplesLE m n N, C_fn q,
          Finset.sum_nonneg fun q _ ↦
            (mulTempGrowth_seminorm_bound hg q.1 q.2.1 q.2.2).choose_spec.choose_spec.1⟩,
        Seminorm.le_def.mpr fun f ↦ ?_⟩
      simp only [Seminorm.comp_apply, gradedSeminormFamily_apply, Finset.sup_singleton]
      rw [gradedSeminorm_apply]
      change ∑ q ∈ multiIndexTriplesLE m n N,
          schwartzTorusSeminorm m n q.1 q.2.1 q.2.2 (L f) ≤
        (∑ q ∈ multiIndexTriplesLE m n N, C_fn q) * gradedSeminorm m n Mmax f
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have hq_le :=
        (mulTempGrowth_seminorm_bound hg q.1 q.2.1 q.2.2).choose_spec.choose_spec.2
      have hq0 : 0 ≤ C_fn q :=
        (mulTempGrowth_seminorm_bound hg q.1 q.2.1 q.2.2).choose_spec.choose_spec.1
      have hsem : schwartzTorusSeminorm m n q.1 q.2.1 q.2.2 (L f) ≤
          C_fn q * gradedSeminorm m n (M_fn q) f := by
        refine schwartzTorusSeminorm_le_bound _ _ _ _
          (mul_nonneg hq0 (apply_nonneg _ _)) fun t x ↦ hq_le f t x
      exact hsem.trans (mul_le_mul_of_nonneg_left
        (gradedSeminorm_mono (Finset.le_sup (f := M_fn) hq) f) hq0)⟩

@[simp, grind =]
theorem mulTempGrowthCLM_apply {m n : ℕ} (g : Torus m × Euclid n → ℂ)
    (hg : IsUniformTempGrowthSmooth g) (f : TorusEuclidSchwartz m n) (p : Torus m × Euclid n) :
    mulTempGrowthCLM g hg f p = g p * f p := rfl

@[simp]
theorem mulTempGrowthCLM_one {m n : ℕ} :
    mulTempGrowthCLM (1 : Torus m × Euclid n → ℂ) (isUniformTempGrowthSmooth_const 1) =
      ContinuousLinearMap.id ℂ (TorusEuclidSchwartz m n) := by
  ext f p; simp

theorem mulTempGrowthCLM_add {m n : ℕ} {g₁ g₂ : Torus m × Euclid n → ℂ}
    (hg₁ : IsUniformTempGrowthSmooth g₁) (hg₂ : IsUniformTempGrowthSmooth g₂) :
    mulTempGrowthCLM (g₁ + g₂) (hg₁.add hg₂) =
      mulTempGrowthCLM g₁ hg₁ + mulTempGrowthCLM g₂ hg₂ := by
  ext f p; simp [add_mul]

theorem mulTempGrowthCLM_mul {m n : ℕ} {g₁ g₂ : Torus m × Euclid n → ℂ}
    (hg₁ : IsUniformTempGrowthSmooth g₁) (hg₂ : IsUniformTempGrowthSmooth g₂) :
    mulTempGrowthCLM (g₁ * g₂) (hg₁.mul hg₂) =
      (mulTempGrowthCLM g₁ hg₁).comp (mulTempGrowthCLM g₂ hg₂) := by
  ext f p; simp [mul_assoc]

theorem pderivT_mulTempGrowthCLM {m n : ℕ} {g : Torus m × Euclid n → ℂ}
    (hg : IsUniformTempGrowthSmooth g) (i : Fin m) (f : TorusEuclidSchwartz m n) :
    pderivTCLM m n i (mulTempGrowthCLM g hg f) =
      mulTempGrowthCLM (pderivT i g) (hg.pderivT i) f +
        mulTempGrowthCLM g hg (pderivTCLM m n i f) := by
  ext p
  simp only [pderivTCLM_apply, mulTempGrowthCLM_apply, add_apply]
  exact pderivT_mul_apply hg.smooth f.smooth i p

theorem pderivX_mulTempGrowthCLM {m n : ℕ} {g : Torus m × Euclid n → ℂ}
    (hg : IsUniformTempGrowthSmooth g) (j : Fin n) (f : TorusEuclidSchwartz m n) :
    pderivXCLM m n j (mulTempGrowthCLM g hg f) =
      mulTempGrowthCLM (pderivX j g) (hg.pderivX j) f +
        mulTempGrowthCLM g hg (pderivXCLM m n j f) := by
  ext p
  simp only [pderivXCLM_apply, mulTempGrowthCLM_apply, add_apply]
  exact pderivX_mul_apply hg.smooth f.smooth j p

theorem hasDerivAt_pderivT_cover {m n : ℕ} {g : Torus m × Euclid n → ℂ}
    (hg : IsSmoothTorusEuclid g) (i : Fin m) (τ : Fin m → ℝ) (x : Euclid n) :
    HasDerivAt (fun s : ℝ ↦ liftTorusEuclid g ((τ, x) + s • torusCoverBasis i))
      (pderivT i g (torusMk τ, x)) 0 := by
  have h1 : HasFDerivAt (liftTorusEuclid g) (fderiv ℝ (liftTorusEuclid g) (τ, x)) (τ, x) :=
    ((hg.differentiable (by simp)) (τ, x)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ (τ, x) + s • torusCoverBasis (n := n) i)
      (torusCoverBasis i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (torusCoverBasis (n := n) i)).const_add (τ, x)
  have hcomp : HasDerivAt (fun s : ℝ ↦ liftTorusEuclid g ((τ, x) + s • torusCoverBasis i))
      (fderiv ℝ (liftTorusEuclid g) (τ, x) (torusCoverBasis i)) 0 :=
    h1.comp_hasDerivAt_of_eq 0 h2 (by simp)
  have heq := liftTorusEuclid_pderivT_eq_fderiv hg i (τ, x)
  rw [liftTorusEuclid_apply] at heq
  simpa [heq] using hcomp

theorem hasDerivAt_pderivX_cover {m n : ℕ} {g : Torus m × Euclid n → ℂ}
    (hg : IsSmoothTorusEuclid g) (j : Fin n) (τ : Fin m → ℝ) (x : Euclid n) :
    HasDerivAt (fun s : ℝ ↦ liftTorusEuclid g ((τ, x) + s • euclidCoverBasis j))
      (pderivX j g (torusMk τ, x)) 0 := by
  have h1 : HasFDerivAt (liftTorusEuclid g) (fderiv ℝ (liftTorusEuclid g) (τ, x)) (τ, x) :=
    ((hg.differentiable (by simp)) (τ, x)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ (τ, x) + s • euclidCoverBasis (m := m) j)
      (euclidCoverBasis j) 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const (euclidCoverBasis (m := m) j)).const_add (τ, x)
  have hcomp : HasDerivAt (fun s : ℝ ↦ liftTorusEuclid g ((τ, x) + s • euclidCoverBasis j))
      (fderiv ℝ (liftTorusEuclid g) (τ, x) (euclidCoverBasis j)) 0 :=
    h1.comp_hasDerivAt_of_eq 0 h2 (by simp)
  have heq := liftTorusEuclid_pderivX_eq_fderiv hg j (τ, x)
  rw [liftTorusEuclid_apply] at heq
  simpa [heq] using hcomp

end

end Papers.arxiv_2306_15578
