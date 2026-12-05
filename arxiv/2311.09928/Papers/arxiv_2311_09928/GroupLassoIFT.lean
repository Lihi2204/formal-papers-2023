module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarice Poon, Gabriel Peyré,
   "Super-resolved Lasso", arXiv:2311.09928v1, https://arxiv.org/abs/2311.09928v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09928.GroupLassoWoodbury

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Connected.Clopen

/-!
# Implicit Function Theorem, Derivative Limits, and Ray Continuation for Group-Lasso

Strict Fréchet differentiability of the group-Lasso solution branch `g(λ, w)` on the conic
low-noise region `0 < λ ≤ c`, `‖w‖ ≤ c λ`, existence of the derivative limits `∂_w g`, `∂_λ g`,
and `Dg` as `(λ, w) → (0, 0)` within the cone, Fréchet differentiability at `(0, 0)` within the
closed cone, and maximal rectangular KKT continuation along vertical and horizontal rays for
arbitrary real Hilbert spaces `H`.

## Main declarations

- `conicRegion`, `conicRegionZero`, `kktBox`: conic low-noise regions and open continuation box.
- `thm_group_IFT`: Theorem 1 and the unnumbered derivative-limit lemma, giving a strictly Fréchet
  differentiable solution branch `g` on `conicRegion c` with unique minimizer recovery, exact
  support `I`, uniform derivative bound, linear Lipschitz bound, and derivative limits at `(0, 0)`.
- `lem_group_IFT_deriv_limits`: standalone unnumbered Lemma 1 giving existence and conic
  `(λ, w) → (0, 0)` limits of `∂_w g` (`fderiv`) and `∂_λ g` (`deriv`) on `conicRegion c`.
- `exists_kktBall_bound`: existence of `(c_N, C_N)` depending only on `(Γ_I, z^*_I)` ensuring
  block nonvanishing, `(N)`, and uniform bound on `kktSolFDeriv`.
- `kktContinuation_of_bound`, `kktContinuation_exists`: maximal `C¹` KKT continuation on
  `kktBox (min c_N (c_N / (4 * C_N)))` extending the Theorem 1 branch.

## Source correspondence

- `arXiv:2311.09928`, Section 3 (`sections/sparsitency-group-lasso.tex`): Theorem 1
  (`thm:group_IFT`, lines 142–180) and the unnumbered derivative-limit lemma (lines 183–243).
- `arXiv:2311.09928`, Section 4.3 (`sections/sparsitency-discretized.tex`, lines 135–164):
  maximal KKT continuation along vertical and horizontal rays.
-/

namespace Papers.arxiv_2311_09928

open scoped RealInnerProductSpace Topology

public section

variable {ι : Type*} {n : ι → ℕ}

/-! ### Conic Regions and Continuation Box -/

section Regions

variable {H : Type*} [NormedAddCommGroup H]

/-- Conic low-noise parameter region `{(λ, w) | 0 < λ ≤ c ∧ ‖w‖ ≤ c λ}` on which the group-Lasso
solution is unique, supported on `I`, and strictly Fréchet differentiable. -/
def conicRegion (c : ℝ) : Set (ℝ × H) :=
  {p : ℝ × H | 0 < p.1 ∧ p.1 ≤ c ∧ ‖p.2‖ ≤ c * p.1}

@[simp]
lemma mem_conicRegion {c : ℝ} {p : ℝ × H} :
    p ∈ conicRegion c ↔ 0 < p.1 ∧ p.1 ≤ c ∧ ‖p.2‖ ≤ c * p.1 := by
  rfl

/-- Closed-at-origin conic region `{(λ, w) | 0 ≤ λ ≤ c ∧ ‖w‖ ≤ c λ}` containing `(0, 0)`. -/
def conicRegionZero (c : ℝ) : Set (ℝ × H) :=
  {p : ℝ × H | 0 ≤ p.1 ∧ p.1 ≤ c ∧ ‖p.2‖ ≤ c * p.1}

@[simp]
lemma mem_conicRegionZero {c : ℝ} {p : ℝ × H} :
    p ∈ conicRegionZero c ↔ 0 ≤ p.1 ∧ p.1 ≤ c ∧ ‖p.2‖ ≤ c * p.1 := by
  rfl

lemma zero_mem_conicRegionZero {c : ℝ} (hc : 0 ≤ c) :
    ((0 : ℝ), (0 : H)) ∈ conicRegionZero c := by
  simp [hc]

lemma conicRegion_subset_conicRegionZero (c : ℝ) :
    (conicRegion c : Set (ℝ × H)) ⊆ conicRegionZero c :=
  fun _ hp ↦ ⟨le_of_lt hp.1, hp.2.1, hp.2.2⟩

lemma conicRegion_mono {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    (conicRegion c₁ : Set (ℝ × H)) ⊆ conicRegion c₂ := fun _ hp ↦
  ⟨hp.1, le_trans hp.2.1 hc, le_trans hp.2.2 (mul_le_mul_of_nonneg_right hc (le_of_lt hp.1))⟩

/-- Open rectangular parameter box `{(λ, w) | 0 < λ < r ∧ ‖w‖ < r}` for KKT continuation. -/
def kktBox (r : ℝ) : Set (ℝ × H) :=
  {p : ℝ × H | 0 < p.1 ∧ p.1 < r ∧ ‖p.2‖ < r}

@[simp]
lemma mem_kktBox {r : ℝ} {p : ℝ × H} :
    p ∈ kktBox r ↔ 0 < p.1 ∧ p.1 < r ∧ ‖p.2‖ < r := by
  rfl

lemma isOpen_kktBox (r : ℝ) : IsOpen (kktBox r : Set (ℝ × H)) := by
  have hEq : (kktBox r : Set (ℝ × H)) =
      {p : ℝ × H | 0 < p.1} ∩ ({p : ℝ × H | p.1 < r} ∩ {p : ℝ × H | ‖p.2‖ < r}) := by
    ext p; simp
  rw [hEq]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const))

private lemma norm_kktContinuation_sub_le_two_mul {E : Type*} [NormedAddCommGroup E] {x y : E}
    {C lam : ℝ} {w : H} (hC : 0 ≤ C) (hw : ‖w‖ ≤ lam) (h : ‖x - y‖ ≤ C * (lam + ‖w‖)) :
    ‖x - y‖ ≤ 2 * C * lam := by
  nlinarith

private lemma ray_mem_conicRegion [NormedSpace ℝ H] {c : ℝ} {p : ℝ × H} (hp : p ∈ conicRegion c)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : (t * p.1, t • p.2) ∈ conicRegion c := by
  refine ⟨mul_pos ht.1 hp.1, ?_, ?_⟩
  · nlinarith [ht.2, hp.1, hp.2.1]
  · rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht.1)]
    nlinarith [ht.1, hp.2.2]

private lemma hasDerivAt_ray [NormedSpace ℝ H] (p : ℝ × H) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s * p.1, s • p.2)) p t := by
  have h : HasDerivAt (fun s : ℝ ↦ s • p) p t := by simpa using (hasDerivAt_id t).smul_const p
  exact h

private lemma tendsto_ray_nhdsWithin_conicRegion [NormedSpace ℝ H] {c : ℝ} {p : ℝ × H}
    (hp : p ∈ conicRegion c) :
    Filter.Tendsto (fun t : ℝ ↦ (t * p.1, t • p.2))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (nhdsWithin ((0 : ℝ), (0 : H)) (conicRegion c)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun t : ℝ ↦ (t * p.1, t • p.2)) :=
      (continuous_id.mul continuous_const).prodMk (continuous_id.smul continuous_const)
    have h0 : ((0 : ℝ) * p.1, (0 : ℝ) • p.2) = ((0 : ℝ), (0 : H)) := by simp
    rw [← h0]; exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht using ray_mem_conicRegion hp ht

private lemma ray_norm_sub_le_of_deriv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {y₀ : E} {M : ℝ}
    (hf_lim : Filter.Tendsto f (𝓝[Set.Ioi (0 : ℝ)] 0) (nhds y₀))
    (hf_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf_bound : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖f' t‖ ≤ M) :
    ‖f 1 - y₀‖ ≤ M := by
  have hbound_eps : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ‖f 1 - f ε‖ ≤ M * (1 - ε) := fun ε hε ↦ by
    have hsub : Set.Icc ε 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun t ht ↦ ⟨lt_of_lt_of_le hε.1 ht.1, ht.2⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hε.2)] using
      (convex_Icc ε 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht ↦ (hf_deriv t (hsub ht)).hasDerivWithinAt) (fun t ht ↦ hf_bound t (hsub ht))
        (Set.left_mem_Icc.mpr hε.2) (Set.right_mem_Icc.mpr hε.2)
  have h0 : Filter.Tendsto (fun ε : ℝ ↦ ε) (𝓝[Set.Ioi (0 : ℝ)] 0) (nhds 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hf_lim).norm
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub h0).const_mul M) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε using hbound_eps ε hε

end Regions

/-! ### Local Implicit Function Theorem for the Restricted KKT Map -/

section LocalIFT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma kktFDeriv_eq_add_linearizedGroupOp
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι)
    (z : GroupSubspace n I) (lam : ℝ) (dp : ℝ × H) (dz : GroupSubspace n I) :
    kktFDeriv Γ I z lam (dp, dz) =
      linearizedGroupOp Γ I z lam dz + kktFDeriv Γ I z lam (dp, 0) := by
  rcases dp with ⟨dlam, dw⟩
  simp only [kktFDeriv_apply, map_zero, zero_sub]; abel

private noncomputable def kktAugDerivEquiv
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι}
    {z : GroupSubspace n I} {lam : ℝ}
    (hinv : (linearizedGroupOp Γ I z lam).IsInvertible) :
    ((ℝ × H) × GroupSubspace n I) ≃L[ℝ] ((ℝ × H) × GroupSubspace n I) :=
  let Lz := linearizedGroupOp Γ I z lam
  let Lp := (kktFDeriv Γ I z lam).comp (ContinuousLinearMap.inl ℝ (ℝ × H) (GroupSubspace n I))
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ (ℝ × H) (GroupSubspace n I)).prod (kktFDeriv Γ I z lam))
    ((ContinuousLinearMap.fst ℝ (ℝ × H) (GroupSubspace n I)).prod
      (Lz.inverse.comp (ContinuousLinearMap.snd ℝ (ℝ × H) (GroupSubspace n I) -
        Lp.comp (ContinuousLinearMap.fst ℝ (ℝ × H) (GroupSubspace n I)))))
    (fun ⟨dp, dz⟩ ↦ Prod.ext rfl <| by
      change Lz.inverse (kktFDeriv Γ I z lam (dp, dz) - kktFDeriv Γ I z lam (dp, 0)) = dz
      rw [kktFDeriv_eq_add_linearizedGroupOp, add_sub_cancel_right]
      exact hinv.inverse_apply_self dz)
    (fun ⟨dp, dr⟩ ↦ Prod.ext rfl <| by
      change kktFDeriv Γ I z lam (dp, Lz.inverse (dr - kktFDeriv Γ I z lam (dp, 0))) = dr
      rw [kktFDeriv_eq_add_linearizedGroupOp, hinv.self_apply_inverse, sub_add_cancel])

private lemma exists_local_kkt_branch [Fintype ι]
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    {p₀ : ℝ × H} (hlam₀ : 0 < p₀.1) {z₀ : GroupSubspace n I}
    (hz₀ : ∀ i : I, z₀ i ≠ 0) (hN₀ : SatisfiesNullspaceCondition Γ I (extendByZero I z₀))
    (hkkt₀ : kktMap Γ I zStar (p₀, z₀) = 0) :
    ∃ h : ℝ × H → GroupSubspace n I, ∃ δ > 0, ∃ η > 0,
      h p₀ = z₀ ∧
      ContinuousOn h (Metric.ball p₀ δ) ∧
      HasStrictFDerivAt h (kktSolFDeriv Γ I z₀ p₀.1) p₀ ∧
      (∀ p ∈ Metric.ball p₀ δ, kktMap Γ I zStar (p, h p) = 0 ∧ h p ∈ Metric.ball z₀ η) ∧
      (∀ p ∈ Metric.ball p₀ δ, ∀ z ∈ Metric.ball z₀ η,
        kktMap Γ I zStar (p, z) = 0 → z = h p) := by
  let e := kktAugDerivEquiv Γ (linearizedGroupOp_isInvertible Γ hz₀ hN₀ hlam₀)
  let Φ : (ℝ × H) × GroupSubspace n I → (ℝ × H) × GroupSubspace n I :=
    fun x ↦ (x.1, kktMap Γ I zStar x)
  have hΦ : HasStrictFDerivAt Φ (e : _ →L[ℝ] _) (p₀, z₀) :=
    hasStrictFDerivAt_fst.prodMk (hasStrictFDerivAt_kktMap Γ I zStar hz₀)
  let Ψ := hΦ.toOpenPartialHomeomorph Φ
  let Φinv := hΦ.localInverse Φ e (p₀, z₀)
  let h : ℝ × H → GroupSubspace n I := fun p ↦ (Φinv (p, 0)).2
  have hΦ_p₀ : Φ (p₀, z₀) = (p₀, 0) := Prod.ext rfl hkkt₀
  have hh_p₀ : h p₀ = z₀ := by
    dsimp only [h, Φinv]; rw [← hΦ_p₀, hΦ.localInverse_apply_image]
  have hderiv : HasStrictFDerivAt h (kktSolFDeriv Γ I z₀ p₀.1) p₀ := by
    have h_inl : HasStrictFDerivAt (fun p : ℝ × H ↦ (p, (0 : GroupSubspace n I)))
        (ContinuousLinearMap.inl ℝ (ℝ × H) (GroupSubspace n I)) p₀ :=
      (hasStrictFDerivAt_id p₀).prodMk (hasStrictFDerivAt_const (0 : GroupSubspace n I) p₀)
    have h_inv : HasStrictFDerivAt Φinv (e.symm : _ →L[ℝ] _) (p₀, 0) := by
      rw [← hΦ_p₀]; exact hΦ.to_localInverse
    have h_comp := hasStrictFDerivAt_snd.comp p₀ (h_inv.comp p₀ h_inl)
    have hL : (ContinuousLinearMap.snd ℝ (ℝ × H) (GroupSubspace n I)).comp
        ((e.symm : _ →L[ℝ] _).comp (ContinuousLinearMap.inl ℝ (ℝ × H) (GroupSubspace n I))) =
        kktSolFDeriv Γ I z₀ p₀.1 := by
      rw [← kktSolFDeriv_eq_neg_inverse_comp_inl Γ hlam₀ hz₀ hN₀ hkkt₀]
      apply ContinuousLinearMap.ext; intro dp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.coe_snd', neg_apply, kktFDeriv_comp_inr]
      change (linearizedGroupOp Γ I z₀ p₀.1).inverse (0 - kktFDeriv Γ I z₀ p₀.1 (dp, 0)) =
        -((linearizedGroupOp Γ I z₀ p₀.1).inverse (kktFDeriv Γ I z₀ p₀.1 (dp, 0)))
      rw [zero_sub, map_neg]
    rwa [hL] at h_comp
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hΦ.eventually_left_inverse
  obtain ⟨r₂, hr₂_pos, hr₂⟩ :=
    Metric.eventually_nhds_iff.mp (hΦ_p₀ ▸ hΦ.eventually_right_inverse)
  obtain ⟨r₃, hr₃_pos, hr₃⟩ := Metric.isOpen_iff.mp Ψ.open_target (p₀, 0)
    (hΦ_p₀ ▸ hΦ.image_mem_toOpenPartialHomeomorph_target)
  obtain ⟨r₄, hr₄_pos, hr₄⟩ :=
    Metric.continuousAt_iff.mp hderiv.continuousAt (r₁ / 2) (by positivity)
  set η : ℝ := r₁ / 2
  set δ : ℝ := min (min (r₁ / 2) r₂) (min r₃ r₄)
  refine ⟨h, δ, lt_min (lt_min (by positivity) hr₂_pos) (lt_min hr₃_pos hr₄_pos), η,
    by positivity, hh_p₀, ?_, hderiv, ?_, ?_⟩
  · intro p hp
    have hmem_t : (p, (0 : GroupSubspace n I)) ∈ Ψ.target := hr₃ <| by
      simpa [Prod.dist_eq] using
        lt_of_lt_of_le (Metric.mem_ball.mp hp) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hcont_inv : ContinuousAt Φinv (p, 0) := by
      rw [show Φinv = Ψ.symm from hΦ.localInverse_def]; exact Ψ.symm.continuousAt hmem_t
    exact (continuous_snd.continuousAt.comp
      (ContinuousAt.comp (f := fun q : ℝ × H ↦ (q, (0 : GroupSubspace n I))) hcont_inv
        (continuousAt_id.prodMk continuousAt_const))).continuousWithinAt
  · intro p hp
    have hp' : dist p p₀ < δ := Metric.mem_ball.mp hp
    have hΦ_eq : Φ (Φinv (p, 0)) = (p, 0) := hr₂ <| by
      simpa [Prod.dist_eq] using
        lt_of_lt_of_le hp' (le_trans (min_le_left _ _) (min_le_right _ _))
    refine ⟨?_, ?_⟩
    · have hpair : (p, h p) = Φinv (p, 0) := Prod.ext (congrArg Prod.fst hΦ_eq).symm rfl
      rw [hpair]; exact congrArg Prod.snd hΦ_eq
    · rw [Metric.mem_ball, ← hh_p₀]
      exact hr₄ (lt_of_lt_of_le hp' (le_trans (min_le_right _ _) (min_le_right _ _)))
  · intro p hp z hz hkkt_z
    have hpair_dist : dist (p, z) (p₀, z₀) < r₁ := by
      rw [Prod.dist_eq]
      exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hp)
        (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by linarith))))
        (lt_trans (Metric.mem_ball.mp hz) (by dsimp [η]; linarith))
    have hleft := hr₁ hpair_dist
    rw [show Φ (p, z) = (p, 0) from Prod.ext rfl hkkt_z] at hleft
    exact (congrArg Prod.snd hleft).symm

end LocalIFT

/-! ### Theorem 1 and Unnumbered Derivative-Limit Lemma -/

section Theorem1

variable [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma kktMap_eq_zero_of_isGroupLassoMinimizer
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    (hSupp : groupSupport zStar = I) {lam : ℝ} (hlam : 0 < lam) {w : H} {z : GroupSpace n}
    (hmin : IsGroupLassoMinimizer Γ (groupOp Γ zStar + w) lam z) (hzSupp : groupSupport z = I) :
    kktMap Γ I zStar ((lam, w), restrictToSupport I z) = 0 := by
  obtain ⟨hkkt1, _⟩ := (isGroupLassoSubgrad_iff z _).mp
    ((isGroupLassoMinimizer_iff_kkt Γ (groupOp Γ zStar + w) hlam z).mp hmin)
  have hGzStar : groupOpRestrict Γ I (restrictToSupport I zStar) = groupOp Γ zStar := by
    rw [← groupOp_extendByZero, extendByZero_restrictToSupport_of_support_subset hSupp.subset]
  have hGz : groupOpRestrict Γ I (restrictToSupport I z) = groupOp Γ z := by
    rw [← groupOp_extendByZero, extendByZero_restrictToSupport_of_support_subset hzSupp.subset]
  rw [kktMap_apply, gramRestrict_apply, gramRestrict_apply, hGz, hGzStar]
  ext i k
  have hzi : z i.1 ≠ 0 := mem_groupSupport.mp (hzSupp.symm ▸ i.2)
  have hsign : (Γ i.1).adjoint (lam⁻¹ • (groupOp Γ zStar + w - groupOp Γ z)) = groupSign z i.1 := by
    simpa only [groupOp_adjoint_apply] using hkkt1 i.1 hzi
  have hlin : (Γ i.1).adjoint (groupOp Γ z) - (Γ i.1).adjoint (groupOp Γ zStar) -
      (Γ i.1).adjoint w + lam • groupSign z i.1 = 0 := by
    have hsmul : lam • (Γ i.1).adjoint (lam⁻¹ • (groupOp Γ zStar + w - groupOp Γ z)) =
        (Γ i.1).adjoint (groupOp Γ zStar) + (Γ i.1).adjoint w - (Γ i.1).adjoint (groupOp Γ z) := by
      rw [map_smul, smul_smul, mul_inv_cancel₀ (ne_of_gt hlam), one_smul, map_sub, map_add]
    rw [hsign] at hsmul; rw [hsmul]; abel
  simpa only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
    groupOpRestrict_adjoint_apply, groupSignOn_restrictToSupport, restrictToSupport_apply] using
    congrArg (fun v : EuclideanSpace ℝ (Fin (n i.1)) ↦ v k) hlin

private lemma isGroupLassoMinimizer_of_kktMap_and_strictDual
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    (hSupp : groupSupport zStar = I) {lam : ℝ} (hlam : 0 < lam) {w : H}
    {z : GroupSubspace n I} (hkkt : kktMap Γ I zStar ((lam, w), z) = 0)
    (hout : ∀ i ∉ I,
      ‖(Γ i).adjoint (lam⁻¹ • (groupOp Γ zStar + w - groupOpRestrict Γ I z))‖ ≤ 1) :
    IsGroupLassoMinimizer Γ (groupOp Γ zStar + w) lam (extendByZero I z) := by
  rw [isGroupLassoMinimizer_iff_kkt Γ (groupOp Γ zStar + w) hlam, isGroupLassoSubgrad_iff,
    groupOp_extendByZero]
  set p : H := lam⁻¹ • (groupOp Γ zStar + w - groupOpRestrict Γ I z)
  have hGzStar : groupOpRestrict Γ I (restrictToSupport I zStar) = groupOp Γ zStar := by
    rw [← groupOp_extendByZero, extendByZero_restrictToSupport_of_support_subset hSupp.subset]
  have h_in : ∀ i : I, (Γ i.1).adjoint p = groupSign (extendByZero I z) i.1 := fun i ↦ by
    have h0 := congrArg (fun v : GroupSubspace n I ↦ v i) hkkt
    simp only [kktMap_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
      gramRestrict_apply, groupOpRestrict_adjoint_apply, hGzStar] at h0
    have hsub : (Γ i.1).adjoint (groupOp Γ zStar + w - groupOpRestrict Γ I z) =
        lam • groupSignOn z i := by
      rw [map_sub, map_add]; ext k
      have hk := congrArg (fun v : EuclideanSpace ℝ (Fin (n i.1)) ↦ v k) h0
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul] at hk ⊢
      linarith
    have hp_i : (Γ i.1).adjoint p = groupSignOn z i := by
      dsimp only [p]
      rw [map_smul, hsub, smul_smul, inv_mul_cancel₀ (ne_of_gt hlam), one_smul]
    rw [hp_i]; simp [groupSignOn_apply, groupSign_apply, i.2]
  refine ⟨fun i hzi ↦ ?_, fun i ↦ ?_⟩
  · have hi : i ∈ I := by by_contra hnot; exact hzi (extendByZero_apply_of_not_mem z hnot)
    rw [groupOp_adjoint_apply]; exact h_in ⟨i, hi⟩
  · rw [groupOp_adjoint_apply]
    by_cases hi : i ∈ I
    · rw [h_in ⟨i, hi⟩]; exact norm_groupSign_apply_le _ i
    · exact hout i hi

private lemma exists_pos_strictDual_conic
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    (hSupp : groupSupport zStar = I) (hIC : SatisfiesIC Γ I zStar) :
    ∃ c₁ > 0, ∀ p ∈ conicRegion c₁,
      ∀ i ∉ I, ‖(Γ i).adjoint (dualSolution Γ (groupOp Γ zStar + p.2) p.1)‖ < 1 := by
  obtain ⟨_, hIC2⟩ := (satisfiesIC_iff Γ I zStar).mp hIC
  set p₀ : H := preCertificate Γ I zStar
  have hIC_gap : ∃ ρ > 0, ∀ i ∉ I, ‖(Γ i).adjoint p₀‖ + ρ < 1 := by
    classical
    set Ic : Finset ι := Finset.univ.filter (fun i ↦ i ∉ I)
    by_cases hIc : Ic.Nonempty
    · obtain ⟨i₀, hi₀_mem, hi₀_max⟩ :=
        Finset.exists_max_image Ic (fun i ↦ ‖(Γ i).adjoint p₀‖) hIc
      have hi₀_not : i₀ ∉ I := (Finset.mem_filter.mp hi₀_mem).2
      refine ⟨(1 - ‖(Γ i₀).adjoint p₀‖) / 2, by linarith [hIC2 i₀ hi₀_not], fun i hi ↦ ?_⟩
      linarith [hIC2 i₀ hi₀_not, hi₀_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)]
    · exact ⟨1, zero_lt_one, fun i hi ↦
        (hIc ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩).elim⟩
  obtain ⟨ρ, hρ_pos, hρ_gap⟩ := hIC_gap
  set M : ℝ := (∑ i : ι, ‖(Γ i).adjoint‖) + 1
  have hM_pos : 0 < M :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ norm_nonneg _) one_pos
  obtain ⟨δp, hδp_pos, hδp_close⟩ :=
    (Metric.tendsto_nhdsWithin_nhds.mp (tendsto_dualSolution_nhdsWithin_zero Γ hSupp hIC))
      (ρ / (2 * M)) (by positivity)
  refine ⟨min (ρ / (2 * M)) (δp / 2), lt_min (by positivity) (by positivity), fun p hp i hi ↦ ?_⟩
  have hp_close : ‖dualSolution Γ (groupOp Γ zStar + p.2) p.1 - p₀‖ < ρ / M := by
    have h1 : ‖dualSolution Γ (groupOp Γ zStar + p.2) p.1 -
        dualSolution Γ (groupOp Γ zStar) p.1‖ ≤ ρ / (2 * M) :=
      le_trans (by simpa [add_sub_cancel_left] using
        norm_dualSolution_sub_le Γ (groupOp Γ zStar + p.2) (groupOp Γ zStar) hp.1)
        (le_trans ((div_le_iff₀ hp.1).mpr hp.2.2) (min_le_left _ _))
    have h2 : ‖dualSolution Γ (groupOp Γ zStar) p.1 - p₀‖ < ρ / (2 * M) := by
      have hd : dist p.1 0 < δp := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hp.1]
        linarith [le_trans hp.2.1 (min_le_right (ρ / (2 * M)) (δp / 2))]
      simpa only [dist_eq_norm] using hδp_close hp.1 hd
    have htri := norm_add_le
      (dualSolution Γ (groupOp Γ zStar + p.2) p.1 - dualSolution Γ (groupOp Γ zStar) p.1)
      (dualSolution Γ (groupOp Γ zStar) p.1 - p₀)
    rw [sub_add_sub_cancel] at htri
    have hhalf : ρ / (2 * M) + ρ / (2 * M) = ρ / M := by field_simp [ne_of_gt hM_pos]; ring
    linarith
  have hle_M : ‖(Γ i).adjoint‖ ≤ M := by
    have := Finset.single_le_sum (f := fun j : ι ↦ ‖(Γ j).adjoint‖)
      (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
    linarith
  have hstep : ‖(Γ i).adjoint (dualSolution Γ (groupOp Γ zStar + p.2) p.1) -
      (Γ i).adjoint p₀‖ ≤ ρ := by
    rw [← map_sub]
    calc ‖(Γ i).adjoint (dualSolution Γ (groupOp Γ zStar + p.2) p.1 - p₀)‖
        ≤ ‖(Γ i).adjoint‖ * ‖dualSolution Γ (groupOp Γ zStar + p.2) p.1 - p₀‖ :=
          (Γ i).adjoint.le_opNorm _
      _ ≤ M * (ρ / M) := mul_le_mul hle_M (le_of_lt hp_close) (norm_nonneg _) (le_of_lt hM_pos)
      _ = ρ := mul_div_cancel₀ ρ (ne_of_gt hM_pos)
  have htri := norm_add_le ((Γ i).adjoint p₀)
    ((Γ i).adjoint (dualSolution Γ (groupOp Γ zStar + p.2) p.1) - (Γ i).adjoint p₀)
  rw [add_sub_cancel] at htri
  linarith [hρ_gap i hi]

/-- **Theorem 1** (`thm:group_IFT`) and unnumbered derivative-limit lemma: under `(N)` and `(IC)`,
there exist `c > 0`, `C > 0`, and a map `g : ℝ × H → GroupSubspace n I` with `g (0, 0) = z^*_I`
such that on the conic region `conicRegion c = {(λ, w) | 0 < λ ≤ c ∧ ‖w‖ ≤ c λ}`,
`extendByZero I (g (λ, w))` is the unique group-Lasso minimizer with exact support `I`, `g` is
strictly Fréchet differentiable with derivative `kktSolFDeriv Γ I (g (λ, w)) λ` bounded by `C`,
satisfies `‖g (λ, w) - z^*_I‖ ≤ C (λ + ‖w‖)`, has derivative limits `∂_w g`, `∂_λ g`, and `Dg`
as `(λ, w) → (0, 0)` within `conicRegion c`, and is Fréchet differentiable at `(0, 0)` within
`conicRegionZero c`. -/
theorem thm_group_IFT (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    {I : Finset ι} {zStar : GroupSpace n} (hSupp : groupSupport zStar = I)
    (hN : SatisfiesNullspaceCondition Γ I zStar) (hIC : SatisfiesIC Γ I zStar) :
    ∃ c > 0, ∃ C > 0, ∃ g : ℝ × H → GroupSubspace n I,
      g (0, 0) = restrictToSupport I zStar ∧
      (∀ p ∈ conicRegion c,
        IsGroupLassoMinimizer Γ (groupOp Γ zStar + p.2) p.1 (extendByZero I (g p)) ∧
        (∀ z : GroupSpace n, IsGroupLassoMinimizer Γ (groupOp Γ zStar + p.2) p.1 z →
          z = extendByZero I (g p)) ∧
        groupSupport (extendByZero I (g p)) = I ∧
        SatisfiesNullspaceCondition Γ I (extendByZero I (g p)) ∧
        kktMap Γ I zStar (p, g p) = 0 ∧
        HasStrictFDerivAt g (kktSolFDeriv Γ I (g p) p.1) p ∧
        ‖kktSolFDeriv Γ I (g p) p.1‖ ≤ C ∧
        ‖g p - restrictToSupport I zStar‖ ≤ C * (p.1 + ‖p.2‖)) ∧
      Filter.Tendsto g (nhdsWithin (0, 0) (conicRegion c)) (nhds (restrictToSupport I zStar)) ∧
      Filter.Tendsto (fun p ↦ dwOp Γ I (g p) p.1)
        (nhdsWithin (0, 0) (conicRegion c)) (nhds (dwOp Γ I (restrictToSupport I zStar) 0)) ∧
      Filter.Tendsto (fun p ↦ dlamVec Γ I (g p) p.1)
        (nhdsWithin (0, 0) (conicRegion c)) (nhds (dlamVec Γ I (restrictToSupport I zStar) 0)) ∧
      Filter.Tendsto (fun p ↦ kktSolFDeriv Γ I (g p) p.1)
        (nhdsWithin (0, 0) (conicRegion c))
        (nhds (kktSolFDeriv Γ I (restrictToSupport I zStar) 0)) ∧
      HasFDerivWithinAt g (kktSolFDeriv Γ I (restrictToSupport I zStar) 0)
        (conicRegionZero c) (0, 0) := by
  classical
  set z₀ : GroupSubspace n I := restrictToSupport I zStar
  have hz₀_ne : ∀ i : I, z₀ i ≠ 0 := fun i ↦ by
    rw [restrictToSupport_apply]; exact mem_groupSupport.mp (hSupp.symm ▸ i.2)
  have hN₀ : SatisfiesNullspaceCondition Γ I (extendByZero I z₀) := by
    rwa [extendByZero_restrictToSupport_of_support_subset hSupp.subset]
  obtain ⟨c₀, hc₀_pos, hstab⟩ := prop_group_spp_stab1 Γ hSupp hN hIC
  obtain ⟨c₁, hc₁_pos, hdual⟩ := exists_pos_strictDual_conic Γ hSupp hIC
  have hex : ∀ p : ℝ × H, p ∈ conicRegion c₀ →
      ∃ z : GroupSpace n, IsGroupLassoMinimizer Γ (groupOp Γ zStar + p.2) p.1 z := fun p hp ↦
    let ⟨⟨z, hz, _⟩, _⟩ := hstab p.1 p.2 hp.1 hp.2.1 ((div_le_iff₀ hp.1).mpr hp.2.2); ⟨z, hz⟩
  let g : ℝ × H → GroupSubspace n I := fun p ↦
    if hp : p ∈ conicRegion c₀ then restrictToSupport I (Classical.choose (hex p hp)) else z₀
  have hg_zero : g (0, 0) = z₀ := by simp [g]
  have hg_core : ∀ p ∈ conicRegion c₀,
      IsGroupLassoMinimizer Γ (groupOp Γ zStar + p.2) p.1 (extendByZero I (g p)) ∧
      (∀ z : GroupSpace n, IsGroupLassoMinimizer Γ (groupOp Γ zStar + p.2) p.1 z →
        z = extendByZero I (g p)) ∧
      groupSupport (extendByZero I (g p)) = I ∧
      SatisfiesNullspaceCondition Γ I (extendByZero I (g p)) ∧
      kktMap Γ I zStar (p, g p) = 0 := fun p hp ↦ by
    obtain ⟨⟨_, _, huniq⟩, hprops⟩ := hstab p.1 p.2 hp.1 hp.2.1 ((div_le_iff₀ hp.1).mpr hp.2.2)
    have hspec := Classical.choose_spec (hex p hp)
    have hpr := hprops _ hspec
    have hgp : g p = restrictToSupport I (Classical.choose (hex p hp)) := by
      dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true hp)]
    have hext : extendByZero I (g p) = Classical.choose (hex p hp) := by
      rw [hgp]; exact extendByZero_restrictToSupport_of_support_subset hpr.2.subset
    refine ⟨hext.symm ▸ hspec, fun z hz ↦ by rw [hext, huniq z hz, ← huniq _ hspec],
      hext.symm ▸ hpr.2, hext.symm ▸ hpr.1, ?_⟩
    rw [hgp]; exact kktMap_eq_zero_of_isGroupLassoMinimizer Γ hSupp hp.1 hspec hpr.2
  have hg_tendsto_c₀ : Filter.Tendsto g (nhdsWithin (0, 0) (conicRegion c₀)) (nhds z₀) := by
    have hext_tendsto : Filter.Tendsto (fun p ↦ extendByZero I (g p))
        (nhdsWithin (0, 0) (conicRegion c₀)) (nhds zStar) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hclose⟩ :=
        forall_minimizer_close_of_satisfiesIC Γ hSupp hN hIC (c := c₀) hε
      refine ⟨δ, hδ, fun p hp hdist ↦ ?_⟩
      have hp1 : p.1 < δ := by
        have h1 : dist p.1 0 < δ := lt_of_le_of_lt (le_max_left _ _) hdist
        rwa [Real.dist_eq, sub_zero, abs_of_pos hp.1] at h1
      rw [dist_eq_norm]
      exact hclose p.1 p.2 _ hp.1 hp1 ((div_le_iff₀ hp.1).mpr hp.2.2) (hg_core p hp).1
    simpa [Function.comp_def, z₀] using
      ((restrictToSupport I).continuous.tendsto zStar).comp hext_tendsto
  set c₂ : ℝ := min (c₀ / 2) c₁
  have hc₂_pos : 0 < c₂ := lt_min (by positivity) hc₁_pos
  have hc₂_le_c₀ : c₂ ≤ c₀ := le_trans (min_le_left _ _) (by linarith)
  have hg_fderiv_c₂ : ∀ p₀ ∈ conicRegion c₂,
      HasStrictFDerivAt g (kktSolFDeriv Γ I (g p₀) p₀.1) p₀ := fun p₀ hp₀ ↦ by
    obtain ⟨hmin₀, _, hsupp₀, hN_p₀, hkkt₀⟩ := hg_core p₀ (conicRegion_mono hc₂_le_c₀ hp₀)
    have hz_ne : ∀ i : I, g p₀ i ≠ 0 := fun i ↦ by
      have hmem : i.1 ∈ groupSupport (extendByZero I (g p₀)) := hsupp₀.symm ▸ i.2
      simpa [extendByZero_apply_of_mem _ i.2] using mem_groupSupport.mp hmem
    obtain ⟨h, δ, hδ_pos, _, _, hh_p₀, hh_cont, hh_deriv, hh_kkt, _⟩ :=
      exists_local_kkt_branch Γ hp₀.1 hz_ne hN_p₀ hkkt₀
    have hcone_open : {p : ℝ × H | 0 < p.1 ∧ p.1 < c₀ ∧ ‖p.2‖ < c₀ * p.1} ∈ 𝓝 p₀ := by
      have hopen : IsOpen {p : ℝ × H | 0 < p.1 ∧ p.1 < c₀ ∧ ‖p.2‖ < c₀ * p.1} := by
        rw [show {p : ℝ × H | 0 < p.1 ∧ p.1 < c₀ ∧ ‖p.2‖ < c₀ * p.1} =
          {p : ℝ × H | 0 < p.1} ∩ ({p : ℝ × H | p.1 < c₀} ∩ {p : ℝ × H | ‖p.2‖ < c₀ * p.1})
          by ext p; simp]
        exact (isOpen_lt continuous_const continuous_fst).inter
          ((isOpen_lt continuous_fst continuous_const).inter
            (isOpen_lt continuous_snd.norm (continuous_const.mul continuous_fst)))
      refine hopen.mem_nhds ⟨hp₀.1, lt_of_le_of_lt hp₀.2.1
        (lt_of_le_of_lt (min_le_left _ _) (by linarith)), ?_⟩
      have : c₂ ≤ c₀ / 2 := min_le_left _ _
      nlinarith [hp₀.1, hp₀.2.2, hc₀_pos]
    let pDual : ℝ × H → H :=
      fun p ↦ p.1⁻¹ • (groupOp Γ zStar + p.2 - groupOpRestrict Γ I (h p))
    have hpDual_cont : ContinuousAt pDual p₀ :=
      (continuous_fst.continuousAt.inv₀ (ne_of_gt hp₀.1)).smul
        ((continuousAt_const.add continuous_snd.continuousAt).sub
          ((groupOpRestrict Γ I).continuous.continuousAt.comp
            (hh_cont.continuousAt (Metric.ball_mem_nhds p₀ hδ_pos))))
    have hpDual_eq : pDual p₀ = dualSolution Γ (groupOp Γ zStar + p₀.2) p₀.1 := by
      rw [dualSolution_eq_of_isGroupLassoMinimizer Γ (groupOp Γ zStar + p₀.2) hp₀.1 hmin₀]
      simp only [pDual, hh_p₀, groupOp_extendByZero]
    have hdual_ev : ∀ᶠ p in 𝓝 p₀, ∀ i ∉ I, ‖(Γ i).adjoint (pDual p)‖ < 1 := by
      have hall : ∀ᶠ p in 𝓝 p₀, ∀ i ∈ (Finset.univ : Finset ι),
          i ∉ I → ‖(Γ i).adjoint (pDual p)‖ < 1 :=
        (Filter.eventually_all_finset (Finset.univ : Finset ι)).mpr fun i _ ↦ by
        by_cases hi : i ∈ I
        · exact Filter.Eventually.of_forall fun _ hnot ↦ absurd hi hnot
        · have hlt : ‖(Γ i).adjoint (pDual p₀)‖ < 1 := by
            rw [hpDual_eq]; exact hdual p₀ (conicRegion_mono (min_le_right _ _) hp₀) i hi
          filter_upwards [(((Γ i).adjoint.continuous.norm.continuousAt).comp hpDual_cont).eventually
            (gt_mem_nhds hlt)] with p hp _ using hp
      filter_upwards [hall] with p hp i hi using hp i (Finset.mem_univ i) hi
    have h_eq : h =ᶠ[𝓝 p₀] g := by
      filter_upwards [Metric.ball_mem_nhds p₀ hδ_pos, hcone_open, hdual_ev]
        with p hp_ball hp_cone hp_dual
      have hmin_h := isGroupLassoMinimizer_of_kktMap_and_strictDual Γ hSupp hp_cone.1
        (hh_kkt p hp_ball).1 fun i hi ↦ le_of_lt (hp_dual i hi)
      have heq_ext :=
        (hg_core p ⟨hp_cone.1, le_of_lt hp_cone.2.1, le_of_lt hp_cone.2.2⟩).2.1 _ hmin_h
      simpa using congrArg (restrictToSupport I) heq_ext
    exact hh_deriv.congr_of_eventuallyEq h_eq
  have hpair_tendsto : Filter.Tendsto (fun p : ℝ × H ↦ (g p, p.1))
      (nhdsWithin (0, 0) (conicRegion c₀)) (nhds (z₀, 0)) :=
    hg_tendsto_c₀.prodMk_nhds (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hfderiv_tendsto_c₀ : Filter.Tendsto (fun p ↦ kktSolFDeriv Γ I (g p) p.1)
      (nhdsWithin (0, 0) (conicRegion c₀)) (nhds (kktSolFDeriv Γ I z₀ 0)) :=
    (continuousAt_kktSolFDeriv Γ hz₀_ne hN₀ le_rfl).tendsto.comp hpair_tendsto
  obtain ⟨δC, hδC_pos, hδC⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hfderiv_tendsto_c₀ 1 zero_lt_one
  set c : ℝ := min c₂ (min (δC / 2) 1)
  have hc_pos : 0 < c := lt_min hc₂_pos (lt_min (by positivity) zero_lt_one)
  have hc_le_c₂ : c ≤ c₂ := min_le_left _ _
  have hc_le_c₀ : c ≤ c₀ := le_trans hc_le_c₂ hc₂_le_c₀
  set C : ℝ := ‖kktSolFDeriv Γ I z₀ 0‖ + 1
  have hC_pos : 0 < C := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  have hbound_c : ∀ p ∈ conicRegion c, ‖kktSolFDeriv Γ I (g p) p.1‖ ≤ C := fun p hp ↦ by
    have hp1 : p.1 < δC := by
      have : c ≤ δC / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith [hp.2.1]
    have hdist : dist p ((0 : ℝ), (0 : H)) < δC := by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs, abs_of_pos hp.1]
      have : c ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
      exact max_lt hp1 (by nlinarith [hp.1, hp.2.2])
    have hnear : ‖kktSolFDeriv Γ I (g p) p.1 - kktSolFDeriv Γ I z₀ 0‖ < 1 := by
      simpa [dist_eq_norm] using hδC (conicRegion_mono hc_le_c₀ hp) hdist
    have htri := norm_add_le (kktSolFDeriv Γ I (g p) p.1 - kktSolFDeriv Γ I z₀ 0)
      (kktSolFDeriv Γ I z₀ 0)
    rw [sub_add_cancel] at htri; linarith
  have hmono_nhds : nhdsWithin ((0 : ℝ), (0 : H)) (conicRegion c) ≤
      nhdsWithin ((0 : ℝ), (0 : H)) (conicRegion c₀) :=
    nhdsWithin_mono _ (conicRegion_mono hc_le_c₀)
  have hg_tendsto := hg_tendsto_c₀.mono_left hmono_nhds
  have hfderiv_tendsto := hfderiv_tendsto_c₀.mono_left hmono_nhds
  have hlip : ∀ p ∈ conicRegion c, ‖g p - z₀‖ ≤ C * (p.1 + ‖p.2‖) := fun p hp ↦ by
    have hnorm_le : ‖g p - z₀‖ ≤ C * ‖p‖ := by
      simpa using ray_norm_sub_le_of_deriv_bound
        (hg_tendsto.comp (tendsto_ray_nhdsWithin_conicRegion hp))
        (fun t ht ↦ ((hg_fderiv_c₂ _ (conicRegion_mono hc_le_c₂
          (ray_mem_conicRegion hp ht))).hasFDerivAt).comp_hasDerivAt t (hasDerivAt_ray p t))
        (fun t ht ↦ le_trans (ContinuousLinearMap.le_opNorm _ _)
          (mul_le_mul_of_nonneg_right (hbound_c _ (ray_mem_conicRegion hp ht)) (norm_nonneg p)))
    have hp_norm : ‖p‖ ≤ p.1 + ‖p.2‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hp.1]
      exact max_le (by linarith [norm_nonneg p.2]) (by linarith [hp.1])
    exact le_trans hnorm_le (mul_le_mul_of_nonneg_left hp_norm (le_of_lt hC_pos))
  have hfderiv_zero : HasFDerivWithinAt g (kktSolFDeriv Γ I z₀ 0) (conicRegionZero c) (0, 0) := by
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hfderiv_tendsto ε hε
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), (0 : H)) hδ_pos] with p hp_ball hp_cone
    have hsub0 : p - ((0 : ℝ), (0 : H)) = p := sub_zero p
    rw [hg_zero, hsub0]
    rcases eq_or_lt_of_le hp_cone.1 with hp1_zero | hp1_pos
    · have hp2_zero : p.2 = 0 :=
        norm_eq_zero.mp (le_antisymm (by simpa [← hp1_zero] using hp_cone.2.2) (norm_nonneg _))
      have hp_eq : p = (0 : ℝ × H) := Prod.ext hp1_zero.symm hp2_zero
      have h0 : g (0 : ℝ × H) = z₀ := hg_zero
      rw [hp_eq, h0]
      simp
    · have hp_c : p ∈ conicRegion c := ⟨hp1_pos, hp_cone.2.1, hp_cone.2.2⟩
      set L := kktSolFDeriv Γ I z₀ 0
      have h_lim : Filter.Tendsto (fun t : ℝ ↦ g (t * p.1, t • p.2) - t • L p)
          (𝓝[Set.Ioi (0 : ℝ)] 0) (nhds z₀) := by
        simpa using (hg_tendsto.comp (tendsto_ray_nhdsWithin_conicRegion hp_c)).sub
          (((continuous_id.smul continuous_const).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds) : Filter.Tendsto (fun t : ℝ ↦ t • L p) _ _)
      have h_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ g (s * p.1, s • p.2) - s • L p)
            ((kktSolFDeriv Γ I (g (t * p.1, t • p.2)) (t * p.1) - L) p) t := fun t ht ↦ by
        have h1 := ((hg_fderiv_c₂ _ (conicRegion_mono hc_le_c₂
          (ray_mem_conicRegion hp_c ht))).hasFDerivAt).comp_hasDerivAt t (hasDerivAt_ray p t)
        have h2 : HasDerivAt (fun s : ℝ ↦ s • L p) (L p) t := by
          simpa using (hasDerivAt_id t).smul_const (L p)
        exact h1.sub h2
      have h_bnd : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          ‖(kktSolFDeriv Γ I (g (t * p.1, t • p.2)) (t * p.1) - L) p‖ ≤ ε * ‖p‖ := fun t ht ↦ by
        have hdist_t : dist (t * p.1, t • p.2) ((0 : ℝ), (0 : H)) < δ := by
          have hp_lt : ‖p‖ < δ := by
            have h0 : dist p (0 : ℝ × H) < δ := hp_ball
            rwa [dist_zero_right] at h0
          rw [show ((0 : ℝ), (0 : H)) = 0 from rfl, dist_zero_right, Prod.norm_def, norm_mul,
            norm_smul, Real.norm_of_nonneg (le_of_lt ht.1)]
          have hnorm_le : max (t * ‖p.1‖) (t * ‖p.2‖) ≤ ‖p‖ := by
            rw [Prod.norm_def]
            exact max_le (le_trans (by nlinarith [ht.2, norm_nonneg p.1]) (le_max_left _ _))
              (le_trans (by nlinarith [ht.2, norm_nonneg p.2]) (le_max_right _ _))
          exact lt_of_le_of_lt hnorm_le hp_lt
        have hnear : ‖kktSolFDeriv Γ I (g (t * p.1, t • p.2)) (t * p.1) - L‖ < ε := by
          simpa [dist_eq_norm] using hδ (ray_mem_conicRegion hp_c ht) hdist_t
        exact le_trans (ContinuousLinearMap.le_opNorm _ _)
          (mul_le_mul_of_nonneg_right (le_of_lt hnear) (norm_nonneg p))
      have hres := ray_norm_sub_le_of_deriv_bound h_lim h_deriv h_bnd
      have hrew : (g ((1 : ℝ) * p.1, (1 : ℝ) • p.2) - (1 : ℝ) • L p) - z₀ = g p - z₀ - L p := by
        simp only [one_mul, one_smul]; abel
      rwa [hrew] at hres
  refine ⟨c, hc_pos, C, hC_pos, g, hg_zero, fun p hp ↦ ?_, hg_tendsto,
    ((continuousAt_dwOp Γ hz₀_ne hN₀ le_rfl).tendsto.comp hpair_tendsto).mono_left hmono_nhds,
    ((continuousAt_dlamVec Γ hz₀_ne hN₀ le_rfl).tendsto.comp hpair_tendsto).mono_left hmono_nhds,
    hfderiv_tendsto, hfderiv_zero⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg_core p (conicRegion_mono hc_le_c₀ hp)
  exact ⟨h1, h2, h3, h4, h5, hg_fderiv_c₂ p (conicRegion_mono hc_le_c₂ hp),
    hbound_c p hp, hlip p hp⟩

/-- **Unnumbered Lemma 1** (`sections/sparsitency-group-lasso.tex:183-187`): for the conic
Theorem 1 solution branch `g(λ, w)` under `(N)` and `(IC)`, the partial derivatives
`∂_w g(λ, w)` (`dwOp`) and `∂_λ g(λ, w)` (`dlamVec`) exist on `conicRegion c` and converge as
`(λ, w) → (0, 0)` within `conicRegion c` to `dwOp Γ I z^*_I 0` and `dlamVec Γ I z^*_I 0`. -/
theorem lem_group_IFT_deriv_limits (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    {I : Finset ι} {zStar : GroupSpace n} (hSupp : groupSupport zStar = I)
    (hN : SatisfiesNullspaceCondition Γ I zStar) (hIC : SatisfiesIC Γ I zStar) :
    ∃ c > 0, ∃ g : ℝ × H → GroupSubspace n I,
      (∀ p ∈ conicRegion c,
        IsGroupLassoMinimizer Γ (groupOp Γ zStar + p.2) p.1 (extendByZero I (g p)) ∧
        HasDerivAt (fun lam : ℝ ↦ g (lam, p.2)) (dlamVec Γ I (g p) p.1) p.1 ∧
        HasFDerivAt (fun w : H ↦ g (p.1, w)) (dwOp Γ I (g p) p.1) p.2) ∧
      Filter.Tendsto (fun p ↦ fderiv ℝ (fun w : H ↦ g (p.1, w)) p.2)
        (nhdsWithin (0, 0) (conicRegion c)) (nhds (dwOp Γ I (restrictToSupport I zStar) 0)) ∧
      Filter.Tendsto (fun p ↦ deriv (fun lam : ℝ ↦ g (lam, p.2)) p.1)
        (nhdsWithin (0, 0) (conicRegion c))
        (nhds (dlamVec Γ I (restrictToSupport I zStar) 0)) := by
  obtain ⟨c, hc_pos, _, _, g, _, hg_props, _, hdw_lim, hdlam_lim, _, _⟩ :=
    thm_group_IFT Γ hSupp hN hIC
  have hderiv : ∀ p ∈ conicRegion c,
      HasDerivAt (fun lam : ℝ ↦ g (lam, p.2)) (dlamVec Γ I (g p) p.1) p.1 := fun p hp ↦ by
    have hfd := (hg_props p hp).2.2.2.2.2.1.hasFDerivAt
    have hslice : HasDerivAt (fun lam : ℝ ↦ (lam, p.2)) ((1 : ℝ), (0 : H)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hcomp : HasDerivAt (fun lam : ℝ ↦ g (lam, p.2))
        (kktSolFDeriv Γ I (g p) p.1 ((1 : ℝ), (0 : H))) p.1 :=
      hfd.comp_hasDerivAt p.1 hslice
    have hL : kktSolFDeriv Γ I (g p) p.1 ((1 : ℝ), (0 : H)) = dlamVec Γ I (g p) p.1 := by
      simp only [kktSolFDeriv_apply, one_smul, map_zero, add_zero]
    rwa [hL] at hcomp
  have hfderiv : ∀ p ∈ conicRegion c,
      HasFDerivAt (fun w : H ↦ g (p.1, w)) (dwOp Γ I (g p) p.1) p.2 := fun p hp ↦ by
    have hfd := (hg_props p hp).2.2.2.2.2.1.hasFDerivAt
    have hslice : HasFDerivAt (fun w : H ↦ (p.1, w)) (ContinuousLinearMap.inr ℝ ℝ H) p.2 :=
      ((hasStrictFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk
        (hasStrictFDerivAt_id (𝕜 := ℝ) p.2)).hasFDerivAt
    have hcomp : HasFDerivAt (fun w : H ↦ g (p.1, w))
        ((kktSolFDeriv Γ I (g p) p.1).comp (ContinuousLinearMap.inr ℝ ℝ H)) p.2 :=
      hfd.comp p.2 hslice
    have hL : (kktSolFDeriv Γ I (g p) p.1).comp (ContinuousLinearMap.inr ℝ ℝ H) =
        dwOp Γ I (g p) p.1 := by
      apply ContinuousLinearMap.ext; intro dw
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, kktSolFDeriv_apply,
        zero_smul, zero_add]
    rwa [hL] at hcomp
  refine ⟨c, hc_pos, g, fun p hp ↦ ⟨(hg_props p hp).1, hderiv p hp, hfderiv p hp⟩, ?_, ?_⟩
  · refine hdw_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (hfderiv p hp).fderiv.symm
  · refine hdlam_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (hderiv p hp).deriv.symm

end Theorem1

/-! ### Section 4.3 Ball Bounds and Maximal Rectangular KKT Continuation -/

section RayContinuation

variable [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Existence of a ball radius `c_N > 0` and derivative bound `C_N > 0` depending only on `Γ_I`
and `z^*_I` (without requiring `(IC)`) such that on `closedBall z^*_I c_N × [0, c_N]` all blocks
remain at least half their ground-truth norm, `(N)` persists, and `‖kktSolFDeriv‖ ≤ C_N`. -/
theorem exists_kktBall_bound (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    {I : Finset ι} {zStar : GroupSpace n} (hSupp : groupSupport zStar = I)
    (hN : SatisfiesNullspaceCondition Γ I zStar) :
    ∃ c_N > 0, ∃ C_N > 0, ∀ z : GroupSubspace n I, ‖z - restrictToSupport I zStar‖ ≤ c_N →
      (∀ i : I, ‖z i - zStar i.1‖ ≤ (1 / 2 : ℝ) * ‖zStar i.1‖) ∧
      (∀ i : I, z i ≠ 0) ∧
      SatisfiesNullspaceCondition Γ I (extendByZero I z) ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ c_N → ‖kktSolFDeriv Γ I z lam‖ ≤ C_N := by
  set z₀ : GroupSubspace n I := restrictToSupport I zStar
  have hz₀_ne : ∀ i : I, z₀ i ≠ 0 := fun i ↦ by
    rw [restrictToSupport_apply]; exact mem_groupSupport.mp (hSupp.symm ▸ i.2)
  have hN₀ : SatisfiesNullspaceCondition Γ I (extendByZero I z₀) := by
    rwa [extendByZero_restrictToSupport_of_support_subset hSupp.subset]
  obtain ⟨δN, hδN_pos, hN_open⟩ := exists_pos_of_satisfiesNullspaceCondition Γ hSupp hN
  have hmin_block : ∃ r > 0, ∀ i : I, r ≤ ‖zStar i.1‖ := by
    by_cases hI : Nonempty I
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i : I ↦ ‖zStar i.1‖)
        Finset.univ_nonempty
      exact ⟨‖zStar i₀.1‖, norm_pos_iff.mpr (by simpa [z₀] using hz₀_ne i₀),
        fun i ↦ hi₀ i (Finset.mem_univ i)⟩
    · exact ⟨1, zero_lt_one, fun i ↦ (hI ⟨i⟩).elim⟩
  obtain ⟨r, hr_pos, hr_le⟩ := hmin_block
  obtain ⟨δC, hδC_pos, hδC⟩ :=
    Metric.continuousAt_iff.mp (continuousAt_kktSolFDeriv Γ hz₀_ne hN₀ le_rfl) 1 zero_lt_one
  set c_N : ℝ := min (min (δN / 2) (r / 2)) (δC / 2)
  set C_N : ℝ := ‖kktSolFDeriv Γ I z₀ 0‖ + 1
  refine ⟨c_N, lt_min (lt_min (by positivity) (by positivity)) (by positivity), C_N,
    add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos, fun z hz ↦ ?_⟩
  have hopen := hN_open z (by
    have : c_N ≤ δN / 2 := le_trans (min_le_left _ _) (min_le_left _ _); linarith)
  refine ⟨fun i ↦ ?_, hopen.1, hopen.2.1, fun lam hlam_nn hlam_le ↦ ?_⟩
  · have h1 : ‖z i - zStar i.1‖ ≤ ‖z - z₀‖ := by
      simpa [PiLp.sub_apply, z₀] using PiLp.norm_apply_le (z - z₀) i
    have : c_N ≤ r / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith [hr_le i]
  · have hdist : dist (z, lam) (z₀, (0 : ℝ)) < δC := by
      rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq, sub_zero, abs_of_nonneg hlam_nn]
      have : c_N ≤ δC / 2 := min_le_right _ _
      exact max_lt (by linarith) (by linarith)
    have hnear : ‖kktSolFDeriv Γ I z lam - kktSolFDeriv Γ I z₀ 0‖ < 1 := by
      simpa [dist_eq_norm] using hδC hdist
    have htri := norm_add_le (kktSolFDeriv Γ I z lam - kktSolFDeriv Γ I z₀ 0)
      (kktSolFDeriv Γ I z₀ 0)
    rw [sub_add_cancel] at htri; linarith

private lemma kkt_segment_unique
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    {α : ℝ → ℝ × H} (hα_cont : ContinuousOn α (Set.Icc a b))
    (hα_pos : ∀ t ∈ Set.Icc a b, 0 < (α t).1)
    {γ₁ γ₂ : ℝ → GroupSubspace n I}
    (hγ₁_cont : ContinuousOn γ₁ (Set.Icc a b)) (hγ₂_cont : ContinuousOn γ₂ (Set.Icc a b))
    (h_init : γ₁ t₀ = γ₂ t₀)
    (hγ₁_kkt : ∀ t ∈ Set.Icc a b, kktMap Γ I zStar (α t, γ₁ t) = 0 ∧
      (∀ i : I, γ₁ t i ≠ 0) ∧ SatisfiesNullspaceCondition Γ I (extendByZero I (γ₁ t)))
    (hγ₂_kkt : ∀ t ∈ Set.Icc a b, kktMap Γ I zStar (α t, γ₂ t) = 0) :
    ∀ t ∈ Set.Icc a b, γ₁ t = γ₂ t := by
  have : PreconnectedSpace (Set.Icc a b) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let S : Set (Set.Icc a b) := {t | γ₁ t.1 = γ₂ t.1}
  have h1 := hγ₁_cont.comp_continuous continuous_subtype_val fun x : Set.Icc a b ↦ x.2
  have h2 := hγ₂_cont.comp_continuous continuous_subtype_val fun x : Set.Icc a b ↦ x.2
  have hα' := hα_cont.comp_continuous continuous_subtype_val fun x : Set.Icc a b ↦ x.2
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun t ht ↦ by
    obtain ⟨hkkt_t, hne_t, hN_t⟩ := hγ₁_kkt t.1 t.2
    obtain ⟨h, δ, hδ_pos, η, hη_pos, _, _, _, _, hh_uniq⟩ :=
      exists_local_kkt_branch Γ (hα_pos t.1 t.2) hne_t hN_t hkkt_t
    have hev3 : ∀ᶠ s : Set.Icc a b in 𝓝 t, γ₂ s.1 ∈ Metric.ball (γ₁ t.1) η := by
      rw [show γ₁ t.1 = γ₂ t.1 from ht]
      exact h2.continuousAt.eventually (Metric.ball_mem_nhds _ hη_pos)
    filter_upwards [hα'.continuousAt.eventually (Metric.ball_mem_nhds _ hδ_pos),
      h1.continuousAt.eventually (Metric.ball_mem_nhds _ hη_pos), hev3] with s hsα hs1 hs2
    exact (hh_uniq (α s.1) hsα (γ₁ s.1) hs1 (hγ₁_kkt s.1 s.2).1).trans
      (hh_uniq (α s.1) hsα (γ₂ s.1) hs2 (hγ₂_kkt s.1 s.2)).symm
  have hS_univ : S = Set.univ :=
    (isClopen_iff.mp ⟨isClosed_eq h1 h2, hS_open⟩).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨⟨t₀, ht₀⟩, h_init⟩)
  exact fun t ht ↦ by
    have hmem : (⟨t, ht⟩ : Set.Icc a b) ∈ S := by rw [hS_univ]; trivial
    exact hmem

private lemma kkt_segment_lip
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    {c_N C_N : ℝ}
    (hBall : ∀ z : GroupSubspace n I, ‖z - restrictToSupport I zStar‖ ≤ c_N →
      (∀ i : I, z i ≠ 0) ∧ SatisfiesNullspaceCondition Γ I (extendByZero I z) ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ c_N → ‖kktSolFDeriv Γ I z lam‖ ≤ C_N)
    {a b : ℝ} {p_a v : ℝ × H}
    (hα_pos : ∀ t ∈ Set.Icc a b, 0 < (p_a + (t - a) • v).1 ∧ (p_a + (t - a) • v).1 ≤ c_N)
    {γ : ℝ → GroupSubspace n I} (hγ_cont : ContinuousOn γ (Set.Icc a b))
    (hγ_kkt : ∀ t ∈ Set.Icc a b, kktMap Γ I zStar (p_a + (t - a) • v, γ t) = 0 ∧
      ‖γ t - restrictToSupport I zStar‖ ≤ c_N) :
    ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b, ‖γ t₂ - γ t₁‖ ≤ C_N * ‖v‖ * |t₂ - t₁| := by
  let α : ℝ → ℝ × H := fun t ↦ p_a + (t - a) • v
  have hα_deriv : ∀ t : ℝ, HasDerivAt α v t := fun t ↦ by
    simpa [α] using (by simpa using ((hasDerivAt_id t).sub_const a).smul_const v :
      HasDerivAt (fun s : ℝ ↦ (s - a) • v) v t).const_add p_a
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt γ (kktSolFDeriv Γ I (γ t) (α t).1 v) (Set.Icc a b) t := fun t ht ↦ by
    obtain ⟨hne_t, hN_t, _⟩ := hBall (γ t) (hγ_kkt t ht).2
    obtain ⟨h, δ, hδ_pos, η, hη_pos, _, _, hh_deriv, _, hh_uniq⟩ :=
      exists_local_kkt_branch Γ (hα_pos t ht).1 hne_t hN_t (hγ_kkt t ht).1
    have hev : γ =ᶠ[𝓝[Set.Icc a b] t] (h ∘ α) := by
      filter_upwards [((hα_deriv t).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (Metric.ball_mem_nhds _ hδ_pos),
        (hγ_cont t ht) (Metric.ball_mem_nhds _ hη_pos), self_mem_nhdsWithin] with s hsα hsγ hsI
      exact hh_uniq (α s) hsα (γ s) hsγ (hγ_kkt s hsI).1
    exact (hh_deriv.hasFDerivAt.comp_hasDerivAt t
        (hα_deriv t)).hasDerivWithinAt.congr_of_eventuallyEq
      hev (hh_uniq (α t) (Metric.mem_ball_self hδ_pos) (γ t)
        (Metric.mem_ball_self hη_pos) (hγ_kkt t ht).1)
  intro t₁ ht₁ t₂ ht₂
  simpa [Real.norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    (fun t ht ↦ le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_mul_of_nonneg_right ((hBall (γ t) (hγ_kkt t ht).2).2.2 (α t).1
        (le_of_lt (hα_pos t ht).1) (hα_pos t ht).2) (norm_nonneg v))) ht₁ ht₂

private lemma continuousOn_Icc_piecewise {E : Type*} [TopologicalSpace E]
    {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) {f g : ℝ → E}
    (hf : ContinuousOn f (Set.Icc a m)) (hg : ContinuousOn g (Set.Icc m b)) (hEq : f m = g m) :
    ContinuousOn (fun t ↦ if t ≤ m then f t else g t) (Set.Icc a b) := by
  rw [← Set.Icc_union_Icc_eq_Icc ham hmb]
  refine ContinuousOn.union_of_isClosed (hf.congr fun t ht ↦ by simp [ht.2]) ?_
    isClosed_Icc isClosed_Icc
  refine hg.congr fun t ht ↦ ?_
  by_cases htm : t ≤ m
  · simp [le_antisymm htm ht.1, hEq]
  · simp [htm]

private lemma exists_unique_kkt_segment
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    {c_N C_N : ℝ} (hCN : 0 < C_N)
    (hBall : ∀ z : GroupSubspace n I, ‖z - restrictToSupport I zStar‖ ≤ c_N →
      (∀ i : I, z i ≠ 0) ∧ SatisfiesNullspaceCondition Γ I (extendByZero I z) ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ c_N → ‖kktSolFDeriv Γ I z lam‖ ≤ C_N)
    {a b : ℝ} (hab : a ≤ b) {p_a v : ℝ × H} {z_a : GroupSubspace n I}
    (hα_pos : ∀ t ∈ Set.Icc a b, 0 < (p_a + (t - a) • v).1 ∧ (p_a + (t - a) • v).1 ≤ c_N)
    (hkkt_a : kktMap Γ I zStar (p_a, z_a) = 0)
    (hmargin : ‖z_a - restrictToSupport I zStar‖ + C_N * (b - a) * ‖v‖ < c_N) :
    ∃ γ : ℝ → GroupSubspace n I,
      γ a = z_a ∧
      ContinuousOn γ (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, kktMap Γ I zStar (p_a + (t - a) • v, γ t) = 0) ∧
      (∀ t ∈ Set.Icc a b, ‖γ t - z_a‖ ≤ C_N * (t - a) * ‖v‖) ∧
      (∀ t ∈ Set.Icc a b, ‖γ t - restrictToSupport I zStar‖ < c_N) := by
  classical
  set z₀ : GroupSubspace n I := restrictToSupport I zStar
  let α : ℝ → ℝ × H := fun t ↦ p_a + (t - a) • v
  have hα_cont : Continuous α :=
    continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  let P : ℝ → Prop := fun u ↦ ∃ γ : ℝ → GroupSubspace n I, γ a = z_a ∧
    ContinuousOn γ (Set.Icc a u) ∧
    (∀ t ∈ Set.Icc a u, kktMap Γ I zStar (α t, γ t) = 0 ∧ ‖γ t - z_a‖ ≤ C_N * (t - a) * ‖v‖)
  have hP_lt : ∀ {u : ℝ}, u ∈ Set.Icc a b → ∀ {γ : ℝ → GroupSubspace n I},
      (∀ t ∈ Set.Icc a u, ‖γ t - z_a‖ ≤ C_N * (t - a) * ‖v‖) →
      ∀ t ∈ Set.Icc a u, ‖γ t - z₀‖ < c_N := by
    intro u hu γ hγ t ht
    have htri := norm_add_le (γ t - z_a) (z_a - z₀); rw [sub_add_sub_cancel] at htri
    have hstep : C_N * (t - a) * ‖v‖ ≤ C_N * (b - a) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (le_trans ht.2 hu.2) a) (le_of_lt hCN)) (norm_nonneg v)
    linarith [hγ t ht]
  let U : Set ℝ := {u ∈ Set.Icc a b | P u}
  have ha_mem : a ∈ U := ⟨⟨le_rfl, hab⟩, fun _ ↦ z_a, rfl, continuousOn_const, fun t ht ↦ by
    have hta : t = a := le_antisymm ht.2 ht.1
    subst hta; simp [α, hkkt_a]⟩
  have hU_bdd : BddAbove U := ⟨b, fun _ hu ↦ hu.1.2⟩
  set T : ℝ := sSup U
  have ha_le_T : a ≤ T := le_csSup hU_bdd ha_mem
  have hT_le_b : T ≤ b := csSup_le ⟨a, ha_mem⟩ fun _ hu ↦ hu.1.2
  have hT_mem : T ∈ U := by
    rcases eq_or_lt_of_le ha_le_T with hTa | haT
    · rwa [← hTa]
    · have hex_u : ∀ t ∈ Set.Ico a T, ∃ u ∈ U, t < u :=
        fun _ ht ↦ exists_lt_of_lt_csSup ⟨a, ha_mem⟩ ht.2
      have huniq_U : ∀ {u₁ u₂ : ℝ}, u₁ ∈ U → u₂ ∈ U → ∀ {γ₁ γ₂ : ℝ → GroupSubspace n I},
          γ₁ a = z_a → ContinuousOn γ₁ (Set.Icc a u₁) →
          (∀ t ∈ Set.Icc a u₁, kktMap Γ I zStar (α t, γ₁ t) = 0 ∧
            ‖γ₁ t - z_a‖ ≤ C_N * (t - a) * ‖v‖) →
          γ₂ a = z_a → ContinuousOn γ₂ (Set.Icc a u₂) →
          (∀ t ∈ Set.Icc a u₂, kktMap Γ I zStar (α t, γ₂ t) = 0 ∧
            ‖γ₂ t - z_a‖ ≤ C_N * (t - a) * ‖v‖) →
          ∀ t ∈ Set.Icc a (min u₁ u₂), γ₁ t = γ₂ t := by
        intro u₁ u₂ hu₁ hu₂ γ₁ γ₂ h1a h1c h1k h2a h2c h2k t ht
        exact kkt_segment_unique Γ (Set.left_mem_Icc.mpr (le_min hu₁.1.1 hu₂.1.1))
          hα_cont.continuousOn
          (fun s hs ↦ (hα_pos s ⟨hs.1, le_trans hs.2 (le_trans (min_le_left _ _) hu₁.1.2)⟩).1)
          (h1c.mono (Set.Icc_subset_Icc_right (min_le_left _ _)))
          (h2c.mono (Set.Icc_subset_Icc_right (min_le_right _ _))) (h1a.trans h2a.symm)
          (fun s hs ↦
            let hs1 : s ∈ Set.Icc a u₁ := ⟨hs.1, le_trans hs.2 (min_le_left _ _)⟩
            let hB := hBall _ (le_of_lt (hP_lt hu₁.1 (fun r hr ↦ (h1k r hr).2) s hs1))
            ⟨(h1k s hs1).1, hB.1, hB.2.1⟩)
          (fun s hs ↦ (h2k s ⟨hs.1, le_trans hs.2 (min_le_right _ _)⟩).1) t ht
      let γ_open : ℝ → GroupSubspace n I := fun t ↦
        if ht : t ∈ Set.Ico a T then Classical.choose (Classical.choose_spec (hex_u t ht)).1.2 t
        else z_a
      have hγ_open_eq : ∀ {u : ℝ} (hu : u ∈ U) {γ_u : ℝ → GroupSubspace n I},
          γ_u a = z_a → ContinuousOn γ_u (Set.Icc a u) →
          (∀ t ∈ Set.Icc a u, kktMap Γ I zStar (α t, γ_u t) = 0 ∧
            ‖γ_u t - z_a‖ ≤ C_N * (t - a) * ‖v‖) →
          ∀ t ∈ Set.Ico a u, γ_open t = γ_u t := by
        intro u hu γ_u hua huc huk t ht
        have ht_Ico : t ∈ Set.Ico a T := ⟨ht.1, lt_of_lt_of_le ht.2 (le_csSup hU_bdd hu)⟩
        have hdef : γ_open t =
            Classical.choose (Classical.choose_spec (hex_u t ht_Ico)).1.2 t := by
          dsimp only [γ_open]; rw [dite_eq_left_of_eq_true (eq_true ht_Ico)]
        rw [hdef]
        have hu'_spec := Classical.choose_spec (hex_u t ht_Ico)
        have hγ'_spec := Classical.choose_spec hu'_spec.1.2
        exact huniq_U hu'_spec.1 hu hγ'_spec.1 hγ'_spec.2.1 hγ'_spec.2.2 hua huc huk t
          ⟨ht.1, le_min (le_of_lt hu'_spec.2) (le_of_lt ht.2)⟩
      have hγ_open_lip : ∀ t₁ ∈ Set.Ico a T, ∀ t₂ ∈ Set.Ico a T,
          ‖γ_open t₂ - γ_open t₁‖ ≤ C_N * ‖v‖ * |t₂ - t₁| := fun t₁ ht₁ t₂ ht₂ ↦ by
        obtain ⟨u, hu, hlt_u⟩ :=
          hex_u (max t₁ t₂) ⟨le_trans ht₁.1 (le_max_left _ _), max_lt ht₁.2 ht₂.2⟩
        obtain ⟨γ_u, hua, huc, huk⟩ := hu.2
        have h1 : t₁ < u := lt_of_le_of_lt (le_max_left _ _) hlt_u
        have h2 : t₂ < u := lt_of_le_of_lt (le_max_right _ _) hlt_u
        rw [hγ_open_eq hu hua huc huk t₁ ⟨ht₁.1, h1⟩, hγ_open_eq hu hua huc huk t₂ ⟨ht₂.1, h2⟩]
        exact kkt_segment_lip Γ hBall (fun s hs ↦ hα_pos s ⟨hs.1, le_trans hs.2 hu.1.2⟩) huc
          (fun s hs ↦ ⟨(huk s hs).1, le_of_lt (hP_lt hu.1 (fun r hr ↦ (huk r hr).2) s hs)⟩)
          t₁ ⟨ht₁.1, le_of_lt h1⟩ t₂ ⟨ht₂.1, le_of_lt h2⟩
      let seq : ℕ → ℝ := fun k ↦ T - (T - a) / ((k : ℝ) + 2)
      have hseq_mem : ∀ k : ℕ, seq k ∈ Set.Ico a T := fun k ↦ by
        have hpos : 0 < (k : ℝ) + 2 := by positivity
        have hdiv_pos : 0 < (T - a) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr haT) hpos
        have hdiv_le : (T - a) / ((k : ℝ) + 2) ≤ T - a :=
          (div_le_iff₀ hpos).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k, sub_pos.mpr haT])
        exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
      have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds T) := by
        have h1 : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) := by
          have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (Filter.tendsto_add_atTop_nat 1)
          refine h.congr fun k ↦ ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, one_div]; ring_nf
        have h0 : Filter.Tendsto (fun k : ℕ ↦ (T - a) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
          simpa [div_eq_mul_inv] using h1.const_mul (T - a)
        simpa [seq] using tendsto_const_nhds.sub h0
      have hcauchy : CauchySeq (fun k ↦ γ_open (seq k)) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hseq_tendsto.cauchySeq
          (ε / (C_N * ‖v‖ + 1)) (by positivity)
        refine ⟨N, fun m hm k hk ↦ ?_⟩
        rw [dist_eq_norm]
        have h2 : |seq m - seq k| < ε / (C_N * ‖v‖ + 1) := by
          simpa [Real.dist_eq] using hN m hm k hk
        have h3 := (lt_div_iff₀' (by positivity : 0 < C_N * ‖v‖ + 1)).mp h2
        nlinarith [hγ_open_lip (seq k) (hseq_mem k) (seq m) (hseq_mem m),
          abs_nonneg (seq m - seq k)]
      obtain ⟨z_T, hz_T_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
      let γ_T : ℝ → GroupSubspace n I := fun t ↦ if t < T then γ_open t else z_T
      have hγ_T_dist : ∀ t ∈ Set.Ico a T, ‖γ_open t - z_T‖ ≤ C_N * ‖v‖ * (T - t) := fun t ht ↦ by
        have h1 : Filter.Tendsto (fun k ↦ |t - seq k|) Filter.atTop (nhds (T - t)) := by
          have h : Filter.Tendsto (fun k ↦ |t - seq k|) Filter.atTop (nhds |t - T|) :=
            (tendsto_const_nhds.sub hseq_tendsto).abs
          rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr ht.2)] at h
        exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub hz_T_lim).norm
          (h1.const_mul (C_N * ‖v‖)) fun k ↦ hγ_open_lip (seq k) (hseq_mem k) t ht
      have hγ_T_kkt_open : ∀ t ∈ Set.Ico a T,
          kktMap Γ I zStar (α t, γ_open t) = 0 ∧ ‖γ_open t - z_a‖ ≤ C_N * (t - a) * ‖v‖ :=
        fun t ht ↦ by
          obtain ⟨u, hu, ht_lt⟩ := hex_u t ht
          obtain ⟨γ_u, hua, huc, huk⟩ := hu.2
          rw [hγ_open_eq hu hua huc huk t ⟨ht.1, ht_lt⟩]; exact huk t ⟨ht.1, le_of_lt ht_lt⟩
      have hz_T_bound : ‖z_T - z_a‖ ≤ C_N * (T - a) * ‖v‖ :=
        le_of_tendsto_of_tendsto' (hz_T_lim.sub tendsto_const_nhds).norm
          (((hseq_tendsto.sub tendsto_const_nhds).const_mul C_N).mul_const ‖v‖)
          fun k ↦ (hγ_T_kkt_open (seq k) (hseq_mem k)).2
      have hz_T_ball : ‖z_T - z₀‖ < c_N := by
        have htri := norm_add_le (z_T - z_a) (z_a - z₀); rw [sub_add_sub_cancel] at htri
        have hstep : C_N * (T - a) * ‖v‖ ≤ C_N * (b - a) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (sub_le_sub_right hT_le_b a) (le_of_lt hCN)) (norm_nonneg v)
        linarith
      have hz_T_kkt : kktMap Γ I zStar (α T, z_T) = 0 := by
        have hlim := (continuousAt_kktMap Γ I zStar (hBall z_T (le_of_lt hz_T_ball)).1).tendsto.comp
          (((hα_cont.tendsto T).comp hseq_tendsto).prodMk_nhds hz_T_lim)
        exact tendsto_nhds_unique hlim
          (tendsto_const_nhds.congr fun k ↦ (hγ_T_kkt_open (seq k) (hseq_mem k)).1.symm)
      have hγ_T_cont : ContinuousOn γ_T (Set.Icc a T) := fun t ht ↦
        Metric.continuousWithinAt_iff.mpr fun ε hε ↦
          ⟨ε / (C_N * ‖v‖ + 1), by positivity, fun s hs hdist ↦ by
            rw [dist_eq_norm]
            have hlip_s : ‖γ_T s - γ_T t‖ ≤ C_N * ‖v‖ * |s - t| := by
              by_cases hsT : s < T <;> by_cases htT : t < T
              · simp only [γ_T, hsT, htT, ↓reduceIte]; exact hγ_open_lip t ⟨ht.1, htT⟩ s ⟨hs.1, hsT⟩
              · have ht_eq : t = T := le_antisymm ht.2 (not_lt.mp htT)
                subst ht_eq
                simp only [γ_T, hsT, lt_irrefl, ↓reduceIte]
                rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hsT)]
                exact hγ_T_dist s ⟨hs.1, hsT⟩
              · have hs_eq : s = T := le_antisymm hs.2 (not_lt.mp hsT)
                subst hs_eq
                simp only [γ_T, htT, lt_irrefl, ↓reduceIte]
                rw [norm_sub_rev, abs_of_pos (sub_pos.mpr htT)]
                exact hγ_T_dist t ⟨ht.1, htT⟩
              · have hs_eq : s = T := le_antisymm hs.2 (not_lt.mp hsT)
                have ht_eq : t = T := le_antisymm ht.2 (not_lt.mp htT)
                subst hs_eq; subst ht_eq; simp
            have h2 : |s - t| < ε / (C_N * ‖v‖ + 1) := by simpa [Real.dist_eq] using hdist
            have h3 := (lt_div_iff₀' (by positivity : 0 < C_N * ‖v‖ + 1)).mp h2
            nlinarith [abs_nonneg (s - t)]⟩
      refine ⟨⟨ha_le_T, hT_le_b⟩, γ_T, ?_, hγ_T_cont, fun t ht ↦ ?_⟩
      · simp only [γ_T, haT, ↓reduceIte]
        obtain ⟨u, hu, ha_lt⟩ := hex_u a ⟨le_rfl, haT⟩
        obtain ⟨γ_u, hua, huc, huk⟩ := hu.2
        rw [hγ_open_eq hu hua huc huk a ⟨le_rfl, ha_lt⟩, hua]
      · by_cases htT : t < T
        · simp only [γ_T, htT, ↓reduceIte]; exact hγ_T_kkt_open t ⟨ht.1, htT⟩
        · have ht_eq : t = T := le_antisymm ht.2 (not_lt.mp htT)
          subst ht_eq
          simp only [γ_T, lt_irrefl, ↓reduceIte]; exact ⟨hz_T_kkt, hz_T_bound⟩
  have hT_eq_b : T = b := by
    by_contra hne
    have hT_lt_b : T < b := lt_of_le_of_ne hT_le_b hne
    obtain ⟨γ_T, hγTa, hγTc, hγTk⟩ := hT_mem.2
    have hT_ball : ‖γ_T T - z₀‖ < c_N :=
      hP_lt hT_mem.1 (fun t ht ↦ (hγTk t ht).2) T ⟨ha_le_T, le_rfl⟩
    obtain ⟨hne_T, hN_T, _⟩ := hBall (γ_T T) (le_of_lt hT_ball)
    obtain ⟨h, δ, hδ_pos, _, _, hh_T, hh_cont, _, hh_kkt, _⟩ :=
      exists_local_kkt_branch Γ (hα_pos T ⟨ha_le_T, hT_le_b⟩).1 hne_T hN_T
        (hγTk T ⟨ha_le_T, le_rfl⟩).1
    have hcomp_cont : ContinuousAt (fun t ↦ h (α t)) T :=
      ContinuousAt.comp (f := α) (hh_cont.continuousAt (Metric.ball_mem_nhds (α T) hδ_pos))
        hα_cont.continuousAt
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hα_cont.continuousAt δ hδ_pos
    obtain ⟨r₂, hr₂_pos, hr₂⟩ :=
      Metric.continuousAt_iff.mp hcomp_cont (c_N - ‖γ_T T - z₀‖) (sub_pos.mpr hT_ball)
    set ε : ℝ := min (b - T) (min (r₁ / 2) (r₂ / 2))
    have hε_pos : 0 < ε := lt_min (sub_pos.mpr hT_lt_b) (lt_min (by positivity) (by positivity))
    have hTe_le_b : T + ε ≤ b := by linarith [min_le_left (b - T) (min (r₁ / 2) (r₂ / 2))]
    let γ_ext : ℝ → GroupSubspace n I := fun t ↦ if t ≤ T then γ_T t else h (α t)
    have hγ_ext_a : γ_ext a = z_a := by simp [γ_ext, ha_le_T, hγTa]
    have hγ_ext_cont : ContinuousOn γ_ext (Set.Icc a (T + ε)) := by
      refine continuousOn_Icc_piecewise ha_le_T (by linarith) hγTc
        (hh_cont.comp hα_cont.continuousOn fun t ht ↦ Metric.mem_ball.mpr (hr₁ ?_)) hh_T.symm
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2, le_trans (min_le_right (b - T) _) (min_le_left (r₁ / 2) (r₂ / 2))]
    have hγ_ext_kkt : ∀ t ∈ Set.Icc a (T + ε),
        kktMap Γ I zStar (α t, γ_ext t) = 0 ∧ ‖γ_ext t - z₀‖ ≤ c_N := fun t ht ↦ by
      by_cases htT : t ≤ T
      · simp only [γ_ext, htT, ↓reduceIte]
        exact ⟨(hγTk t ⟨ht.1, htT⟩).1,
          le_of_lt (hP_lt hT_mem.1 (fun s hs ↦ (hγTk s hs).2) t ⟨ht.1, htT⟩)⟩
      · simp only [γ_ext, htT, ↓reduceIte]
        have hT_lt_t : T < t := not_le.mp htT
        have hdt1 : dist t T < r₁ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hT_lt_t)]
          linarith [ht.2, le_trans (min_le_right (b - T) _) (min_le_left (r₁ / 2) (r₂ / 2))]
        have hdt2 : dist t T < r₂ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hT_lt_t)]
          linarith [ht.2, le_trans (min_le_right (b - T) _) (min_le_right (r₁ / 2) (r₂ / 2))]
        have hclose : ‖h (α t) - γ_T T‖ < c_N - ‖γ_T T - z₀‖ := by
          have h2 := hr₂ hdt2; rw [dist_eq_norm, hh_T] at h2; exact h2
        have htri := norm_add_le (h (α t) - γ_T T) (γ_T T - z₀); rw [sub_add_sub_cancel] at htri
        exact ⟨(hh_kkt (α t) (Metric.mem_ball.mpr (hr₁ hdt1))).1, by linarith⟩
    have hlip_ext := kkt_segment_lip Γ hBall
      (fun t ht ↦ hα_pos t ⟨ht.1, le_trans ht.2 hTe_le_b⟩) hγ_ext_cont hγ_ext_kkt
    have hTe_mem : T + ε ∈ U := ⟨⟨by linarith, hTe_le_b⟩, γ_ext, hγ_ext_a, hγ_ext_cont,
      fun t ht ↦ ⟨(hγ_ext_kkt t ht).1, by
        have hstep := hlip_ext a ⟨le_rfl, by linarith⟩ t ht
        rw [hγ_ext_a, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hstep; linarith⟩⟩
    linarith [le_csSup hU_bdd hTe_mem]
  rw [hT_eq_b] at hT_mem
  obtain ⟨γ, hγa, hγc, hγk⟩ := hT_mem.2
  exact ⟨γ, hγa, hγc, fun t ht ↦ (hγk t ht).1, fun t ht ↦ (hγk t ht).2,
    fun t ht ↦ hP_lt ⟨hab, le_rfl⟩ (fun s hs ↦ (hγk s hs).2) t ht⟩

/-- Maximal `C¹` KKT continuation on the open rectangular box
`kktBox (min c_N (c_N / (4 * C_N)))` for ANY explicit `(c_N, C_N)` satisfying the `(Γ_I, z^*_I)`
ball-and-derivative bound. The continuation radius depends only on `(c_N, C_N)` (hence only on
`Γ_I` and `z^*_I`), extends the Theorem 1 minimizer branch near `(0, 0)`, and satisfies
`‖g (λ, w) - z^*_I‖ ≤ C_N * (λ + ‖w‖)` on the entire box. -/
theorem kktContinuation_of_bound (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    {I : Finset ι} {zStar : GroupSpace n} (hSupp : groupSupport zStar = I)
    (hN : SatisfiesNullspaceCondition Γ I zStar) (hIC : SatisfiesIC Γ I zStar)
    {c_N C_N : ℝ} (hcN : 0 < c_N) (hCN : 0 < C_N)
    (hBall : ∀ z : GroupSubspace n I, ‖z - restrictToSupport I zStar‖ ≤ c_N →
      (∀ i : I, ‖z i - zStar i.1‖ ≤ (1 / 2 : ℝ) * ‖zStar i.1‖) ∧
      (∀ i : I, z i ≠ 0) ∧
      SatisfiesNullspaceCondition Γ I (extendByZero I z) ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ c_N → ‖kktSolFDeriv Γ I z lam‖ ≤ C_N) :
    ∃ g : ℝ × H → GroupSubspace n I,
      g (0, 0) = restrictToSupport I zStar ∧
      (∀ p ∈ kktBox (min c_N (c_N / (4 * C_N))),
        ‖g p - restrictToSupport I zStar‖ ≤ C_N * (p.1 + ‖p.2‖) ∧
        ‖g p - restrictToSupport I zStar‖ < c_N ∧
        (∀ i : I, ‖g p i - zStar i.1‖ ≤ (1 / 2 : ℝ) * ‖zStar i.1‖) ∧
        (∀ i : I, g p i ≠ 0) ∧
        SatisfiesNullspaceCondition Γ I (extendByZero I (g p)) ∧
        kktMap Γ I zStar (p, g p) = 0 ∧
        HasStrictFDerivAt g (kktSolFDeriv Γ I (g p) p.1) p ∧
        ‖kktSolFDeriv Γ I (g p) p.1‖ ≤ C_N) ∧
      ∃ c_loc > 0, ∀ p ∈ conicRegion c_loc ∩ kktBox (min c_N (c_N / (4 * C_N))),
        IsGroupLassoMinimizer Γ (groupOp Γ zStar + p.2) p.1 (extendByZero I (g p)) := by
  classical
  set z₀ : GroupSubspace n I := restrictToSupport I zStar
  set r_bar : ℝ := min c_N (c_N / (4 * C_N))
  have hr_pos : 0 < r_bar := lt_min hcN (by positivity)
  have hr_le_cN : r_bar ≤ c_N := min_le_left _ _
  have hCN_rbar : C_N * r_bar ≤ c_N / 4 := by
    have h2 : (4 * C_N) * r_bar ≤ c_N := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
    linarith
  have hBall' : ∀ z : GroupSubspace n I, ‖z - z₀‖ ≤ c_N →
      (∀ i : I, z i ≠ 0) ∧ SatisfiesNullspaceCondition Γ I (extendByZero I z) ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ c_N → ‖kktSolFDeriv Γ I z lam‖ ≤ C_N := fun z hz ↦
    let h := hBall z hz; ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  obtain ⟨c_ift, hc_ift_pos, _, _, g_ift, _, hg_ift_props, hg_ift_tendsto, _, _, _, _⟩ :=
    thm_group_IFT Γ hSupp hN hIC
  obtain ⟨δ_ift, hδ_ift_pos, hδ_ift⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hg_ift_tendsto (c_N / 4) (by positivity)
  set t₁ : ℝ := min (min (c_ift / 2) (r_bar / 2)) (δ_ift / 2)
  have ht₁_pos : 0 < t₁ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have ht₁_le_cift : t₁ ≤ c_ift :=
    le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have ht₁_lt_rbar : t₁ < r_bar := by
    linarith [le_trans (min_le_left (min (c_ift / 2) (r_bar / 2)) (δ_ift / 2)) (min_le_right _ _)]
  have hvert_small_in : ∀ t ∈ Set.Ioc (0 : ℝ) t₁, (t, (0 : H)) ∈ conicRegion c_ift :=
    fun t ht ↦ ⟨ht.1, le_trans ht.2 ht₁_le_cift, by
      rw [norm_zero]; exact mul_nonneg (le_of_lt hc_ift_pos) (le_of_lt ht.1)⟩
  have hvert_small_ball : ∀ t ∈ Set.Ioc (0 : ℝ) t₁, ‖g_ift (t, 0) - z₀‖ < c_N / 4 := fun t ht ↦ by
    have hdist : dist (t, (0 : H)) ((0 : ℝ), (0 : H)) < δ_ift := by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right, norm_zero, Real.norm_eq_abs,
        abs_of_pos ht.1]
      exact max_lt (by linarith [ht.2, min_le_right (min (c_ift / 2) (r_bar / 2)) (δ_ift / 2)])
        hδ_ift_pos
    simpa [dist_eq_norm] using hδ_ift (hvert_small_in t ht) hdist
  have hvert_small_lip : ∀ t ∈ Set.Ioc (0 : ℝ) t₁, ‖g_ift (t, 0) - z₀‖ ≤ C_N * t := fun t ht ↦ by
    have h_deriv : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ g_ift (r * t, (0 : H)))
          (kktSolFDeriv Γ I (g_ift (s * t, 0)) (s * t) (t, 0)) s := fun s hs ↦ by
      have hst : s * t ∈ Set.Ioc (0 : ℝ) t₁ :=
        ⟨mul_pos hs.1 ht.1, by nlinarith [hs.2, ht.1, ht.2]⟩
      have hfd := (hg_ift_props (s * t, 0) (hvert_small_in (s * t) hst)).2.2.2.2.2.1.hasFDerivAt
      have hray : HasDerivAt (fun r : ℝ ↦ (r * t, (0 : H))) (t, (0 : H)) s := by
        simpa using hasDerivAt_ray (t, (0 : H)) s
      exact hfd.comp_hasDerivAt s hray
    have h_bnd : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
        ‖kktSolFDeriv Γ I (g_ift (s * t, 0)) (s * t) (t, 0)‖ ≤ C_N * t := fun s hs ↦ by
      have hst : s * t ∈ Set.Ioc (0 : ℝ) t₁ :=
        ⟨mul_pos hs.1 ht.1, by nlinarith [hs.2, ht.1, ht.2]⟩
      have hC := (hBall' _ (le_of_lt (lt_trans (hvert_small_ball (s * t) hst) (by linarith)))).2.2
        (s * t) (le_of_lt hst.1) (le_trans (le_trans hst.2 (le_of_lt ht₁_lt_rbar)) hr_le_cN)
      have hnorm_t : ‖(t, (0 : H))‖ = t := by
        simp [Prod.norm_def, Real.norm_eq_abs, abs_of_pos ht.1, le_of_lt ht.1]
      exact le_trans (ContinuousLinearMap.le_opNorm _ _)
        (by rw [hnorm_t]; exact mul_le_mul_of_nonneg_right hC (le_of_lt ht.1))
    have h_lim : Filter.Tendsto (fun s : ℝ ↦ g_ift (s * t, (0 : H)))
        (𝓝[Set.Ioi (0 : ℝ)] 0) (nhds z₀) := by
      simpa [Function.comp_def, z₀] using
        hg_ift_tendsto.comp (tendsto_ray_nhdsWithin_conicRegion (hvert_small_in t ht))
    simpa using ray_norm_sub_le_of_deriv_bound h_lim h_deriv h_bnd
  obtain ⟨γ_seg, hγ_seg_a, hγ_seg_cont, hγ_seg_kkt, hγ_seg_lip, _⟩ :=
    exists_unique_kkt_segment Γ hCN hBall' (le_of_lt ht₁_lt_rbar) (p_a := (t₁, (0 : H)))
      (v := ((1 : ℝ), (0 : H))) (z_a := g_ift (t₁, 0))
      (fun t ht ↦ ⟨by simpa using lt_of_lt_of_le ht₁_pos ht.1,
        by simpa using le_trans ht.2 hr_le_cN⟩)
      (hg_ift_props (t₁, 0) (hvert_small_in t₁ ⟨ht₁_pos, le_rfl⟩)).2.2.2.2.1
      (by
        have hnorm1 : ‖((1 : ℝ), (0 : H))‖ = 1 := by simp [Prod.norm_def]
        rw [hnorm1, mul_one]; linarith [hvert_small_lip t₁ ⟨ht₁_pos, le_rfl⟩, hCN_rbar])
  let γ_vert : ℝ → GroupSubspace n I := fun t ↦ if t ≤ t₁ then g_ift (t, 0) else γ_seg t
  have hγ_vert_kkt : ∀ t ∈ Set.Ioo (0 : ℝ) r_bar, kktMap Γ I zStar ((t, 0), γ_vert t) = 0 :=
    fun t ht ↦ by
      by_cases htt₁ : t ≤ t₁
      · simp only [γ_vert, htt₁, ↓reduceIte]
        exact (hg_ift_props (t, 0) (hvert_small_in t ⟨ht.1, htt₁⟩)).2.2.2.2.1
      · simp only [γ_vert, htt₁, ↓reduceIte]
        simpa using hγ_seg_kkt t ⟨le_of_lt (not_le.mp htt₁), le_of_lt ht.2⟩
  have hγ_vert_lip : ∀ t ∈ Set.Ioo (0 : ℝ) r_bar, ‖γ_vert t - z₀‖ ≤ C_N * t := fun t ht ↦ by
    by_cases htt₁ : t ≤ t₁
    · simp only [γ_vert, htt₁, ↓reduceIte]; exact hvert_small_lip t ⟨ht.1, htt₁⟩
    · simp only [γ_vert, htt₁, ↓reduceIte]
      have h1 := hγ_seg_lip t ⟨le_of_lt (not_le.mp htt₁), le_of_lt ht.2⟩
      have hnorm1 : ‖((1 : ℝ), (0 : H))‖ = 1 := by simp [Prod.norm_def]
      rw [hnorm1, mul_one] at h1
      have htri := norm_add_le (γ_seg t - g_ift (t₁, 0)) (g_ift (t₁, 0) - z₀)
      rw [sub_add_sub_cancel] at htri
      linarith [hvert_small_lip t₁ ⟨ht₁_pos, le_rfl⟩]
  have hγ_vert_cont : ContinuousOn γ_vert (Set.Ioo (0 : ℝ) r_bar) := fun t ht ↦ by
    have hcont_left : ContinuousOn (fun s : ℝ ↦ g_ift (s, (0 : H))) (Set.Ioc (0 : ℝ) t₁) :=
      fun s hs ↦ (ContinuousAt.comp (f := fun r : ℝ ↦ (r, (0 : H)))
        (hg_ift_props (s, 0) (hvert_small_in s hs)).2.2.2.2.2.1.continuousAt
        (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
    set a₀ : ℝ := min (t / 2) (t₁ / 2)
    have ha₀_pos : 0 < a₀ := lt_min (by linarith [ht.1]) (by linarith [ht₁_pos])
    have hpiece : ContinuousOn γ_vert (Set.Icc a₀ r_bar) :=
      continuousOn_Icc_piecewise (le_trans (min_le_right _ _) (by linarith)) (le_of_lt ht₁_lt_rbar)
        (hcont_left.mono fun s hs ↦ ⟨lt_of_lt_of_le ha₀_pos hs.1, hs.2⟩) hγ_seg_cont hγ_seg_a.symm
    exact (hpiece.continuousAt (Icc_mem_nhds
      (lt_of_le_of_lt (min_le_left _ _) (by linarith [ht.1])) ht.2)).continuousWithinAt
  have hhoriz_exists : ∀ p ∈ kktBox r_bar,
      ∃ γ : ℝ → GroupSubspace n I,
        γ 0 = γ_vert p.1 ∧ ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, kktMap Γ I zStar ((p.1, s • p.2), γ s) = 0) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ s - γ_vert p.1‖ ≤ C_N * s * ‖p.2‖) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ s - z₀‖ < c_N) := fun p hp ↦ by
    have hnorm_w : ‖((0 : ℝ), p.2)‖ = ‖p.2‖ := by simp [Prod.norm_def]
    obtain ⟨γ, hγ0, hγc, hγk, hγl, hγb⟩ :=
      exists_unique_kkt_segment Γ hCN hBall' (zero_le_one (α := ℝ)) (p_a := (p.1, (0 : H)))
        (v := ((0 : ℝ), p.2)) (z_a := γ_vert p.1)
        (fun s _ ↦ ⟨by simpa using hp.1, by simpa using le_trans (le_of_lt hp.2.1) hr_le_cN⟩)
        (hγ_vert_kkt p.1 ⟨hp.1, hp.2.1⟩)
        (by
          rw [hnorm_w, sub_zero, mul_one]
          linarith [hγ_vert_lip p.1 ⟨hp.1, hp.2.1⟩, mul_lt_mul_of_pos_left hp.2.1 hCN,
            mul_lt_mul_of_pos_left hp.2.2 hCN, hCN_rbar])
    exact ⟨γ, hγ0, hγc, fun s hs ↦ by simpa using hγk s hs,
      fun s hs ↦ by simpa [hnorm_w] using hγl s hs, hγb⟩
  let γ_h : ℝ × H → ℝ → GroupSubspace n I := fun p s ↦
    if hp : p ∈ kktBox r_bar then Classical.choose (hhoriz_exists p hp) s else z₀
  let g : ℝ × H → GroupSubspace n I := fun p ↦ γ_h p 1
  have hg_zero : g (0, 0) = z₀ := by simp [g, γ_h]
  have hγ_h_spec : ∀ p (hp : p ∈ kktBox r_bar),
      γ_h p 0 = γ_vert p.1 ∧ ContinuousOn (γ_h p) (Set.Icc (0 : ℝ) 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, kktMap Γ I zStar ((p.1, s • p.2), γ_h p s) = 0) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ_h p s - γ_vert p.1‖ ≤ C_N * s * ‖p.2‖) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ_h p s - z₀‖ < c_N) := fun p hp ↦ by
    have heq : γ_h p = Classical.choose (hhoriz_exists p hp) := by
      funext s; dsimp only [γ_h]; rw [dite_eq_left_of_eq_true (eq_true hp)]
    rw [heq]; exact Classical.choose_spec (hhoriz_exists p hp)
  have hg_cont_box : ∀ p₀ ∈ kktBox r_bar, ContinuousAt g p₀ := fun p₀ hp₀ ↦ by
    have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    let A : Set (Set.Icc (0 : ℝ) 1) := {s | ContinuousAt (fun p : ℝ × H ↦ γ_h p s.1) p₀}
    have hclaim : ∀ s₀ : Set.Icc (0 : ℝ) 1, ∃ ρ > 0,
        (∃ s₁ ∈ A, dist s₁ s₀ < ρ) → ∀ s : Set.Icc (0 : ℝ) 1, dist s s₀ < ρ → s ∈ A := fun s₀ ↦ by
      have hspec₀ := hγ_h_spec p₀ hp₀
      set q₀ : ℝ × H := (p₀.1, s₀.1 • p₀.2)
      set z_s₀ : GroupSubspace n I := γ_h p₀ s₀.1
      obtain ⟨hne_s₀, hN_s₀, _⟩ := hBall' z_s₀ (le_of_lt (hspec₀.2.2.2.2 s₀.1 s₀.2))
      obtain ⟨h, δ, hδ_pos, η, hη_pos, _, hh_cont, _, hh_kkt, hh_uniq⟩ :=
        exists_local_kkt_branch Γ (p₀ := q₀) (by exact hp₀.1) hne_s₀ hN_s₀
          (hspec₀.2.2.1 s₀.1 s₀.2)
      obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.continuousAt_iff.mp
        ((continuous_const.prodMk (continuous_subtype_val.smul continuous_const) :
          Continuous fun t : Set.Icc (0 : ℝ) 1 ↦ (p₀.1, t.1 • p₀.2)).continuousAt (x := s₀))
        (δ / 2) (by positivity)
      obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := Metric.continuousAt_iff.mp
        (hspec₀.2.1.comp_continuous continuous_subtype_val
          fun x : Set.Icc (0 : ℝ) 1 ↦ x.2).continuousAt (η / 2) (by positivity)
      refine ⟨min ρ₁ ρ₂, lt_min hρ₁_pos hρ₂_pos, fun ⟨s₁, hs₁A, hs₁_dist⟩ s hs_dist ↦ ?_⟩
      have hev_s₁ : ∀ᶠ p in 𝓝 p₀, γ_h p s₁.1 ∈ Metric.ball z_s₀ η :=
        hs₁A.eventually (Metric.isOpen_ball.mem_nhds
          (lt_trans (hρ₂ (lt_of_lt_of_le hs₁_dist (min_le_right _ _))) (by linarith)))
      have hev_eq : (fun p : ℝ × H ↦ γ_h p s.1) =ᶠ[𝓝 p₀] (fun p : ℝ × H ↦ h (p.1, s.1 • p.2)) := by
        filter_upwards [(isOpen_kktBox r_bar).mem_nhds hp₀, hev_s₁,
          Metric.ball_mem_nhds p₀ (by positivity : (0 : ℝ) < δ / 2)] with p hp_box hp_s₁ hp_dist
        set a' : ℝ := min s₁.1 s.1
        set b' : ℝ := max s₁.1 s.1
        have hIcc_sub : Set.Icc a' b' ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦
          ⟨le_trans (le_min s₁.2.1 s.2.1) ht.1, le_trans ht.2 (max_le s₁.2.2 s.2.2)⟩
        have h_in_ball : ∀ t ∈ Set.Icc a' b', (p.1, t • p.2) ∈ Metric.ball q₀ δ := fun t ht ↦ by
          have ht_in := hIcc_sub ht
          have ht_dist : dist (⟨t, ht_in⟩ : Set.Icc (0 : ℝ) 1) s₀ < ρ₁ := by
            have h1 : |s₁.1 - s₀.1| < ρ₁ := by
              simpa [Subtype.dist_eq, Real.dist_eq] using lt_of_lt_of_le hs₁_dist (min_le_left _ _)
            have h2 : |s.1 - s₀.1| < ρ₁ := by
              simpa [Subtype.dist_eq, Real.dist_eq] using lt_of_lt_of_le hs_dist (min_le_left _ _)
            rw [Subtype.dist_eq, Real.dist_eq, abs_lt]; rw [abs_lt] at h1 h2
            have ha' : min s₁.1 s.1 ≤ t := ht.1
            have hb' : t ≤ max s₁.1 s.1 := ht.2
            rcases min_le_iff.mp ha' with h | h <;> rcases le_max_iff.mp hb' with h' | h' <;>
              exact ⟨by dsimp; linarith, by dsimp; linarith⟩
          have hd2 : dist (p.1, t • p.2) (p₀.1, t • p₀.2) < δ / 2 := by
            rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
              Real.norm_of_nonneg ht_in.1]
            have hp_d : dist p p₀ < δ / 2 := Metric.mem_ball.mp hp_dist
            rw [Prod.dist_eq] at hp_d
            have h1 : ‖p.1 - p₀.1‖ < δ / 2 := by
              simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_left _ _) hp_d
            have h2 : ‖p.2 - p₀.2‖ < δ / 2 := by
              simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_right _ _) hp_d
            exact max_lt h1 (by nlinarith [ht_in.2, norm_nonneg (p.2 - p₀.2)])
          exact lt_of_le_of_lt (dist_triangle _ _ _) (by linarith [hρ₁ ht_dist])
        have hp_spec := hγ_h_spec p hp_box
        exact kkt_segment_unique Γ (⟨min_le_left _ _, le_max_left _ _⟩ : s₁.1 ∈ Set.Icc a' b')
          (continuous_const.prodMk (continuous_id.smul continuous_const)).continuousOn
          (fun _ _ ↦ hp_box.1) (hp_spec.2.1.mono hIcc_sub)
          (hh_cont.comp (continuous_const.prodMk (continuous_id.smul continuous_const)).continuousOn
            fun t ht ↦ h_in_ball t ht)
          (hh_uniq _ (h_in_ball s₁.1 ⟨min_le_left _ _, le_max_left _ _⟩)
            (γ_h p s₁.1) hp_s₁ (hp_spec.2.2.1 s₁.1 s₁.2))
          (fun t ht ↦
            let hB := hBall' (γ_h p t) (le_of_lt (hp_spec.2.2.2.2 t (hIcc_sub ht)))
            ⟨hp_spec.2.2.1 t (hIcc_sub ht), hB.1, hB.2.1⟩)
          (fun t ht ↦ (hh_kkt _ (h_in_ball t ht)).1) s.1 ⟨min_le_right _ _, le_max_right _ _⟩
      have hs_in_q₀ : (p₀.1, s.1 • p₀.2) ∈ Metric.ball q₀ δ :=
        lt_trans (hρ₁ (lt_of_lt_of_le hs_dist (min_le_left _ _))) (by linarith)
      exact ((hh_cont.continuousAt (Metric.isOpen_ball.mem_nhds hs_in_q₀)).comp
        (f := fun p : ℝ × H ↦ (p.1, s.1 • p.2))
        (continuous_fst.prodMk (continuous_const.smul continuous_snd)).continuousAt).congr
        hev_eq.symm
    have hA_open : IsOpen A := Metric.isOpen_iff.mpr fun s₀ hs₀ ↦
      let ⟨ρ, hρ_pos, hρ⟩ := hclaim s₀
      ⟨ρ, hρ_pos, fun s hs ↦ hρ ⟨s₀, hs₀, by simpa using hρ_pos⟩ s hs⟩
    have hA_closed : IsClosed A := isOpen_compl_iff.mp <| Metric.isOpen_iff.mpr fun s₀ hs₀ ↦
      let ⟨ρ, hρ_pos, hρ⟩ := hclaim s₀
      ⟨ρ, hρ_pos, fun s hs hsA ↦ hs₀ (hρ ⟨s, hsA, hs⟩ s₀ (by simpa using hρ_pos))⟩
    have h0_mem : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ A := by
      have hev : (fun p : ℝ × H ↦ γ_h p 0) =ᶠ[𝓝 p₀] (fun p : ℝ × H ↦ γ_vert p.1) := by
        filter_upwards [(isOpen_kktBox r_bar).mem_nhds hp₀] with p hp using (hγ_h_spec p hp).1
      exact ((hγ_vert_cont.continuousAt (Ioo_mem_nhds hp₀.1 hp₀.2.1)).comp
        continuous_fst.continuousAt).congr hev.symm
    have hA_univ : A = Set.univ := (isClopen_iff.mp ⟨hA_closed, hA_open⟩).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨⟨0, le_rfl, zero_le_one⟩, h0_mem⟩)
    have : (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) ∈ A := by rw [hA_univ]; trivial
    exact this
  have hg_fderiv_box : ∀ p₀ ∈ kktBox r_bar,
      HasStrictFDerivAt g (kktSolFDeriv Γ I (g p₀) p₀.1) p₀ := fun p₀ hp₀ ↦ by
    have hspec₀ := hγ_h_spec p₀ hp₀
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hkkt₀ : kktMap Γ I zStar (p₀, g p₀) = 0 := by simpa [g] using hspec₀.2.2.1 1 h1_mem
    obtain ⟨hne₀, hN₀, _⟩ := hBall' (g p₀) (le_of_lt (hspec₀.2.2.2.2 1 h1_mem))
    obtain ⟨h, δ, hδ_pos, η, hη_pos, _, _, hh_deriv, _, hh_uniq⟩ :=
      exists_local_kkt_branch Γ hp₀.1 hne₀ hN₀ hkkt₀
    refine hh_deriv.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds p₀ hδ_pos, (isOpen_kktBox r_bar).mem_nhds hp₀,
      (hg_cont_box p₀ hp₀).eventually (Metric.ball_mem_nhds _ hη_pos)]
      with p hp_ball hp_box hp_g
    exact (hh_uniq p hp_ball (g p) hp_g
      (by simpa [g] using (hγ_h_spec p hp_box).2.2.1 1 h1_mem)).symm
  refine ⟨g, hg_zero, fun p hp ↦ ?_, ?_⟩
  · have hspec := hγ_h_spec p hp
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hlip_p : ‖g p - z₀‖ ≤ C_N * (p.1 + ‖p.2‖) := by
      have h2 : ‖g p - γ_vert p.1‖ ≤ C_N * ‖p.2‖ := by simpa [g] using hspec.2.2.2.1 1 h1_mem
      have htri := norm_add_le (g p - γ_vert p.1) (γ_vert p.1 - z₀); rw [sub_add_sub_cancel] at htri
      linarith [hγ_vert_lip p.1 ⟨hp.1, hp.2.1⟩]
    have hball_p : ‖g p - z₀‖ < c_N := hspec.2.2.2.2 1 h1_mem
    have hB := hBall (g p) (le_of_lt hball_p)
    exact ⟨hlip_p, hball_p, hB.1, hB.2.1, hB.2.2.1, by simpa [g] using hspec.2.2.1 1 h1_mem,
      hg_fderiv_box p hp, hB.2.2.2 p.1 (le_of_lt hp.1) (le_trans (le_of_lt hp.2.1) hr_le_cN)⟩
  · set c_loc : ℝ := min (min t₁ (δ_ift / 2)) 1
    refine ⟨c_loc, lt_min (lt_min ht₁_pos (by positivity)) zero_lt_one,
      fun p ⟨hp_cone, hp_box⟩ ↦ ?_⟩
    have hcloc_le_cift : c_loc ≤ c_ift :=
      le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) ht₁_le_cift
    have hseg_eq : g p = g_ift p := by
      have hspec := hγ_h_spec p hp_box
      have h_in_cift : ∀ s ∈ Set.Icc (0 : ℝ) 1, (p.1, s • p.2) ∈ conicRegion c_ift := fun s hs ↦
        ⟨hp_cone.1, le_trans hp_cone.2.1 hcloc_le_cift, by
          rw [norm_smul, Real.norm_of_nonneg hs.1]
          have h1 : s * ‖p.2‖ ≤ ‖p.2‖ := by nlinarith [hs.2, norm_nonneg p.2]
          exact le_trans h1 (le_trans hp_cone.2.2
            (mul_le_mul_of_nonneg_right hcloc_le_cift (le_of_lt hp_cone.1)))⟩
      have h_init : γ_h p 0 = g_ift (p.1, (0 : ℝ) • p.2) := by
        rw [hspec.1, zero_smul]
        have hp1_le : p.1 ≤ t₁ :=
          le_trans hp_cone.2.1 (le_trans (min_le_left _ _) (min_le_left _ _))
        simp [γ_vert, hp1_le]
      have h_cont_ift : ContinuousOn (fun s : ℝ ↦ g_ift (p.1, s • p.2)) (Set.Icc (0 : ℝ) 1) :=
        fun s hs ↦ (ContinuousAt.comp (f := fun r : ℝ ↦ (p.1, r • p.2))
          (hg_ift_props _ (h_in_cift s hs)).2.2.2.2.2.1.continuousAt
          (continuous_const.prodMk
            (continuous_id.smul continuous_const)).continuousAt).continuousWithinAt
      simpa [g] using kkt_segment_unique Γ (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
        (continuous_const.prodMk (continuous_id.smul continuous_const)).continuousOn
        (fun _ _ ↦ hp_cone.1) hspec.2.1 h_cont_ift h_init
        (fun s hs ↦
          let hB := hBall' (γ_h p s) (le_of_lt (hspec.2.2.2.2 s hs))
          ⟨hspec.2.2.1 s hs, hB.1, hB.2.1⟩)
        (fun s hs ↦ (hg_ift_props _ (h_in_cift s hs)).2.2.2.2.1) 1 ⟨zero_le_one, le_rfl⟩
    rw [hseg_eq]
    exact (hg_ift_props p (conicRegion_mono hcloc_le_cift hp_cone)).1

/-- Section 4.3 maximal KKT continuation: under `(N)` and `(IC)`, there exist constants
`c_N > 0`, `C_N > 0` (from `exists_kktBall_bound`, depending only on `Γ_I` and `z^*_I`) and a
strictly Fréchet differentiable KKT branch `g` on `kktBox (min c_N (c_N / (4 * C_N)))` satisfying
`‖g (λ, w) - z^*_I‖ ≤ C_N * (λ + ‖w‖)` and extending the Theorem 1 minimizer branch near `(0, 0)`.
-/
theorem kktContinuation_exists (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    {I : Finset ι} {zStar : GroupSpace n} (hSupp : groupSupport zStar = I)
    (hN : SatisfiesNullspaceCondition Γ I zStar) (hIC : SatisfiesIC Γ I zStar) :
    ∃ c_N > 0, ∃ C_N > 0, ∃ g : ℝ × H → GroupSubspace n I,
      g (0, 0) = restrictToSupport I zStar ∧
      (∀ p ∈ kktBox (min c_N (c_N / (4 * C_N))),
        ‖g p - restrictToSupport I zStar‖ ≤ C_N * (p.1 + ‖p.2‖) ∧
        ‖g p - restrictToSupport I zStar‖ < c_N ∧
        (∀ i : I, ‖g p i - zStar i.1‖ ≤ (1 / 2 : ℝ) * ‖zStar i.1‖) ∧
        (∀ i : I, g p i ≠ 0) ∧
        SatisfiesNullspaceCondition Γ I (extendByZero I (g p)) ∧
        kktMap Γ I zStar (p, g p) = 0 ∧
        HasStrictFDerivAt g (kktSolFDeriv Γ I (g p) p.1) p ∧
        ‖kktSolFDeriv Γ I (g p) p.1‖ ≤ C_N) ∧
      ∃ c_loc > 0, ∀ p ∈ conicRegion c_loc ∩ kktBox (min c_N (c_N / (4 * C_N))),
        IsGroupLassoMinimizer Γ (groupOp Γ zStar + p.2) p.1 (extendByZero I (g p)) := by
  obtain ⟨c_N, hcN, C_N, hCN, hBall⟩ := exists_kktBall_bound Γ hSupp hN
  obtain ⟨g, hg⟩ := kktContinuation_of_bound Γ hSupp hN hIC hcN hCN hBall
  exact ⟨c_N, hcN, C_N, hCN, g, hg⟩

end RayContinuation

end

end Papers.arxiv_2311_09928
