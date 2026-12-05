module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Allen, Edward Bryden, "Exploring a
   modification of dp convergence", arXiv:2311.13450 (v4), https://arxiv.org/abs/2311.13450, DOI:
   https://doi.org/10.1016/j.na.2024.113598. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearPotentialPDE.NeumannPLaplacian
public import PaperLib.Geometry.RiemannianMetric.DistanceVolume
public import PaperLib.Geometry.RiemannianMetric.DpRigidity
public import PaperLib.Geometry.RiemannianMetric.RelativeSpectral

import PaperLib.Geometry.Riemannian.ManifoldMorreyCompactness

/-!
# Core Definitions, Modified `d_p` Distance, and Technical Lemmas

This module formalizes the foundational objects and technical lemmas from Brian Allen and Edward
Bryden, *Exploring a modification of `d_p` convergence* (`arXiv:2311.13450v4`,
`d_pFinal_v4.tex`):

* Section 1: the `ℝ≥0∞`-valued Hölder seminorm `holderSeminorm` (`\mathcal{H}_{p,g_0}`), weak
  `W^{1,p}` gradient energy admissibility `HasWeakGradEnergyLe` and `IsAdmissibleModifiedDp`,
  the modified `d_p` distance `modifiedDpDist` (`d^D_{p,g,g_0}`), its scaling law, `C^1` density
  equivalence, Morrey threshold coincidence with `g.dpDist p`, positivity, and continuity.
* Section 2: the manifold class `ManifoldClass` (`\mathcal{N}_{g_0}(q_1, q_2, V_1, V_2, D)`,
  Definition 1.2).
* Section 3: simultaneous diagonalization (`normDeterminant_diagonalize`, Definition 2.8),
  determinant–norm bounds (`det_le_metricNorm_rpow`, `invDet_le_invMetricNorm_rpow`, Lemma 2.9),
  the metric Cauchy–Schwarz inequality and inverse-metric symmetry (`metricCauchy_bilinear`,
  `metricCauchy_abs_bilinear`, `metricCauchy_invMetric_symm`, Lemma 2.10), and the snowflake
  reverse triangle inequality (`abs_rpow_sub_abs_rpow_le`, Proposition 2.11).
-/

public section

namespace Papers.arxiv_2311_13450

open Bundle Filter Manifold MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Pointwise Topology

noncomputable section

/-! ### Section 1: Hölder Seminorm, Admissible Class, and Modified `d_p` Distance -/

section HolderSeminorm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k₀ : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The `(p - n) / p`-Hölder seminorm `\mathcal{H}_{p,g_0}(f)` with respect to a background
Riemannian metric `g₀`, valued in `ℝ≥0∞` so unbounded functions map to `⊤` rather than `0`. -/
def holderSeminorm
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) (f : M → ℝ) : ℝ≥0∞ :=
  ⨆ (x : M) (y : M),
    ENNReal.ofReal |f x - f y| /
      (g₀.edist x y) ^ ((p - (Module.finrank ℝ E : ℝ)) / p)

/-- Unfolding identity for `holderSeminorm`. -/
theorem holderSeminorm_def
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) (f : M → ℝ) :
    holderSeminorm g₀ p f =
      ⨆ (x : M) (y : M),
        ENNReal.ofReal |f x - f y| /
          (g₀.edist x y) ^ ((p - (Module.finrank ℝ E : ℝ)) / p) := by
  rw [holderSeminorm]

/-- Characterization of `holderSeminorm g₀ p f ≤ ENNReal.ofReal D` as the pointwise Hölder
inequality `|f x - f y| ≤ D * (g₀.edist x y).toReal ^ ((p - n) / p)` on a connected `T₃`
manifold when `0 < dim M < p` and `0 ≤ D`. -/
theorem holderSeminorm_le_ofReal_iff [T3Space M] [ConnectedSpace M]
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    {p D : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    (hD : 0 ≤ D) (f : M → ℝ) :
    holderSeminorm g₀ p f ≤ ENNReal.ofReal D ↔
      ∀ x y : M, |f x - f y| ≤
        D * (g₀.edist x y).toReal ^ ((p - (Module.finrank ℝ E : ℝ)) / p) := by
  set α : ℝ := (p - (Module.finrank ℝ E : ℝ)) / p
  have hp0 : 0 < p := lt_trans (Nat.cast_pos.mpr hn) hp
  have hα : 0 < α := div_pos (sub_pos.mpr hp) hp0
  rw [holderSeminorm_def, iSup₂_le_iff]
  refine forall₂_congr fun x y ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp [Real.zero_rpow hα.ne']
  · have hd0 : g₀.edist x y ≠ 0 := by rwa [ne_eq, g₀.edist_eq_zero_iff]
    have hdtop : g₀.edist x y ≠ ⊤ := ne_of_lt <|
      g₀.edist_lt_top_iff_mem_connectedComponent.mpr
        (by rw [PreconnectedSpace.connectedComponent_eq_univ x]; exact Set.mem_univ y)
    have hpow_ne0 : (g₀.edist x y) ^ α ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hd0) hdtop).ne'
    have hpow_top : (g₀.edist x y) ^ α ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hα.le hdtop
    have hpow_eq : (g₀.edist x y) ^ α = ENNReal.ofReal ((g₀.edist x y).toReal ^ α) := by
      rw [← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hd0 hdtop), ENNReal.ofReal_toReal hdtop]
    rw [ENNReal.div_le_iff hpow_ne0 hpow_top, hpow_eq, ← ENNReal.ofReal_mul hD,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hD (Real.rpow_nonneg ENNReal.toReal_nonneg _))]

/-- Constant functions have zero Hölder seminorm. -/
@[simp]
theorem holderSeminorm_const
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    (p c : ℝ) : holderSeminorm g₀ p (fun _ ↦ c) = 0 := by
  simp [holderSeminorm_def]

/-- The zero function has zero Hölder seminorm. -/
@[simp]
theorem holderSeminorm_zero
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) : holderSeminorm g₀ p 0 = 0 :=
  holderSeminorm_const g₀ p 0

/-- Negation preserves the Hölder seminorm. -/
@[simp]
theorem holderSeminorm_neg
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) (f : M → ℝ) : holderSeminorm g₀ p (-f) = holderSeminorm g₀ p f := by
  simp only [holderSeminorm_def, Pi.neg_apply, neg_sub_neg, abs_sub_comm]

/-- Scalar homogeneity of `holderSeminorm`. -/
theorem holderSeminorm_smul
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    (p c : ℝ) (f : M → ℝ) :
    holderSeminorm g₀ p (c • f) = ENNReal.ofReal |c| * holderSeminorm g₀ p f := by
  rw [holderSeminorm_def, holderSeminorm_def]
  simp_rw [ENNReal.mul_iSup]
  refine iSup_congr fun x ↦ iSup_congr fun y ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg c),
    mul_div_assoc]

/-- Subadditivity (triangle inequality) of `holderSeminorm`. -/
theorem holderSeminorm_add_le
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) (f₁ f₂ : M → ℝ) :
    holderSeminorm g₀ p (f₁ + f₂) ≤ holderSeminorm g₀ p f₁ + holderSeminorm g₀ p f₂ := by
  rw [holderSeminorm_def]
  refine iSup₂_le fun x y ↦ ?_
  have habs : |(f₁ + f₂) x - (f₁ + f₂) y| ≤ |f₁ x - f₁ y| + |f₂ x - f₂ y| := by
    simpa only [Pi.add_apply, add_sub_add_comm] using abs_add_le (f₁ x - f₁ y) (f₂ x - f₂ y)
  calc ENNReal.ofReal |(f₁ + f₂) x - (f₁ + f₂) y| /
        (g₀.edist x y) ^ ((p - (Module.finrank ℝ E : ℝ)) / p)
      ≤ ENNReal.ofReal (|f₁ x - f₁ y| + |f₂ x - f₂ y|) /
          (g₀.edist x y) ^ ((p - (Module.finrank ℝ E : ℝ)) / p) :=
        ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal habs) _
    _ = ENNReal.ofReal |f₁ x - f₁ y| /
          (g₀.edist x y) ^ ((p - (Module.finrank ℝ E : ℝ)) / p) +
        ENNReal.ofReal |f₂ x - f₂ y| /
          (g₀.edist x y) ^ ((p - (Module.finrank ℝ E : ℝ)) / p) := by
        rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ENNReal.add_div]
    _ ≤ holderSeminorm g₀ p f₁ + holderSeminorm g₀ p f₂ := by
        rw [holderSeminorm_def, holderSeminorm_def]
        exact add_le_add (le_iSup₂_of_le x y le_rfl) (le_iSup₂_of_le x y le_rfl)

/-- Scale invariance of `holderSeminorm` under simultaneous metric rescaling `g₀ ↦ λ² g₀` and
function rescaling `f ↦ λ^((p - n) / p) • f` for `λ > 0`. -/
theorem holderSeminorm_rescale_const_sq
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    {p lam : ℝ} (hlam : 0 < lam) (f : M → ℝ) :
    holderSeminorm
        (g₀.rescale (fun _ ↦ lam ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_pos hlam))
        p (lam ^ ((p - (Module.finrank ℝ E : ℝ)) / p) • f) =
      holderSeminorm g₀ p f := by
  set α : ℝ := (p - (Module.finrank ℝ E : ℝ)) / p
  have hlamα : 0 < lam ^ α := Real.rpow_pos_of_pos hlam α
  have hlam_eq : (ENNReal.ofReal lam) ^ α = ENNReal.ofReal (lam ^ α) :=
    ENNReal.ofReal_rpow_of_pos hlam
  have hne0 : ENNReal.ofReal (lam ^ α) ≠ 0 := (ENNReal.ofReal_pos.mpr hlamα).ne'
  rw [holderSeminorm_def, holderSeminorm_def]
  refine iSup_congr fun x ↦ iSup_congr fun y ↦ ?_
  have hmul_rpow :
      (ENNReal.ofReal lam * g₀.edist x y) ^ α =
        ENNReal.ofReal (lam ^ α) * (g₀.edist x y) ^ α := by
    rw [← hlam_eq]
    by_cases hd0 : g₀.edist x y = 0
    · rw [hd0, mul_zero]
      rcases lt_trichotomy α 0 with hlt | hα0 | hgt
      · rw [ENNReal.zero_rpow_of_neg hlt, ENNReal.mul_top (hlam_eq ▸ hne0)]
      · rw [hα0]; simp
      · rw [ENNReal.zero_rpow_of_pos hgt, mul_zero]
    · by_cases hdtop : g₀.edist x y = ⊤
      · rw [hdtop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hlam).ne']
        rcases lt_trichotomy α 0 with hlt | hα0 | hgt
        · rw [ENNReal.top_rpow_of_neg hlt, mul_zero]
        · rw [hα0]; simp
        · rw [ENNReal.top_rpow_of_pos hgt, ENNReal.mul_top (hlam_eq ▸ hne0)]
      · exact ENNReal.mul_rpow_of_ne_zero (ENNReal.ofReal_pos.mpr hlam).ne' hd0 α
  rw [g₀.edist_rescale_const_sq hlam x y, hmul_rpow]
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hlamα,
    ENNReal.ofReal_mul hlamα.le]
  exact ENNReal.mul_div_mul_left _ _ hne0 ENNReal.ofReal_ne_top

end HolderSeminorm

section WeakGradEnergy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [LindelofSpace M]

/-- Admissibility condition for the `p`-Dirichlet energy: `f` is continuous on `M` and admits a
weak `W^{1,p}` Riemannian gradient on `WithMetric g` with `∫ ‖∇^g f‖_g^p dV_g ≤ 1`. -/
def HasWeakGradEnergyLe
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) (f : M → ℝ) : Prop :=
  Continuous f ∧ ∃ grad : (x : WithMetric g) → TangentSpace I x,
    TauCeti.Manifold.HasWeakMGradientLp I p (f ∘ WithMetric.ofWithMetric) grad ∧
    (∫ x : WithMetric g, ‖grad x‖ ^ p ∂(TauCeti.riemannianVolume I (WithMetric g))) ≤ 1

/-- Unfolding equivalence for `HasWeakGradEnergyLe`. -/
theorem hasWeakGradEnergyLe_iff
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) (f : M → ℝ) :
    HasWeakGradEnergyLe g p f ↔
      Continuous f ∧ ∃ grad : (x : WithMetric g) → TangentSpace I x,
        TauCeti.Manifold.HasWeakMGradientLp I p (f ∘ WithMetric.ofWithMetric) grad ∧
        (∫ x : WithMetric g, ‖grad x‖ ^ p ∂(TauCeti.riemannianVolume I (WithMetric g))) ≤ 1 :=
  Iff.rfl

private lemma hasWeakGradEnergyLe_of_inner_eq_sq_mul
    (g₁ g₂ : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p c : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hinner : ∀ x u v, g₂.inner x u v = c ^ 2 * g₁.inner x u v)
    {f : M → ℝ} (hf : HasWeakGradEnergyLe g₁ p f) :
    HasWeakGradEnergyLe g₂ p
      (fun x ↦ c ^ ((p - (Module.finrank ℝ E : ℝ)) / p) * f x) := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  set n := Module.finrank ℝ E
  set α : ℝ := c ^ ((p - (n : ℝ)) / p)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hc _
  obtain ⟨hf_cont, grad, hW, hE⟩ := hf
  obtain ⟨hu_lp, hg_lp, uSeq, huSeq, hint_u, hint_g, hconv_u, hconv_g⟩ :=
    (TauCeti.Manifold.hasWeakMGradientLp_iff ..).mp hW
  let φ : WithMetric g₂ ≃ₜ WithMetric g₁ :=
    (WithMetric.homeomorph g₂).trans (WithMetric.homeomorph g₁).symm
  have hφ_apply : ∀ x : WithMetric g₂, φ x = WithMetric.toWithMetric g₁ x.ofWithMetric := fun x ↦ by
    simp [φ, WithMetric.coe_homeomorph, WithMetric.coe_homeomorph_symm]
  have hφ_c1 : ContMDiff I I 1 φ := by
    have : (φ : WithMetric g₂ → WithMetric g₁) =
        WithMetric.toWithMetric g₁ ∘ WithMetric.ofWithMetric := funext hφ_apply
    rw [this]
    exact (WithMetric.contMDiff_toWithMetric (k := 1)).comp
      (WithMetric.contMDiff_ofWithMetric (k := 1))
  let μ₁ := TauCeti.riemannianVolume I (WithMetric g₁)
  let μ₂ := TauCeti.riemannianVolume I (WithMetric g₂)
  have hvol_ratio : ∀ x : M, g₁.volumeRatio g₂ x = c ^ n := fun x ↦ by
    have hle := g₁.volumeRatio_le_rpow_of_forall_inner_le (sq_pos_of_pos hc)
      (fun z v ↦ (hinner z v v).le) x
    have hge := g₁.rpow_le_volumeRatio_of_forall_inner_le (sq_nonneg c)
      (fun z v ↦ (hinner z v v).ge) x
    have hrpow : (c ^ 2) ^ ((n : ℝ) / 2) = c ^ n := by
      rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le, Nat.cast_ofNat,
        mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    exact le_antisymm (hle.trans_eq hrpow) (hrpow ▸ hge)
  have hvol_eq : g₂.volume = ENNReal.ofReal (c ^ n) • g₁.volume := by
    rw [g₁.volume_eq_withDensity_volumeRatio g₂,
      show (fun x ↦ ENNReal.ofReal (g₁.volumeRatio g₂ x)) = fun _ ↦ ENNReal.ofReal (c ^ n) from
        funext fun x ↦ by rw [hvol_ratio x], withDensity_const]
  have hμ₂_eq : μ₂ = ENNReal.ofReal (c ^ n) • μ₁.map φ.symm := by
    let e₁ : WithMetric g₁ ≃ᵐ M := (WithMetric.homeomorph g₁).toMeasurableEquiv
    have he₁ : (e₁ : WithMetric g₁ → M) = WithMetric.ofWithMetric :=
      WithMetric.coe_homeomorph g₁
    have h1 : (μ₂.map φ).map e₁ = (ENNReal.ofReal (c ^ n) • μ₁).map e₁ := by
      rw [Measure.map_map e₁.measurable φ.continuous.measurable,
        Measure.map_smul (hf := e₁.measurable.aemeasurable)]
      have hcomp : (e₁ : WithMetric g₁ → M) ∘ φ = WithMetric.ofWithMetric := funext fun x ↦ by
        simp [he₁, hφ_apply]
      rw [hcomp, he₁]
      rwa [Bundle.ContMDiffRiemannianMetric.volume_def,
        Bundle.ContMDiffRiemannianMetric.volume_def] at hvol_eq
    have hmap := congrArg (Measure.map e₁.symm) h1
    simp only [Measure.map_map e₁.symm.measurable e₁.measurable,
      MeasurableEquiv.symm_comp_self, Measure.map_id] at hmap
    have h := congrArg (Measure.map φ.symm) hmap
    rw [Measure.map_map φ.symm.continuous.measurable φ.continuous.measurable,
      Homeomorph.symm_comp_self, Measure.map_id,
      Measure.map_smul (hf := φ.symm.continuous.measurable.aemeasurable)] at h
    exact h
  let T (x : WithMetric g₂) : TangentSpace I (φ x) →ₗ[ℝ] TangentSpace I x :=
    { toFun := fun w ↦ w
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinner_eq : ∀ {g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)}
      (x : WithMetric g) (u v : TangentSpace I x),
      @inner ℝ (TangentSpace I x) _ u v = g.inner x.ofWithMetric u v := fun x u v ↦ by
    rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric]; rfl
  have hnorm_g₂ : ∀ (x : WithMetric g₂) (w : TangentSpace I (φ x)),
      @norm (TangentSpace I x) _ (T x w) = c * @norm (TangentSpace I (φ x)) _ w := fun x w ↦ by
    rw [@norm_eq_sqrt_real_inner (TangentSpace I x),
      @norm_eq_sqrt_real_inner (TangentSpace I (φ x)),
      hinner_eq x (T x w) (T x w), hinner_eq (φ x) w w,
      hinner x.ofWithMetric (T x w) (T x w), Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    have heq : g₁.inner x.ofWithMetric (T x w) (T x w) = g₁.inner (φ x).ofWithMetric w w := by
      rw [hφ_apply]; rfl
    rw [heq]
  have hmgrad_comp : ∀ {u : WithMetric g₁ → ℝ}, ContMDiff I 𝓘(ℝ) 1 u → ∀ x : WithMetric g₂,
      TauCeti.Manifold.mgradient I (fun z : WithMetric g₂ ↦ α * u (φ z)) x =
        (α * c⁻¹ ^ 2) • T x (TauCeti.Manifold.mgradient I u (φ x)) := fun {u} hu x ↦ by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [TauCeti.Manifold.inner_mgradient, inner_smul_left, conj_trivial,
      hinner_eq x (T x (TauCeti.Manifold.mgradient I u (φ x))) v,
      hinner x.ofWithMetric (T x (TauCeti.Manifold.mgradient I u (φ x))) v]
    have heq : g₁.inner x.ofWithMetric (T x (TauCeti.Manifold.mgradient I u (φ x))) v =
        g₁.inner (φ x).ofWithMetric (TauCeti.Manifold.mgradient I u (φ x)) v := by
      rw [hφ_apply]; rfl
    rw [heq, show α * c⁻¹ ^ 2 * (c ^ 2 * g₁.inner (φ x).ofWithMetric
        (TauCeti.Manifold.mgradient I u (φ x)) v) =
        α * g₁.inner (φ x).ofWithMetric (TauCeti.Manifold.mgradient I u (φ x)) v by
          field_simp [hc.ne']]
    let v₁ : TangentSpace I (φ x) := v
    have hgrad₁ : g₁.inner (φ x).ofWithMetric (TauCeti.Manifold.mgradient I u (φ x)) v₁ =
        mvfderiv I u (φ x) v₁ := by
      have h := TauCeti.Manifold.inner_mgradient (I := I) (f := u) (x := φ x) (v := v₁)
      rwa [hinner_eq (φ x) (TauCeti.Manifold.mgradient I u (φ x)) v₁] at h
    have hgrad₁' : g₁.inner (φ x).ofWithMetric (TauCeti.Manifold.mgradient I u (φ x)) v =
        mvfderiv I u (φ x) v₁ := hgrad₁
    rw [hgrad₁']
    have hφ_hd : HasMFDerivAt I I φ x
        ((ContinuousLinearMap.id ℝ (TangentSpace I x.ofWithMetric)).comp
          (ContinuousLinearMap.id ℝ (TangentSpace I x))) := by
      have hφ_eq : (φ : WithMetric g₂ → WithMetric g₁) =
          WithMetric.toWithMetric g₁ ∘ WithMetric.ofWithMetric := funext hφ_apply
      rw [hφ_eq]
      exact (WithMetric.hasMFDerivAt_toWithMetric (g := g₁) x.ofWithMetric).comp x
        (WithMetric.hasMFDerivAt_ofWithMetric x)
    have hhd : HasMFDerivAt I 𝓘(ℝ) (fun z : WithMetric g₂ ↦ α * u (φ z)) x
        (α • (mvfderiv I u (φ x)).comp
          ((ContinuousLinearMap.id ℝ (TangentSpace I x.ofWithMetric)).comp
            (ContinuousLinearMap.id ℝ (TangentSpace I x)))) :=
      (((hu.mdifferentiable one_ne_zero (φ x)).hasMFDerivAt.comp x hφ_hd).const_smul α)
    exact DFunLike.congr_fun hhd.mfderiv v
  let grad' : (x : WithMetric g₂) → TangentSpace I x := fun x ↦ (α * c⁻¹ ^ 2) • T x (grad (φ x))
  have hgrad'_norm : ∀ x : WithMetric g₂,
      @norm (TangentSpace I x) _ (grad' x) =
        (α * c⁻¹) * @norm (TangentSpace I (φ x)) _ (grad (φ x)) := fun x ↦ by
    dsimp only [grad']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hnorm_g₂]
    field_simp [hc.ne']
  have hαc_pow : c ^ n * (α * c⁻¹) ^ p = 1 := by
    rw [Real.mul_rpow hα_pos.le (inv_nonneg.mpr hc.le), Real.inv_rpow hc.le,
      ← Real.rpow_neg hc.le, ← Real.rpow_natCast c n]
    dsimp only [α]
    rw [← Real.rpow_mul hc.le, div_mul_cancel₀ _ hp.ne', ← Real.rpow_add hc, ← Real.rpow_add hc]
    ring_nf; exact Real.rpow_zero c
  have hme : MeasurableEmbedding (φ.symm : WithMetric g₁ → WithMetric g₂) :=
    φ.symm.toMeasurableEquiv.measurableEmbedding
  have hmemLp_push : ∀ {ψ : WithMetric g₁ → ℝ},
      MemLp ψ (ENNReal.ofReal p) μ₁ → MemLp (ψ ∘ φ) (ENNReal.ofReal p) μ₂ := by
    intro ψ hψ
    rw [hμ₂_eq]
    refine MemLp.smul_measure ?_ ENNReal.ofReal_ne_top
    exact (hme.memLp_map_measure_iff (p := ENNReal.ofReal p) (μ := μ₁) (g := ψ ∘ φ)).mpr
      (by simpa only [Function.comp_assoc, Homeomorph.self_comp_symm, Function.comp_id] using hψ)
  have hint_push : ∀ {ψ : WithMetric g₁ → ℝ}, Integrable ψ μ₁ →
      Integrable (ψ ∘ φ) μ₂ ∧ ∫ x, ψ (φ x) ∂μ₂ = c ^ n * ∫ y, ψ y ∂μ₁ := by
    intro ψ hψ
    have hi1 : Integrable (ψ ∘ φ) (μ₁.map φ.symm) := (hme.integrable_map_iff (g := ψ ∘ φ)).mpr
      (by simpa only [Function.comp_assoc, Homeomorph.self_comp_symm, Function.comp_id] using hψ)
    refine ⟨hμ₂_eq ▸ hi1.smul_measure ENNReal.ofReal_ne_top, ?_⟩
    rw [hμ₂_eq, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hc.le n), smul_eq_mul,
      hme.integral_map]
    simp only [Homeomorph.apply_symm_apply]
  have hfun_u : ∀ k, (fun x : WithMetric g₂ ↦ |α * uSeq k (φ x) - α * f x.ofWithMetric| ^ p) =
      fun x ↦ α ^ p * ((fun y : WithMetric g₁ ↦ |uSeq k y - (f ∘ WithMetric.ofWithMetric) y| ^ p) ∘
        φ) x :=
    fun k ↦ funext fun x ↦ by
      simp only [Function.comp_apply, ← mul_sub, abs_mul, abs_of_pos hα_pos,
        Real.mul_rpow hα_pos.le (abs_nonneg _), hφ_apply, WithMetric.ofWithMetric_toWithMetric]
  have hfun_g : ∀ k, (fun x : WithMetric g₂ ↦
        ‖TauCeti.Manifold.mgradient I (fun z ↦ α * uSeq k (φ z)) x - grad' x‖ ^ p) =
      fun x ↦ (α * c⁻¹) ^ p *
        ((fun y : WithMetric g₁ ↦ ‖TauCeti.Manifold.mgradient I (uSeq k) y - grad y‖ ^ p) ∘
          φ) x := fun k ↦ funext fun x ↦ by
    rw [hmgrad_comp (huSeq k)]
    dsimp only [grad']
    rw [← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hnorm_g₂,
      show α * c⁻¹ ^ 2 * (c * ‖TauCeti.Manifold.mgradient I (uSeq k) (φ x) - grad (φ x)‖) =
        (α * c⁻¹) * ‖TauCeti.Manifold.mgradient I (uSeq k) (φ x) - grad (φ x)‖ by
          field_simp [hc.ne'], Real.mul_rpow (by positivity) (norm_nonneg _)]
    rfl
  refine ⟨continuous_const.mul hf_cont, grad', ?_, ?_⟩
  · rw [TauCeti.Manifold.hasWeakMGradientLp_iff]
    refine ⟨?_, ?_, fun k x ↦ α * uSeq k (φ x),
      fun k ↦ contMDiff_const.mul ((huSeq k).comp hφ_c1),
      fun k ↦ (hfun_u k).symm ▸ (hint_push (hint_u k)).1.const_mul (α ^ p),
      fun k ↦ (hfun_g k).symm ▸ (hint_push (hint_g k)).1.const_mul ((α * c⁻¹) ^ p), ?_, ?_⟩
    · have hfu : ((fun x ↦ α * f x) ∘ WithMetric.ofWithMetric) =
          α • ((f ∘ WithMetric.ofWithMetric) ∘ φ) := funext fun x ↦ by
        simp [hφ_apply]
      rw [hfu]; exact (hmemLp_push hu_lp).const_smul α
    · have hfn : (fun x : WithMetric g₂ ↦ @norm (TangentSpace I x) _ (grad' x)) =
          (α * c⁻¹) • ((fun y : WithMetric g₁ ↦ @norm (TangentSpace I y) _ (grad y)) ∘ φ) :=
        funext hgrad'_norm
      rw [hfn]; exact (hmemLp_push hg_lp).const_smul (α * c⁻¹)
    · have hseq : (fun k ↦ ∫ x : WithMetric g₂,
            |α * uSeq k (φ x) - α * f x.ofWithMetric| ^ p ∂μ₂) =
          fun k ↦ (α ^ p * c ^ n) *
            ∫ y : WithMetric g₁, |uSeq k y - (f ∘ WithMetric.ofWithMetric) y| ^ p ∂μ₁ :=
        funext fun k ↦ by
          have h2 := (hint_push (hint_u k)).2
          rw [hfun_u k, integral_const_mul]
          dsimp only [Function.comp_apply] at h2 ⊢
          rw [h2, ← mul_assoc]
      dsimp only [Function.comp_apply]
      rw [hseq]; simpa only [mul_zero] using hconv_u.const_mul (α ^ p * c ^ n)
    · have hseq : (fun k ↦ ∫ x : WithMetric g₂,
            ‖TauCeti.Manifold.mgradient I (fun z ↦ α * uSeq k (φ z)) x - grad' x‖ ^ p ∂μ₂) =
          fun k ↦ ∫ y : WithMetric g₁,
            ‖TauCeti.Manifold.mgradient I (uSeq k) y - grad y‖ ^ p ∂μ₁ := funext fun k ↦ by
        rw [hfun_g k, integral_const_mul]
        dsimp only [Function.comp_apply]
        rw [(hint_push (hint_g k)).2, ← mul_assoc, mul_comm ((α * c⁻¹) ^ p), hαc_pow, one_mul]
      dsimp only
      rw [hseq]; exact hconv_g
  · have hfun : (fun x : WithMetric g₂ ↦ ‖grad' x‖ ^ p) =
        fun x ↦ (α * c⁻¹) ^ p * ‖grad (φ x)‖ ^ p := funext fun x ↦ by
      rw [hgrad'_norm x, Real.mul_rpow (by positivity) (norm_nonneg _)]
    rw [hfun, integral_const_mul, (hint_push (hW.integrable_norm_rpow hp)).2, ← mul_assoc,
      mul_comm ((α * c⁻¹) ^ p), hαc_pow, one_mul]
    exact hE

/-- Scale invariance of `HasWeakGradEnergyLe` under simultaneous metric rescaling `g ↦ λ² g` and
function rescaling `f ↦ λ^((p - n) / p) * f` for `λ > 0`, `p > 0`. -/
theorem hasWeakGradEnergyLe_rescale_const_sq
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) (f : M → ℝ) :
    HasWeakGradEnergyLe
        (g.rescale (fun _ ↦ lam ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_pos hlam))
        p (fun x ↦ lam ^ ((p - (Module.finrank ℝ E : ℝ)) / p) * f x) ↔
      HasWeakGradEnergyLe g p f := by
  set g' := g.rescale (fun _ ↦ lam ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_pos hlam)
  set α : ℝ := (p - (Module.finrank ℝ E : ℝ)) / p
  constructor
  · intro hf'
    have hback := hasWeakGradEnergyLe_of_inner_eq_sq_mul g' g hp (inv_pos.mpr hlam)
      (fun x u v ↦ by
        simp only [g', Bundle.ContMDiffRiemannianMetric.rescale_inner]
        field_simp [hlam.ne']) hf'
    have heq : (fun x ↦ (lam⁻¹) ^ α * (lam ^ α * f x)) = f := funext fun x ↦ by
      rw [← mul_assoc, Real.inv_rpow hlam.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hlam α).ne',
        one_mul]
    rwa [heq] at hback
  · intro hf
    exact hasWeakGradEnergyLe_of_inner_eq_sq_mul g g' hp hlam
      (fun x u v ↦ by simp [g', Bundle.ContMDiffRiemannianMetric.rescale_inner]) hf

end WeakGradEnergy

section WeakGradEnergyCompact

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The zero function has weak `p`-gradient energy at most `1` on a compact manifold (`p > 0`). -/
theorem hasWeakGradEnergyLe_zero [CompactSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hp : 0 < p) :
    HasWeakGradEnergyLe g p 0 :=
  ⟨continuous_const, 0, TauCeti.Manifold.hasWeakMGradientLp_const (I := I) (M := WithMetric g) hp 0,
    by simp [Real.zero_rpow hp.ne']⟩

/-- Every `C^1` function on a compact manifold with `∫ |df|_g^p dV_g ≤ 1` satisfies
`HasWeakGradEnergyLe g p f` (`p > 0`). -/
theorem hasWeakGradEnergyLe_of_contMDiff_one [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hp : 0 < p) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hE : (∫ z, (g.cotangentNorm z (mvfderiv I f z)) ^ p ∂g.volume) ≤ 1) :
    HasWeakGradEnergyLe g p f := by
  refine ⟨hf.continuous, TauCeti.Manifold.mgradient I (f ∘ WithMetric.ofWithMetric),
    TauCeti.Manifold.hasWeakMGradientLp_of_contMDiff (I := I) (M := WithMetric g) hp
      (hf.comp (WithMetric.contMDiff_ofWithMetric (k := 1))), ?_⟩
  have hint :
      (∫ x : WithMetric g,
        ‖TauCeti.Manifold.mgradient I (f ∘ WithMetric.ofWithMetric) x‖ ^ p
          ∂(TauCeti.riemannianVolume I (WithMetric g))) =
      ∫ z, (g.cotangentNorm z (mvfderiv I f z)) ^ p ∂g.volume := by
    rw [g.integral_volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [g.cotangentNorm_mvfderiv_eq_norm_mgradient f x.ofWithMetric,
      WithMetric.toWithMetric_ofWithMetric]
  rwa [hint]

end WeakGradEnergyCompact

section ModifiedDpDist

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k k₀ : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [LindelofSpace M]

/-- Admissible test function class for the modified `d_p` distance `d^D_{p,g,g_0}`: weak `W^{1,p}`
gradient energy at most `1` with respect to `g` and Hölder seminorm at most `D` with respect to
`g₀`. -/
def IsAdmissibleModifiedDp
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    (p D : ℝ) (f : M → ℝ) : Prop :=
  HasWeakGradEnergyLe g p f ∧ holderSeminorm g₀ p f ≤ ENNReal.ofReal D

/-- Unfolding equivalence for `IsAdmissibleModifiedDp`. -/
@[simp]
theorem isAdmissibleModifiedDp_iff
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    (p D : ℝ) (f : M → ℝ) :
    IsAdmissibleModifiedDp g g₀ p D f ↔
      HasWeakGradEnergyLe g p f ∧ holderSeminorm g₀ p f ≤ ENNReal.ofReal D :=
  Iff.rfl

/-- The Allen–Bryden modified `d_p` distance `d^D_{p,g,g_0}(x, y)`: the supremum of `|f x - f y|`
over functions `f : M → ℝ` satisfying `HasWeakGradEnergyLe g p f` and
`holderSeminorm g₀ p f ≤ ENNReal.ofReal D`. -/
def modifiedDpDist
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    (p D : ℝ) (x y : M) : ℝ :=
  sSup {r : ℝ | ∃ f : M → ℝ, IsAdmissibleModifiedDp g g₀ p D f ∧ r = |f x - f y|}

/-- Unfolding identity for `modifiedDpDist`. -/
theorem modifiedDpDist_def
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    (p D : ℝ) (x y : M) :
    modifiedDpDist g g₀ p D x y =
      sSup {r : ℝ | ∃ f : M → ℝ, IsAdmissibleModifiedDp g g₀ p D f ∧ r = |f x - f y|} := by
  rw [modifiedDpDist]

/-- Nonnegativity of `modifiedDpDist`. -/
theorem modifiedDpDist_nonneg
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    (p D : ℝ) (x y : M) : 0 ≤ modifiedDpDist g g₀ p D x y := by
  rw [modifiedDpDist_def]
  exact Real.sSup_nonneg fun r ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Self-distance vanishes: `modifiedDpDist g g₀ p D x x = 0`. -/
@[simp]
theorem modifiedDpDist_self
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    (p D : ℝ) (x : M) : modifiedDpDist g g₀ p D x x = 0 := by
  rw [modifiedDpDist_def]
  refine le_antisymm (Real.sSup_le ?_ le_rfl)
    (Real.sSup_nonneg fun r ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _)
  rintro r ⟨f, _, rfl⟩; simp

/-- Symmetry of `modifiedDpDist`. -/
theorem modifiedDpDist_comm
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    (p D : ℝ) (x y : M) : modifiedDpDist g g₀ p D x y = modifiedDpDist g g₀ p D y x := by
  rw [modifiedDpDist_def, modifiedDpDist_def]
  congr 1; ext r; simp only [Set.mem_ofPred_eq, abs_sub_comm]

/-- Boundedness above of the defining supremum set for `modifiedDpDist`. -/
theorem modifiedDpDist_bddAbove [T3Space M] [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    {p D : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    (hD : 0 ≤ D) (x y : M) :
    BddAbove {r : ℝ | ∃ f : M → ℝ, IsAdmissibleModifiedDp g g₀ p D f ∧ r = |f x - f y|} := by
  refine ⟨D * (g₀.edist x y).toReal ^ ((p - (Module.finrank ℝ E : ℝ)) / p), ?_⟩
  rintro r ⟨f, hf, rfl⟩
  exact (holderSeminorm_le_ofReal_iff g₀ hn hp hD f).mp hf.2 x y

/-- Any admissible function bounds `modifiedDpDist` from below. -/
theorem abs_sub_le_modifiedDpDist [T3Space M] [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    {p D : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    (hD : 0 ≤ D) {f : M → ℝ} (hf : IsAdmissibleModifiedDp g g₀ p D f) (x y : M) :
    |f x - f y| ≤ modifiedDpDist g g₀ p D x y :=
  le_csSup (modifiedDpDist_bddAbove g g₀ hn hp hD x y) ⟨f, hf, rfl⟩

/-- A priori Hölder upper bound `d^D_{p,g,g_0}(x, y) ≤ D * d_{g_0}(x, y)^((p - n) / p)`. -/
theorem modifiedDpDist_le_holder [T3Space M] [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    {p D : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    (hD : 0 ≤ D) (x y : M) :
    modifiedDpDist g g₀ p D x y ≤
      D * (g₀.edist x y).toReal ^ ((p - (Module.finrank ℝ E : ℝ)) / p) := by
  rw [modifiedDpDist_def]
  refine Real.sSup_le ?_ (mul_nonneg hD (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  rintro r ⟨f, hf, rfl⟩
  exact (holderSeminorm_le_ofReal_iff g₀ hn hp hD f).mp hf.2 x y

/-- Triangle inequality for `modifiedDpDist`. -/
theorem modifiedDpDist_triangle [T3Space M] [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    {p D : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    (hD : 0 ≤ D) (x y z : M) :
    modifiedDpDist g g₀ p D x z ≤
      modifiedDpDist g g₀ p D x y + modifiedDpDist g g₀ p D y z := by
  rw [modifiedDpDist_def]
  refine Real.sSup_le ?_ (add_nonneg (modifiedDpDist_nonneg g g₀ p D x y)
    (modifiedDpDist_nonneg g g₀ p D y z))
  rintro r ⟨f, hf, rfl⟩
  exact (abs_sub_le (f x) (f y) (f z)).trans
    (add_le_add (abs_sub_le_modifiedDpDist g g₀ hn hp hD hf x y)
      (abs_sub_le_modifiedDpDist g g₀ hn hp hD hf y z))

/-- Monotonicity of `modifiedDpDist` in the Hölder bound `D`. -/
theorem modifiedDpDist_mono_D [T3Space M] [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    {p D₁ D₂ : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    (hD₁ : 0 ≤ D₁) (hD : D₁ ≤ D₂) (x y : M) :
    modifiedDpDist g g₀ p D₁ x y ≤ modifiedDpDist g g₀ p D₂ x y := by
  rw [modifiedDpDist_def]
  refine Real.sSup_le ?_ (modifiedDpDist_nonneg g g₀ p D₂ x y)
  rintro r ⟨f, hf, rfl⟩
  exact abs_sub_le_modifiedDpDist g g₀ hn hp (hD₁.trans hD)
    ⟨hf.1, hf.2.trans (ENNReal.ofReal_le_ofReal hD)⟩ x y

/-- Simultaneous scaling law for `modifiedDpDist`: rescaling both `g` and `g₀` by `λ²` (`λ > 0`)
scales `d^D_{p,g,g_0}` by `λ^((p - n) / p)`. -/
theorem modifiedDpDist_rescale_const_sq
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    {p D lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) (x y : M) :
    modifiedDpDist
        (g.rescale (fun _ ↦ lam ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_pos hlam))
        (g₀.rescale (fun _ ↦ lam ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_pos hlam))
        p D x y =
      lam ^ ((p - (Module.finrank ℝ E : ℝ)) / p) * modifiedDpDist g g₀ p D x y := by
  set g' := g.rescale (fun _ ↦ lam ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_pos hlam)
  set g₀' := g₀.rescale (fun _ ↦ lam ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_pos hlam)
  set α : ℝ := lam ^ ((p - (Module.finrank ℝ E : ℝ)) / p)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hlam _
  rw [modifiedDpDist_def, modifiedDpDist_def, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hα_pos.le]
  congr 1; ext r
  simp only [Set.mem_smul_set, smul_eq_mul, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hf, rfl⟩
    let f₀ : M → ℝ := fun z ↦ α⁻¹ * f z
    have hsc : (fun z ↦ α * f₀ z) = f := funext fun z ↦ by dsimp only [f₀]; field_simp [hα_pos.ne']
    have hf₀_adm : IsAdmissibleModifiedDp g g₀ p D f₀ := by
      refine ⟨(hasWeakGradEnergyLe_rescale_const_sq g hp hlam f₀).mp (hsc.symm ▸ hf.1), ?_⟩
      have hH := holderSeminorm_rescale_const_sq g₀ (p := p) hlam f₀
      change holderSeminorm g₀' p (fun z ↦ α * f₀ z) = holderSeminorm g₀ p f₀ at hH
      rw [← hH, hsc]; exact hf.2
    refine ⟨|f₀ x - f₀ y|, ⟨f₀, hf₀_adm, rfl⟩, ?_⟩
    dsimp only [f₀]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hα_pos), ← mul_assoc,
      mul_inv_cancel₀ hα_pos.ne', one_mul]
  · rintro ⟨t, ⟨f, hf, rfl⟩, rfl⟩
    refine ⟨fun z ↦ α * f z, ⟨(hasWeakGradEnergyLe_rescale_const_sq g hp hlam f).mpr hf.1, ?_⟩,
      by rw [← mul_sub, abs_mul, abs_of_pos hα_pos]⟩
    have hH := holderSeminorm_rescale_const_sq g₀ (p := p) hlam f
    change holderSeminorm g₀' p (fun z ↦ α * f z) = holderSeminorm g₀ p f at hH
    rw [hH]; exact hf.2

/-- Continuity of `(x, y) ↦ modifiedDpDist g g₀ p D x y` on `M × M` (`0 < dim M < p`, `0 ≤ D`). -/
theorem continuous_modifiedDpDist [T3Space M] [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    {p D : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    (hD : 0 ≤ D) :
    Continuous fun q : M × M ↦ modifiedDpDist g g₀ p D q.1 q.2 := by
  set α : ℝ := (p - (Module.finrank ℝ E : ℝ)) / p
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hp) hp0
  have hcont_d : Continuous fun q : M × M ↦ (g₀.edist q.1 q.2).toReal :=
    continuousOn_univ.mp <| g₀.continuousOn_toReal_edist.mono fun q _ ↦
      g₀.edist_lt_top_iff_mem_connectedComponent.mpr
        (by rw [PreconnectedSpace.connectedComponent_eq_univ q.1]; trivial)
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 : Tendsto (fun q : M × M ↦ D * (g₀.edist q.1 x₀).toReal ^ α) (𝓝 (x₀, y₀)) (𝓝 0) := by
    have h := (((hcont_d.comp ((continuous_fst : Continuous fun q : M × M ↦ q.1).prodMk
      (continuous_const (y := x₀)))).rpow_const
      (p := α) (fun _ ↦ Or.inr hα_pos.le)).const_mul D).continuousAt (x := (x₀, y₀)) |>.tendsto
    simpa only [Function.comp_apply, g₀.edist_self, ENNReal.toReal_zero,
      Real.zero_rpow hα_pos.ne', mul_zero] using h
  have h2 : Tendsto (fun q : M × M ↦ D * (g₀.edist q.2 y₀).toReal ^ α) (𝓝 (x₀, y₀)) (𝓝 0) := by
    have h := (((hcont_d.comp ((continuous_snd : Continuous fun q : M × M ↦ q.2).prodMk
      (continuous_const (y := y₀)))).rpow_const
      (p := α) (fun _ ↦ Or.inr hα_pos.le)).const_mul D).continuousAt (x := (x₀, y₀)) |>.tendsto
    simpa only [Function.comp_apply, g₀.edist_self, ENNReal.toReal_zero,
      Real.zero_rpow hα_pos.ne', mul_zero] using h
  have hsum : Tendsto (fun q : M × M ↦
      D * (g₀.edist q.1 x₀).toReal ^ α + D * (g₀.edist q.2 y₀).toReal ^ α)
      (𝓝 (x₀, y₀)) (𝓝 0) := by simpa only [add_zero] using h1.add h2
  filter_upwards [hsum.eventually (gt_mem_nhds hε)] with q hq
  rw [Real.dist_eq]
  have hdiff : |modifiedDpDist g g₀ p D q.1 q.2 - modifiedDpDist g g₀ p D x₀ y₀| ≤
      modifiedDpDist g g₀ p D q.1 x₀ + modifiedDpDist g g₀ p D q.2 y₀ := by
    rw [abs_sub_le_iff]; constructor
    · have h1 := modifiedDpDist_triangle g g₀ hn hp hD q.1 x₀ q.2
      have h2 := modifiedDpDist_triangle g g₀ hn hp hD x₀ y₀ q.2
      rw [modifiedDpDist_comm g g₀ p D y₀ q.2] at h2; linarith
    · have h1 := modifiedDpDist_triangle g g₀ hn hp hD x₀ q.1 y₀
      have h2 := modifiedDpDist_triangle g g₀ hn hp hD q.1 q.2 y₀
      rw [modifiedDpDist_comm g g₀ p D x₀ q.1] at h1; linarith
  exact (hdiff.trans (add_le_add (modifiedDpDist_le_holder g g₀ hn hp hD q.1 x₀)
    (modifiedDpDist_le_holder g g₀ hn hp hD q.2 y₀))).trans_lt hq

end ModifiedDpDist

section ModifiedDpDistCompact

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k k₀ : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

private lemma exists_edist_le_mul_of_compactSpace [CompactSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x)) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y : M, g.edist x y ≤ ENNReal.ofReal L * g₀.edist x y := by
  let g' : ContMDiffRiemannianMetric I 0 E (fun x : M ↦ TangentSpace I x) := g.ofLE bot_le
  let g₀' : ContMDiffRiemannianMetric I 0 E (fun x : M ↦ TangentSpace I x) := g₀.ofLE bot_le
  have hpoint : ∀ z (v : TangentSpace I z),
      g'.inner z v v ≤ g₀'.metricNorm g' z * g₀'.inner z v v := by
    intro z v
    obtain ⟨e, lam, _, _, he₀, he, hnorm, -⟩ := g₀'.exists_orthonormalBasis_diagonalize g' z
    let c : Fin (Module.finrank ℝ E) → ℝ := fun i ↦ g₀'.inner z (e i) v
    have hdecomp : v = ∑ i, c i • e i ∧ g₀'.inner z v v = ∑ i, (c i) ^ 2 := by
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀'.toRiemannianMetric⟩
      let _ : FiniteDimensional ℝ (TangentSpace I z) :=
        VectorBundle.finiteDimensional ℝ E (TangentSpace I) z
      have horth : Orthonormal ℝ e := orthonormal_iff_ite.mpr fun i j ↦ he₀ i j
      have htop : ⊤ ≤ Submodule.span ℝ (Set.range e) :=
        (Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]; rfl)).ge
      let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I z) :=
        OrthonormalBasis.mk horth htop
      have hbi : ∀ i, b i = e i := fun i ↦ congrFun (OrthonormalBasis.coe_mk horth htop) i
      have hrepr : ∀ i, b.repr v i = c i := fun i ↦ by
        rw [OrthonormalBasis.repr_apply_apply, hbi i]; rfl
      refine ⟨by simpa only [hbi, hrepr] using (b.sum_repr v).symm, ?_⟩
      have hsum := b.sum_sq_norm_inner_right v
      simp_rw [Real.norm_eq_abs, sq_abs, hbi] at hsum
      have h1 : g₀'.inner z v v = ‖v‖ ^ 2 := by
        change inner ℝ v v = ‖v‖ ^ 2
        exact real_inner_self_eq_norm_sq v
      rw [h1, ← hsum]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    have hg_eq : g'.inner z v v = ∑ i, (c i) ^ 2 * (lam i) ^ 2 := by
      conv_lhs => rw [hdecomp.1]
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
      change inner ℝ (∑ i, c i • e i) (∑ j, c j • e j) = _
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      have hrow : ∑ j : Fin (Module.finrank ℝ E), c i * (c j * inner ℝ (e j) (e i)) =
          ∑ j : Fin (Module.finrank ℝ E), if j = i then (c i) ^ 2 * (lam i) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change c i * (c j * g'.inner z (e j) (e i)) = _
        rw [he j i]; split_ifs with hij <;> [subst hij; skip] <;> ring
      rw [hrow]; simp
    rw [hg_eq, hdecomp.2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm (g₀'.metricNorm g' z)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [hnorm]
    calc (lam i) ^ 2 = Real.sqrt ((lam i) ^ 4) := by
          rw [show (lam i) ^ 4 = ((lam i) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
      _ ≤ Real.sqrt (∑ j, (lam j) ^ 4) := Real.sqrt_le_sqrt
          (Finset.single_le_sum (f := fun j ↦ (lam j) ^ 4) (fun _ _ ↦ by positivity)
            (Finset.mem_univ i))
  obtain ⟨K, hK⟩ := (isCompact_univ.image (g₀'.continuous_metricNorm g')).bddAbove
  let L : ℝ := Real.sqrt (max K 1)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right K 1))
  have hL_sq : ∀ z : M, g₀'.metricNorm g' z ≤ L ^ 2 := fun z ↦ by
    rw [Real.sq_sqrt (le_trans zero_le_one (le_max_right K 1))]
    exact (hK ⟨z, Set.mem_univ z, rfl⟩).trans (le_max_left K 1)
  have hrm_eq : ∀ {m : ℕ∞ω} (hm : (0 : ℕ∞ω) ≤ m)
      (h : ContMDiffRiemannianMetric I m E (fun x : M ↦ TangentSpace I x)),
      (h.ofLE hm).toRiemannianMetric = h.toRiemannianMetric := fun hm h ↦ by
    have hinner : (h.ofLE hm).toRiemannianMetric.inner = h.toRiemannianMetric.inner :=
      h.ofLE_inner hm
    cases h₁ : (h.ofLE hm).toRiemannianMetric
    cases h₂ : h.toRiemannianMetric
    rw [h₁, h₂] at hinner
    dsimp only at hinner
    subst hinner
    rfl
  refine ⟨L, hL_pos, fun x y ↦ ?_⟩
  have hnn : ∀ z (v : TangentSpace I z), 0 ≤ g₀'.inner z v v := fun z v ↦ by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀'.toRiemannianMetric⟩
    change 0 ≤ inner ℝ v v
    exact real_inner_self_nonneg
  have hle := Bundle.ContMDiffRiemannianMetric.edist_le_mul_of_forall_inner_le
    (g := g₀') (g' := g') hL_pos (fun z v ↦ (hpoint z v).trans
      (mul_le_mul_of_nonneg_right (hL_sq z) (hnn z v))) x y
  rw [Bundle.ContMDiffRiemannianMetric.edist_def, Bundle.ContMDiffRiemannianMetric.edist_def]
  rw [Bundle.ContMDiffRiemannianMetric.edist_def, Bundle.ContMDiffRiemannianMetric.edist_def] at hle
  dsimp only [g', g₀'] at hle
  rwa [hrm_eq bot_le g, hrm_eq bot_le g₀] at hle

/-- **Density of `C^1` functions in the modified `d_p` distance (`0 < D`, `0 < dim M < p`)**:
`modifiedDpDist g g₀ p D x y` coincides with the supremum over `C^1` functions satisfying the same
`p`-Dirichlet energy and `g₀`-Hölder bounds. -/
theorem modifiedDpDist_eq_sSup_contMDiff_one
    [CompactSpace M] [T3Space M] [ConnectedSpace M] [I.Boundaryless]
    [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    {p D : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    (hD : 0 < D) (x y : M) :
    modifiedDpDist g g₀ p D x y =
      sSup {r : ℝ | ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) 1 f ∧
        (∫ z, (g.cotangentNorm z (mvfderiv I f z)) ^ p ∂g.volume) ≤ 1 ∧
        holderSeminorm g₀ p f ≤ ENNReal.ofReal D ∧ r = |f x - f y|} := by
  set S_c1 : Set ℝ := {r : ℝ | ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) 1 f ∧
    (∫ z, (g.cotangentNorm z (mvfderiv I f z)) ^ p ∂g.volume) ≤ 1 ∧
    holderSeminorm g₀ p f ≤ ENNReal.ofReal D ∧ r = |f x - f y|}
  set n := Module.finrank ℝ E
  have hp1 : 1 < p := lt_of_le_of_lt (by exact_mod_cast hn) hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set α : ℝ := (p - (n : ℝ)) / p
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hp) hp0
  have hsub :
      S_c1 ⊆ {r : ℝ | ∃ f : M → ℝ, IsAdmissibleModifiedDp g g₀ p D f ∧ r = |f x - f y|} := by
    rintro r ⟨f, hf, hE, hH, rfl⟩
    exact ⟨f, ⟨hasWeakGradEnergyLe_of_contMDiff_one g hp0 hf hE, hH⟩, rfl⟩
  have h0_mem : (0 : ℝ) ∈ S_c1 := by
    refine ⟨fun _ ↦ 0, contMDiff_const, ?_, by simp, by simp⟩
    have hz : ∀ z : M, (g.cotangentNorm z (mvfderiv I (fun _ : M ↦ (0 : ℝ)) z)) ^ p = 0 :=
      fun z ↦ by
        have h0 : mvfderiv I (fun _ : M ↦ (0 : ℝ)) z = 0 := by
          ext v; rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]; rfl
        rw [h0, g.cotangentNorm_zero, Real.zero_rpow hp0.ne']
    simp_rw [hz, integral_zero]; exact zero_le_one
  have hbdd_c1 : BddAbove S_c1 := (modifiedDpDist_bddAbove g g₀ hn hp hD.le x y).mono hsub
  refine le_antisymm ?_ (csSup_le_csSup (modifiedDpDist_bddAbove g g₀ hn hp hD.le x y)
    ⟨0, h0_mem⟩ hsub)
  rw [modifiedDpDist_def]
  refine Real.sSup_le ?_ (Real.sSup_nonneg fun r ⟨_, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _)
  rintro r ⟨f, ⟨⟨hf_cont, grad, hW, hE⟩, hH⟩, rfl⟩
  obtain ⟨L, hL_pos, hL⟩ := exists_edist_le_mul_of_compactSpace g g₀
  have hL_toReal : ∀ a b : M, (g.edist a b).toReal ≤ L * (g₀.edist a b).toReal := fun a b ↦ by
    have htop₀ : g₀.edist a b ≠ ⊤ := ne_of_lt <| g₀.edist_lt_top_iff_mem_connectedComponent.mpr
      (by rw [PreconnectedSpace.connectedComponent_eq_univ a]; trivial)
    have hmul := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop₀) (hL a b)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL_pos.le] at hmul
  have hH_pt : ∀ a b : M, |f a - f b| ≤ D * (g₀.edist a b).toReal ^ α :=
    (holderSeminorm_le_ofReal_iff g₀ hn hp hD.le f).mp hH
  have h_le_of_lt : ∀ t : ℝ, 0 < t → t < 1 →
      ∀ η : ℝ, 0 < η → t * (1 + η) ≤ 1 → t * (D + η * L ^ α) ≤ D →
      t * (|f x - f y| - 2 * η) ≤ sSup S_c1 := by
    intro t ht0 _ η hη0 htE htH
    have : CompactSpace (WithMetric g) := (WithMetric.homeomorph g).symm.compactSpace
    have : ConnectedSpace (WithMetric g) :=
      (WithMetric.homeomorph g).symm.surjective.connectedSpace
        (WithMetric.homeomorph g).symm.continuous
    have : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
    obtain ⟨φ_w, hφ_c1, hφ_unif, hφ_grad, hφ_hold⟩ :=
      RiemannianManifold.exists_contMDiff_one_approx_uniform_and_energy
        (I := I) (M := WithMetric g) hn hp hW (hf_cont.comp WithMetric.continuous_ofWithMetric) hη0
    let φ : M → ℝ := fun z ↦ φ_w (WithMetric.toWithMetric g z)
    let ψ : M → ℝ := fun z ↦ t * φ z
    have hφ_m : ContMDiff I 𝓘(ℝ) 1 φ := hφ_c1.comp (WithMetric.contMDiff_toWithMetric (k := 1))
    have hψ_m : ContMDiff I 𝓘(ℝ) 1 ψ := contMDiff_const.mul hφ_m
    have hφ_comp : φ ∘ WithMetric.ofWithMetric = φ_w := funext fun z ↦ by simp [φ]
    let μ := TauCeti.riemannianVolume I (WithMetric g)
    have hW_φ := TauCeti.Manifold.hasWeakMGradientLp_of_contMDiff hp0 hφ_c1
    have hW_sub := RiemannianManifold.hasWeakMGradientLp_sub_general hp1 hW_φ hW
    have hφ_E_rpow : (∫ z : WithMetric g, ‖TauCeti.Manifold.mgradient I φ_w z‖ ^ p ∂μ) ^ (1 / p) ≤
        1 + η := by
      have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
      have heLp_mono :
          eLpNorm (fun z : WithMetric g ↦ ‖TauCeti.Manifold.mgradient I φ_w z‖)
              (ENNReal.ofReal p) μ ≤
            eLpNorm (fun z : WithMetric g ↦ ‖grad z‖) (ENNReal.ofReal p) μ +
            eLpNorm (fun z : WithMetric g ↦ ‖TauCeti.Manifold.mgradient I φ_w z - grad z‖)
              (ENNReal.ofReal p) μ := by
        refine (eLpNorm_mono_real
          (((TauCeti.Manifold.hasWeakMGradientLp_iff ..).mp hW_φ).2.1.aestronglyMeasurable)
          fun z ↦ ?_).trans (eLpNorm_add_le hp_ge1)
        rw [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]
        simpa only [sub_add_cancel] using
          (norm_add_le (TauCeti.Manifold.mgradient I φ_w z - grad z) (grad z)).trans_eq
            (add_comm _ _)
      have heLp_eq : ∀ {h : WithMetric g → ℝ}, (∀ z, 0 ≤ h z) →
          AEStronglyMeasurable h μ → Integrable (fun z ↦ (h z) ^ p) μ →
          eLpNorm h (ENNReal.ofReal p) μ = ENNReal.ofReal ((∫ z, (h z) ^ p ∂μ) ^ (1 / p)) := by
        intro h hh hmeas hint
        rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hmeas,
          eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp0.le]
        have hlin : (∫⁻ z, ‖h z‖ₑ ^ p ∂μ) = ENNReal.ofReal (∫ z, (h z) ^ p ∂μ) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun z ↦ Real.rpow_nonneg (hh z) p)]
          exact lintegral_congr fun z ↦ by
            rw [Real.eNorm_eq_ofReal (hh z), ENNReal.ofReal_rpow_of_nonneg (hh z) hp0.le]
        rw [hlin, ENNReal.ofReal_rpow_of_nonneg
          (integral_nonneg fun z ↦ Real.rpow_nonneg (hh z) p) (by positivity)]
      rw [heLp_eq (fun _ ↦ norm_nonneg _)
            ((TauCeti.Manifold.hasWeakMGradientLp_iff ..).mp hW_φ).2.1.aestronglyMeasurable
            (hW_φ.integrable_norm_rpow hp0),
          heLp_eq (fun _ ↦ norm_nonneg _)
            ((TauCeti.Manifold.hasWeakMGradientLp_iff ..).mp hW).2.1.aestronglyMeasurable
            (hW.integrable_norm_rpow hp0),
          heLp_eq (fun _ ↦ norm_nonneg _)
            ((TauCeti.Manifold.hasWeakMGradientLp_iff ..).mp hW_sub).2.1.aestronglyMeasurable
            (hW_sub.integrable_norm_rpow hp0),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_le_ofReal_iff (by positivity)] at heLp_mono
      have hE_rpow : (∫ z : WithMetric g, ‖grad z‖ ^ p ∂μ) ^ (1 / p) ≤ 1 :=
        (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hE
          (by positivity)).trans_eq (Real.one_rpow _)
      exact heLp_mono.trans (add_le_add hE_rpow hφ_grad.le)
    have hψ_E : (∫ z, (g.cotangentNorm z (mvfderiv I ψ z)) ^ p ∂g.volume) ≤ 1 := by
      have hmv : ∀ z, mvfderiv I ψ z = t • mvfderiv I φ z := fun z ↦
        ((hφ_m.mdifferentiable one_ne_zero z).hasMFDerivAt.const_smul t).mfderiv
      simp_rw [hmv, g.cotangentNorm_smul, abs_of_pos ht0,
        Real.mul_rpow ht0.le (g.cotangentNorm_nonneg _ _), integral_const_mul]
      have hint_eq : (∫ z, (g.cotangentNorm z (mvfderiv I φ z)) ^ p ∂g.volume) =
          ∫ z : WithMetric g, ‖TauCeti.Manifold.mgradient I φ_w z‖ ^ p ∂μ := by
        rw [g.integral_volume]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [g.cotangentNorm_mvfderiv_eq_norm_mgradient φ z.ofWithMetric,
          WithMetric.toWithMetric_ofWithMetric, hφ_comp]
      rw [hint_eq]
      have hnn : 0 ≤ ∫ z : WithMetric g, ‖TauCeti.Manifold.mgradient I φ_w z‖ ^ p ∂μ :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
      have hprod : (t * (∫ z : WithMetric g, ‖TauCeti.Manifold.mgradient I φ_w z‖ ^ p ∂μ) ^
          (1 / p)) ^ p ≤ 1 := by
        calc _ ≤ (t * (1 + η)) ^ p := Real.rpow_le_rpow
              (mul_nonneg ht0.le (Real.rpow_nonneg hnn _))
              (mul_le_mul_of_nonneg_left hφ_E_rpow ht0.le) hp0.le
          _ ≤ (1 : ℝ) ^ p := Real.rpow_le_rpow (by positivity) htE hp0.le
          _ = 1 := Real.one_rpow p
      rw [Real.mul_rpow ht0.le (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn,
        one_div_mul_cancel hp0.ne', Real.rpow_one] at hprod
      exact hprod
    have hψ_H : holderSeminorm g₀ p ψ ≤ ENNReal.ofReal D := by
      rw [holderSeminorm_le_ofReal_iff g₀ hn hp hD.le ψ]
      intro a b
      have hdiff : |(φ a - f a) - (φ b - f b)| ≤ η * (g.edist a b).toReal ^ α := by
        have h1 := hφ_hold (WithMetric.toWithMetric g a) (WithMetric.toWithMetric g b)
        simp only [Function.comp_apply] at h1
        rwa [← g.edist_eq_riemannianEDist_withMetric a b] at h1
      have hφ_ab : |φ a - φ b| ≤ (D + η * L ^ α) * (g₀.edist a b).toReal ^ α := by
        calc |φ a - φ b|
            = |(f a - f b) + ((φ a - f a) - (φ b - f b))| := by ring_nf
          _ ≤ |f a - f b| + |(φ a - f a) - (φ b - f b)| := abs_add_le _ _
          _ ≤ D * (g₀.edist a b).toReal ^ α + η * (g.edist a b).toReal ^ α :=
              add_le_add (hH_pt a b) hdiff
          _ ≤ D * (g₀.edist a b).toReal ^ α + η * (L * (g₀.edist a b).toReal) ^ α := by
              gcongr; exact hL_toReal a b
          _ = (D + η * L ^ α) * (g₀.edist a b).toReal ^ α := by
              rw [Real.mul_rpow hL_pos.le ENNReal.toReal_nonneg]; ring
      dsimp only [ψ]
      rw [← mul_sub, abs_mul, abs_of_pos ht0]
      exact (mul_le_mul_of_nonneg_left hφ_ab ht0.le).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right htH (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    have hφ_lb : |f x - f y| - 2 * η ≤ |φ x - φ y| := by
      have hx_u : |φ x - f x| < η := by simpa [φ] using hφ_unif (WithMetric.toWithMetric g x)
      have hy_u : |φ y - f y| < η := by simpa [φ] using hφ_unif (WithMetric.toWithMetric g y)
      have htri : |f x - f y| ≤ |φ x - φ y| + |φ x - f x| + |φ y - f y| := by
        calc |f x - f y| = |(φ x - φ y) - (φ x - f x) + (φ y - f y)| := by ring_nf
          _ ≤ |(φ x - φ y) - (φ x - f x)| + |φ y - f y| := abs_add_le _ _
          _ ≤ |φ x - φ y| + |φ x - f x| + |φ y - f y| := by gcongr; exact abs_sub _ _
      linarith
    calc t * (|f x - f y| - 2 * η) ≤ t * |φ x - φ y| := mul_le_mul_of_nonneg_left hφ_lb ht0.le
      _ = |ψ x - ψ y| := by dsimp only [ψ]; rw [← mul_sub, abs_mul, abs_of_pos ht0]
      _ ≤ sSup S_c1 := le_csSup hbdd_c1 ⟨ψ, hψ_m, hψ_E, hψ_H, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set M₀ : ℝ := |f x - f y| + 1
  set δ : ℝ := min (1 / 2) (ε / (4 * M₀))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  set η : ℝ := min (min δ (ε / 4)) (D * δ / (L ^ α + 1))
  have hη0 : 0 < η := lt_min (lt_min hδ0 (by positivity)) (by positivity)
  have htE : (1 - δ) * (1 + η) ≤ 1 := by
    have : η ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    nlinarith
  have htH : (1 - δ) * (D + η * L ^ α) ≤ D := by
    have hη_le : η * (L ^ α + 1) ≤ D * δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hηL : η * L ^ α ≤ D * δ := by nlinarith [Real.rpow_pos_of_pos hL_pos α]
    calc (1 - δ) * (D + η * L ^ α) ≤ (1 - δ) * (D + D * δ) := by
          gcongr; linarith
      _ = D - D * δ ^ 2 := by ring
      _ ≤ D := by nlinarith [mul_nonneg hD.le (sq_nonneg δ)]
  have hbound := h_le_of_lt (1 - δ) (by linarith) (by linarith) η hη0 htE htH
  have hηε : η ≤ ε / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδM : δ * |f x - f y| ≤ ε / 4 := by
    have h1 : δ * (4 * M₀) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    dsimp only [M₀] at h1; nlinarith [abs_nonneg (f x - f y)]
  nlinarith [abs_nonneg (f x - f y)]

/-- On a compact, connected, boundaryless `T₃` manifold (`0 < dim M < p`, `D > 0`), the modified
`d_p` distance is bounded above by the unmodified `d_p` distance. -/
theorem modifiedDpDist_le_dpDist
    [CompactSpace M] [T3Space M] [ConnectedSpace M] [I.Boundaryless]
    [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    {p D : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    (hD : 0 < D) (x y : M) :
    modifiedDpDist g g₀ p D x y ≤ g.dpDist p x y := by
  rw [modifiedDpDist_eq_sSup_contMDiff_one g g₀ hn hp hD x y, g.dpDist_def]
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  refine Real.sSup_le ?_ (Real.sSup_nonneg fun r ⟨_, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _)
  rintro r ⟨f, hf, hE, _, rfl⟩
  have hInt : Integrable (fun z ↦ (g.cotangentNorm z (mvfderiv I f z)) ^ p) g.volume :=
    ((g.continuous_cotangentNorm_mvfderiv hf).rpow_const
      fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact le_csSup (g.dpDist_bddAbove hn hp x y) ⟨f, hf, hInt, hE, rfl⟩

/-- **Morrey threshold coincidence (`d^D_{p,g,g_0} = d_{p,g}` for `D ≥ D̄`)**: on a compact,
connected, boundaryless `T₃` manifold with `0 < dim M < p`, there exists `D̄ > 0` (depending only
on `(M, g, g₀, p)`) such that `modifiedDpDist g g₀ p D x y = g.dpDist p x y` for all `D ≥ D̄` and
all `x, y : M`. -/
theorem exists_morrey_threshold_modifiedDpDist_eq_dpDist
    [CompactSpace M] [T3Space M] [ConnectedSpace M] [I.Boundaryless]
    [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p) :
    ∃ Dbar : ℝ, 0 < Dbar ∧ ∀ {D : ℝ}, Dbar ≤ D → ∀ x y : M,
      modifiedDpDist g g₀ p D x y = g.dpDist p x y := by
  set n := Module.finrank ℝ E
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  set α : ℝ := (p - (n : ℝ)) / p
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hp) hp0
  have : CompactSpace (WithMetric g) := (WithMetric.homeomorph g).symm.compactSpace
  have : ConnectedSpace (WithMetric g) :=
    (WithMetric.homeomorph g).symm.surjective.connectedSpace
      (WithMetric.homeomorph g).symm.continuous
  have : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
  obtain ⟨C_M, hC_M, hmor⟩ :=
    RiemannianManifold.exists_morrey_holder_const_of_hasWeakMGradientLp
      (I := I) (M := WithMetric g) hn hp
  obtain ⟨L, hL_pos, hL⟩ := exists_edist_le_mul_of_compactSpace g g₀
  have hL_toReal : ∀ a b : M, (g.edist a b).toReal ≤ L * (g₀.edist a b).toReal := fun a b ↦ by
    have htop₀ : g₀.edist a b ≠ ⊤ := ne_of_lt <| g₀.edist_lt_top_iff_mem_connectedComponent.mpr
      (by rw [PreconnectedSpace.connectedComponent_eq_univ a]; trivial)
    have hmul := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop₀) (hL a b)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL_pos.le] at hmul
  refine ⟨C_M * L ^ α, mul_pos hC_M (Real.rpow_pos_of_pos hL_pos α), fun {D} hD x y ↦ ?_⟩
  have hD_pos : 0 < D := (mul_pos hC_M (Real.rpow_pos_of_pos hL_pos α)).trans_le hD
  refine le_antisymm (modifiedDpDist_le_dpDist g g₀ hn hp hD_pos x y) ?_
  rw [g.dpDist_def]
  refine Real.sSup_le ?_ (modifiedDpDist_nonneg g g₀ p D x y)
  rintro r ⟨f, hf, _, hE, rfl⟩
  obtain ⟨hf_cont, grad, hW, hEg⟩ := hasWeakGradEnergyLe_of_contMDiff_one g hp0 hf hE
  have hfH : holderSeminorm g₀ p f ≤ ENNReal.ofReal D := by
    rw [holderSeminorm_le_ofReal_iff g₀ hn hp hD_pos.le f]
    intro a b
    have h1 := hmor hW (hf_cont.comp WithMetric.continuous_ofWithMetric)
      (WithMetric.toWithMetric g a) (WithMetric.toWithMetric g b)
    simp only [Function.comp_apply] at h1
    rw [← g.edist_eq_riemannianEDist_withMetric a b] at h1
    have hE1 : (∫ z : WithMetric g, ‖grad z‖ ^ p ∂TauCeti.riemannianVolume I (WithMetric g)) ^
        (1 / p) ≤ 1 :=
      (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hEg
        (by positivity)).trans_eq (Real.one_rpow _)
    calc |f a - f b|
        ≤ C_M * (g.edist a b).toReal ^ α * 1 :=
          h1.trans (mul_le_mul_of_nonneg_left hE1 (by positivity))
      _ = C_M * (g.edist a b).toReal ^ α := mul_one _
      _ ≤ C_M * (L * (g₀.edist a b).toReal) ^ α := by gcongr; exact hL_toReal a b
      _ = (C_M * L ^ α) * (g₀.edist a b).toReal ^ α := by
          rw [Real.mul_rpow hL_pos.le ENNReal.toReal_nonneg]; ring
      _ ≤ D * (g₀.edist a b).toReal ^ α :=
          mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  exact abs_sub_le_modifiedDpDist g g₀ hn hp hD_pos.le ⟨⟨hf_cont, grad, hW, hEg⟩, hfH⟩ x y

/-- Strict positivity of `modifiedDpDist` on distinct points (`D > 0`, `0 < dim M < p`). -/
theorem modifiedDpDist_pos_of_ne
    [CompactSpace M] [T3Space M] [ConnectedSpace M] [I.Boundaryless]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    {p D : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    (hD : 0 < D) {x y : M} (hxy : x ≠ y) :
    0 < modifiedDpDist g g₀ p D x y := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  obtain ⟨Dbar, hDbar_pos, hDbar⟩ :=
    exists_morrey_threshold_modifiedDpDist_eq_dpDist g g₀ hn hp
  have hdp_pos : 0 < g.dpDist p x y := g.dpDist_pos_of_ne hn hp hxy
  rw [← hDbar le_rfl x y, modifiedDpDist_def] at hdp_pos
  have hne : {r : ℝ | ∃ f : M → ℝ, IsAdmissibleModifiedDp g g₀ p Dbar f ∧
      r = |f x - f y|}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty] at hdp_pos
    exact lt_irrefl 0 hdp_pos
  obtain ⟨r, ⟨f, ⟨⟨hf_cont, grad, hW, hE⟩, hH⟩, rfl⟩, hr_pos⟩ :=
    exists_lt_of_lt_csSup hne hdp_pos
  let c : ℝ := min 1 (D / Dbar)
  have hc_pos : 0 < c := lt_min zero_lt_one (div_pos hD hDbar_pos)
  have hcD : c * Dbar ≤ D := (mul_le_mul_of_nonneg_right (min_le_right _ _) hDbar_pos.le).trans_eq
    (div_mul_cancel₀ D hDbar_pos.ne')
  have hcf_adm : IsAdmissibleModifiedDp g g₀ p D (c • f) := by
    refine ⟨⟨continuous_const.mul hf_cont, c • grad, hW.smul c, ?_⟩, ?_⟩
    · have hfn : (fun z : WithMetric g ↦ ‖(c • grad) z‖ ^ p) =
          fun z ↦ c ^ p * ‖grad z‖ ^ p := funext fun z ↦ by
        simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
          Real.mul_rpow hc_pos.le (norm_nonneg _)]
      rw [hfn, integral_const_mul]
      have hcp : c ^ p ≤ 1 := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow hc_pos.le (min_le_left _ _) hp0.le
      exact (mul_le_mul hcp hE (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        zero_le_one).trans_eq (one_mul 1)
    · rw [holderSeminorm_smul, abs_of_pos hc_pos]
      calc ENNReal.ofReal c * holderSeminorm g₀ p f
          ≤ ENNReal.ofReal c * ENNReal.ofReal Dbar := by gcongr
        _ = ENNReal.ofReal (c * Dbar) := (ENNReal.ofReal_mul hc_pos.le).symm
        _ ≤ ENNReal.ofReal D := ENNReal.ofReal_le_ofReal hcD
  have hval : 0 < |(c • f) x - (c • f) y| := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hc_pos]
    exact mul_pos hc_pos hr_pos
  exact hval.trans_le (abs_sub_le_modifiedDpDist g g₀ hn hp hD.le hcf_adm x y)

/-- On a compact, connected, boundaryless `T₃` manifold (`D > 0`, `0 < dim M < p`),
`modifiedDpDist g g₀ p D x y = 0` if and only if `x = y`. -/
@[simp]
theorem modifiedDpDist_eq_zero_iff
    [CompactSpace M] [T3Space M] [ConnectedSpace M] [I.Boundaryless]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    {p D : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    (hD : 0 < D) {x y : M} :
    modifiedDpDist g g₀ p D x y = 0 ↔ x = y :=
  ⟨fun h ↦ by by_contra hne; exact (modifiedDpDist_pos_of_ne g g₀ hn hp hD hne).ne' h,
    fun h ↦ h ▸ modifiedDpDist_self g g₀ p D x⟩

end ModifiedDpDistCompact

/-! ### Section 2: Manifold Class `\mathcal{N}_{g_0}` (Definition 1.2) -/

section ManifoldClassSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **Manifold class (`def:ManifoldClass`)**: the class `\mathcal{N}_{g_0}(q_1, q_2, V_1, V_2, D)`
of Riemannian metrics `g` on a compact, connected manifold `M` satisfying
`‖g‖_{L^{q₁/2}(M, g₀)} ≤ V₁`, `‖g⁻¹‖_{L^{q₂/2}(M, g₀)} ≤ V₂`, and `Diam(M, g) ≤ D`, with
explicit integrability and `ENNReal.ofReal D` distance bounds. -/
def ManifoldClass
    [CompactSpace M]
    (g₀ : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (q₁ q₂ V₁ V₂ D : ℝ) :
    Set (ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)) :=
  let _ : MeasurableSpace M := borel M
  {g | Integrable (fun x ↦ (g₀.metricNorm g x) ^ (q₁ / 2)) g₀.volume ∧
       (∫ x, (g₀.metricNorm g x) ^ (q₁ / 2) ∂g₀.volume) ^ (2 / q₁) ≤ V₁ ∧
       Integrable (fun x ↦ (g₀.invMetricNorm g x) ^ (q₂ / 2)) g₀.volume ∧
       (∫ x, (g₀.invMetricNorm g x) ^ (q₂ / 2) ∂g₀.volume) ^ (2 / q₂) ≤ V₂ ∧
       ∀ x y : M, g.edist x y ≤ ENNReal.ofReal D}

/-- Membership characterization for `ManifoldClass`. -/
@[simp]
theorem mem_manifoldClass_iff
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (g₀ : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (q₁ q₂ V₁ V₂ D : ℝ)
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)) :
    g ∈ ManifoldClass g₀ q₁ q₂ V₁ V₂ D ↔
      Integrable (fun x ↦ (g₀.metricNorm g x) ^ (q₁ / 2)) g₀.volume ∧
      (∫ x, (g₀.metricNorm g x) ^ (q₁ / 2) ∂g₀.volume) ^ (2 / q₁) ≤ V₁ ∧
      Integrable (fun x ↦ (g₀.invMetricNorm g x) ^ (q₂ / 2)) g₀.volume ∧
      (∫ x, (g₀.invMetricNorm g x) ^ (q₂ / 2) ∂g₀.volume) ^ (2 / q₂) ≤ V₂ ∧
      ∀ x y : M, g.edist x y ≤ ENNReal.ofReal D := by
  cases BorelSpace.measurable_eq (α := M)
  exact Iff.rfl

end ManifoldClassSection

/-! ### Section 3: Technical Lemmas (Definition 2.8, Lemmas 2.9–2.10, Proposition 2.11) -/

section TechnicalLemmas

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **Norm and determinant formulas (`def-NormDeterminant`)**: simultaneous diagonalization of `g`
in a `g₀`-orthonormal frame `e₁, ..., eₙ` with ordered positive eigenvalues `0 < λ₁ ≤ ... ≤ λₙ`
and explicit formulas for `|g|_{g₀}`, `|g⁻¹|_{g₀}`, `det(g)_{g₀}`, and `det(g⁻¹)_{g₀}`. -/
theorem normDeterminant_diagonalize
    (g₀ g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)) (x : M) :
    ∃ (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
      (lam : Fin (Module.finrank ℝ E) → ℝ),
      (∀ i, 0 < lam i) ∧ Monotone lam ∧
      (∀ i j, g₀.inner x (e i) (e j) = if i = j then 1 else 0) ∧
      (∀ i j, g.inner x (e i) (e j) = if i = j then (lam i) ^ 2 else 0) ∧
      g₀.metricNorm g x = Real.sqrt (∑ i, (lam i) ^ 4) ∧
      g₀.invMetricNorm g x = Real.sqrt (∑ i, (lam i)⁻¹ ^ 4) ∧
      g₀.metricDet g x = ∏ i, (lam i) ^ 2 ∧
      g₀.invMetricDet g x = ∏ i, (lam i)⁻¹ ^ 2 := by
  obtain ⟨e, lam, hpos, hmono, he₀, he, hnorm, hinvNorm, hdet, hinvDet, -⟩ :=
    g₀.exists_orthonormalBasis_diagonalize g x
  exact ⟨e, lam, hpos, hmono, he₀, he, hnorm, hinvNorm, hdet, hinvDet⟩

/-- **Determinant–norm bound for `g`**: `det(g)_{g₀} ≤ n ^ (-n / 2) * |g|_{g₀} ^ n`. -/
theorem det_le_metricNorm_rpow
    (g₀ g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (hn : 0 < Module.finrank ℝ E) (x : M) :
    g₀.metricDet g x ≤
      (Module.finrank ℝ E : ℝ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (g₀.metricNorm g x) ^ (Module.finrank ℝ E) :=
  g₀.metricDet_le_rpow_metricNorm g hn x

/-- **Determinant–norm bound for `g⁻¹`**: `det(g⁻¹)_{g₀} ≤ n ^ (-n / 2) * |g⁻¹|_{g₀} ^ n`. -/
theorem invDet_le_invMetricNorm_rpow
    (g₀ g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (hn : 0 < Module.finrank ℝ E) (x : M) :
    g₀.invMetricDet g x ≤
      (Module.finrank ℝ E : ℝ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (g₀.invMetricNorm g x) ^ (Module.finrank ℝ E) :=
  g₀.invMetricDet_le_rpow_invMetricNorm g hn x

/-- **Metric Cauchy–Schwarz (`lem:MetricCauchy`, signed bilinear form)**:
`B α α ≤ |B|_g * |α|_g^2`. -/
theorem metricCauchy_bilinear
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)) (x : M)
    (B : (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    B α α ≤ g.cotangentBilinNorm x B * (g.cotangentNorm x α) ^ 2 :=
  g.cotangentBilin_self_le x B α

/-- **Metric Cauchy–Schwarz (`lem:MetricCauchy`, absolute value)**:
`|B α α| ≤ |B|_g * |α|_g^2`. -/
theorem metricCauchy_abs_bilinear
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)) (x : M)
    (B : (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    |B α α| ≤ g.cotangentBilinNorm x B * (g.cotangentNorm x α) ^ 2 :=
  g.cotangentBilin_apply_le x B α

/-- **Inverse-metric norm symmetry (`lem:MetricCauchy`)**: `|g⁻¹|_h = |h|_g`. -/
theorem metricCauchy_invMetric_symm
    (g h : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)) (x : M) :
    h.invMetricNorm g x = g.metricNorm h x :=
  h.invMetricNorm_eq_metricNorm_symm g x

/-- **Snowflake reverse triangle inequality (`prop:reverse_triangle_ineq_snowflake`)**: for all
`a, b ∈ ℝ` and `t ∈ (0, 1]`, `|(|a|^t) - |b|^t| ≤ |a - b|^t`. -/
theorem abs_rpow_sub_abs_rpow_le {a b t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    |(|a| ^ t) - |b| ^ t| ≤ |a - b| ^ t := by
  rw [abs_sub_le_iff]
  constructor
  · have htri : |a| ≤ |a - b| + |b| := by
      simpa only [sub_add_cancel] using abs_add_le (a - b) b
    have hle := (Real.rpow_le_rpow (abs_nonneg a) htri ht0.le).trans
      (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) ht0.le ht1)
    linarith
  · have htri : |b| ≤ |a - b| + |a| := by
      rw [abs_sub_comm]
      simpa only [sub_add_cancel] using abs_add_le (b - a) a
    have hle := (Real.rpow_le_rpow (abs_nonneg b) htri ht0.le).trans
      (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) ht0.le ht1)
    linarith

end TechnicalLemmas

end

end Papers.arxiv_2311_13450
