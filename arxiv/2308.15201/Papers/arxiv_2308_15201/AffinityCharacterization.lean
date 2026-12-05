module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. L. Stachó, "On Hermitian interpolation
   of first order data with locally generated C1-splines over triangular meshes",
   arXiv:2308.15201, https://arxiv.org/abs/2308.15201v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15201.AffinityInvariance
public import Papers.arxiv_2308_15201.RangeShiftExistence
public import Papers.arxiv_2308_15201.MeshSplines

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Characterization of Affinity-Invariant RSD Rules and Sextic Mesh Splines

Complete parametric characterization of affinity-invariant Reduced Side Derivative (RSD) rules,
multiplicative construction via symmetric barycentric factors, the explicit degree-6 polynomial
affinity-invariant RSD rule, and global constant/affine reproduction on conformal planar meshes
from Sections 1, 3, and 5 of L. L. Stachó (`arXiv:2308.15201v1`) under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2308_15201`)

- Range shift and symmetry consequences of affinity invariance:
  `IsAffineInvariant.hasRangeShift`, `IsAffineInvariant.isDSymmetric_and_chiSymm`,
  `rsdInterp_affineGerm_baryWeight_zero_eq_of_chiSymm`.
- Necessary and sufficient barycentric characterization of affinity invariance:
  `sum_shape_add_sum_s3_eq_one_of_hasRangeShift`, `isAffineInvariant_iff_hasRangeShift_and_chi`.
- Multiplicative sufficient criterion for affinity invariance:
  `isAffineInvariant_of_hasRangeShift_mul`.
- Degree-6 affinity-invariant polynomial RSD rule and global mesh-spline reproduction:
  `isAffineInvariant_ex515`, `isAffineInvariant_ex515_poly`,
  `rsdMeshSpline_const_of_hasRangeShift`, `rsdMeshSpline_affine_of_isAffineInvariant`,
  `rsdMeshSpline_ex515_stdSquare_affine`.

## Source correspondence & errata

- `main.tex` (`arXiv:2308.15201v1`, Section 1, lines `392–396`;
  Section 3, lines `1335–1344`; Section 5, lines `2091–2468`):
  - `IsAffineInvariant.hasRangeShift`: Remark `5.2`(a), line `2091`.
  - `IsAffineInvariant.isDSymmetric_and_chiSymm`: Remark `5.5` and `(5.6)`, lines `2234–2248`.
  - `rsdInterp_affineGerm_baryWeight_zero_eq_of_chiSymm`: Corollary `5.7` (`(5.8)`),
    lines `2259–2272`.
  - `sum_shape_add_sum_s3_eq_one_of_hasRangeShift`,
    `isAffineInvariant_iff_hasRangeShift_and_chi`: Proposition `5.9` (`(5.10)`, `(5.12)`),
    lines `2355–2424`.
  - `isAffineInvariant_of_hasRangeShift_mul`: Corollary `5.13` (`(5.14)`), lines `2431–2450`.
  - `isAffineInvariant_ex515`, `isAffineInvariant_ex515_poly`: Section 1, lines `392–396`, and
    Example `5.15`, lines `2457–2468`.
  - `rsdMeshSpline_const_of_hasRangeShift`, `rsdMeshSpline_affine_of_isAffineInvariant`,
    `rsdMeshSpline_ex515_stdSquare_affine`: Definition `3.17`, lines `1335–1344`, combined with
    Sections 4 and 5.
- Source discrepancies:
  - In Corollary `5.13` (`(5.14)`, line `2448`), the right-hand side prints
    `t_1 [\chi_0(t_1, t_2, t_3) + \chi_0(t_2, t_3, t_1) + \chi_0(t_2, t_3, t_1)]`, duplicating
    `\chi_0(t_2, t_3, t_1)` instead of the third cyclic permutation `\chi_0(t_3, t_1, t_2)`
    required by `(5.10)`; `isAffineInvariant_of_hasRangeShift_mul` states the repaired cyclic sum
    (while keeping the tuple's general shape pair `[\Psi_0, \Psi_1, \chi_0, \chi_1]` and deriving
    `\Psi_1 = \Psi_0` on `[0, 1]` from the RSD boundary derivative relations).
-/

public section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2308_15201

/-! ### 1. Symmetry Consequences and Barycentric Characterization of Affinity Invariance -/

section Characterization

private lemma vec3_self_eq (t : EuclideanSpace ℝ (Fin 3)) :
    vec3 (t 0) (t 1) (t 2) = t :=
  PiLp.ext fun q ↦ by fin_cases q <;> rfl

private lemma two_mul_chiSymm_eq (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) :
    2 * chiSymm χ t = χ t + χ (vec3 (t 1) (t 0) (t 2)) := by
  rw [chiSymm_def, vec3_self_eq t]
  ring

/-- Every affinity-invariant RSD parameter tuple satisfies the range shift property. -/
theorem IsAffineInvariant.hasRangeShift {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (h : IsAffineInvariant ψ₀ ψ₁ χ₀ χ₁) :
    HasRangeShift ψ₀ ψ₁ χ₀ χ₁ :=
  fun T u hu _ hx ↦ h.rsdInterp_constGerm T u 1 hu hx

/-- Every affinity-invariant RSD rule `[ψ₀, ψ₁, χ₀, χ₁]` satisfies `ψ₁ = ψ₀` on `[0, 1]`,
both `ψ₀` and `ψ₁` are $d$-symmetric on `[0, 1]`, and `χ₀ = 2 • chiSymm χ₁` on `unitSimplex3`. -/
theorem IsAffineInvariant.isDSymmetric_and_chiSymm {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) (haff : IsAffineInvariant ψ₀ ψ₁ χ₀ χ₁) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ψ₁ t = ψ₀ t) ∧
      IsDSymmetric ψ₀ ∧ IsDSymmetric ψ₁ ∧
      (∀ t ∈ unitSimplex3, χ₀ t = 2 * chiSymm χ₁ t) := by
  have hsc := haff.shape_and_chi hrule
  have hψ_eq : EqOn ψ₁ ψ₀ (Set.Icc 0 1) := fun t ht ↦ (hsc.1 t ht).1
  have hrs_symm := ((hasRangeShift_iff_symm_and_sum hrule).mp haff.hasRangeShift).1
  have hd₀ : IsDSymmetric ψ₀ :=
    ⟨hrule.isAdmissibleShapePair.isC1OnReal_left, fun t ht ↦ (hrs_symm t ht).2⟩
  have hd₁ : IsDSymmetric ψ₁ := by
    refine ⟨hrule.isAdmissibleShapePair.isC1OnReal_right, fun t ht ↦ ?_⟩
    rw [extDerivReal_congr hψ_eq t, extDerivReal_congr hψ_eq (1 - t)]
    exact (hrs_symm t ht).2
  refine ⟨hψ_eq, hd₀, hd₁, fun t ht ↦ ?_⟩
  rw [two_mul_chiSymm_eq, ← hsc.2 t ht]

/-- Direction-independent evaluation of `rsdInterp ψ₀ ψ₁ χ₀ χ₁` on `affineGerm T (baryWeight T 0)`
when `ψ₁ = ψ₀` on `[0, 1]` and `χ₀ = 2 • chiSymm χ₁` on `unitSimplex3`. -/
theorem rsdInterp_affineGerm_baryWeight_zero_eq_of_chiSymm
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ₁ t = ψ₀ t)
    (hχ : ∀ t ∈ unitSimplex3, χ₀ t = 2 * chiSymm χ₁ t)
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {u : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hu : IsTransversalEdgeDirs T u)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.closedSimplex) :
    rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.affineGerm T (baryWeight T 0)) u x =
      (∑ i : Fin 3, ψ₀ (baryWeight T i x)) * baryWeight T 0 x +
        χ₁ (permBaryTriple T 1 0 2 x) + χ₁ (permBaryTriple T 2 0 1 x) :=
  rsdInterp_affineGerm_baryWeight_zero_eq_of_symm hψ
    (fun t ht ↦ by rw [hχ t ht, two_mul_chiSymm_eq]) hu hx

/-- For any RSD rule with the range shift property satisfying `χ₀ = 2 • chiSymm χ₁` on
`unitSimplex3`, the sum of `ψ₀(t_i)` and the six-term symmetric sum of `χ₁` equals `1` on
`unitSimplex3`. -/
theorem sum_shape_add_sum_s3_eq_one_of_hasRangeShift {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) (hrs : HasRangeShift ψ₀ ψ₁ χ₀ χ₁)
    (hχ : ∀ t ∈ unitSimplex3, χ₀ t = 2 * chiSymm χ₁ t)
    {t : EuclideanSpace ℝ (Fin 3)} (ht : t ∈ unitSimplex3) :
    (∑ i : Fin 3, ψ₀ (t i)) + sum_s3 (fun l m n ↦ χ₁ (vec3 (t l) (t m) (t n))) = 1 := by
  have hconst := ((hasRangeShift_iff_symm_and_sum hrule).mp hrs).2.2 t ht
  rw [rsdConstSum_def, sum_s3Plus_eq] at hconst
  have ht012 : vec3 (t 0) (t 1) (t 2) ∈ unitSimplex3 :=
    permVec3_mapsTo_unitSimplex3 (l := 0) (m := 1) (n := 2) (by decide) ht
  have ht120 : vec3 (t 1) (t 2) (t 0) ∈ unitSimplex3 :=
    permVec3_mapsTo_unitSimplex3 (l := 1) (m := 2) (n := 0) (by decide) ht
  have ht201 : vec3 (t 2) (t 0) (t 1) ∈ unitSimplex3 :=
    permVec3_mapsTo_unitSimplex3 (l := 2) (m := 0) (n := 1) (by decide) ht
  have h012 := hχ _ ht012
  have h120 := hχ _ ht120
  have h201 := hχ _ ht201
  simp only [chiSymm_def, vec3_apply_0, vec3_apply_1, vec3_apply_2] at h012 h120 h201
  rw [sum_s3_eq]
  linarith

/-- Necessary and sufficient parametric characterization of affinity-invariant RSD rules: an RSD
rule `[ψ₀, ψ₁, χ₀, χ₁]` is affinity invariant if and only if it has the range shift property,
`ψ₁ = ψ₀` on `[0, 1]`, `χ₀ = 2 • chiSymm χ₁` on `unitSimplex3`, and
`χ₁(t₁, t₀, t₂) + χ₁(t₂, t₀, t₁) = t₀ * ∑_{(l,m,n) ∈ S₃} χ₁(t_l, t_m, t_n)` on `unitSimplex3`. -/
theorem isAffineInvariant_iff_hasRangeShift_and_chi {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) :
    IsAffineInvariant ψ₀ ψ₁ χ₀ χ₁ ↔
      HasRangeShift ψ₀ ψ₁ χ₀ χ₁ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ψ₁ t = ψ₀ t) ∧
      (∀ t ∈ unitSimplex3, χ₀ t = 2 * chiSymm χ₁ t) ∧
      (∀ t ∈ unitSimplex3,
        χ₁ (vec3 (t 1) (t 0) (t 2)) + χ₁ (vec3 (t 2) (t 0) (t 1)) =
          t 0 * sum_s3 (fun l m n ↦ χ₁ (vec3 (t l) (t m) (t n)))) := by
  constructor
  · intro haff
    have hrs := haff.hasRangeShift
    obtain ⟨hψ, -, -, hχ⟩ := haff.isDSymmetric_and_chiSymm hrule
    have hχ_add : ∀ t ∈ unitSimplex3, χ₀ t = χ₁ t + χ₁ (vec3 (t 1) (t 0) (t 2)) :=
      fun t ht ↦ by rw [hχ t ht, two_mul_chiSymm_eq]
    have hsum : ∀ t ∈ unitSimplex3,
        (∑ i : Fin 3, ψ₀ (t i)) + sum_s3 (fun l m n ↦ χ₁ (vec3 (t l) (t m) (t n))) = 1 :=
      fun _ ht ↦ sum_shape_add_sum_s3_eq_one_of_hasRangeShift hrule hrs hχ ht
    exact ⟨hrs, hψ, hχ, (isAffineInvariant_iff_of_sum_s3 hψ hχ_add hsum).mp haff⟩
  · rintro ⟨hrs, hψ, hχ, hchi⟩
    have hχ_add : ∀ t ∈ unitSimplex3, χ₀ t = χ₁ t + χ₁ (vec3 (t 1) (t 0) (t 2)) :=
      fun t ht ↦ by rw [hχ t ht, two_mul_chiSymm_eq]
    have hsum : ∀ t ∈ unitSimplex3,
        (∑ i : Fin 3, ψ₀ (t i)) + sum_s3 (fun l m n ↦ χ₁ (vec3 (t l) (t m) (t n))) = 1 :=
      fun _ ht ↦ sum_shape_add_sum_s3_eq_one_of_hasRangeShift hrule hrs hχ ht
    exact (isAffineInvariant_iff_of_sum_s3 hψ hχ_add hsum).mpr hchi

end Characterization

/-! ### 2. Multiplicative Sufficient Criterion for Affinity Invariance -/

section MultiplicativeCriterion

private noncomputable def simplexRay012 (t : ℝ) :
    ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun s := vec3 t (1 - t - s) s
  linear :=
    { toFun := fun s ↦ vec3 0 (-s) s
      map_add' := fun u v ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp; ring
      map_smul' := fun r u ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp }
  map_vadd' := fun s v ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [vadd_eq_add]; ring

private lemma simplexRay012_mapsTo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    MapsTo (simplexRay012 t) (Set.Icc 0 ((1 - t) / 2)) unitSimplex3 ∧
      MapsTo (simplexRay012 t) (Set.Ioo 0 ((1 - t) / 2)) unitSimplex3Interior := by
  refine ⟨fun s hs ↦ ⟨fun q ↦ ?_, ?_⟩, fun s hs ↦ ⟨?_, fun q ↦ ?_⟩⟩
  · fin_cases q <;> simp [simplexRay012] <;> linarith [ht.1, ht.2, hs.1, hs.2]
  · simp [simplexRay012]; ring
  · refine ⟨fun q ↦ ?_, by simp [simplexRay012]; ring⟩
    fin_cases q <;> simp [simplexRay012] <;> linarith [ht.1, ht.2, hs.1, hs.2]
  · fin_cases q <;> simp [simplexRay012] <;> linarith [ht.1, ht.2, hs.1, hs.2]

private lemma tendsto_div_of_c1_ray {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsub : unitSimplex3 ⊆ Ω) (hint : unitSimplex3Interior ⊆ interior Ω)
    (hh : IsC1On Ω h) {b : ℝ} (hb : 0 < b)
    (γ : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hmap : MapsTo γ (Set.Icc 0 b) unitSimplex3)
    (hmap_int : MapsTo γ (Set.Ioo 0 b) unitSimplex3Interior)
    (h0 : h (γ 0) = 0) :
    Tendsto (fun s ↦ h (γ s) / s) (𝓝[Set.Ioo 0 b] 0) (𝓝 (c1FDeriv Ω h (γ 0) (γ.linear 1))) := by
  let I := Set.Icc (0 : ℝ) b
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, hb.le⟩
  have hdense : I ⊆ closure (interior I) := by
    rw [interior_Icc, closure_Ioo hb.ne]
  have hmapΩ : MapsTo γ I Ω := fun _ hs ↦ hsub (hmap hs)
  have hmapΩ_int : MapsTo γ (interior I) (interior Ω) := by
    rw [interior_Icc]
    exact fun _ hs ↦ hint (hmap_int hs)
  have hc1 : IsC1OnReal I (h ∘ γ) := hh.comp_affine_real hdense γ hmapΩ hmapΩ_int
  have hderiv : HasDerivWithinAt (h ∘ γ) (c1FDeriv Ω h (γ 0) (γ.linear 1)) (Set.Ioo 0 b) 0 := by
    rw [← extDerivReal_comp_affine_real hh hdense γ hmapΩ hmapΩ_int h0I]
    exact (hasDerivWithinAt_extDerivReal_of_convex (convex_Icc 0 b) hc1 h0I).mono
      Ioo_subset_Icc_self
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hderiv
  have hdiff : Set.Ioo (0 : ℝ) b \ {0} = Set.Ioo 0 b := by
    ext s
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_Ioo, and_iff_left_iff_imp]
    exact fun hs ↦ hs.1.ne'
  rw [hdiff] at hslope
  refine hslope.congr' (eventually_nhdsWithin_of_forall fun s _ ↦ ?_)
  simp [slope_def_field, Function.comp_apply, h0]

private lemma tendsto_cont_ray {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hsub : unitSimplex3 ⊆ Ω) (hφ : IsC1On Ω φ)
    {b : ℝ} (hb : 0 < b) (γ : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hmap : MapsTo γ (Set.Icc 0 b) unitSimplex3) :
    Tendsto (fun s ↦ φ (γ s)) (𝓝[Set.Ioo 0 b] 0) (𝓝 (φ (γ 0))) := by
  have hγ_cont : Continuous γ := by
    have heq : (γ : ℝ → EuclideanSpace ℝ (Fin 3)) = fun s ↦ s • γ.linear 1 + γ 0 :=
      funext fun s ↦ by
        have hlin : γ.linear s = s • γ.linear 1 := by
          simpa [smul_eq_mul] using map_smul γ.linear s (1 : ℝ)
        simpa only [vadd_eq_add, add_zero, hlin] using γ.map_vadd 0 s
    rw [heq]; exact (continuous_id.smul continuous_const).add continuous_const
  exact ((hφ.continuousOn.comp hγ_cont.continuousOn fun _ hs ↦ hsub (hmap hs)) 0
    ⟨le_rfl, hb.le⟩).mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)

private lemma shape_eq_of_hasRangeShift_mul {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) (hrs : HasRangeShift ψ₀ ψ₁ χ₀ χ₁)
    (hφ : IsC1On Ω φ) (hχ₁ : EqOn χ₁ (fun t ↦ χ₀ t * φ t) Ω)
    (hφ_symm : ∀ t ∈ unitSimplex3,
      1 = φ (vec3 (t 0) (t 1) (t 2)) + φ (vec3 (t 1) (t 0) (t 2)))
    (hφ_cyc : ∀ t ∈ unitSimplex3,
      χ₀ (vec3 (t 2) (t 0) (t 1)) * φ (vec3 (t 2) (t 0) (t 1)) +
        χ₀ (vec3 (t 1) (t 0) (t 2)) * φ (vec3 (t 1) (t 0) (t 2)) =
        t 0 * (χ₀ (vec3 (t 0) (t 1) (t 2)) + χ₀ (vec3 (t 1) (t 2) (t 0)) +
          χ₀ (vec3 (t 2) (t 0) (t 1)))) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ₁ t = ψ₀ t := by
  have hψ₀_symm := ((hasRangeShift_iff_symm_and_sum hrule).mp hrs).1
  have hsub := hrule.unitSimplex3_subset
  have hint := hrule.unitSimplex3Interior_subset_interior
  have hderiv_ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      extDerivReal (Set.Icc 0 1) ψ₁ t = extDerivReal (Set.Icc 0 1) ψ₀ t := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have ht1_icc : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2.le, by linarith [ht.1]⟩
    let b : ℝ := (1 - t) / 2
    have hb : 0 < b := by dsimp [b]; linarith [ht.2]
    have : (𝓝[Set.Ioo 0 b] (0 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hb.ne]; exact ⟨le_rfl, hb.le⟩)
    obtain ⟨hmap012, hint012⟩ := simplexRay012_mapsTo ht
    let γ₀₁₂ := simplexRay012 t
    let γ₂₀₁ := (permVec3 2 0 1).comp γ₀₁₂
    let γ₁₀₂ := (permVec3 1 0 2).comp γ₀₁₂
    let γ₁₂₀ := (permVec3 1 2 0).comp γ₀₁₂
    have hmap201 := (permVec3_mapsTo_unitSimplex3 (l := 2) (m := 0) (n := 1)
      (by decide)).comp hmap012
    have hint201 := (permVec3_mapsTo_unitSimplex3Interior (l := 2) (m := 0) (n := 1)
      (by decide)).comp hint012
    have hmap102 := (permVec3_mapsTo_unitSimplex3 (l := 1) (m := 0) (n := 2)
      (by decide)).comp hmap012
    have hint102 := (permVec3_mapsTo_unitSimplex3Interior (l := 1) (m := 0) (n := 2)
      (by decide)).comp hint012
    have hmap120 := (permVec3_mapsTo_unitSimplex3 (l := 1) (m := 2) (n := 0)
      (by decide)).comp hmap012
    have hint120 := (permVec3_mapsTo_unitSimplex3Interior (l := 1) (m := 2) (n := 0)
      (by decide)).comp hint012
    have he2_012 : γ₀₁₂ 0 ∈ unitSimplex3Edge 2 :=
      ⟨hmap012 ⟨le_rfl, hb.le⟩, by simp [γ₀₁₂, simplexRay012]⟩
    have he0_201 : γ₂₀₁ 0 ∈ unitSimplex3Edge 0 :=
      ⟨hmap201 ⟨le_rfl, hb.le⟩, by simp [γ₂₀₁, γ₀₁₂, simplexRay012, permVec3_def]⟩
    have he2_102 : γ₁₀₂ 0 ∈ unitSimplex3Edge 2 :=
      ⟨hmap102 ⟨le_rfl, hb.le⟩, by simp [γ₁₀₂, γ₀₁₂, simplexRay012, permVec3_def]⟩
    have he1_120 : γ₁₂₀ 0 ∈ unitSimplex3Edge 1 :=
      ⟨hmap120 ⟨le_rfl, hb.le⟩, by simp [γ₁₂₀, γ₀₁₂, simplexRay012, permVec3_def]⟩
    have hpt012 : γ₀₁₂ 0 = vec3 t (1 - t) 0 := by simp [γ₀₁₂, simplexRay012]
    have hpt102 : γ₁₀₂ 0 = vec3 (1 - t) t 0 := by
      simp [γ₁₀₂, γ₀₁₂, simplexRay012, permVec3_def]
    have hlin012 : (γ₀₁₂.linear 1) 2 = 1 := by simp [γ₀₁₂, simplexRay012]
    have hl012 : Tendsto (fun s ↦ χ₀ (γ₀₁₂ s) / s) (𝓝[Set.Ioo 0 b] 0)
        (𝓝 (extDerivReal (Set.Icc 0 1) ψ₀ t)) := by
      have hc := tendsto_div_of_c1_ray hsub hint hrule.isC1On_left hb γ₀₁₂ hmap012 hint012
        (hrule.eq_zero_edge he2_012).1
      have hd : c1FDeriv Ω χ₀ (γ₀₁₂ 0) (γ₀₁₂.linear 1) = extDerivReal (Set.Icc 0 1) ψ₀ t := by
        rw [c1FDeriv_apply, Fin.sum_univ_three,
          (hrule.extPartialDeriv_edge_two he2_012 (m := 0) (by decide)).1,
          (hrule.extPartialDeriv_edge_two he2_012 (m := 1) (by decide)).1,
          hpt012, (hrule.extPartialDeriv_two ht_icc).1, hlin012]; ring
      rwa [hd] at hc
    have hl012_1 : Tendsto (fun s ↦ χ₁ (γ₀₁₂ s) / s) (𝓝[Set.Ioo 0 b] 0)
        (𝓝 (extDerivReal (Set.Icc 0 1) ψ₁ t * (1 - t))) := by
      have hc := tendsto_div_of_c1_ray hsub hint hrule.isC1On_right hb γ₀₁₂ hmap012 hint012
        (hrule.eq_zero_edge he2_012).2
      have hd : c1FDeriv Ω χ₁ (γ₀₁₂ 0) (γ₀₁₂.linear 1) =
          extDerivReal (Set.Icc 0 1) ψ₁ t * (1 - t) := by
        rw [c1FDeriv_apply, Fin.sum_univ_three,
          (hrule.extPartialDeriv_edge_two he2_012 (m := 0) (by decide)).2,
          (hrule.extPartialDeriv_edge_two he2_012 (m := 1) (by decide)).2,
          hpt012, (hrule.extPartialDeriv_two ht_icc).2, hlin012]; ring
      rwa [hd] at hc
    have hl201 : Tendsto (fun s ↦ χ₀ (γ₂₀₁ s) / s) (𝓝[Set.Ioo 0 b] 0) (𝓝 0) := by
      have hc := tendsto_div_of_c1_ray hsub hint hrule.isC1On_left hb γ₂₀₁ hmap201 hint201
        (hrule.eq_zero_edge he0_201).1
      have hd : c1FDeriv Ω χ₀ (γ₂₀₁ 0) (γ₂₀₁.linear 1) = 0 := by
        rw [c1FDeriv_apply, Fin.sum_univ_three,
          (hrule.extPartialDeriv_edge_zero_one (Or.inl he0_201) 0).1,
          (hrule.extPartialDeriv_edge_zero_one (Or.inl he0_201) 1).1,
          (hrule.extPartialDeriv_edge_zero_one (Or.inl he0_201) 2).1]; ring
      rwa [hd] at hc
    have hl120 : Tendsto (fun s ↦ χ₀ (γ₁₂₀ s) / s) (𝓝[Set.Ioo 0 b] 0) (𝓝 0) := by
      have hc := tendsto_div_of_c1_ray hsub hint hrule.isC1On_left hb γ₁₂₀ hmap120 hint120
        (hrule.eq_zero_edge he1_120).1
      have hd : c1FDeriv Ω χ₀ (γ₁₂₀ 0) (γ₁₂₀.linear 1) = 0 := by
        rw [c1FDeriv_apply, Fin.sum_univ_three,
          (hrule.extPartialDeriv_edge_zero_one (Or.inr he1_120) 0).1,
          (hrule.extPartialDeriv_edge_zero_one (Or.inr he1_120) 1).1,
          (hrule.extPartialDeriv_edge_zero_one (Or.inr he1_120) 2).1]; ring
      rwa [hd] at hc
    have hl102 : Tendsto (fun s ↦ χ₀ (γ₁₀₂ s) / s) (𝓝[Set.Ioo 0 b] 0)
        (𝓝 (extDerivReal (Set.Icc 0 1) ψ₀ t)) := by
      have hc := tendsto_div_of_c1_ray hsub hint hrule.isC1On_left hb γ₁₀₂ hmap102 hint102
        (hrule.eq_zero_edge he2_102).1
      have hd : c1FDeriv Ω χ₀ (γ₁₀₂ 0) (γ₁₀₂.linear 1) = extDerivReal (Set.Icc 0 1) ψ₀ t := by
        rw [c1FDeriv_apply, Fin.sum_univ_three,
          (hrule.extPartialDeriv_edge_two he2_102 (m := 0) (by decide)).1,
          (hrule.extPartialDeriv_edge_two he2_102 (m := 1) (by decide)).1]
        have hlin2 : (γ₁₀₂.linear 1) 2 = 1 := by
          simp [γ₁₀₂, γ₀₁₂, simplexRay012, AffineMap.comp_linear]
        have hpt : γ₁₀₂ 0 = vec3 (1 - t) (1 - (1 - t)) 0 := by
          simp [γ₁₀₂, γ₀₁₂, simplexRay012, permVec3_def]
        rw [hlin2, hpt, (hrule.extPartialDeriv_two ht1_icc).1, ← (hψ₀_symm t ht_icc).2]; ring
      rwa [hd] at hc
    have hφ201 := tendsto_cont_ray hsub hφ hb γ₂₀₁ hmap201
    have hφ102 := tendsto_cont_ray hsub hφ hb γ₁₀₂ hmap102
    have hφ012 := tendsto_cont_ray hsub hφ hb γ₀₁₂ hmap012
    have heq_cyc : (fun s ↦ (χ₀ (γ₂₀₁ s) / s) * φ (γ₂₀₁ s) + (χ₀ (γ₁₀₂ s) / s) * φ (γ₁₀₂ s))
        =ᶠ[𝓝[Set.Ioo 0 b] 0]
        (fun s ↦ t * (χ₀ (γ₀₁₂ s) / s + χ₀ (γ₁₂₀ s) / s + χ₀ (γ₂₀₁ s) / s)) := by
      refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
      dsimp only
      have hcyc := hφ_cyc (γ₀₁₂ s) (hmap012 (Ioo_subset_Icc_self hs))
      have h0 : γ₀₁₂ s 0 = t := by simp [γ₀₁₂, simplexRay012]
      rw [show vec3 (γ₀₁₂ s 2) (γ₀₁₂ s 0) (γ₀₁₂ s 1) = γ₂₀₁ s from rfl,
        show vec3 (γ₀₁₂ s 1) (γ₀₁₂ s 0) (γ₀₁₂ s 2) = γ₁₀₂ s from rfl,
        vec3_self_eq (γ₀₁₂ s),
        show vec3 (γ₀₁₂ s 1) (γ₀₁₂ s 2) (γ₀₁₂ s 0) = γ₁₂₀ s from rfl, h0] at hcyc
      linear_combination s⁻¹ * hcyc
    have hlim_cyc := tendsto_nhds_unique
      (((hl201.mul hφ201).add (hl102.mul hφ102)).congr' heq_cyc)
      (((hl012.add hl120).add hl201).const_mul t)
    have heq_mul : (fun s ↦ χ₁ (γ₀₁₂ s) / s) =ᶠ[𝓝[Set.Ioo 0 b] 0]
        (fun s ↦ (χ₀ (γ₀₁₂ s) / s) * φ (γ₀₁₂ s)) :=
      eventually_nhdsWithin_of_forall fun s hs ↦ by
        dsimp only; rw [hχ₁ (hsub (hmap012 (Ioo_subset_Icc_self hs)))]; ring
    have hlim_mul := tendsto_nhds_unique (hl012_1.congr' heq_mul) (hl012.mul hφ012)
    rw [hpt102] at hlim_cyc
    rw [hpt012] at hlim_mul
    have hsymm_t := hφ_symm (vec3 t (1 - t) 0) (hpt012 ▸ he2_012.1)
    simp only [vec3_apply_0, vec3_apply_1, vec3_apply_2] at hsymm_t
    have hmul_eq : extDerivReal (Set.Icc 0 1) ψ₁ t * (1 - t) =
        extDerivReal (Set.Icc 0 1) ψ₀ t * (1 - t) := by
      linear_combination hlim_mul - hlim_cyc - extDerivReal (Set.Icc 0 1) ψ₀ t * hsymm_t
    exact mul_right_cancel₀ (sub_ne_zero.mpr ht.2.ne') hmul_eq
  have hc1_₀ := hrule.isAdmissibleShapePair.isC1OnReal_left
  have hc1_₁ := hrule.isAdmissibleShapePair.isC1OnReal_right
  have hderiv_icc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      extDerivReal (Set.Icc 0 1) ψ₁ t = extDerivReal (Set.Icc 0 1) ψ₀ t := by
    intro t ht
    have : (𝓝[Set.Ioo 0 1] t).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; exact ht)
    have ht₁ := (hc1_₁.continuousOn_extDerivReal t ht).mono_left
      (nhdsWithin_mono t Ioo_subset_Icc_self)
    have ht₀ := (hc1_₀.continuousOn_extDerivReal t ht).mono_left
      (nhdsWithin_mono t Ioo_subset_Icc_self)
    exact tendsto_nhds_unique (ht₁.congr' (eventually_nhdsWithin_of_forall hderiv_ioo)) ht₀
  intro t ht
  have hdiff_d : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r ↦ ψ₁ r - ψ₀ r) 0 (Set.Icc 0 1) s := fun s hs ↦ by
    have hd₁ := hasDerivWithinAt_extDerivReal_of_convex (convex_Icc (0 : ℝ) 1) hc1_₁ hs
    have hd₀ := hasDerivWithinAt_extDerivReal_of_convex (convex_Icc (0 : ℝ) 1) hc1_₀ hs
    exact (hd₁.sub hd₀).congr_deriv (sub_eq_zero.mpr (hderiv_icc s hs))
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    hdiff_d (fun _ _ ↦ by rw [norm_zero]) ht ⟨le_rfl, zero_le_one⟩
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
  rw [hrule.isAdmissibleShapePair.right_zero, hrule.isAdmissibleShapePair.left_zero,
    sub_zero] at hmvt
  exact sub_eq_zero.mp hmvt.symm

/-- Multiplicative sufficient criterion for affinity invariance: if `[ψ₀, ψ₁, χ₀, χ₁]` is an RSD
rule on `Ω` with the range shift property and `χ₁ = χ₀ * φ` on `Ω` for `φ ∈ C^1(Ω)` satisfying
`1 = φ(t₀, t₁, t₂) + φ(t₁, t₀, t₂)` and the cyclic relation
`χ₀(t₂, t₀, t₁) φ(t₂, t₀, t₁) + χ₀(t₁, t₀, t₂) φ(t₁, t₀, t₂) =
  t₀ (χ₀(t₀, t₁, t₂) + χ₀(t₁, t₂, t₀) + χ₀(t₂, t₀, t₁))` on `unitSimplex3`, then
`[ψ₀, ψ₁, χ₀, χ₁]` is affinity invariant. -/
theorem isAffineInvariant_of_hasRangeShift_mul {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) (hrs : HasRangeShift ψ₀ ψ₁ χ₀ χ₁)
    (hφ : IsC1On Ω φ) (hχ₁ : EqOn χ₁ (fun t ↦ χ₀ t * φ t) Ω)
    (hφ_symm : ∀ t ∈ unitSimplex3,
      1 = φ (vec3 (t 0) (t 1) (t 2)) + φ (vec3 (t 1) (t 0) (t 2)))
    (hφ_cyc : ∀ t ∈ unitSimplex3,
      χ₀ (vec3 (t 2) (t 0) (t 1)) * φ (vec3 (t 2) (t 0) (t 1)) +
        χ₀ (vec3 (t 1) (t 0) (t 2)) * φ (vec3 (t 1) (t 0) (t 2)) =
        t 0 * (χ₀ (vec3 (t 0) (t 1) (t 2)) + χ₀ (vec3 (t 1) (t 2) (t 0)) +
          χ₀ (vec3 (t 2) (t 0) (t 1)))) :
    IsAffineInvariant ψ₀ ψ₁ χ₀ χ₁ := by
  have hψ_eq := shape_eq_of_hasRangeShift_mul hrule hrs hφ hχ₁ hφ_symm hφ_cyc
  have hχ₀_symm := ((hasRangeShift_iff_symm_and_sum hrule).mp hrs).2.1
  have hsub := hrule.unitSimplex3_subset
  have hχ_symm : ∀ t ∈ unitSimplex3, χ₀ t = 2 * chiSymm χ₁ t := by
    intro t ht
    have ht102 : vec3 (t 1) (t 0) (t 2) ∈ unitSimplex3 :=
      permVec3_mapsTo_unitSimplex3 (l := 1) (m := 0) (n := 2) (by decide) ht
    have hsw := hχ₀_symm t ht
    rw [vec3_self_eq t] at hsw
    have hφ1 := hφ_symm t ht
    rw [vec3_self_eq t] at hφ1
    rw [two_mul_chiSymm_eq, hχ₁ (hsub ht), hχ₁ (hsub ht102)]
    dsimp only
    rw [← hsw]
    linear_combination χ₀ t * hφ1
  have hchi : ∀ t ∈ unitSimplex3,
      χ₁ (vec3 (t 1) (t 0) (t 2)) + χ₁ (vec3 (t 2) (t 0) (t 1)) =
        t 0 * sum_s3 (fun l m n ↦ χ₁ (vec3 (t l) (t m) (t n))) := by
    intro t ht
    have ht012 : vec3 (t 0) (t 1) (t 2) ∈ unitSimplex3 :=
      permVec3_mapsTo_unitSimplex3 (l := 0) (m := 1) (n := 2) (by decide) ht
    have ht102 : vec3 (t 1) (t 0) (t 2) ∈ unitSimplex3 :=
      permVec3_mapsTo_unitSimplex3 (l := 1) (m := 0) (n := 2) (by decide) ht
    have ht120 : vec3 (t 1) (t 2) (t 0) ∈ unitSimplex3 :=
      permVec3_mapsTo_unitSimplex3 (l := 1) (m := 2) (n := 0) (by decide) ht
    have ht201 : vec3 (t 2) (t 0) (t 1) ∈ unitSimplex3 :=
      permVec3_mapsTo_unitSimplex3 (l := 2) (m := 0) (n := 1) (by decide) ht
    have hs012 := hχ_symm _ ht012
    have hs120 := hχ_symm _ ht120
    have hs201 := hχ_symm _ ht201
    simp only [chiSymm_def, vec3_apply_0, vec3_apply_1, vec3_apply_2] at hs012 hs120 hs201
    have hsum_eq : sum_s3 (fun l m n ↦ χ₁ (vec3 (t l) (t m) (t n))) =
        χ₀ (vec3 (t 0) (t 1) (t 2)) + χ₀ (vec3 (t 1) (t 2) (t 0)) +
          χ₀ (vec3 (t 2) (t 0) (t 1)) := by
      rw [sum_s3_eq]
      linarith
    rw [hχ₁ (hsub ht102), hχ₁ (hsub ht201), hsum_eq]
    dsimp only
    rw [add_comm]
    exact hφ_cyc t ht
  exact (isAffineInvariant_iff_hasRangeShift_and_chi hrule).mpr ⟨hrs, hψ_eq, hχ_symm, hchi⟩

end MultiplicativeCriterion

/-! ### 3. Sextic Affinity-Invariant Rule and Global Mesh-Spline Reproduction -/

section SexticAndMeshSplines

/-- The degree-6 polynomial RSD rule `[PhiShape, PhiShape, chiEx315a₀, chiEx515₁]` is affinity
invariant. -/
theorem isAffineInvariant_ex515 :
    IsAffineInvariant PhiShape PhiShape chiEx315a₀ chiEx515₁ :=
  isAffineInvariant_of_hasRangeShift_mul isRsdRuleOn_ex515
    (hasRangeShift_of_ex315a_shape PhiShape chiEx515₁) phiEx515_isC1On
    (fun _ _ ↦ rfl) (fun _ ht ↦ phiEx515_add_swap ht)
    (fun t _ ↦ chiEx515_factor_identity t)

/-- Explicit polynomial form of the degree-6 affinity-invariant RSD rule with
`χ₀(t) = 30 t₀² t₁² t₂` and `χ₁(t) = 30 t₀² t₁³ t₂ + 15 t₀² t₁² t₂²`. -/
theorem isAffineInvariant_ex515_poly :
    IsAffineInvariant PhiShape PhiShape
      (fun t ↦ 30 * t 0 ^ 2 * t 1 ^ 2 * t 2)
      (fun t ↦ 30 * t 0 ^ 2 * t 1 ^ 3 * t 2 + 15 * t 0 ^ 2 * t 1 ^ 2 * t 2 ^ 2) := by
  have h0 : (fun t : EuclideanSpace ℝ (Fin 3) ↦ 30 * t 0 ^ 2 * t 1 ^ 2 * t 2) = chiEx315a₀ :=
    funext fun t ↦ (chiEx315a₀_def t).symm
  have h1 : (fun t : EuclideanSpace ℝ (Fin 3) ↦
      30 * t 0 ^ 2 * t 1 ^ 3 * t 2 + 15 * t 0 ^ 2 * t 1 ^ 2 * t 2 ^ 2) = chiEx515₁ :=
    funext fun t ↦ (chiEx515₁_eq_poly t).symm
  rw [h0, h1]
  exact isAffineInvariant_ex515

/-- Over any finite conformal planar triangulation with transversal edge directions, an RSD rule
with the range shift property reproduces every constant function `c` identically across
`SimplexSpline.triDomain T`. -/
theorem rsdMeshSpline_const_of_hasRangeShift {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) (hrs : HasRangeShift ψ₀ ψ₁ χ₀ χ₁)
    {T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hT : SimplexSpline.IsConformalTriangulation T)
    {u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ a b : EuclideanSpace ℝ (Fin 2),
      s(a, b) ∈ SimplexSpline.triEdges T → IsNotParallel (u s(a, b)) (a - b))
    (c : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ SimplexSpline.triDomain T) :
    rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T (fun _ ↦ c) (fun _ ↦ 0) u x = c := by
  obtain ⟨m, hm⟩ := (SimplexSpline.mem_triDomain_iff T).mp hx
  rw [rsdMeshSpline_eq_piece hrule hT (fun _ ↦ c) (fun _ ↦ 0) u m hm, rsdMeshPiece_apply]
  have hg : meshGerm T (fun _ ↦ c) (fun _ ↦ 0) m = FirstOrderGerm.constGerm (T m) c :=
    FirstOrderGerm.ext rfl rfl rfl
  rw [hg]
  exact hrs.rsdInterp_constGerm (T m) c (isTransversalEdgeDirs_meshEdgeDirs T u hu m) hm

/-- Over any finite conformal planar triangulation with transversal edge directions, an
affinity-invariant RSD rule reproduces every planar affine functional `A : ℝ² →ᵃ[ℝ] ℝ` identically
across `SimplexSpline.triDomain T`. -/
theorem rsdMeshSpline_affine_of_isAffineInvariant {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) (haff : IsAffineInvariant ψ₀ ψ₁ χ₀ χ₁)
    {T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hT : SimplexSpline.IsConformalTriangulation T)
    {u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ a b : EuclideanSpace ℝ (Fin 2),
      s(a, b) ∈ SimplexSpline.triEdges T → IsNotParallel (u s(a, b)) (a - b))
    (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ SimplexSpline.triDomain T) :
    rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T A (fun _ ↦ A.linear.toContinuousLinearMap) u x = A x := by
  obtain ⟨m, hm⟩ := (SimplexSpline.mem_triDomain_iff T).mp hx
  rw [rsdMeshSpline_eq_piece hrule hT A (fun _ ↦ A.linear.toContinuousLinearMap) u m hm,
    rsdMeshPiece_apply]
  have hg : meshGerm T A (fun _ ↦ A.linear.toContinuousLinearMap) m =
      FirstOrderGerm.affineGerm (T m) A :=
    FirstOrderGerm.ext rfl rfl rfl
  rw [hg]
  exact haff (T m) (meshEdgeDirs T u m) A (isTransversalEdgeDirs_meshEdgeDirs T u hu m) x hm

/-- Concrete global witness on `SimplexSpline.stdSquareTriangulation`: for every affine functional
`A : ℝ² →ᵃ[ℝ] ℝ`, the global spline assembled from the degree-6 rule
`[PhiShape, PhiShape, chiEx315a₀, chiEx515₁]` and `stdSquareTransversalDir` belongs to $C^1$ on
`[0, 1]^2` and agrees with `A` everywhere on `SimplexSpline.triDomain stdSquareTriangulation`. -/
theorem rsdMeshSpline_ex515_stdSquare_affine (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    let F := rsdMeshSpline PhiShape PhiShape chiEx315a₀ chiEx515₁
      SimplexSpline.stdSquareTriangulation A (fun _ ↦ A.linear.toContinuousLinearMap)
      stdSquareTransversalDir
    IsC1On (SimplexSpline.triDomain SimplexSpline.stdSquareTriangulation) F ∧
      ∀ x ∈ SimplexSpline.triDomain SimplexSpline.stdSquareTriangulation, F x = A x :=
  ⟨rsdMeshSpline_isC1On isRsdRuleOn_ex515
      SimplexSpline.isConformalTriangulation_stdSquareTriangulation A
      (fun _ ↦ A.linear.toContinuousLinearMap) stdSquareTransversalDir
      forall_isNotParallel_stdSquareTriangulation,
    fun _ hx ↦ rsdMeshSpline_affine_of_isAffineInvariant isRsdRuleOn_ex515
      isAffineInvariant_ex515 SimplexSpline.isConformalTriangulation_stdSquareTriangulation
      forall_isNotParallel_stdSquareTriangulation A hx⟩

end SexticAndMeshSplines

end Papers.arxiv_2308_15201
