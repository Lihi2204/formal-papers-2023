module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Universal minima of
   potentials of certain spherical designs contained in the fewest parallel hyperplanes",
   arXiv:2301.06623, https://arxiv.org/abs/2301.06623. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06623.GegenbauerAndDesigns

import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# General Properties of Stiff Spherical Configurations and Their Duals

Formalizes §6 (`main.tex` lines 609–728) of Sergiy Borodachov's paper (`arXiv:2301.06623`):
* `centerOfMass`, `proposition_1stiff`: `1`-stiff configurations (`Proposition \ref{1stiff}`).
* `proposition_perp`: dual $\mathcal{D}_1(\omega_N) = L^\bot \cap S^d$ (`Proposition \ref{perp}`).
* `IsRegularPolygon`, `proposition_S1`: $m$-stiff configurations on $S^1$ as regular $2m$-gons
  (`Proposition \ref{S1}`, `\eqref{phi1}`).
* `proposition_symm'`: antipodality and triple-dual stabilization (`Proposition \ref{symm'}`).
* `InGeneralPosition`, `proposition_gp`: $|\mathcal{D}_m(\omega_N)| \le m^{d+1}$ and
  non-general-position duals (`Proposition \ref{gp}`).
* `proposition_semigroup`: additive semigroup property, $d \ge 2$ (`Proposition \ref{semigroup}`).

## Source correspondence & errata
* `main.tex` lines 609–728. Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_06623

open Finset Filter MeasureTheory Metric MvPolynomial Polynomial Quadrature Set
open scoped RealInnerProductSpace Topology

/-! ### 1. Center of Mass, `1`-Stiff Configurations, and Their Duals -/

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

private def normalizeVec {d : ℕ} (v : Vec d) (hv : v ≠ 0) : UnitSphere d :=
  ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)])⟩

private theorem exists_unitSphere_mem_of_finrank_pos {d : ℕ}
    {S : Submodule ℝ (Vec d)} (hpos : 0 < Module.finrank ℝ S) :
    ∃ z : UnitSphere d, (z : Vec d) ∈ S := by
  obtain ⟨⟨v, hv_mem⟩, hv_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hv0 : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
  exact ⟨normalizeVec v hv0, S.smul_mem ‖v‖⁻¹ hv_mem⟩

private theorem unitSphere_coe_ne_zero {d : ℕ} (z : UnitSphere d) : (z : Vec d) ≠ 0 := fun h0 ↦ by
  have hn := mem_sphere_zero_iff_norm.mp z.2; rw [h0, norm_zero] at hn; norm_num at hn

private theorem finrank_orthogonal_singleton_unitSphere {d : ℕ} (z : UnitSphere d) :
    Module.finrank ℝ (ℝ ∙ (z : Vec d))ᗮ = d := by
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (z : Vec d))
  rw [finrank_euclideanSpace_fin, finrank_span_singleton (unitSphere_coe_ne_zero z)] at h; omega

private theorem encard_range_sphereGegenbauerZero_le (d m : ℕ) :
    (Set.range (sphereGegenbauerZero d m)).encard ≤ m := by
  rw [← Set.image_univ]; exact (Set.encard_image_le _ _).trans (by simp)

/-- **Center of mass** `c = (1 / N) ∑ i, x_i` of a configuration `ω` on `S^d` (`main.tex:621`). -/
def centerOfMass {d N : ℕ} (ω : Fin N → UnitSphere d) : EuclideanSpace ℝ (Fin (d + 1)) :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N, (ω i : EuclideanSpace ℝ (Fin (d + 1)))

/-- Definitional unfolding of `centerOfMass`. -/
theorem centerOfMass_def {d N : ℕ} (ω : Fin N → UnitSphere d) :
    centerOfMass ω = ((N : ℝ)⁻¹) • ∑ i : Fin N, (ω i : EuclideanSpace ℝ (Fin (d + 1))) := by rfl

/-- `centerOfMass ω = 0` iff the sum of the configuration vectors vanishes. -/
@[simp, grind =]
theorem centerOfMass_eq_zero_iff {d N : ℕ} (ω : Fin N → UnitSphere d) :
    centerOfMass ω = 0 ↔ ∑ i : Fin N, (ω i : EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
  rw [centerOfMass_def, smul_eq_zero]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact or_iff_right (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))

private theorem mem_dualConfig_one_iff_inner_eq_zero {d N : ℕ} (hd : 1 ≤ d)
    {ω : Fin N → UnitSphere d} (hdes : IsSphericalDesign d 1 ω) (z : UnitSphere d) :
    z ∈ dualConfig 1 ω ↔ ∀ i : Fin N, ⟪(z : Vec d), (ω i : Vec d)⟫ = 0 := by
  refine ⟨fun hz i ↦ ?_, fun horth ↦ ?_⟩
  · have hst : IsMStiff 1 ω := (isMStiff_iff 1 ω).mpr ⟨hd, le_rfl, hdes, ⟨z, hz⟩⟩
    obtain ⟨j, hj⟩ := (proposition_mtight hst hz).1 ▸ (mem_dotSet_iff ω z _).mpr ⟨i, rfl⟩
    have h0 := eval_sphericalGegenbauerZero hd 1 0
    rw [sphericalGegenbauerPoly_one, Polynomial.eval_X] at h0
    rw [Fin.eq_zero j, h0] at hj; exact hj.symm
  · rw [mem_dualConfig_iff]
    refine (Set.encard_le_encard fun t ht ↦ ?_).trans (by simp : ({0} : Set ℝ).encard ≤ 1)
    rw [mem_dotSet_iff] at ht; rcases ht with ⟨i, rfl⟩; exact horth i

/-- A nonempty configuration `ω` on `S^d` (`1 ≤ d`) is a spherical `1`-design iff its center of
mass is at the origin (`main.tex` line 626). -/
theorem isSphericalDesign_one_iff_centerOfMass_eq_zero {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (ω : Fin N → UnitSphere d) :
    IsSphericalDesign d 1 ω ↔ centerOfMass ω = 0 := by
  rw [theorem_cd_i_iff_ii hd hN ω, centerOfMass_eq_zero_iff]
  have hmem : (∀ k ∈ Set.Icc 1 1, k ∈ indexSet ω) ↔ 1 ∈ indexSet ω :=
    ⟨fun h ↦ h 1 ⟨le_rfl, le_rfl⟩, fun h k hk ↦ (le_antisymm hk.2 hk.1 : k = 1) ▸ h⟩
  rw [hmem, mem_indexSet_iff]
  simp only [le_refl, true_and, sphericalGegenbauerPoly_one, Polynomial.eval_X]
  have hsq : ∑ i : Fin N, ∑ j : Fin N, ⟪(ω i : Vec d), (ω j : Vec d)⟫ =
      ‖∑ i : Fin N, (ω i : Vec d)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_sum]
  rw [hsq, sq_eq_zero_iff, norm_eq_zero]

/-- **`Proposition \ref{1stiff}` (`main.tex` lines 622–627)**: for `1 ≤ d` and `1 ≤ N`, a
configuration `ω` on `S^d` is `1`-stiff iff its center of mass is at the origin and `ω` is
contained in a `d`-dimensional linear subspace of `ℝ^(d+1)`. -/
theorem proposition_1stiff {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) (ω : Fin N → UnitSphere d) :
    IsMStiff 1 ω ↔ centerOfMass ω = 0 ∧
      ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))),
        Module.finrank ℝ L = d ∧ ∀ i : Fin N, (ω i : EuclideanSpace ℝ (Fin (d + 1))) ∈ L := by
  rw [isMStiff_iff]; constructor
  · rintro ⟨_, _, hdes, ⟨z, hz⟩⟩
    refine ⟨(isSphericalDesign_one_iff_centerOfMass_eq_zero hd hN ω).mp hdes,
      (ℝ ∙ (z : Vec d))ᗮ, finrank_orthogonal_singleton_unitSphere z, fun i ↦ ?_⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
    exact (mem_dualConfig_one_iff_inner_eq_zero hd hdes z).mp hz i
  · rintro ⟨hc, L, hLdim, hLmem⟩
    have hdes := (isSphericalDesign_one_iff_centerOfMass_eq_zero hd hN ω).mpr hc
    have hsum := Submodule.finrank_add_finrank_orthogonal L
    rw [hLdim, finrank_euclideanSpace_fin] at hsum
    obtain ⟨z, hz⟩ := exists_unitSphere_mem_of_finrank_pos (by omega : 0 < Module.finrank ℝ Lᗮ)
    refine ⟨hd, le_rfl, hdes, ⟨z, ?_⟩⟩
    exact (mem_dualConfig_one_iff_inner_eq_zero hd hdes z).mpr fun i ↦ by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal L _).mp hz (ω i) (hLmem i)

/-- **`Proposition \ref{perp}` (`main.tex` lines 630–640)**: for a `1`-stiff configuration `ω`
on `S^d`, `D_1(ω) = Lᗮ ∩ S^d` where `L = span ω`. If `dim L ≤ d - 1`, then
`dim Lᗮ = d + 1 - dim L ≥ 2`; if `dim L = d`, then `D_1(ω) = {a, -a}` for some `a ∈ S^d` with
`a ≠ -a`, and `![a, -a]` is `1`-stiff. -/
theorem proposition_perp {d N : ℕ} {ω : Fin N → UnitSphere d} (hω : IsMStiff 1 ω) :
    let L : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
      Submodule.span ℝ (Set.range fun i : Fin N ↦ (ω i : EuclideanSpace ℝ (Fin (d + 1))))
    let k : ℕ := Module.finrank ℝ L
    dualConfig 1 ω = {z : UnitSphere d | (z : EuclideanSpace ℝ (Fin (d + 1))) ∈ Lᗮ} ∧
      (k ≤ d - 1 → Module.finrank ℝ Lᗮ = d + 1 - k ∧ 2 ≤ Module.finrank ℝ Lᗮ) ∧
      (k = d → ∃ a : UnitSphere d, a ≠ -a ∧ dualConfig 1 ω = {a, -a} ∧ IsMStiff 1 ![a, -a]) := by
  intro L k; have hd : 1 ≤ d := hω.one_le_dim; have hN : 1 ≤ N := hω.one_le_card
  have hdual_eq : dualConfig 1 ω = {z : UnitSphere d | (z : Vec d) ∈ Lᗮ} := by
    refine Set.ext fun z ↦ ?_; change z ∈ dualConfig 1 ω ↔ (z : Vec d) ∈ Lᗮ
    rw [mem_dualConfig_one_iff_inner_eq_zero hd hω.isSphericalDesign z, Submodule.mem_orthogonal]
    refine ⟨fun horth u hu ↦ Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [inner_smul_left, RCLike.conj_to_real, hx, mul_zero]) hu,
      fun hz i ↦ by rw [real_inner_comm]; exact hz (ω i) (Submodule.subset_span ⟨i, rfl⟩)⟩
    rintro _ ⟨i, rfl⟩; rw [real_inner_comm]; exact horth i
  have hsum := Submodule.finrank_add_finrank_orthogonal L
  rw [finrank_euclideanSpace_fin] at hsum
  refine ⟨hdual_eq, fun hk ↦ ⟨by omega, by omega⟩, fun hk ↦ ?_⟩
  obtain ⟨a, ha_mem⟩ := exists_unitSphere_mem_of_finrank_pos (by omega : 0 < Module.finrank ℝ Lᗮ)
  have ha_ne0 := unitSphere_coe_ne_zero a
  have hspan_eq : ℝ ∙ (a : Vec d) = Lᗮ :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha_mem))
      (by rw [finrank_span_singleton ha_ne0]; omega)
  have ha_ne_neg : a ≠ -a := fun heq ↦ ha_ne0 <| by
    have hv := congrArg Subtype.val heq; rw [coe_neg_sphere, eq_neg_iff_add_eq_zero, ← two_smul ℝ,
      smul_eq_zero] at hv; exact hv.resolve_left two_ne_zero
  refine ⟨a, ha_ne_neg, ?_, ?_⟩
  · rw [hdual_eq, Set.ext_iff]; intro z
    rw [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ← hspan_eq,
      Submodule.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ h.elim (· ▸ ⟨1, one_smul _ _⟩)
        (· ▸ ⟨-1, by simp [coe_neg_sphere]⟩)⟩
    have hnorm : |c| = 1 := by
      have hz := mem_sphere_zero_iff_norm.mp z.2
      rwa [← hc, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp a.2, mul_one] at hz
    rcases abs_eq zero_le_one |>.mp hnorm with rfl | rfl
    · exact Or.inl (Subtype.ext (by simpa using hc.symm))
    · exact Or.inr (Subtype.ext (by simpa [coe_neg_sphere] using hc.symm))
  · have hdes : IsSphericalDesign d 1 ![a, -a] :=
      (isSphericalDesign_one_iff_centerOfMass_eq_zero hd (by omega : 1 ≤ 2) ![a, -a]).mpr
        (by rw [centerOfMass_eq_zero_iff, Fin.sum_univ_two]; simp [coe_neg_sphere])
    have horth : ⟪(ω ⟨0, hN⟩ : Vec d), (a : Vec d)⟫ = 0 :=
      (Submodule.mem_orthogonal L _).mp ha_mem (ω ⟨0, hN⟩) (Submodule.subset_span ⟨⟨0, hN⟩, rfl⟩)
    exact (isMStiff_iff 1 ![a, -a]).mpr ⟨hd, le_rfl, hdes, ⟨ω ⟨0, hN⟩,
      (mem_dualConfig_one_iff_inner_eq_zero hd hdes _).mpr fun i ↦ by
        fin_cases i <;> simp [coe_neg_sphere, horth]⟩⟩

/-! ### 2. Stiff Configurations on `S^1` (`Proposition \ref{S1}`) -/

private def circlePoint (θ : ℝ) : UnitSphere 1 :=
  ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]⟩

private theorem inner_circlePoint (θ₁ θ₂ : ℝ) :
    ⟪(circlePoint θ₁ : Vec 1), (circlePoint θ₂ : Vec 1)⟫ = Real.cos (θ₁ - θ₂) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, circlePoint, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [Real.cos_sub]; ring

private theorem circlePoint_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    circlePoint (θ + k * (2 * Real.pi)) = circlePoint θ :=
  Subtype.ext (PiLp.ext fun i ↦ by
    fin_cases i <;> simp [circlePoint, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi])

private theorem circlePoint_add_two_pi (θ : ℝ) :
    circlePoint (θ + 2 * Real.pi) = circlePoint θ := by
  simpa using circlePoint_add_int_mul_two_pi θ 1

private theorem exists_circlePoint_eq (x : UnitSphere 1) : ∃ θ : ℝ, circlePoint θ = x := by
  let z : ℂ := ⟨(x : Vec 1) 0, (x : Vec 1) 1⟩
  have hnorm : ‖z‖ = 1 := by
    have hx2 : ‖(x : Vec 1)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hx2
    rw [Complex.norm_def, show Complex.normSq z = 1 by
      simpa [z, Complex.normSq_apply, sq, Fin.sum_univ_two] using hx2, Real.sqrt_one]
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hnorm; norm_num at hnorm
  refine ⟨z.arg, Subtype.ext (PiLp.ext fun i ↦ ?_)⟩; fin_cases i
  · have hc := Complex.cos_arg hz0; rwa [hnorm, div_one] at hc
  · have hs := Complex.sin_arg z; rwa [hnorm, div_one] at hs

private theorem eq_circlePoint_add_or_sub_of_inner_eq {θ_z β : ℝ} {x : UnitSphere 1}
    (hx : ⟪(circlePoint θ_z : Vec 1), (x : Vec 1)⟫ = Real.cos β) :
    x = circlePoint (θ_z + β) ∨ x = circlePoint (θ_z - β) := by
  obtain ⟨θ, rfl⟩ := exists_circlePoint_eq x
  rw [inner_circlePoint, Real.cos_eq_cos_iff] at hx
  rcases hx with ⟨k, h | h⟩
  · exact Or.inr (by
      rw [show θ = (θ_z - β) + k * (2 * Real.pi) by linarith, circlePoint_add_int_mul_two_pi])
  · exact Or.inl (by
      rw [show θ = (θ_z + β) + (-k : ℤ) * (2 * Real.pi) by push_cast; linarith,
        circlePoint_add_int_mul_two_pi])

/-- Predicate asserting that `ω : Fin N → UnitSphere 1` is a **regular `n`-gon** on `S^1`
(`n ≥ 1`, `N = n`, injective, equal as a set to `k ↦ (cos(θ₀ + 2πk/n), sin(θ₀ + 2πk/n))`). -/
def IsRegularPolygon (n : ℕ) {N : ℕ} (ω : Fin N → UnitSphere 1) : Prop :=
  N = n ∧ 1 ≤ n ∧ Function.Injective ω ∧ ∃ θ₀ : ℝ,
    Set.range ω = Set.range (fun k : Fin n ↦
      (⟨WithLp.toLp 2 ![Real.cos (θ₀ + 2 * Real.pi * (k : ℝ) / n),
          Real.sin (θ₀ + 2 * Real.pi * (k : ℝ) / n)], by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]⟩ : UnitSphere 1))

/-- Definitional unfolding of `IsRegularPolygon`. -/
theorem isRegularPolygon_def (n : ℕ) {N : ℕ} (ω : Fin N → UnitSphere 1) :
    IsRegularPolygon n ω = (N = n ∧ 1 ≤ n ∧ Function.Injective ω ∧ ∃ θ₀ : ℝ,
      Set.range ω = Set.range (fun k : Fin n ↦
        (⟨WithLp.toLp 2 ![Real.cos (θ₀ + 2 * Real.pi * (k : ℝ) / n),
            Real.sin (θ₀ + 2 * Real.pi * (k : ℝ) / n)],
          by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]⟩ :
          UnitSphere 1))) := by rfl

/-- Equivalence characterization of `IsRegularPolygon`. -/
theorem isRegularPolygon_iff (n : ℕ) {N : ℕ} (ω : Fin N → UnitSphere 1) :
    IsRegularPolygon n ω ↔ N = n ∧ 1 ≤ n ∧ Function.Injective ω ∧ ∃ θ₀ : ℝ,
      Set.range ω = Set.range (fun k : Fin n ↦
        (⟨WithLp.toLp 2 ![Real.cos (θ₀ + 2 * Real.pi * (k : ℝ) / n),
            Real.sin (θ₀ + 2 * Real.pi * (k : ℝ) / n)],
          by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]⟩ :
          UnitSphere 1)) := by rfl

private def regularPolygonConfig (n : ℕ) (θ₀ : ℝ) : Fin n → UnitSphere 1 :=
  fun k ↦ circlePoint (θ₀ + 2 * Real.pi * (k : ℝ) / n)

private theorem regularPolygonConfig_injective {n : ℕ} (hn : 1 ≤ n) (θ₀ : ℝ) :
    Function.Injective (regularPolygonConfig n θ₀) := fun i j hij ↦ by
  have h1 : ⟪(regularPolygonConfig n θ₀ i : Vec 1), (regularPolygonConfig n θ₀ j : Vec 1)⟫ = 1 :=
    hij ▸ (sphere_inner_eq_one_iff _ _).mpr rfl
  rw [regularPolygonConfig, regularPolygonConfig, inner_circlePoint,
    show (θ₀ + 2 * Real.pi * (i : ℝ) / n) - (θ₀ + 2 * Real.pi * (j : ℝ) / n) =
      2 * Real.pi * ((i : ℝ) - (j : ℝ)) / n by ring, Real.cos_eq_one_iff] at h1
  rcases h1 with ⟨m, hm⟩
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hm_real : (i : ℝ) - (j : ℝ) = (m : ℝ) * (n : ℝ) :=
    (div_eq_iff (Nat.cast_ne_zero.mpr (by omega))).mp (mul_left_cancel₀ hpi (by
      linarith [mul_div_assoc (2 * Real.pi) ((i : ℝ) - (j : ℝ)) (n : ℝ)]))
  have hm_int : (i : ℤ) - (j : ℤ) = m * (n : ℤ) :=
    @Int.cast_injective ℝ _ _ _ _ (by push_cast; exact hm_real)
  have : -(n : ℤ) < (i : ℤ) - (j : ℤ) ∧ (i : ℤ) - (j : ℤ) < (n : ℤ) :=
    ⟨by have := i.isLt; have := j.isLt; omega, by have := i.isLt; have := j.isLt; omega⟩
  have hm0 : m = 0 := by nlinarith
  rw [hm0, zero_mul, sub_eq_zero] at hm_int
  exact Fin.ext (Int.ofNat.inj hm_int)

private theorem cos_sum_regular_eq_zero {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (α : ℝ) :
    ∑ i : Fin n, Real.cos (α + (k : ℝ) * (2 * Real.pi * (i : ℝ) / n)) = 0 := by
  have hn0 : n ≠ 0 := by omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * k / n)
  have hζ_ne : ζ ≠ 1 := by
    dsimp only [ζ]; rw [ne_eq, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hn0]
    exact Nat.not_dvd_of_pos_of_lt hk1 hkn
  have hζ_pow : ζ ^ n = 1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]; have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    rw [show (n : ℂ) * (2 * Real.pi * Complex.I * k / n) = (k : ℤ) * (2 * Real.pi * Complex.I) by
      field_simp [hnC]; push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  have hgeom : ∑ i : Fin n, ζ ^ (i : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ ζ ^ i), geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]
  have hre : ∑ i : Fin n, Real.cos (α + (k : ℝ) * (2 * Real.pi * (i : ℝ) / n)) =
      (Complex.exp ((α : ℂ) * Complex.I) * ∑ i : Fin n, ζ ^ (i : ℕ)).re := by
    rw [Finset.mul_sum, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [ζ]; rw [← Complex.exp_nat_mul, ← Complex.exp_add,
      show (α : ℂ) * Complex.I + (i : ℕ) * (2 * Real.pi * Complex.I * k / n) =
        (((α + (k : ℝ) * (2 * Real.pi * (i : ℝ) / n) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  rw [hre, hgeom, mul_zero, Complex.zero_re]

private theorem regularPolygon_isSphericalDesign {n : ℕ} (hn : 2 ≤ n) (θ₀ : ℝ) :
    IsSphericalDesign 1 (n - 1) (regularPolygonConfig n θ₀) := by
  rw [theorem_cd_i_iff_ii le_rfl (by omega : 1 ≤ n)]
  intro k hk; rw [Set.mem_Icc] at hk; rw [mem_indexSet_iff]
  refine ⟨hk.1, Finset.sum_eq_zero fun j _ ↦ ?_⟩
  rw [sphericalGegenbauerPoly_two_dim_eq_chebyshevT ℝ k]
  have hcongr : ∀ i : Fin n, (Polynomial.Chebyshev.T ℝ k).eval
      ⟪(regularPolygonConfig n θ₀ j : Vec 1), (regularPolygonConfig n θ₀ i : Vec 1)⟫ =
      Real.cos (-(k : ℝ) * (2 * Real.pi * (j : ℝ) / n) +
        (k : ℝ) * (2 * Real.pi * (i : ℝ) / n)) := fun i ↦ by
    rw [regularPolygonConfig, regularPolygonConfig, inner_circlePoint,
      show (θ₀ + 2 * Real.pi * (j : ℝ) / n) - (θ₀ + 2 * Real.pi * (i : ℝ) / n) =
        -(2 * Real.pi * (i : ℝ) / n - 2 * Real.pi * (j : ℝ) / n) by ring,
      Real.cos_neg, Polynomial.Chebyshev.T_real_cos]; congr 1; push_cast; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hcongr i]; exact cos_sum_regular_eq_zero hk.1 (by omega) _

/-- Explicit formula for the zeros `κ_j^m` of `P_m^{(1)}` (`\eqref{phi1}`, `main.tex:654`),
ordered strictly increasingly for `j : Fin m`. -/
theorem sphereGegenbauerZero_dim_one {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    sphereGegenbauerZero 1 m j =
      Real.cos ((2 * ((m - 1 - (j : ℕ) : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) := by
  let g : Fin m → ℝ := fun i ↦
    Real.cos ((2 * ((m - 1 - (i : ℕ) : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))
  have hg_mono : StrictMono g := fun a b hab ↦ by
    have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
    have hlt_nat : m - 1 - (b : ℕ) < m - 1 - (a : ℕ) := by
      have := a.isLt; have := b.isLt; have : (a : ℕ) < (b : ℕ) := hab; omega
    have hlt : (2 * ((m - 1 - (b : ℕ) : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ)) <
        (2 * ((m - 1 - (a : ℕ) : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ)) := by gcongr
    have hpi : (2 * ((m - 1 - (a : ℕ) : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ)) ≤ Real.pi := by
      rw [div_le_iff₀ hm_pos]
      have : 2 * ((m - 1 - (a : ℕ) : ℕ) : ℝ) + 1 ≤ 2 * (m : ℝ) := by
        exact_mod_cast show 2 * (m - 1 - (a : ℕ)) + 1 ≤ 2 * m by omega
      nlinarith [Real.pi_pos]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hpi hlt
  have hrange : Set.range (sphereGegenbauerZero 1 m) = Set.range g := by
    have hm2 : (-1 / 2 : ℝ) < (((1 : ℕ) : ℝ) - 1) / 2 := by norm_num
    ext t; change (∃ j : Fin m, sphereGegenbauerZero 1 m j = t) ↔ _
    have hPm : (sphericalGegenbauerPoly ℝ 2 m).eval t = 0 ↔
        ∃ j : Fin m, sphereGegenbauerZero 1 m j = t := by
      have h0 : (sphericalGegenbauerPoly ℝ (1 + 1) m).eval t = 0 ↔
          (ultrasphericalPoly ℝ ((((1 : ℕ) : ℝ) - 1) / 2) m).eval t = 0 := by
        rw [sphericalGegenbauerPoly_eq_C_mul_ultrasphericalPoly le_rfl m,
          Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero]
        exact or_iff_right (inv_ne_zero (eval_one_ultrasphericalPoly_pos hm2 m).ne')
      rw [show (2 : ℕ) = 1 + 1 by rfl, h0, ← IsRoot.def,
        ← mem_roots (ultrasphericalPoly_ne_zero hm2 m),
        mem_roots_ultrasphericalPoly_iff_exists_gegenbauerZero hm2]
      simp only [sphereGegenbauerZero_def]
    rw [← hPm, sphericalGegenbauerPoly_two_dim_eq_chebyshevT, ← IsRoot.def,
      ← mem_roots (Polynomial.Chebyshev.T_ne_zero ℝ m), Polynomial.Chebyshev.roots_T_real,
      Finset.mem_val, Finset.mem_image]
    refine ⟨fun ⟨k, hk, hkt⟩ ↦ ⟨⟨m - 1 - k, by rw [Finset.mem_range] at hk; omega⟩, ?_⟩,
      fun ⟨i, hit⟩ ↦ ⟨m - 1 - (i : ℕ), Finset.mem_range.mpr (by omega), hit⟩⟩
    dsimp only [g]; rw [show m - 1 - (m - 1 - k) = k by rw [Finset.mem_range] at hk; omega, hkt]
  let s : Finset ℝ := Finset.univ.image (sphereGegenbauerZero 1 m)
  have hc : s.card = m := by
    rw [Finset.card_image_of_injective _ (strictMono_sphereGegenbauerZero le_rfl m).injective]
    simp
  have hfs : ∀ x, sphereGegenbauerZero 1 m x ∈ s :=
    fun x ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hgs : ∀ x, g x ∈ s := fun x ↦ by
    obtain ⟨y, hy⟩ := (hrange.symm ▸ (⟨x, rfl⟩ : g x ∈ Set.range g) :
      g x ∈ Set.range (sphereGegenbauerZero 1 m))
    rw [← hy]; exact hfs y
  have hf := Finset.orderEmbOfFin_unique hc hfs (strictMono_sphereGegenbauerZero le_rfl m)
  exact congrFun (hf.trans (Finset.orderEmbOfFin_unique hc hgs hg_mono).symm) j

private theorem regularPolygon_isMStiff_and_dual {m : ℕ} (hm : 1 ≤ m) (θ₀ : ℝ) :
    let ω := regularPolygonConfig (2 * m) θ₀
    let y := circlePoint (θ₀ + Real.pi / (2 * (m : ℝ)))
    IsMStiff m ω ∧ y ∈ dualConfig m ω ∧
      ∀ j : Fin m, (Finset.univ.filter fun k : Fin (2 * m) ↦
        ⟪(y : Vec 1), (ω k : Vec 1)⟫ = sphereGegenbauerZero 1 m j).card = 2 := by
  intro ω y; have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdes := regularPolygon_isSphericalDesign (by omega : 2 ≤ 2 * m) θ₀
  have hdot_k : ∀ k : Fin (2 * m),
      ⟪(y : Vec 1), (ω k : Vec 1)⟫ = Real.cos ((2 * (k : ℝ) - 1) * Real.pi / (2 * (m : ℝ))) :=
    fun k ↦ by
      dsimp only [y, ω, regularPolygonConfig]; rw [inner_circlePoint,
        show (θ₀ + Real.pi / (2 * (m : ℝ))) - (θ₀ + 2 * Real.pi * (k : ℝ) / ((2 * m : ℕ) : ℝ)) =
          -((2 * (k : ℝ) - 1) * Real.pi / (2 * (m : ℝ))) by push_cast; ring, Real.cos_neg]
  let fiber : Fin m → Finset (Fin (2 * m)) := fun j ↦ Finset.univ.filter fun k : Fin (2 * m) ↦
    ⟪(y : Vec 1), (ω k : Vec 1)⟫ = sphereGegenbauerZero 1 m j
  let a₁ : Fin m → Fin (2 * m) := fun j ↦ ⟨m - (j : ℕ), by omega⟩
  let a₂ : Fin m → Fin (2 * m) := fun j ↦
    if hj : (j : ℕ) = m - 1 then ⟨0, by omega⟩ else ⟨m + 1 + (j : ℕ), by have := j.isLt; omega⟩
  have htwo_le : ∀ j : Fin m, 2 ≤ (fiber j).card := fun j ↦ by
    have h1 : a₁ j ∈ fiber j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hdot_k, sphereGegenbauerZero_dim_one hm]; dsimp only [a₁]
      rw [Fin.val_mk, Nat.cast_sub (by omega : (j : ℕ) ≤ m),
        show m - 1 - (j : ℕ) = m - (j : ℕ) - 1 by omega,
        Nat.cast_sub (by omega : 1 ≤ m - (j : ℕ)),
        Nat.cast_sub (by omega : (j : ℕ) ≤ m), Nat.cast_one]; congr 1; ring⟩
    have h2 : a₂ j ∈ fiber j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hdot_k, sphereGegenbauerZero_dim_one hm]; dsimp only [a₂]; split_ifs with hj
      · rw [show m - 1 - (j : ℕ) = 0 by omega, Fin.val_mk, Nat.cast_zero,
          show (2 * (0 : ℝ) - 1) * Real.pi / (2 * (m : ℝ)) = -(Real.pi / (2 * (m : ℝ))) by ring,
          Real.cos_neg]; simp
      · rw [Fin.val_mk, Nat.cast_add, Nat.cast_add, Nat.cast_one,
          Nat.cast_sub (by omega : (j : ℕ) ≤ m - 1),
          Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one,
          show (2 * ((m : ℝ) + 1 + (j : ℝ)) - 1) * Real.pi / (2 * (m : ℝ)) =
            -((2 * ((m : ℝ) - 1 - (j : ℝ)) + 1) * Real.pi / (2 * (m : ℝ))) + 2 * Real.pi by
            field_simp [hm0]; ring, Real.cos_add_two_pi, Real.cos_neg]⟩
    have hne : a₁ j ≠ a₂ j := by
      dsimp only [a₁, a₂]; split_ifs with hj <;> simp only [ne_eq, Fin.ext_iff] <;> omega
    exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card
      (Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩))
  have hdisj : Pairwise fun j₁ j₂ : Fin m ↦ Disjoint (fiber j₁) (fiber j₂) := fun _ _ hne ↦
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (injective_sphereGegenbauerZero le_rfl m
      ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))
  have hsum_le : ∑ j : Fin m, (fiber j).card ≤ 2 * m := by
    rw [← Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ hdisj hne]
    exact (Finset.card_le_univ _).trans (by simp)
  have hcard_eq : ∀ j : Fin m, (fiber j).card = 2 := fun j ↦ by
    by_contra hne
    have : 2 * m < ∑ i : Fin m, (fiber i).card := calc
      2 * m = ∑ _ : Fin m, 2 := by simp [mul_comm]
      _ < ∑ i : Fin m, (fiber i).card := Finset.sum_lt_sum (fun i _ ↦ htwo_le i)
          ⟨j, Finset.mem_univ j, lt_of_le_of_ne (htwo_le j) (Ne.symm hne)⟩
    omega
  have hunion : Finset.univ.biUnion fiber = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦ hdisj hne), Finset.sum_congr rfl fun j _ ↦
      hcard_eq j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Fintype.card_fin]; ring)
  have hy_dual : y ∈ dualConfig m ω := by
    rw [mem_dualConfig_iff]
    refine (Set.encard_le_encard fun t ht ↦ ?_).trans (encard_range_sphereGegenbauerZero_le 1 m)
    rw [mem_dotSet_iff] at ht; rcases ht with ⟨k, rfl⟩
    rcases Finset.mem_biUnion.mp (hunion ▸ Finset.mem_univ k) with ⟨j, _, hkj⟩
    exact ⟨j, (Finset.mem_filter.mp hkj).2.symm⟩
  exact ⟨(isMStiff_iff m ω).mpr ⟨le_rfl, hm, hdes, ⟨y, hy_dual⟩⟩, hy_dual, hcard_eq⟩

/-- Explicit Gauss–Chebyshev quadrature weight `a_0(φ_j) = 1 / m` (`\eqref{phi1}`,
`main.tex:654`). -/
theorem gegenbauerZeroCoeff_dim_one_lagrangeGegenbauer {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    gegenbauerZeroCoeff 1 (lagrangeGegenbauer 1 m j) = (m : ℝ)⁻¹ := by
  obtain ⟨hstiff, hy_dual, hcard⟩ := regularPolygon_isMStiff_and_dual hm 0
  have hmt := (proposition_mtight hstiff hy_dual).2.2.2 j
  rw [hcard j] at hmt
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : gegenbauerZeroCoeff 1 (lagrangeGegenbauer 1 m j) * (2 * (m : ℝ)) = 2 := by
    push_cast at hmt; exact hmt.symm
  field_simp [hm0] at hmul ⊢; linarith

private theorem regularPolygon_range_eq_iUnion {m : ℕ} (hm : 1 ≤ m) (θ_z : ℝ) :
    let β : Fin m → ℝ := fun j ↦ (2 * ((m - 1 - (j : ℕ) : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ))
    Set.range (regularPolygonConfig (2 * m) (θ_z + Real.pi / (2 * (m : ℝ)))) =
      ⋃ j : Fin m, ({circlePoint (θ_z + β j), circlePoint (θ_z - β j)} : Set (UnitSphere 1)) := by
  intro β; have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let θ₀ := θ_z + Real.pi / (2 * (m : ℝ))
  have hplus : ∀ j : Fin m,
      regularPolygonConfig (2 * m) θ₀ ⟨m - 1 - (j : ℕ), by omega⟩ = circlePoint (θ_z + β j) :=
    fun j ↦ by
      dsimp only [regularPolygonConfig, θ₀, β]; congr 1; rw [Nat.cast_mul, Nat.cast_ofNat]; ring
  have hminus : ∀ j : Fin m,
      regularPolygonConfig (2 * m) θ₀ ⟨2 * m - 1 - (m - 1 - (j : ℕ)), by omega⟩ =
        circlePoint (θ_z - β j) := fun j ↦ by
    dsimp only [regularPolygonConfig, θ₀, β]
    rw [show θ₀ + 2 * Real.pi * ((2 * m - 1 - (m - 1 - (j : ℕ)) : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) =
        (θ_z - β j) + 2 * Real.pi by
      rw [Nat.cast_sub (by omega : m - 1 - (j : ℕ) ≤ 2 * m - 1),
        Nat.cast_sub (by omega : 1 ≤ 2 * m), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      dsimp only [θ₀, β]; field_simp [hm0]; ring, circlePoint_add_two_pi]
  ext x; simp only [Set.mem_range, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ hj.elim (· ▸ ⟨_, hplus j⟩) (· ▸ ⟨_, hminus j⟩)⟩
  by_cases hkm : (k : ℕ) < m
  · exact ⟨⟨m - 1 - (k : ℕ), by omega⟩, Or.inl (by
      rw [← hk, ← hplus]; congr 1; ext; simp [show m - 1 - (m - 1 - (k : ℕ)) = (k : ℕ) by omega])⟩
  · exact ⟨⟨(k : ℕ) - m, by omega⟩, Or.inr (by rw [← hk, ← hminus]; congr 1; ext; simp; omega)⟩

/-- **`Proposition \ref{S1}` (`main.tex` lines 645–658)**: for `1 ≤ m` and `1 ≤ N`, an
injective configuration `ω : Fin N → UnitSphere 1` on `S^1` is `m`-stiff iff it is a regular
`2m`-gon. -/
theorem proposition_S1 {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {ω : Fin N → UnitSphere 1}
    (hω_inj : Function.Injective ω) :
    IsMStiff m ω ↔ IsRegularPolygon (2 * m) ω := by
  constructor
  · intro hω
    obtain ⟨z, hz⟩ := hω.dualConfig_nonempty; obtain ⟨θ_z, hz_eq⟩ := exists_circlePoint_eq z
    have hmt := proposition_mtight hω hz
    let β : Fin m → ℝ := fun j ↦
      (2 * ((m - 1 - (j : ℕ) : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ))
    let pairFinset : Fin m → Finset (UnitSphere 1) := fun j ↦
      {circlePoint (θ_z + β j), circlePoint (θ_z - β j)}
    have hpair_ne : ∀ j : Fin m, circlePoint (θ_z + β j) ≠ circlePoint (θ_z - β j) :=
      fun j heq ↦ by
        have h : ⟪(circlePoint (θ_z + β j) : Vec 1), (circlePoint (θ_z - β j) : Vec 1)⟫ = 1 :=
          heq ▸ (sphere_inner_eq_one_iff _ _).mpr rfl
        rw [inner_circlePoint, show (θ_z + β j) - (θ_z - β j) = 2 * β j by ring,
          Real.cos_eq_one_iff] at h
        rcases h with ⟨k, hk⟩; have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
        have : 2 * ((m - 1 - (j : ℕ) : ℕ) : ℝ) + 1 < 2 * (m : ℝ) := by
          exact_mod_cast show 2 * (m - 1 - (j : ℕ)) + 1 < 2 * m by omega
        have hlt' : β j < Real.pi := by
          dsimp only [β]; rw [div_lt_iff₀ hm_pos]; nlinarith [Real.pi_pos]
        have hpos' : 0 < β j := by dsimp only [β]; positivity
        have : (0 : ℤ) < k ∧ k < 1 :=
          ⟨by exact_mod_cast (show (0 : ℝ) < k by nlinarith [Real.pi_pos]),
            by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [Real.pi_pos])⟩
        omega
    let fiber : Fin m → Finset (Fin N) := fun j ↦ Finset.univ.filter fun i : Fin N ↦
      ⟪(z : Vec 1), (ω i : Vec 1)⟫ = sphereGegenbauerZero 1 m j
    have hfiber_sub : ∀ j : Fin m, (fiber j).image ω ⊆ pairFinset j := fun j x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have hinner : ⟪(circlePoint θ_z : Vec 1), (ω i : Vec 1)⟫ = Real.cos (β j) := by
        rw [hz_eq, (Finset.mem_filter.mp hi).2, sphereGegenbauerZero_dim_one hm j]
      rcases eq_circlePoint_add_or_sub_of_inner_eq hinner with hp | hm'
      · rw [hp]; exact Finset.mem_insert_self _ _
      · rw [hm']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hN_eq : ∀ j : Fin m, (fiber j).card * m = N := fun j ↦ by
      have h := hmt.2.2.2 j; rw [gegenbauerZeroCoeff_dim_one_lagrangeGegenbauer hm j] at h
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact_mod_cast (show ((fiber j).card : ℝ) * (m : ℝ) = (N : ℝ) by
        have h' := congrArg (· * (m : ℝ)) h; field_simp [hm0] at h'; exact h')
    have hfiber_two : ∀ j : Fin m, (fiber j).card = 2 := fun j ↦ by
      have hle : (fiber j).card ≤ 2 := by
        rw [← Finset.card_image_of_injective (fiber j) hω_inj]
        exact (Finset.card_le_card (hfiber_sub j)).trans (Finset.card_pair (hpair_ne j)).le
      have hpos : 1 ≤ (fiber j).card := by
        by_contra h0; have := hN_eq j
        rw [show (fiber j).card = 0 by omega, zero_mul] at this; omega
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · have hNm : N = m := by rw [← hN_eq j, show (fiber j).card = 1 by omega, one_mul]
        let y : UnitSphere 1 := ω ⟨0, hN⟩
        have hy_dual : y ∈ dualConfig m ω := by
          rw [mem_dualConfig_iff, show dotSet ω y = Set.range (fun i : Fin N ↦
              ⟪(y : Vec 1), (ω i : Vec 1)⟫) from by
            ext t; simp [mem_dotSet_iff], ← Set.image_univ]
          exact (Set.encard_image_le _ _).trans (by simp [hNm])
        have h1_mem : (1 : ℝ) ∈ dotSet ω y := by
          rw [mem_dotSet_iff]; exact ⟨⟨0, hN⟩, (sphere_inner_eq_one_iff y (ω ⟨0, hN⟩)).mpr rfl⟩
        linarith [((proposition_mtight hω hy_dual).2.2.1 h1_mem).2]
      · exact heq
    have hN2m : N = 2 * m := by have := hN_eq ⟨0, hm⟩; rw [hfiber_two ⟨0, hm⟩] at this; omega
    have hfiber_eq : ∀ j : Fin m, (fiber j).image ω = pairFinset j := fun j ↦
      Finset.eq_of_subset_of_card_le (hfiber_sub j) (by
        rw [Finset.card_image_of_injective _ hω_inj, hfiber_two j, Finset.card_pair (hpair_ne j)])
    refine ⟨hN2m, by omega, hω_inj, θ_z + Real.pi / (2 * (m : ℝ)), ?_⟩
    change Set.range ω =
      Set.range (regularPolygonConfig (2 * m) (θ_z + Real.pi / (2 * (m : ℝ))))
    rw [regularPolygon_range_eq_iUnion hm θ_z]
    ext x; simp only [Set.mem_range, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
    · obtain ⟨j, hj⟩ := hmt.1 ▸ (mem_dotSet_iff ω z _).mpr ⟨i, rfl⟩
      have hmem' := hfiber_sub j (Finset.mem_image_of_mem ω
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj.symm⟩))
      rw [hi, Finset.mem_insert, Finset.mem_singleton] at hmem'; exact ⟨j, hmem'⟩
    · rcases Finset.mem_image.mp (by
        rw [hfiber_eq j, Finset.mem_insert, Finset.mem_singleton]; exact hj) with ⟨i, _, hi⟩
      exact ⟨i, hi⟩
  · rintro ⟨rfl, _, _, θ₀, hrange⟩
    have hreg_inj := regularPolygonConfig_injective (by omega : 1 ≤ 2 * m) θ₀
    have hbij : ∀ i : Fin (2 * m),
        ∃ j : Fin (2 * m), ω j = regularPolygonConfig (2 * m) θ₀ i := fun i ↦ by
      change regularPolygonConfig (2 * m) θ₀ i ∈ Set.range ω
      rw [hrange]; exact ⟨i, Subtype.ext (PiLp.ext fun idx ↦ by
        fin_cases idx <;> simp [regularPolygonConfig, circlePoint])⟩
    choose f hf using hbij
    let e : Fin (2 * m) ≃ Fin (2 * m) := Equiv.ofBijective f
      ((Finite.injective_iff_bijective).mp fun i₁ i₂ heq ↦
        hreg_inj (by rw [← hf i₁, ← hf i₂, heq]))
    obtain ⟨hstiff0, hy0, _⟩ := regularPolygon_isMStiff_and_dual hm θ₀
    have hdes : IsSphericalDesign 1 (2 * m - 1) ω := by
      have h := hstiff0.isSphericalDesign; rw [isSphericalDesign_iff] at h ⊢
      refine ⟨h.1, fun P hP ↦ ?_⟩; rw [h.2 P hP]; congr 1
      have hcomp := Equiv.sum_comp e (fun j ↦ sphereEval P (ω j))
      simp_rw [show ∀ i, ω (e i) = regularPolygonConfig (2 * m) θ₀ i from hf] at hcomp
      exact hcomp
    have hy : circlePoint (θ₀ + Real.pi / (2 * (m : ℝ))) ∈ dualConfig m ω := by
      let y := circlePoint (θ₀ + Real.pi / (2 * (m : ℝ)))
      have hdot : dotSet ω y = dotSet (regularPolygonConfig (2 * m) θ₀) y := by
        ext t; simp only [mem_dotSet_iff]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨e.symm j, by
            rw [← hf (e.symm j), show f (e.symm j) = e (e.symm j) from rfl,
              e.apply_symm_apply, hj]⟩,
          fun ⟨i, hi⟩ ↦ ⟨e i, by rw [show e i = f i from rfl, hf, hi]⟩⟩
      rwa [mem_dualConfig_iff, hdot, ← mem_dualConfig_iff]
    exact (isMStiff_iff m ω).mpr ⟨le_rfl, hm, hdes, ⟨_, hy⟩⟩

/-! ### 3. Antipodality and Triple-Dual Symmetry (`Proposition \ref{symm'}`) -/

private theorem dualConfigSet_antitone (m d : ℕ) {S T : Set (UnitSphere d)} (hST : S ⊆ T) :
    dualConfigSet m T ⊆ dualConfigSet m S := fun z hz ↦ by
  rw [mem_dualConfigSet_iff] at hz ⊢
  refine (Set.encard_le_encard fun t ht ↦ ?_).trans hz
  rw [mem_dotSetOn_iff] at ht ⊢; rcases ht with ⟨y, hy, rfl⟩; exact ⟨y, hST hy, rfl⟩

private theorem range_subset_dualConfigSet_of_isMStiff {d m N : ℕ} {ω : Fin N → UnitSphere d}
    (hω : IsMStiff m ω) : Set.range ω ⊆ dualConfigSet m (dualConfig m ω) := by
  rintro y ⟨i, rfl⟩; rw [mem_dualConfigSet_iff]
  refine (Set.encard_le_encard fun t ht ↦ ?_).trans (encard_range_sphereGegenbauerZero_le d m)
  rw [mem_dotSetOn_iff] at ht; rcases ht with ⟨z, hz, rfl⟩
  rw [real_inner_comm, ← (proposition_mtight hω hz).1, mem_dotSet_iff]; exact ⟨i, rfl⟩

/-- **`Proposition \ref{symm'}` (`main.tex` lines 661–678)**: `D_m(ω)` is antipodal when
nonempty; for `m`-stiff `ω`, `range ω ⊆ D_m(D_m(ω))`; and if `D_m(ω)` is finite and `m`-stiff
(realized by `X`), then `D_m(D_m(X)) = D_m(ω)` and `D_m(D_m(D_m(ω))) = D_m(ω)`. -/
theorem proposition_symm' {d m N : ℕ} (ω : Fin N → UnitSphere d) :
    ((dualConfig m ω).Nonempty → ∀ z ∈ dualConfig m ω, -z ∈ dualConfig m ω) ∧
      (IsMStiff m ω → Set.range ω ⊆ dualConfigSet m (dualConfig m ω)) ∧
      (IsMStiff m ω → ∀ {M : ℕ} (X : Fin M → UnitSphere d),
        Function.Injective X → Set.range X = dualConfig m ω → IsMStiff m X →
          dualConfigSet m (dualConfig m X) = dualConfig m ω ∧
            dualConfigSet m (dualConfigSet m (dualConfig m ω)) = dualConfig m ω) := by
  refine ⟨fun _ z hz ↦ (neg_mem_dualConfig_iff m ω z).mpr hz,
    range_subset_dualConfigSet_of_isMStiff, fun hω M X _ hXrange hXstiff ↦ ?_⟩
  have hsub1 : Set.range ω ⊆ dualConfigSet m (Set.range X) := by
    rw [hXrange]; exact range_subset_dualConfigSet_of_isMStiff hω
  have heq1 : dualConfigSet m (dualConfig m X) = dualConfig m ω := by
    rw [dualConfig_eq_dualConfigSet, dualConfig_eq_dualConfigSet]
    exact Set.Subset.antisymm (dualConfigSet_antitone m d hsub1)
      (by rw [← dualConfig_eq_dualConfigSet (ω := ω), ← hXrange,
            ← dualConfig_eq_dualConfigSet (ω := X)]
          exact range_subset_dualConfigSet_of_isMStiff hXstiff)
  refine ⟨heq1, ?_⟩; conv_lhs => rw [← hXrange, ← dualConfig_eq_dualConfigSet]; exact heq1

/-! ### 4. Cardinality Bound and General Position of Duals (`Proposition \ref{gp}`) -/

/-- A subset `S ⊆ S^d` is **in general position** (`main.tex` line 680) if it is not contained
in any affine hyperplane `{x | ⟪x, v⟫ = α}` (`v ≠ 0`). -/
def InGeneralPosition {d : ℕ} (S : Set (UnitSphere d)) : Prop :=
  ¬ ∃ (v : EuclideanSpace ℝ (Fin (d + 1))) (α : ℝ),
    v ≠ 0 ∧ ∀ x ∈ S, ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), v⟫ = α

/-- Definitional unfolding of `InGeneralPosition`. -/
theorem inGeneralPosition_def {d : ℕ} (S : Set (UnitSphere d)) :
    InGeneralPosition S = (¬ ∃ (v : EuclideanSpace ℝ (Fin (d + 1))) (α : ℝ),
      v ≠ 0 ∧ ∀ x ∈ S, ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), v⟫ = α) := by rfl

/-- Equivalence characterization of `InGeneralPosition`. -/
theorem inGeneralPosition_iff {d : ℕ} (S : Set (UnitSphere d)) :
    InGeneralPosition S ↔ ¬ ∃ (v : EuclideanSpace ℝ (Fin (d + 1))) (α : ℝ),
      v ≠ 0 ∧ ∀ x ∈ S, ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), v⟫ = α := by rfl

/-- Every spherical `2`-design on `S^d` is in general position (`main.tex` line 696). -/
theorem inGeneralPosition_of_isSphericalDesign_two {d N : ℕ} {ω : Fin N → UnitSphere d}
    (hω : IsSphericalDesign d 2 ω) : InGeneralPosition (Set.range ω) := by
  rw [inGeneralPosition_iff]; rintro ⟨v, α, hv0, hmem⟩
  let L : MvPolynomial (Fin (d + 1)) ℝ :=
    ∑ j : Fin (d + 1), MvPolynomial.C (v j) * MvPolynomial.X j
  let P : MvPolynomial (Fin (d + 1)) ℝ := (L - MvPolynomial.C α) ^ 2
  have hL_deg : L.totalDegree ≤ 1 := (MvPolynomial.totalDegree_finsetSum _ _).trans <|
    Finset.sup_le fun j _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X j).le)
  have hP_deg : P.totalDegree ≤ 2 := (MvPolynomial.totalDegree_pow _ 2).trans <| by
    have := (MvPolynomial.totalDegree_sub L (MvPolynomial.C α)).trans (max_le hL_deg (by simp))
    omega
  have heval : ∀ x : UnitSphere d, sphereEval P x = (⟪(x : Vec d), v⟫ - α) ^ 2 := fun x ↦ by
    rw [sphereEval_apply]; dsimp only [P, L]
    simp only [map_pow, map_sub, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  have hdes := ((isSphericalDesign_iff d 2 ω).mp hω).2 P hP_deg
  rw [Finset.sum_eq_zero fun i _ ↦ by
    rw [heval (ω i), hmem (ω i) ⟨i, rfl⟩, sub_self, sq_eq_zero_iff], mul_zero] at hdes
  have hcont : Continuous (fun x : UnitSphere d ↦ (⟪(x : Vec d), v⟫ - α) ^ 2) :=
    ((continuous_subtype_val.inner continuous_const).sub continuous_const).pow 2
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
    (by simpa only [heval] using hdes)
  have hall := fun x ↦ sq_eq_zero_iff.mp (eq_zero_of_continuous_ae_eq_zero hcont hae x)
  let u := normalizeVec v hv0
  have h1 := sub_eq_zero.mp (hall u); have h2 := sub_eq_zero.mp (hall (-u))
  rw [coe_neg_sphere, inner_neg_left, h1] at h2; have hα : α = 0 := by linarith
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  dsimp only [u] at h1
  rw [hα, normalizeVec, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq,
    ← mul_assoc, inv_mul_cancel₀ hvn, one_mul] at h1
  exact hvn h1

/-- **`Proposition \ref{gp}` (`main.tex` lines 686–703)**: for `2 ≤ m` and `ω` an `m`-stiff
configuration on `S^d`, `|D_m(ω)| ≤ m^(d+1)` (so `D_m(ω)` is finite). Moreover, if `D_m(ω)` is
not in general position, then any injective enumeration of `D_m(ω)` is `1`-stiff and hence not
`m`-stiff. -/
theorem proposition_gp {d m N : ℕ} (hm : 2 ≤ m) {ω : Fin N → UnitSphere d}
    (hω : IsMStiff m ω) :
    (dualConfig m ω).encard ≤ (m : ℕ∞) ^ (d + 1) ∧ (dualConfig m ω).Finite ∧
      (¬ InGeneralPosition (dualConfig m ω) → ∀ (M : ℕ) (X : Fin M → UnitSphere d),
        Function.Injective X → Set.range X = dualConfig m ω →
          IsMStiff 1 X ∧ ¬ IsMStiff m X) := by
  have hd : 1 ≤ d := hω.one_le_dim
  have hgp := inGeneralPosition_of_isSphericalDesign_two
    (hω.isSphericalDesign.mono (by omega : 2 ≤ 2 * m - 1))
  let S₀ : Set (Vec d) := Set.range fun i : Fin N ↦ (ω i : Vec d)
  have hspan_top : Submodule.span ℝ S₀ = ⊤ := by
    by_contra hne
    have hle := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
    rw [finrank_top, finrank_euclideanSpace_fin] at hle
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ S₀)
    rw [finrank_euclideanSpace_fin] at hsum
    obtain ⟨v, hv⟩ := exists_unitSphere_mem_of_finrank_pos (by omega :
      0 < Module.finrank ℝ (Submodule.span ℝ S₀)ᗮ)
    refine hgp ⟨v, 0, unitSphere_coe_ne_zero v, fun x ⟨i, hi⟩ ↦ ?_⟩
    rw [← hi]; exact (Submodule.mem_orthogonal _ _).mp hv (ω i) (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ S₀
  rw [hspan_top] at hb_span
  have : Finite b := hb_li.finite; have : Fintype b := Fintype.ofFinite b
  have hcard_b : Fintype.card b = d + 1 := by
    have hfr := (Module.finrank_eq_nat_card_basis
      (Module.Basis.mk hb_li (by simpa [Subtype.range_coe_subtype] using hb_span.ge))).symm
    rwa [finrank_euclideanSpace_fin, Nat.card_eq_fintype_card] at hfr
  have hmem_z : ∀ (z : dualConfig m ω) (k : b),
      ⟪(z.1 : Vec d), k.1⟫ ∈ Set.range (sphereGegenbauerZero d m) := fun z k ↦ by
    obtain ⟨i, hi⟩ := hb_sub k.2
    rw [← hi, ← (proposition_mtight hω z.2).1, mem_dotSet_iff]; exact ⟨i, rfl⟩
  let Φ : dualConfig m ω → (b → Fin m) := fun z k ↦ Classical.choose (hmem_z z k)
  have hΦ_inj : Function.Injective Φ := fun z₁ z₂ hΦeq ↦ by
    apply Subtype.ext; apply Subtype.ext
    have hΦ_spec : ∀ z k, sphereGegenbauerZero d m (Φ z k) = ⟪(z.1 : Vec d), k.1⟫ :=
      fun z k ↦ Classical.choose_spec (hmem_z z k)
    have hle : Submodule.span ℝ b ≤ (ℝ ∙ ((z₁.1 : Vec d) - (z₂.1 : Vec d)))ᗮ :=
      Submodule.span_le.mpr fun v hv ↦ Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (by rw [inner_sub_left, ← hΦ_spec z₁ ⟨v, hv⟩, ← hΦ_spec z₂ ⟨v, hv⟩, hΦeq, sub_self])
    rw [hb_span] at hle
    have hself := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (@hle ((z₁.1 : Vec d) - (z₂.1 : Vec d)) Submodule.mem_top)
    rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hself
  have hfin : (dualConfig m ω).Finite :=
    let _ : Finite (dualConfig m ω) := Finite.of_injective Φ hΦ_inj; Set.toFinite _
  have hencard : (dualConfig m ω).encard ≤ (m : ℕ∞) ^ (d + 1) := by
    have := hfin.fintype
    rw [← hfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard,
      show (m : ℕ∞) ^ (d + 1) = ((m ^ (d + 1) : ℕ) : ℕ∞) by push_cast; rfl]
    exact Nat.cast_le.mpr ((by simp : hfin.toFinset.card = Fintype.card (dualConfig m ω)).trans_le
      ((Fintype.card_le_of_injective Φ hΦ_inj).trans_eq (by simp [hcard_b])))
  refine ⟨hencard, hfin, fun hnotgp M X hX_inj hX_range ↦ ?_⟩
  obtain ⟨z₀, hz₀⟩ := hω.dualConfig_nonempty
  have hM1 : 1 ≤ M := let ⟨i₀, _⟩ := hX_range.symm ▸ hz₀; Nat.succ_le_of_lt i₀.pos
  rw [inGeneralPosition_iff, not_not] at hnotgp; rcases hnotgp with ⟨v, α, hv0, hv_mem⟩
  have hα0 : α = 0 := by
    have := hv_mem z₀ hz₀; have h2 := hv_mem (-z₀) ((neg_mem_dualConfig_iff m ω z₀).mpr hz₀)
    rw [coe_neg_sphere, inner_neg_left] at h2; linarith
  have hL_dim : Module.finrank ℝ (ℝ ∙ v)ᗮ = d := by
    have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    rw [finrank_euclideanSpace_fin, finrank_span_singleton hv0] at this; omega
  have hX_antip : ∀ i : Fin M, ∃ j : Fin M, X j = -X i := fun i ↦ by
    change -X i ∈ Set.range X; rw [hX_range]
    exact (neg_mem_dualConfig_iff m ω (X i)).mpr (hX_range ▸ ⟨i, rfl⟩)
  choose σ hσ using hX_antip
  let eσ : Fin M ≃ Fin M := ⟨σ, σ,
    fun i ↦ hX_inj (by rw [hσ, hσ, neg_neg]), fun i ↦ hX_inj (by rw [hσ, hσ, neg_neg])⟩
  have hsum_eq : ∑ i : Fin M, (X i : Vec d) = 0 := by
    have h1 := Equiv.sum_comp eσ (fun i ↦ (X i : Vec d))
    have h2 : ∑ i : Fin M, (X (eσ i) : Vec d) = -(∑ i : Fin M, (X i : Vec d)) := by
      simp only [eσ, Equiv.coe_fn_mk, hσ, coe_neg_sphere, Finset.sum_neg_distrib]
    exact (smul_eq_zero.mp (by rw [two_smul]; nth_rw 1 [← h1, h2]; exact neg_add_cancel _ :
      (2 : ℝ) • ∑ i : Fin M, (X i : Vec d) = 0)).resolve_left two_ne_zero
  refine ⟨(proposition_1stiff hd hM1 X).mpr
    ⟨(centerOfMass_eq_zero_iff X).mpr hsum_eq, (ℝ ∙ v)ᗮ, hL_dim, fun i ↦ by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
        hv_mem (X i) (hX_range ▸ ⟨i, rfl⟩), hα0]⟩, fun hXm ↦ ?_⟩
  have hXgp := inGeneralPosition_of_isSphericalDesign_two
    (hXm.isSphericalDesign.mono (by omega : 2 ≤ 2 * m - 1))
  rw [hX_range] at hXgp; exact hXgp ⟨v, α, hv0, hv_mem⟩

/-! ### 5. Additive Semigroup Property (`Proposition \ref{semigroup}`) -/

private theorem isSphericalDesign_linearIsometryEquiv {d n N : ℕ} (hd : 1 ≤ d)
    (hN : 1 ≤ N) (U : Vec d ≃ₗᵢ[ℝ] Vec d) {ω : Fin N → UnitSphere d}
    (hω : IsSphericalDesign d n ω) :
    IsSphericalDesign d n (fun i ↦ U.unitSphereEquiv (ω i)) := by
  rw [theorem_cd_i_iff_ii hd hN] at hω ⊢
  intro k hk; have hmem := hω k hk; rw [mem_indexSet_iff] at hmem ⊢; refine ⟨hmem.1, ?_⟩
  convert hmem.2 using 2 with i _ j _
  simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply, U.inner_map_map]

private theorem isSphericalDesign_append {d n N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁)
    {ω₁ : Fin N₁ → UnitSphere d} {ω₂ : Fin N₂ → UnitSphere d}
    (h₁ : IsSphericalDesign d n ω₁) (h₂ : IsSphericalDesign d n ω₂) :
    IsSphericalDesign d n (Fin.append ω₁ ω₂) := by
  rw [isSphericalDesign_iff] at h₁ h₂ ⊢; refine ⟨by omega, fun P hP ↦ ?_⟩
  have hN₁0 : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN₂0 : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := h₂.1; omega)
  have hN12 : ((N₁ + N₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set I : ℝ := ∫ y, sphereEval P y ∂(sphereProbMeasure d)
  rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]
  rw [show ∑ i, sphereEval P (ω₁ i) = (N₁ : ℝ) * I from by
      dsimp only [I]; rw [h₁.2 P hP, ← mul_assoc, mul_inv_cancel₀ hN₁0, one_mul],
    show ∑ j, sphereEval P (ω₂ j) = (N₂ : ℝ) * I from by
      dsimp only [I]; rw [h₂.2 P hP, ← mul_assoc, mul_inv_cancel₀ hN₂0, one_mul],
    ← add_mul, ← Nat.cast_add, ← mul_assoc, inv_mul_cancel₀ hN12, one_mul]

/-- **`Proposition \ref{semigroup}` (`main.tex` lines 708–727)**: for `1 ≤ m` and `2 ≤ d`, if
there exist injective `m`-stiff configurations on `S^d` of cardinalities `N₁` and `N₂`, then
there exists an injective `m`-stiff configuration on `S^d` of cardinality `N₁ + N₂`. -/
theorem proposition_semigroup {m d N₁ N₂ : ℕ} (hd : 2 ≤ d)
    {ω₁ : Fin N₁ → UnitSphere d} (h₁_inj : Function.Injective ω₁) (h₁ : IsMStiff m ω₁)
    {ω₂ : Fin N₂ → UnitSphere d} (h₂_inj : Function.Injective ω₂) (h₂ : IsMStiff m ω₂) :
    ∃ ω : Fin (N₁ + N₂) → UnitSphere d, Function.Injective ω ∧ IsMStiff m ω := by
  have hm : 1 ≤ m := h₁.one_le_order; have hd1 : 1 ≤ d := h₁.one_le_dim
  have hN₁ : 1 ≤ N₁ := h₁.one_le_card; have hN₂ : 1 ≤ N₂ := h₂.one_le_card
  obtain ⟨z₁, hz₁⟩ := h₁.dualConfig_nonempty; obtain ⟨z₂, hz₂⟩ := h₂.dualConfig_nonempty
  let U := (ℝ ∙ ((z₁ : Vec d) - (z₂ : Vec d)))ᗮ.reflection
  have hUz₁ : U (z₁ : Vec d) = (z₂ : Vec d) := Submodule.reflection_sub
    (by rw [mem_sphere_zero_iff_norm.mp z₁.2, mem_sphere_zero_iff_norm.mp z₂.2])
  let ω₁' : Fin N₁ → UnitSphere d := fun i ↦ U.unitSphereEquiv (ω₁ i)
  have h₁'_inj : Function.Injective ω₁' := U.unitSphereEquiv.injective.comp h₁_inj
  have h₁'_z₂ : ∀ i : Fin N₁,
      ⟪(z₂ : Vec d), (ω₁' i : Vec d)⟫ = ⟪(z₁ : Vec d), (ω₁ i : Vec d)⟫ := fun i ↦ by
    dsimp only [ω₁']; rw [← hUz₁, U.coe_unitSphereEquiv_apply]; exact U.inner_map_map _ _
  let Z₂ : Submodule ℝ (Vec d) := (ℝ ∙ (z₂ : Vec d))ᗮ
  have hZ₂_dim : Module.finrank ℝ Z₂ = d := finrank_orthogonal_singleton_unitSphere z₂
  let ι := (Fin N₂ × Fin N₁) ⊕ Fin N₂
  let bad : ι → Submodule ℝ Z₂ := fun idx ↦ match idx with
    | Sum.inl (j, i) => (ℝ ∙ ((ω₂ j : Vec d) - (ω₁' i : Vec d))).comap Z₂.subtype
    | Sum.inr j => (ℝ ∙ (ω₂ j : Vec d))ᗮ.comap Z₂.subtype
  have hbad_ne_top : ∀ idx : ι, bad idx ≠ ⊤ := fun idx htop ↦ by
    rcases idx with ⟨j, i⟩ | j
    · let w : Vec d := (ω₂ j : Vec d) - (ω₁' i : Vec d)
      have hfin_le : Module.finrank ℝ (bad (Sum.inl (j, i))) ≤ 1 :=
        (Submodule.finrank_map_subtype_eq Z₂ _).symm.trans_le
          ((Submodule.finrank_mono (Submodule.map_comap_le Z₂.subtype (ℝ ∙ w))).trans
            ((finrank_span_le_ncard _ (Set.finite_singleton w)).trans_eq (Set.ncard_singleton w)))
      rw [htop, finrank_top, hZ₂_dim] at hfin_le; omega
    · have hle : Z₂ ≤ (ℝ ∙ (ω₂ j : Vec d))ᗮ := fun v hv ↦ by
        have hv' : (⟨v, hv⟩ : Z₂) ∈ (⊤ : Submodule ℝ Z₂) := trivial; rwa [← htop] at hv'
      have horth := Submodule.orthogonal_le hle
      rw [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at horth
      rcases Submodule.mem_span_singleton.mp (horth (Submodule.mem_span_singleton_self _)) with
        ⟨c, hc⟩
      have hnc : |c| = 1 := by
        have hw := mem_sphere_zero_iff_norm.mp (ω₂ j).2
        rwa [← hc, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp z₂.2, mul_one] at hw
      have hinner_abs : |⟪(z₂ : Vec d), (ω₂ j : Vec d)⟫| = 1 := by
        rw [← hc, inner_smul_right, real_inner_self_eq_norm_sq,
          mem_sphere_zero_iff_norm.mp z₂.2, one_pow, mul_one, hnc]
      have hIoo := (proposition_mtight h₂ hz₂).2.2.1 (by rw [mem_dotSet_iff]; exact ⟨j, rfl⟩)
      rcases abs_eq zero_le_one |>.mp hinner_abs with h | h <;> linarith [hIoo.1, hIoo.2]
  obtain ⟨⟨a₀, ha₀_mem⟩, ha₀_avoid⟩ :=
    Submodule.exists_forall_notMem_of_forall_ne_top bad hbad_ne_top
  have ha₀_ne0 : a₀ ≠ 0 := fun h0 ↦ ha₀_avoid (Sum.inr ⟨0, hN₂⟩)
    (by change a₀ ∈ (ℝ ∙ _)ᗮ; rw [h0]; exact Submodule.zero_mem _)
  let V := (ℝ ∙ a₀)ᗮ.reflection
  have hVz₂ : V (z₂ : Vec d) = (z₂ : Vec d) := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mp ha₀_mem))
  let ω₁'' : Fin N₁ → UnitSphere d := fun i ↦ V.unitSphereEquiv (ω₁' i)
  have hdisjoint : ∀ i : Fin N₁, ∀ j : Fin N₂, ω₁'' i ≠ ω₂ j := fun i j heq ↦ by
    let t : ℝ := 2 * ⟪a₀, (ω₁' i : Vec d)⟫ / ‖a₀‖ ^ 2
    have hv_eq : V (ω₁' i : Vec d) = (ω₂ j : Vec d) := by
      simpa only [ω₁'', LinearIsometryEquiv.coe_unitSphereEquiv_apply]
        using congrArg Subtype.val heq
    have hV_formula : V (ω₁' i : Vec d) = (ω₁' i : Vec d) - t • a₀ := by
      dsimp only [V, t]
      simp only [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
        RCLike.ofReal_real_eq_id, id_eq, neg_sub, two_smul, ← add_smul, ← two_mul, mul_div_assoc]
    have hdiff_eq : (ω₂ j : Vec d) - (ω₁' i : Vec d) = (-t) • a₀ := by
      rw [← hv_eq, hV_formula]; simp [neg_smul]
    have ht0 : -t ≠ 0 := fun h0 ↦ by
      have ha_in : ⟪a₀, (ω₁' i : Vec d)⟫ = 0 := by
        dsimp only [t] at h0
        exact (mul_eq_zero.mp ((div_eq_zero_iff.mp (neg_eq_zero.mp h0)).resolve_right
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha₀_ne0)))).resolve_left two_ne_zero
      rw [h0, zero_smul, sub_eq_zero] at hdiff_eq
      exact ha₀_avoid (Sum.inr j) (by
        change a₀ ∈ (ℝ ∙ (ω₂ j : Vec d))ᗮ
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, hdiff_eq, ha_in])
    refine ha₀_avoid (Sum.inl (j, i)) ?_; change a₀ ∈ ℝ ∙ _
    exact Submodule.mem_span_singleton.mpr
      ⟨(-t)⁻¹, by rw [hdiff_eq, smul_smul, inv_mul_cancel₀ ht0, one_smul]⟩
  let ω : Fin (N₁ + N₂) → UnitSphere d := Fin.append ω₁'' ω₂
  have hω_inj : Function.Injective ω := fun a₁ a₂ ha_eq ↦ Fin.addCases
    (fun i₁ ↦ Fin.addCases (fun i₂ h ↦ congrArg (Fin.castAdd N₂)
        (h₁'_inj (V.unitSphereEquiv.injective (by simpa [ω, ω₁''] using h))))
      (fun j₂ h ↦ absurd (by simpa [ω] using h) (hdisjoint i₁ j₂)) a₂)
    (fun j₁ ↦ Fin.addCases (fun i₂ h ↦ absurd (by simpa [ω] using h.symm) (hdisjoint i₂ j₁))
      (fun j₂ h ↦ congrArg (Fin.natAdd N₁) (h₂_inj (by simpa [ω] using h))) a₂) a₁ ha_eq
  have hω_des := isSphericalDesign_append hN₁
    (isSphericalDesign_linearIsometryEquiv hd1 hN₁ V
      (isSphericalDesign_linearIsometryEquiv hd1 hN₁ U
        h₁.isSphericalDesign)) h₂.isSphericalDesign
  refine ⟨ω, hω_inj, (isMStiff_iff m ω).mpr ⟨hd1, hm, hω_des, ⟨z₂, ?_⟩⟩⟩
  rw [mem_dualConfig_iff]
  refine (Set.encard_le_encard fun t ht ↦ ?_).trans (encard_range_sphereGegenbauerZero_le d m)
  rw [mem_dotSet_iff] at ht; rcases ht with ⟨k, rfl⟩
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · have hdot : ⟪(z₂ : Vec d), (ω (Fin.castAdd N₂ i) : Vec d)⟫ =
        ⟪(z₁ : Vec d), (ω₁ i : Vec d)⟫ := by
      simp only [ω, Fin.append_left, ω₁'', LinearIsometryEquiv.coe_unitSphereEquiv_apply]
      rw [← hVz₂, V.inner_map_map, h₁'_z₂]
    rw [hdot, ← (proposition_mtight h₁ hz₁).1, mem_dotSet_iff]; exact ⟨i, rfl⟩
  · simp only [ω, Fin.append_right]
    rw [← (proposition_mtight h₂ hz₂).1, mem_dotSet_iff]; exact ⟨j, rfl⟩

end Papers.arxiv_2301_06623

end
