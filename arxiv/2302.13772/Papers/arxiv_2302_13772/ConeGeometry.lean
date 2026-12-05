module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Oberguggenberger,
   "Solutions to semilinear wave equations of very low regularity", arXiv:2302.13772,
   https://arxiv.org/abs/2302.13772, DOI: https://doi.org/10.1016/j.jde.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2302_13772.SobolevCone

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Acute Cone Geometry and Weight Inequalities on the Positive Orthant

This module formalizes the geometric reduction and Japanese-bracket weight inequalities from
Section 5 (Proof of Proposition `\ref{prop:product}`) of Heiko Gimperlein and Michael
Oberguggenberger, *"Solutions to semilinear wave equations of very low regularity"*
(`arXiv:2302.13772`):

* `positiveOrthantCone`: the positive coordinate cone `{ξ ∈ ℝ^n | ∀ i, 0 ≤ ξ i}`.
* `orthant_weight_bound_a`, `orthant_weight_bound_b`, `orthant_weight_bound_gt_half_dim`:
  Japanese-bracket weight bounds on the positive orthant for Proposition `\ref{prop:product}`(a),
  Proposition `\ref{prop:product}`(b), and the supercritical regime `s > n / 2`.
* `exists_measurePreserving_linearEquiv_cone_subset_orthant`: Hahn–Banach separation + orthogonal
  rotation + unit-determinant shear mapping any closed, acute, convex cone `Γ : ProperCone ℝ E`
  into `positiveOrthantCone (Module.finrank ℝ E)` while preserving Lebesgue measure and comparing
  Japanese brackets up to positive constants.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped RealInnerProductSpace

namespace Papers.arxiv_2302_13772

/-- The positive coordinate cone `Γ₊ = {ξ ∈ EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ ξ i}`. -/
def positiveOrthantCone (n : ℕ) : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {ξ | ∀ i : Fin n, 0 ≤ ξ i}
  add_mem' hx hy i := add_nonneg (hx i) (hy i)
  zero_mem' _ := le_rfl
  smul_mem' hc _ hx i := mul_nonneg hc.2 (hx i)
  isClosed' := by
    have heq : {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 ≤ ξ i} =
        ⋂ i : Fin n, {ξ : EuclideanSpace ℝ (Fin n) | 0 ≤ ξ i} := by ext; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)

@[simp]
theorem mem_positiveOrthantCone_iff {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ positiveOrthantCone n ↔ ∀ i : Fin n, 0 ≤ ξ i := Iff.rfl

theorem norm_le_norm_add_of_mem_positiveOrthantCone {n : ℕ}
    {ξ η : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ positiveOrthantCone n) (hη : η ∈ positiveOrthantCone n) :
    ‖ξ‖ ≤ ‖ξ + η‖ := by
  rw [← sq_le_sq₀ (norm_nonneg ξ) (norm_nonneg (ξ + η)),
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [PiLp.add_apply, Real.norm_of_nonneg (hξ i), Real.norm_of_nonneg (add_nonneg (hξ i) (hη i))]
  exact (sq_le_sq₀ (hξ i) (by linarith [hξ i, hη i])).mpr (by linarith [hξ i, hη i])

/-- **Orthant weight inequality for Proposition `\ref{prop:product}`(a).** -/
theorem orthant_weight_bound_a {n : ℕ} {s₁ s₂ σ : ℝ}
    (hs₁ : s₁ ≤ 0) (hs₂ : s₂ ≤ (n : ℝ) / 2) (hσ : σ < -((n : ℝ) / 2) + s₁ + s₂)
    {ξ η : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ positiveOrthantCone n) (hη : η ∈ positiveOrthantCone n) :
    japaneseBracket (ξ + η) ^ σ ≤
      japaneseBracket ξ ^ s₁ * japaneseBracket η ^ s₂ * japaneseBracket η ^ (σ - s₁ - s₂) := by
  have hσs₁ : σ - s₁ ≤ 0 := by linarith
  have h1 : japaneseBracket (ξ + η) ^ s₁ ≤ japaneseBracket ξ ^ s₁ :=
    japaneseBracket_rpow_anti_of_norm_le hs₁
      (norm_le_norm_add_of_mem_positiveOrthantCone hξ hη)
  have h2 : japaneseBracket (ξ + η) ^ (σ - s₁) ≤ japaneseBracket η ^ (σ - s₁) :=
    japaneseBracket_rpow_anti_of_norm_le hσs₁
      (add_comm η ξ ▸ norm_le_norm_add_of_mem_positiveOrthantCone hη hξ)
  calc
    japaneseBracket (ξ + η) ^ σ
        = japaneseBracket (ξ + η) ^ s₁ * japaneseBracket (ξ + η) ^ (σ - s₁) := by
          rw [← Real.rpow_add (japaneseBracket_pos _)]
          congr 1; ring
    _ ≤ japaneseBracket ξ ^ s₁ * japaneseBracket η ^ (σ - s₁) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg (japaneseBracket_pos _).le _)
            (Real.rpow_nonneg (japaneseBracket_pos _).le _)
    _ = japaneseBracket ξ ^ s₁ * (japaneseBracket η ^ s₂ * japaneseBracket η ^ (σ - s₁ - s₂)) := by
          congr 1
          rw [← Real.rpow_add (japaneseBracket_pos _)]
          congr 1; ring
    _ = japaneseBracket ξ ^ s₁ * japaneseBracket η ^ s₂ * japaneseBracket η ^ (σ - s₁ - s₂) := by
          ring

/-- **Orthant weight inequality for Proposition `\ref{prop:product}`(b).** -/
theorem orthant_weight_bound_b {n : ℕ} {s₁ s₂ σ : ℝ}
    (hs₁ : 0 ≤ s₁) (hσs₁ : σ ≤ s₁)
    {ξ η : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ positiveOrthantCone n) (hη : η ∈ positiveOrthantCone n) :
    japaneseBracket (ξ + η) ^ σ ≤
      (2 : ℝ) ^ s₁ * japaneseBracket ξ ^ s₁ * japaneseBracket η ^ s₂ *
        japaneseBracket η ^ (σ - s₂) := by
  have hξ_pos := japaneseBracket_pos ξ
  have hη_pos := japaneseBracket_pos η
  have h1 : japaneseBracket (ξ + η) ^ s₁ ≤
      (2 : ℝ) ^ s₁ * japaneseBracket ξ ^ s₁ * japaneseBracket η ^ s₁ := by
    have hmul0 := japaneseBracket_add_le_two_mul ξ η
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hmul : japaneseBracket (ξ + η) ≤ 2 * japaneseBracket ξ * japaneseBracket η :=
      hmul0.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsqrt2 hξ_pos.le) hη_pos.le)
    have hrpow : japaneseBracket (ξ + η) ^ s₁ ≤
        (2 * japaneseBracket ξ * japaneseBracket η) ^ s₁ :=
      Real.rpow_le_rpow (japaneseBracket_pos _).le hmul hs₁
    rw [Real.mul_rpow (mul_nonneg zero_le_two hξ_pos.le) hη_pos.le,
      Real.mul_rpow zero_le_two hξ_pos.le] at hrpow
    exact hrpow
  have h2 : japaneseBracket (ξ + η) ^ (σ - s₁) ≤ japaneseBracket η ^ (σ - s₁) :=
    japaneseBracket_rpow_anti_of_norm_le (sub_nonpos.mpr hσs₁)
      (add_comm η ξ ▸ norm_le_norm_add_of_mem_positiveOrthantCone hη hξ)
  calc
    japaneseBracket (ξ + η) ^ σ
        = japaneseBracket (ξ + η) ^ s₁ * japaneseBracket (ξ + η) ^ (σ - s₁) := by
          rw [← Real.rpow_add (japaneseBracket_pos _)]
          congr 1; ring
    _ ≤ ((2 : ℝ) ^ s₁ * japaneseBracket ξ ^ s₁ * japaneseBracket η ^ s₁) *
          japaneseBracket η ^ (σ - s₁) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg (japaneseBracket_pos _).le _) (by positivity)
    _ = (2 : ℝ) ^ s₁ * japaneseBracket ξ ^ s₁ *
          (japaneseBracket η ^ s₁ * japaneseBracket η ^ (σ - s₁)) := by ring
    _ = (2 : ℝ) ^ s₁ * japaneseBracket ξ ^ s₁ *
          (japaneseBracket η ^ s₂ * japaneseBracket η ^ (σ - s₂)) := by
          congr 1
          rw [← Real.rpow_add (japaneseBracket_pos _), ← Real.rpow_add (japaneseBracket_pos _)]
          congr 1; ring
    _ = (2 : ℝ) ^ s₁ * japaneseBracket ξ ^ s₁ * japaneseBracket η ^ s₂ *
          japaneseBracket η ^ (σ - s₂) := by ring

/-- **Orthant weight inequality for `s > n / 2`.** -/
theorem orthant_weight_bound_gt_half_dim {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    japaneseBracket (ξ + η) ^ s ≤
      (3 : ℝ) ^ s * (japaneseBracket ξ ^ s + japaneseBracket η ^ s) := by
  have hξ_pos := japaneseBracket_pos ξ
  have hη_pos := japaneseBracket_pos η
  set M := max (japaneseBracket ξ) (japaneseBracket η)
  have hM_ge1 : 1 ≤ M := (one_le_japaneseBracket ξ).trans (le_max_left _ _)
  have htri : japaneseBracket (ξ + η) ≤ 3 * M := by
    have hnorm : ‖ξ + η‖ ≤ ‖ξ‖ + ‖η‖ := norm_add_le ξ η
    have h1 : ‖ξ‖ ≤ M := (norm_le_japaneseBracket ξ).trans (le_max_left _ _)
    have h2 : ‖η‖ ≤ M := (norm_le_japaneseBracket η).trans (le_max_right _ _)
    have hnorm_sum : ‖ξ + η‖ ≤ 2 * M := by linarith
    have hsum_sq : ‖ξ + η‖ ^ 2 ≤ (2 * M) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (ξ + η)]) hnorm_sum
    have hM_sq : 1 ≤ M ^ 2 := by nlinarith
    have hsq : 1 + ‖ξ + η‖ ^ 2 ≤ (3 * M) ^ 2 := by
      have h3 : (3 * M) ^ 2 = (2 * M) ^ 2 + 5 * M ^ 2 := by ring
      linarith
    rw [japaneseBracket_def]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hrpow : japaneseBracket (ξ + η) ^ s ≤ (3 * M) ^ s :=
    Real.rpow_le_rpow (japaneseBracket_pos _).le htri hs
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hrpow
  refine hrpow.trans ?_
  gcongr
  dsimp [M]
  rcases le_total (japaneseBracket ξ) (japaneseBracket η) with hle | hle
  · rw [max_eq_right hle]
    linarith [Real.rpow_nonneg hξ_pos.le s]
  · rw [max_eq_left hle]
    linarith [Real.rpow_nonneg hη_pos.le s]

private def coneShearEquiv {n : ℕ} (hn : 0 < n) (c : ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun i : Fin n ↦ if i.1 = 0 then x i else x i + c * x ⟨0, hn⟩
  invFun y := WithLp.toLp 2 fun i : Fin n ↦ if i.1 = 0 then y i else y i - c * y ⟨0, hn⟩
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' a x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  left_inv x := by
    ext i
    dsimp only [WithLp.ofLp_toLp]
    simp only [↓reduceIte]
    split_ifs <;> ring
  right_inv y := by
    ext i
    dsimp only [WithLp.ofLp_toLp]
    simp only [↓reduceIte]
    split_ifs <;> ring

private theorem det_coneShearEquiv {n : ℕ} (hn : 0 < n) (c : ℝ) :
    LinearMap.det (coneShearEquiv hn c :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = 1 := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have htri : (LinearMap.toMatrix b b (coneShearEquiv hn c :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))).IsLowerTriangular := by
    intro i j hij
    have hij_lt : i < j := hij
    rw [LinearMap.toMatrix_apply]
    change (coneShearEquiv hn c (b j)) i = 0
    have hij_val : i.1 < j.1 := Fin.lt_def.mp hij_lt
    have hj0 : j.1 ≠ 0 := by omega
    have hij_ne : i ≠ j := ne_of_lt hij_lt
    have h0j : (⟨0, hn⟩ : Fin n) ≠ j := fun h ↦ hj0 (by simpa using (congrArg Fin.val h).symm)
    simp only [coneShearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      PiLp.single_apply, hij_ne, h0j, ↓reduceIte]
    split_ifs <;> ring
  rw [Matrix.det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [LinearMap.toMatrix_apply]
  change (coneShearEquiv hn c (b i)) i = 1
  simp only [coneShearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp, b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, ↓reduceIte]
  split_ifs with h0 h0i
  · rfl
  · exact False.elim (h0 (congrArg Fin.val h0i.symm))
  · ring

private theorem measurePreserving_coneShearEquiv {n : ℕ} (hn : 0 < n) (c : ℝ) :
    MeasurePreserving (coneShearEquiv hn c) volume volume where
  measurable := (coneShearEquiv hn c).toContinuousLinearEquiv.continuous.measurable
  map_eq := by
    ext s hs
    have hmeas : Measurable (coneShearEquiv hn c :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
      (coneShearEquiv hn c).toContinuousLinearEquiv.continuous.measurable
    have hsymm_eq : (coneShearEquiv hn c).symm = coneShearEquiv hn (-c) := by
      ext x i
      simp only [coneShearEquiv, LinearEquiv.coe_symm_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp]
      split_ifs <;> ring
    rw [Measure.map_apply hmeas hs,
      Measure.addHaar_preimage_linearEquiv volume (coneShearEquiv hn c) s,
      hsymm_eq, det_coneShearEquiv hn (-c)]
    simp

/-- **Geometric reduction of an acute closed convex cone to the positive orthant.**
For every closed, acute, convex cone `Γ : ProperCone ℝ E` in a finite-dimensional real inner
product space `E`, there exists a volume-preserving linear equivalence
`T : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))` and bracket comparison constants
`0 < c₁ ≤ c₂` such that `T '' Γ ⊆ positiveOrthantCone (Module.finrank ℝ E)` and
`c₁ * ⟨ξ⟩ ≤ ⟨T ξ⟩ ≤ c₂ * ⟨ξ⟩` for all `ξ : E`. -/
theorem exists_measurePreserving_linearEquiv_cone_subset_orthant
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ) :
    ∃ (T : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (c₁ c₂ : ℝ),
      0 < c₁ ∧ c₁ ≤ c₂ ∧
      MeasurePreserving T volume volume ∧
      (∀ ξ ∈ (Γ : Set E), T ξ ∈ positiveOrthantCone (Module.finrank ℝ E)) ∧
      (∀ ξ : E, c₁ * japaneseBracket ξ ≤ japaneseBracket (T ξ) ∧
        japaneseBracket (T ξ) ≤ c₂ * japaneseBracket ξ) := by
  set n := Module.finrank ℝ E
  by_cases hn : n = 0
  · let U : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (stdOrthonormalBasis ℝ E).repr
    refine ⟨U.toLinearEquiv, 1, 1, zero_lt_one, le_rfl, U.measurePreserving, ?_, ?_⟩
    · intro ξ _ i
      exact absurd i.2 (by omega)
    · intro ξ
      have hsub : Subsingleton E := Module.finrank_zero_iff.mp hn
      have h0 : ξ = 0 := Subsingleton.elim ξ 0
      simp [h0]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let K : Set E := (Γ : Set E) ∩ Metric.sphere (0 : E) 1
    by_cases hK_emp : K = ∅
    · let U : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (stdOrthonormalBasis ℝ E).repr
      refine ⟨U.toLinearEquiv, 1, 1, zero_lt_one, le_rfl, U.measurePreserving, ?_, ?_⟩
      · intro ξ hξ i
        have hξ0 : ξ = 0 := by
          by_contra hne
          have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hne
          have hmem : ‖ξ‖⁻¹ • ξ ∈ K :=
            ⟨Γ.smul_mem hξ (inv_nonneg.mpr hnorm_pos.le), by
              simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne']⟩
          rw [hK_emp] at hmem
          exact hmem
        simp [hξ0]
      · intro ξ
        simp [japaneseBracket_def, U.norm_map]
    · have hK_compact : IsCompact K := (isCompact_sphere (0 : E) 1).inter_left Γ.isClosed
      have h0_notMem : (0 : E) ∉ convexHull ℝ K := by
        classical
        intro h0
        rw [mem_convexHull_iff_exists_fintype] at h0
        obtain ⟨ι, _, w, z, hw_nonneg, hw_sum, hz_mem, hsum_eq⟩ := h0
        have hex_pos : ∃ i₀ : ι, 0 < w i₀ := by
          by_contra hall
          push Not at hall
          have hle0 : ∑ i : ι, w i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
          linarith
        obtain ⟨i₀, hi₀⟩ := hex_pos
        have hmem1 : w i₀ • z i₀ ∈ (Γ : Set E) :=
          Γ.smul_mem (hz_mem i₀).1 hi₀.le
        have hmem2 : -(w i₀ • z i₀) ∈ (Γ : Set E) := by
          have heq : -(w i₀ • z i₀) = ∑ i ∈ Finset.univ.erase i₀, w i • z i := by
            have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ w i • z i) (Finset.mem_univ i₀)
            rw [hsum_eq] at hsplit
            exact (eq_neg_of_add_eq_zero_right hsplit).symm
          rw [heq]
          exact sum_mem fun i _ ↦ Γ.smul_mem (hz_mem i).1 (hw_nonneg i)
        have hzero : w i₀ • z i₀ = 0 := hΓ _ hmem1 hmem2
        have hnorm0 : ‖w i₀ • z i₀‖ = 0 := by rw [hzero, norm_zero]
        rw [norm_smul, Real.norm_of_nonneg hi₀.le, mem_sphere_zero_iff_norm.mp (hz_mem i₀).2,
          mul_one] at hnorm0
        linarith
      obtain ⟨f, u, hfu0, hfuK⟩ :=
        geometric_hahn_banach_point_closed (convex_convexHull ℝ K)
          hK_compact.convexHull.isClosed h0_notMem
      rw [map_zero] at hfu0
      have hf_ne : f ≠ 0 := by
        intro hf0
        obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hK_emp
        have := hfuK x₀ (subset_convexHull ℝ K hx₀)
        rw [hf0] at this
        simp at this
        linarith
      let v : E := (InnerProductSpace.toDual ℝ E).symm f
      have hv_ne : v ≠ 0 := by
        intro hv0
        apply hf_ne
        calc
          f = InnerProductSpace.toDual ℝ E v :=
            ((InnerProductSpace.toDual ℝ E).apply_symm_apply f).symm
          _ = 0 := by rw [hv0, map_zero]
      let e₀ : E := ‖v‖⁻¹ • v
      have he₀_norm : ‖e₀‖ = 1 := by
        simp [e₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
      let s₀ : Set (Fin n) := {⟨0, hn_pos⟩}
      have he₀_orth : Orthonormal ℝ (s₀.domRestrict (fun _ : Fin n ↦ e₀)) :=
        orthonormal_iff_ite.mpr fun i j ↦ by
          rcases i with ⟨i, hi⟩
          rcases j with ⟨j, hj⟩
          simp only [s₀, mem_singleton_iff] at hi hj
          subst hi hj
          simp [he₀_norm]
      obtain ⟨b, hb⟩ := he₀_orth.exists_orthonormalBasis_extension_of_card_eq
        (ι := Fin n) (by simp [n])
      let U : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := b.repr
      let α : ℝ := u / ‖v‖
      have hα_pos : 0 < α := div_pos hfu0 (norm_pos_iff.mpr hv_ne)
      let S := coneShearEquiv hn_pos α⁻¹
      let T : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := U.toLinearEquiv.trans S
      have hT_mp : MeasurePreserving T volume volume :=
        (measurePreserving_coneShearEquiv hn_pos α⁻¹).comp U.measurePreserving
      have hT_cone : ∀ ξ ∈ (Γ : Set E), T ξ ∈ positiveOrthantCone n := by
        intro ξ hξ
        by_cases hξ0 : ξ = 0
        · simp [hξ0]
        · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
          let ξ₁ : E := ‖ξ‖⁻¹ • ξ
          have hξ₁K : ξ₁ ∈ K := ⟨Γ.smul_mem hξ (inv_nonneg.mpr hnorm_pos.le), by
            simp [ξ₁, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']⟩
          have hfξ₁ : u < f ξ₁ := hfuK ξ₁ (subset_convexHull ℝ K hξ₁K)
          have hinner1 : u < ⟪v, ξ₁⟫ := by
            simpa [v, InnerProductSpace.toDual_symm_apply] using hfξ₁
          have he₀ξ₁ : α < ⟪e₀, ξ₁⟫ := by
            rw [real_inner_smul_left, ← div_eq_inv_mul]
            exact div_lt_div_of_pos_right hinner1 (norm_pos_iff.mpr hv_ne)
          have he₀ξ : α * ‖ξ‖ ≤ ⟪e₀, ξ⟫ := by
            have hmul : α * ‖ξ‖ < ⟪e₀, ξ₁⟫ * ‖ξ‖ := mul_lt_mul_of_pos_right he₀ξ₁ hnorm_pos
            have hlin : ⟪e₀, ξ₁⟫ * ‖ξ‖ = ⟪e₀, ξ⟫ := by
              simp only [ξ₁, real_inner_smul_right]
              rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul]
            linarith
          have hU0 : (U ξ) ⟨0, hn_pos⟩ = ⟪e₀, ξ⟫ := by
            have hb0 : b ⟨0, hn_pos⟩ = e₀ := hb ⟨0, hn_pos⟩ (mem_singleton _)
            simp [U, OrthonormalBasis.repr_apply_apply, hb0]
          intro i
          simp only [T, LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv,
            S, coneShearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            WithLp.ofLp_toLp]
          split_ifs with hi0
          · have hi_eq : i = ⟨0, hn_pos⟩ := Fin.ext hi0
            rw [hi_eq, hU0]
            linarith [mul_nonneg hα_pos.le (norm_nonneg ξ)]
          · rw [hU0]
            have habs : |(U ξ) i| ≤ ‖ξ‖ := by
              calc
                |(U ξ) i| ≤ ‖U ξ‖ := PiLp.norm_apply_le (U ξ) i
                _ = ‖ξ‖ := U.norm_map ξ
            have hlow : -‖ξ‖ ≤ (U ξ) i := (neg_abs_le ((U ξ) i)).trans' (neg_le_neg habs)
            have hscaled : ‖ξ‖ ≤ α⁻¹ * ⟪e₀, ξ⟫ := by
              rw [le_inv_mul_iff₀ hα_pos]
              linarith
            linarith
      let M₂ : ℝ := ‖(T.toContinuousLinearEquiv : E →L[ℝ] EuclideanSpace ℝ (Fin n))‖ + 1
      let M₁ : ℝ := ‖(T.symm.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →L[ℝ] E)‖ + 1
      have hM₂_pos : 0 < M₂ := by positivity
      have hM₁_pos : 0 < M₁ := by positivity
      let c₂ : ℝ := max 1 M₂
      let c₁ : ℝ := min 1 M₁⁻¹
      have hc₁_pos : 0 < c₁ := lt_min zero_lt_one (inv_pos.mpr hM₁_pos)
      have hc₁_le_c₂ : c₁ ≤ c₂ := (min_le_left 1 M₁⁻¹).trans (le_max_left 1 M₂)
      refine ⟨T, c₁, c₂, hc₁_pos, hc₁_le_c₂, hT_mp, hT_cone, fun ξ ↦ ⟨?_, ?_⟩⟩
      · have hnorm_low : c₁ * ‖ξ‖ ≤ ‖T ξ‖ := by
          have hback : ‖ξ‖ ≤ M₁ * ‖T ξ‖ := by
            have hle := (T.symm.toContinuousLinearEquiv :
              EuclideanSpace ℝ (Fin n) →L[ℝ] E).le_opNorm (T ξ)
            have hsymm : (T.symm.toContinuousLinearEquiv :
              EuclideanSpace ℝ (Fin n) →L[ℝ] E) (T ξ) = ξ := T.symm_apply_apply ξ
            rw [hsymm] at hle
            dsimp [M₁]
            nlinarith [norm_nonneg (T ξ)]
          have hinv : M₁⁻¹ * ‖ξ‖ ≤ ‖T ξ‖ := by
            rw [inv_mul_le_iff₀ hM₁_pos]
            exact hback
          exact (mul_le_mul_of_nonneg_right (min_le_right 1 M₁⁻¹) (norm_nonneg ξ)).trans hinv
        have hsq : c₁ ^ 2 * (1 + ‖ξ‖ ^ 2) ≤ 1 + ‖T ξ‖ ^ 2 := by
          have hc₁_le1 : c₁ ≤ 1 := min_le_left 1 M₁⁻¹
          have hc₁_sq : c₁ ^ 2 ≤ 1 := by nlinarith
          have hprod_sq : (c₁ * ‖ξ‖) ^ 2 ≤ ‖T ξ‖ ^ 2 :=
            sq_le_sq' (by nlinarith [norm_nonneg ξ, norm_nonneg (T ξ)]) hnorm_low
          have hexp : c₁ ^ 2 * (1 + ‖ξ‖ ^ 2) = c₁ ^ 2 + (c₁ * ‖ξ‖) ^ 2 := by ring
          linarith
        rw [japaneseBracket_def, japaneseBracket_def]
        have hsq' : (c₁ * Real.sqrt (1 + ‖ξ‖ ^ 2)) ^ 2 ≤ 1 + ‖T ξ‖ ^ 2 := by
          calc
            (c₁ * Real.sqrt (1 + ‖ξ‖ ^ 2)) ^ 2 = c₁ ^ 2 * (1 + ‖ξ‖ ^ 2) := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
            _ ≤ 1 + ‖T ξ‖ ^ 2 := hsq
        exact Real.le_sqrt_of_sq_le hsq'
      · have hnorm_high : ‖T ξ‖ ≤ c₂ * ‖ξ‖ := by
          have hle := (T.toContinuousLinearEquiv : E →L[ℝ] EuclideanSpace ℝ (Fin n)).le_opNorm ξ
          have hle2 : ‖T ξ‖ ≤ M₂ * ‖ξ‖ := by
            dsimp [M₂]
            change ‖(T.toContinuousLinearEquiv : E →L[ℝ] EuclideanSpace ℝ (Fin n)) ξ‖ ≤ _
            nlinarith [norm_nonneg ξ]
          exact hle2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 M₂) (norm_nonneg ξ))
        have hsq : 1 + ‖T ξ‖ ^ 2 ≤ c₂ ^ 2 * (1 + ‖ξ‖ ^ 2) := by
          have hc₂_ge1 : 1 ≤ c₂ := le_max_left 1 M₂
          have hc₂_sq : 1 ≤ c₂ ^ 2 := by nlinarith
          have hprod_sq : ‖T ξ‖ ^ 2 ≤ (c₂ * ‖ξ‖) ^ 2 :=
            sq_le_sq' (by nlinarith [norm_nonneg ξ, norm_nonneg (T ξ)]) hnorm_high
          have hexp : c₂ ^ 2 * (1 + ‖ξ‖ ^ 2) = c₂ ^ 2 + (c₂ * ‖ξ‖) ^ 2 := by ring
          linarith
        rw [japaneseBracket_def, japaneseBracket_def]
        exact Real.sqrt_le_iff.mpr ⟨by positivity, by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          exact hsq⟩

end Papers.arxiv_2302_13772
