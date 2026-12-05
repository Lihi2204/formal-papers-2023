module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Dmitry Krachun and Fedor Petrov,
"Tight lower bound on |A+\lambda A| for algebraic integer \lambda",
arXiv:2311.09399 (v1), https://arxiv.org/abs/2311.09399.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2311_09399/README.md.
-/

public import PaperLib.Combinatorics.Additive.SumOfDilates.ContinuousVolume
public import PaperLib.Combinatorics.Additive.SumOfDilates.ExpansionFactor
public import Mathlib.LinearAlgebra.Determinant
public import Papers.arxiv_2311_09399.LinearReductions

import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Positivity

/-!
# Functional Density Inequality and Dense Box Lower Bound

Formalization of Section 4 (`sec:box-dense`) of Krachun and Petrov (`arXiv:2311.09399v1`),
covering the functional sum-of-dilates density inequality (Lemma 4.1) and the dense-cube
sum-of-dilates lower bound (Lemma 4.3), together with its centered shifted-cube corollary.

## Main declarations

* `intEndToReal`, `intEndToReal_apply`, `intEndToReal_apply_int`, `det_intEndToReal`,
  `circDilateExpansion_eq_intEndToReal`, `dilateExpansion_eq_intEndToReal`,
  `circDilateExpansion_eq_one_of_det_eq_zero`
* `lemma_density_functions_inequality`, `lemma_density_functions_inequality_lintegral`
* `lemma_dense_subset_dilateExpansion`, `lemma_dense_subset`, `lemma_dense_shifted_cube`

## Source correspondence

`arXiv:2311.09399v1`: Lemma 4.1 (`lem:density-functions-inequality`, ll. 755–773) and
Lemma 4.3 (`lem:dense-subset`, ll. 839–912).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09399

open MeasureTheory Set
open scoped ENNReal Pointwise

/-! ### 1. Real extension of an integer lattice endomorphism -/

section RealExtension

/-- Real extension of an integer endomorphism `T` of `Fin d → ℤ`. -/
def intEndToReal {d : ℕ} (T : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ)) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun v i := ∑ j : Fin d, v j * (T (Pi.single j 1) i : ℝ)
  map_add' _ _ := by ext i; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext i; simp [mul_assoc, Finset.mul_sum]

/-- Definitional expansion of `intEndToReal`. -/
theorem intEndToReal_def {d : ℕ} (T : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ)) :
    intEndToReal T =
      { toFun := fun v i ↦ ∑ j : Fin d, v j * (T (Pi.single j 1) i : ℝ)
        map_add' := fun _ _ ↦ by ext i; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by ext i; simp [mul_assoc, Finset.mul_sum] } := by
  rfl

@[simp, grind =]
theorem intEndToReal_apply {d : ℕ} (T : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ))
    (v : Fin d → ℝ) (i : Fin d) :
    intEndToReal T v i = ∑ j : Fin d, v j * (T (Pi.single j 1) i : ℝ) := by
  rfl

@[simp]
theorem intEndToReal_apply_int {d : ℕ} (T : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ))
    (x : Fin d → ℤ) :
    intEndToReal T (fun i ↦ (x i : ℝ)) = fun i ↦ (T x i : ℝ) := by
  ext i
  have hTx : T x = ∑ j : Fin d, x j • T (Pi.single j (1 : ℤ)) := by
    conv_lhs =>
      rw [show x = ∑ j : Fin d, x j • Pi.single j (1 : ℤ) from funext fun k ↦ by
        simp [Finset.sum_apply, Pi.single_apply], map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ T.map_smul (x j) (Pi.single j (1 : ℤ))
  simp [intEndToReal, hTx, Finset.sum_apply]

/-- The determinant of `intEndToReal T` equals the real cast of `LinearMap.det T`. -/
theorem det_intEndToReal {d : ℕ} (T : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ)) :
    LinearMap.det (intEndToReal T) = ((LinearMap.det T : ℤ) : ℝ) := by
  let bZ := Pi.basisFun ℤ (Fin d); let bR := Pi.basisFun ℝ (Fin d)
  have hmat : LinearMap.toMatrix bR bR (intEndToReal T) =
      (algebraMap ℤ ℝ).mapMatrix (LinearMap.toMatrix bZ bZ T) := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply,
      LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_repr]
    have hbj : bR j = fun k ↦ ((bZ j k : ℤ) : ℝ) := by
      ext k; simp only [bR, bZ, Pi.basisFun_apply]; by_cases hkj : k = j <;> simp [hkj]
    rw [hbj, intEndToReal_apply_int]; simp
  rw [← LinearMap.det_toMatrix bR (intEndToReal T), hmat,
    ← RingHom.map_det (algebraMap ℤ ℝ), LinearMap.det_toMatrix bZ T]
  rfl

/-- Any real extension `T_ℝ` of `T_ℤ` has the same `circDilateExpansion` as `intEndToReal T_ℤ`.
-/
theorem circDilateExpansion_eq_intEndToReal {d : ℕ}
    (T_ℤ : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ)) (T_ℝ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hℝ : ∀ v : Fin d → ℤ, T_ℝ (fun i ↦ (v i : ℝ)) = fun i ↦ (T_ℤ v i : ℝ)) :
    T_ℝ.circDilateExpansion = (intEndToReal T_ℤ).circDilateExpansion := by
  rw [LinearMap.circDilateExpansion_def, LinearMap.circDilateExpansion_def,
    LinearMap.charpoly_real_eq_map_int T_ℤ T_ℝ hℝ,
    LinearMap.charpoly_real_eq_map_int T_ℤ (intEndToReal T_ℤ) (intEndToReal_apply_int T_ℤ)]

/-- Any real extension `T_ℝ` of `T_ℤ` has the same `dilateExpansion` as `intEndToReal T_ℤ`. -/
theorem dilateExpansion_eq_intEndToReal {d : ℕ}
    (T_ℤ : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ)) (T_ℝ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hℝ : ∀ v : Fin d → ℤ, T_ℝ (fun i ↦ (v i : ℝ)) = fun i ↦ (T_ℤ v i : ℝ)) :
    T_ℝ.dilateExpansion = (intEndToReal T_ℤ).dilateExpansion := by
  rw [LinearMap.dilateExpansion_def, LinearMap.dilateExpansion_def,
    LinearMap.charpoly_real_eq_map_int T_ℤ T_ℝ hℝ,
    LinearMap.charpoly_real_eq_map_int T_ℤ (intEndToReal T_ℤ) (intEndToReal_apply_int T_ℤ)]

/-- When `det (intEndToReal T_ℤ) = 0`, `(intEndToReal T_ℤ).circDilateExpansion` is `1`. -/
theorem circDilateExpansion_eq_one_of_det_eq_zero {d : ℕ}
    (T_ℤ : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ))
    (hdet : LinearMap.det (intEndToReal T_ℤ) = 0) :
    (intEndToReal T_ℤ).circDilateExpansion = (1 : WithTop ℝ) := by
  have hdetZ : LinearMap.det T_ℤ = 0 :=
    Int.cast_injective (α := ℝ) (by simpa [det_intEndToReal] using hdet)
  have hsign := LinearMap.det_eq_sign_charpoly_coeff T_ℤ; rw [hdetZ] at hsign
  have hcoeff0 : T_ℤ.charpoly.coeff 0 = 0 :=
    (mul_eq_zero.mp hsign.symm).resolve_left (pow_ne_zero _ (by norm_num))
  have hdvdC : (Polynomial.X : Polynomial ℤ).map (algebraMap ℤ ℂ) ∣
      (intEndToReal T_ℤ).charpoly.map (algebraMap ℝ ℂ) := by
    rw [LinearMap.charpoly_real_eq_map_int T_ℤ (intEndToReal T_ℤ) (intEndToReal_apply_int T_ℤ),
      Polynomial.map_map, show (algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ from
        RingHom.ext_int _ _]
    exact Polynomial.map_dvd (algebraMap ℤ ℂ) (Polynomial.X_dvd_iff.mpr hcoeff0)
  refine le_antisymm ?_ (LinearMap.one_le_circDilateExpansion _)
  rw [LinearMap.circDilateExpansion_def]
  simpa using Polynomial.dilateFactorMin_le_of_int_dvd
    (f := (intEndToReal T_ℤ).charpoly.map (algebraMap ℝ ℂ))
    (g := (Polynomial.X : Polynomial ℤ)) (by simp) hdvdC

end RealExtension

/-! ### 2. Lemma 4.1: Functional Sum-of-Dilates Density Inequality -/

section FunctionalDensity

/-- **Lemma 4.1 (`lem:density-functions-inequality`)**: Bochner-integral form on `Fin d → ℝ` for
nonnegative integrable functions on compact `K` and `K + T '' K`. -/
theorem lemma_density_functions_inequality {d : ℕ}
    (T : Module.End ℝ (Fin d → ℝ)) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {f h : (Fin d → ℝ) → ℝ}
    (hf : IntegrableOn f K) (hh : IntegrableOn h (K + T '' K))
    (hf_nn : ∀ x ∈ K, 0 ≤ f x) (hh_nn : ∀ z ∈ K + T '' K, 0 ≤ h z)
    (hle : ∀ x ∈ K, ∀ y ∈ K, f x ≤ h (x + T y)) :
    T.dilateExpansion * ∫ x in K, f x ≤ ∫ z in K + T '' K, h z := by
  have hKT : IsCompact (K + T '' K) := hK.add (hK.image T.continuous_of_finiteDimensional)
  have hf_ae : 0 ≤ᵐ[volume.restrict K] f :=
    (ae_restrict_iff' hK.measurableSet).mpr (Filter.Eventually.of_forall hf_nn)
  have hh_ae : 0 ≤ᵐ[volume.restrict (K + T '' K)] h :=
    (ae_restrict_iff' hKT.measurableSet).mpr (Filter.Eventually.of_forall hh_nn)
  exact MeasureTheory.integral_sumDilate_pi_ge T hK hf hh hf_ae hh_ae hle

/-- **Lemma 4.1 (`lem:density-functions-inequality`)**: `ℝ≥0∞`-valued Lebesgue integral form on
`Fin d → ℝ` without integrability assumptions. -/
theorem lemma_density_functions_inequality_lintegral {d : ℕ}
    (T : Module.End ℝ (Fin d → ℝ)) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {f h : (Fin d → ℝ) → ℝ≥0∞}
    (hf : Measurable f) (hh : Measurable h)
    (hle : ∀ x ∈ K, ∀ y ∈ K, f x ≤ h (x + T y)) :
    ENNReal.ofReal T.dilateExpansion * ∫⁻ x in K, f x ≤ ∫⁻ z in K + T '' K, h z :=
  MeasureTheory.lintegral_sumDilate_pi_ge T hK hf.aemeasurable hh.aemeasurable hle

end FunctionalDensity

/-! ### 3. Lattice Subcubes and Discrete-Continuous Approximation Helpers -/

section SubcubeHelpers

private lemma card_vadd_finset_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (v : G) (s : Finset G) : (v +ᵥ s).card = s.card := by
  refine Finset.card_bij (fun x _ ↦ x - v) (fun x hx ↦ ?_) (fun x _ y _ hxy ↦ ?_)
    (fun b hb ↦ ⟨v + b, Finset.mem_vadd_finset.mpr ⟨b, hb, rfl⟩, by simp⟩)
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_vadd_finset.mp hx; simpa using hb
  · exact sub_left_injective hxy

private lemma integrableOn_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} {t : Set α} (hf : ∀ i ∈ s, IntegrableOn (f i) t μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) t μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma setIntegral_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} {t : Set α} (hf : ∀ i ∈ s, IntegrableOn (f i) t μ) :
    ∫ x in t, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x in t, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrableOn_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private def opInfBound {d : ℕ} (T_ℤ : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ)) : ℕ :=
  max 1 (Finset.univ.sup fun i : Fin d ↦ ∑ j : Fin d, (T_ℤ (Pi.single j 1) i).natAbs)

private lemma one_le_opInfBound {d : ℕ} (T_ℤ : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ)) :
    1 ≤ opInfBound T_ℤ := le_max_left _ _

private lemma intEndToReal_sub_abs_le {d : ℕ} (T_ℤ : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ))
    {u v : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R) (huv : ∀ j : Fin d, |u j - v j| ≤ R)
    (i : Fin d) :
    |intEndToReal T_ℤ u i - intEndToReal T_ℤ v i| ≤ (opInfBound T_ℤ : ℝ) * R := by
  have hdiff : intEndToReal T_ℤ u i - intEndToReal T_ℤ v i =
      ∑ j : Fin d, (u j - v j) * (T_ℤ (Pi.single j 1) i : ℝ) := by
    simp [intEndToReal_apply, ← Finset.sum_sub_distrib, sub_mul]
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      |(u j - v j) * (T_ℤ (Pi.single j 1) i : ℝ)| ≤
        R * ((T_ℤ (Pi.single j 1) i).natAbs : ℝ) := fun j _ ↦ by
    rw [abs_mul, ← Int.cast_abs, ← Int.natCast_natAbs]
    exact mul_le_mul (huv j) (le_refl _) (by positivity) hR
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, mul_comm R _]
  refine mul_le_mul_of_nonneg_right ?_ hR
  exact_mod_cast (Finset.le_sup (f := fun i : Fin d ↦ ∑ j : Fin d,
    (T_ℤ (Pi.single j 1) i).natAbs) (Finset.mem_univ i)).trans (le_max_right 1 _)

private lemma intEnd_abs_le {d : ℕ} (T_ℤ : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ))
    {x : Fin d → ℤ} {N : ℕ} (hx : x ∈ latticeCube d N) (i : Fin d) :
    |T_ℤ x i| ≤ (opInfBound T_ℤ : ℤ) * (N : ℤ) := by
  have hxR : ∀ j : Fin d, |(x j : ℝ) - 0| ≤ (N : ℝ) := fun j ↦ by
    have hj := (mem_latticeCube.mp hx) j
    rw [sub_zero, abs_of_nonneg (by exact_mod_cast hj.1)]; exact_mod_cast hj.2.le
  have hreal := intEndToReal_sub_abs_le T_ℤ (u := fun j ↦ (x j : ℝ)) (v := 0)
    (Nat.cast_nonneg N) hxR i
  rw [map_zero, Pi.zero_apply, sub_zero, intEndToReal_apply_int] at hreal
  dsimp only at hreal; rw [← Int.cast_abs] at hreal; exact_mod_cast hreal

private lemma injective_of_det_intEndToReal_ne_zero {d : ℕ}
    (T_ℤ : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ)) (hdet : LinearMap.det (intEndToReal T_ℤ) ≠ 0) :
    Function.Injective T_ℤ := by
  obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det (intEndToReal T_ℤ)).mpr (Ne.isUnit hdet)
  intro x y hxy
  have hR : (u : Module.End ℝ (Fin d → ℝ)) (fun i ↦ (x i : ℝ)) =
      (u : Module.End ℝ (Fin d → ℝ)) (fun i ↦ (y i : ℝ)) := by
    rw [hu, intEndToReal_apply_int, intEndToReal_apply_int, hxy]
  have hEq : (fun i ↦ (x i : ℝ)) = fun i ↦ (y i : ℝ) := by
    have h1 := congrArg (↑u⁻¹ : Module.End ℝ (Fin d → ℝ)) hR
    rwa [← mul_apply_eq_comp, ← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self] at h1
  ext i; exact Int.cast_injective (congrFun hEq i)

private def realSubcube {d : ℕ} (H : ℕ) (k : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun j ↦ Set.Ico ((k j : ℝ) * H) ((k j + 1 : ℝ) * H)

private def closedRealSubcube {d : ℕ} (H : ℕ) (k : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun j ↦ Set.Icc ((k j : ℝ) * H) ((k j + 1 : ℝ) * H)

private def intSubcube {d : ℕ} (H : ℕ) (k : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j ↦ Finset.Ico (k j * (H : ℤ)) ((k j + 1) * (H : ℤ))

private lemma mem_realSubcube {d H : ℕ} {k : Fin d → ℤ} {x : Fin d → ℝ} :
    x ∈ realSubcube H k ↔ ∀ j, (k j : ℝ) * H ≤ x j ∧ x j < (k j + 1 : ℝ) * H := by
  simp only [realSubcube, Set.mem_pi, Set.mem_univ, Set.mem_Ico, true_implies]

private lemma mem_closedRealSubcube {d H : ℕ} {k : Fin d → ℤ} {x : Fin d → ℝ} :
    x ∈ closedRealSubcube H k ↔ ∀ j, (k j : ℝ) * H ≤ x j ∧ x j ≤ (k j + 1 : ℝ) * H := by
  simp only [closedRealSubcube, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]

private lemma mem_intSubcube {d H : ℕ} {k x : Fin d → ℤ} :
    x ∈ intSubcube H k ↔ ∀ j, k j * (H : ℤ) ≤ x j ∧ x j < (k j + 1) * (H : ℤ) := by
  simp only [intSubcube, Fintype.mem_piFinset, Finset.mem_Ico]

private lemma realSubcube_subset_closedRealSubcube {d H : ℕ} (k : Fin d → ℤ) :
    realSubcube H k ⊆ closedRealSubcube H k := fun _ hx ↦ mem_closedRealSubcube.mpr fun j ↦
  ⟨(mem_realSubcube.mp hx j).1, (mem_realSubcube.mp hx j).2.le⟩

private lemma measurableSet_realSubcube {d H : ℕ} (k : Fin d → ℤ) :
    MeasurableSet (realSubcube H k) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private lemma isCompact_closedRealSubcube {d H : ℕ} (k : Fin d → ℤ) :
    IsCompact (closedRealSubcube H k) := isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma volume_real_realSubcube {d H : ℕ} (k : Fin d → ℤ) :
    volume.real (realSubcube H k) = (H : ℝ) ^ d := by
  have hvol : volume (realSubcube H k) = ENNReal.ofReal ((H : ℝ) ^ d) := by
    rw [realSubcube, MeasureTheory.volume_pi_pi]
    have hcoord : ∀ j : Fin d,
        volume (Set.Ico ((k j : ℝ) * H) ((k j + 1 : ℝ) * H)) = ENNReal.ofReal (H : ℝ) :=
      fun j ↦ by rw [Real.volume_Ico]; congr 1; ring
    simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (Nat.cast_nonneg H)]
  rw [Measure.real, hvol, ENNReal.toReal_ofReal (pow_nonneg (Nat.cast_nonneg H) d)]

private lemma intSubcube_pairwiseDisjoint {d H : ℕ} (hH : 1 ≤ H) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin d → ℤ)) (intSubcube H) := by
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂; apply hne; ext j
  have h1 := mem_intSubcube.mp hx₁ j; have h2 := mem_intSubcube.mp hx₂ j
  have hH_pos : (0 : ℤ) < H := by omega
  by_contra hne_j
  rcases lt_or_gt_of_ne hne_j with hlt | hlt
  · have := mul_le_mul_of_nonneg_right (show k₁ j + 1 ≤ k₂ j by omega) hH_pos.le; omega
  · have := mul_le_mul_of_nonneg_right (show k₂ j + 1 ≤ k₁ j by omega) hH_pos.le; omega

private lemma exists_mem_realSubcube {d H : ℕ} (hH : 1 ≤ H) (z : Fin d → ℝ) :
    ∃ k : Fin d → ℤ, z ∈ realSubcube H k := by
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH
  refine ⟨fun j ↦ ⌊z j / (H : ℝ)⌋, mem_realSubcube.mpr fun j ↦ ?_⟩
  have h1 : (⌊z j / (H : ℝ)⌋ : ℝ) * H ≤ (z j / H) * H :=
    mul_le_mul_of_nonneg_right (Int.floor_le _) hH_pos.le
  have h2 : (z j / H) * H < ((⌊z j / (H : ℝ)⌋ : ℝ) + 1) * H :=
    mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) hH_pos
  rw [div_mul_cancel₀ _ hH_pos.ne'] at h1 h2
  exact ⟨h1, h2⟩

private lemma card_piFinset_collar_le {d : ℕ}
    (box margin : Fin d → Finset ℤ) {B_box B_mar : ℝ} (hB_mar : 0 ≤ B_mar)
    (hbox : ∀ j, ((box j).card : ℝ) ≤ B_box) (hmar : ∀ j₀, ((margin j₀).card : ℝ) ≤ B_mar) :
    ((Finset.univ.biUnion fun j₀ : Fin d ↦
        Fintype.piFinset fun j ↦ if j = j₀ then margin j₀ else box j).card : ℝ) ≤
      (d : ℝ) * B_mar * B_box ^ (d - 1) := by
  classical
  let slice (j₀ : Fin d) := Fintype.piFinset fun j ↦ if j = j₀ then margin j₀ else box j
  have hslice_le : ∀ j₀ : Fin d, ((slice j₀).card : ℝ) ≤ B_mar * B_box ^ (d - 1) := fun j₀ ↦ by
    have hpi : (slice j₀).card =
        ∏ j : Fin d, (if j = j₀ then margin j₀ else box j).card := by
      simp [slice, Fintype.card_piFinset]
    rw [hpi]
    push_cast
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    simp only [↓reduceIte]
    have hprod : (∏ j ∈ Finset.univ.erase j₀,
        ((if j = j₀ then margin j₀ else box j).card : ℝ)) ≤ B_box ^ (d - 1) := by
      have ht : ∀ j ∈ Finset.univ.erase j₀,
          ((if j = j₀ then margin j₀ else box j).card : ℝ) ≤ B_box := fun j hj ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)]
        exact hbox j
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) ht).trans ?_
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
        Fintype.card_fin]
    exact mul_le_mul (hmar j₀) hprod (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) hB_mar
  have hu : ((Finset.univ.biUnion slice).card : ℝ) ≤ ∑ j₀ : Fin d, ((slice j₀).card : ℝ) := by
    simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr Finset.card_biUnion_le
  refine hu.trans ((Finset.sum_le_sum fun j₀ _ ↦ hslice_le j₀).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (mul_assoc (d : ℝ) B_mar (B_box ^ (d - 1))).symm.le

private lemma card_intSubcube_shift_notMem_le {d H : ℕ}
    (k r v : Fin d → ℤ) {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ j : Fin d, |(((r j - k j) * (H : ℤ) : ℤ) : ℝ) - (v j : ℝ)| ≤ R) :
    ((intSubcube H k).filter fun a ↦ a + v ∉ intSubcube H r).card ≤
      d * (2 * Nat.floor R) * H ^ (d - 1) := by
  classical
  let E : ℕ := Nat.floor R
  have herr_le : ∀ j : Fin d, |v j - (r j - k j) * (H : ℤ)| ≤ (E : ℤ) := fun j ↦ by
    have hj : ((|v j - (r j - k j) * (H : ℤ)| : ℤ) : ℝ) ≤ R := by
      simpa [Int.cast_abs, abs_sub_comm] using hv j
    simpa [E, Int.natCast_floor_eq_floor hR] using Int.le_floor.mpr hj
  let box (j : Fin d) := Finset.Ico (k j * (H : ℤ)) ((k j + 1) * (H : ℤ))
  let badCoord (j₀ : Fin d) :=
    Finset.Ico (k j₀ * (H : ℤ)) (k j₀ * (H : ℤ) + (E : ℤ)) ∪
      Finset.Ico ((k j₀ + 1) * (H : ℤ) - (E : ℤ)) ((k j₀ + 1) * (H : ℤ))
  have hsub : (intSubcube H k).filter (fun a ↦ a + v ∉ intSubcube H r) ⊆
      Finset.univ.biUnion fun j₀ : Fin d ↦
        Fintype.piFinset fun j ↦ if j = j₀ then badCoord j₀ else box j := by
    intro a ha
    obtain ⟨ha_in, ha_out⟩ := Finset.mem_filter.mp ha
    have ha_k := mem_intSubcube.mp ha_in
    have hnot : ∃ j₀ : Fin d, ¬ (r j₀ * (H : ℤ) ≤ a j₀ + v j₀ ∧
        a j₀ + v j₀ < (r j₀ + 1) * (H : ℤ)) := by
      by_contra hall; push Not at hall; exact ha_out (mem_intSubcube.mpr hall)
    obtain ⟨j₀, hj₀⟩ := hnot
    refine Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, Fintype.mem_piFinset.mpr fun j ↦ ?_⟩
    split_ifs with hjj₀
    · subst hjj₀
      have h_err := abs_le.mp (herr_le j)
      have hak := ha_k j
      by_cases hlow : a j + v j < r j * (H : ℤ)
      · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hak.1, by linarith⟩)
      · have hhigh : (r j + 1) * (H : ℤ) ≤ a j + v j :=
          by_contra fun hlt ↦ hj₀ ⟨not_lt.mp hlow, not_le.mp hlt⟩
        exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by linarith, hak.2⟩)
    · exact Finset.mem_Ico.mpr (ha_k j)
  have hbox_le : ∀ j : Fin d, ((box j).card : ℝ) ≤ (H : ℝ) := fun j ↦ by
    have hc : (box j).card = H := by
      dsimp [box]; rw [Int.card_Ico, show (k j + 1) * (H : ℤ) - k j * (H : ℤ) = (H : ℤ) by ring]
      exact Int.toNat_natCast H
    exact_mod_cast hc.le
  have hmar_le : ∀ j₀ : Fin d, ((badCoord j₀).card : ℝ) ≤ ((2 * E : ℕ) : ℝ) := fun j₀ ↦ by
    have hc : (badCoord j₀).card ≤ 2 * E := by
      refine (Finset.card_union_le _ _).trans ?_
      have hc1 : (Finset.Ico (k j₀ * (H : ℤ)) (k j₀ * (H : ℤ) + (E : ℤ))).card = E := by
        rw [Int.card_Ico]; omega
      have hc2 : (Finset.Ico ((k j₀ + 1) * (H : ℤ) - (E : ℤ)) ((k j₀ + 1) * (H : ℤ))).card =
          E := by
        rw [Int.card_Ico]; omega
      omega
    exact_mod_cast hc
  have hℝ := ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)).trans
    (card_piFinset_collar_le box badCoord (Nat.cast_nonneg _) hbox_le hmar_le)
  exact_mod_cast hℝ

private lemma claim_cell_density_ineq {d H : ℕ} (hd : 1 ≤ d) (hH : 1 ≤ H)
    (T_ℤ : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ)) (A : Finset (Fin d → ℤ))
    (k r : Fin d → ℤ) {y' : Fin d → ℤ} (hy' : y' ∈ A)
    {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ j : Fin d, |(((r j - k j) * (H : ℤ) : ℤ) : ℝ) - (T_ℤ y' j : ℝ)| ≤ R) :
    ((A.filter (· ∈ intSubcube H k)).card : ℝ) / (H : ℝ) ^ d ≤
      ((Finset.sumDilate T_ℤ A).filter (· ∈ intSubcube H r)).card / (H : ℝ) ^ d +
        (d : ℝ) * (2 * R / (H : ℝ)) := by
  let Ak := A.filter (· ∈ intSubcube H k)
  let Ak_good := Ak.filter (fun a ↦ a + T_ℤ y' ∈ intSubcube H r)
  have himg_sub : Ak_good.image (fun a ↦ a + T_ℤ y') ⊆
      (Finset.sumDilate T_ℤ A).filter (· ∈ intSubcube H r) := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sumDilate T_ℤ A _).mpr
      ⟨a, (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1, y', hy', rfl⟩,
      (Finset.mem_filter.mp ha).2⟩
  have hcard_img : Ak_good.card ≤ ((Finset.sumDilate T_ℤ A).filter (· ∈ intSubcube H r)).card := by
    rw [← Finset.card_image_of_injective Ak_good (add_left_injective (T_ℤ y'))]
    exact Finset.card_le_card himg_sub
  have hsdiff_sub : Ak \ Ak_good ⊆
      (intSubcube H k).filter (fun a ↦ a + T_ℤ y' ∉ intSubcube H r) := fun a ha ↦ by
    obtain ⟨ha1, ha2⟩ := Finset.mem_sdiff.mp ha
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha1).2,
      fun hm ↦ ha2 (Finset.mem_filter.mpr ⟨ha1, hm⟩)⟩
  have hsplit : Ak.card ≤ Ak_good.card + (Ak \ Ak_good).card := by
    have hsp := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun a ↦ a + T_ℤ y' ∈ intSubcube H r) Ak)
    change (Ak \ Ak_good).card + Ak_good.card = Ak.card at hsp; omega
  have hbad := (Finset.card_le_card hsdiff_sub).trans
    (card_intSubcube_shift_notMem_le k r (T_ℤ y') hR hv)
  have hcount : (Ak.card : ℝ) ≤
      ((Finset.sumDilate T_ℤ A).filter (· ∈ intSubcube H r)).card +
        (d : ℝ) * (2 * R) * (H : ℝ) ^ (d - 1) := by
    have hreal : (Ak.card : ℝ) ≤ ((Finset.sumDilate T_ℤ A).filter (· ∈ intSubcube H r)).card +
        (d : ℝ) * (2 * (Nat.floor R : ℝ)) * (H : ℝ) ^ (d - 1) := by
      exact_mod_cast (show Ak.card ≤ ((Finset.sumDilate T_ℤ A).filter (· ∈ intSubcube H r)).card +
        d * (2 * Nat.floor R) * H ^ (d - 1) by omega)
    have hfl : (Nat.floor R : ℝ) ≤ R := Nat.floor_le hR
    have hpow_nn : (0 : ℝ) ≤ (H : ℝ) ^ (d - 1) := by positivity
    exact hreal.trans (by gcongr)
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH
  have hdiv := div_le_div_of_nonneg_right hcount (pow_pos hH_pos d).le
  rw [add_div] at hdiv
  have hpow_eq : (H : ℝ) ^ (d - 1) / (H : ℝ) ^ d = 1 / (H : ℝ) := by
    have hd1 : d = (d - 1) + 1 := by omega
    conv_lhs => rhs; rw [hd1, pow_succ]
    field_simp [hH_pos.ne']
  have hterm_eq : (d : ℝ) * (2 * R) * (H : ℝ) ^ (d - 1) / (H : ℝ) ^ d =
      (d : ℝ) * (2 * R / (H : ℝ)) := by rw [mul_div_assoc, hpow_eq]; ring
  rwa [hterm_eq] at hdiv

private lemma card_collar_lattice_points_le {d : ℕ} {L_q W : ℝ}
    (hLq : 1 ≤ L_q) (hW : 0 ≤ W) (m : Fin d → ℕ) :
    ((Fintype.piFinset fun j : Fin d ↦
        Finset.Ico ⌈(m j : ℝ) * L_q⌉ ⌈(m j + 1 : ℝ) * L_q⌉).filter fun z ↦
      ∃ j₀ : Fin d, (z j₀ : ℝ) < (m j₀ : ℝ) * L_q + W ∨
        (m j₀ + 1 : ℝ) * L_q - W < (z j₀ : ℝ)).card ≤
      (d : ℝ) * (2 * (W + 1)) * (2 * L_q) ^ (d - 1) := by
  classical
  let box_m (j : Fin d) := Finset.Ico ⌈(m j : ℝ) * L_q⌉ ⌈(m j + 1 : ℝ) * L_q⌉
  let margin_m (j₀ : Fin d) :=
    Finset.Ico ⌈(m j₀ : ℝ) * L_q⌉ ⌈(m j₀ : ℝ) * L_q + W⌉ ∪
      Finset.Ico ⌈(m j₀ + 1 : ℝ) * L_q - W⌉ ⌈(m j₀ + 1 : ℝ) * L_q⌉
  have hsub : (Fintype.piFinset box_m).filter (fun z ↦
      ∃ j₀ : Fin d, (z j₀ : ℝ) < (m j₀ : ℝ) * L_q + W ∨
        (m j₀ + 1 : ℝ) * L_q - W < (z j₀ : ℝ)) ⊆
      Finset.univ.biUnion fun j₀ : Fin d ↦
        Fintype.piFinset fun j ↦ if j = j₀ then margin_m j₀ else box_m j := by
    intro z hz
    obtain ⟨hz_box, j₀, hj₀⟩ := Finset.mem_filter.mp hz
    have hz_coord := Fintype.mem_piFinset.mp hz_box
    refine Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, Fintype.mem_piFinset.mpr fun j ↦ ?_⟩
    split_ifs with hjj₀
    · subst hjj₀
      have hzm := Finset.mem_Ico.mp (hz_coord j)
      rcases hj₀ with hlow | hhigh
      · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hzm.1, Int.lt_ceil.mpr hlow⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨Int.ceil_le.mpr hhigh.le, hzm.2⟩)
    · exact hz_coord j
  have hbox_le : ∀ j : Fin d, ((box_m j).card : ℝ) ≤ 2 * L_q := fun j ↦ by
    rw [Int.card_Ico]
    set a := (m j : ℝ) * L_q; set b := (m j + 1 : ℝ) * L_q
    have hnn : 0 ≤ ⌈b⌉ - ⌈a⌉ := sub_nonneg.mpr (Int.ceil_mono (by dsimp [a, b]; nlinarith))
    rw [show ((⌈b⌉ - ⌈a⌉).toNat : ℝ) = (⌈b⌉ : ℝ) - (⌈a⌉ : ℝ) from by
      exact_mod_cast Int.toNat_of_nonneg hnn]
    have hdiff : b - a = L_q := by dsimp [a, b]; ring
    linarith [Int.ceil_lt_add_one b, Int.le_ceil a]
  have hmargin_le : ∀ j₀ : Fin d, ((margin_m j₀).card : ℝ) ≤ 2 * (W + 1) := fun j₀ ↦ by
    have h1 : ((Finset.Ico ⌈(m j₀ : ℝ) * L_q⌉ ⌈(m j₀ : ℝ) * L_q + W⌉).card : ℝ) ≤ W + 1 := by
      rw [Int.card_Ico]; set a := (m j₀ : ℝ) * L_q
      have hnn : 0 ≤ ⌈a + W⌉ - ⌈a⌉ := sub_nonneg.mpr (Int.ceil_mono (by linarith))
      rw [show ((⌈a + W⌉ - ⌈a⌉).toNat : ℝ) = (⌈a + W⌉ : ℝ) - (⌈a⌉ : ℝ) from by
        exact_mod_cast Int.toNat_of_nonneg hnn]
      linarith [Int.ceil_lt_add_one (a + W), Int.le_ceil a]
    have h2 : ((Finset.Ico ⌈(m j₀ + 1 : ℝ) * L_q - W⌉
        ⌈(m j₀ + 1 : ℝ) * L_q⌉).card : ℝ) ≤ W + 1 := by
      rw [Int.card_Ico]; set b := (m j₀ + 1 : ℝ) * L_q
      have hnn : 0 ≤ ⌈b⌉ - ⌈b - W⌉ := sub_nonneg.mpr (Int.ceil_mono (by linarith))
      rw [show ((⌈b⌉ - ⌈b - W⌉).toNat : ℝ) = (⌈b⌉ : ℝ) - (⌈b - W⌉ : ℝ) from by
        exact_mod_cast Int.toNat_of_nonneg hnn]
      linarith [Int.ceil_lt_add_one b, Int.le_ceil (b - W)]
    have huR : ((margin_m j₀).card : ℝ) ≤
        ((Finset.Ico ⌈(m j₀ : ℝ) * L_q⌉ ⌈(m j₀ : ℝ) * L_q + W⌉).card : ℝ) +
          ((Finset.Ico ⌈(m j₀ + 1 : ℝ) * L_q - W⌉ ⌈(m j₀ + 1 : ℝ) * L_q⌉).card : ℝ) := by
      simpa only [Nat.cast_add] using (Nat.cast_le (α := ℝ)).mpr (Finset.card_union_le _ _)
    linarith
  have hsub_card : (((Fintype.piFinset box_m).filter fun z ↦
      ∃ j₀ : Fin d, (z j₀ : ℝ) < (m j₀ : ℝ) * L_q + W ∨
        (m j₀ + 1 : ℝ) * L_q - W < (z j₀ : ℝ)).card : ℝ) ≤
      ((Finset.univ.biUnion fun j₀ : Fin d ↦
        Fintype.piFinset fun j ↦ if j = j₀ then margin_m j₀ else box_m j).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  exact hsub_card.trans
    (card_piFinset_collar_le box_m margin_m (by linarith) hbox_le hmargin_le)

private lemma realSubcube_pairwiseDisjoint {d H : ℕ} (hH : 1 ≤ H) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin d → ℤ)) (realSubcube H) := by
  intro k₁ _ k₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro u hu1 hu2
  apply hne; ext j
  have h1 := mem_realSubcube.mp hu1 j; have h2 := mem_realSubcube.mp hu2 j
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH
  by_contra hne_j
  rcases lt_or_gt_of_ne hne_j with hlt | hlt
  · have : (k₁ j + 1 : ℝ) * H ≤ (k₂ j : ℝ) * H :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hH_pos.le
    linarith
  · have : (k₂ j + 1 : ℝ) * H ≤ (k₁ j : ℝ) * H :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hH_pos.le
    linarith

private lemma mem_realSubcube_of_mem_intSubcube {d H : ℕ} {k x : Fin d → ℤ}
    (hx : x ∈ intSubcube H k) : (fun j ↦ (x j : ℝ)) ∈ realSubcube H k :=
  mem_realSubcube.mpr fun j ↦ by exact_mod_cast mem_intSubcube.mp hx j

private lemma exists_mem_intSubcube_of_nonneg {d H : ℕ} (hH : 1 ≤ H)
    {a : Fin d → ℤ} (ha : ∀ j, 0 ≤ a j) :
    ∃ k : Fin d → ℤ, (∀ j, 0 ≤ k j) ∧ a ∈ intSubcube H k := by
  have hH_Z : (0 : ℤ) < H := by exact_mod_cast hH
  refine ⟨fun j ↦ a j / (H : ℤ), fun j ↦ Int.ediv_nonneg (ha j) hH_Z.le,
    mem_intSubcube.mpr fun j ↦ ?_⟩
  have hle : a j / (H : ℤ) * (H : ℤ) ≤ a j := Int.ediv_mul_le (a j) hH_Z.ne'
  have hlt : a j - (H : ℤ) < a j / (H : ℤ) * (H : ℤ) := Int.lt_ediv_mul (a j) hH_Z
  exact ⟨hle, by linarith⟩

private noncomputable def subcubeDensity {d : ℕ} (H : ℕ) (I : Finset (Fin d → ℤ))
    (S : Finset (Fin d → ℤ)) (x : Fin d → ℝ) : ℝ :=
  ∑ k ∈ I, (realSubcube H k).indicator
    (fun _ ↦ ((S.filter (· ∈ intSubcube H k)).card : ℝ) / (H : ℝ) ^ d) x

private lemma subcubeDensity_nonneg {d : ℕ} (H : ℕ) (I S : Finset (Fin d → ℤ))
    (x : Fin d → ℝ) : 0 ≤ subcubeDensity H I S x :=
  Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg
    (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) x

private lemma subcubeDensity_eq_of_mem {d H : ℕ} (hH : 1 ≤ H)
    {I S : Finset (Fin d → ℤ)} {k : Fin d → ℤ} (hk : k ∈ I) {x : Fin d → ℝ}
    (hx : x ∈ realSubcube H k) :
    subcubeDensity H I S x = ((S.filter (· ∈ intSubcube H k)).card : ℝ) / (H : ℝ) ^ d := by
  dsimp [subcubeDensity]
  rw [Finset.sum_eq_single k]
  · exact Set.indicator_of_mem hx _
  · intro k' _ hk'ne
    exact Set.indicator_of_notMem (fun hx' ↦ Set.disjoint_left.mp
      (realSubcube_pairwiseDisjoint hH (Set.mem_univ k) (Set.mem_univ k') hk'ne.symm) hx hx') _
  · intro hk_not; exact absurd hk hk_not

private lemma subcubeDensity_eq_zero {d : ℕ} (H : ℕ) {I S : Finset (Fin d → ℤ)}
    {x : Fin d → ℝ} (hx : ¬ ∃ k ∈ I, x ∈ realSubcube H k) :
    subcubeDensity H I S x = 0 :=
  Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (fun hxk ↦ hx ⟨k, hk, hxk⟩) _

private lemma integrableOn_subcubeDensity {d : ℕ} (H : ℕ) (I S : Finset (Fin d → ℤ))
    {K : Set (Fin d → ℝ)} (hK : volume K ≠ ∞) :
    IntegrableOn (subcubeDensity H I S) K :=
  integrableOn_sum I fun k _ ↦
    (integrableOn_const (hC := eNorm_ne_top) (hs := hK)).indicator (measurableSet_realSubcube k)

private lemma setIntegral_subcubeDensity_eq {d H : ℕ} (hH : 1 ≤ H)
    (I S : Finset (Fin d → ℤ)) {K : Set (Fin d → ℝ)} (hK : volume K ≠ ∞)
    (hsub : ∀ k ∈ I, realSubcube H k ⊆ K) :
    ∫ x in K, subcubeDensity H I S x =
      ∑ k ∈ I, ((S.filter (· ∈ intSubcube H k)).card : ℝ) := by
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH
  dsimp [subcubeDensity]
  rw [setIntegral_sum I fun k _ ↦
    (integrableOn_const (hC := eNorm_ne_top) (hs := hK)).indicator (measurableSet_realSubcube k)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [setIntegral_indicator (measurableSet_realSubcube k), Set.inter_eq_right.mpr (hsub k hk),
    setIntegral_const, smul_eq_mul, volume_real_realSubcube]
  exact mul_div_cancel₀ _ (pow_ne_zero d hH_pos.ne')

private lemma setIntegral_subcubeDensity_le {d H : ℕ} (hH : 1 ≤ H)
    (I S : Finset (Fin d → ℤ)) {K : Set (Fin d → ℝ)} (hK : volume K ≠ ∞) :
    ∫ z in K, subcubeDensity H I S z ≤ (S.card : ℝ) := by
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH
  have hHd_pos : (0 : ℝ) < (H : ℝ) ^ d := pow_pos hH_pos d
  dsimp [subcubeDensity]
  rw [setIntegral_sum I fun k _ ↦
    (integrableOn_const (hC := eNorm_ne_top) (hs := hK)).indicator (measurableSet_realSubcube k)]
  have hterm_le : ∀ r ∈ I,
      ∫ z in K, (realSubcube H r).indicator
        (fun _ ↦ ((S.filter (· ∈ intSubcube H r)).card : ℝ) / (H : ℝ) ^ d) z ≤
        ((S.filter (· ∈ intSubcube H r)).card : ℝ) := fun r _ ↦ by
    rw [setIntegral_indicator (measurableSet_realSubcube r)]
    have hfin_r : volume (realSubcube H r) ≠ ∞ := by
      rw [realSubcube, MeasureTheory.volume_pi_pi]
      exact (ENNReal.prod_lt_top fun _ _ ↦ by
        rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top).ne
    have hvol_real : volume.real (K ∩ realSubcube H r) ≤ (H : ℝ) ^ d := by
      rw [← volume_real_realSubcube (d := d) (H := H) r]
      exact ENNReal.toReal_mono hfin_r (measure_mono Set.inter_subset_right)
    rw [setIntegral_const, smul_eq_mul]
    calc volume.real (K ∩ realSubcube H r) *
            (((S.filter (· ∈ intSubcube H r)).card : ℝ) / (H : ℝ) ^ d)
        ≤ (H : ℝ) ^ d * (((S.filter (· ∈ intSubcube H r)).card : ℝ) / (H : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_right hvol_real (div_nonneg (Nat.cast_nonneg _) hHd_pos.le)
      _ = ((S.filter (· ∈ intSubcube H r)).card : ℝ) := mul_div_cancel₀ _ hHd_pos.ne'
  refine (Finset.sum_le_sum hterm_le).trans ?_
  have hsum_card : ∑ r ∈ I, (S.filter (· ∈ intSubcube H r)).card ≤ S.card := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card fun z hz ↦ by
        obtain ⟨r, _, hzr⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_filter.mp hzr).1
    · intro r₁ _ r₂ _ hne
      exact Finset.disjoint_filter.mpr fun z _ hz₁ hz₂ ↦ Finset.disjoint_left.mp
        (intSubcube_pairwiseDisjoint hH (Set.mem_univ r₁) (Set.mem_univ r₂) hne) hz₁ hz₂
  exact_mod_cast hsum_card

private lemma volume_real_sum_image_le {d : ℕ} (T_ℝ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    {K : Set (Fin d → ℝ)} {N H C_T : ℕ}
    (hK_box_bound : ∀ x ∈ K, ∀ j, 0 ≤ x j ∧ x j < (N : ℝ) + H)
    (hH_le_N : (H : ℝ) ≤ N)
    (hTy_bound : ∀ y ∈ K, ∀ j, -((C_T : ℝ) * N) ≤ T_ℝ y j ∧ T_ℝ y j ≤ ((C_T : ℝ) + 1) * N) :
    volume.real (K + T_ℝ '' K) ≤ (2 * ((C_T : ℝ) + 3)) ^ d * (N : ℝ) ^ d := by
  let R_box : ℝ := ((C_T : ℝ) + 3) * N
  have hRbox_nn : 0 ≤ R_box :=
    mul_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (Nat.cast_nonneg _)
  have hsub_box : K + T_ℝ '' K ⊆ Set.Icc (fun _ : Fin d ↦ -R_box) (fun _ : Fin d ↦ R_box) := by
    rintro z ⟨x, hxK, _, ⟨y, hyK, rfl⟩, rfl⟩
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · have hx := hK_box_bound x hxK j; have hy := hTy_bound y hyK j; dsimp [R_box]; linarith
    · have hx := hK_box_bound x hxK j; have hy := hTy_bound y hyK j; dsimp [R_box]; linarith
  have hfin_box : volume (Set.Icc (fun _ : Fin d ↦ -R_box) (fun _ : Fin d ↦ R_box)) ≠ ∞ :=
    (isCompact_Icc : IsCompact (Set.Icc (fun _ : Fin d ↦ -R_box) _)).measure_lt_top.ne
  have hvol_box : volume.real (Set.Icc (fun _ : Fin d ↦ -R_box) (fun _ : Fin d ↦ R_box)) =
      (2 * ((C_T : ℝ) + 3)) ^ d * (N : ℝ) ^ d := by
    rw [Measure.real, Real.volume_Icc_pi_toReal (fun _ ↦ neg_le_self hRbox_nn)]
    have hdiff : ∀ _j : Fin d, R_box - (-R_box) = 2 * R_box := fun _ ↦ by ring
    rw [Finset.prod_congr rfl fun j _ ↦ hdiff j, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    dsimp [R_box]; rw [← mul_assoc, mul_pow]
  exact (ENNReal.toReal_mono hfin_box (measure_mono hsub_box)).trans_eq hvol_box

private lemma dense_box_pointwise_claim {d H : ℕ} (hd : 1 ≤ d) (hH : 1 ≤ H)
    (T_ℤ : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ)) (A : Finset (Fin d → ℤ))
    (shift : Fin d → ℤ) (A_img : Finset (Fin d → ℤ))
    (hA_img_sub : ∀ z ∈ A_img, ∃ y ∈ A, shift + T_ℤ y = z)
    {M : Finset (Fin d → ℕ)} {L_q δ : ℝ} (hLq_nn : 0 ≤ L_q) (hδ_nn : 0 ≤ δ)
    (hdense : ∀ m ∈ M, ∀ x : Fin d → ℝ,
      (∀ j, (m j : ℝ) * L_q ≤ x j ∧ x j ≤ (m j + 1 : ℝ) * L_q) →
      ∃ z' ∈ A_img, ∀ j, |x j - (z' j : ℝ)| ≤ δ * L_q)
    {I_K I_R : Finset (Fin d → ℤ)}
    (hIK_margin : ∀ k ∈ I_K, ∃ m ∈ M, ∀ y ∈ closedRealSubcube H k, ∀ j,
      (m j : ℝ) * L_q + ((H : ℝ) + 1) ≤ intEndToReal T_ℤ y j + (shift j : ℝ) ∧
        intEndToReal T_ℤ y j + (shift j : ℝ) ≤ (m j + 1 : ℝ) * L_q - ((H : ℝ) + 1))
    {K : Set (Fin d → ℝ)} (hK_eq : K = ⋃ k ∈ I_K, closedRealSubcube H k)
    (hKT_sub_I_R : ∀ z ∈ K + intEndToReal T_ℤ '' K, ∃ r ∈ I_R, z ∈ realSubcube H r) :
    ∀ x ∈ K, ∀ y ∈ K,
      subcubeDensity H I_K A x ≤
        subcubeDensity H I_R (Finset.sumDilate T_ℤ A) (x + intEndToReal T_ℤ y) +
          (d : ℝ) * (2 * (δ * L_q) / (H : ℝ)) := by
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH
  have hc_err_nn : 0 ≤ (d : ℝ) * (2 * (δ * L_q) / (H : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (mul_nonneg two_pos.le (mul_nonneg hδ_nn hLq_nn)) hH_pos.le)
  intro x hxK y hyK
  by_cases hx_cell : ∃ k ∈ I_K, x ∈ realSubcube H k
  · obtain ⟨k, hkI, hxk⟩ := hx_cell
    rw [subcubeDensity_eq_of_mem hH hkI hxk]
    obtain ⟨r, hrI, hxr⟩ :=
      hKT_sub_I_R (x + intEndToReal T_ℤ y) ⟨x, hxK, intEndToReal T_ℤ y, ⟨y, hyK, rfl⟩, rfl⟩
    rw [subcubeDensity_eq_of_mem hH hrI hxr]
    rw [hK_eq] at hyK
    simp only [Set.mem_iUnion, exists_prop] at hyK
    obtain ⟨k', hk'I, hyk'⟩ := hyK
    obtain ⟨m, hmM, hm_margin⟩ := hIK_margin k' hk'I
    let y₀ : Fin d → ℤ := fun j ↦ (r j - k j) * (H : ℤ)
    have hy₀_dist : ∀ j : Fin d, |intEndToReal T_ℤ y j - (y₀ j : ℝ)| < (H : ℝ) := fun j ↦ by
      have hxk_j := mem_realSubcube.mp hxk j
      have hxr_j : (r j : ℝ) * H ≤ x j + intEndToReal T_ℤ y j ∧
          x j + intEndToReal T_ℤ y j < (r j + 1 : ℝ) * H := mem_realSubcube.mp hxr j
      have hy₀_j : (y₀ j : ℝ) = (r j : ℝ) * H - (k j : ℝ) * H := by dsimp [y₀]; push_cast; ring
      have hk1 : (k j + 1 : ℝ) * H = (k j : ℝ) * H + H := by ring
      have hr1 : (r j + 1 : ℝ) * H = (r j : ℝ) * H + H := by ring
      rw [abs_sub_lt_iff]; constructor <;> linarith [hxk_j.1, hxk_j.2, hxr_j.1, hxr_j.2]
    have hy₀_in_Qm : ∀ j : Fin d, (m j : ℝ) * L_q ≤ ((shift j + y₀ j : ℤ) : ℝ) ∧
        ((shift j + y₀ j : ℤ) : ℝ) ≤ (m j + 1 : ℝ) * L_q := fun j ↦ by
      have hm_j := hm_margin y hyk' j; have hd_j := abs_lt.mp (hy₀_dist j)
      push_cast; constructor <;> linarith
    obtain ⟨z', hz'Aimg, hz'_dist⟩ := hdense m hmM (fun j ↦ ((shift j + y₀ j : ℤ) : ℝ)) hy₀_in_Qm
    obtain ⟨y', hy'A, hy'eq⟩ := hA_img_sub z' hz'Aimg
    have hy'_dist : ∀ j : Fin d, |(y₀ j : ℝ) - (T_ℤ y' j : ℝ)| ≤ δ * L_q := fun j ↦ by
      have h1 := hz'_dist j
      have h2 : (z' j : ℝ) = (shift j : ℝ) + (T_ℤ y' j : ℝ) := by rw [← hy'eq]; simp
      rw [h2] at h1; simpa [add_sub_add_left_eq_sub] using h1
    exact claim_cell_density_ineq hd hH T_ℤ A k r hy'A (mul_nonneg hδ_nn hLq_nn) hy'_dist
  · rw [subcubeDensity_eq_zero H hx_cell]
    exact add_nonneg (subcubeDensity_nonneg _ _ _ _) hc_err_nn

private lemma card_collar_sdiff_le {d N H M_sub B : ℕ} (hd : 1 ≤ d) (hH_ge_one : 1 ≤ H)
    (hMsub_pos : 0 < M_sub) (hB_pos : (0 : ℝ) < B)
    (T_ℤ : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ)) (hT_inj : Function.Injective T_ℤ)
    {ε L_q : ℝ} (hLq_ge_one : 1 ≤ L_q) (hH_le_Lq : (H : ℝ) ≤ L_q / (M_sub : ℝ))
    (hBLq : (B : ℝ) * L_q = ((2 * opInfBound T_ℤ + 1 : ℕ) : ℝ) * (N : ℝ))
    {A A' : Finset (Fin d → ℤ)} (hA_sub : A ⊆ latticeCube d N)
    (hNd_le : (N : ℝ) ^ d ≤ (A.card : ℝ) / ε)
    (shift : Fin d → ℤ) {M : Finset (Fin d → ℕ)} (hM_lt : ∀ m ∈ M, ∀ j, m j < B)
    (hA'_mem : ∀ a ∈ A', a ∈ A ∧ ∃ m ∈ M, ∀ j : Fin d,
      (m j : ℝ) * L_q ≤ ((shift j + T_ℤ a j : ℤ) : ℝ) ∧
        ((shift j + T_ℤ a j : ℤ) : ℝ) < (m j + 1 : ℝ) * L_q)
    (I_K : Finset (Fin d → ℤ))
    (hIK_mem : ∀ k : Fin d → ℤ, (∀ j, 0 ≤ k j ∧ k j < (N : ℤ)) →
      (∀ j, (k j : ℝ) * H < N) →
      (∃ m ∈ M, ∀ y ∈ closedRealSubcube H k, ∀ j,
        (m j : ℝ) * L_q + ((H : ℝ) + 1) ≤ intEndToReal T_ℤ y j + (shift j : ℝ) ∧
          intEndToReal T_ℤ y j + (shift j : ℝ) ≤ (m j + 1 : ℝ) * L_q - ((H : ℝ) + 1)) →
      k ∈ I_K) :
    ((A' \ A.filter (fun a ↦ ∃ k ∈ I_K, a ∈ intSubcube H k)).card : ℝ) ≤
      ((2 ^ d : ℝ) * (d : ℝ) * ((opInfBound T_ℤ : ℝ) + 3) *
        (((2 * opInfBound T_ℤ + 1 : ℕ) : ℝ) ^ d) / (ε * (M_sub : ℝ))) * (A.card : ℝ) := by
  classical
  let C_T : ℕ := opInfBound T_ℤ
  let A_good : Finset (Fin d → ℤ) := A.filter (fun a ↦ ∃ k ∈ I_K, a ∈ intSubcube H k)
  let W_col : ℝ := ((C_T : ℝ) + 1) * (H : ℝ) + 1
  have hWcol_nn : 0 ≤ W_col := by positivity
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH_ge_one
  let badImg : Finset (Fin d → ℤ) := M.biUnion fun m ↦
    (Fintype.piFinset fun j : Fin d ↦
      Finset.Ico ⌈(m j : ℝ) * L_q⌉ ⌈(m j + 1 : ℝ) * L_q⌉).filter fun z ↦
        ∃ j₀ : Fin d, (z j₀ : ℝ) < (m j₀ : ℝ) * L_q + W_col ∨
          (m j₀ + 1 : ℝ) * L_q - W_col < (z j₀ : ℝ)
  have hbad_image_sub : (A' \ A_good).image (fun a ↦ shift + T_ℤ a) ⊆ badImg := by
    intro z hz
    obtain ⟨a, ha_diff, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha_A', ha_not_good⟩ := Finset.mem_sdiff.mp ha_diff
    obtain ⟨ha_A, m, hmM, hm_cell⟩ := hA'_mem a ha_A'
    have ha_lat := mem_latticeCube.mp (hA_sub ha_A)
    obtain ⟨k, hk_nn, hk_in⟩ := exists_mem_intSubcube_of_nonneg hH_ge_one fun j ↦ (ha_lat j).1
    have hk_box : ∀ j, 0 ≤ k j ∧ k j < (N : ℤ) := fun j ↦
      ⟨hk_nn j, ((le_mul_of_one_le_right (hk_nn j) (by exact_mod_cast hH_ge_one)).trans
        (mem_intSubcube.mp hk_in j).1).trans_lt (ha_lat j).2⟩
    have hk_ltN : ∀ j, (k j : ℝ) * H < N := fun j ↦ by
      exact_mod_cast ((mem_intSubcube.mp hk_in j).1).trans_lt (ha_lat j).2
    have hnot_margin : ¬ ∀ y ∈ closedRealSubcube H k, ∀ j,
        (m j : ℝ) * L_q + ((H : ℝ) + 1) ≤ intEndToReal T_ℤ y j + (shift j : ℝ) ∧
          intEndToReal T_ℤ y j + (shift j : ℝ) ≤ (m j + 1 : ℝ) * L_q - ((H : ℝ) + 1) :=
      fun hok ↦ ha_not_good (Finset.mem_filter.mpr
        ⟨ha_A, k, hIK_mem k hk_box hk_ltN ⟨m, hmM, hok⟩, hk_in⟩)
    push Not at hnot_margin
    obtain ⟨y, hyk, j₀, hj₀⟩ := hnot_margin
    have ha_real : (fun j ↦ (a j : ℝ)) ∈ closedRealSubcube H k :=
      realSubcube_subset_closedRealSubcube k (mem_realSubcube_of_mem_intSubcube hk_in)
    have hdist_ay : ∀ j : Fin d, |(a j : ℝ) - y j| ≤ (H : ℝ) := fun j ↦ by
      have ha_j := mem_closedRealSubcube.mp ha_real j; have hy_j := mem_closedRealSubcube.mp hyk j
      have hstep : (k j + 1 : ℝ) * H = (k j : ℝ) * H + H := by ring
      rw [abs_sub_le_iff]; constructor <;> linarith
    have hT_diff : |(T_ℤ a j₀ : ℝ) - intEndToReal T_ℤ y j₀| ≤ (C_T : ℝ) * (H : ℝ) := by
      have h := intEndToReal_sub_abs_le T_ℤ hH_pos.le hdist_ay j₀
      rwa [intEndToReal_apply_int] at h
    have hT_abs := abs_le.mp hT_diff
    refine Finset.mem_biUnion.mpr ⟨m, hmM, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
      fun j ↦ Finset.mem_Ico.mpr ⟨Int.ceil_le.mpr (hm_cell j).1,
        Int.lt_ceil.mpr (hm_cell j).2⟩, ⟨j₀, ?_⟩⟩⟩
    by_cases hlow :
        intEndToReal T_ℤ y j₀ + (shift j₀ : ℝ) < (m j₀ : ℝ) * L_q + ((H : ℝ) + 1)
    · left; simp only [Pi.add_apply, Int.cast_add]; dsimp [W_col]; linarith
    · have hhigh := hj₀ (not_lt.mp hlow)
      right; simp only [Pi.add_apply, Int.cast_add]; dsimp [W_col]; linarith
  have h1 : ((A' \ A_good).card : ℝ) ≤ (badImg.card : ℝ) := by
    rw [← Finset.card_image_of_injective (A' \ A_good) ((add_right_injective shift).comp hT_inj)]
    exact_mod_cast Finset.card_le_card hbad_image_sub
  have h2 : (badImg.card : ℝ) ≤
      (M.card : ℝ) * ((d : ℝ) * (2 * (W_col + 1)) * (2 * L_q) ^ (d - 1)) := by
    have hu : (badImg.card : ℝ) ≤ ∑ m ∈ M, (((Fintype.piFinset fun j : Fin d ↦
        Finset.Ico ⌈(m j : ℝ) * L_q⌉ ⌈(m j + 1 : ℝ) * L_q⌉).filter fun z ↦
          ∃ j₀ : Fin d, (z j₀ : ℝ) < (m j₀ : ℝ) * L_q + W_col ∨
            (m j₀ + 1 : ℝ) * L_q - W_col < (z j₀ : ℝ)).card : ℝ) := by
      simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr Finset.card_biUnion_le
    exact hu.trans ((Finset.sum_le_sum fun m _ ↦
      card_collar_lattice_points_le hLq_ge_one hWcol_nn m).trans (by simp))
  have hM_card : (M.card : ℝ) ≤ (B : ℝ) ^ d := by
    have hM_sub : M ⊆ Fintype.piFinset fun _ : Fin d ↦ Finset.range B := fun m hm ↦
      Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr (hM_lt m hm j)
    exact_mod_cast (by simpa [Fintype.card_piFinset] using Finset.card_le_card hM_sub :
      M.card ≤ B ^ d)
  have hW_le : W_col + 1 ≤ ((C_T : ℝ) + 3) * (L_q / (M_sub : ℝ)) := by
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH_ge_one
    calc W_col + 1 = ((C_T : ℝ) + 1) * (H : ℝ) + 2 := by dsimp [W_col]; ring
      _ ≤ ((C_T : ℝ) + 3) * (H : ℝ) := by nlinarith
      _ ≤ ((C_T : ℝ) + 3) * (L_q / (M_sub : ℝ)) := by gcongr
  have hd1 : d = (d - 1) + 1 := by omega
  have hpow_Lq : (L_q / (M_sub : ℝ)) * L_q ^ (d - 1) = L_q ^ d / (M_sub : ℝ) := by
    conv_rhs => rw [hd1, pow_succ]
    ring
  have h2d : (2 : ℝ) * (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ d := by
    conv_rhs => rw [hd1, pow_succ']
  have hM_pos : (0 : ℝ) < M_sub := by exact_mod_cast hMsub_pos
  have h3 : (M.card : ℝ) * ((d : ℝ) * (2 * (W_col + 1)) * (2 * L_q) ^ (d - 1)) ≤
      ((2 ^ d : ℝ) * (d : ℝ) * ((C_T : ℝ) + 3) *
        (((2 * C_T + 1 : ℕ) : ℝ) ^ d) / (M_sub : ℝ)) * (N : ℝ) ^ d :=
    calc (M.card : ℝ) * ((d : ℝ) * (2 * (W_col + 1)) * (2 * L_q) ^ (d - 1))
        ≤ (B : ℝ) ^ d * ((d : ℝ) * (2 * (((C_T : ℝ) + 3) * (L_q / (M_sub : ℝ)))) *
            (2 * L_q) ^ (d - 1)) := by gcongr
      _ = (2 : ℝ) * (2 : ℝ) ^ (d - 1) * (d : ℝ) * ((C_T : ℝ) + 3) *
            (B : ℝ) ^ d * ((L_q / (M_sub : ℝ)) * L_q ^ (d - 1)) := by rw [mul_pow]; ring
      _ = (2 : ℝ) ^ d * (d : ℝ) * ((C_T : ℝ) + 3) * ((B : ℝ) * L_q) ^ d / (M_sub : ℝ) := by
          rw [h2d, hpow_Lq, mul_pow]; ring
      _ = ((2 ^ d : ℝ) * (d : ℝ) * ((C_T : ℝ) + 3) *
            (((2 * C_T + 1 : ℕ) : ℝ) ^ d) / (M_sub : ℝ)) * (N : ℝ) ^ d := by
          rw [hBLq, mul_pow]; ring
  calc ((A' \ A_good).card : ℝ) ≤ (badImg.card : ℝ) := h1
    _ ≤ (M.card : ℝ) * ((d : ℝ) * (2 * (W_col + 1)) * (2 * L_q) ^ (d - 1)) := h2
    _ ≤ ((2 ^ d : ℝ) * (d : ℝ) * ((C_T : ℝ) + 3) *
          (((2 * C_T + 1 : ℕ) : ℝ) ^ d) / (M_sub : ℝ)) * (N : ℝ) ^ d := h3
    _ ≤ ((2 ^ d : ℝ) * (d : ℝ) * ((C_T : ℝ) + 3) *
          (((2 * C_T + 1 : ℕ) : ℝ) ^ d) / (M_sub : ℝ)) * ((A.card : ℝ) / ε) :=
        mul_le_mul_of_nonneg_left hNd_le (by positivity)
    _ = ((2 ^ d : ℝ) * (d : ℝ) * ((C_T : ℝ) + 3) *
          (((2 * C_T + 1 : ℕ) : ℝ) ^ d) / (ε * (M_sub : ℝ))) * (A.card : ℝ) := by ring

end SubcubeHelpers

/-! ### 4. Lemma 4.3: Dense Subset of a Cube and Shifted Cube Corollary -/

section DenseSubset

/-- Nonsingular ambient-expansion version of **Lemma 4.3 (`lem:dense-subset`)**:
if `LinearMap.det (intEndToReal T_ℤ) ≠ 0`, then for every `ε, η > 0`, sufficiently large `N`
satisfies `((intEndToReal T_ℤ).dilateExpansion - η) * |A| ≤ |A + T_ℤ A|` for all `A ⊆ [0, N)^d`
with `|A| ≥ ε N^d`. -/
theorem lemma_dense_subset_dilateExpansion {d : ℕ} (hd : 1 ≤ d)
    (T_ℤ : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ))
    (hdet : LinearMap.det (intEndToReal T_ℤ) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ A : Finset (Fin d → ℤ), A ⊆ latticeCube d N →
        ε * (N : ℝ) ^ d ≤ (A.card : ℝ) →
        ((intEndToReal T_ℤ).dilateExpansion - η) * (A.card : ℝ) ≤
          ((Finset.sumDilate T_ℤ A).card : ℝ) := by
  classical
  intro η hη
  let T_ℝ := intEndToReal T_ℤ
  have hT_inj : Function.Injective T_ℤ := injective_of_det_intEndToReal_ne_zero T_ℤ hdet
  let H_T : ℝ := T_ℝ.dilateExpansion
  have hHT_ge : 1 ≤ H_T := LinearMap.one_le_dilateExpansion T_ℝ
  let C_T : ℕ := opInfBound T_ℤ
  let ε_q : ℝ := ε / ((2 * C_T + 1 : ℕ) : ℝ) ^ d
  have hεq_pos : 0 < ε_q := by positivity
  let C_bad : ℝ :=
    (2 ^ d : ℝ) * (d : ℝ) * ((C_T : ℝ) + 3) * (((2 * C_T + 1 : ℕ) : ℝ) ^ d)
  let C_vol : ℝ := (2 * ((C_T : ℝ) + 3)) ^ d
  let M_sub : ℕ := max (2 * C_T + 1) (Nat.ceil (2 * H_T * C_bad / (ε * η)) + 1)
  have hMsub_ge : 2 * C_T + 1 ≤ M_sub := le_max_left _ _
  have hMsub_pos : 0 < M_sub := by omega
  have hMsub_real : 2 * H_T * C_bad / (ε * η) ≤ (M_sub : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans (le_max_right (2 * C_T + 1) _))
  have hbad_eta : H_T * C_bad / (ε * (M_sub : ℝ)) ≤ η / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hMsub_real (by positivity : 0 ≤ ε * η)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul; linarith
  let K_δ : ℝ := H_T + 4 * (d : ℝ) * (M_sub : ℝ) * C_vol / ε
  have hKδ_pos : 0 < K_δ := by positivity
  let δ : ℝ := (η / 2) / K_δ
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨B₀, N₀_struct, hB₀, _, hstruct⟩ := structural_dense_cube_large hd hεq_pos hδ_pos
  refine ⟨max N₀_struct (B₀ * M_sub), fun N hN A hA_sub hA_card ↦ ?_⟩
  have hN_ge_struct : N₀_struct ≤ N := (le_max_left _ _).trans hN
  have hN_ge_BM : B₀ * M_sub ≤ N := (le_max_right _ _).trans hN
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.mul_pos hB₀ hMsub_pos) hN_ge_BM
  let N_q : ℕ := (2 * C_T + 1) * N
  have hNq_ge : N₀_struct ≤ N_q := hN_ge_struct.trans (Nat.le_mul_of_pos_left N (by omega))
  let shift : Fin d → ℤ := fun _ ↦ (C_T : ℤ) * (N : ℤ)
  let A_img : Finset (Fin d → ℤ) := shift +ᵥ A.image T_ℤ
  have hAimg_sub : A_img ⊆ latticeCube d N_q := by
    intro z hz; obtain ⟨w, hw, rfl⟩ := Finset.mem_vadd_finset.mp hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw; refine mem_latticeCube.mpr fun j ↦ ?_
    have hab := abs_le.mp (intEnd_abs_le T_ℤ (hA_sub ha) j)
    refine ⟨by change 0 ≤ (C_T : ℤ) * N + T_ℤ a j; linarith, ?_⟩
    change (C_T : ℤ) * N + T_ℤ a j < ((2 * C_T + 1) * N : ℕ); push_cast
    linarith [show (1 : ℤ) ≤ N from by exact_mod_cast hN_pos]
  have hAimg_card : A_img.card = A.card := by
    rw [card_vadd_finset_eq, Finset.card_image_of_injective A hT_inj]
  have hAimg_dense : ε_q * (N_q : ℝ) ^ d ≤ (A_img.card : ℝ) := by
    rw [hAimg_card]
    have hpow_eq : ε_q * (N_q : ℝ) ^ d = ε * (N : ℝ) ^ d := by
      dsimp [ε_q, N_q]; push_cast; rw [mul_pow]
      have hne : ((2 * (C_T : ℝ) + 1) ^ d) ≠ 0 := by positivity
      field_simp [hne]
    rwa [hpow_eq]
  obtain ⟨B, hB1, hB_le, M, hM_lt, hA'img_card, hdense⟩ :=
    hstruct N_q hNq_ge A_img hAimg_sub hAimg_dense
  let L_q : ℝ := (N_q : ℝ) / B
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB1
  have hLq_ge_Msub : (M_sub : ℝ) ≤ L_q := by
    have h1 : (B : ℝ) * (M_sub : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right M_sub hB_le).trans hN_ge_BM
    have h2 : (N : ℝ) ≤ (N_q : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left N (by omega)
    exact (le_div_iff₀ hB_pos).mpr (by linarith)
  have hLq_ge_one : 1 ≤ L_q := (by exact_mod_cast hMsub_pos : (1 : ℝ) ≤ M_sub).trans hLq_ge_Msub
  let H : ℕ := Nat.floor (L_q / M_sub)
  have hH_ge_one : 1 ≤ H := Nat.succ_le_of_lt
    (Nat.floor_pos.mpr ((one_le_div (by exact_mod_cast hMsub_pos)).mpr hLq_ge_Msub))
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH_ge_one
  have hH_le_Lq : (H : ℝ) ≤ L_q / M_sub := Nat.floor_le (by positivity)
  have hLq_div_H : L_q / (H : ℝ) ≤ 2 * (M_sub : ℝ) := by
    have hfl := Nat.lt_floor_add_one (L_q / M_sub)
    have hlt : L_q / (M_sub : ℝ) < 2 * (H : ℝ) := by
      linarith [hH_pos, (by exact_mod_cast hH_ge_one : (1 : ℝ) ≤ H)]
    have hM_ne : (M_sub : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMsub_pos.ne'
    rw [div_le_iff₀ hH_pos]
    calc L_q = (L_q / M_sub) * M_sub := by field_simp [hM_ne]
      _ ≤ (2 * (H : ℝ)) * M_sub := mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg _)
      _ = 2 * (M_sub : ℝ) * (H : ℝ) := by ring
  have hH_le_N : (H : ℝ) ≤ N := by
    have hB_ge1 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
    have h1 : L_q / (M_sub : ℝ) ≤ ((2 * C_T + 1 : ℕ) : ℝ) * N / (1 * (M_sub : ℝ)) := by
      dsimp [L_q, N_q]; push_cast; rw [div_div]
      exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) (Nat.cast_nonneg N))
        (mul_pos one_pos (by exact_mod_cast hMsub_pos))
        (mul_le_mul_of_nonneg_right hB_ge1 (Nat.cast_nonneg M_sub))
    have h2 : ((2 * C_T + 1 : ℕ) : ℝ) * N / (1 * (M_sub : ℝ)) ≤ N := by
      rw [one_mul, div_le_iff₀ (by exact_mod_cast hMsub_pos)]
      calc ((2 * C_T + 1 : ℕ) : ℝ) * N ≤ (M_sub : ℝ) * N :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hMsub_ge) (Nat.cast_nonneg _)
        _ = N * (M_sub : ℝ) := mul_comm _ _
    exact hH_le_Lq.trans (h1.trans h2)
  let A' : Finset (Fin d → ℤ) := A.filter (fun a ↦ shift + T_ℤ a ∈ cellFilter N_q B M A_img)
  have hA'_card : (1 - δ) * (A.card : ℝ) ≤ (A'.card : ℝ) := by
    have himg_eq : (A'.image fun a ↦ shift + T_ℤ a) = cellFilter N_q B M A_img := by
      ext z; simp only [Finset.mem_image, Finset.mem_filter, A']; constructor
      · rintro ⟨a, ⟨_, ha_cell⟩, rfl⟩; exact ha_cell
      · intro hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_vadd_finset.mp (cellFilter_subset N_q B M A_img hz)
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw; exact ⟨a, ⟨ha, hz⟩, rfl⟩
    have hinj_shift : Function.Injective (fun a ↦ shift + T_ℤ a) :=
      (add_right_injective shift).comp hT_inj
    rw [← Finset.card_image_of_injective A' hinj_shift, himg_eq, ← hAimg_card]
    exact hA'img_card
  let K_box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Ico 0 (N : ℤ)
  let I_K : Finset (Fin d → ℤ) := K_box.filter fun k ↦
    (∀ j, (k j : ℝ) * H < N) ∧
    ∃ m ∈ M, ∀ y ∈ closedRealSubcube H k, ∀ j,
      (m j : ℝ) * L_q + ((H : ℝ) + 1) ≤ T_ℝ y j + (shift j : ℝ) ∧
        T_ℝ y j + (shift j : ℝ) ≤ (m j + 1 : ℝ) * L_q - ((H : ℝ) + 1)
  let K : Set (Fin d → ℝ) := ⋃ k ∈ I_K, closedRealSubcube H k
  have hK_comp : IsCompact K := I_K.isCompact_biUnion fun k _ ↦ isCompact_closedRealSubcube k
  let R_bound : ℤ := ((C_T : ℤ) + 3) * (N : ℤ)
  let I_R : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-R_bound) R_bound
  let c_err : ℝ := (d : ℝ) * (2 * (δ * L_q) / (H : ℝ))
  have hK_box_bound : ∀ x ∈ K, ∀ j, 0 ≤ x j ∧ x j < (N : ℝ) + H := by
    intro x hx j; simp only [K, Set.mem_iUnion, exists_prop] at hx
    obtain ⟨k, hkI, hxk⟩ := hx
    have hk_j0 : (0 : ℤ) ≤ k j :=
      (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hkI).1 j)).1
    have hk_ltN : (k j : ℝ) * H < N := (Finset.mem_filter.mp hkI).2.1 j
    have hxj := mem_closedRealSubcube.mp hxk j
    have : (0 : ℝ) ≤ (k j : ℝ) * H := mul_nonneg (by exact_mod_cast hk_j0) hH_pos.le
    have : (k j + 1 : ℝ) * H = (k j : ℝ) * H + H := by ring
    exact ⟨by linarith [hxj.1], by linarith [hxj.2]⟩
  have hTy_bound : ∀ y ∈ K, ∀ j,
      -((C_T : ℝ) * N) ≤ T_ℝ y j ∧ T_ℝ y j ≤ ((C_T : ℝ) + 1) * N := by
    intro y hy j; simp only [K, Set.mem_iUnion, exists_prop] at hy
    obtain ⟨k', hk'I, hyk'⟩ := hy
    obtain ⟨m, hmM, hm_margin⟩ := (Finset.mem_filter.mp hk'I).2.2
    have hmy := hm_margin y hyk' j
    have hm0 : (0 : ℝ) ≤ (m j : ℝ) * L_q := mul_nonneg (Nat.cast_nonneg _) (by positivity)
    have hm1 : (m j + 1 : ℝ) * L_q ≤ (N_q : ℝ) := by
      have hm_le : (m j : ℝ) + 1 ≤ B := by exact_mod_cast hM_lt m hmM j
      calc (m j + 1 : ℝ) * L_q ≤ B * L_q := mul_le_mul_of_nonneg_right hm_le (by positivity)
        _ = (N_q : ℝ) := by dsimp [L_q]; field_simp [hB_pos.ne']
    have hsh : (shift j : ℝ) = (C_T : ℝ) * N := by simp [shift]
    have hNqR : (N_q : ℝ) = (2 * (C_T : ℝ) + 1) * N := by dsimp [N_q]; push_cast; ring
    constructor <;> linarith
  have hKT_sub_I_R : ∀ z ∈ K + T_ℝ '' K, ∃ r ∈ I_R, z ∈ realSubcube H r := by
    rintro z ⟨x, hxK, _, ⟨y, hyK, rfl⟩, rfl⟩
    obtain ⟨r, hzr⟩ := exists_mem_realSubcube hH_ge_one (x + T_ℝ y)
    refine ⟨r, Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ?_, hzr⟩
    have hx_j := hK_box_bound x hxK j; have hy_j := hTy_bound y hyK j
    have hz_j : (r j : ℝ) * H ≤ x j + T_ℝ y j ∧ x j + T_ℝ y j < (r j + 1 : ℝ) * H :=
      mem_realSubcube.mp hzr j
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH_ge_one
    have hr_high : (r j : ℝ) * H < (R_bound : ℝ) * H := by
      have hR_le : ((C_T : ℝ) + 3) * N ≤ (R_bound : ℝ) * H := by
        dsimp [R_bound]; push_cast; nlinarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
      linarith
    constructor
    · have h1 : -(R_bound : ℝ) * H < (r j + 1 : ℝ) * H := by
        have hR_ge : (C_T : ℝ) * N ≤ (R_bound : ℝ) * H := by
          dsimp [R_bound]; push_cast; nlinarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
        linarith
      have h3 : -R_bound < r j + 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 hH_pos.le
      omega
    · have h3 : r j < R_bound := by exact_mod_cast lt_of_mul_lt_mul_right hr_high hH_pos.le
      omega
  let f := subcubeDensity H I_K A
  let h₁ := subcubeDensity H I_R (Finset.sumDilate T_ℤ A)
  let h : (Fin d → ℝ) → ℝ := fun z ↦ h₁ z + c_err
  have hclaim : ∀ x ∈ K, ∀ y ∈ K, f x ≤ h (x + T_ℝ y) :=
    dense_box_pointwise_claim hd hH_ge_one T_ℤ A shift A_img
      (fun z hz ↦ by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_vadd_finset.mp hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw; exact ⟨y, hy, rfl⟩)
      (zero_le_one.trans hLq_ge_one) hδ_pos.le
      (fun m hm x hx ↦ by
        obtain ⟨z', hz'c, _, hz'd⟩ := hdense m hm x hx
        exact ⟨z', cellFilter_subset N_q B M A_img hz'c, hz'd⟩)
      (fun k hkI ↦ (Finset.mem_filter.mp hkI).2.2) rfl hKT_sub_I_R
  have hKT_comp : IsCompact (K + T_ℝ '' K) :=
    hK_comp.add (hK_comp.image T_ℝ.continuous_of_finiteDimensional)
  have hh1_int : IntegrableOn h₁ (K + T_ℝ '' K) :=
    integrableOn_subcubeDensity H I_R (Finset.sumDilate T_ℤ A) hKT_comp.measure_lt_top.ne
  have hh_int : IntegrableOn h (K + T_ℝ '' K) :=
    hh1_int.add (integrableOn_const (C := c_err) (hC := eNorm_ne_top)
      (hs := hKT_comp.measure_lt_top.ne))
  have hc_err_nn : 0 ≤ c_err := mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (mul_nonneg two_pos.le (mul_nonneg hδ_pos.le (by linarith))) hH_pos.le)
  have h_ineq := lemma_density_functions_inequality T_ℝ hK_comp
    (integrableOn_subcubeDensity H I_K A hK_comp.measure_lt_top.ne) hh_int
    (fun x _ ↦ subcubeDensity_nonneg _ _ _ x)
    (fun z _ ↦ add_nonneg (subcubeDensity_nonneg _ _ _ z) hc_err_nn) hclaim
  have h_int_f : ∫ x in K, f x = ∑ k ∈ I_K, ((A.filter (· ∈ intSubcube H k)).card : ℝ) :=
    setIntegral_subcubeDensity_eq hH_ge_one I_K A hK_comp.measure_lt_top.ne
      (fun k hkI x hx ↦ Set.mem_biUnion hkI (realSubcube_subset_closedRealSubcube k hx))
  have h_int_h1 : ∫ z in K + T_ℝ '' K, h₁ z ≤ ((Finset.sumDilate T_ℤ A).card : ℝ) :=
    setIntegral_subcubeDensity_le hH_ge_one I_R (Finset.sumDilate T_ℤ A) hKT_comp.measure_lt_top.ne
  have hvol_KT : volume.real (K + T_ℝ '' K) ≤ C_vol * (N : ℝ) ^ d :=
    volume_real_sum_image_le T_ℝ hK_box_bound hH_le_N hTy_bound
  have hc_err_le : c_err ≤ 4 * (d : ℝ) * (M_sub : ℝ) * δ := by
    calc c_err = (d : ℝ) * (2 * δ * (L_q / (H : ℝ))) := by dsimp [c_err]; ring
      _ ≤ (d : ℝ) * (2 * δ * (2 * (M_sub : ℝ))) := by gcongr
      _ = 4 * (d : ℝ) * (M_sub : ℝ) * δ := by ring
  have hNd_le : (N : ℝ) ^ d ≤ (A.card : ℝ) / ε := (le_div_iff₀ hε).mpr (by linarith)
  have h_int_h_le : ∫ z in K + T_ℝ '' K, h z ≤
      ((Finset.sumDilate T_ℤ A).card : ℝ) +
        (4 * (d : ℝ) * (M_sub : ℝ) * C_vol / ε) * δ * (A.card : ℝ) := by
    have hadd : ∫ z in K + T_ℝ '' K, (h₁ z + c_err) =
        (∫ z in K + T_ℝ '' K, h₁ z) + ∫ _ in K + T_ℝ '' K, c_err :=
      integral_add hh1_int (integrableOn_const (C := c_err) (hC := eNorm_ne_top)
        (hs := hKT_comp.measure_lt_top.ne))
    have hprod_le : volume.real (K + T_ℝ '' K) * c_err ≤
        (4 * (d : ℝ) * (M_sub : ℝ) * C_vol / ε) * δ * (A.card : ℝ) :=
      calc volume.real (K + T_ℝ '' K) * c_err
          ≤ (C_vol * (N : ℝ) ^ d) * (4 * (d : ℝ) * (M_sub : ℝ) * δ) :=
            mul_le_mul hvol_KT hc_err_le hc_err_nn (by positivity)
        _ = (4 * (d : ℝ) * (M_sub : ℝ) * C_vol) * δ * (N : ℝ) ^ d := by ring
        _ ≤ (4 * (d : ℝ) * (M_sub : ℝ) * C_vol) * δ * ((A.card : ℝ) / ε) := by gcongr
        _ = (4 * (d : ℝ) * (M_sub : ℝ) * C_vol / ε) * δ * (A.card : ℝ) := by ring
    change ∫ z in K + T_ℝ '' K, (h₁ z + c_err) ≤ _
    rw [hadd, setIntegral_const, smul_eq_mul]; linarith
  let A_good : Finset (Fin d → ℤ) := A.filter (fun a ↦ ∃ k ∈ I_K, a ∈ intSubcube H k)
  have hAgood_eq : (A_good.card : ℝ) = ∑ k ∈ I_K, ((A.filter (· ∈ intSubcube H k)).card : ℝ) := by
    have hbi : A_good = I_K.biUnion (fun k ↦ A.filter (· ∈ intSubcube H k)) := by
      ext a; simp only [A_good, Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨ha, k, hkI, hak⟩ ↦ ⟨k, hkI, ha, hak⟩,
        fun ⟨k, hkI, ha, hak⟩ ↦ ⟨ha, k, hkI, hak⟩⟩
    rw [hbi, Finset.card_biUnion]
    · push_cast; rfl
    · intro k₁ _ k₂ _ hne
      exact Finset.disjoint_filter.mpr fun a _ h1 h2 ↦ Finset.disjoint_left.mp
        (intSubcube_pairwiseDisjoint hH_ge_one (Set.mem_univ k₁) (Set.mem_univ k₂) hne) h1 h2
  have hBLq : (B : ℝ) * L_q = ((2 * C_T + 1 : ℕ) : ℝ) * (N : ℝ) := by
    dsimp [L_q, N_q]; push_cast; field_simp [hB_pos.ne']
  have hbad_card : ((A' \ A_good).card : ℝ) ≤ (C_bad / (ε * (M_sub : ℝ))) * (A.card : ℝ) :=
    card_collar_sdiff_le hd hH_ge_one hMsub_pos hB_pos T_ℤ hT_inj hLq_ge_one hH_le_Lq hBLq
      hA_sub hNd_le shift hM_lt
      (fun a ha ↦ by
        obtain ⟨ha_A, ha_cell⟩ := Finset.mem_filter.mp ha
        obtain ⟨_, m, hmM, hm_cell⟩ := mem_cellFilter.mp ha_cell
        exact ⟨ha_A, m, hmM, fun j ↦ mem_subcubeCell.mp hm_cell j⟩)
      I_K
      (fun k hk_box hk_ltN hk_margin ↦
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
          Finset.mem_Ico.mpr (hk_box j), hk_ltN, hk_margin⟩)
  have h_int_f_ge : (1 - δ - C_bad / (ε * (M_sub : ℝ))) * (A.card : ℝ) ≤ ∫ x in K, f x := by
    have hsub : A' ⊆ A_good ∪ (A' \ A_good) := fun a ha ↦
      if hg : a ∈ A_good then Finset.mem_union_left _ hg
      else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, hg⟩)
    have hreal : (A'.card : ℝ) ≤ (A_good.card : ℝ) + ((A' \ A_good).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    linarith
  have h1 : H_T * (1 - δ - C_bad / (ε * (M_sub : ℝ))) * (A.card : ℝ) ≤ H_T * ∫ x in K, f x := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h_int_f_ge (zero_le_one.trans hHT_ge)
  have hKδ_eq : K_δ * δ = η / 2 := by dsimp [δ]; exact mul_div_cancel₀ _ hKδ_pos.ne'
  have hfinal_coeff : (H_T - η) * (A.card : ℝ) ≤
      (H_T * (1 - δ - C_bad / (ε * (M_sub : ℝ))) -
        (4 * (d : ℝ) * (M_sub : ℝ) * C_vol / ε) * δ) * (A.card : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hid : H_T * (1 - δ - C_bad / (ε * (M_sub : ℝ))) -
        (4 * (d : ℝ) * (M_sub : ℝ) * C_vol / ε) * δ =
        H_T - H_T * C_bad / (ε * (M_sub : ℝ)) - K_δ * δ := by dsimp [K_δ]; ring
    rw [hid, hKδ_eq]; linarith
  change (H_T - η) * (A.card : ℝ) ≤ ((Finset.sumDilate T_ℤ A).card : ℝ)
  linarith [h1, h_ineq, h_int_h_le, hfinal_coeff]

/-- **Lemma 4.3 (`lem:dense-subset`)**: for every `d ≥ 1`, integer endomorphism `T_ℤ`, and
`ε, η > 0`, sufficiently large `N` satisfies `(h_circ - η) * |A| ≤ |A + T_ℤ A|` for all
`A ⊆ [0, N)^d` with `|A| ≥ ε N^d`, where
`(h_circ : WithTop ℝ) = (intEndToReal T_ℤ).circDilateExpansion`. -/
theorem lemma_dense_subset {d : ℕ} (hd : 1 ≤ d)
    (T_ℤ : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ))
    {h_circ : ℝ} (hh : (h_circ : WithTop ℝ) = (intEndToReal T_ℤ).circDilateExpansion)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ A : Finset (Fin d → ℤ), A ⊆ latticeCube d N →
        ε * (N : ℝ) ^ d ≤ (A.card : ℝ) →
        (h_circ - η) * (A.card : ℝ) ≤ ((Finset.sumDilate T_ℤ A).card : ℝ) := by
  intro η hη
  by_cases hdet : LinearMap.det (intEndToReal T_ℤ) = 0
  · refine ⟨1, fun N hN A _hA_sub hA_card ↦ ?_⟩
    have hh1 : h_circ = 1 := WithTop.coe_injective <| by
      rw [hh, circDilateExpansion_eq_one_of_det_eq_zero T_ℤ hdet]; rfl
    have hA_pos : (0 : ℝ) < A.card :=
      lt_of_lt_of_le (mul_pos hε (pow_pos (Nat.cast_pos.mpr (by omega)) d)) hA_card
    have hcard_le : (A.card : ℝ) ≤ ((Finset.sumDilate T_ℤ A).card : ℝ) := by
      exact_mod_cast Finset.card_le_card_sumDilate T_ℤ (Finset.card_pos.mp (Nat.cast_pos.mp hA_pos))
    exact le_trans (by rw [hh1]; nlinarith [show (0 : ℝ) ≤ A.card from Nat.cast_nonneg _])
      hcard_le
  · obtain ⟨N₀, hN₀⟩ := lemma_dense_subset_dilateExpansion hd T_ℤ hdet hε η hη
    refine ⟨N₀, fun N hN A hA_sub hA_card ↦ ?_⟩
    have hle_exp : h_circ ≤ (intEndToReal T_ℤ).dilateExpansion := by
      rw [← WithTop.coe_le_coe, hh]
      exact LinearMap.circDilateExpansion_le_dilateExpansion_of_extends hd T_ℤ (intEndToReal T_ℤ)
        (intEndToReal_apply_int T_ℤ)
    have h1 : (h_circ - η) * (A.card : ℝ) ≤
        ((intEndToReal T_ℤ).dilateExpansion - η) * (A.card : ℝ) := by gcongr
    exact h1.trans (hN₀ N hN A hA_sub hA_card)

/-- Centered shifted-box corollary of **Lemma 4.3 (`lem:dense-subset`)**:
for any `A ⊆ [-L₀, L₀]^d` with `|A| ≥ ε (2 L₀ + 1)^d` and `L₀` sufficiently large,
`(h_circ - η) * |A| ≤ |A + T_ℤ A|`. -/
theorem lemma_dense_shifted_cube {d : ℕ} (hd : 1 ≤ d)
    (T_ℤ : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ))
    {h_circ : ℝ} (hh : (h_circ : WithTop ℝ) = (intEndToReal T_ℤ).circDilateExpansion)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ η : ℝ, 0 < η → ∃ L_min : ℕ, ∀ L₀ : ℕ, L_min ≤ L₀ →
      ∀ A : Finset (Fin d → ℤ), (∀ a ∈ A, ∀ j : Fin d, |a j| ≤ (L₀ : ℤ)) →
        ε * ((2 * L₀ + 1 : ℕ) : ℝ) ^ d ≤ (A.card : ℝ) →
        (h_circ - η) * (A.card : ℝ) ≤ ((Finset.sumDilate T_ℤ A).card : ℝ) := by
  classical
  intro η hη
  obtain ⟨N₀, hN₀⟩ := lemma_dense_subset hd T_ℤ hh hε η hη
  refine ⟨N₀, fun L₀ hL₀ A hA_bound hA_card ↦ ?_⟩
  let v : Fin d → ℤ := fun _ ↦ (L₀ : ℤ)
  have hAshift_sub : v +ᵥ A ⊆ latticeCube d (2 * L₀ + 1) := fun x hx ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_vadd_finset.mp hx
    refine mem_latticeCube.mpr fun j ↦ ?_
    have hab := abs_le.mp (hA_bound a ha j)
    change 0 ≤ (L₀ : ℤ) + a j ∧ (L₀ : ℤ) + a j < ((2 * L₀ + 1 : ℕ) : ℤ)
    push_cast; constructor <;> linarith
  have hcard_shift : (v +ᵥ A).card = A.card := card_vadd_finset_eq v A
  have hsum_shift : (Finset.sumDilate T_ℤ (v +ᵥ A)).card = (Finset.sumDilate T_ℤ A).card :=
    card_sumDilate_vadd (fun x y ↦ T_ℤ.map_add x y) v A
  have hres := hN₀ (2 * L₀ + 1) (by omega) (v +ᵥ A) hAshift_sub (by rwa [hcard_shift])
  rwa [hcard_shift, hsum_shift] at hres

end DenseSubset

end Papers.arxiv_2311_09399
