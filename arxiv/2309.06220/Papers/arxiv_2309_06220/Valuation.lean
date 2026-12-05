module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Fisher, Mengzhen Liu, "Minimisation of
   2-coverings of genus 2 Jacobians", arXiv:2309.06220, https://arxiv.org/abs/2309.06220, DOI:
   https://doi.org/10.1007/s00229-024-01602-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.AddGroupWithTop
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Papers.arxiv_2309_06220.QuadraticForms
public import Papers.arxiv_2309_06220.WeightCases
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
public import TauCeti.RingTheory.Valuation.Discrete.Order

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Basic

/-!
# Discrete Valuations, Operations 1–3, Weight Admissibility, and Case Reduction

DVR valuation infrastructure, polynomial determinant bounds, Operations 1–3, admissibility, Smith
normal form factorization, duality, and 8-case reduction from Fisher–Liu (`arXiv:2309.06220`,
Sections 2, 4, 5), proved under standard Lean axioms in `namespace Papers.«arxiv-2309.06220»`.
Source discrepancies: None.
-/
public section
namespace Papers.arxiv_2309_06220
open scoped Matrix Polynomial
/-! ### 1. Totalized-Safe Discrete Valuation on `K` -/
section ValK

/-- Totalized-safe discrete valuation `K → WithTop ℤ` attached to a DVR `𝒪` (`0 ↦ ⊤`). -/
noncomputable def valK (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (x : K) : WithTop ℤ :=
  @ite _ (x = 0) (Classical.propDecidable _) ⊤
    (Valuation.ord ((IsDiscreteValuationRing.maximalIdeal 𝒪).valuation K) x : ℤ)

variable (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]

theorem valK_def (x : K) : valK 𝒪 x = @ite _ (x = 0) (Classical.propDecidable _) (⊤ : WithTop ℤ)
    (Valuation.ord ((IsDiscreteValuationRing.maximalIdeal 𝒪).valuation K) x : ℤ) := by rfl
theorem valK_of_ne_zero {x : K} (hx : x ≠ 0) : valK 𝒪 x =
    (Valuation.ord ((IsDiscreteValuationRing.maximalIdeal 𝒪).valuation K) x : ℤ) := by
  rw [valK_def]; split_ifs <;> [contradiction; rfl]
@[simp] theorem valK_zero : valK 𝒪 (0 : K) = ⊤ := by
  rw [valK_def]; split_ifs <;> [rfl; contradiction]
@[simp] theorem valK_eq_top_iff {x : K} : valK 𝒪 x = ⊤ ↔ x = 0 :=
  ⟨fun h ↦ by_contra fun hx ↦ WithTop.coe_ne_top (valK_of_ne_zero 𝒪 hx ▸ h),
    fun h ↦ h ▸ valK_zero 𝒪⟩
theorem valK_ne_top_iff {x : K} : valK 𝒪 x ≠ ⊤ ↔ x ≠ 0 := (valK_eq_top_iff 𝒪).not
@[simp] theorem valK_one : valK 𝒪 (1 : K) = 0 := by
  rw [valK_of_ne_zero 𝒪 one_ne_zero, Valuation.ord_one, WithTop.coe_zero]
@[simp] theorem valK_neg (x : K) : valK 𝒪 (-x) = valK 𝒪 x := by
  by_cases hx : x = 0; · subst hx; simp
  rw [valK_of_ne_zero 𝒪 (neg_ne_zero.mpr hx), valK_of_ne_zero 𝒪 hx, Valuation.ord_neg]
private theorem maxIdeal_val_ne_zero {x : K} (hx : x ≠ 0) :
    ((IsDiscreteValuationRing.maximalIdeal 𝒪).valuation K) x ≠ 0 :=
  ((IsDiscreteValuationRing.maximalIdeal 𝒪).valuation K).ne_zero_iff.mpr hx
private theorem algebraMap_ne_zero' {R L : Type*} [CommRing R] [Field L] [Algebra R L]
    [IsFractionRing R L] {a : R} (ha : a ≠ 0) : algebraMap R L a ≠ 0 :=
  (map_ne_zero_iff (algebraMap R L) (IsFractionRing.injective R L)).mpr ha
theorem valK_mul (x y : K) : valK 𝒪 (x * y) = valK 𝒪 x + valK 𝒪 y := by
  by_cases hx : x = 0; · subst hx; simp
  by_cases hy : y = 0; · subst hy; simp
  rw [valK_of_ne_zero 𝒪 (mul_ne_zero hx hy), valK_of_ne_zero 𝒪 hx, valK_of_ne_zero 𝒪 hy,
    ← WithTop.coe_add, WithTop.coe_inj]
  exact Valuation.ord_mul _ (maxIdeal_val_ne_zero 𝒪 hx) (maxIdeal_val_ne_zero 𝒪 hy)
@[simp] theorem valK_inv (x : K) : valK 𝒪 x⁻¹ = -valK 𝒪 x := by
  by_cases hx : x = 0; · subst hx; simp
  rw [valK_of_ne_zero 𝒪 (inv_ne_zero hx), valK_of_ne_zero 𝒪 hx, Valuation.ord_inv,
    WithTop.LinearOrderedAddCommGroup.coe_neg]
theorem valK_pow (x : K) (n : ℕ) : valK 𝒪 (x ^ n) = n • valK 𝒪 x := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, valK_mul, ih, succ_nsmul]
theorem valK_zpow (x : K) (n : ℤ) : valK 𝒪 (x ^ n) = n • valK 𝒪 x := by
  cases n <;> [simp [valK_pow]; rw [zpow_negSucc, valK_inv, valK_pow, negSucc_zsmul]]
theorem valK_add_ge_min (x y : K) : min (valK 𝒪 x) (valK 𝒪 y) ≤ valK 𝒪 (x + y) := by
  by_cases hx : x = 0; · subst hx; simp
  by_cases hy : y = 0; · subst hy; simp
  by_cases hxy : x + y = 0; · rw [hxy, valK_zero]; exact le_top
  rw [valK_of_ne_zero 𝒪 hx, valK_of_ne_zero 𝒪 hy, valK_of_ne_zero 𝒪 hxy,
    ← WithTop.coe_min, WithTop.coe_le_coe]
  exact Valuation.min_ord_le_ord_add _ (maxIdeal_val_ne_zero 𝒪 hxy)
theorem le_valK_sum {ι : Type*} (s : Finset ι) (f : ι → K) {m : WithTop ℤ}
    (h : ∀ i ∈ s, m ≤ valK 𝒪 (f i)) : m ≤ valK 𝒪 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact le_trans (le_min (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))) (valK_add_ge_min 𝒪 _ _)
theorem valK_add_eq_left_of_lt {x y : K} (h : valK 𝒪 x < valK 𝒪 y) :
    valK 𝒪 (x + y) = valK 𝒪 x := by
  have hx : x ≠ 0 := fun hx0 ↦ not_top_lt (by rwa [hx0, valK_zero] at h)
  by_cases hy : y = 0; · subst hy; simp
  have hxy : x + y ≠ 0 :=
    fun h0 ↦ lt_irrefl _ (by rwa [eq_neg_of_add_eq_zero_right h0, valK_neg] at h)
  rw [valK_of_ne_zero 𝒪 hx, valK_of_ne_zero 𝒪 hy, WithTop.coe_lt_coe] at h
  rw [valK_of_ne_zero 𝒪 hxy, valK_of_ne_zero 𝒪 hx, WithTop.coe_inj,
    Valuation.ord_add_eq_min_of_ord_ne _ (maxIdeal_val_ne_zero 𝒪 hx)
      (maxIdeal_val_ne_zero 𝒪 hy) h.ne, min_eq_left h.le]
theorem valK_algebraMap_pi {π : 𝒪} (hπ : Irreducible π) : valK 𝒪 (algebraMap 𝒪 K π) = 1 := by
  rw [valK_of_ne_zero 𝒪 (algebraMap_ne_zero' hπ.ne_zero (R := 𝒪) (L := K)), Valuation.ord_def,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ hπ.ne_zero hπ.maximalIdeal_eq,
    WithZero.log_exp, neg_neg, WithTop.coe_one]
theorem valK_algebraMap_unit (u : 𝒪ˣ) : valK 𝒪 (algebraMap 𝒪 K u) = 0 := by
  rw [valK_of_ne_zero 𝒪 (algebraMap_ne_zero' u.ne_zero (R := 𝒪) (L := K)), Valuation.ord_def,
    (IsDiscreteValuationRing.maximalIdeal 𝒪).valuation_eq_one_iff_notMem.mpr
      (IsLocalRing.notMem_maximalIdeal.mpr u.isUnit),
    WithZero.log_one, neg_zero, WithTop.coe_zero]
private lemma ord_ge_iff_val_le {x : K} (hx : x ≠ 0) (n : ℤ) :
    n ≤ Valuation.ord ((IsDiscreteValuationRing.maximalIdeal 𝒪).valuation K) x ↔
      ((IsDiscreteValuationRing.maximalIdeal 𝒪).valuation K) x ≤ WithZero.exp (-n) := by
  rw [Valuation.valuation_eq_exp_neg_ord _ (maxIdeal_val_ne_zero 𝒪 hx), WithZero.exp_le_exp]
  omega
theorem valK_algebraMap_nonneg (a : 𝒪) : 0 ≤ valK 𝒪 (algebraMap 𝒪 K a) := by
  by_cases ha : a = 0; · subst ha; simp
  have hne := algebraMap_ne_zero' ha (R := 𝒪) (L := K)
  rw [valK_of_ne_zero 𝒪 hne, ← WithTop.coe_zero, WithTop.coe_le_coe, ord_ge_iff_val_le 𝒪 hne 0,
    neg_zero, WithZero.exp_zero]
  exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one (K := K) _ a
theorem valK_nonneg_iff_mem_range {x : K} :
    (0 : WithTop ℤ) ≤ valK 𝒪 x ↔ ∃ a : 𝒪, algebraMap 𝒪 K a = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ valK_algebraMap_nonneg 𝒪 a⟩
  by_cases hx0 : x = 0; · exact ⟨0, by simp [hx0]⟩
  rw [valK_of_ne_zero 𝒪 hx0, ← WithTop.coe_zero, WithTop.coe_le_coe, ord_ge_iff_val_le 𝒪 hx0 0,
    neg_zero, WithZero.exp_zero] at hx
  exact IsDiscreteValuationRing.exists_lift_of_le_one hx
theorem valK_ge_nat_iff_pow_dvd {π : 𝒪} (hπ : Irreducible π) (n : ℕ) (a : 𝒪) :
    (n : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K a) ↔ π ^ n ∣ a := by
  by_cases ha : a = 0; · subst ha; simp
  have hne := algebraMap_ne_zero' ha (R := 𝒪) (L := K)
  rw [valK_of_ne_zero 𝒪 hne, ← WithTop.coe_natCast, WithTop.coe_le_coe, ord_ge_iff_val_le 𝒪 hne n,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem]
  change a ∈ IsLocalRing.maximalIdeal 𝒪 ^ n ↔ π ^ n ∣ a
  rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
theorem valK_pos_iff_pi_dvd {π : 𝒪} (hπ : Irreducible π) (a : 𝒪) :
    (1 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K a) ↔ π ∣ a := by
  simpa using valK_ge_nat_iff_pow_dvd 𝒪 hπ 1 a
theorem valK_pos_iff_residue_eq_zero (a : 𝒪) :
    (1 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K a) ↔ IsLocalRing.residue 𝒪 a = 0 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  rw [valK_pos_iff_pi_dvd 𝒪 hπ a, IsLocalRing.residue_eq_zero_iff, hπ.maximalIdeal_eq,
    Ideal.mem_span_singleton]
private theorem withTop_zero_lt_iff_one_le (z : WithTop ℤ) :
    (0 : WithTop ℤ) < z ↔ (1 : WithTop ℤ) ≤ z := by
  cases z <;> [simp; norm_cast]
private theorem withTop_zsmul_coe (n a : ℤ) :
    n • (a : WithTop ℤ) = ((n * a : ℤ) : WithTop ℤ) := by
  cases n; · simp [← WithTop.coe_nsmul]
  · rw [negSucc_zsmul, ← WithTop.coe_nsmul, ← WithTop.LinearOrderedAddCommGroup.coe_neg,
      Int.negSucc_eq, WithTop.coe_inj]; simp; ring
end ValK
/-! ### 2. Quadratic Form Valuations -/
section ValQuad
variable (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]

/-- Valuation of a `6`-variable quadratic form over `K` via its upper-triangular coefficients. -/
noncomputable def valQuad (H : QuadraticForm K (Fin 6 → K)) : WithTop ℤ :=
  Finset.univ.inf fun ij : Fin 6 × Fin 6 ↦ valK 𝒪 (coeffUpper H ij.1 ij.2)

theorem valQuad_def (H : QuadraticForm K (Fin 6 → K)) : valQuad 𝒪 H =
    Finset.univ.inf fun ij : Fin 6 × Fin 6 ↦ valK 𝒪 (coeffUpper H ij.1 ij.2) := by rfl
theorem valQuad_ge_iff (H : QuadraticForm K (Fin 6 → K)) (m : WithTop ℤ) :
    m ≤ valQuad 𝒪 H ↔ ∀ i j : Fin 6, m ≤ valK 𝒪 (coeffUpper H i j) := by
  simp [valQuad_def, Prod.forall]
theorem valQuad_nonneg_iff (H : QuadraticForm K (Fin 6 → K)) :
    0 ≤ valQuad 𝒪 H ↔ ∀ i j : Fin 6, 0 ≤ valK 𝒪 (coeffUpper H i j) := valQuad_ge_iff 𝒪 H 0
theorem valQuad_pos_iff (H : QuadraticForm K (Fin 6 → K)) :
    0 < valQuad 𝒪 H ↔ ∀ i j : Fin 6, 1 ≤ valK 𝒪 (coeffUpper H i j) := by
  rw [withTop_zero_lt_iff_one_le, valQuad_ge_iff 𝒪 H 1]
theorem exists_integral_lift_of_valQuad_nonneg {H : QuadraticForm K (Fin 6 → K)} :
    0 ≤ valQuad 𝒪 H ↔ ∃ H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪), mapQuad (algebraMap 𝒪 K) H₀ = H := by
  refine ⟨fun hH ↦ ?_, fun ⟨H₀, hH₀⟩ ↦ ?_⟩
  · choose c hc using fun i j : Fin 6 ↦
      (valK_nonneg_iff_mem_range 𝒪).mp ((valQuad_nonneg_iff 𝒪 H).mp hH i j)
    refine ⟨quadOfUpper c, ?_⟩; rw [quad_ext_iff_coeffUpper_eq]; ext i j
    rw [coeffUpper_mapQuad, coeffUpper_quadOfUpper (fun a b ↦
      IsFractionRing.injective 𝒪 K (by rw [hc b a, hc a b, coeffUpper_symm])), hc i j]
  · rw [← hH₀, valQuad_nonneg_iff]; intro i j; simp [valK_algebraMap_nonneg 𝒪]
theorem valQuad_mapQuad_pos_iff_residue_eq_zero (H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    0 < valQuad 𝒪 (mapQuad (algebraMap 𝒪 K) H₀) ↔ mapQuad (IsLocalRing.residue 𝒪) H₀ = 0 := by
  rw [valQuad_pos_iff, quad_ext_iff_coeffUpper_eq]
  simp_rw [coeffUpper_mapQuad, valK_pos_iff_residue_eq_zero]
  exact ⟨fun h ↦ by ext i j; simp [h i j], fun h i j ↦ by simpa using congrFun (congrFun h i) j⟩
private theorem polar_comp_mulVec {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R))
    (M : Matrix (Fin 6) (Fin 6) R) (x y : Fin 6 → R) :
    QuadraticMap.polar (H.comp M.mulVecLin) x y = QuadraticMap.polar H (M *ᵥ x) (M *ᵥ y) := by
  simp [QuadraticMap.polar, QuadraticMap.comp_apply, Matrix.mulVec_add]
@[simp] theorem valQuad_kleinG : valQuad 𝒪 (kleinG K) = 0 := by
  refine le_antisymm ?_
    ((exists_integral_lift_of_valQuad_nonneg 𝒪).mpr ⟨kleinG 𝒪, mapQuad_kleinG _⟩)
  have hle : valQuad 𝒪 (kleinG K) ≤ valK 𝒪 (coeffUpper (kleinG K) 0 5) :=
    Finset.inf_le (Finset.mem_univ ((0 : Fin 6), (5 : Fin 6)))
  rw [coeffUpper_of_ne _ (by decide), polar_kleinG] at hle; simpa using hle
private theorem bG_mulVec_single {R : Type*} [CommRing R] (i : Fin 6) :
    bG R *ᵥ Pi.single i (1 : R) =
      (if i = 1 ∨ i = 4 then (-1 : R) else 1) • Pi.single (Fin.rev i) (1 : R) := by
  rw [bG_mulVec]; fin_cases i <;> ext k <;> fin_cases k <;> simp
theorem coeffUpper_dualQuad {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R))
    (i j : Fin 6) : coeffUpper (dualQuad H) i j =
      ((if i = 1 ∨ i = 4 then (-1 : R) else 1) * (if j = 1 ∨ j = 4 then (-1 : R) else 1)) *
        coeffUpper H (Fin.rev i) (Fin.rev j) := by
  by_cases hij : i = j
  · subst hij; rw [coeffUpper_diag, dualQuad_def, QuadraticMap.comp_apply, Matrix.mulVecLin_apply,
      bG_mulVec_single, H.map_smul, smul_eq_mul, coeffUpper_diag]
  · rw [coeffUpper_of_ne _ hij, dualQuad_def, polar_comp_mulVec, bG_mulVec_single,
      bG_mulVec_single, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      smul_eq_mul, smul_eq_mul, coeffUpper_of_ne _ (Fin.rev_injective.ne hij)]; ring
@[simp] theorem valQuad_dualQuad (H : QuadraticForm K (Fin 6 → K)) :
    valQuad 𝒪 (dualQuad H) = valQuad 𝒪 H := by
  have hc (a b : Fin 6) : valK 𝒪 (coeffUpper (dualQuad H) a b) =
      valK 𝒪 (coeffUpper H (Fin.rev a) (Fin.rev b)) := by
    rw [coeffUpper_dualQuad]; split_ifs <;> simp
  refine le_antisymm ((valQuad_ge_iff _ _ _).mpr fun i j ↦ ?_)
      ((valQuad_ge_iff _ _ _).mpr fun i j ↦ ?_) <;>
    [rw [← Fin.rev_rev i, ← Fin.rev_rev j, ← hc]; rw [hc]] <;>
    exact (valQuad_ge_iff _ _ _).mp le_rfl (Fin.rev i) (Fin.rev j)
private theorem valQuad_le_apply_of_nonneg (H : QuadraticForm K (Fin 6 → K)) {z : Fin 6 → K}
    (hz : ∀ k, 0 ≤ valK 𝒪 (z k)) : valQuad 𝒪 H ≤ valK 𝒪 (H z) := by
  conv_rhs => rw [← quadOfUpper_coeffUpper H, quadOfUpper_apply]
  refine le_valK_sum 𝒪 _ _ fun a _ ↦ le_valK_sum 𝒪 _ _ fun b _ ↦ ?_
  rw [mul_assoc, valK_mul, valK_mul]; simpa only [add_zero] using
    add_le_add ((valQuad_ge_iff 𝒪 H (valQuad 𝒪 H)).mp le_rfl a b) (add_nonneg (hz a) (hz b))
private theorem valQuad_le_comp_integral (H : QuadraticForm K (Fin 6 → K))
    (M : Matrix (Fin 6) (Fin 6) 𝒪) :
    valQuad 𝒪 H ≤ valQuad 𝒪 (H.comp (M.map (algebraMap 𝒪 K)).mulVecLin) := by
  rw [valQuad_ge_iff]; intro i j; let M_K := M.map (algebraMap 𝒪 K)
  have hcol (l k : Fin 6) : 0 ≤ valK 𝒪 ((M_K *ᵥ Pi.single l (1 : K)) k) := by
    simpa [M_K, Matrix.mulVec, dotProduct, Pi.single_apply] using valK_algebraMap_nonneg 𝒪 (M k l)
  have hneg {v} (hv : ∀ k, 0 ≤ valK 𝒪 (v k)) : valQuad 𝒪 H ≤ valK 𝒪 (-H v) :=
    (valK_neg 𝒪 (H v)).symm ▸ valQuad_le_apply_of_nonneg 𝒪 H hv
  by_cases hij : i = j
  · subst hij; simpa [coeffUpper_diag] using valQuad_le_apply_of_nonneg 𝒪 H (hcol i)
  · rw [coeffUpper_of_ne _ hij, polar_comp_mulVec, QuadraticMap.polar, sub_eq_add_neg,
      sub_eq_add_neg]
    exact le_trans (le_min (le_trans (le_min (valQuad_le_apply_of_nonneg 𝒪 H fun k ↦
      le_trans (le_min (hcol i k) (hcol j k)) (valK_add_ge_min 𝒪 _ _)) (hneg (hcol i)))
      (valK_add_ge_min 𝒪 _ _)) (hneg (hcol j))) (valK_add_ge_min 𝒪 _ _)
theorem valQuad_glO_act (U : GL (Fin 4) 𝒪) (H : QuadraticForm K (Fin 6 → K)) :
    let U_K := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U
    valQuad 𝒪 ((U_K.1.det)⁻¹ • H.comp (wedge2 U_K.1).mulVecLin) = valQuad 𝒪 H := by
  intro U_K
  have hdet : valK 𝒪 (U_K.1.det)⁻¹ = 0 := by
    rw [show U_K.1.det = algebraMap 𝒪 K (U.det : 𝒪) by simp [U_K, RingHom.map_det],
      valK_inv, valK_algebraMap_unit, neg_zero]
  rw [show valQuad 𝒪 ((U_K.1.det)⁻¹ • H.comp (wedge2 U_K.1).mulVecLin) =
      valQuad 𝒪 (H.comp (wedge2 U_K.1).mulVecLin) from Finset.inf_congr rfl fun ij _ ↦ by
    rw [coeffUpper_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, valK_mul, hdet, zero_add]]
  have h1 := valQuad_le_comp_integral 𝒪 (H.comp (wedge2 U_K.1).mulVecLin)
    (wedge2 (↑U⁻¹ : Matrix (Fin 4) (Fin 4) 𝒪))
  have h2 := valQuad_le_comp_integral 𝒪 H (wedge2 (U : Matrix (Fin 4) (Fin 4) 𝒪))
  rw [map_wedge2] at h1 h2
  rw [show (↑U⁻¹ : Matrix (Fin 4) (Fin 4) 𝒪).map (algebraMap 𝒪 K) = (U_K⁻¹ : GL (Fin 4) K).1 from
      rfl, show (H.comp (wedge2 U_K.1).mulVecLin).comp
      (wedge2 (U_K⁻¹ : GL (Fin 4) K).1).mulVecLin = H from QuadraticMap.ext fun z ↦ by
    simp [QuadraticMap.comp_apply, Matrix.mulVec_mulVec, ← wedge2_mul]] at h1
  exact le_antisymm h1 h2
end ValQuad
/-! ### 3. Polynomial Determinant and Discriminant Valuation Bounds -/
section PolyDet
variable (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]

private lemma le_valK_coeff_prod {ι : Type*} (s : Finset ι) {m : ℤ} {f : ι → K[X]}
    (hf : ∀ r ∈ s, ∀ k : ℕ, (((k : ℤ) * m : ℤ) : WithTop ℤ) ≤ valK 𝒪 ((f r).coeff k)) :
    ∀ k : ℕ, (((k : ℤ) * m : ℤ) : WithTop ℤ) ≤ valK 𝒪 ((∏ r ∈ s, f r).coeff k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k; cases k <;> simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    intro k; rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    refine le_valK_sum 𝒪 _ _ fun ab hab ↦ ?_
    rw [valK_mul, show ((k : ℤ) * m : ℤ) = (ab.1 : ℤ) * m + (ab.2 : ℤ) * m by
      rw [← Finset.mem_antidiagonal.mp hab, Nat.cast_add, add_mul], WithTop.coe_add]
    exact add_le_add (hf a (Finset.mem_insert_self a s) ab.1)
      (ih (fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)) ab.2)
theorem le_valK_coeff_det_lam_bG_sub_bH (lam : Kˣ) (H : QuadraticForm K (Fin 6 → K))
    (hH : 0 ≤ valQuad 𝒪 H) (i : Fin 6) :
    (((i : ℤ) * Valuation.ord ((IsDiscreteValuationRing.maximalIdeal 𝒪).valuation K) lam.1 : ℤ) :
        WithTop ℤ) ≤
      valK 𝒪 (((Polynomial.C lam.1 • ((Polynomial.X : K[X]) • (bG K).map Polynomial.C) -
        (hessianMat H).map Polynomial.C).det).coeff i) := by
  let M : Matrix (Fin 6) (Fin 6) K[X] := Polynomial.C lam.1 •
    ((Polynomial.X : K[X]) • (bG K).map Polynomial.C) - (hessianMat H).map Polynomial.C
  let m : ℤ := Valuation.ord ((IsDiscreteValuationRing.maximalIdeal 𝒪).valuation K) lam.1
  have hM (r c : Fin 6) (k : ℕ) : (((k : ℤ) * m : ℤ) : WithTop ℤ) ≤ valK 𝒪 ((M r c).coeff k) := by
    rw [show M r c = Polynomial.C (lam.1 * bG K r c) * Polynomial.X -
        Polynomial.C (hessianMat H r c) by
      simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
      ring]
    rcases k with _ | _ | k
    · simp only [Nat.cast_zero, zero_mul, WithTop.coe_zero, Polynomial.coeff_sub,
        Polynomial.coeff_mul_X_zero, Polynomial.coeff_C_zero, zero_sub, valK_neg]
      by_cases hrc : r = c
      · subst hrc; rw [hessianMat_diag, ← map_ofNat (algebraMap 𝒪 K) 2, valK_mul]
        exact add_nonneg (valK_algebraMap_nonneg 𝒪 _) ((valQuad_nonneg_iff 𝒪 H).mp hH r r)
      · rw [hessianMat_eq_coeffUpper_of_ne H hrc]; exact (valQuad_nonneg_iff 𝒪 H).mp hH r c
    · simp only [Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_C_zero,
        Polynomial.coeff_C_succ, sub_zero, valK_mul, Nat.zero_add, Nat.cast_one, one_mul]
      have hb : 0 ≤ valK 𝒪 (bG K r c) := by
        rw [← map_bG (algebraMap 𝒪 K), Matrix.map_apply]; exact valK_algebraMap_nonneg 𝒪 _
      dsimp only [m]; rw [← valK_of_ne_zero 𝒪 lam.ne_zero]
      simpa using add_le_add_right hb (valK 𝒪 lam.1)
    · simp
  rw [Matrix.det_apply, ← Polynomial.lcoeff_apply, map_sum]
  refine le_valK_sum 𝒪 _ _ fun σ _ ↦ ?_
  rw [Polynomial.lcoeff_apply]
  have hprod := le_valK_coeff_prod 𝒪 Finset.univ (fun r _ ↦ hM (σ r) r) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
  · rw [hsign, one_smul]; exact hprod
  · rw [hsign, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul,
      Polynomial.coeff_neg, valK_neg]
    exact hprod
theorem valK_discr_pos_of_det_eq_neg_scaled_of_valK_neg (lam : Kˣ) (hlam : valK 𝒪 lam.1 < 0)
    (H : QuadraticForm K (Fin 6 → K)) (hH : 0 ≤ valQuad 𝒪 H)
    (f : K[X]) (hfdeg : f.natDegree = 6) (hf6 : valK 𝒪 (f.coeff 6) = 0)
    (hP : (Polynomial.C lam.1 • ((Polynomial.X : K[X]) • (bG K).map Polynomial.C) -
        (hessianMat H).map Polynomial.C).det = -Polynomial.C (lam.1 ^ 6 * (f.coeff 6)⁻¹) * f) :
    0 < valK 𝒪 f.discr := by
  have hf6_ne : f.coeff 6 ≠ 0 := (valK_ne_top_iff 𝒪).mp (by simp [hf6])
  let g : K[X] := Polynomial.C (f.coeff 6)⁻¹ * f
  have hg_deg : g.natDegree = 6 := by rw [Polynomial.natDegree_C_mul (inv_ne_zero hf6_ne), hfdeg]
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hg_deg, Polynomial.coeff_C_mul]
    exact inv_mul_cancel₀ hf6_ne
  rw [valK_of_ne_zero 𝒪 lam.ne_zero, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hlam
  have hg_pos (i : Fin 6) : (1 : WithTop ℤ) ≤ valK 𝒪 (g.coeff i) := by
    have hcoeff := le_valK_coeff_det_lam_bG_sub_bH 𝒪 lam H hH i
    rw [hP, show (-Polynomial.C (lam.1 ^ 6 * (f.coeff 6)⁻¹) * f).coeff i =
        -(lam.1 ^ 6) * g.coeff i by rw [show -Polynomial.C (lam.1 ^ 6 * (f.coeff 6)⁻¹) * f =
          Polynomial.C (-(lam.1 ^ 6)) * g by simp [g, mul_assoc], Polynomial.coeff_C_mul],
      valK_mul, valK_neg, valK_pow, valK_of_ne_zero 𝒪 lam.ne_zero] at hcoeff
    cases hgi : valK 𝒪 (g.coeff i)
    · exact le_top
    · rw [hgi, ← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_add, WithTop.coe_le_coe,
        Nat.cast_ofNat] at hcoeff
      rw [← WithTop.coe_one, WithTop.coe_le_coe]
      have : (i : ℤ) < 6 := by exact_mod_cast i.isLt
      nlinarith
  have hg_nonneg (n : ℕ) : 0 ≤ valK 𝒪 (g.coeff n) := by
    by_cases hn6 : n < 6; · exact le_trans zero_le_one (hg_pos ⟨n, hn6⟩)
    by_cases hn : n = 6; · subst hn; simp [← hg_deg, hg_monic.leadingCoeff]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), valK_zero]; exact le_top
  choose c hc using fun n : ℕ ↦ (valK_nonneg_iff_mem_range 𝒪).mp (hg_nonneg n)
  let g₀ : 𝒪[X] := ∑ n ∈ Finset.range 7, Polynomial.monomial n (c n)
  have hg₀_c (n : ℕ) : g₀.coeff n = if n < 7 then c n else 0 := by
    rw [← Polynomial.lcoeff_apply, map_sum]; simp [Polynomial.coeff_monomial, Finsupp.single_apply]
  have hc6 : c 6 = 1 := IsFractionRing.injective 𝒪 K
    (by rw [hc 6, map_one, ← hg_deg, ← Polynomial.leadingCoeff, hg_monic.leadingCoeff])
  have hg₀_monic : g₀.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one 6
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
      simp [hg₀_c n, show ¬n < 7 by omega]) (by simp [hg₀_c, hc6])
  have hg₀_map : g₀.map (algebraMap 𝒪 K) = g := by
    ext n; rw [Polynomial.coeff_map, hg₀_c n]; split_ifs
    exacts [hc n, by rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]]
  let r := IsLocalRing.residue 𝒪
  have hg₀_res : g₀.map r = Polynomial.X ^ 6 := by
    ext n; rw [Polynomial.coeff_map, Polynomial.coeff_X_pow, hg₀_c n]; split_ifs with h1 h2
    exacts [by subst h2; simp [hc6],
      (valK_pos_iff_residue_eq_zero 𝒪 (c n)).mp (hc n ▸ hg_pos ⟨n, by omega⟩),
      by omega, map_zero r]
  rw [← show valK 𝒪 g.discr = valK 𝒪 f.discr by
      rw [TauCeti.discr_C_mul _ (inv_ne_zero hf6_ne), valK_mul, valK_pow, valK_inv, hf6]; simp,
    ← hg₀_map, hg₀_monic.discr_map (algebraMap 𝒪 K), withTop_zero_lt_iff_one_le,
    valK_pos_iff_residue_eq_zero 𝒪, ← hg₀_monic.discr_map r, hg₀_res]
  simpa using Polynomial.discr_X_pow_sub_C (0 : IsLocalRing.ResidueField 𝒪) 6
end PolyDet
/-! ### 4. Operations 1–3 and Diagonal Weight Matrices -/
section OpsAndDiag
/-- Weight vector `(0, 0, 0, 1)` for Operation 1. -/
def op1Weight : Fin 4 → ℤ := ![0, 0, 0, 1]
/-- Weight vector `(0, 0, 1, 1)` for Operation 2. -/
def op2Weight : Fin 4 → ℤ := ![0, 0, 1, 1]
/-- Weight vector `(0, 1, 1, 1)` for Operation 3. -/
def op3Weight : Fin 4 → ℤ := ![0, 1, 1, 1]
/-- Weight vector `(0, 0, 1, 0)` for `Diag(1, 1, π, 1)`. -/
def op1101Weight : Fin 4 → ℤ := ![0, 0, 1, 0]
theorem op1Weight_def : op1Weight = ![0, 0, 0, 1] := by rfl
theorem op2Weight_def : op2Weight = ![0, 0, 1, 1] := by rfl
theorem op3Weight_def : op3Weight = ![0, 1, 1, 1] := by rfl
theorem op1101Weight_def : op1101Weight = ![0, 0, 1, 0] := by rfl
section DiagPi
variable (𝒪 : Type*) [CommRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
/-- Diagonal `4 × 4` matrix in `GL (Fin 4) K` with entries `(algebraMap 𝒪 K π) ^ (w a)`. -/
noncomputable def diagPi (π : 𝒪) (hπ : π ≠ 0) (w : Fin 4 → ℤ) : GL (Fin 4) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.diagonal fun a : Fin 4 ↦ (algebraMap 𝒪 K π) ^ (w a)) <| by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun a _ ↦
      zpow_ne_zero (w a) (algebraMap_ne_zero' hπ (R := 𝒪) (L := K))
theorem diagPi_def (π : 𝒪) (hπ : π ≠ 0) (w : Fin 4 → ℤ) :
    ((diagPi 𝒪 π hπ w : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) =
      Matrix.diagonal fun a : Fin 4 ↦ (algebraMap 𝒪 K π) ^ (w a) := by rfl
@[simp] theorem coe_diagPi (π : 𝒪) (hπ : π ≠ 0) (w : Fin 4 → ℤ) :
    ((diagPi 𝒪 π hπ w : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) =
      Matrix.diagonal fun a : Fin 4 ↦ (algebraMap 𝒪 K π) ^ (w a) := diagPi_def 𝒪 π hπ w
theorem det_diagPi (π : 𝒪) (hπ : π ≠ 0) (w : Fin 4 → ℤ) :
    (diagPi 𝒪 π hπ w : GL (Fin 4) K).1.det = (algebraMap 𝒪 K π) ^ (∑ a : Fin 4, w a) := by
  have hpi := algebraMap_ne_zero' hπ (R := 𝒪) (L := K)
  rw [coe_diagPi, Matrix.det_diagonal, Fin.prod_univ_four, Fin.sum_univ_four,
    zpow_add₀ hpi, zpow_add₀ hpi, zpow_add₀ hpi, mul_assoc, mul_assoc]
theorem wedge2_diagPi (π : 𝒪) (hπ : π ≠ 0) (w : Fin 4 → ℤ) :
    wedge2 ((diagPi 𝒪 π hπ w : GL (Fin 4) K).1) =
      Matrix.diagonal fun i : Fin 6 ↦ (algebraMap 𝒪 K π) ^ (pairWeight w i) := by
  have hpi := algebraMap_ne_zero' hπ (R := 𝒪) (L := K); ext p q; rw [wedge2_apply, coe_diagPi]
  fin_cases p <;> fin_cases q <;> simp [pairWeight_def, zpow_add₀ hpi]
/-- `4 × 4` matrix `Diag(1, 1, 1, π)` for Operation 1. -/
noncomputable def op1Mat (π : 𝒪) (hπ : π ≠ 0) : GL (Fin 4) K := diagPi 𝒪 π hπ op1Weight
/-- `4 × 4` matrix `Diag(1, 1, π, π)` for Operation 2. -/
noncomputable def op2Mat (π : 𝒪) (hπ : π ≠ 0) : GL (Fin 4) K := diagPi 𝒪 π hπ op2Weight
/-- `4 × 4` matrix `Diag(1, π, π, π)` for Operation 3. -/
noncomputable def op3Mat (π : 𝒪) (hπ : π ≠ 0) : GL (Fin 4) K := diagPi 𝒪 π hπ op3Weight
/-- `4 × 4` matrix `Diag(1, 1, π, 1)`. -/
noncomputable def op1101Mat (π : 𝒪) (hπ : π ≠ 0) : GL (Fin 4) K := diagPi 𝒪 π hπ op1101Weight
theorem op1Mat_def (π : 𝒪) (hπ : π ≠ 0) :
    op1Mat 𝒪 (K := K) π hπ = diagPi 𝒪 π hπ op1Weight := by rfl
theorem op2Mat_def (π : 𝒪) (hπ : π ≠ 0) :
    op2Mat 𝒪 (K := K) π hπ = diagPi 𝒪 π hπ op2Weight := by rfl
theorem op3Mat_def (π : 𝒪) (hπ : π ≠ 0) :
    op3Mat 𝒪 (K := K) π hπ = diagPi 𝒪 π hπ op3Weight := by rfl
theorem op1101Mat_def (π : 𝒪) (hπ : π ≠ 0) :
    op1101Mat 𝒪 (K := K) π hπ = diagPi 𝒪 π hπ op1101Weight := by rfl
end DiagPi
section ExplicitOps
variable (𝒪 : Type*) [CommRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K]
/-- Explicit Operation 1 on quadratic forms. -/
noncomputable def op1Quad (π : 𝒪) (H : QuadraticForm K (Fin 6 → K)) :
    QuadraticForm K (Fin 6 → K) := (algebraMap 𝒪 K π)⁻¹ • H.comp
  (Matrix.diagonal ![1, 1, 1, algebraMap 𝒪 K π, algebraMap 𝒪 K π, algebraMap 𝒪 K π]).mulVecLin
/-- Explicit Operation 2 on quadratic forms. -/
noncomputable def op2Quad (π : 𝒪) (H : QuadraticForm K (Fin 6 → K)) :
    QuadraticForm K (Fin 6 → K) :=
  H.comp (Matrix.diagonal ![(algebraMap 𝒪 K π)⁻¹, 1, 1, 1, 1, algebraMap 𝒪 K π]).mulVecLin
/-- Explicit Operation 3 on quadratic forms. -/
noncomputable def op3Quad (π : 𝒪) (H : QuadraticForm K (Fin 6 → K)) :
    QuadraticForm K (Fin 6 → K) := (algebraMap 𝒪 K π)⁻¹ • H.comp
  (Matrix.diagonal ![1, 1, algebraMap 𝒪 K π, 1, algebraMap 𝒪 K π, algebraMap 𝒪 K π]).mulVecLin
theorem op1Quad_def (π : 𝒪) (H : QuadraticForm K (Fin 6 → K)) : op1Quad 𝒪 π H =
    (algebraMap 𝒪 K π)⁻¹ • H.comp (Matrix.diagonal ![1, 1, 1, algebraMap 𝒪 K π,
      algebraMap 𝒪 K π, algebraMap 𝒪 K π]).mulVecLin := by rfl
theorem op2Quad_def (π : 𝒪) (H : QuadraticForm K (Fin 6 → K)) : op2Quad 𝒪 π H = H.comp
    (Matrix.diagonal ![(algebraMap 𝒪 K π)⁻¹, 1, 1, 1, 1, algebraMap 𝒪 K π]).mulVecLin := by rfl
theorem op3Quad_def (π : 𝒪) (H : QuadraticForm K (Fin 6 → K)) : op3Quad 𝒪 π H =
    (algebraMap 𝒪 K π)⁻¹ • H.comp (Matrix.diagonal ![1, 1, algebraMap 𝒪 K π, 1,
      algebraMap 𝒪 K π, algebraMap 𝒪 K π]).mulVecLin := by rfl
@[simp] theorem op1Quad_apply (π : 𝒪) (H : QuadraticForm K (Fin 6 → K)) (z : Fin 6 → K) :
    op1Quad 𝒪 π H z = (algebraMap 𝒪 K π)⁻¹ * H ![z 0, z 1, z 2, algebraMap 𝒪 K π * z 3,
      algebraMap 𝒪 K π * z 4, algebraMap 𝒪 K π * z 5] := by
  rw [op1Quad_def, smul_apply, QuadraticMap.comp_apply, Matrix.mulVecLin_apply, smul_eq_mul]
  congr 2; ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
@[simp] theorem op2Quad_apply (π : 𝒪) (H : QuadraticForm K (Fin 6 → K)) (z : Fin 6 → K) :
    op2Quad 𝒪 π H z =
      H ![(algebraMap 𝒪 K π)⁻¹ * z 0, z 1, z 2, z 3, z 4, algebraMap 𝒪 K π * z 5] := by
  rw [op2Quad_def, QuadraticMap.comp_apply, Matrix.mulVecLin_apply]
  congr 1; ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
@[simp] theorem op3Quad_apply (π : 𝒪) (H : QuadraticForm K (Fin 6 → K)) (z : Fin 6 → K) :
    op3Quad 𝒪 π H z = (algebraMap 𝒪 K π)⁻¹ * H ![z 0, z 1, algebraMap 𝒪 K π * z 2, z 3,
      algebraMap 𝒪 K π * z 4, algebraMap 𝒪 K π * z 5] := by
  rw [op3Quad_def, smul_apply, QuadraticMap.comp_apply, Matrix.mulVecLin_apply, smul_eq_mul]
  congr 2; ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
private lemma diagPi_act_apply [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0) (w : Fin 4 → ℤ)
    (H : QuadraticForm K (Fin 6 → K)) (z : Fin 6 → K) :
    let P : GL (Fin 4) K := diagPi 𝒪 π hπ w
    ((P.1.det)⁻¹ • H.comp (wedge2 P.1).mulVecLin) z = (algebraMap 𝒪 K π ^ (∑ a : Fin 4, w a))⁻¹ *
      H (fun i ↦ algebraMap 𝒪 K π ^ (pairWeight w i) * z i) := by
  intro P; rw [smul_apply, QuadraticMap.comp_apply, Matrix.mulVecLin_apply, smul_eq_mul,
    det_diagPi, wedge2_diagPi]; congr 2; ext i; simp [Matrix.mulVec_diagonal]
theorem op1Quad_eq_act [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)
    (H : QuadraticForm K (Fin 6 → K)) :
    let P : GL (Fin 4) K := op1Mat 𝒪 π hπ
    op1Quad 𝒪 π H = (P.1.det)⁻¹ • H.comp (wedge2 P.1).mulVecLin := by
  intro P; ext z; rw [op1Quad_apply, show P = diagPi 𝒪 π hπ op1Weight from op1Mat_def 𝒪 π hπ,
    diagPi_act_apply]; congr 2; · simp [Fin.sum_univ_four, op1Weight_def]
  · ext i; fin_cases i <;> simp [pairWeight_def, op1Weight_def]
theorem op2Quad_eq_act [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)
    (H : QuadraticForm K (Fin 6 → K)) :
    let P : GL (Fin 4) K := op2Mat 𝒪 π hπ
    op2Quad 𝒪 π H = (P.1.det)⁻¹ • H.comp (wedge2 P.1).mulVecLin := by
  intro P; ext z; have hpi := algebraMap_ne_zero' hπ (R := 𝒪) (L := K)
  rw [op2Quad_apply, show P = diagPi 𝒪 π hπ op2Weight from op2Mat_def 𝒪 π hπ, diagPi_act_apply,
    show (fun i : Fin 6 ↦ algebraMap 𝒪 K π ^ pairWeight op2Weight i * z i) = algebraMap 𝒪 K π •
      ![(algebraMap 𝒪 K π)⁻¹ * z 0, z 1, z 2, z 3, z 4, algebraMap 𝒪 K π * z 5] by
      ext i; fin_cases i <;> simp [pairWeight_def, op2Weight_def, hpi, sq, mul_assoc],
    H.map_smul, smul_eq_mul, Fin.sum_univ_four]; simp [op2Weight_def]; field_simp
theorem op3Quad_eq_act [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)
    (H : QuadraticForm K (Fin 6 → K)) :
    let P : GL (Fin 4) K := op3Mat 𝒪 π hπ
    op3Quad 𝒪 π H = (P.1.det)⁻¹ • H.comp (wedge2 P.1).mulVecLin := by
  intro P; ext z; rw [op3Quad_apply, show P = diagPi 𝒪 π hπ op3Weight from op3Mat_def 𝒪 π hπ,
    diagPi_act_apply, show (fun i : Fin 6 ↦
      algebraMap 𝒪 K π ^ pairWeight op3Weight i * z i) = algebraMap 𝒪 K π •
      ![z 0, z 1, algebraMap 𝒪 K π * z 2, z 3, algebraMap 𝒪 K π * z 4, algebraMap 𝒪 K π * z 5] by
      ext i; fin_cases i <;> simp [pairWeight_def, op3Weight_def, sq, mul_assoc],
    H.map_smul, smul_eq_mul, Fin.sum_univ_four]; simp [op3Weight_def]; field_simp
end ExplicitOps
end OpsAndDiag
/-! ### 5. Admissibility, Smith Normal Form, Duality, and `caseTable` Reduction -/
section Admissibility
variable (𝒪 K : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
private abbrev glMap (U : GL (Fin 4) 𝒪) : GL (Fin 4) K :=
  Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U

/-- Weight `w : Fin 4 → ℤ` is admissible for `H` if some `P = U_K * diagPi 𝒪 π hπ w` gives
positive valuation under the twisted `GL_4` action. -/
def IsAdmissible (π : 𝒪) (hπ : π ≠ 0) (w : Fin 4 → ℤ)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) : Prop :=
  ∃ U : GL (Fin 4) 𝒪,
    let P : GL (Fin 4) K := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U * diagPi 𝒪 π hπ w
    0 < valQuad 𝒪 ((P.1.det)⁻¹ • (mapQuad (algebraMap 𝒪 K) H).comp (wedge2 P.1).mulVecLin)

theorem isAdmissible_def (π : 𝒪) (hπ : π ≠ 0) (w : Fin 4 → ℤ)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) : IsAdmissible 𝒪 K π hπ w H ↔ ∃ U : GL (Fin 4) 𝒪,
      let P : GL (Fin 4) K := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U * diagPi 𝒪 π hπ w
      0 < valQuad 𝒪 ((P.1.det)⁻¹ • (mapQuad (algebraMap 𝒪 K) H).comp (wedge2 P.1).mulVecLin) := by
  rfl
theorem isAdmissible_iff_exists_mul_diagPi_mul (π : 𝒪) (hπ : π ≠ 0) (w : Fin 4 → ℤ)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    IsAdmissible 𝒪 K π hπ w H ↔ ∃ U V : GL (Fin 4) 𝒪,
      let P : GL (Fin 4) K := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U *
        diagPi 𝒪 π hπ w * Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) V
      0 < valQuad 𝒪 ((P.1.det)⁻¹ • (mapQuad (algebraMap 𝒪 K) H).comp (wedge2 P.1).mulVecLin) := by
  rw [isAdmissible_def]
  refine ⟨fun ⟨U, hU⟩ ↦ ⟨U, 1, by simpa using hU⟩, fun ⟨U, V, hUV⟩ ↦ ⟨U, ?_⟩⟩
  dsimp only at hUV ⊢; rwa [det_inv_smul_comp_wedge2_mul, valQuad_glO_act 𝒪 V] at hUV
omit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsFractionRing 𝒪 K] in
private theorem mapQuad_unitDet_inv_smul_comp_wedge2 (U : GL (Fin 4) 𝒪)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    mapQuad (algebraMap 𝒪 K) (((U.det⁻¹ : 𝒪ˣ) : 𝒪) • H.comp (wedge2 U.1).mulVecLin) =
      ((glMap 𝒪 K U).1.det)⁻¹ •
        (mapQuad (algebraMap 𝒪 K) H).comp (wedge2 (glMap 𝒪 K U).1).mulVecLin := by
  rw [mapQuad_smul, mapQuad_comp_mulVecLin, map_wedge2]
  have hdet : algebraMap 𝒪 K ((U.det⁻¹ : 𝒪ˣ) : 𝒪) = ((glMap 𝒪 K U).1.det)⁻¹ :=
    eq_inv_of_mul_eq_one_left <| by
      rw [show (glMap 𝒪 K U).1.det = algebraMap 𝒪 K (U.det : 𝒪) by simp [glMap, RingHom.map_det],
        ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  rw [hdet]; rfl
theorem valQuad_diagPi_pos_iff_weightBound {π : 𝒪} (hπ : Irreducible π)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (w : Fin 4 → ℤ) :
    0 < valQuad 𝒪 (((diagPi 𝒪 (K := K) π hπ.ne_zero w).1.det)⁻¹ •
      (mapQuad (algebraMap 𝒪 K) H).comp
        (wedge2 (diagPi 𝒪 (K := K) π hπ.ne_zero w).1).mulVecLin) ↔
      ∀ i j : Fin 6,
        (weightBound w i j : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j)) := by
  let D : GL (Fin 4) K := diagPi 𝒪 π hπ.ne_zero w; let H_K := mapQuad (algebraMap 𝒪 K) H
  have hpi := algebraMap_ne_zero' hπ.ne_zero (R := 𝒪) (L := K)
  have hW (l : Fin 6) : wedge2 D.1 *ᵥ Pi.single l (1 : K) =
      algebraMap 𝒪 K π ^ pairWeight w l • Pi.single l (1 : K) := by
    ext k; rw [wedge2_diagPi, Matrix.mulVec_diagonal]
    by_cases hkl : k = l <;> simp [hkl, mul_comm]
  have hcoeff (i j : Fin 6) : coeffUpper ((D.1.det)⁻¹ • H_K.comp (wedge2 D.1).mulVecLin) i j =
      algebraMap 𝒪 K π ^ (pairWeight w i + pairWeight w j - ∑ a : Fin 4, w a) *
        algebraMap 𝒪 K (coeffUpper H i j) := by
    rw [coeffUpper_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, det_diagPi, ← zpow_neg]
    by_cases hij : i = j
    · subst hij; rw [coeffUpper_diag, QuadraticMap.comp_apply, Matrix.mulVecLin_apply, hW i,
        H_K.map_smul, smul_eq_mul, ← coeffUpper_diag H_K i, coeffUpper_mapQuad,
        ← mul_assoc, ← mul_assoc, ← zpow_add₀ hpi, ← zpow_add₀ hpi]; congr 2; omega
    · rw [coeffUpper_of_ne _ hij, polar_comp_mulVec, hW i, hW j, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul, ← coeffUpper_of_ne H_K hij,
        coeffUpper_mapQuad, ← mul_assoc, ← mul_assoc, ← zpow_add₀ hpi, ← zpow_add₀ hpi]
      congr 2; omega
  rw [valQuad_pos_iff]; refine forall₂_congr fun i j ↦ ?_
  rw [hcoeff i j, valK_mul, valK_zpow, valK_algebraMap_pi 𝒪 hπ, ← WithTop.coe_one,
    withTop_zsmul_coe, mul_one]
  have hk0 := valK_algebraMap_nonneg 𝒪 (K := K) (coeffUpper H i j)
  cases hc : valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j))
  · simp
  · rw [hc, ← WithTop.coe_zero, WithTop.coe_le_coe] at hk0
    rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe, weightBound_def,
      weightExp_def]; omega
private lemma act_mul_diagPi_pos_iff {π : 𝒪} (hπ : Irreducible π) (U : GL (Fin 4) 𝒪)
    (w : Fin 4 → ℤ) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    0 < valQuad 𝒪 (((glMap 𝒪 K U * diagPi 𝒪 (K := K) π hπ.ne_zero w).1.det)⁻¹ •
      (mapQuad (algebraMap 𝒪 K) H).comp
        (wedge2 (glMap 𝒪 K U * diagPi 𝒪 (K := K) π hπ.ne_zero w).1).mulVecLin) ↔
      ∀ i j : Fin 6, (weightBound w i j : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K
        (coeffUpper (((U.det⁻¹ : 𝒪ˣ) : 𝒪) • H.comp (wedge2 U.1).mulVecLin) i j)) := by
  rw [det_inv_smul_comp_wedge2_mul, ← mapQuad_unitDet_inv_smul_comp_wedge2 𝒪 K U H,
    valQuad_diagPi_pos_iff_weightBound 𝒪 K hπ]
theorem isAdmissible_of_weightDominates {π : 𝒪} (hπ : Irreducible π) {w w' : Fin 4 → ℤ}
    (hdom : WeightDominates w w') {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    (hadm : IsAdmissible 𝒪 K π hπ.ne_zero w H) : IsAdmissible 𝒪 K π hπ.ne_zero w' H := by
  rcases (isAdmissible_def 𝒪 K π hπ.ne_zero w H).mp hadm with ⟨U, hU⟩
  refine ⟨U, (act_mul_diagPi_pos_iff 𝒪 K hπ U w' H).mpr fun i j ↦ le_trans
    (WithTop.coe_le_coe.mpr (hdom i j)) ((act_mul_diagPi_pos_iff 𝒪 K hπ U w H).mp hU i j)⟩
private def permGL (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin 4)) : GL (Fin 4) R where
  val := (1 : Matrix (Fin 4) (Fin 4) R).submatrix id σ
  inv := (1 : Matrix (Fin 4) (Fin 4) R).submatrix id σ.symm
  val_inv := by ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
  inv_val := by ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
theorem isAdmissible_of_weightEquiv {π : 𝒪} (hπ : Irreducible π) {w₁ w₂ : Fin 4 → ℤ}
    (heq : WeightEquiv w₁ w₂) {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    (hadm : IsAdmissible 𝒪 K π hπ.ne_zero w₁ H) : IsAdmissible 𝒪 K π hπ.ne_zero w₂ H := by
  rw [isAdmissible_def] at hadm ⊢; rcases hadm with ⟨U, hU⟩; rcases heq with ⟨σ, c, hσ⟩
  let S_O := permGL 𝒪 σ; let S_K := glMap 𝒪 K S_O
  have hpi := algebraMap_ne_zero' hπ.ne_zero (R := 𝒪) (L := K)
  let sc : Kˣ := Units.mk0 ((algebraMap 𝒪 K π) ^ c) (zpow_ne_zero c hpi)
  have hdiag : diagPi 𝒪 π hπ.ne_zero w₁ * S_K * Matrix.GeneralLinearGroup.scalar (Fin 4) sc =
      S_K * diagPi 𝒪 π hπ.ne_zero w₂ := by
    apply Matrix.GeneralLinearGroup.ext; intro i j
    have hS (a b : Fin 4) : (S_K : Matrix (Fin 4) (Fin 4) K) a b = if a = σ b then 1 else 0 := by
      change algebraMap 𝒪 K ((1 : Matrix (Fin 4) (Fin 4) 𝒪).submatrix id σ a b) = _
      simp [Matrix.one_apply, apply_ite (algebraMap 𝒪 K)]
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, coe_diagPi,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply, sc,
      Units.val_mk0, hS, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    by_cases hij : i = σ j <;> simp [hij, ← hσ j, zpow_add₀ hpi]
  refine ⟨U * S_O, ?_⟩; dsimp only
  rwa [show glMap 𝒪 K (U * S_O) * diagPi 𝒪 π hπ.ne_zero w₂ = Matrix.GeneralLinearGroup.scalar
      (Fin 4) sc * ((glMap 𝒪 K U * diagPi 𝒪 π hπ.ne_zero w₁) * S_K) by
      rw [Matrix.GeneralLinearGroup.scalar_commute]; simp [S_K, glMap, mul_assoc, hdiag],
    det_inv_smul_comp_wedge2_scalar, det_inv_smul_comp_wedge2_mul, valQuad_glO_act 𝒪 S_O]
theorem isAdmissible_neg_dualQuad (π : 𝒪) (hπ : π ≠ 0) (w : Fin 4 → ℤ)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (hadm : IsAdmissible 𝒪 K π hπ w H) :
    IsAdmissible 𝒪 K π hπ (-w) (dualQuad H) := by
  rw [isAdmissible_def] at hadm ⊢; rcases hadm with ⟨U, hU⟩
  let P : GL (Fin 4) K := glMap 𝒪 K U * diagPi 𝒪 π hπ w
  let U' : GL (Fin 4) 𝒪 := (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 4) U⁻¹).unop
  have hpi := algebraMap_ne_zero' hπ (R := 𝒪) (L := K)
  have hDinv : ((diagPi 𝒪 (K := K) π hπ w)⁻¹ : GL (Fin 4) K).1ᵀ =
      (diagPi 𝒪 (K := K) π hπ (-w)).1 := by
    rw [show (diagPi 𝒪 (K := K) π hπ w)⁻¹ = diagPi 𝒪 π hπ (-w) from
      inv_eq_of_mul_eq_one_right <| Units.ext <| by
        ext a b; by_cases hab : a = b
        · subst hab; simp [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hpi)]
        · simp [hab],
      coe_diagPi, Matrix.diagonal_transpose]
  have hU' : ((glMap 𝒪 K U)⁻¹ : GL (Fin 4) K).1ᵀ = (glMap 𝒪 K U').1 := by
    rw [← map_inv]; ext i j
    change algebraMap 𝒪 K ((U⁻¹ : GL (Fin 4) 𝒪).1 j i) = algebraMap 𝒪 K (U'.1 i j)
    rw [Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv (Fin 4) U⁻¹, Matrix.transpose_apply]
  have hmat : (glMap 𝒪 K U' * diagPi 𝒪 π hπ (-w)).1 =
      ((P⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K)ᵀ := by
    simp only [P, mul_inv_rev, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.transpose_mul, hU', hDinv]
  refine ⟨U', ?_⟩; dsimp only
  rwa [hmat, show mapQuad (algebraMap 𝒪 K) (dualQuad H) = dualQuad (mapQuad (algebraMap 𝒪 K) H) by
      rw [dualQuad_def, dualQuad_def, mapQuad_comp_mulVecLin, map_bG],
    ← dualQuad_det_inv_smul_comp_wedge2 (mapQuad (algebraMap 𝒪 K) H) P, valQuad_dualQuad]
theorem exists_gl_eq_mul_diagPi_mul {π : 𝒪} (hπ : Irreducible π) (P : GL (Fin 4) K) :
    ∃ (U V : GL (Fin 4) 𝒪) (w : Fin 4 → ℤ),
      P = Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U * diagPi 𝒪 π hπ.ne_zero w *
        Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) V := by
  classical
  let πK := algebraMap 𝒪 K π; have hpi := algebraMap_ne_zero' hπ.ne_zero (R := 𝒪) (L := K)
  let k : Fin 4 × Fin 4 → ℕ := fun ij ↦ if P.1 ij.1 ij.2 = 0 then 0 else
    (-Valuation.ord ((IsDiscreteValuationRing.maximalIdeal 𝒪).valuation K) (P.1 ij.1 ij.2)).toNat
  let N : ℕ := Finset.univ.sup k
  have hpow (i j : Fin 4) : 0 ≤ valK 𝒪 (πK ^ N * P.1 i j) := by
    by_cases hij : P.1 i j = 0; · simp [hij]
    have hk : (-Valuation.ord ((IsDiscreteValuationRing.maximalIdeal 𝒪).valuation K)
        (P.1 i j)).toNat ≤ N := by
      simpa [k, hij] using Finset.le_sup (f := k) (Finset.mem_univ (i, j))
    rw [valK_mul, valK_pow, valK_algebraMap_pi 𝒪 hπ, valK_of_ne_zero 𝒪 hij, ← WithTop.coe_one,
      ← WithTop.coe_nsmul, nsmul_eq_mul, mul_one, ← WithTop.coe_add, ← WithTop.coe_zero,
      WithTop.coe_le_coe]; omega
  choose A_entry hA_entry using fun i j : Fin 4 ↦ (valK_nonneg_iff_mem_range 𝒪).mp (hpow i j)
  obtain ⟨L, Q, s, hL, hQ, _, hSNF⟩ :=
    Matrix.exists_smith_normal_form_of_isDiscreteValuationRing (Matrix.of A_entry)
  have hSNF_K : L.map (algebraMap 𝒪 K) * (πK ^ N • P.1) * Q.map (algebraMap 𝒪 K) =
      Matrix.diagonal (algebraMap 𝒪 K ∘ s) := by
    rw [← show (Matrix.of A_entry).map (algebraMap 𝒪 K) = πK ^ N • P.1 from Matrix.ext hA_entry,
      ← Matrix.map_mul, ← Matrix.map_mul, hSNF]
    ext i j; simp [Matrix.diagonal_apply, apply_ite (algebraMap 𝒪 K)]
  have hs_ne (a : Fin 4) : s a ≠ 0 := by
    have hdet_ne : (Matrix.diagonal (algebraMap 𝒪 K ∘ s)).det ≠ 0 := by
      rw [← hSNF_K, Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin,
        ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.mapMatrix_apply,
        ← RingHom.map_det]
      exact mul_ne_zero (mul_ne_zero (algebraMap_ne_zero' hL.ne_zero) (mul_ne_zero
        (pow_ne_zero _ (pow_ne_zero _ hpi)) P.det_ne_zero)) (algebraMap_ne_zero' hQ.ne_zero)
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hdet_ne
    exact fun ha ↦ hdet_ne a (Finset.mem_univ a) (by simp [ha])
  choose n u hsu using
    fun a : Fin 4 ↦ IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hs_ne a) hπ
  let L_gl := Matrix.GeneralLinearGroup.mk'' L hL; let Q_gl := Matrix.GeneralLinearGroup.mk'' Q hQ
  let L_K := glMap 𝒪 K L_gl; let Q_K := glMap 𝒪 K Q_gl
  let D_u := Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal fun a : Fin 4 ↦ (u a : 𝒪))
    (isUnit_iff_exists_inv.mpr ⟨∏ a : Fin 4, (((u a)⁻¹ : 𝒪ˣ) : 𝒪),
      by rw [Matrix.det_diagonal, ← Finset.prod_mul_distrib]; simp⟩)
  let w : Fin 4 → ℤ := fun a ↦ (n a : ℤ) - (N : ℤ)
  refine ⟨L_gl⁻¹ * D_u, Q_gl⁻¹, w, Units.ext ?_⟩
  have hP_eq : πK ^ N • P.1 = L_K⁻¹.1 * Matrix.diagonal (algebraMap 𝒪 K ∘ s) * Q_K⁻¹.1 := by
    rw [← hSNF_K]; change _ = L_K⁻¹.1 * (L_K.1 * (πK ^ N • P.1) * Q_K.1) * Q_K⁻¹.1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one,
      Matrix.mul_one]
  have hDu : (glMap 𝒪 K D_u).1 = Matrix.diagonal fun a ↦ algebraMap 𝒪 K (u a : 𝒪) :=
    Matrix.ext fun a b ↦ by simp [D_u, Matrix.diagonal_apply, apply_ite (algebraMap 𝒪 K)]
  have hdiag_split : Matrix.diagonal (algebraMap 𝒪 K ∘ s) =
      (glMap 𝒪 K D_u).1 * (πK ^ N • (diagPi 𝒪 (K := K) π hπ.ne_zero w).1) := by
    rw [Matrix.mul_smul, hDu, coe_diagPi, Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j; swap; · simp [hij]
    subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte, Function.comp_apply, hsu, map_mul,
      map_pow, Matrix.smul_apply, smul_eq_mul, w]
    rw [← mul_assoc, mul_comm (πK ^ N), mul_assoc, ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ hpi]; congr 2; omega
  rw [hdiag_split, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul] at hP_eq
  have hinv := congrArg ((πK ^ N)⁻¹ • ·) hP_eq
  rw [smul_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero N hpi), one_smul, one_smul] at hinv
  simpa [glMap, map_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_assoc, L_K, Q_K] using hinv
theorem exists_caseTable_of_shrinks {π : 𝒪} (hπ : Irreducible π) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (hshrink : ∃ P : GL (Fin 4) K, 0 < valQuad 𝒪
      ((P.1.det)⁻¹ • (mapQuad (algebraMap 𝒪 K) H).comp (wedge2 P.1).mulVecLin)) :
    ∃ (c : Fin 8) (U : GL (Fin 4) 𝒪),
      (∀ i j : Fin 6, (caseTable c i j : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K
        (coeffUpper (((U.det⁻¹ : 𝒪ˣ) : 𝒪) • H.comp (wedge2 U.1).mulVecLin) i j))) ∨
      (∀ i j : Fin 6, (caseTable c i j : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper
        (dualQuad (((U.det⁻¹ : 𝒪ˣ) : 𝒪) • H.comp (wedge2 U.1).mulVecLin)) i j))) := by
  rcases hshrink with ⟨P, hP⟩; obtain ⟨U₀, V₀, w, rfl⟩ := exists_gl_eq_mul_diagPi_mul 𝒪 K hπ P
  obtain ⟨σ, idx, hdom⟩ := exists_perm_minimalWeights12_weightDominates w
  have hadm_min : IsAdmissible 𝒪 K π hπ.ne_zero (minimalWeights12 idx) H :=
    isAdmissible_of_weightDominates 𝒪 K hπ hdom (isAdmissible_of_weightEquiv 𝒪 K hπ
      ⟨σ, 0, fun i ↦ by simp⟩ ((isAdmissible_iff_exists_mul_diagPi_mul 𝒪 K π hπ.ne_zero w H).mpr
        ⟨U₀, V₀, hP⟩))
  obtain ⟨c, hc | hc⟩ := minimalWeights12_eq_or_weightEquiv_neg_caseWeights8 idx
  · rw [hc, isAdmissible_def] at hadm_min; rcases hadm_min with ⟨U, hU⟩; dsimp only at hU
    rw [act_mul_diagPi_pos_iff 𝒪 K hπ U (caseWeights8 c) H] at hU
    exact ⟨c, U, Or.inl fun i j ↦ by simpa only [weightBound_caseWeights8] using hU i j⟩
  · have hadm_dual := isAdmissible_neg_dualQuad 𝒪 K π hπ.ne_zero (-caseWeights8 c) H
      (isAdmissible_of_weightEquiv 𝒪 K hπ hc.symm hadm_min)
    rw [neg_neg, isAdmissible_def] at hadm_dual; rcases hadm_dual with ⟨U, hU⟩; dsimp only at hU
    let U' : GL (Fin 4) 𝒪 := (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 4) U⁻¹).unop
    have hdual_eq : dualQuad (((U'.det⁻¹ : 𝒪ˣ) : 𝒪) • H.comp (wedge2 U'.1).mulVecLin) =
        ((U.det⁻¹ : 𝒪ˣ) : 𝒪) • (dualQuad H).comp (wedge2 U.1).mulVecLin := by
      rw [dualQuad_unitDet_inv_smul_comp_wedge2, show (↑U'⁻¹ : Matrix (Fin 4) (Fin 4) 𝒪)ᵀ = U.1 by
          rw [show (U'⁻¹ : GL (Fin 4) 𝒪) = (Matrix.GeneralLinearGroup.transposeMulEquiv
              (Fin 4) U).unop by simp [U'], Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv,
            Matrix.transpose_transpose],
        show U'.1.det = ((U.det⁻¹ : 𝒪ˣ) : 𝒪) by
          rw [Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv, Matrix.det_transpose,
            ← Matrix.GeneralLinearGroup.val_det_apply, map_inv]]
    rw [act_mul_diagPi_pos_iff 𝒪 K hπ U (caseWeights8 c) (dualQuad H)] at hU
    exact ⟨c, U', Or.inr fun i j ↦ weightBound_caseWeights8 c i j ▸ hdual_eq.symm ▸ hU i j⟩
end Admissibility
end Papers.arxiv_2309_06220
