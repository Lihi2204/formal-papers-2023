module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Rimerman, Nate Strawn, "Numerical
   Approximation of Andrews Plots with Optimal Spatial-Spectral Smoothing", arXiv:2304.13239,
   https://arxiv.org/abs/2304.13239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13239.SpatialSpectralForm
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent
public import TauCeti.Analysis.Normed.Operator.LinearPMap.ProdLp

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.PairShift
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-!
# Even-Odd Isometry on `ℓ²(ℤ; ℂ)` and Orthogonal Direct Sums of Unbounded Operators

This module extracts the even-odd unitary decomposition and direct-sum operator infrastructure
for Section 3 (`Lemma 2`, `lemEvenOdd`) of Rimerman and Strawn, *Numerical Approximation of
Andrews Plots with Optimal Spatial-Spectral Smoothing* (`arXiv:2304.13239`,
`numericalAndrews.tex`), using standard Lean axioms:

1. **Sequence helpers (`intUnitNatEquiv`, `summable_int_iff_pairs`, `tsum_int_eq_zero_add_pairs`,
   `parallelogram_pair_sq`, `summable_lp_norm_sq_nat`, `lp_norm_sq_eq_tsum_nat`,
   `lp_norm_sq_eq_tsum_int`, `withLp_prod_norm_sq`)**: `ℓ²(ℕ; ℂ)` and `ℓ²(ℤ; ℂ)` summability and
   norm-squared formulas.
2. **Even-odd isometry (`evenOddIsometry`)**: the unitary equivalence
   `ℓ²(ℤ; ℂ) ≃ₗᵢ[ℂ] WithLp 2 (ℓ²(ℕ; ℂ) × ℓ²(ℕ; ℂ))`, preserving reality under Hermitian symmetry
   `v (-k) = star (v k)`.
3. **Orthogonal direct sums (`prodDirectOp`)**: direct sum `A ⊕ B` of unbounded operators on
   `WithLp 2 (H₁ × H₂)` preserving formal adjointness, self-adjointness, compact resolvent, and
   lower bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_13239

open Complex Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace LinearPMap Real

section EvenOddIsometry

/-- Equivalence decomposing `ℤ` into `0`, positive integers `k + 1`, and negative integers
`-(k + 1)`. -/
def intUnitNatEquiv : Unit ⊕ (ℕ ⊕ ℕ) ≃ ℤ where
  toFun
    | Sum.inl () => 0
    | Sum.inr (Sum.inl k) => ((k + 1 : ℕ) : ℤ)
    | Sum.inr (Sum.inr k) => -((k + 1 : ℕ) : ℤ)
  invFun
    | Int.ofNat 0 => Sum.inl ()
    | Int.ofNat (k + 1) => Sum.inr (Sum.inl k)
    | Int.negSucc k => Sum.inr (Sum.inr k)
  left_inv x := by rcases x with ⟨⟩ | (k | k) <;> rfl
  right_inv z := by cases z with | ofNat n => cases n <;> rfl | negSucc k => rfl

theorem summable_int_iff_pairs {f : ℤ → ℝ} :
    Summable f ↔
      Summable (fun k : ℕ ↦ f ((k + 1 : ℕ) : ℤ)) ∧
        Summable (fun k : ℕ ↦ f (-((k + 1 : ℕ) : ℤ))) := by
  rw [← intUnitNatEquiv.summable_iff]
  constructor
  · intro h
    refine ⟨(h.comp_injective Sum.inr_injective).comp_injective Sum.inl_injective,
      (h.comp_injective Sum.inr_injective).comp_injective Sum.inr_injective⟩
  · rintro ⟨h1, h2⟩
    exact Summable.sum _ (hasSum_fintype _).summable (Summable.sum _ h1 h2)

theorem tsum_int_eq_zero_add_pairs {f : ℤ → ℝ} (hf : Summable f) :
    ∑' z : ℤ, f z = f 0 + ∑' k : ℕ, (f ((k + 1 : ℕ) : ℤ) + f (-((k + 1 : ℕ) : ℤ))) := by
  obtain ⟨h1, h2⟩ := summable_int_iff_pairs.mp hf
  have hunit : Summable (fun u : Unit ↦ f (intUnitNatEquiv (Sum.inl u))) :=
    (hasSum_fintype _).summable
  have hinr : Summable (fun p : ℕ ⊕ ℕ ↦ f (intUnitNatEquiv (Sum.inr p))) := Summable.sum _ h1 h2
  rw [← intUnitNatEquiv.tsum_eq, hunit.tsum_sum hinr, tsum_fintype, Finset.univ_unique,
    Finset.sum_singleton, h1.tsum_sum h2, h1.tsum_add h2]
  rfl

theorem parallelogram_pair_sq (a b : ℂ) :
    ‖(a + b) / (Real.sqrt 2 : ℂ)‖ ^ 2 + ‖(Complex.I / (Real.sqrt 2 : ℂ)) * (a - b)‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have hsq2 : ‖(Real.sqrt 2 : ℂ)‖ ^ 2 = 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two]
  have h1 : ‖(a + b) / (Real.sqrt 2 : ℂ)‖ ^ 2 = ‖a + b‖ ^ 2 / 2 := by rw [norm_div, div_pow, hsq2]
  have h2 : ‖(Complex.I / (Real.sqrt 2 : ℂ)) * (a - b)‖ ^ 2 = ‖a - b‖ ^ 2 / 2 := by
    rw [norm_mul, norm_div, Complex.norm_I, mul_pow, div_pow, one_pow, hsq2, one_div]; ring
  rw [h1, h2, ← add_div, parallelogram_law_with_norm ℝ a b]; ring

theorem summable_lp_norm_sq_nat (u : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable (fun k : ℕ ↦ ‖u k‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (memℓp_gen_iff (by norm_num)).mp u.2

theorem memℓp_of_summable_norm_sq_nat {f : ℕ → ℂ} (h : Summable (fun k : ℕ ↦ ‖f k‖ ^ 2)) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

theorem memℓp_of_summable_norm_sq_int {f : ℤ → ℂ} (h : Summable (fun k : ℤ ↦ ‖f k‖ ^ 2)) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

theorem lp_norm_sq_eq_tsum_nat (u : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖u‖ ^ 2 = ∑' k : ℕ, ‖u k‖ ^ 2 := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  have hsq : ∀ t : ℝ, 0 ≤ t → (t ^ ((1 : ℝ) / (2 : ℝ≥0∞).toReal)) ^ 2 = t := fun t ht ↦ by
    simp only [ENNReal.toReal_ofNat]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num
  rw [hsq _ (tsum_nonneg fun _ ↦ by positivity)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

theorem lp_norm_sq_eq_tsum_int (v : lp (fun _ : ℤ ↦ ℂ) 2) :
    ‖v‖ ^ 2 = ∑' k : ℤ, ‖v k‖ ^ 2 := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  have hsq : ∀ t : ℝ, 0 ≤ t → (t ^ ((1 : ℝ) / (2 : ℝ≥0∞).toReal)) ^ 2 = t := fun t ht ↦ by
    simp only [ENNReal.toReal_ofNat]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num
  rw [hsq _ (tsum_nonneg fun _ ↦ by positivity)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

theorem withLp_prod_norm_sq {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [NormedAddCommGroup H₂] (x : WithLp 2 (H₁ × H₂)) :
    ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_eq_add (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hsq : ∀ t : ℝ, 0 ≤ t → (t ^ ((1 : ℝ) / 2)) ^ 2 = t := fun t ht ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num
  exact hsq _ (add_nonneg (sq_nonneg _) (sq_nonneg _))

private def evenOddToFun (v : lp (fun _ : ℤ ↦ ℂ) 2) :
    WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) :=
  let vEfun : ℕ → ℂ
    | 0 => v 0
    | k + 1 => (v ((k + 1 : ℕ) : ℤ) + v (-((k + 1 : ℕ) : ℤ))) / (Real.sqrt 2 : ℂ)
  let vOfun : ℕ → ℂ := fun k ↦
    (Complex.I / (Real.sqrt 2 : ℂ)) * (v ((k + 1 : ℕ) : ℤ) - v (-((k + 1 : ℕ) : ℤ)))
  have hv := summable_int_iff_pairs.mp (summable_lp_norm_sq_z v)
  have hpair : Summable (fun k : ℕ ↦ ‖vEfun (k + 1)‖ ^ 2 + ‖vOfun k‖ ^ 2) :=
    (hv.1.add hv.2).congr fun k ↦ (parallelogram_pair_sq _ _).symm
  have hE : Memℓp vEfun 2 := by
    refine memℓp_of_summable_norm_sq_nat ?_
    rw [← summable_nat_add_iff 1]
    exact hpair.of_nonneg_of_le (fun _ ↦ by positivity) fun _ ↦
      le_add_of_nonneg_right (sq_nonneg _)
  have hO : Memℓp vOfun 2 := by
    refine memℓp_of_summable_norm_sq_nat ?_
    exact hpair.of_nonneg_of_le (fun _ ↦ by positivity) fun _ ↦
      le_add_of_nonneg_left (sq_nonneg _)
  WithLp.toLp 2 (⟨vEfun, hE⟩, ⟨vOfun, hO⟩)

private def evenOddInvFun (w : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)) :
    lp (fun _ : ℤ ↦ ℂ) 2 :=
  let vE := (WithLp.ofLp w).1
  let vO := (WithLp.ofLp w).2
  let vfun : ℤ → ℂ
    | Int.ofNat 0 => vE 0
    | Int.ofNat (k + 1) => (vE (k + 1) - Complex.I * vO k) / (Real.sqrt 2 : ℂ)
    | Int.negSucc k => (vE (k + 1) + Complex.I * vO k) / (Real.sqrt 2 : ℂ)
  have hE_tail : Summable (fun k : ℕ ↦ ‖vE (k + 1)‖ ^ 2) :=
    (summable_nat_add_iff 1).mpr (summable_lp_norm_sq_nat vE)
  have hO_sum := summable_lp_norm_sq_nat vO
  have hv : Memℓp vfun 2 := by
    refine memℓp_of_summable_norm_sq_int ?_
    rw [summable_int_iff_pairs]
    have hsq2 : ‖(Real.sqrt 2 : ℂ)‖ ^ 2 = 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two]
    have hbd : ∀ a b : ℂ,
        ‖(a - Complex.I * b) / (Real.sqrt 2 : ℂ)‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 ∧
          ‖(a + Complex.I * b) / (Real.sqrt 2 : ℂ)‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      intro a b
      have h1 : ‖(a - Complex.I * b) / (Real.sqrt 2 : ℂ)‖ ^ 2 = ‖a - Complex.I * b‖ ^ 2 / 2 := by
        rw [norm_div, div_pow, hsq2]
      have h2 : ‖(a + Complex.I * b) / (Real.sqrt 2 : ℂ)‖ ^ 2 = ‖a + Complex.I * b‖ ^ 2 / 2 := by
        rw [norm_div, div_pow, hsq2]
      have hpar := parallelogram_law_with_norm ℝ a (Complex.I * b)
      simp only [norm_mul, Complex.norm_I, one_mul] at hpar
      constructor <;> linarith [sq_nonneg ‖a + Complex.I * b‖, sq_nonneg ‖a - Complex.I * b‖]
    refine ⟨(hE_tail.add hO_sum).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦
        (hbd _ _).1,
      (hE_tail.add hO_sum).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ (hbd _ _).2⟩
  ⟨vfun, hv⟩

/-- The **even-odd isometry** `ℓ²(ℤ; ℂ) ≃ₗᵢ[ℂ] WithLp 2 (ℓ²(ℕ; ℂ) × ℓ²(ℕ; ℂ))` mapping `v` to
`(v_E, v_O)` with `v_E 0 = v 0`, `v_E (k + 1) = (v (k + 1) + v (-(k + 1))) / √2`, and
`v_O k = (I / √2) * (v (k + 1) - v (-(k + 1)))`. -/
def evenOddIsometry :
    lp (fun _ : ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) where
  toFun := evenOddToFun
  invFun := evenOddInvFun
  map_add' v₁ v₂ := by
    apply WithLp.ofLp_injective 2
    ext m
    · cases m with
      | zero => rfl
      | succ k =>
        change ((v₁ + v₂) ((k + 1 : ℕ) : ℤ) + (v₁ + v₂) (-((k + 1 : ℕ) : ℤ))) /
            (Real.sqrt 2 : ℂ) =
          (v₁ ((k + 1 : ℕ) : ℤ) + v₁ (-((k + 1 : ℕ) : ℤ))) / (Real.sqrt 2 : ℂ) +
            (v₂ ((k + 1 : ℕ) : ℤ) + v₂ (-((k + 1 : ℕ) : ℤ))) / (Real.sqrt 2 : ℂ)
        simp only [lp.coeFn_add, Pi.add_apply]; ring
    · simp only [Prod.snd_add, WithLp.ofLp_add, lp.coeFn_add, Pi.add_apply,
        WithLp.ofLp_toLp, evenOddToFun]
      ring
  map_smul' c v := by
    apply WithLp.ofLp_injective 2
    ext m
    · cases m with
      | zero => rfl
      | succ k =>
        change ((c • v) ((k + 1 : ℕ) : ℤ) + (c • v) (-((k + 1 : ℕ) : ℤ))) /
            (Real.sqrt 2 : ℂ) =
          c * ((v ((k + 1 : ℕ) : ℤ) + v (-((k + 1 : ℕ) : ℤ))) / (Real.sqrt 2 : ℂ))
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [Prod.smul_snd, WithLp.ofLp_smul, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply, WithLp.ofLp_toLp, evenOddToFun]
      ring
  left_inv v := by
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
    have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
    ext k
    cases k with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ m =>
        change (((v ((m + 1 : ℕ) : ℤ) + v (-((m + 1 : ℕ) : ℤ))) / (Real.sqrt 2 : ℂ) -
            Complex.I * ((Complex.I / (Real.sqrt 2 : ℂ)) *
              (v ((m + 1 : ℕ) : ℤ) - v (-((m + 1 : ℕ) : ℤ))))) / (Real.sqrt 2 : ℂ)) =
          (v ((m + 1 : ℕ) : ℤ) : ℂ)
        field_simp [hrt2]; rw [hsq2, Complex.I_sq]; ring
    | negSucc m =>
      have hneg : -((m + 1 : ℕ) : ℤ) = Int.negSucc m := rfl
      change (((v ((m + 1 : ℕ) : ℤ) + v (Int.negSucc m)) / (Real.sqrt 2 : ℂ) +
          Complex.I * ((Complex.I / (Real.sqrt 2 : ℂ)) *
            (v ((m + 1 : ℕ) : ℤ) - v (Int.negSucc m)))) / (Real.sqrt 2 : ℂ)) =
        (v (Int.negSucc m) : ℂ)
      rw [← hneg]
      field_simp [hrt2]; rw [hsq2, Complex.I_sq]; ring
  right_inv w := by
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
    have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
    apply WithLp.ofLp_injective 2
    ext m
    · cases m with
      | zero => rfl
      | succ k =>
        set a := (WithLp.ofLp w).1 (k + 1)
        set b := (WithLp.ofLp w).2 k
        change (((a - Complex.I * b) / (Real.sqrt 2 : ℂ) +
            (a + Complex.I * b) / (Real.sqrt 2 : ℂ)) / (Real.sqrt 2 : ℂ)) = a
        field_simp [hrt2]; rw [hsq2]; ring
    · set a := (WithLp.ofLp w).1 (m + 1)
      set b := (WithLp.ofLp w).2 m
      change (Complex.I / (Real.sqrt 2 : ℂ)) *
          ((a - Complex.I * b) / (Real.sqrt 2 : ℂ) -
            (a + Complex.I * b) / (Real.sqrt 2 : ℂ)) = b
      calc (Complex.I / (Real.sqrt 2 : ℂ)) *
            ((a - Complex.I * b) / (Real.sqrt 2 : ℂ) -
              (a + Complex.I * b) / (Real.sqrt 2 : ℂ))
          = (-(2 * Complex.I ^ 2 * b)) / (Real.sqrt 2 : ℂ) ^ 2 := by ring
        _ = b := by rw [Complex.I_sq, hsq2]; ring
  norm_map' v := by
    change ‖evenOddToFun v‖ = ‖v‖
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [withLp_prod_norm_sq, lp_norm_sq_eq_tsum_nat, lp_norm_sq_eq_tsum_nat,
      lp_norm_sq_eq_tsum_int]
    have hE_sum := summable_lp_norm_sq_nat (evenOddToFun v).fst
    have hO_sum := summable_lp_norm_sq_nat (evenOddToFun v).snd
    have hE_tail : Summable (fun k : ℕ ↦ ‖(evenOddToFun v).fst (k + 1)‖ ^ 2) :=
      (summable_nat_add_iff 1).mpr hE_sum
    rw [hE_sum.tsum_eq_zero_add, add_assoc, ← hE_tail.tsum_add hO_sum,
      tsum_int_eq_zero_add_pairs (summable_lp_norm_sq_z v)]
    change ‖v 0‖ ^ 2 + ∑' k : ℕ, (‖(evenOddToFun v).fst (k + 1)‖ ^ 2 +
        ‖(evenOddToFun v).snd k‖ ^ 2) = _
    congr 1
    refine tsum_congr fun k ↦ parallelogram_pair_sq _ _

@[simp]
theorem evenOddIsometry_fst_zero (v : lp (fun _ : ℤ ↦ ℂ) 2) :
    (evenOddIsometry v).fst 0 = v 0 := by
  unfold evenOddIsometry evenOddToFun; rfl

@[simp]
theorem evenOddIsometry_fst_succ (v : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℕ) :
    (evenOddIsometry v).fst (k + 1) =
      (v ((k + 1 : ℕ) : ℤ) + v (-((k + 1 : ℕ) : ℤ))) / (Real.sqrt 2 : ℂ) := by
  unfold evenOddIsometry evenOddToFun; rfl

@[simp]
theorem evenOddIsometry_snd (v : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℕ) :
    (evenOddIsometry v).snd k =
      (Complex.I / (Real.sqrt 2 : ℂ)) *
        (v ((k + 1 : ℕ) : ℤ) - v (-((k + 1 : ℕ) : ℤ))) := by
  unfold evenOddIsometry evenOddToFun; rfl

@[simp]
theorem evenOddIsometry_symm_zero
    (w : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)) :
    evenOddIsometry.symm w 0 = w.fst 0 := by
  unfold evenOddIsometry evenOddInvFun; rfl

theorem evenOddIsometry_symm_nat_succ
    (w : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)) (k : ℕ) :
    evenOddIsometry.symm w ((k + 1 : ℕ) : ℤ) =
      (w.fst (k + 1) - Complex.I * w.snd k) / (Real.sqrt 2 : ℂ) := by
  unfold evenOddIsometry evenOddInvFun; rfl

theorem evenOddIsometry_symm_neg_succ
    (w : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)) (k : ℕ) :
    evenOddIsometry.symm w (-((k + 1 : ℕ) : ℤ)) =
      (w.fst (k + 1) + Complex.I * w.snd k) / (Real.sqrt 2 : ℂ) := by
  have hneg : -((k + 1 : ℕ) : ℤ) = Int.negSucc k := rfl
  rw [hneg]
  unfold evenOddIsometry evenOddInvFun; rfl

theorem evenOddIsometry_fst_im_eq_zero_of_hermitian {v : lp (fun _ : ℤ ↦ ℂ) 2}
    (hv : ∀ k : ℤ, v (-k) = star (v k)) (m : ℕ) :
    ((evenOddIsometry v).fst m).im = 0 := by
  cases m with
  | zero =>
    rw [evenOddIsometry_fst_zero]
    have h0 := congrArg Complex.im (hv 0)
    simp only [neg_zero, RCLike.star_def, Complex.conj_im] at h0
    linarith
  | succ k =>
    rw [evenOddIsometry_fst_succ, hv ((k + 1 : ℕ) : ℤ)]
    have him : (v ((k + 1 : ℕ) : ℤ) + star (v ((k + 1 : ℕ) : ℤ))).im = 0 := by
      simp [RCLike.star_def]
    have hre : v ((k + 1 : ℕ) : ℤ) + star (v ((k + 1 : ℕ) : ℤ)) =
        (((v ((k + 1 : ℕ) : ℤ) + star (v ((k + 1 : ℕ) : ℤ))).re : ℝ) : ℂ) :=
      Complex.ext rfl him
    rw [hre, ← Complex.ofReal_div, Complex.ofReal_im]

theorem evenOddIsometry_snd_im_eq_zero_of_hermitian {v : lp (fun _ : ℤ ↦ ℂ) 2}
    (hv : ∀ k : ℤ, v (-k) = star (v k)) (m : ℕ) :
    ((evenOddIsometry v).snd m).im = 0 := by
  rw [evenOddIsometry_snd, hv ((m + 1 : ℕ) : ℤ)]
  have hdiff : v ((m + 1 : ℕ) : ℤ) - star (v ((m + 1 : ℕ) : ℤ)) =
      ((2 * (v ((m + 1 : ℕ) : ℤ)).im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [RCLike.star_def]; ring
  rw [hdiff]
  set imv : ℝ := (v ((m + 1 : ℕ) : ℤ)).im
  have hprod : (Complex.I / (Real.sqrt 2 : ℂ)) * (((2 * imv : ℝ) : ℂ) * Complex.I) =
      ((-(2 * imv / Real.sqrt 2) : ℝ) : ℂ) := by
    push_cast
    calc (Complex.I / (Real.sqrt 2 : ℂ)) * (2 * (imv : ℂ) * Complex.I)
        = (Complex.I ^ 2 * (2 * (imv : ℂ))) / (Real.sqrt 2 : ℂ) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [hprod, Complex.ofReal_im]

end EvenOddIsometry

section DirectProduct

/-- Orthogonal direct sum `A ⊕ B` on `WithLp 2 (H₁ × H₂)` for unbounded operators `A` and `B`. -/
def prodDirectOp {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (A : H₁ →ₗ.[ℂ] H₁) (B : H₂ →ₗ.[ℂ] H₂) :
    WithLp 2 (H₁ × H₂) →ₗ.[ℂ] WithLp 2 (H₁ × H₂) :=
  A.withLpProdMap 2 B

theorem prodDirectOp_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (A : H₁ →ₗ.[ℂ] H₁) (B : H₂ →ₗ.[ℂ] H₂) :
    prodDirectOp A B = A.withLpProdMap 2 B := by
  unfold prodDirectOp; rfl

@[simp]
theorem mem_prodDirectOp_domain {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {A : H₁ →ₗ.[ℂ] H₁} {B : H₂ →ₗ.[ℂ] H₂} {x : WithLp 2 (H₁ × H₂)} :
    x ∈ (prodDirectOp A B).domain ↔ x.fst ∈ A.domain ∧ x.snd ∈ B.domain :=
  LinearPMap.mem_withLpProdMap_domain

@[simp]
theorem prodDirectOp_apply_fst {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {A : H₁ →ₗ.[ℂ] H₁} {B : H₂ →ₗ.[ℂ] H₂} (x : (prodDirectOp A B).domain) :
    (prodDirectOp A B x).fst = A ⟨(x : WithLp 2 (H₁ × H₂)).fst,
      (mem_prodDirectOp_domain.mp x.2).1⟩ :=
  LinearPMap.withLpProdMap_apply_fst x

@[simp]
theorem prodDirectOp_apply_snd {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {A : H₁ →ₗ.[ℂ] H₁} {B : H₂ →ₗ.[ℂ] H₂} (x : (prodDirectOp A B).domain) :
    (prodDirectOp A B x).snd = B ⟨(x : WithLp 2 (H₁ × H₂)).snd,
      (mem_prodDirectOp_domain.mp x.2).2⟩ :=
  LinearPMap.withLpProdMap_apply_snd x

theorem prodDirectOp_apply_toLp {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {A : H₁ →ₗ.[ℂ] H₁} {B : H₂ →ₗ.[ℂ] H₂} (x : A.domain) (y : B.domain) :
    prodDirectOp A B ⟨WithLp.toLp 2 ((x : H₁), (y : H₂)),
        mem_prodDirectOp_domain.mpr ⟨x.2, y.2⟩⟩ =
      WithLp.toLp 2 (A x, B y) := by
  exact LinearPMap.withLpProdMap_apply_toLp x y

theorem isFormalAdjoint_prodDirectOp {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {A : H₁ →ₗ.[ℂ] H₁} {B : H₂ →ₗ.[ℂ] H₂}
    (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B) :
    (prodDirectOp A B).IsFormalAdjoint (prodDirectOp A B) := by
  intro x y
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, prodDirectOp_apply_fst, prodDirectOp_apply_snd]
  rw [hA ⟨(x : WithLp 2 (H₁ × H₂)).fst, _⟩ ⟨(y : WithLp 2 (H₁ × H₂)).fst, _⟩,
    hB ⟨(x : WithLp 2 (H₁ × H₂)).snd, _⟩ ⟨(y : WithLp 2 (H₁ × H₂)).snd, _⟩]

theorem isSelfAdjoint_prodDirectOp {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {A : H₁ →ₗ.[ℂ] H₁} {B : H₂ →ₗ.[ℂ] H₂}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (prodDirectOp A B) := by
  refine LinearPMap.isSelfAdjoint_of_surjective_addSub (prodDirectOp A B)
    (isFormalAdjoint_prodDirectOp hA.isFormalAdjoint hB.isFormalAdjoint) ?_ ?_
  · intro φ
    obtain ⟨x, hx⟩ := hA.smul_sub_surjective (c := -Complex.I) (by simp) (-φ.fst)
    obtain ⟨y, hy⟩ := hB.smul_sub_surjective (c := -Complex.I) (by simp) (-φ.snd)
    refine ⟨⟨WithLp.toLp 2 ((x : H₁), (y : H₂)), mem_prodDirectOp_domain.mpr ⟨x.2, y.2⟩⟩, ?_⟩
    apply WithLp.ofLp_injective 2
    ext <;> simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd,
      WithLp.ofLp_fst, WithLp.ofLp_snd, prodDirectOp_apply_toLp, WithLp.toLp_fst, WithLp.toLp_snd]
    · rw [← neg_neg φ.fst, ← hx, neg_sub, neg_smul, sub_eq_add_neg, neg_neg, add_comm]
    · rw [← neg_neg φ.snd, ← hy, neg_sub, neg_smul, sub_eq_add_neg, neg_neg, add_comm]
  · intro φ
    obtain ⟨x, hx⟩ := hA.smul_sub_surjective (c := Complex.I) (by simp) (-φ.fst)
    obtain ⟨y, hy⟩ := hB.smul_sub_surjective (c := Complex.I) (by simp) (-φ.snd)
    refine ⟨⟨WithLp.toLp 2 ((x : H₁), (y : H₂)), mem_prodDirectOp_domain.mpr ⟨x.2, y.2⟩⟩, ?_⟩
    apply WithLp.ofLp_injective 2
    ext <;> simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.smul_fst, WithLp.smul_snd,
      WithLp.ofLp_fst, WithLp.ofLp_snd, prodDirectOp_apply_toLp, WithLp.toLp_fst, WithLp.toLp_snd]
    · rw [← neg_neg φ.fst, ← hx, neg_sub]
    · rw [← neg_neg φ.snd, ← hy, neg_sub]

private lemma isResolventAt_prodDirectOp {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {A : H₁ →ₗ.[ℂ] H₁} {B : H₂ →ₗ.[ℂ] H₂} {z : ℂ} {R₁ : H₁ →L[ℂ] H₁} {R₂ : H₂ →L[ℂ] H₂}
    (hR₁ : A.IsResolventAt z R₁) (hR₂ : B.IsResolventAt z R₂) :
    (prodDirectOp A B).IsResolventAt z
      (((WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.toContinuousLinearMap ∘L
          ContinuousLinearMap.inl ℂ H₁ H₂ ∘L R₁ ∘L WithLp.fstL 2 ℂ H₁ H₂) +
        ((WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.toContinuousLinearMap ∘L
          ContinuousLinearMap.inr ℂ H₁ H₂ ∘L R₂ ∘L WithLp.sndL 2 ℂ H₁ H₂)) := by
  refine ⟨fun y ↦ mem_prodDirectOp_domain.mpr ⟨?_, ?_⟩, fun y ↦ ?_, fun x ↦ ?_⟩
  · simpa using hR₁.mem_domain y.fst
  · simpa using hR₂.mem_domain y.snd
  · apply WithLp.ofLp_injective 2
    ext <;> simp only [WithLp.add_fst, WithLp.add_snd, WithLp.sub_fst, WithLp.sub_snd,
      WithLp.smul_fst, WithLp.smul_snd, WithLp.ofLp_fst, WithLp.ofLp_snd,
      prodDirectOp_apply_fst, prodDirectOp_apply_snd, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
      WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.fstL_apply, WithLp.sndL_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, add_zero, zero_add]
    · exact hR₁.smul_sub_apply y.fst
    · exact hR₂.smul_sub_apply y.snd
  · apply WithLp.ofLp_injective 2
    ext <;> simp only [WithLp.add_fst, WithLp.add_snd, WithLp.ofLp_fst, WithLp.ofLp_snd, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
      WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.fstL_apply, WithLp.sndL_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, add_zero, zero_add, WithLp.sub_fst,
      WithLp.sub_snd, WithLp.smul_fst, WithLp.smul_snd, prodDirectOp_apply_fst,
      prodDirectOp_apply_snd]
    · exact hR₁.apply_smul_sub ⟨(x : WithLp 2 (H₁ × H₂)).fst, (mem_prodDirectOp_domain.mp x.2).1⟩
    · exact hR₂.apply_smul_sub ⟨(x : WithLp 2 (H₁ × H₂)).snd, (mem_prodDirectOp_domain.mp x.2).2⟩

theorem hasCompactResolvent_prodDirectOp {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {A : H₁ →ₗ.[ℂ] H₁} {B : H₂ →ₗ.[ℂ] H₂}
    (hAsa : IsSelfAdjoint A) (hBsa : IsSelfAdjoint B)
    (hAc : A.HasCompactResolvent) (hBc : B.HasCompactResolvent) :
    (prodDirectOp A B).HasCompactResolvent := by
  have hz₁ := hAsa.I_mem_resolventSet
  have hz₂ := hBsa.I_mem_resolventSet
  have hres := isResolventAt_prodDirectOp (LinearPMap.isResolventAt_resolvent hz₁)
    (LinearPMap.isResolventAt_resolvent hz₂)
  refine LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent hres.mem_resolventSet ?_
  rw [LinearPMap.resolvent_eq_of_isResolventAt hres]
  have hc₁ : IsCompactOperator (A.resolvent Complex.I) := hAc.isCompactOperator_resolvent hz₁
  have hc₂ : IsCompactOperator (B.resolvent Complex.I) := hBc.isCompactOperator_resolvent hz₂
  exact (((hc₁.comp_clm (WithLp.fstL 2 ℂ H₁ H₂)).clm_comp
      (ContinuousLinearMap.inl ℂ H₁ H₂)).clm_comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.toContinuousLinearMap).add
    ((((hc₂.comp_clm (WithLp.sndL 2 ℂ H₁ H₂)).clm_comp
      (ContinuousLinearMap.inr ℂ H₁ H₂)).clm_comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.toContinuousLinearMap))

theorem hasLowerBound_prodDirectOp {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {A : H₁ →ₗ.[ℂ] H₁} {B : H₂ →ₗ.[ℂ] H₂} {γ : ℝ}
    (hA : A.HasLowerBound γ) (hB : B.HasLowerBound γ) :
    (prodDirectOp A B).HasLowerBound γ := by
  rw [LinearPMap.hasLowerBound_def]
  intro x
  have h1 : γ * ‖(x : WithLp 2 (H₁ × H₂)).fst‖ ^ 2 ≤
      RCLike.re ⟪(x : WithLp 2 (H₁ × H₂)).fst,
        A ⟨(x : WithLp 2 (H₁ × H₂)).fst, (mem_prodDirectOp_domain.mp x.2).1⟩⟫_ℂ :=
    hA.le_re_inner ⟨(x : WithLp 2 (H₁ × H₂)).fst, (mem_prodDirectOp_domain.mp x.2).1⟩
  have h2 : γ * ‖(x : WithLp 2 (H₁ × H₂)).snd‖ ^ 2 ≤
      RCLike.re ⟪(x : WithLp 2 (H₁ × H₂)).snd,
        B ⟨(x : WithLp 2 (H₁ × H₂)).snd, (mem_prodDirectOp_domain.mp x.2).2⟩⟫_ℂ :=
    hB.le_re_inner ⟨(x : WithLp 2 (H₁ × H₂)).snd, (mem_prodDirectOp_domain.mp x.2).2⟩
  rw [withLp_prod_norm_sq, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, prodDirectOp_apply_fst, prodDirectOp_apply_snd,
    RCLike.re_to_complex, Complex.add_re] at h1 h2 ⊢
  linarith

end DirectProduct

end Papers.arxiv_2304_13239
