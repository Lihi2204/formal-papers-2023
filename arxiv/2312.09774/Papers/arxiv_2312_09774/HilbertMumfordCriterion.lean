module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Mordant, "A note on the
   semistability of singular projective hypersurfaces", arXiv:2312.09774,
   https://arxiv.org/abs/2312.09774, DOI: https://doi.org/10.1007/s00209-024-03472-1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Papers.arxiv_2312_09774.AlphaDegree

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Sufficiency of the Hilbert–Mumford Numerical Criterion for Hypersurfaces

This module completes the proof of Proposition 2.2 of Thomas Mordant,
*A note on the semistability of singular projective hypersurfaces* (`arXiv:2312.09774`),
establishing the sufficiency direction of the Hilbert–Mumford numerical criterion via the
Cartan decomposition over valuation subrings (`cartan_decomp_valuationSubring`), convex-hull
weight separation (`exists_int_sep_of_zero_not_mem_qConvHull`), Noether normalization, and
Hilbert's Nullstellensatz.

## Main declarations

* `Papers.arxiv_2312_09774.isGITSemistable_of_forall_alphaDeg_nonneg`,
  `Papers.arxiv_2312_09774.isGITSemistable_iff_forall_alphaDeg_nonneg`,
  `Papers.arxiv_2312_09774.isGITSemistable_iff_forall_monotone_alphaDeg_nonneg`.
* `Papers.arxiv_2312_09774.isGITStable_of_forall_alphaDeg_pos`,
  `Papers.arxiv_2312_09774.isGITStable_iff_forall_alphaDeg_pos`,
  `Papers.arxiv_2312_09774.isGITStable_iff_forall_monotone_alphaDeg_pos`.

## Source correspondence

* `main.tex` (`arXiv:2312.09774`), Section `\label{secHM}`:
  * `\label{degree and HM}`: `isGITSemistable_iff_forall_alphaDeg_nonneg`,
    `isGITSemistable_iff_forall_monotone_alphaDeg_nonneg`,
    `isGITStable_iff_forall_alphaDeg_pos`, `isGITStable_iff_forall_monotone_alphaDeg_pos`.

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2312_09774
open MvPolynomial TauCeti.AlgebraicGeometry.KempfFlag
open scoped BigOperators Matrix
section SufficiencyHM
universe u
variable {N : ℕ}
/-! ### 1. Monomial Weight Products and Convex / Ordered-Group Weight Separation -/
private noncomputable def monomialWeightProduct {L : Type*} [Field L]
    (t : Fin (N + 1) → Lˣ) (w : Fin (N + 1) →₀ ℕ) : L :=
  ∏ i : Fin (N + 1), (((t i) ^ (w i) : Lˣ) : L)
private theorem monomialWeightProduct_add {L : Type*} [Field L]
    (t : Fin (N + 1) → Lˣ) (w₁ w₂ : Fin (N + 1) →₀ ℕ) :
    monomialWeightProduct t (w₁ + w₂) =
      monomialWeightProduct t w₁ * monomialWeightProduct t w₂ := by
  simp only [monomialWeightProduct, Finsupp.coe_add, Pi.add_apply, pow_add, Units.val_mul,
    Finset.prod_mul_distrib]
private theorem monomialWeightProduct_nsmul {L : Type*} [Field L]
    (t : Fin (N + 1) → Lˣ) (a : ℕ) (w : Fin (N + 1) →₀ ℕ) :
    monomialWeightProduct t (a • w) = (monomialWeightProduct t w) ^ a := by
  induction a with
  | zero => simp [monomialWeightProduct]
  | succ a ih => rw [succ_nsmul, monomialWeightProduct_add, ih, pow_succ]
private theorem monomialWeightProduct_of_eq_smul_ones {L : Type*} [Field L]
    (t : Fin (N + 1) → Lˣ) (w : Fin (N + 1) →₀ ℕ) (c : ℕ) (hw : ∀ i, w i = c) :
    monomialWeightProduct t w = (∏ i : Fin (N + 1), ((t i : Lˣ) : L)) ^ c := by
  simp only [monomialWeightProduct, hw, Units.val_pow_eq_pow_val, Finset.prod_pow]

private lemma coeff_glDiagonal_mul_mwp {R L : Type*} [CommRing R] [Field L] [Algebra R L]
    (hinj : Function.Injective (algebraMap R L))
    (F₁ : MvPolynomial (Fin (N + 1)) R) (t : Fin (N + 1) → Lˣ) (w : Fin (N + 1) →₀ ℕ) :
    (MvPolynomial.linearSubst (glDiagonal t).val (F₁.map (algebraMap R L))).coeff w =
      algebraMap R L (F₁.coeff w) * monomialWeightProduct t w := by
  classical
  rw [linearSubst_glDiagonal_apply, MvPolynomial.coeff_sum]
  by_cases hw : w ∈ (F₁.map (algebraMap R L)).support
  · rw [Finset.sum_eq_single w]
    · rw [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_one,
        MvPolynomial.coeff_map, monomialWeightProduct]
    · intro m _ hmw; rw [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, ite_eq_right hmw]
    · intro hnot; exact absurd hw hnot
  · have h0 : F₁.coeff w = 0 := by
      have hmap0 := MvPolynomial.notMem_support_iff.mp hw
      rw [MvPolynomial.coeff_map] at hmap0
      exact hinj (hmap0.trans (map_zero _).symm)
    rw [h0, map_zero, zero_mul]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmw : m ≠ w := fun h ↦ hw (h ▸ hm)
    rw [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, ite_eq_right hmw]

private lemma mul_mem_nonunits_left_val {L : Type*} [Field L] (R : ValuationSubring L)
    (r : R) {x : L} (hx : x ∈ R.nonunits) : (r : L) * x ∈ R.nonunits :=
  R.coe_mem_nonunits_iff.mpr
    (Ideal.mul_mem_left _ r ((R.coe_mem_nonunits_iff (a := ⟨x, R.nonunits_subset hx⟩)).mp hx))

private lemma prod_mem_nonunits_of_pos_exp {L : Type*} [Field L] (R : ValuationSubring L)
    {ι : Type*} (S : Finset ι) (f : ι → L) (a : ι → ℕ)
    (hf : ∀ x ∈ S, f x ∈ R.nonunits) (hpos : ∃ x ∈ S, 0 < a x) :
    ∏ x ∈ S, f x ^ a x ∈ R.nonunits := by
  classical
  obtain ⟨x₀, hx₀S, ha₀⟩ := hpos
  have hsplit : ∏ x ∈ S, f x ^ a x = f x₀ * (f x₀ ^ (a x₀ - 1) * ∏ x ∈ S.erase x₀, f x ^ a x) := by
    rw [← Finset.mul_prod_erase S (fun x ↦ f x ^ a x) hx₀S, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel ha₀]
  rw [hsplit, mul_comm]
  have hrest : f x₀ ^ (a x₀ - 1) * ∏ x ∈ S.erase x₀, f x ^ a x ∈ R :=
    R.toSubring.mul_mem (R.toSubring.pow_mem (R.nonunits_subset (hf x₀ hx₀S)) _)
      (R.toSubring.prod_mem fun x hx ↦
        R.toSubring.pow_mem (R.nonunits_subset (hf x (Finset.mem_of_mem_erase hx))) _)
  exact mul_mem_nonunits_left_val R ⟨_, hrest⟩ (hf x₀ hx₀S)

private lemma clear_den_rat_mul (q : ℚ) {D : ℕ} (hdvd : q.den ∣ D) :
    ((q.num * ((D / q.den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * q := by
  have hden_pos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.pos
  have hD_eq : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  push_cast
  conv_rhs => rw [← Rat.num_div_den q]
  field_simp [hden_pos.ne']
  calc (q.num : ℚ) * ((D / q.den : ℕ) : ℚ) * (q.den : ℚ)
      = (q.num : ℚ) * (((D / q.den : ℕ) : ℚ) * (q.den : ℚ)) := by ring
    _ = (q.num : ℚ) * (D : ℚ) := by rw [hD_eq]

private def centeredExponent (w : Fin (N + 1) →₀ ℕ) : Fin (N + 1) → ℤ :=
  fun i ↦ (N + 1 : ℤ) * (w i : ℤ) - (∑ j : Fin (N + 1), (w j : ℤ))

private def dualZeroSumWeights (β : Fin (N + 1) → ℤ) : Fin (N + 1) → ℤ :=
  fun i ↦ (∑ j : Fin (N + 1), β j) - (N + 1 : ℤ) * β i

private lemma sum_dualZeroSumWeights (β : Fin (N + 1) → ℤ) :
    ∑ i : Fin (N + 1), dualZeroSumWeights β i = 0 := by
  simp only [dualZeroSumWeights, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  push_cast; ring

private lemma alphaMonomialDeg_dualZeroSumWeights (β : Fin (N + 1) → ℤ)
    (w : Fin (N + 1) →₀ ℕ) :
    alphaMonomialDeg (dualZeroSumWeights β) w =
      -(∑ i : Fin (N + 1), centeredExponent w i * β i) := by
  simp only [alphaMonomialDeg_def, dualZeroSumWeights, centeredExponent, mul_sub, sub_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [neg_sub]; congr 1; exact Finset.sum_congr rfl fun x _ ↦ by ring

private lemma sum_centeredExponent_smul {Γ : Type*} [AddCommGroup Γ]
    (γ : Fin (N + 1) → Γ) (hsum : ∑ i, γ i = 0) (w : Fin (N + 1) →₀ ℕ) :
    ∑ i : Fin (N + 1), centeredExponent w i • γ i =
      (N + 1 : ℤ) • (∑ i : Fin (N + 1), (w i : ℤ) • γ i) := by
  simp only [centeredExponent, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum,
    hsum, smul_zero, sub_zero]

private theorem exists_sep_weights_of_strict_nonunits {L : Type*} [Field L]
    (R : ValuationSubring L) (t : Fin (N + 1) → Lˣ)
    (hdet_val : R.valuation (∏ i : Fin (N + 1), ((t i : Lˣ) : L)) = 1)
    (S : Finset (Fin (N + 1) →₀ ℕ)) (hS : S.Nonempty)
    (hS_nu : ∀ w ∈ S, monomialWeightProduct t w ∈ R.nonunits) :
    ∃ α : Fin (N + 1) → ℤ, α ≠ 0 ∧ (∑ i, α i = 0) ∧
      ∀ w ∈ S, alphaMonomialDeg α w < 0 := by
  classical
  let u : (Fin (N + 1) →₀ ℕ) → (Fin (N + 1) → ℤ) := centeredExponent
  let toQ : (Fin (N + 1) → ℤ) → (Fin (N + 1) → ℚ) := fun v i ↦ (v i : ℚ)
  have htoQ_inj : Function.Injective toQ := fun _ _ h ↦
    funext fun i ↦ Int.cast_injective (congrFun h i)
  let S' : Finset (Fin (N + 1) → ℤ) := S.image u
  have h0_not_mem : (0 : Fin (N + 1) → ℚ) ∉ qConvHull (S'.image toQ) := by
    rintro ⟨c, hc0, hc1, hsum0⟩
    let D : ℕ := ∏ v ∈ S', (c (toQ v)).den
    have hD_pos : 0 < D := Finset.prod_pos fun v _ ↦ (c (toQ v)).pos
    let a : (Fin (N + 1) → ℤ) → ℕ := fun v ↦
      ((c (toQ v)).num * ((D / (c (toQ v)).den : ℕ) : ℤ)).toNat
    have ha_cast : ∀ v ∈ S', ((a v : ℕ) : ℚ) = (D : ℚ) * c (toQ v) := by
      intro v hv
      have hnn : 0 ≤ (c (toQ v)).num * ((D / (c (toQ v)).den : ℕ) : ℤ) :=
        mul_nonneg (Rat.num_nonneg.mpr (hc0 _ (Finset.mem_image_of_mem toQ hv)))
          (Int.natCast_nonneg _)
      have hdvd : (c (toQ v)).den ∣ D := Finset.dvd_prod_of_mem (fun y ↦ (c (toQ y)).den) hv
      rw [← Int.cast_natCast (R := ℚ), Int.toNat_of_nonneg hnn, clear_den_rat_mul _ hdvd]
    have hsum_a : ∑ v ∈ S', a v = D := by
      have hq : ((∑ v ∈ S', a v : ℕ) : ℚ) = (D : ℚ) := by
        rw [Nat.cast_sum, Finset.sum_congr rfl ha_cast, ← Finset.mul_sum,
          ← Finset.sum_image (fun _ _ _ _ h ↦ htoQ_inj h), hc1, mul_one]
      exact_mod_cast hq
    have hex_pos : ∃ v ∈ S', 0 < a v := by
      by_contra hnone; push Not at hnone
      have hall0 : ∑ v ∈ S', a v = 0 :=
        Finset.sum_eq_zero fun v hv ↦ Nat.eq_zero_of_le_zero (hnone v hv)
      omega
    have hsum_v : ∀ i : Fin (N + 1), ∑ v ∈ S', (a v : ℤ) * v i = 0 := by
      intro i
      have hq : ((∑ v ∈ S', (a v : ℤ) * v i : ℤ) : ℚ) = 0 := by
        rw [Int.cast_sum]
        have hrew : ∑ v ∈ S', (((a v : ℤ) * v i : ℤ) : ℚ) =
            (D : ℚ) * (∑ x ∈ S'.image toQ, c x • x) i := by
          rw [Finset.sum_apply, Finset.sum_image (fun _ _ _ _ h ↦ htoQ_inj h), Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [Int.cast_mul, Int.cast_natCast, ha_cast v hv]; simp [toQ, mul_assoc]
        rw [hrew, ← hsum0]; simp
      exact_mod_cast hq
    obtain ⟨v₀, hv₀S', hav₀⟩ := hex_pos
    obtain ⟨w₀, hw₀S, rfl⟩ := Finset.mem_image.mp hv₀S'
    let rep : (Fin (N + 1) → ℤ) → (Fin (N + 1) →₀ ℕ) := fun v ↦
      if hv : v ∈ S' then Classical.choose (Finset.mem_image.mp hv) else 0
    have hrep_mem : ∀ v ∈ S', rep v ∈ S := fun v hv ↦ by
      simp only [rep, dite_eq_left hv]; exact (Classical.choose_spec (Finset.mem_image.mp hv)).1
    have hrep_u : ∀ v ∈ S', u (rep v) = v := fun v hv ↦ by
      simp only [rep, dite_eq_left hv]; exact (Classical.choose_spec (Finset.mem_image.mp hv)).2
    let W : Fin (N + 1) →₀ ℕ := ∑ v ∈ S', a v • rep v
    have hW_apply : ∀ (T : Finset (Fin (N + 1) → ℤ)) (k : Fin (N + 1)),
        (∑ v ∈ T, a v • rep v) k = ∑ v ∈ T, a v * rep v k := by
      intro T k; induction T using Finset.induction_on with
      | empty => simp
      | insert x T hx _ => simp [Finset.sum_insert hx]
    have hW_const : ∀ i : Fin (N + 1), W i = W 0 := by
      intro i
      have hi0 := hsum_v i
      have h00 := hsum_v 0
      have hrew : ∀ k : Fin (N + 1),
          ∑ v ∈ S', (a v : ℤ) * v k =
            (N + 1 : ℤ) * (W k : ℤ) - ∑ v ∈ S', (a v : ℤ) * (∑ j, (rep v j : ℤ)) := by
        intro k
        have h1 : ∑ v ∈ S', (a v : ℤ) * v k =
            ∑ v ∈ S', (a v : ℤ) * ((N + 1 : ℤ) * (rep v k : ℤ) - ∑ j, (rep v j : ℤ)) := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [show v k = u (rep v) k by rw [hrep_u v hv]]; simp [u, centeredExponent]
        rw [h1]
        simp only [mul_sub, Finset.sum_sub_distrib, W, hW_apply, Nat.cast_sum, Nat.cast_mul,
          Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun v _ ↦ by ring
      rw [hrew i] at hi0; rw [hrew 0] at h00
      have hN1 : (N + 1 : ℤ) ≠ 0 := by positivity
      exact Nat.cast_injective (mul_left_cancel₀ hN1 (by linarith))
    have hprod_nu : ∏ v ∈ S', (monomialWeightProduct t (rep v)) ^ (a v) ∈ R.nonunits :=
      prod_mem_nonunits_of_pos_exp R S' (fun v ↦ monomialWeightProduct t (rep v)) a
        (fun v hv ↦ hS_nu _ (hrep_mem v hv)) ⟨u w₀, hv₀S', hav₀⟩
    have hprod_eq : ∏ v ∈ S', (monomialWeightProduct t (rep v)) ^ (a v) =
        (∏ i : Fin (N + 1), ((t i : Lˣ) : L)) ^ (W 0) := by
      simp_rw [← monomialWeightProduct_nsmul]
      have hsum_mwp : ∀ (T : Finset (Fin (N + 1) → ℤ)),
          ∏ v ∈ T, monomialWeightProduct t (a v • rep v) =
            monomialWeightProduct t (∑ v ∈ T, a v • rep v) := by
        intro T; induction T using Finset.induction_on with
        | empty => simp [monomialWeightProduct]
        | insert x T hx ih =>
          rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, monomialWeightProduct_add]
      rw [hsum_mwp S']; exact monomialWeightProduct_of_eq_smul_ones t W (W 0) hW_const
    rw [hprod_eq] at hprod_nu
    have hlt : R.valuation ((∏ i : Fin (N + 1), ((t i : Lˣ) : L)) ^ (W 0)) < 1 :=
      R.mem_nonunits_iff.mp hprod_nu
    rw [map_pow, hdet_val, one_pow] at hlt
    exact lt_irrefl 1 hlt
  obtain ⟨β, hβ⟩ := exists_int_sep_of_zero_not_mem_qConvHull (hS.image u) h0_not_mem
  refine ⟨dualZeroSumWeights β, ?_, sum_dualZeroSumWeights β, fun w hw ↦ ?_⟩
  · obtain ⟨w₀, hw₀⟩ := hS
    intro h0
    have hlt : alphaMonomialDeg (dualZeroSumWeights β) w₀ < 0 := by
      rw [alphaMonomialDeg_dualZeroSumWeights]
      exact neg_lt_zero.mpr (hβ (u w₀) (Finset.mem_image_of_mem u hw₀))
    rw [h0] at hlt
    simp [alphaMonomialDeg_def] at hlt
  · rw [alphaMonomialDeg_dualZeroSumWeights]
    exact neg_lt_zero.mpr (hβ (u w) (Finset.mem_image_of_mem u hw))

private lemma exists_orth_decomp_rat {ι : Type*} [Fintype ι] (W : Submodule ℚ (ι → ℚ))
    (v : ι → ℚ) : ∃ p y : ι → ℚ, v = p + y ∧ y ∈ W ∧ ∀ z ∈ W, ∑ i, p i * z i = 0 := by
  let Wperp : Submodule ℚ (ι → ℚ) :=
    { carrier := {x | ∀ z ∈ W, ∑ i, x i * z i = 0}
      add_mem' := fun hx hy z hz ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx z hz, hy z hz, add_zero]
      zero_mem' := fun _ _ ↦ by simp
      smul_mem' := fun c x hx z hz ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx z hz, mul_zero] }
  have hinf : W ⊓ Wperp = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hxW, hxP⟩; rw [Submodule.mem_bot]; ext i
    have hsum : ∑ j : ι, x j * x j = 0 := hxP x hxW
    have hle : x i * x i ≤ 0 := by
      have hge := Finset.single_le_sum (f := fun j ↦ x j * x j)
        (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
      linarith
    exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg (x i)))
  let Φ : (ι → ℚ) →ₗ[ℚ] (W →ₗ[ℚ] ℚ) :=
    { toFun := fun x ↦
        { toFun := fun z ↦ ∑ i, x i * z.1 i
          map_add' := fun z₁ z₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c z ↦ by
            simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring }
      map_add' := fun x y ↦ by ext z; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext z; simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          LinearMap.smul_apply, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  have hker : LinearMap.ker Φ = Wperp := by
    ext x; change Φ x = 0 ↔ ∀ z ∈ W, ∑ i, x i * z i = 0
    exact ⟨fun hx z hz ↦ congrArg (fun f : W →ₗ[ℚ] ℚ ↦ f ⟨z, hz⟩) hx,
      fun hx ↦ by ext ⟨z, hz⟩; exact hx z hz⟩
  have hdim_sum : Module.finrank ℚ W + Module.finrank ℚ Wperp ≥ Module.finrank ℚ (ι → ℚ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ; rw [hker] at hrn
    have hle : Module.finrank ℚ (LinearMap.range Φ) ≤ Module.finrank ℚ (W →ₗ[ℚ] ℚ) :=
      Submodule.finrank_le _
    have hdual : Module.finrank ℚ (W →ₗ[ℚ] ℚ) = Module.finrank ℚ W := by
      let bW := Module.finBasis ℚ W
      let eDual : (W →ₗ[ℚ] ℚ) ≃ₗ[ℚ] (Fin (Module.finrank ℚ W) → ℚ) :=
        { toFun := fun f i ↦ f (bW i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
          invFun := fun c ↦ bW.constr ℚ c, left_inv := fun f ↦ bW.ext fun i ↦ by simp,
          right_inv := fun c ↦ funext fun i ↦ by simp }
      rw [eDual.finrank_eq, Module.finrank_fin_fun]
    omega
  have hsup : W ⊔ Wperp = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq W Wperp
    rw [hinf, finrank_bot, add_zero] at hadd
    have hle := Submodule.finrank_le (W ⊔ Wperp); omega
  obtain ⟨y, hy, p, hp, hyp⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : v ∈ W ⊔ Wperp)
  exact ⟨p, y, by rw [← hyp, add_comm], hy, hp⟩

private lemma exists_int_sep_rat_of_zero_not_mem_qConvHull {ι : Type*} [Fintype ι]
    {T : Finset (ι → ℚ)} (hT : T.Nonempty) (h0 : (0 : ι → ℚ) ∉ qConvHull T) :
    ∃ β : ι → ℤ, ∀ q ∈ T, 0 < ∑ i, q i * (β i : ℚ) := by
  classical
  let D : ℕ := ∏ q ∈ T, ∏ i : ι, (q i).den
  have hD_pos : 0 < D := Finset.prod_pos fun q _ ↦ Finset.prod_pos fun i _ ↦ (q i).pos
  let scaleZ : (ι → ℚ) → (ι → ℤ) := fun q i ↦ (q i).num * ((D / (q i).den : ℕ) : ℤ)
  have hscaleZ_cast : ∀ q ∈ T, ∀ i, (scaleZ q i : ℚ) = (D : ℚ) * q i := fun q hq i ↦
    clear_den_rat_mul (q i)
      (dvd_trans (Finset.dvd_prod_of_mem (fun j ↦ (q j).den) (Finset.mem_univ i))
        (Finset.dvd_prod_of_mem (fun r ↦ ∏ j, (r j).den) hq))
  have hscaleZ_inj : Set.InjOn scaleZ T := by
    intro q₁ hq₁ q₂ hq₂ heq; ext i
    have hi := congrArg (fun v : ι → ℤ ↦ (v i : ℚ)) heq
    rw [hscaleZ_cast q₁ hq₁ i, hscaleZ_cast q₂ hq₂ i] at hi
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hD_pos.ne') hi
  let toQ : (ι → ℤ) → (ι → ℚ) := fun v i ↦ (v i : ℚ)
  have htoQ_inj : Function.Injective toQ := fun _ _ h ↦
    funext fun i ↦ Int.cast_injective (congrFun h i)
  let TZ : Finset (ι → ℤ) := T.image scaleZ
  have h0_TZ : (0 : ι → ℚ) ∉ qConvHull (TZ.image toQ) := by
    rintro ⟨c, hc0, hc1, hsum0⟩
    apply h0
    let c' : (ι → ℚ) → ℚ := fun q ↦ if hq : q ∈ T then c (toQ (scaleZ q)) else 0
    have hc'_sum : ∑ q ∈ T, c' q = 1 := by
      have h1 : ∑ x ∈ TZ.image toQ, c x = ∑ v ∈ TZ, c (toQ v) :=
        Finset.sum_image (fun v₁ _ v₂ _ h ↦ htoQ_inj h)
      have h2 : ∑ v ∈ TZ, c (toQ v) = ∑ q ∈ T, c (toQ (scaleZ q)) :=
        Finset.sum_image hscaleZ_inj
      have h3 : ∑ q ∈ T, c' q = ∑ q ∈ T, c (toQ (scaleZ q)) :=
        Finset.sum_congr rfl fun q hq ↦ by simp [c', hq]
      rw [h3, ← h2, ← h1, hc1]
    refine ⟨c', ?_, hc'_sum, ?_⟩
    · intro q hq; simp only [c', dite_eq_left hq]
      exact hc0 _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq))
    · ext i
      have h0i : (D : ℚ) * (∑ q ∈ T, c' q • q) i = 0 := by
        rw [Finset.sum_apply, Finset.mul_sum]
        have hrew : ∑ q ∈ T, (D : ℚ) * (c' q * q i) =
            ∑ q ∈ T, c (toQ (scaleZ q)) * toQ (scaleZ q) i := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          simp only [c', dite_eq_left hq, toQ]
          rw [hscaleZ_cast q hq i]; ring
        have h1 : ∑ x ∈ TZ.image toQ, c x * x i = ∑ v ∈ TZ, c (toQ v) * toQ v i :=
          Finset.sum_image (fun v₁ _ v₂ _ h ↦ htoQ_inj h)
        have h2 : ∑ v ∈ TZ, c (toQ v) * toQ v i =
            ∑ q ∈ T, c (toQ (scaleZ q)) * toQ (scaleZ q) i :=
          Finset.sum_image hscaleZ_inj
        change ∑ q ∈ T, (D : ℚ) * (c' q * q i) = 0
        rw [hrew, ← h2, ← h1]
        have hsum0i := congrFun hsum0 i
        rw [Finset.sum_apply] at hsum0i
        exact hsum0i.symm
      exact ((mul_eq_zero.mp h0i).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')).symm
  obtain ⟨β, hβ⟩ := exists_int_sep_of_zero_not_mem_qConvHull (hT.image scaleZ) h0_TZ
  refine ⟨β, fun q hq ↦ ?_⟩
  have hposZ := hβ (scaleZ q) (Finset.mem_image_of_mem scaleZ hq)
  have hq_pos : (0 : ℚ) < (D : ℚ) * ∑ i, q i * (β i : ℚ) := by
    have hcast : ((∑ i, scaleZ q i * β i : ℤ) : ℚ) = (D : ℚ) * ∑ i, q i * (β i : ℚ) := by
      simp only [Int.cast_sum, Int.cast_mul, hscaleZ_cast q hq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [← hcast]
    exact Int.cast_pos.mpr hposZ
  exact pos_of_mul_pos_right hq_pos (Nat.cast_nonneg D)

private theorem exists_weak_sep_weights_of_nonpos_ordered_group {Γ : Type*}
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (γ : Fin (N + 1) → Γ) (hγ_ne : γ ≠ 0) (hγ_sum : ∑ i, γ i = 0)
    (S : Finset (Fin (N + 1) →₀ ℕ)) (hS_le : ∀ w ∈ S, ∑ i, (w i : ℤ) • γ i ≤ 0) :
    ∃ α : Fin (N + 1) → ℤ, α ≠ 0 ∧ (∑ i, α i = 0) ∧
      ∀ w ∈ S, alphaMonomialDeg α w ≤ 0 := by
  classical
  have hpos_smul : ∀ (n : ℕ) {a : Γ}, 0 < n → a < 0 → (n : ℤ) • a < 0 := fun n _ hn ha ↦
    neg_pos.mp (by rw [← smul_neg]; exact zsmul_pos (neg_pos.mpr ha) (Int.natCast_pos.mpr hn))
  have hex_neg : ∃ i₀ : Fin (N + 1), γ i₀ < 0 := by
    by_contra hall; push Not at hall
    apply hγ_ne; ext i
    have hge := Finset.single_le_sum (fun j _ ↦ hall j) (Finset.mem_univ i)
    rw [hγ_sum] at hge
    exact le_antisymm hge (hall i)
  obtain ⟨i₀, hi₀⟩ := hex_neg
  let u : (Fin (N + 1) →₀ ℕ) → (Fin (N + 1) → ℤ) := centeredExponent
  let u₀ : Fin (N + 1) → ℤ := fun i ↦ (if i = i₀ then (N + 1 : ℤ) else 0) - 1
  let toQ : (Fin (N + 1) → ℤ) → (Fin (N + 1) → ℚ) := fun v i ↦ (v i : ℚ)
  let S_eq := S.filter (fun w ↦ ∑ i, (w i : ℤ) • γ i = 0)
  let S_lt := S.filter (fun w ↦ ∑ i, (w i : ℤ) • γ i < 0)
  let W_eq : Submodule ℚ (Fin (N + 1) → ℚ) :=
    Submodule.span ℚ ((fun w ↦ toQ (u w)) '' (S_eq : Set _))
  have hW_zero : ∀ y ∈ W_eq, ∃ (d : ℕ) (c : Fin (N + 1) → ℤ),
      0 < d ∧ (∀ i, (c i : ℚ) = (d : ℚ) * y i) ∧ ∑ i, c i • γ i = 0 := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ ↦ ∃ (d : ℕ) (c : Fin (N + 1) → ℤ),
        0 < d ∧ (∀ i, (c i : ℚ) = (d : ℚ) * y i) ∧ ∑ i, c i • γ i = 0) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨1, u w, Nat.one_pos, fun i ↦ by simp [toQ], ?_⟩
      rw [sum_centeredExponent_smul γ hγ_sum, (Finset.mem_filter.mp hw).2, smul_zero]
    · exact ⟨1, 0, Nat.one_pos, fun _ ↦ by simp, by simp⟩
    · rintro x₁ x₂ _ _ ⟨d₁, c₁, hd₁, hc₁, hγ₁⟩ ⟨d₂, c₂, hd₂, hc₂, hγ₂⟩
      refine ⟨d₁ * d₂, fun i ↦ (d₂ : ℤ) * c₁ i + (d₁ : ℤ) * c₂ i, Nat.mul_pos hd₁ hd₂, ?_, ?_⟩
      · intro i; push_cast; rw [hc₁ i, hc₂ i, Pi.add_apply]; ring
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
          hγ₁, hγ₂, smul_zero, add_zero]
    · rintro r x _ ⟨d₁, c₁, hd₁, hc₁, hγ₁⟩
      refine ⟨r.den * d₁, fun i ↦ r.num * c₁ i, Nat.mul_pos r.pos hd₁, ?_, ?_⟩
      · intro i
        have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
        have hmul_r : r * (r.den : ℚ) = (r.num : ℚ) :=
          (congrArg (· * (r.den : ℚ)) (Rat.num_div_den r).symm).trans (div_mul_cancel₀ _ hden)
        rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Nat.cast_mul, hc₁ i]
        calc (r.num : ℚ) * ((d₁ : ℚ) * x i)
            = (r * (r.den : ℚ)) * ((d₁ : ℚ) * x i) := by rw [hmul_r]
          _ = (r.den : ℚ) * (d₁ : ℚ) * (r * x i) := by ring
      · simp only [mul_smul, ← Finset.smul_sum, hγ₁, smul_zero]
  let proj : (Fin (N + 1) → ℚ) → (Fin (N + 1) → ℚ) := fun x ↦
    (exists_orth_decomp_rat W_eq x).choose
  have hproj_spec : ∀ x : Fin (N + 1) → ℚ,
      ∃ y ∈ W_eq, x = proj x + y ∧ ∀ z ∈ W_eq, ∑ i, proj x i * z i = 0 := fun x ↦ by
    obtain ⟨y, hy1, hy2, hy3⟩ := (exists_orth_decomp_rat W_eq x).choose_spec
    exact ⟨y, hy2, hy1, hy3⟩
  have hproj_neg : ∀ v : Fin (N + 1) → ℤ, (∑ i, v i • γ i < 0) →
      ∃ (d : ℕ) (c : Fin (N + 1) → ℤ),
        0 < d ∧ (∀ i, (c i : ℚ) = (d : ℚ) * proj (toQ v) i) ∧ ∑ i, c i • γ i < 0 := by
    intro v hv
    obtain ⟨y, hyW, hxy, _⟩ := hproj_spec (toQ v)
    obtain ⟨d, cy, hd, hcy, hγy⟩ := hW_zero y hyW
    refine ⟨d, fun i ↦ (d : ℤ) * v i - cy i, hd, fun i ↦ ?_, ?_⟩
    · push_cast; rw [hcy i]
      have hvi : (v i : ℚ) = proj (toQ v) i + y i := congrFun hxy i
      rw [hvi]; ring
    · simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hγy, sub_zero]
      exact hpos_smul d hd hv
  let V_neg : Finset (Fin (N + 1) → ℤ) := insert u₀ (S_lt.image u)
  let T_Q : Finset (Fin (N + 1) → ℚ) := V_neg.image (fun v ↦ proj (toQ v))
  have hTQ_ne : T_Q.Nonempty :=
    ⟨proj (toQ u₀), Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩
  have h0_not_mem : (0 : Fin (N + 1) → ℚ) ∉ qConvHull T_Q := by
    rintro ⟨c, hc0, hc1, hsum0⟩
    have hv_neg : ∀ v ∈ V_neg, ∑ i, v i • γ i < 0 := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hmem
      · have hsum_u₀ : ∑ i, u₀ i • γ i = (N + 1 : ℤ) • γ i₀ := by
          simp only [u₀, sub_smul, ite_smul, zero_smul, Finset.sum_sub_distrib,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_smul, hγ_sum, sub_zero]
        rw [hsum_u₀]; exact hpos_smul (N + 1) (Nat.succ_pos N) hi₀
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hmem
        rw [sum_centeredExponent_smul γ hγ_sum]
        exact hpos_smul (N + 1) (Nat.succ_pos N) (Finset.mem_filter.mp hw).2
    let vOf : (Fin (N + 1) → ℚ) → (Fin (N + 1) → ℤ) := fun q ↦
      if hq : q ∈ T_Q then Classical.choose (Finset.mem_image.mp hq) else u₀
    have hvOf_mem : ∀ q ∈ T_Q, vOf q ∈ V_neg := fun q hq ↦ by
      simp only [vOf, dite_eq_left hq]; exact (Classical.choose_spec (Finset.mem_image.mp hq)).1
    have hvOf_eq : ∀ q ∈ T_Q, proj (toQ (vOf q)) = q := fun q hq ↦ by
      simp only [vOf, dite_eq_left hq]; exact (Classical.choose_spec (Finset.mem_image.mp hq)).2
    let hex_proj : ∀ q ∈ T_Q, ∃ (d : ℕ) (c : Fin (N + 1) → ℤ),
        0 < d ∧ (∀ i, (c i : ℚ) = (d : ℚ) * q i) ∧ ∑ i, c i • γ i < 0 := fun q hq ↦ by
      have h1 := hproj_neg (vOf q) (hv_neg _ (hvOf_mem q hq))
      rwa [hvOf_eq q hq] at h1
    let dOf : (Fin (N + 1) → ℚ) → ℕ := fun q ↦
      if hq : q ∈ T_Q then (hex_proj q hq).choose else 1
    let cOf : (Fin (N + 1) → ℚ) → (Fin (N + 1) → ℤ) := fun q ↦
      if hq : q ∈ T_Q then (hex_proj q hq).choose_spec.choose else 0
    have hdOf_pos : ∀ q ∈ T_Q, 0 < dOf q := fun q hq ↦ by
      simp only [dOf, dite_eq_left hq]; exact (hex_proj q hq).choose_spec.choose_spec.1
    have hcOf_cast : ∀ q ∈ T_Q, ∀ i, (cOf q i : ℚ) = (dOf q : ℚ) * q i := fun q hq i ↦ by
      simp only [cOf, dOf, dite_eq_left hq]; exact (hex_proj q hq).choose_spec.choose_spec.2.1 i
    have hcOf_neg : ∀ q ∈ T_Q, ∑ i, cOf q i • γ i < 0 := fun q hq ↦ by
      simp only [cOf, dite_eq_left hq]; exact (hex_proj q hq).choose_spec.choose_spec.2.2
    let D : ℕ := ∏ q ∈ T_Q, (c q).den * dOf q
    have hD_pos : 0 < D := Finset.prod_pos fun q hq ↦ Nat.mul_pos (c q).pos (hdOf_pos q hq)
    let a : (Fin (N + 1) → ℚ) → ℕ := fun q ↦
      ((c q).num * ((D / ((c q).den * dOf q) : ℕ) : ℤ)).toNat
    have ha_cast : ∀ q ∈ T_Q, ((a q : ℕ) : ℚ) * (dOf q : ℚ) = (D : ℚ) * c q := by
      intro q hq
      have hnn : 0 ≤ (c q).num * ((D / ((c q).den * dOf q) : ℕ) : ℤ) :=
        mul_nonneg (Rat.num_nonneg.mpr (hc0 q hq)) (Int.natCast_nonneg _)
      have hdvd : (c q).den * dOf q ∣ D :=
        Finset.dvd_prod_of_mem (fun r ↦ (c r).den * dOf r) hq
      have hden_pos : (0 : ℚ) < ((c q).den : ℚ) := Nat.cast_pos.mpr (c q).pos
      have hD_eq : ((D / ((c q).den * dOf q) : ℕ) : ℚ) * (((c q).den : ℚ) * (dOf q : ℚ)) =
          (D : ℚ) := by exact_mod_cast Nat.div_mul_cancel hdvd
      rw [← Int.cast_natCast (R := ℚ), Int.toNat_of_nonneg hnn]
      push_cast
      conv_rhs => rw [← Rat.num_div_den (c q)]
      field_simp [hden_pos.ne']
      calc ((c q).num : ℚ) * ((D / ((c q).den * dOf q) : ℕ) : ℚ) * (dOf q : ℚ) * ((c q).den : ℚ)
          = ((c q).num : ℚ) * (((D / ((c q).den * dOf q) : ℕ) : ℚ) *
              (((c q).den : ℚ) * (dOf q : ℚ))) := by ring
        _ = ((c q).num : ℚ) * (D : ℚ) := by rw [hD_eq]
    have hex_pos : ∃ q ∈ T_Q, 0 < a q := by
      by_contra hnone; push Not at hnone
      have h0sum : (D : ℚ) * ∑ q ∈ T_Q, c q = 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun q hq ↦ ?_
        rw [← ha_cast q hq, Nat.eq_zero_of_le_zero (hnone q hq)]; simp
      rw [hc1, mul_one] at h0sum
      exact (Nat.cast_ne_zero.mpr hD_pos.ne') h0sum
    have hcomb_zero : ∀ i : Fin (N + 1), ∑ q ∈ T_Q, (a q : ℤ) * cOf q i = 0 := by
      intro i
      have hq : ((∑ q ∈ T_Q, (a q : ℤ) * cOf q i : ℤ) : ℚ) = 0 := by
        rw [Int.cast_sum]
        have hrew : ∑ q ∈ T_Q, (((a q : ℤ) * cOf q i : ℤ) : ℚ) =
            (D : ℚ) * (∑ q ∈ T_Q, c q • q) i := by
          rw [Finset.sum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          rw [Int.cast_mul, Int.cast_natCast, hcOf_cast q hq i, ← mul_assoc, ha_cast q hq]
          simp [mul_assoc]
        rw [hrew, ← hsum0]; simp
      exact_mod_cast hq
    have hsum_gamma_zero : ∑ q ∈ T_Q, (a q : ℤ) • (∑ i, cOf q i • γ i) = 0 := by
      simp_rw [Finset.smul_sum, ← mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_smul, hcomb_zero i, zero_smul]
    obtain ⟨q₀, hq₀T, haq₀⟩ := hex_pos
    have hnonpos : ∀ q ∈ T_Q, (a q : ℤ) • (∑ i, cOf q i • γ i) ≤ 0 := fun q hq ↦
      neg_nonneg.mp (by
        rw [← smul_neg]
        exact zsmul_nonneg (neg_nonneg.mpr (hcOf_neg q hq).le) (Int.natCast_nonneg _))
    have hneg₀ : (a q₀ : ℤ) • (∑ i, cOf q₀ i • γ i) < 0 :=
      hpos_smul (a q₀) haq₀ (hcOf_neg q₀ hq₀T)
    have hlt_zero : ∑ q ∈ T_Q, (a q : ℤ) • (∑ i, cOf q i • γ i) < 0 :=
      Finset.sum_neg' hnonpos ⟨q₀, hq₀T, hneg₀⟩
    exact lt_irrefl 0 (hsum_gamma_zero ▸ hlt_zero)
  obtain ⟨β_raw, hβ_raw⟩ := exists_int_sep_rat_of_zero_not_mem_qConvHull hTQ_ne h0_not_mem
  let β_orth : Fin (N + 1) → ℚ := proj (toQ β_raw)
  obtain ⟨y_β, hy_β_mem, hβ_decomp, hβ_orth_perp⟩ := hproj_spec (toQ β_raw)
  let D_β : ℕ := ∏ i : Fin (N + 1), (β_orth i).den
  have hDβ_pos : 0 < D_β := Finset.prod_pos fun i _ ↦ (β_orth i).pos
  let β : Fin (N + 1) → ℤ := fun i ↦ (β_orth i).num * ((D_β / (β_orth i).den : ℕ) : ℤ)
  have hβ_cast : ∀ i : Fin (N + 1), (β i : ℚ) = (D_β : ℚ) * β_orth i := fun i ↦
    clear_den_rat_mul (β_orth i)
      (Finset.dvd_prod_of_mem (fun j ↦ (β_orth j).den) (Finset.mem_univ i))
  have hdot_v : ∀ v ∈ V_neg, 0 < ∑ i, v i * β i := by
    intro v hv
    have hproj_pos : (0 : ℚ) < ∑ i, proj (toQ v) i * (β_raw i : ℚ) :=
      hβ_raw (proj (toQ v)) (Finset.mem_image_of_mem _ hv)
    obtain ⟨yv, hyvW, hv_eq, hv_perp⟩ := hproj_spec (toQ v)
    have hdot_eq : ∑ i, (v i : ℚ) * β_orth i = ∑ i, proj (toQ v) i * (β_raw i : ℚ) := by
      have h1 : ∀ i, (v i : ℚ) = proj (toQ v) i + yv i := fun i ↦ congrFun hv_eq i
      have h2 : ∀ i, (β_raw i : ℚ) = β_orth i + y_β i := fun i ↦ congrFun hβ_decomp i
      have hz1 : ∑ i, yv i * β_orth i = 0 := by simpa [mul_comm] using hβ_orth_perp yv hyvW
      have hz2 : ∑ i, proj (toQ v) i * y_β i = 0 := hv_perp y_β hy_β_mem
      calc ∑ i, (v i : ℚ) * β_orth i
          = ∑ i, (proj (toQ v) i + yv i) * β_orth i := by simp_rw [h1]
        _ = (∑ i, proj (toQ v) i * β_orth i) + ∑ i, yv i * β_orth i := by
            simp_rw [add_mul, Finset.sum_add_distrib]
        _ = (∑ i, proj (toQ v) i * β_orth i) + ∑ i, proj (toQ v) i * y_β i := by rw [hz1, hz2]
        _ = ∑ i, proj (toQ v) i * (β_orth i + y_β i) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
        _ = ∑ i, proj (toQ v) i * (β_raw i : ℚ) := by simp_rw [← h2]
    have hq_pos : (0 : ℚ) < ((∑ i, v i * β i : ℤ) : ℚ) := by
      have hcast : ((∑ i, v i * β i : ℤ) : ℚ) = (D_β : ℚ) * ∑ i, (v i : ℚ) * β_orth i := by
        simp only [Int.cast_sum, Int.cast_mul, hβ_cast, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hcast, hdot_eq]
      exact mul_pos (Nat.cast_pos.mpr hDβ_pos) hproj_pos
    exact_mod_cast hq_pos
  refine ⟨dualZeroSumWeights β, ?_, sum_dualZeroSumWeights β, fun w hw ↦ ?_⟩
  · intro h0
    have hlt : dualZeroSumWeights β i₀ < 0 := by
      have hu0 : ∑ i, u₀ i * β i = -dualZeroSumWeights β i₀ := by
        simp only [u₀, dualZeroSumWeights, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul]
        ring
      have hpos := hdot_v u₀ (Finset.mem_insert_self _ _)
      linarith
    rw [h0] at hlt
    exact lt_irrefl 0 hlt
  · rw [alphaMonomialDeg_dualZeroSumWeights]
    rcases lt_or_eq_of_le (hS_le w hw) with hlt | heq
    · have hpos := hdot_v (u w)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem u (Finset.mem_filter.mpr ⟨hw, hlt⟩)))
      linarith
    · have huw_mem : toQ (u w) ∈ W_eq :=
        Submodule.subset_span ⟨w, Finset.mem_filter.mpr ⟨hw, heq⟩, rfl⟩
      have hq0 : ((∑ i, u w i * β i : ℤ) : ℚ) = 0 := by
        have hcast : ((∑ i, u w i * β i : ℤ) : ℚ) = (D_β : ℚ) * ∑ i, β_orth i * toQ (u w) i := by
          simp only [Int.cast_sum, Int.cast_mul, hβ_cast, toQ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hcast, hβ_orth_perp _ huw_mem, mul_zero]
      have hz0 : ∑ i, u w i * β i = 0 := by exact_mod_cast hq0
      linarith

private theorem exists_weak_sep_weights_of_nonunit_diag {L : Type*} [Field L]
    (R : ValuationSubring L) (t : Fin (N + 1) → Lˣ)
    (hdet_val : R.valuation (∏ i : Fin (N + 1), ((t i : Lˣ) : L)) = 1)
    (hnot_unit : ¬ ∀ i, R.valuation ((t i : Lˣ) : L) = 1)
    (S : Finset (Fin (N + 1) →₀ ℕ))
    (hS_mem : ∀ w ∈ S, monomialWeightProduct t w ∈ R) :
    ∃ α : Fin (N + 1) → ℤ, α ≠ 0 ∧ (∑ i, α i = 0) ∧
      ∀ w ∈ S, alphaMonomialDeg α w ≤ 0 := by
  let v : Fin (N + 1) → (R.ValueGroup)ˣ := fun i ↦
    Units.mk0 (R.valuation ((t i : Lˣ) : L)) (by simp)
  let γ : Fin (N + 1) → Additive (R.ValueGroup)ˣ := fun i ↦ Additive.ofMul (v i)
  have hγ_ne : γ ≠ 0 := by
    intro h0; apply hnot_unit; intro i
    exact congrArg Units.val (Additive.ofMul.injective (congrFun h0 i))
  have hγ_sum : ∑ i, γ i = 0 := by
    have hprod_v : ∏ i : Fin (N + 1), v i = 1 := by
      apply Units.ext
      rw [← Units.coeHom_apply, map_prod]
      simp only [Units.coeHom_apply, Units.val_one]
      change ∏ i : Fin (N + 1), R.valuation ((t i : Lˣ) : L) = 1
      rw [← map_prod, hdet_val]
    have hsum_ofMul : (∑ i, γ i).toMul = ∏ i, v i := by
      change (∑ i, Additive.ofMul (v i)).toMul = ∏ i, v i; rw [toMul_sum]; rfl
    exact Additive.toMul.injective (hsum_ofMul.trans hprod_v)
  refine exists_weak_sep_weights_of_nonpos_ordered_group γ hγ_ne hγ_sum S fun w hw ↦ ?_
  have hval_le : R.valuation (monomialWeightProduct t w) ≤ 1 :=
    (R.valuation_le_one_iff _).mpr (hS_mem w hw)
  have hprod_le : ∏ i : Fin (N + 1), (v i) ^ (w i) ≤ 1 := by
    change ((∏ i : Fin (N + 1), (v i) ^ (w i) : (R.ValueGroup)ˣ) : R.ValueGroup) ≤ 1
    rw [← Units.coeHom_apply, map_prod]
    simp only [Units.coeHom_apply, Units.val_pow_eq_pow_val, v, Units.val_mk0]
    simpa [monomialWeightProduct, map_prod, map_pow] using hval_le
  have hsum_toMul : (∑ i : Fin (N + 1), (w i : ℤ) • γ i).toMul =
      ∏ i : Fin (N + 1), (v i) ^ (w i) := by
    rw [toMul_sum]; refine Finset.prod_congr rfl fun i _ ↦ ?_; simp [γ]
  change (∑ i : Fin (N + 1), (w i : ℤ) • γ i) ≤ 0
  rw [← Additive.toMul_le, hsum_toMul, toMul_zero]
  exact hprod_le

/-! ### 2. Cartan Helpers and Nullstellensatz Specialization -/

private lemma valuation_prod_diag_eq_one_of_det_one {L : Type*} [Field L]
    (R : ValuationSubring L) {g : GL (Fin (N + 1)) L} (hg_det : g.val.det = 1)
    {u₁ u₂ : GL (Fin (N + 1)) R} {t : Fin (N + 1) → Lˣ}
    (hdecomp : g = Matrix.GeneralLinearGroup.map (algebraMap R L) u₁ *
      glDiagonal t * Matrix.GeneralLinearGroup.map (algebraMap R L) u₂) :
    R.valuation (∏ i : Fin (N + 1), ((t i : Lˣ) : L)) = 1 := by
  have hdet_eq : g.val.det =
      algebraMap R L u₁.val.det * (∏ i : Fin (N + 1), ((t i : Lˣ) : L)) *
        algebraMap R L u₂.val.det := by
    have hm1 : (Matrix.GeneralLinearGroup.map (algebraMap R L) u₁).val.det =
        algebraMap R L u₁.val.det := by
      change (u₁.val.map (algebraMap R L)).det = _; exact (RingHom.map_det _ u₁.val).symm
    have hm2 : (Matrix.GeneralLinearGroup.map (algebraMap R L) u₂).val.det =
        algebraMap R L u₂.val.det := by
      change (u₂.val.map (algebraMap R L)).det = _; exact (RingHom.map_det _ u₂.val).symm
    have hdt : (glDiagonal t).val.det = ∏ i : Fin (N + 1), ((t i : Lˣ) : L) := by
      rw [glDiagonal_val, Matrix.det_diagonal]
    have hmul := congrArg (fun x : GL (Fin (N + 1)) L ↦ x.val.det) hdecomp
    simpa only [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, hm1, hm2, hdt] using hmul
  rw [hg_det] at hdet_eq
  have hu1 : R.valuation (algebraMap R L u₁.val.det) = 1 :=
    R.valuation_unit (Matrix.GeneralLinearGroup.det u₁)
  have hu2 : R.valuation (algebraMap R L u₂.val.det) = 1 :=
    R.valuation_unit (Matrix.GeneralLinearGroup.det u₂)
  have hval1 := congrArg R.valuation hdet_eq
  rw [map_one, map_mul, map_mul, hu1, hu2, one_mul, mul_one] at hval1
  exact hval1.symm

private lemma exists_lift_cartan_of_valuation_eq_one {L : Type*} [Field L]
    (R : ValuationSubring L) {g : GL (Fin (N + 1)) L}
    {u₁ u₂ : GL (Fin (N + 1)) R} {t : Fin (N + 1) → Lˣ}
    (hdecomp : g = Matrix.GeneralLinearGroup.map (algebraMap R L) u₁ *
      glDiagonal t * Matrix.GeneralLinearGroup.map (algebraMap R L) u₂)
    (hall_unit : ∀ i, R.valuation ((t i : Lˣ) : L) = 1) :
    ∃ g_R : GL (Fin (N + 1)) R, Matrix.GeneralLinearGroup.map (algebraMap R L) g_R = g := by
  have ht_R : ∀ i, (t i : L) ∈ R ∧ ((t i)⁻¹ : Lˣ).val ∈ R := by
    intro i
    refine ⟨(R.valuation_le_one_iff ((t i : Lˣ) : L)).mp (by rw [hall_unit i]), ?_⟩
    apply (R.valuation_le_one_iff (((t i)⁻¹ : Lˣ) : L)).mp
    rw [Units.val_inv_eq_inv_val, map_inv₀, hall_unit i, inv_one]
  let tR : Fin (N + 1) → Rˣ := fun i ↦
    { val := ⟨(t i : L), (ht_R i).1⟩, inv := ⟨((t i)⁻¹ : Lˣ).val, (ht_R i).2⟩,
      val_inv := Subtype.ext (by simp), inv_val := Subtype.ext (by simp) }
  refine ⟨u₁ * glDiagonal tR * u₂, ?_⟩
  rw [hdecomp]; simp only [map_mul, glDiagonal_map]; congr 2

private theorem exists_gl_specialize_ker_eval₂ {k E : Type*} [Field k] [IsAlgClosed k] [Field E]
    (φ : k →+* E) (u : GL (Fin (N + 1)) E) :
    ∃ g : GL (Fin (N + 1)) k,
      ∀ P : MvPolynomial (Fin (N + 1) × Fin (N + 1)) k,
        MvPolynomial.eval₂Hom φ (fun p ↦ u.val p.1 p.2) P = 0 →
        MvPolynomial.eval (fun p ↦ g.val p.1 p.2) P = 0 := by
  let Var := (Fin (N + 1) × Fin (N + 1)) ⊕ Unit
  let evE : MvPolynomial Var k →+* E :=
    MvPolynomial.eval₂Hom φ (Sum.elim (fun p ↦ u.val p.1 p.2)
      (fun _ ↦ (((Matrix.GeneralLinearGroup.det u)⁻¹ : Eˣ) : E)))
  let J : Ideal (MvPolynomial Var k) := RingHom.ker evE
  have hJ_ne_top : J ≠ ⊤ := by
    intro htop; have h1 : (1 : MvPolynomial Var k) ∈ J := htop ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1; exact one_ne_zero h1
  obtain ⟨Mmax, hMmax, hJM⟩ := Ideal.exists_le_maximal J hJ_ne_top
  obtain ⟨x, hx_eq⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k hMmax
  have hx_zero : ∀ Q ∈ J, MvPolynomial.eval x Q = 0 := fun Q hQ ↦
    (hx_eq ▸ hJM hQ) x (Set.mem_singleton x)
  let detPoly : MvPolynomial Var k :=
    (Matrix.of fun i j : Fin (N + 1) ↦ MvPolynomial.X (Sum.inl (i, j))).det *
      MvPolynomial.X (Sum.inr ()) - 1
  have hdet_mem : detPoly ∈ J := by
    rw [RingHom.mem_ker]
    simp only [detPoly, map_sub, map_mul, map_one, evE, MvPolynomial.eval₂Hom_X', Sum.elim_inr]
    rw [RingHom.map_det]
    have hmat : (MvPolynomial.eval₂Hom φ (Sum.elim (fun p ↦ u.val p.1 p.2)
        (fun _ ↦ (((Matrix.GeneralLinearGroup.det u)⁻¹ : Eˣ) : E)))).mapMatrix
        (Matrix.of fun i j : Fin (N + 1) ↦ MvPolynomial.X (Sum.inl (i, j) : Var)) = u.val := by
      ext i j; simp
    rw [hmat]
    change ((Matrix.GeneralLinearGroup.det u : Eˣ) : E) *
      (((Matrix.GeneralLinearGroup.det u)⁻¹ : Eˣ) : E) - 1 = 0
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, sub_self]
  have hdet_x : (Matrix.of fun i j : Fin (N + 1) ↦ x (Sum.inl (i, j))).det *
      x (Sum.inr ()) = 1 := by
    have h0 := hx_zero detPoly hdet_mem
    simp only [detPoly, map_sub, map_mul, map_one, MvPolynomial.eval_X, RingHom.map_det] at h0
    have hmat : (MvPolynomial.eval x).mapMatrix
        (Matrix.of fun i j : Fin (N + 1) ↦ MvPolynomial.X (Sum.inl (i, j) : Var)) =
        Matrix.of fun i j : Fin (N + 1) ↦ x (Sum.inl (i, j)) := by ext i j; simp
    rw [hmat] at h0; exact sub_eq_zero.mp h0
  let g : GL (Fin (N + 1)) k :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.of fun i j : Fin (N + 1) ↦ x (Sum.inl (i, j)))
      (fun hz ↦ zero_ne_one (α := k) (by simp [hz] at hdet_x))
  refine ⟨g, fun P hP ↦ ?_⟩
  have hP_mem : P.rename Sum.inl ∈ J := by
    rw [RingHom.mem_ker]
    have hcomp : evE.comp (MvPolynomial.rename Sum.inl).toRingHom =
        MvPolynomial.eval₂Hom φ (fun p ↦ u.val p.1 p.2) := by
      apply MvPolynomial.ringHom_ext <;> intro <;> simp [evE]
    change (evE.comp (MvPolynomial.rename Sum.inl).toRingHom) P = 0
    rw [hcomp, hP]
  have hgx : MvPolynomial.eval x (P.rename Sum.inl) =
      MvPolynomial.eval (fun p ↦ g.val p.1 p.2) P := by
    have hcomp : (MvPolynomial.eval x).comp (MvPolynomial.rename Sum.inl).toRingHom =
        MvPolynomial.eval (fun p ↦ g.val p.1 p.2) := by
      apply MvPolynomial.ringHom_ext <;> intro <;> simp [g]
    exact RingHom.congr_fun hcomp P
  rw [← hgx]; exact hx_zero _ hP_mem

private lemma eval_linearSubst_Xmat {k S : Type*} [Field k] [CommRing S]
    (φ : k →+* S) (M : Matrix (Fin (N + 1)) (Fin (N + 1)) S)
    (F : MvPolynomial (Fin (N + 1)) k) (w : Fin (N + 1) →₀ ℕ) :
    MvPolynomial.eval₂Hom φ (fun p : Fin (N + 1) × Fin (N + 1) ↦ M p.1 p.2)
      ((MvPolynomial.linearSubst
        (Matrix.of fun i j : Fin (N + 1) ↦ MvPolynomial.X (i, j))
        (F.map MvPolynomial.C)).coeff w) =
      (MvPolynomial.linearSubst M (F.map φ)).coeff w := by
  rw [← MvPolynomial.coeff_map, MvPolynomial.map_linearSubst]
  have hmat : (Matrix.of fun i j : Fin (N + 1) ↦ MvPolynomial.X (i, j)).map
      (MvPolynomial.eval₂Hom φ (fun p : Fin (N + 1) × Fin (N + 1) ↦ M p.1 p.2)) = M := by
    ext i j; simp
  have hFmap : (F.map MvPolynomial.C).map
      (MvPolynomial.eval₂Hom φ (fun p : Fin (N + 1) × Fin (N + 1) ↦ M p.1 p.2)) = F.map φ := by
    rw [MvPolynomial.map_map]; congr 1; apply RingHom.ext; intro c; simp
  rw [hmat, hFmap]

private theorem exists_gl_specialize_support_subset {k L : Type*} [Field k] [IsAlgClosed k]
    [Field L] (R : ValuationSubring L) (φ_kR : k →+* R) (u : GL (Fin (N + 1)) R)
    (F : MvPolynomial (Fin (N + 1)) k) :
    ∃ g : GL (Fin (N + 1)) k,
      (MvPolynomial.linearSubst g.val F).support ⊆
        ((MvPolynomial.linearSubst u.val (F.map φ_kR)).map (IsLocalRing.residue R)).support := by
  let res := IsLocalRing.residue R
  let φ_kE : k →+* IsLocalRing.ResidueField R := res.comp φ_kR
  let uE : GL (Fin (N + 1)) (IsLocalRing.ResidueField R) := Matrix.GeneralLinearGroup.map res u
  obtain ⟨g, hg⟩ := exists_gl_specialize_ker_eval₂ φ_kE uE
  refine ⟨g, fun w hw ↦ ?_⟩
  rw [MvPolynomial.mem_support_iff] at hw ⊢
  intro hzero; apply hw
  let Pw : MvPolynomial (Fin (N + 1) × Fin (N + 1)) k :=
    (MvPolynomial.linearSubst (Matrix.of fun i j ↦ MvPolynomial.X (i, j))
      (F.map MvPolynomial.C)).coeff w
  have hevE : MvPolynomial.eval₂Hom φ_kE
      (fun p : Fin (N + 1) × Fin (N + 1) ↦ uE.val p.1 p.2) Pw = 0 := by
    rw [eval_linearSubst_Xmat]
    have hres_eq : (MvPolynomial.linearSubst u.val (F.map φ_kR)).map res =
        MvPolynomial.linearSubst uE.val (F.map φ_kE) := by
      rw [MvPolynomial.map_linearSubst, MvPolynomial.map_map]; rfl
    rw [← hres_eq]; exact hzero
  have hevg := hg Pw hevE
  change MvPolynomial.eval₂Hom (RingHom.id k)
    (fun p : Fin (N + 1) × Fin (N + 1) ↦ g.val p.1 p.2) Pw = 0 at hevg
  rw [eval_linearSubst_Xmat, MvPolynomial.map_id] at hevg
  exact hevg

private theorem exists_sl_specialize_eq {k L : Type*} [Field k] [IsAlgClosed k] [Field L]
    (R : ValuationSubring L) (φ_kR : k →+* R) (g_R : GL (Fin (N + 1)) R)
    (hdet : (Matrix.GeneralLinearGroup.map (IsLocalRing.residue R) g_R).val.det = 1)
    (F G : MvPolynomial (Fin (N + 1)) k)
    (heq : (MvPolynomial.linearSubst g_R.val (F.map φ_kR)).map (IsLocalRing.residue R) =
      G.map ((IsLocalRing.residue R).comp φ_kR)) :
    G ∈ slOrbit F := by
  let res := IsLocalRing.residue R
  let φ_kE : k →+* IsLocalRing.ResidueField R := res.comp φ_kR
  let gE : GL (Fin (N + 1)) (IsLocalRing.ResidueField R) := Matrix.GeneralLinearGroup.map res g_R
  obtain ⟨h, hh⟩ := exists_gl_specialize_ker_eval₂ φ_kE gE
  let Xmat : Matrix (Fin (N + 1)) (Fin (N + 1)) (MvPolynomial (Fin (N + 1) × Fin (N + 1)) k) :=
    Matrix.of fun i j ↦ MvPolynomial.X (i, j)
  refine ⟨h, ?_, ?_⟩
  · have hPdet : MvPolynomial.eval₂Hom φ_kE
        (fun p : Fin (N + 1) × Fin (N + 1) ↦ gE.val p.1 p.2) (Xmat.det - 1) = 0 := by
      rw [map_sub, map_one, RingHom.map_det, RingHom.mapMatrix_apply]
      have hmat : Xmat.map (MvPolynomial.eval₂Hom φ_kE
          (fun p : Fin (N + 1) × Fin (N + 1) ↦ gE.val p.1 p.2)) = gE.val := by ext i j; simp [Xmat]
      rw [hmat, hdet, sub_self]
    have h0 := hh (Xmat.det - 1) hPdet
    rw [map_sub, map_one, RingHom.map_det, RingHom.mapMatrix_apply] at h0
    have hmat : Xmat.map (MvPolynomial.eval (fun p : Fin (N + 1) × Fin (N + 1) ↦ h.val p.1 p.2)) =
        h.val := by ext i j; simp [Xmat]
    rw [hmat] at h0; exact sub_eq_zero.mp h0
  · ext w
    let Pw : MvPolynomial (Fin (N + 1) × Fin (N + 1)) k :=
      (MvPolynomial.linearSubst Xmat (F.map MvPolynomial.C)).coeff w - MvPolynomial.C (G.coeff w)
    have hPwE : MvPolynomial.eval₂Hom φ_kE
        (fun p : Fin (N + 1) × Fin (N + 1) ↦ gE.val p.1 p.2) Pw = 0 := by
      simp only [Pw, map_sub, MvPolynomial.eval₂Hom_C, Xmat, eval_linearSubst_Xmat]
      have hres_eq : (MvPolynomial.linearSubst g_R.val (F.map φ_kR)).map res =
          MvPolynomial.linearSubst gE.val (F.map φ_kE) := by
        rw [MvPolynomial.map_linearSubst, MvPolynomial.map_map]; rfl
      rw [← hres_eq, heq, MvPolynomial.coeff_map, sub_self]
    have h0 := hh Pw hPwE
    simp only [Pw, map_sub, MvPolynomial.eval_C, Xmat] at h0
    change MvPolynomial.eval₂Hom (RingHom.id k)
      (fun p : Fin (N + 1) × Fin (N + 1) ↦ h.val p.1 p.2)
      ((MvPolynomial.linearSubst (Matrix.of fun i j ↦ MvPolynomial.X (i, j))
        (F.map MvPolynomial.C)).coeff w) - G.coeff w = 0 at h0
    rw [eval_linearSubst_Xmat, MvPolynomial.map_id] at h0
    exact sub_eq_zero.mp h0

private lemma mwp_mem_of_cartan_diag_eq {k L : Type*} [Field k] [Field L]
    (R : ValuationSubring L) (φ_kR : k →+* R) (ι_kL : k →+* L)
    (hι_compat : (algebraMap R L).comp φ_kR = ι_kL)
    {g_sl : GL (Fin (N + 1)) L} {u₁ u₂ : GL (Fin (N + 1)) R} {t : Fin (N + 1) → Lˣ}
    (hg_decomp : g_sl = Matrix.GeneralLinearGroup.map (algebraMap R L) u₁ *
      glDiagonal t * Matrix.GeneralLinearGroup.map (algebraMap R L) u₂)
    (F : MvPolynomial (Fin (N + 1)) k) (G_R : MvPolynomial (Fin (N + 1)) R)
    (hGR_L : G_R.map (algebraMap R L) = MvPolynomial.linearSubst g_sl.val (F.map ι_kL))
    {w : Fin (N + 1) →₀ ℕ}
    (hw : w ∈ ((MvPolynomial.linearSubst u₁.val (F.map φ_kR)).map
      (IsLocalRing.residue R)).support) :
    ∃ (u_w : Rˣ), monomialWeightProduct t w =
      algebraMap R L ((u_w⁻¹ : Rˣ).val * (MvPolynomial.linearSubst u₂⁻¹.val G_R).coeff w) := by
  let ιR : R →+* L := algebraMap R L
  let F₁ : MvPolynomial (Fin (N + 1)) R := MvPolynomial.linearSubst u₁.val (F.map φ_kR)
  have hcoeff_w_unit : IsUnit (F₁.coeff w) := by
    by_contra hnu
    have hres0 : IsLocalRing.residue R (F₁.coeff w) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hw; exact hw hres0
  have hdiag_eq : MvPolynomial.linearSubst (glDiagonal t).val (F₁.map ιR) =
      MvPolynomial.linearSubst (Matrix.GeneralLinearGroup.map ιR u₂⁻¹).val
        (MvPolynomial.linearSubst g_sl.val (F.map ι_kL)) := by
    have hF₁L : F₁.map ιR = MvPolynomial.linearSubst (Matrix.GeneralLinearGroup.map ιR u₁).val
        (F.map ι_kL) := by
      rw [MvPolynomial.map_linearSubst, MvPolynomial.map_map, hι_compat]; rfl
    rw [hF₁L, ← AlgHom.comp_apply, ← MvPolynomial.linearSubst_mul,
      ← AlgHom.comp_apply, ← MvPolynomial.linearSubst_mul]
    congr 1; rw [hg_decomp]; simp only [map_inv, Matrix.GeneralLinearGroup.coe_mul, mul_assoc]
    have hinv : (Matrix.GeneralLinearGroup.map ιR u₂).val *
        (Matrix.GeneralLinearGroup.map ιR u₂)⁻¹.val = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
    rw [hinv, mul_one]
  have hRHS_eq : MvPolynomial.linearSubst (Matrix.GeneralLinearGroup.map ιR u₂⁻¹).val
      (MvPolynomial.linearSubst g_sl.val (F.map ι_kL)) =
      (MvPolynomial.linearSubst u₂⁻¹.val G_R).map ιR := by
    rw [← hGR_L, MvPolynomial.map_linearSubst]; rfl
  have hprod_eq : ιR (F₁.coeff w) * monomialWeightProduct t w =
      ιR ((MvPolynomial.linearSubst u₂⁻¹.val G_R).coeff w) := by
    rw [← coeff_glDiagonal_mul_mwp Subtype.val_injective F₁ t w, hdiag_eq, hRHS_eq,
      MvPolynomial.coeff_map]
  obtain ⟨u_w, hu_w⟩ := hcoeff_w_unit
  refine ⟨u_w, ?_⟩
  rw [map_mul, ← hprod_eq, ← hu_w, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

/-! ### 3. Orbit-Closure Valuation Criterion and Stabilizer Finiteness -/

private theorem exists_valuation_dom_orbitClosure {k : Type u} [Field k] [IsAlgClosed k] {d : ℕ}
    {F G : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d)
    (hG : G ∈ slOrbitClosure d F) :
    G ∈ slOrbit F ∨
      ∃ (L : Type u) (_ : Field L) (R : ValuationSubring L) (φ_kR : k →+* R)
        (u₁ : GL (Fin (N + 1)) R) (t : Fin (N + 1) → Lˣ),
        R.valuation (∏ i : Fin (N + 1), ((t i : Lˣ) : L)) = 1 ∧
        (¬ ∀ i, R.valuation ((t i : Lˣ) : L) = 1) ∧
        (∀ w ∈ ((MvPolynomial.linearSubst u₁.val (F.map φ_kR)).map
            (IsLocalRing.residue R)).support,
          monomialWeightProduct t w ∈ R ∧ (G = 0 → monomialWeightProduct t w ∈ R.nonunits)) := by
  classical
  let Var := Fin (N + 1) × Fin (N + 1)
  let Poly := MvPolynomial Var k
  let K := FractionRing Poly
  let ι : Poly →+* K := algebraMap Poly K
  let ι_kK : k →+* K := ι.comp MvPolynomial.C
  have hι_inj : Function.Injective ι := IsFractionRing.injective Poly K
  let D_poly : Poly := (Matrix.of fun i j : Fin (N + 1) ↦ MvPolynomial.X (i, j)).det
  have hD_ne : D_poly ≠ 0 := by
    intro h0
    have hev : MvPolynomial.eval (fun p : Var ↦ if p.1 = p.2 then (1 : k) else 0) D_poly = 1 := by
      simp only [D_poly, RingHom.map_det]
      have hmat : (MvPolynomial.eval (fun p : Var ↦ if p.1 = p.2 then (1 : k) else 0)).mapMatrix
          (Matrix.of fun i j : Fin (N + 1) ↦ MvPolynomial.X (i, j)) = 1 := by
        ext i j; simp [Matrix.one_apply]
      rw [hmat, Matrix.det_one]
    rw [h0, map_zero] at hev; exact zero_ne_one hev
  let g_gen : GL (Fin (N + 1)) K :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.of fun i j : Fin (N + 1) ↦ ι (MvPolynomial.X (i, j)))
      (by
        have hdet : (Matrix.of fun i j : Fin (N + 1) ↦ ι (MvPolynomial.X (i, j))).det =
            ι D_poly := by dsimp only [D_poly]; rw [RingHom.map_det]; rfl
        rw [hdet]; exact fun hz ↦ hD_ne (hι_inj (hz.trans (map_zero ι).symm)))
  have hdet_gen : (Matrix.GeneralLinearGroup.det g_gen : K) = ι D_poly := by
    change (Matrix.of fun i j : Fin (N + 1) ↦ ι (MvPolynomial.X (i, j))).det = ι D_poly
    dsimp only [D_poly]; rw [RingHom.map_det]; rfl
  let g_sl : GL (Fin (N + 1)) K :=
    glDiagonal (Function.update 1 0 (Matrix.GeneralLinearGroup.det g_gen)⁻¹) * g_gen
  have hg_sl_det : g_sl.val.det = 1 := by
    have hdiag :
        (glDiagonal (Function.update (1 : Fin (N + 1) → Kˣ) (0 : Fin (N + 1))
          (Matrix.GeneralLinearGroup.det g_gen)⁻¹)).val.det =
        (((Matrix.GeneralLinearGroup.det g_gen)⁻¹ : Kˣ) : K) := by
      rw [glDiagonal_val, Matrix.det_diagonal, Fin.prod_univ_succ]
      simp [Function.update_self, Function.update_of_ne]
    simp only [g_sl, Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, hdiag]
    change (((Matrix.GeneralLinearGroup.det g_gen)⁻¹ : Kˣ) : K) *
      ((Matrix.GeneralLinearGroup.det g_gen : Kˣ) : K) = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  let M_poly : Matrix (Fin (N + 1)) (Fin (N + 1)) Poly :=
    Matrix.of fun i j ↦ if i = 0 then MvPolynomial.X (0, j) else D_poly * MvPolynomial.X (i, j)
  have hM_poly_K : M_poly.map ι = (ι D_poly) • g_sl.val := by
    ext i j
    simp only [Matrix.map_apply, M_poly, Matrix.of_apply, g_sl, Matrix.GeneralLinearGroup.coe_mul,
      glDiagonal_val]
    change ι _ = ι D_poly * (Matrix.diagonal (fun l ↦
      ((Function.update (1 : Fin (N + 1) → Kˣ) 0
        (Matrix.GeneralLinearGroup.det g_gen)⁻¹ l : Kˣ) : K)) * g_gen.val) i j
    rw [Matrix.mul_apply]
    simp only [Matrix.diagonal_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hi : i = 0
      · subst hi
        have hupd : ((Function.update (1 : Fin (N + 1) → Kˣ) 0
            (Matrix.GeneralLinearGroup.det g_gen)⁻¹ 0 : Kˣ) : K) = (ι D_poly)⁻¹ := by
          rw [Function.update_self, Units.val_inv_eq_inv_val, hdet_gen]
        have hιD : ι D_poly ≠ 0 := fun hz ↦ hD_ne (hι_inj (hz.trans (map_zero ι).symm))
        simp only [↓reduceIte, hupd, g_gen]
        change ι (MvPolynomial.X (0, j)) = ι D_poly * ((ι D_poly)⁻¹ * ι (MvPolynomial.X (0, j)))
        field_simp [hιD]
      · have hupd : ((Function.update (1 : Fin (N + 1) → Kˣ) 0
            (Matrix.GeneralLinearGroup.det g_gen)⁻¹ i : Kˣ) : K) = 1 := by
          rw [Function.update_of_ne hi]; rfl
        simp only [hi, ↓reduceIte, hupd, one_mul, map_mul, g_gen]; rfl
    · intro l _ hli; simp [Ne.symm hli]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hM_poly_eval : ∀ h : GL (Fin (N + 1)) k, h.val.det = 1 →
      M_poly.map (MvPolynomial.eval (fun p : Var ↦ h.val p.1 p.2)) = h.val := by
    intro h hh_det
    have hD_h : MvPolynomial.eval (fun p : Var ↦ h.val p.1 p.2) D_poly = 1 := by
      change (MvPolynomial.eval (fun p : Var ↦ h.val p.1 p.2))
        ((Matrix.of fun i j : Fin (N + 1) ↦ MvPolynomial.X (i, j)).det) = 1
      rw [RingHom.map_det]
      have hmat : (MvPolynomial.eval (fun p : Var ↦ h.val p.1 p.2)).mapMatrix
          (Matrix.of fun i j : Fin (N + 1) ↦ MvPolynomial.X (i, j)) = h.val := by
        ext i j; simp
      rw [hmat, hh_det]
    ext i j; simp only [Matrix.map_apply, M_poly, Matrix.of_apply]
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi, hD_h]
  let F_M : MvPolynomial (Fin (N + 1)) Poly :=
    MvPolynomial.linearSubst M_poly (F.map MvPolynomial.C)
  have hFM_K : ∀ w : Fin (N + 1) →₀ ℕ,
      ι (F_M.coeff w) =
        (ι D_poly) ^ d * (MvPolynomial.linearSubst g_sl.val (F.map ι_kK)).coeff w := by
    intro w
    rw [← MvPolynomial.coeff_map, MvPolynomial.map_linearSubst, hM_poly_K]
    have hF_hom : (F.map ι_kK).IsHomogeneous d := hF.map ι_kK
    have hFmap : (F.map MvPolynomial.C).map ι = F.map ι_kK := by rw [MvPolynomial.map_map]
    rw [hFmap, hF_hom.linearSubst_smul, MvPolynomial.coeff_smul, smul_eq_mul]
  have hFM_eval : ∀ (h : GL (Fin (N + 1)) k) (hh_det : h.val.det = 1) (w : Fin (N + 1) →₀ ℕ),
      MvPolynomial.eval (fun p : Var ↦ h.val p.1 p.2) (F_M.coeff w) =
        (MvPolynomial.linearSubst h.val F).coeff w := by
    intro h hh_det w
    rw [← MvPolynomial.coeff_map, MvPolynomial.map_linearSubst, hM_poly_eval h hh_det]
    have hFmap : (F.map MvPolynomial.C).map
        (MvPolynomial.eval (fun p : Var ↦ h.val p.1 p.2)) = F := by
      rw [MvPolynomial.map_map]
      have hid : (MvPolynomial.eval (fun p : Var ↦ h.val p.1 p.2)).comp MvPolynomial.C =
          RingHom.id k := by apply RingHom.ext; intro c; simp
      rw [hid, MvPolynomial.map_id]
    rw [hFmap]
  let Ψ : MvPolynomial (HomMonomial N d) k →+* K :=
    MvPolynomial.eval₂Hom ι_kK (homCoeffVec d (MvPolynomial.linearSubst g_sl.val (F.map ι_kK)))
  have hker_orbit : ∀ P : MvPolynomial (HomMonomial N d) k, Ψ P = 0 →
      ∀ h : GL (Fin (N + 1)) k, h.val.det = 1 →
        MvPolynomial.eval (homCoeffVec d (MvPolynomial.linearSubst h.val F)) P = 0 := by
    intro P hΨ h hh_det
    have hclear : ∀ Q : MvPolynomial (HomMonomial N d) k, ∃ (E : ℕ) (Num : Poly),
        ι Num = (ι D_poly) ^ E * Ψ Q ∧
        MvPolynomial.eval (fun p : Var ↦ h.val p.1 p.2) Num =
          MvPolynomial.eval (homCoeffVec d (MvPolynomial.linearSubst h.val F)) Q := by
      have hD_h : MvPolynomial.eval (fun p : Var ↦ h.val p.1 p.2) D_poly = 1 := by
        change (MvPolynomial.eval (fun p : Var ↦ h.val p.1 p.2))
          ((Matrix.of fun i j : Fin (N + 1) ↦ MvPolynomial.X (i, j)).det) = 1
        rw [RingHom.map_det]
        have hmat : (MvPolynomial.eval (fun p : Var ↦ h.val p.1 p.2)).mapMatrix
            (Matrix.of fun i j : Fin (N + 1) ↦ MvPolynomial.X (i, j)) = h.val := by
          ext i j; simp
        rw [hmat, hh_det]
      intro Q; induction Q using MvPolynomial.induction_on with
      | C c => exact ⟨0, MvPolynomial.C c, by simp [Ψ, ι_kK], by simp⟩
      | add P₁ P₂ ih₁ ih₂ =>
        obtain ⟨E₁, N₁, hN₁_K, hN₁_h⟩ := ih₁; obtain ⟨E₂, N₂, hN₂_K, hN₂_h⟩ := ih₂
        refine ⟨E₁ + E₂, D_poly ^ E₂ * N₁ + D_poly ^ E₁ * N₂, ?_, ?_⟩
        · simp only [map_add, map_mul, map_pow, hN₁_K, hN₂_K, pow_add]; ring
        · simp only [map_add, map_mul, map_pow, hD_h, one_pow, one_mul, hN₁_h, hN₂_h]
      | mul_X Q m ih =>
        obtain ⟨E, Num, hNum_K, hNum_h⟩ := ih
        refine ⟨E + d, Num * F_M.coeff m.1, ?_, ?_⟩
        · simp only [map_mul, hNum_K, hFM_K m.1, pow_add, Ψ, MvPolynomial.eval₂Hom_X',
            homCoeffVec_def]
          ring
        · simp only [map_mul, MvPolynomial.eval_X, hNum_h, hFM_eval h hh_det m.1]; rfl
    obtain ⟨E, Num, hNum_K, hNum_h⟩ := hclear P
    have hNum0 : Num = 0 := hι_inj (by rw [hNum_K, hΨ, mul_zero, map_zero])
    rw [← hNum_h, hNum0, map_zero]
  let A : Subring K := Ψ.range
  let mG : Ideal (MvPolynomial (HomMonomial N d) k) :=
    RingHom.ker (MvPolynomial.eval (homCoeffVec d G))
  let I : Ideal A := Ideal.map Ψ.rangeRestrict mG
  have hI_ne_top : I ≠ ⊤ := by
    intro htop; have h1 : (1 : A) ∈ I := htop ▸ Submodule.mem_top
    rw [Ideal.mem_map_iff_of_surjective _ Ψ.rangeRestrict_surjective] at h1
    obtain ⟨P, hPmG, hP1⟩ := h1
    have hΨsub : Ψ (P - 1) = 0 := by
      rw [map_sub, map_one]; exact sub_eq_zero.mpr (congrArg Subtype.val hP1)
    have horb : ∀ H ∈ slOrbit F, MvPolynomial.eval (homCoeffVec d H) (P - 1) = 0 := by
      rintro _ ⟨h, hh_det, rfl⟩; exact hker_orbit (P - 1) hΨsub h hh_det
    have hG0 := hG.2 (P - 1) horb
    rw [map_sub, map_one, show MvPolynomial.eval (homCoeffVec d G) P = 0 from hPmG,
      zero_sub, neg_eq_zero] at hG0
    exact one_ne_zero hG0
  obtain ⟨R, hAR, hIR⟩ := Ideal.image_subset_nonunits_valuationSubring I hI_ne_top
  have hιk_mem : ∀ c : k, ι_kK c ∈ R := fun c ↦ hAR ⟨MvPolynomial.C c, by simp [Ψ]⟩
  let φ_kR : k →+* R := ι_kK.codRestrict R.toSubring hιk_mem
  have hcoeff_R : ∀ w : Fin (N + 1) →₀ ℕ,
      (MvPolynomial.linearSubst g_sl.val (F.map ι_kK)).coeff w ∈ R ∧
      (MvPolynomial.linearSubst g_sl.val (F.map ι_kK)).coeff w - ι_kK (G.coeff w) ∈ R.nonunits := by
    intro w
    by_cases hw : w.degree = d
    · have hmemA : homCoeffVec d (MvPolynomial.linearSubst g_sl.val (F.map ι_kK)) ⟨w, hw⟩ ∈ A :=
        ⟨MvPolynomial.X ⟨w, hw⟩, by simp [Ψ]⟩
      have hnu : (MvPolynomial.linearSubst g_sl.val (F.map ι_kK)).coeff w - ι_kK (G.coeff w) ∈
          R.nonunits := by
        have himg := hIR ⟨Ψ.rangeRestrict (MvPolynomial.X ⟨w, hw⟩ - MvPolynomial.C (G.coeff w)),
          Ideal.mem_map_of_mem _ (by simp [mG, homCoeffVec_def]), rfl⟩
        simpa [Ψ, homCoeffVec_def] using himg
      exact ⟨hAR hmemA, hnu⟩
    · have hF_hom : (MvPolynomial.linearSubst g_sl.val (F.map ι_kK)).IsHomogeneous d :=
        (hF.map ι_kK).linearSubst g_sl.val
      rw [hF_hom.coeff_eq_zero hw, hG.1.coeff_eq_zero hw, map_zero, sub_self]
      exact ⟨R.zero_mem, R.nonunits.zero_mem⟩
  obtain ⟨u₁, u₂, t, hg_decomp⟩ := cartan_decomp_valuationSubring R g_sl
  let ιR : R →+* K := algebraMap R K
  have hdet_t := valuation_prod_diag_eq_one_of_det_one R hg_sl_det hg_decomp
  by_cases hall_unit : ∀ i, R.valuation ((t i : Kˣ) : K) = 1
  · left
    obtain ⟨g_R, hgR_map⟩ := exists_lift_cartan_of_valuation_eq_one R hg_decomp hall_unit
    let res := IsLocalRing.residue R
    refine exists_sl_specialize_eq R φ_kR g_R ?_ F G ?_
    · have hdetR : g_R.val.det = 1 := by
        apply Subtype.ext; change ιR g_R.val.det = 1
        have hmat : g_R.val.map ιR = g_sl.val := congrArg Units.val hgR_map
        rw [RingHom.map_det, RingHom.mapMatrix_apply, hmat, hg_sl_det]
      have hmap_det : (Matrix.GeneralLinearGroup.map res g_R).val.det = res g_R.val.det := by
        change (g_R.val.map res).det = res g_R.val.det; exact (RingHom.map_det res g_R.val).symm
      rw [hmap_det, hdetR, map_one]
    · ext w
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, ← sub_eq_zero, RingHom.comp_apply,
        ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal]
      have hdiff := (hcoeff_R w).2
      have hmap_eq : ιR ((MvPolynomial.linearSubst g_R.val (F.map φ_kR)).coeff w) =
          (MvPolynomial.linearSubst g_sl.val (F.map ι_kK)).coeff w := by
        rw [← MvPolynomial.coeff_map, MvPolynomial.map_linearSubst, MvPolynomial.map_map]
        have hmat : g_R.val.map ιR = g_sl.val := congrArg Units.val hgR_map
        rw [hmat]; rfl
      have hsub_val : (((MvPolynomial.linearSubst g_R.val (F.map φ_kR)).coeff w -
          φ_kR (G.coeff w) : R) : K) =
          (MvPolynomial.linearSubst g_sl.val (F.map ι_kK)).coeff w - ι_kK (G.coeff w) := by
        change ιR ((MvPolynomial.linearSubst g_R.val (F.map φ_kR)).coeff w - φ_kR (G.coeff w)) = _
        rw [map_sub, hmap_eq]; rfl
      exact R.coe_mem_nonunits_iff.mp (hsub_val ▸ hdiff)
  · right
    let F_sl := MvPolynomial.linearSubst g_sl.val (F.map ι_kK)
    let G_R : MvPolynomial (Fin (N + 1)) R :=
      ∑ m ∈ F_sl.support, MvPolynomial.monomial m ⟨_, (hcoeff_R m).1⟩
    have hGR_coeff : ∀ m, (G_R.coeff m : K) = F_sl.coeff m := by
      intro m; simp only [G_R, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases hm : m ∈ F_sl.support
      · rw [Finset.sum_eq_single m]
        · simp [F_sl]
        · intro j _ hjm; exact ite_eq_right hjm
        · intro hnot; exact absurd hm hnot
      · rw [Finset.sum_eq_zero fun j hj ↦ by
          have hjm : j ≠ m := fun h ↦ hm (h ▸ hj); simp [ite_eq_right hjm]]
        exact (MvPolynomial.notMem_support_iff.mp hm).symm
    have hGR_K : G_R.map ιR = F_sl := by ext m; rw [MvPolynomial.coeff_map]; exact hGR_coeff m
    refine ⟨K, inferInstance, R, φ_kR, u₁, t, hdet_t, hall_unit, fun w hw ↦ ?_⟩
    obtain ⟨u_w, hmwp_eq⟩ := mwp_mem_of_cartan_diag_eq R φ_kR ι_kK rfl hg_decomp F G_R hGR_K hw
    refine ⟨hmwp_eq ▸ ((u_w⁻¹ : Rˣ).val * (MvPolynomial.linearSubst u₂⁻¹.val G_R).coeff w).prop,
      fun hG0 ↦ ?_⟩
    rw [hmwp_eq]
    change (((u_w⁻¹ : Rˣ).val * (MvPolynomial.linearSubst u₂⁻¹.val G_R).coeff w : R) : K) ∈
      R.nonunits
    refine (R.coe_mem_nonunits_iff (a :=
      (u_w⁻¹ : Rˣ).val * (MvPolynomial.linearSubst u₂⁻¹.val G_R).coeff w)).mpr
      (Ideal.mul_mem_left _ _ ?_)
    rw [MvPolynomial.linearSubst_eq_aeval, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
      MvPolynomial.coeff_sum]
    refine Ideal.sum_mem _ fun m _ ↦ ?_
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul]
    refine (IsLocalRing.maximalIdeal R).mul_mem_right _ ?_
    rw [← R.coe_mem_nonunits_iff (a := G_R.coeff m)]
    have h1 := (hcoeff_R m).2
    rw [hG0, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, map_zero, sub_zero] at h1
    change (G_R.coeff m : K) ∈ R.nonunits; rwa [hGR_coeff m]

private theorem slStabilizer_finite_of_forall_alphaDeg_pos {k : Type*} [Field k] [IsAlgClosed k]
    {F : MvPolynomial (Fin (N + 1)) k} (hF0 : F ≠ 0)
    (hHM : ∀ (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ),
      α ≠ 0 → ∑ i, α i = 0 →
      0 < alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0)) :
    (slStabilizer F).Finite := by
  classical
  by_contra hinf
  let Var := Fin (N + 1) × Fin (N + 1)
  let Poly := MvPolynomial Var k
  let toPt : GL (Fin (N + 1)) k → (Var → k) := fun h p ↦ h.val p.1 p.2
  have htoPt_inj : Function.Injective toPt := fun h₁ h₂ h ↦
    Matrix.GeneralLinearGroup.ext fun i j ↦ congrFun h (i, j)
  let Z : Set (Var → k) := toPt '' slStabilizer F
  have hZ_inf : Z.Infinite := Set.Infinite.image (fun _ _ _ _ heq ↦ htoPt_inj heq) hinf
  have h1_mem : toPt 1 ∈ Z := ⟨1, ⟨by simp, by simp⟩, rfl⟩
  let I : Ideal Poly := MvPolynomial.vanishingIdeal k Z
  have hI_ne_top : I ≠ ⊤ := fun htop ↦ by
    have hev := (htop ▸ Submodule.mem_top : (1 : Poly) ∈ I) (toPt 1) h1_mem; simp at hev
  let A := Poly ⧸ I
  have : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
  have : Algebra.FiniteType k A :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  obtain ⟨s, φ, hφ_inj, hφ_int⟩ := exists_integral_inj_algHom_of_fg k A
  have hs_ne_zero : s ≠ 0 := by
    rintro rfl
    let e0 : MvPolynomial (Fin 0) k ≃ₐ[k] k := MvPolynomial.isEmptyAlgEquiv k (Fin 0)
    have hint_k : Algebra.IsIntegral k A := by
      refine ⟨fun a ↦ ?_⟩
      obtain ⟨p, hp_mon, hp_eval⟩ := hφ_int a
      refine ⟨p.map e0.toRingHom, hp_mon.map e0.toRingHom, ?_⟩
      have hcomp : (algebraMap k A).comp e0.toRingHom = φ.toRingHom := by
        apply RingHom.ext; intro q
        have hq2 : q = MvPolynomial.C (e0 q) := by
          apply e0.injective; change e0 q = e0 (algebraMap k _ (e0 q)); rw [AlgEquiv.commutes]; rfl
        rw [RingHom.comp_apply]; change algebraMap k A (e0 q) = φ q
        rw [← AlgHom.commutes φ (e0 q)]; congr 1; exact hq2.symm
      rw [Polynomial.eval₂_map, hcomp]; exact hp_eval
    have : Module.Finite k A := Algebra.IsIntegral.finite
    have : Finite (A →ₐ[k] k) := (linearIndependent_algHom_toLinearMap k A k).finite
    let evA : (Var → k) → (A →ₐ[k] k) := fun z ↦
      if hz : z ∈ Z then Ideal.Quotient.liftₐ I (MvPolynomial.aeval z) fun P hP ↦ hP z hz
      else Ideal.Quotient.liftₐ I (MvPolynomial.aeval (toPt 1)) fun P hP ↦ hP _ h1_mem
    have hevA_inj : Set.InjOn evA Z := fun z₁ hz₁ z₂ hz₂ heq ↦ funext fun p ↦ by
      have hp := congrArg (fun f : A →ₐ[k] k ↦ f (Ideal.Quotient.mk I (MvPolynomial.X p))) heq
      simp only [evA, dite_eq_left hz₁, dite_eq_left hz₂] at hp
      change Ideal.Quotient.lift I (MvPolynomial.aeval z₁).toRingHom _
          (Ideal.Quotient.mk I (MvPolynomial.X p)) =
        Ideal.Quotient.lift I (MvPolynomial.aeval z₂).toRingHom _
          (Ideal.Quotient.mk I (MvPolynomial.X p)) at hp
      rw [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk] at hp
      change MvPolynomial.aeval z₁ (MvPolynomial.X p) =
        MvPolynomial.aeval z₂ (MvPolynomial.X p) at hp
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X] at hp
      exact hp
    exact hZ_inf (Set.Finite.of_finite_image (Set.toFinite _) hevA_inj)
  have hs_pos : 0 < s := Nat.pos_of_ne_zero hs_ne_zero
  let B := MvPolynomial (Fin s) k
  let K₀ := FractionRing B
  let T : K₀ := algebraMap B K₀ (MvPolynomial.X ⟨0, hs_pos⟩)
  let R_int : Subring K₀ := (integralClosure k K₀).toSubring
  have hT_not_mem : T ∉ R_int := by
    intro hT
    change T ∈ integralClosure k K₀ at hT
    rw [mem_integralClosure_iff] at hT
    obtain ⟨p, hp_mon, hp_eval⟩ := hT
    let evalB : Polynomial k →+* B :=
      Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X ⟨0, hs_pos⟩)
    have hev_eq : Polynomial.eval₂ (algebraMap k K₀) T p = algebraMap B K₀ (evalB p) := by
      have hcomp : (Polynomial.eval₂RingHom (algebraMap k K₀) T) =
          (algebraMap B K₀).comp evalB := by
        apply Polynomial.ringHom_ext
        · intro c; simp [evalB, IsScalarTower.algebraMap_apply k B K₀]; rfl
        · simp [evalB, T]
      exact RingHom.congr_fun hcomp p
    rw [hev_eq] at hp_eval
    have hpB0 : evalB p = 0 :=
      IsFractionRing.injective B K₀ (hp_eval.trans (map_zero (algebraMap B K₀)).symm)
    have hp0 : p = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot p fun hfin ↦ ?_
      obtain ⟨c, hc_not⟩ := Infinite.exists_notMem_finset hfin.toFinset
      apply hc_not; rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Polynomial.IsRoot]
      have hc := congrArg (MvPolynomial.eval (fun _ : Fin s ↦ c)) hpB0; rw [map_zero] at hc
      have hevc : (MvPolynomial.eval (fun _ : Fin s ↦ c)).comp evalB =
          Polynomial.evalRingHom c := by
        apply Polynomial.ringHom_ext
        · intro a; dsimp [evalB]
          rw [Polynomial.eval₂_C, Polynomial.eval_C, MvPolynomial.eval_C]
        · simp [evalB]
      rwa [← RingHom.comp_apply, hevc] at hc
    exact hp_mon.ne_zero hp0
  obtain ⟨R₀, hR₀_sub, hT_not_R₀⟩ :=
    Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hT_not_mem
  algebraize [φ.toRingHom]
  have : Algebra.IsIntegral B A := ⟨hφ_int⟩
  have : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hφ_inj
  obtain ⟨Q, _, hQ_prime, hQ_under⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (⊥ : Ideal B) (⊥ : Ideal A) (by simp [← RingHom.ker_eq_comap_bot])
  have : Q.IsPrime := hQ_prime
  let L := FractionRing (A ⧸ Q)
  let ψ_BL : B →+* L := (algebraMap (A ⧸ Q) L).comp ((Ideal.Quotient.mk Q).comp φ.toRingHom)
  have hker_bot : RingHom.ker ((Ideal.Quotient.mk Q).comp φ.toRingHom) = ⊥ := by
    rw [RingHom.ker_eq_comap_bot, ← Ideal.comap_comap]
    change Ideal.comap φ.toRingHom (RingHom.ker (Ideal.Quotient.mk Q)) = ⊥
    rw [Ideal.mk_ker]
    exact (hQ_under : Ideal.comap φ.toRingHom Q = ⊥)
  have hψ_inj : Function.Injective ψ_BL :=
    (IsFractionRing.injective (A ⧸ Q) L).comp ((RingHom.injective_iff_ker_eq_bot _).mpr hker_bot)
  let ι_K₀L : K₀ →+* L := IsFractionRing.lift hψ_inj
  let A_sub : Subring L := R₀.toSubring.map ι_K₀L
  let φ_R₀ : R₀ →+* A_sub := (ι_K₀L.comp R₀.subtype).codRestrict A_sub fun r ↦ ⟨r, r.2, rfl⟩
  have hφ_R₀_surj : Function.Surjective φ_R₀ := fun ⟨_, r, hr, rfl⟩ ↦ ⟨⟨r, hr⟩, rfl⟩
  let I_sub : Ideal A_sub := Ideal.map φ_R₀ (IsLocalRing.maximalIdeal R₀)
  have hI_sub_ne : I_sub ≠ ⊤ := by
    intro htop; have h1 : (1 : A_sub) ∈ I_sub := htop ▸ Submodule.mem_top
    rw [Ideal.mem_map_iff_of_surjective _ hφ_R₀_surj] at h1
    obtain ⟨m, hm_max, hm1⟩ := h1
    have hm_eq1 : m = 1 :=
      Subtype.ext (ι_K₀L.injective ((congrArg Subtype.val hm1).trans (map_one ι_K₀L).symm))
    exact (IsLocalRing.maximalIdeal.isMaximal R₀).ne_top
      (Ideal.eq_top_of_isUnit_mem _ (hm_eq1 ▸ hm_max) isUnit_one)
  obtain ⟨R, hAR, hIR⟩ := Ideal.image_subset_nonunits_valuationSubring I_sub hI_sub_ne
  have hR₀_to_R : ∀ r ∈ R₀, ι_K₀L r ∈ R := fun r hr ↦ hAR ⟨r, hr, rfl⟩
  have hT_not_R : ι_K₀L T ∉ R := by
    intro hTR
    have hT_ne0 : T ≠ 0 := fun h0 ↦ MvPolynomial.X_ne_zero _
      (IsFractionRing.injective B K₀ (h0.trans (map_zero (algebraMap B K₀)).symm))
    have hTinv_R₀ : T⁻¹ ∈ R₀ := (R₀.mem_or_inv_mem T).resolve_left hT_not_R₀
    have hTinv_max : (⟨T⁻¹, hTinv_R₀⟩ : R₀) ∈ IsLocalRing.maximalIdeal R₀ := by
      rw [IsLocalRing.mem_maximalIdeal]; rintro ⟨u, hu⟩
      have hTeq : T = ((u⁻¹ : R₀ˣ) : K₀) := by
        have h1 : T⁻¹ * (u⁻¹ : R₀ˣ) = 1 :=
          congrArg Subtype.val ((by rw [← hu, Units.mul_inv] :
            (⟨T⁻¹, hTinv_R₀⟩ : R₀) * (u⁻¹ : R₀ˣ) = 1))
        calc T = T * (T⁻¹ * (u⁻¹ : R₀ˣ)) := by rw [h1, mul_one]
          _ = (T * T⁻¹) * (u⁻¹ : R₀ˣ) := by ring
          _ = ((u⁻¹ : R₀ˣ) : K₀) := by rw [mul_inv_cancel₀ hT_ne0, one_mul]
      exact hT_not_R₀ (hTeq ▸ Subtype.prop _)
    have hinv_nu : ι_K₀L T⁻¹ ∈ R.nonunits :=
      hIR ⟨φ_R₀ ⟨T⁻¹, hTinv_R₀⟩, Ideal.mem_map_of_mem _ hTinv_max, rfl⟩
    rw [map_inv₀] at hinv_nu
    exact (R.coe_mem_nonunits_iff (a := ⟨(ι_K₀L T)⁻¹, R.nonunits_subset hinv_nu⟩)).mp hinv_nu
      (IsUnit.of_mul_eq_one ⟨ι_K₀L T, hTR⟩ (Subtype.ext (inv_mul_cancel₀
        (fun h0 ↦ hT_ne0 (ι_K₀L.injective (h0.trans (map_zero ι_K₀L).symm))))))
  let π_AL : A →ₐ[k] L :=
    ((Algebra.ofId (A ⧸ Q) L).restrictScalars k).comp (Ideal.Quotient.mkₐ k Q)
  let π : Poly →ₐ[k] L := π_AL.comp (Ideal.Quotient.mkₐ k I)
  have hπ_vanish : ∀ P ∈ I, π P = 0 := fun P hP ↦ by
    have h0 : Ideal.Quotient.mkₐ k I P = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hP; simp [π, h0]
  let Xmat : Matrix (Fin (N + 1)) (Fin (N + 1)) Poly :=
    Matrix.of fun i j ↦ MvPolynomial.X (i, j)
  have hdet_π : (Matrix.of fun i j : Fin (N + 1) ↦ π (MvPolynomial.X (i, j))).det = 1 := by
    have hmem : Xmat.det - 1 ∈ I := by
      rintro _ ⟨h, ⟨hh_det, _⟩, rfl⟩
      dsimp only [Xmat]
      rw [map_sub, map_one]
      let evh : Poly →+* k := (MvPolynomial.aeval (toPt h)).toRingHom
      change evh (Matrix.of fun i j : Fin (N + 1) ↦ MvPolynomial.X (i, j)).det - 1 = 0
      rw [RingHom.map_det evh]
      have hmat : evh.mapMatrix
          (Matrix.of fun i j : Fin (N + 1) ↦ MvPolynomial.X (i, j)) = h.val := by
        ext i j; dsimp [evh, toPt]
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, MvPolynomial.eval_X]
      rw [hmat, hh_det, sub_self]
    have h0 := hπ_vanish _ hmem
    dsimp only [Xmat] at h0; rw [map_sub, map_one] at h0
    change π.toRingHom (Matrix.of fun i j : Fin (N + 1) ↦ MvPolynomial.X (i, j)).det - 1 = 0 at h0
    rw [RingHom.map_det π.toRingHom] at h0
    have hmat : (Matrix.of fun i j : Fin (N + 1) ↦ π (MvPolynomial.X (i, j))) =
        π.toRingHom.mapMatrix (Matrix.of fun i j : Fin (N + 1) ↦ MvPolynomial.X (i, j)) := rfl
    rw [hmat]; exact sub_eq_zero.mp h0
  let g_L : GL (Fin (N + 1)) L := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun i j : Fin (N + 1) ↦ π (MvPolynomial.X (i, j)))
    (by rw [hdet_π]; exact one_ne_zero)
  let ι_kL : k →+* L := algebraMap k L
  have hφ_kR_ex : ∀ c : k, ι_kL c ∈ R := by
    intro c
    have hc_R₀ : algebraMap k K₀ c ∈ R₀ :=
      hR₀_sub (Subalgebra.algebraMap_mem (integralClosure k K₀) c)
    have heq : ι_K₀L (algebraMap k K₀ c) = ι_kL c := by
      rw [IsScalarTower.algebraMap_apply k B K₀, IsFractionRing.lift_algebraMap]
      change algebraMap (A ⧸ Q) L (Ideal.Quotient.mk Q (φ (algebraMap k B c))) = algebraMap k L c
      rw [AlgHom.commutes]; exact (IsScalarTower.algebraMap_apply k (A ⧸ Q) L c).symm
    rw [← heq]; exact hR₀_to_R _ hc_R₀
  let φ_kR : k →+* R := ι_kL.codRestrict R.toSubring hφ_kR_ex
  have hg_L_fix : MvPolynomial.linearSubst g_L.val (F.map ι_kL) = F.map ι_kL := by
    ext w
    let Pw : Poly :=
      (MvPolynomial.linearSubst Xmat (F.map MvPolynomial.C)).coeff w - MvPolynomial.C (F.coeff w)
    have hmem : Pw ∈ I := by
      rintro _ ⟨h, ⟨_, hh_fix⟩, rfl⟩
      dsimp only [Pw, Xmat]; rw [map_sub, MvPolynomial.aeval_C]
      have hev_eq : MvPolynomial.aeval (toPt h)
          ((MvPolynomial.linearSubst (Matrix.of fun i j ↦ MvPolynomial.X (i, j))
            (F.map MvPolynomial.C)).coeff w) = (MvPolynomial.linearSubst h.val F).coeff w := by
        change MvPolynomial.eval₂Hom (algebraMap k k) (toPt h) _ = _
        rw [eval_linearSubst_Xmat]
        exact congrArg
          (fun P : MvPolynomial (Fin (N + 1)) k ↦ (MvPolynomial.linearSubst h.val P).coeff w)
          (MvPolynomial.map_id F)
      rw [hev_eq, hh_fix]; exact sub_self (F.coeff w)
    have h0 := hπ_vanish Pw hmem
    dsimp only [Pw, Xmat] at h0; rw [map_sub] at h0
    have hπ_eq : π.toRingHom =
        MvPolynomial.eval₂Hom ι_kL (fun p : Fin (N + 1) × Fin (N + 1) ↦ g_L.val p.1 p.2) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp only [MvPolynomial.eval₂Hom_C]; exact AlgHom.commutes π c
      · intro p; simp [g_L]
    have h1 : π (((MvPolynomial.linearSubst
        (Matrix.of fun i j : Fin (N + 1) ↦ MvPolynomial.X (i, j))
        (F.map MvPolynomial.C))).coeff w) =
        (MvPolynomial.linearSubst g_L.val (F.map ι_kL)).coeff w := by
      change π.toRingHom _ = _; rw [hπ_eq]; exact eval_linearSubst_Xmat ι_kL g_L.val F w
    have h2 : π (MvPolynomial.C (F.coeff w)) = (F.map ι_kL).coeff w := by
      rw [MvPolynomial.coeff_map]; exact AlgHom.commutes π (F.coeff w)
    rw [h1, h2] at h0; exact sub_eq_zero.mp h0
  have hg_L_not_R : ¬ ∀ i j, g_L.val i j ∈ R := by
    intro hallR
    have hπ_R : ∀ P : Poly, π P ∈ R := by
      intro P; induction P using MvPolynomial.induction_on with
      | C c => change π (algebraMap k Poly c) ∈ R; rw [AlgHom.commutes]; exact hφ_kR_ex c
      | add P₁ P₂ ih₁ ih₂ => rw [map_add]; exact R.toSubring.add_mem ih₁ ih₂
      | mul_X P p ih => rw [map_mul]; exact R.toSubring.mul_mem ih (hallR p.1 p.2)
    obtain ⟨P_T, hPT⟩ := Ideal.Quotient.mk_surjective (φ (MvPolynomial.X ⟨0, hs_pos⟩))
    have hTeq : ι_K₀L T = π P_T := by
      simp only [T, ι_K₀L, IsFractionRing.lift_algebraMap, ψ_BL, RingHom.comp_apply]
      change algebraMap (A ⧸ Q) L (Ideal.Quotient.mk Q (φ (MvPolynomial.X ⟨0, hs_pos⟩))) = _
      rw [← hPT]; rfl
    exact hT_not_R (hTeq ▸ hπ_R P_T)
  obtain ⟨u₁, u₂, t, hg_decomp⟩ := cartan_decomp_valuationSubring R g_L
  let ιR : R →+* L := algebraMap R L
  have hnot_all_unit : ¬ ∀ i, R.valuation ((t i : Lˣ) : L) = 1 := by
    intro hall_unit
    obtain ⟨g_R, hgR_map⟩ := exists_lift_cartan_of_valuation_eq_one R hg_decomp hall_unit
    apply hg_L_not_R; intro i j
    have hmat : g_R.val.map ιR = g_L.val := congrArg Units.val hgR_map
    rw [← hmat, Matrix.map_apply]; exact Subtype.prop _
  have hdet_t := valuation_prod_diag_eq_one_of_det_one R hdet_π hg_decomp
  let F₁ : MvPolynomial (Fin (N + 1)) R := MvPolynomial.linearSubst u₁.val (F.map φ_kR)
  let S := (F₁.map (IsLocalRing.residue R)).support
  have hS_mem : ∀ w ∈ S, monomialWeightProduct t w ∈ R := fun w hw ↦ by
    obtain ⟨u_w, hmwp_eq⟩ := mwp_mem_of_cartan_diag_eq R φ_kR ι_kL rfl hg_decomp F (F.map φ_kR)
      (by rw [MvPolynomial.map_map]; exact hg_L_fix.symm) hw
    exact hmwp_eq ▸
      ((u_w⁻¹ : Rˣ).val * (MvPolynomial.linearSubst u₂⁻¹.val (F.map φ_kR)).coeff w).prop
  obtain ⟨α, hα_ne, hα_sum, hα_le⟩ :=
    exists_weak_sep_weights_of_nonunit_diag R t hdet_t hnot_all_unit S hS_mem
  obtain ⟨g, hg_supp⟩ := exists_gl_specialize_support_subset R φ_kR u₁ F
  have hdeg_le : alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) ≤ 0 :=
    (alphaDeg_le_iff _ _ _).mpr fun w hw ↦ hα_le w (hg_supp (MvPolynomial.mem_support_iff.mpr hw))
  exact not_lt_of_ge hdeg_le (hHM g α hα_ne hα_sum)

/-! ### 4. Sufficiency and Equivalence of Proposition 2.2 -/

/-- Sufficiency direction of Proposition 2.2 for semistability over an
algebraically closed field `k`. -/
theorem isGITSemistable_of_forall_alphaDeg_nonneg {k : Type u} [Field k] [IsAlgClosed k] {d : ℕ}
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hHM : ∀ (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ),
      α ≠ 0 → ∑ i, α i = 0 →
      0 ≤ alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0)) :
    IsGITSemistable d F := by
  refine ⟨hF, hF0, fun h0 ↦ ?_⟩
  rcases exists_valuation_dom_orbitClosure hF h0 with
    ⟨h, _, hh⟩ | ⟨L, _, R, φ_kR, u₁, t, hdet_t, _, hS_prop⟩
  · exact linearSubst_ne_zero h hF0 hh
  · let S := ((MvPolynomial.linearSubst u₁.val (F.map φ_kR)).map (IsLocalRing.residue R)).support
    have hS_ne : S.Nonempty := by
      rw [MvPolynomial.support_nonempty]; intro hzero; apply hF0
      let u₁E := Matrix.GeneralLinearGroup.map (IsLocalRing.residue R) u₁
      let φ_kE := (IsLocalRing.residue R).comp φ_kR
      have heqE : (MvPolynomial.linearSubst u₁.val (F.map φ_kR)).map (IsLocalRing.residue R) =
          MvPolynomial.linearSubst u₁E.val (F.map φ_kE) := by
        rw [MvPolynomial.map_linearSubst, MvPolynomial.map_map]; rfl
      rw [heqE] at hzero
      have hFmap0 : F.map φ_kE = 0 := by by_contra hne; exact linearSubst_ne_zero u₁E hne hzero
      ext w
      have hw0 := congrArg (fun P : MvPolynomial (Fin (N + 1)) _ ↦ P.coeff w) hFmap0
      rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at hw0
      exact φ_kE.injective (hw0.trans (map_zero φ_kE).symm)
    obtain ⟨α, hα_ne, hα_sum, hα_lt⟩ := exists_sep_weights_of_strict_nonunits R t hdet_t S hS_ne
      fun w hw ↦ (hS_prop w hw).2 rfl
    obtain ⟨g, hg_supp⟩ := exists_gl_specialize_support_subset R φ_kR u₁ F
    obtain ⟨w₀, hw₀_coeff, hdeg_eq⟩ := exists_coeff_ne_zero_alphaDeg_eq α
      (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0)
    have hdeg_lt :
        alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) < 0 := by
      rw [hdeg_eq]; exact hα_lt w₀ (hg_supp (MvPolynomial.mem_support_iff.mpr hw₀_coeff))
    exact not_lt_of_ge (hHM g α hα_ne hα_sum) hdeg_lt

/-- Full equivalence of Proposition 2.2 for GIT semistability. -/
theorem isGITSemistable_iff_forall_alphaDeg_nonneg {k : Type*} [Field k] [IsAlgClosed k] {d : ℕ}
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) :
    IsGITSemistable d F ↔ ∀ (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ),
      α ≠ 0 → ∑ i, α i = 0 →
      0 ≤ alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) :=
  ⟨fun hss g α hα hsum ↦ hss.forall_alphaDeg_nonneg g α hα hsum,
   isGITSemistable_of_forall_alphaDeg_nonneg hF hF0⟩
/-- Monotone-weight form of Proposition 2.2 for GIT semistability. -/
theorem isGITSemistable_iff_forall_monotone_alphaDeg_nonneg {k : Type*} [Field k] [IsAlgClosed k]
    {d : ℕ} {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) :
    IsGITSemistable d F ↔ ∀ (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ),
      Monotone α → α ≠ 0 → ∑ i, α i = 0 →
      0 ≤ alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) := by
  rw [isGITSemistable_iff_forall_alphaDeg_nonneg hF hF0]
  refine ⟨fun h g α _ hα hsum ↦ h g α hα hsum, fun h g α hα hsum ↦ ?_⟩
  obtain ⟨g', α', hmon, hne', hsum', hdeg⟩ := exists_monotone_alphaDeg_eq g α F
  rw [← hdeg (linearSubst_ne_zero g hF0) (linearSubst_ne_zero g' hF0)]
  exact h g' α' hmon (hne' hα) (hsum'.trans hsum)
/-- Sufficiency direction of Proposition 2.2 for stability over an
algebraically closed field `k`. -/
theorem isGITStable_of_forall_alphaDeg_pos {k : Type u} [Field k] [IsAlgClosed k] {d : ℕ}
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hHM : ∀ (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ), α ≠ 0 → ∑ i, α i = 0 →
      0 < alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0)) :
    IsGITStable d F := by
  refine ⟨hF, hF0, fun G hG ↦ ?_, slStabilizer_finite_of_forall_alphaDeg_pos hF0 hHM⟩
  rcases exists_valuation_dom_orbitClosure hF hG with
    hmem | ⟨L, _, R, φ_kR, u₁, t, hdet_t, hnot_unit, hS_prop⟩
  · exact hmem
  · exfalso
    let S := ((MvPolynomial.linearSubst u₁.val (F.map φ_kR)).map (IsLocalRing.residue R)).support
    obtain ⟨α, hα_ne, hα_sum, hα_le⟩ :=
      exists_weak_sep_weights_of_nonunit_diag R t hdet_t hnot_unit S fun w hw ↦ (hS_prop w hw).1
    obtain ⟨g, hg_supp⟩ := exists_gl_specialize_support_subset R φ_kR u₁ F
    have hdeg_le : alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) ≤ 0 :=
      (alphaDeg_le_iff _ _ _).mpr fun w hw ↦ hα_le w (hg_supp (MvPolynomial.mem_support_iff.mpr hw))
    exact not_lt_of_ge hdeg_le (hHM g α hα_ne hα_sum)
/-- Full equivalence of Proposition 2.2 for GIT stability. -/
theorem isGITStable_iff_forall_alphaDeg_pos {k : Type*} [Field k] [IsAlgClosed k] {d : ℕ}
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) :
    IsGITStable d F ↔ ∀ (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ),
      α ≠ 0 → ∑ i, α i = 0 →
      0 < alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) :=
  ⟨fun hst g α hα hsum ↦ hst.forall_alphaDeg_pos g α hα hsum,
   isGITStable_of_forall_alphaDeg_pos hF hF0⟩
/-- Monotone-weight form of Proposition 2.2 for GIT stability. -/
theorem isGITStable_iff_forall_monotone_alphaDeg_pos {k : Type*} [Field k] [IsAlgClosed k]
    {d : ℕ} {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) :
    IsGITStable d F ↔ ∀ (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ),
      Monotone α → α ≠ 0 → ∑ i, α i = 0 →
      0 < alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) := by
  rw [isGITStable_iff_forall_alphaDeg_pos hF hF0]
  refine ⟨fun h g α _ hα hsum ↦ h g α hα hsum, fun h g α hα hsum ↦ ?_⟩
  obtain ⟨g', α', hmon, hne', hsum', hdeg⟩ := exists_monotone_alphaDeg_eq g α F
  rw [← hdeg (linearSubst_ne_zero g hF0) (linearSubst_ne_zero g' hF0)]
  exact h g' α' hmon (hne' hα) (hsum'.trans hsum)
end SufficiencyHM
end Papers.arxiv_2312_09774
