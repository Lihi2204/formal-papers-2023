module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakhyt Aitzhanova, Leonid Makar-Limanov,
   Ualbai Umirbaev, "Automorphisms of Veronese subalgebras of polynomial algebras and free
   Poisson algebras", arXiv:2307.07823, https://arxiv.org/abs/2307.07823, DOI:
   https://doi.org/10.1142/s0219498825500951. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07823.WeightedVeroneseRatio
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Lifting Automorphisms from Weighted Veronese Subalgebras

This module proves `exists_weightedVeronese_algEquiv_extension`, the weighted polynomial
lifting theorem underlying Theorem 1 and Corollary 4 of
Bakhyt Aitzhanova, Leonid Makar-Limanov, and Ualbai Umirbaev, *Automorphisms of Veronese
subalgebras of polynomial algebras and free Poisson algebras* (`arXiv:2307.07823v1`).

Over a field `K` closed under taking `d`-th roots (`∀ c : K, ∃ r : K, r ^ d = c`) with
`(d : K) ≠ 0`, given `1 ≤ d` and at least two distinct weight-`1` variables `i₁ ≠ i₂`, every
`K`-algebra automorphism `α` of `weightedVeroneseSubalgebra K w d` extends to a `K`-algebra
automorphism `β` of `MvPolynomial ι K` that is `ZMod d`-graded up to a unit twist
`r : (ZMod d)ˣ`.

## Main declarations

- `exists_weightedVeronese_algEquiv_extension`: lifts any `K`-algebra automorphism of
  `weightedVeroneseSubalgebra K w d` to a unit-twisted `ZMod d`-graded automorphism of
  `MvPolynomial ι K`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_07823

open MvPolynomial
open scoped nonZeroDivisors

private lemma isUnit_deg_of_hom_pow_eq {K : Type*} [Field K] {ι : Type*}
    (w : ι → ℕ) {d : ℕ} (hd : 1 ≤ d)
    {i₁ : ι} (hw₁ : w i₁ = 1)
    (α : weightedVeroneseSubalgebra K w d ≃ₐ[K] weightedVeroneseSubalgebra K w d)
    (hXi₁_d : X i₁ ^ d ∈ weightedVeroneseSubalgebra K w d)
    {r₁ : ZMod d} {f₁ : MvPolynomial ι K}
    (hf₁_hom : f₁ ∈ weightedModSubmodule K w d r₁)
    (hf₁_pow : f₁ ^ d = (α ⟨X i₁ ^ d, hXi₁_d⟩).1) :
    IsUnit r₁ := by
  classical
  by_cases hd1 : d = 1
  · subst hd1
    exact Subsingleton.elim r₁ 1 ▸ isUnit_one
  · have hne_d : NeZero d := ⟨by omega⟩
    rw [← ZMod.natCast_zmod_val r₁, ZMod.isUnit_iff_coprime]
    let q := Nat.gcd r₁.val d
    have hq_pos : 0 < q := Nat.gcd_pos_of_pos_right r₁.val (by omega)
    have hq_dvd_d : q ∣ d := Nat.gcd_dvd_right r₁.val d
    have hq_dvd_r : q ∣ r₁.val := Nat.gcd_dvd_left r₁.val d
    let m := d / q
    have hmq : m * q = d := Nat.div_mul_cancel hq_dvd_d
    have hmr0 : m • r₁ = 0 := by
      rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val r₁, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      obtain ⟨c_r, hc_r⟩ := hq_dvd_r
      exact ⟨c_r, by calc m * r₁.val = m * (q * c_r) := by rw [hc_r]
        _ = (m * q) * c_r := by ring
        _ = d * c_r := by rw [hmq]⟩
    have hf₁m_mem : f₁ ^ m ∈ weightedVeroneseSubalgebra K w d := by
      rw [mem_weightedVeroneseSubalgebra_iff_mem_weightedModSubmodule_zero,
        mem_weightedHomogeneousSubmodule]
      rw [mem_weightedHomogeneousSubmodule] at hf₁_hom
      simpa only [hmr0] using hf₁_hom.pow m
    have hpow_m : (α.symm ⟨f₁ ^ m, hf₁m_mem⟩).1 ^ q = X i₁ ^ d := by
      have hsub : (⟨f₁ ^ m, hf₁m_mem⟩ : weightedVeroneseSubalgebra K w d) ^ q =
          α ⟨X i₁ ^ d, hXi₁_d⟩ := Subtype.ext (by
        rw [Subalgebra.coe_pow, ← pow_mul, hmq, hf₁_pow])
      have hinv := congrArg α.symm hsub
      rw [map_pow, AlgEquiv.symm_apply_apply] at hinv
      exact congrArg Subtype.val hinv
    obtain ⟨k_m, c_m, _, hc_m_ne, hinv_eq⟩ := dvd_X_pow_iff.mp
      ⟨(α.symm ⟨f₁ ^ m, hf₁m_mem⟩).1 ^ (q - 1), by
        rw [← pow_succ', Nat.sub_add_cancel hq_pos, hpow_m]⟩
    have hkm_q : k_m * q = d := by
      rw [hinv_eq, mul_pow, ← C_pow, ← pow_mul, C_mul_X_pow_eq_monomial,
        X_pow_eq_monomial] at hpow_m
      have hcoeff := congrArg
        (fun g : MvPolynomial ι K ↦ g.coeff (Finsupp.single i₁ (k_m * q))) hpow_m
      rw [coeff_monomial, coeff_monomial] at hcoeff
      simp only [↓reduceIte] at hcoeff
      split_ifs at hcoeff with hsingle
      · have hval := DFunLike.congr_fun hsingle i₁
        simp only [Finsupp.single_eq_same] at hval
        exact hval.symm
      · exact absurd hcoeff (pow_ne_zero q hc_m_ne)
    have hkm_eq_m : k_m = m :=
      Nat.eq_of_mul_eq_mul_right hq_pos (hkm_q.trans hmq.symm)
    have hd_dvd_m : d ∣ m := by
      have hmem_inv : C c_m * X i₁ ^ m ∈ weightedVeroneseSubalgebra K w d := by
        rw [← hkm_eq_m, ← hinv_eq]
        exact (α.symm ⟨f₁ ^ m, hf₁m_mem⟩).2
      rw [mem_weightedVeroneseSubalgebra_iff_mem_weightedModSubmodule_zero,
        mem_weightedHomogeneousSubmodule] at hmem_inv
      have hm_wt : (Finsupp.weight fun j ↦ (w j : ZMod d)) (Finsupp.single i₁ m) =
          (m : ZMod d) := by
        rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), hw₁, nsmul_eq_mul,
          Nat.cast_one, mul_one]
      have hcoeff_ne : (C c_m * X i₁ ^ m).coeff (Finsupp.single i₁ m) ≠ 0 := by
        rw [C_mul_X_pow_eq_monomial, coeff_monomial]
        simp [hc_m_ne]
      have h0 := hmem_inv hcoeff_ne
      rw [hm_wt, ZMod.natCast_eq_zero_iff] at h0
      exact h0
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd_d) hq_pos
    have hm_eq_d : m = d := Nat.le_antisymm (Nat.div_le_self d q) (Nat.le_of_dvd hm_pos hd_dvd_m)
    exact Nat.eq_of_mul_eq_mul_left hm_pos (by rw [hmq, hm_eq_d, mul_one])

private lemma root_of_unity_of_C_mul_associated {K : Type*} [Field K] {ι : Type*}
    {d : ℕ} (hd : d ≠ 0) {v' g : MvPolynomial ι K} (hg_ne : g ≠ 0)
    (hpow : v' ^ d = g ^ d) :
    ∃ lam : K, lam ^ d = 1 ∧ C lam * v' = g := by
  have hvdvd1 : v' ∣ g :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hd).mp ⟨1, by rw [hpow, mul_one]⟩
  have hvdvd2 : g ∣ v' :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hd).mp ⟨1, by rw [hpow, mul_one]⟩
  obtain ⟨lam_u, hlam_eq⟩ := dvd_dvd_iff_associated.mp ⟨hvdvd1, hvdvd2⟩
  have hlam_unit_prop := lam_u.isUnit
  rw [isUnit_iff_eq_C_of_isReduced] at hlam_unit_prop
  obtain ⟨lam, _, hlam_coe⟩ := hlam_unit_prop
  rw [hlam_coe, mul_comm] at hlam_eq
  refine ⟨lam, ?_, hlam_eq⟩
  have h1 : (C lam * v') ^ d = g ^ d := by rw [hlam_eq]
  rw [mul_pow, ← C_pow, hpow] at h1
  have h2 : C (lam ^ d) * g ^ d = C 1 * g ^ d := by rwa [map_one, one_mul]
  exact C_injective (R := K) (σ := ι) (mul_right_cancel₀ (pow_ne_zero d hg_ne) h2)

private lemma algMap_mvPoly_eq_zero {K : Type*} [Field K] {ι : Type*}
    {p : MvPolynomial ι K}
    (h : algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) p = 0) :
    p = 0 :=
  IsFractionRing.injective (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
    (h.trans (map_zero (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)))).symm)

private lemma veronese_X_pow_mem {K : Type*} [Field K] {ι : Type*}
    (w : ι → ℕ) (d : ℕ) (j : ι) (m : ℕ) (hdvd : d ∣ m * w j) :
    (X j ^ m : MvPolynomial ι K) ∈ weightedVeroneseSubalgebra K w d := by
  rw [mem_weightedVeroneseSubalgebra_iff_mem_weightedModSubmodule_zero,
    mem_weightedHomogeneousSubmodule]
  have h := (isWeightedHomogeneous_X K (fun l ↦ (w l : ZMod d)) j).pow m
  have h0 : m • (w j : ZMod d) = 0 := by
    rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact hdvd
  rwa [h0] at h

private def veroneseShift {ι : Type*} (w : ι → ℕ) (d : ℕ) (j : ι) : ℕ :=
  (d - w j % d) % d

private lemma veroneseShift_dvd {ι : Type*} (w : ι → ℕ) {d : ℕ} (hd : 1 ≤ d) (j : ι) :
    d ∣ w j + veroneseShift w d j := by
  dsimp only [veroneseShift]
  by_cases hmod : w j % d = 0
  · have h0 : (d - w j % d) % d = 0 := by rw [hmod, Nat.sub_zero, Nat.mod_self]
    rw [h0, add_zero]
    exact Nat.dvd_of_mod_eq_zero hmod
  · have hlt : w j % d < d := Nat.mod_lt _ (by omega)
    have hsub_lt : d - w j % d < d := by omega
    rw [Nat.mod_eq_of_lt hsub_lt]
    refine ⟨w j / d + 1, ?_⟩
    linarith [Nat.div_add_mod (w j) d, Nat.sub_add_cancel (le_of_lt hlt)]

private lemma veroneseNum_mem {K : Type*} [Field K] {ι : Type*}
    (w : ι → ℕ) {d : ℕ} (hd : 1 ≤ d) {i₁ : ι} (hw₁ : w i₁ = 1) (j : ι) :
    (X j * X i₁ ^ veroneseShift w d j : MvPolynomial ι K) ∈ weightedVeroneseSubalgebra K w d := by
  rw [mem_weightedVeroneseSubalgebra_iff_mem_weightedModSubmodule_zero,
    mem_weightedHomogeneousSubmodule]
  have h1 := isWeightedHomogeneous_X K (fun l ↦ (w l : ZMod d)) j
  have h2 := (isWeightedHomogeneous_X K (fun l ↦ (w l : ZMod d)) i₁).pow (veroneseShift w d j)
  have hmul := h1.mul h2
  have h0 : (w j : ZMod d) + veroneseShift w d j • (w i₁ : ZMod d) = 0 := by
    rw [hw₁, nsmul_eq_mul, Nat.cast_one, mul_one, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact veroneseShift_dvd w hd j
  rwa [h0] at hmul

private noncomputable def veroneseRatio {K : Type*} [Field K] {ι : Type*}
    (w : ι → ℕ) {d : ℕ} (hd : 1 ≤ d) {i₁ : ι} (hw₁ : w i₁ = 1) (j : ι) :
    FractionRing (weightedVeroneseSubalgebra K w d) :=
  algebraMap (weightedVeroneseSubalgebra K w d) (FractionRing (weightedVeroneseSubalgebra K w d))
      ⟨X j * X i₁ ^ veroneseShift w d j, veroneseNum_mem w hd hw₁ j⟩ /
    algebraMap (weightedVeroneseSubalgebra K w d) (FractionRing (weightedVeroneseSubalgebra K w d))
      ⟨X i₁ ^ (w j + veroneseShift w d j),
        veronese_X_pow_mem w d i₁ _ (by simpa [hw₁] using veroneseShift_dvd w hd j)⟩

private lemma ιQ_veroneseRatio {K : Type*} [Field K] {ι : Type*}
    (w : ι → ℕ) {d : ℕ} (hd : 1 ≤ d) {i₁ : ι} (hw₁ : w i₁ = 1)
    (ιQ : FractionRing (weightedVeroneseSubalgebra K w d) →ₐ[K] FractionRing (MvPolynomial ι K))
    (hιQ_algebraMap : ∀ a : weightedVeroneseSubalgebra K w d,
      ιQ (algebraMap _ (FractionRing _) a) =
        algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) a.1)
    (j : ι) :
    ιQ (veroneseRatio w hd hw₁ j) =
      algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (X j) /
        algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (X i₁ ^ w j) := by
  dsimp only [veroneseRatio]
  rw [map_div₀, hιQ_algebraMap, hιQ_algebraMap]
  change algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
      (X j * X i₁ ^ veroneseShift w d j) /
    algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
      (X i₁ ^ (w j + veroneseShift w d j)) =
    algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (X j) /
      algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (X i₁ ^ w j)
  rw [map_mul, pow_add, map_mul, mul_div_mul_right]
  exact fun h ↦ pow_ne_zero (veroneseShift w d j) (X_ne_zero i₁) (algMap_mvPoly_eq_zero h)

private lemma veroneseRatio_pow {K : Type*} [Field K] {ι : Type*}
    (w : ι → ℕ) {d : ℕ} (hd : 1 ≤ d) {i₁ : ι} (hw₁ : w i₁ = 1)
    (ιQ : FractionRing (weightedVeroneseSubalgebra K w d) →ₐ[K] FractionRing (MvPolynomial ι K))
    (hιQ_inj : Function.Injective ιQ)
    (hιQ_algebraMap : ∀ a : weightedVeroneseSubalgebra K w d,
      ιQ (algebraMap _ (FractionRing _) a) =
        algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) a.1)
    (j : ι) :
    veroneseRatio w hd hw₁ j ^ d =
      algebraMap (weightedVeroneseSubalgebra K w d)
          (FractionRing (weightedVeroneseSubalgebra K w d))
        ⟨X j ^ d, veronese_X_pow_mem w d j d (dvd_mul_right d (w j))⟩ /
      algebraMap (weightedVeroneseSubalgebra K w d)
          (FractionRing (weightedVeroneseSubalgebra K w d))
        ⟨X i₁ ^ (w j * d),
          veronese_X_pow_mem w d i₁ (w j * d) (by simp [hw₁, dvd_mul_left])⟩ := by
  apply hιQ_inj
  rw [map_pow, ιQ_veroneseRatio w hd hw₁ ιQ hιQ_algebraMap, map_div₀,
    hιQ_algebraMap, hιQ_algebraMap]
  change (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (X j) /
      algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (X i₁ ^ w j)) ^ d =
    algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (X j ^ d) /
      algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (X i₁ ^ (w j * d))
  rw [div_pow, ← map_pow, ← map_pow, ← pow_mul]

private lemma exists_veronese_ratio_lifts {K : Type*} [Field K] {ι : Type*}
    (w : ι → ℕ) {d : ℕ} (hd : 1 ≤ d)
    (hroot : ∀ c : K, ∃ r : K, r ^ d = c)
    {i₁ i₂ : ι} (hi_ne : i₁ ≠ i₂) (hw₁ : w i₁ = 1) (hw₂ : w i₂ = 1)
    (α : weightedVeroneseSubalgebra K w d ≃ₐ[K] weightedVeroneseSubalgebra K w d)
    (ιQ : FractionRing (weightedVeroneseSubalgebra K w d) →ₐ[K] FractionRing (MvPolynomial ι K))
    (hιQ_inj : Function.Injective ιQ)
    (hιQ_algebraMap : ∀ a : weightedVeroneseSubalgebra K w d,
      ιQ (algebraMap _ (FractionRing _) a) =
        algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) a.1)
    (αQ : FractionRing (weightedVeroneseSubalgebra K w d) ≃ₐ[K]
      FractionRing (weightedVeroneseSubalgebra K w d))
    (hαQ_algebraMap : ∀ a : weightedVeroneseSubalgebra K w d,
      αQ (algebraMap _ (FractionRing _) a) =
        algebraMap _ (FractionRing _) (α a)) :
    ∃ f : ι → MvPolynomial ι K,
      f i₁ ≠ 0 ∧
      IsRelPrime (f i₁) (f i₂) ∧
      (∀ j : ι, f j ^ d = (α ⟨X j ^ d, veronese_X_pow_mem w d j d (dvd_mul_right d (w j))⟩).1) ∧
      (∀ j : ι, ιQ (αQ (veroneseRatio w hd hw₁ j)) =
        algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (f j) /
          algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (f i₁ ^ w j)) := by
  classical
  -- Step 1: reduced fraction for `αQ (veroneseRatio i₂)`.
  obtain ⟨g₂, g₁_nz, hrel₁₂, hmk₁₂⟩ :=
    IsFractionRing.exists_reduced_fraction (A := MvPolynomial ι K)
      (ιQ (αQ (veroneseRatio w hd hw₁ i₂)))
  have hg₁_ne : (g₁_nz : MvPolynomial ι K) ≠ 0 := nonZeroDivisors.ne_zero g₁_nz.2
  rw [IsFractionRing.mk'_eq_div] at hmk₁₂
  let a₁_elt : weightedVeroneseSubalgebra K w d :=
    ⟨X i₁ ^ d, veronese_X_pow_mem w d i₁ d (by simp [hw₁])⟩
  let a₂_elt : weightedVeroneseSubalgebra K w d :=
    ⟨X i₂ ^ d, veronese_X_pow_mem w d i₂ d (dvd_mul_right d (w i₂))⟩
  have hcross₁₂ : (α a₁_elt).1 * g₂ ^ d = (α a₂_elt).1 * (g₁_nz : MvPolynomial ι K) ^ d := by
    have hpow_eq : ιQ (αQ (veroneseRatio w hd hw₁ i₂)) ^ d =
        (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) g₂ /
          algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) g₁_nz) ^ d := by
      rw [hmk₁₂]
    rw [← map_pow, ← map_pow, veroneseRatio_pow w hd hw₁ ιQ hιQ_inj hιQ_algebraMap i₂,
      div_pow, ← map_pow, ← map_pow] at hpow_eq
    have hwi₂_mul : w i₂ * d = d := by rw [hw₂, one_mul]
    have hden_eq : (⟨X i₁ ^ (w i₂ * d),
        veronese_X_pow_mem w d i₁ (w i₂ * d) (by simp [hw₁, dvd_mul_left])⟩ :
        weightedVeroneseSubalgebra K w d) = a₁_elt := Subtype.ext (by simp [a₁_elt, hwi₂_mul])
    rw [hden_eq, map_div₀, hαQ_algebraMap, hαQ_algebraMap, map_div₀,
      hιQ_algebraMap, hιQ_algebraMap] at hpow_eq
    change algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (α a₂_elt).1 /
        algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (α a₁_elt).1 =
      algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (g₂ ^ d) /
        algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
          ((g₁_nz : MvPolynomial ι K) ^ d) at hpow_eq
    have ha₁_ne : algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
        (α a₁_elt).1 ≠ 0 := by
      intro h0
      have hsub : α a₁_elt = 0 := Subtype.ext (algMap_mvPoly_eq_zero h0)
      exact pow_ne_zero d (X_ne_zero i₁)
        (congrArg Subtype.val (α.injective (hsub.trans (map_zero α).symm)))
    have hg₁d_ne : algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
        ((g₁_nz : MvPolynomial ι K) ^ d) ≠ 0 := by
      intro h0
      exact pow_ne_zero d hg₁_ne (algMap_mvPoly_eq_zero h0)
    rw [div_eq_div_iff ha₁_ne hg₁d_ne, ← map_mul, ← map_mul] at hpow_eq
    exact (mul_comm _ _).trans (IsFractionRing.injective (MvPolynomial ι K)
      (FractionRing (MvPolynomial ι K)) hpow_eq).symm
  have hg₂_ne : g₂ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega), mul_zero, eq_comm, mul_eq_zero,
      pow_eq_zero_iff (by omega)] at hcross₁₂
    rcases hcross₁₂ with ha₂0 | hg₁0
    · have hsub : α a₂_elt = 0 := Subtype.ext ha₂0
      exact pow_ne_zero d (X_ne_zero i₂)
        (congrArg Subtype.val (α.injective (hsub.trans (map_zero α).symm)))
    · exact hg₁_ne hg₁0
  have ha₁_val_ne : (α a₁_elt).1 ≠ 0 := by
    intro h0
    have hsub : α a₁_elt = 0 := Subtype.ext h0
    exact pow_ne_zero d (X_ne_zero i₁)
      (congrArg Subtype.val (α.injective (hsub.trans (map_zero α).symm)))
  have hg₁d_mem : (g₁_nz : MvPolynomial ι K) ^ d ∈ weightedVeroneseSubalgebra K w d :=
    pow_mem_weightedVeroneseSubalgebra_of_relPrime_veronese_ratio w hd
      ha₁_val_ne hg₁_ne hrel₁₂.symm (α a₁_elt).2 (α a₂_elt).2 hcross₁₂
  have hg₂d_mem : g₂ ^ d ∈ weightedVeroneseSubalgebra K w d :=
    pow_mem_weightedVeroneseSubalgebra_of_relPrime_veronese_ratio w hd
      (by
        intro h0
        have hsub : α a₂_elt = 0 := Subtype.ext h0
        exact pow_ne_zero d (X_ne_zero i₂)
          (congrArg Subtype.val (α.injective (hsub.trans (map_zero α).symm))))
      hg₂_ne hrel₁₂ (α a₂_elt).2 (α a₁_elt).2 hcross₁₂.symm
  have hrel_pow₁₂ : IsRelPrime ((g₁_nz : MvPolynomial ι K) ^ d) (g₂ ^ d) := hrel₁₂.symm.pow
  obtain ⟨v, hv_eq₁⟩ : (g₁_nz : MvPolynomial ι K) ^ d ∣ (α a₁_elt).1 :=
    hrel_pow₁₂.dvd_of_dvd_mul_right ⟨(α a₂_elt).1, by rw [hcross₁₂, mul_comm]⟩
  have hv_eq₂ : (α a₂_elt).1 = v * g₂ ^ d := by
    have h1 : (g₁_nz : MvPolynomial ι K) ^ d * (α a₂_elt).1 =
        ((g₁_nz : MvPolynomial ι K) ^ d * v) * g₂ ^ d := by
      rw [mul_comm, ← hcross₁₂, hv_eq₁]
    exact mul_left_cancel₀ (pow_ne_zero d hg₁_ne) (h1.trans (by ring))
  have hv_mem : v ∈ weightedVeroneseSubalgebra K w d :=
    mem_weightedVeroneseSubalgebra_of_mul_mem_left w d (pow_ne_zero d hg₁_ne) hg₁d_mem
      (by rw [mul_comm, ← hv_eq₁]; exact (α a₁_elt).2)
  have hvinv_dvd₁ : (α.symm ⟨v, hv_mem⟩).1 ∣ X i₁ ^ d := by
    refine ⟨(α.symm ⟨(g₁_nz : MvPolynomial ι K) ^ d, hg₁d_mem⟩).1, ?_⟩
    have hsub : α.symm (α a₁_elt) =
        α.symm ⟨v, hv_mem⟩ * α.symm ⟨(g₁_nz : MvPolynomial ι K) ^ d, hg₁d_mem⟩ := by
      rw [← map_mul]
      exact congrArg α.symm (Subtype.ext (by simp only [Subalgebra.coe_mul, hv_eq₁, mul_comm]))
    rw [AlgEquiv.symm_apply_apply] at hsub
    exact congrArg Subtype.val hsub
  have hvinv_dvd₂ : (α.symm ⟨v, hv_mem⟩).1 ∣ X i₂ ^ d := by
    refine ⟨(α.symm ⟨g₂ ^ d, hg₂d_mem⟩).1, ?_⟩
    have hsub : α.symm (α a₂_elt) = α.symm ⟨v, hv_mem⟩ * α.symm ⟨g₂ ^ d, hg₂d_mem⟩ := by
      rw [← map_mul]
      exact congrArg α.symm (Subtype.ext (by simp only [Subalgebra.coe_mul, hv_eq₂]))
    rw [AlgEquiv.symm_apply_apply] at hsub
    exact congrArg Subtype.val hsub
  obtain ⟨c, hc0, hvinv_eq⟩ := eq_C_of_dvd_X_pow_of_ne hi_ne hvinv_dvd₁ hvinv_dvd₂
  have hv_eqC : v = C c := by
    have hsub : (⟨v, hv_mem⟩ : weightedVeroneseSubalgebra K w d) =
        α (algebraMap K (weightedVeroneseSubalgebra K w d) c) := by
      have h1 : α.symm ⟨v, hv_mem⟩ = algebraMap K (weightedVeroneseSubalgebra K w d) c :=
        Subtype.ext hvinv_eq
      rw [← h1, AlgEquiv.apply_symm_apply]
    rw [AlgEquiv.commutes] at hsub
    exact congrArg Subtype.val hsub
  obtain ⟨μ, hμd⟩ := hroot c
  have hμ0 : μ ≠ 0 := by intro h0; rw [h0, zero_pow (by omega)] at hμd; exact hc0 hμd.symm
  let f₁ : MvPolynomial ι K := C μ * (g₁_nz : MvPolynomial ι K)
  have hf₁_ne : f₁ ≠ 0 := mul_ne_zero (C_ne_zero.mpr hμ0) hg₁_ne
  have hf₁_pow : f₁ ^ d = (α a₁_elt).1 := by
    dsimp only [f₁]; rw [mul_pow, ← C_pow, hμd, ← hv_eqC, hv_eq₁, mul_comm]
  -- Step 2: construct `fj` for every `j : ι`.
  have hex_f : ∀ j : ι, ∃ fj : MvPolynomial ι K,
      fj ^ d = (α ⟨X j ^ d, veronese_X_pow_mem w d j d (dvd_mul_right d (w j))⟩).1 ∧
      ιQ (αQ (veroneseRatio w hd hw₁ j)) =
        algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) fj /
          algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (f₁ ^ w j) := by
    intro j
    by_cases hji₁ : j = i₁
    · subst hji₁
      refine ⟨f₁, hf₁_pow, ?_⟩
      rw [hw₁, pow_one, div_self (fun h ↦ hf₁_ne (algMap_mvPoly_eq_zero h))]
      have hratio_j : veroneseRatio w hd hw₁ j = 1 := hιQ_inj (by
        rw [map_one, ιQ_veroneseRatio w hd hw₁ ιQ hιQ_algebraMap, hw₁, pow_one,
          div_self (fun h ↦ X_ne_zero j (algMap_mvPoly_eq_zero h))])
      rw [hratio_j, map_one, map_one]
    · obtain ⟨u_num, u_den_nz, hrel_j, hmk_j⟩ :=
        IsFractionRing.exists_reduced_fraction (A := MvPolynomial ι K)
          (ιQ (αQ (veroneseRatio w hd hw₁ j)))
      have hu_den_ne : (u_den_nz : MvPolynomial ι K) ≠ 0 := nonZeroDivisors.ne_zero u_den_nz.2
      rw [IsFractionRing.mk'_eq_div] at hmk_j
      let aj_elt : weightedVeroneseSubalgebra K w d :=
        ⟨X j ^ d, veronese_X_pow_mem w d j d (dvd_mul_right d (w j))⟩
      let bi₁_elt : weightedVeroneseSubalgebra K w d :=
        ⟨X i₁ ^ (w j * d),
          veronese_X_pow_mem w d i₁ (w j * d) (by simp [hw₁, dvd_mul_left])⟩
      have hcross_j : (α bi₁_elt).1 * u_num ^ d =
          (α aj_elt).1 * (u_den_nz : MvPolynomial ι K) ^ d := by
        have hpow_eq : ιQ (αQ (veroneseRatio w hd hw₁ j)) ^ d =
            (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) u_num /
              algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) u_den_nz) ^ d := by
          rw [hmk_j]
        rw [← map_pow, ← map_pow, veroneseRatio_pow w hd hw₁ ιQ hιQ_inj hιQ_algebraMap j,
          div_pow, ← map_pow, ← map_pow, map_div₀,
          hαQ_algebraMap, hαQ_algebraMap, map_div₀, hιQ_algebraMap, hιQ_algebraMap] at hpow_eq
        change algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (α aj_elt).1 /
            algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (α bi₁_elt).1 =
          algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (u_num ^ d) /
            algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
              ((u_den_nz : MvPolynomial ι K) ^ d) at hpow_eq
        have hbi₁_ne : algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
            (α bi₁_elt).1 ≠ 0 := by
          intro h0
          have hsub : α bi₁_elt = 0 := Subtype.ext (algMap_mvPoly_eq_zero h0)
          exact pow_ne_zero (w j * d) (X_ne_zero i₁)
            (congrArg Subtype.val (α.injective (hsub.trans (map_zero α).symm)))
        have hudend_ne : algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
            ((u_den_nz : MvPolynomial ι K) ^ d) ≠ 0 := by
          intro h0
          exact pow_ne_zero d hu_den_ne (algMap_mvPoly_eq_zero h0)
        rw [div_eq_div_iff hbi₁_ne hudend_ne, ← map_mul, ← map_mul] at hpow_eq
        exact (mul_comm _ _).trans (IsFractionRing.injective (MvPolynomial ι K)
          (FractionRing (MvPolynomial ι K)) hpow_eq).symm
      have hu_num_ne : u_num ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by omega), mul_zero, eq_comm, mul_eq_zero,
          pow_eq_zero_iff (by omega)] at hcross_j
        rcases hcross_j with haj0 | hud0
        · have hsub : α aj_elt = 0 := Subtype.ext haj0
          exact pow_ne_zero d (X_ne_zero j)
            (congrArg Subtype.val (α.injective (hsub.trans (map_zero α).symm)))
        · exact hu_den_ne hud0
      have hbi₁_val_ne : (α bi₁_elt).1 ≠ 0 := by
        intro h0
        have hsub : α bi₁_elt = 0 := Subtype.ext h0
        exact pow_ne_zero (w j * d) (X_ne_zero i₁)
          (congrArg Subtype.val (α.injective (hsub.trans (map_zero α).symm)))
      have haj_val_ne : (α aj_elt).1 ≠ 0 := by
        intro h0
        have hsub : α aj_elt = 0 := Subtype.ext h0
        exact pow_ne_zero d (X_ne_zero j)
          (congrArg Subtype.val (α.injective (hsub.trans (map_zero α).symm)))
      have huden_d_mem : (u_den_nz : MvPolynomial ι K) ^ d ∈ weightedVeroneseSubalgebra K w d :=
        pow_mem_weightedVeroneseSubalgebra_of_relPrime_veronese_ratio w hd
          hbi₁_val_ne hu_den_ne hrel_j.symm (α bi₁_elt).2 (α aj_elt).2 hcross_j
      have hunum_d_mem : u_num ^ d ∈ weightedVeroneseSubalgebra K w d :=
        pow_mem_weightedVeroneseSubalgebra_of_relPrime_veronese_ratio w hd
          haj_val_ne hu_num_ne hrel_j (α aj_elt).2 (α bi₁_elt).2 hcross_j.symm
      obtain ⟨vj, hvj_eq₁⟩ : (u_den_nz : MvPolynomial ι K) ^ d ∣ (α bi₁_elt).1 :=
        hrel_j.symm.pow.dvd_of_dvd_mul_right ⟨(α aj_elt).1, by rw [hcross_j, mul_comm]⟩
      have hvj_eq₂ : (α aj_elt).1 = vj * u_num ^ d := by
        have h1 : (u_den_nz : MvPolynomial ι K) ^ d * (α aj_elt).1 =
            ((u_den_nz : MvPolynomial ι K) ^ d * vj) * u_num ^ d := by
          rw [mul_comm, ← hcross_j, hvj_eq₁]
        exact mul_left_cancel₀ (pow_ne_zero d hu_den_ne) (h1.trans (by ring))
      have hvj_mem : vj ∈ weightedVeroneseSubalgebra K w d :=
        mem_weightedVeroneseSubalgebra_of_mul_mem_left w d (pow_ne_zero d hu_den_ne) huden_d_mem
          (by rw [mul_comm, ← hvj_eq₁]; exact (α bi₁_elt).2)
      have hvjinv_dvd₁ : (α.symm ⟨vj, hvj_mem⟩).1 ∣ X i₁ ^ (w j * d) := by
        refine ⟨(α.symm ⟨(u_den_nz : MvPolynomial ι K) ^ d, huden_d_mem⟩).1, ?_⟩
        have hsub : α.symm (α bi₁_elt) =
            α.symm ⟨vj, hvj_mem⟩ * α.symm ⟨(u_den_nz : MvPolynomial ι K) ^ d, huden_d_mem⟩ := by
          rw [← map_mul]
          exact congrArg α.symm (Subtype.ext (by simp only [Subalgebra.coe_mul, hvj_eq₁, mul_comm]))
        rw [AlgEquiv.symm_apply_apply] at hsub
        exact congrArg Subtype.val hsub
      have hvjinv_dvd₂ : (α.symm ⟨vj, hvj_mem⟩).1 ∣ X j ^ d := by
        refine ⟨(α.symm ⟨u_num ^ d, hunum_d_mem⟩).1, ?_⟩
        have hsub : α.symm (α aj_elt) = α.symm ⟨vj, hvj_mem⟩ * α.symm ⟨u_num ^ d, hunum_d_mem⟩ := by
          rw [← map_mul]
          exact congrArg α.symm (Subtype.ext (by simp only [Subalgebra.coe_mul, hvj_eq₂]))
        rw [AlgEquiv.symm_apply_apply] at hsub
        exact congrArg Subtype.val hsub
      obtain ⟨cj, hcj0, hvjinv_eq⟩ :=
        eq_C_of_dvd_X_pow_of_ne (Ne.symm hji₁) hvjinv_dvd₁ hvjinv_dvd₂
      have hvj_eqC : vj = C cj := by
        have hsub : (⟨vj, hvj_mem⟩ : weightedVeroneseSubalgebra K w d) =
            α (algebraMap K (weightedVeroneseSubalgebra K w d) cj) := by
          have h1 : α.symm ⟨vj, hvj_mem⟩ = algebraMap K (weightedVeroneseSubalgebra K w d) cj :=
            Subtype.ext hvjinv_eq
          rw [← h1, AlgEquiv.apply_symm_apply]
        rw [AlgEquiv.commutes] at hsub
        exact congrArg Subtype.val hsub
      obtain ⟨μj, hμjd⟩ := hroot cj
      have hμj0 : μj ≠ 0 := by intro h0; rw [h0, zero_pow (by omega)] at hμjd; exact hcj0 hμjd.symm
      have hu'_pow : (C μj * u_num) ^ d = (α aj_elt).1 := by
        rw [mul_pow, ← C_pow, hμjd, ← hvj_eqC, hvj_eq₂]
      have hv'_pow : (C μj * (u_den_nz : MvPolynomial ι K)) ^ d = (f₁ ^ w j) ^ d := by
        have hbi₁_eq : bi₁_elt = a₁_elt ^ w j := Subtype.ext (by
          change X i₁ ^ (w j * d) = (X i₁ ^ d) ^ w j
          rw [← pow_mul, mul_comm])
        calc (C μj * (u_den_nz : MvPolynomial ι K)) ^ d = (α bi₁_elt).1 := by
              rw [mul_pow, ← C_pow, hμjd, ← hvj_eqC, hvj_eq₁, mul_comm]
          _ = (α (a₁_elt ^ w j)).1 := by rw [hbi₁_eq]
          _ = (α a₁_elt).1 ^ w j := by rw [map_pow]; rfl
          _ = (f₁ ^ d) ^ w j := by rw [hf₁_pow]
          _ = (f₁ ^ w j) ^ d := by rw [← pow_mul, ← pow_mul, mul_comm]
      obtain ⟨lam, hlam_pow, hlam_eq⟩ :=
        root_of_unity_of_C_mul_associated (by omega : d ≠ 0) (pow_ne_zero (w j) hf₁_ne) hv'_pow
      refine ⟨C lam * (C μj * u_num), ?_, ?_⟩
      · rw [mul_pow, ← C_pow, hlam_pow, map_one, one_mul, hu'_pow]
      · have hratio_uv : ιQ (αQ (veroneseRatio w hd hw₁ j)) =
            algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (C μj * u_num) /
              algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
                (C μj * (u_den_nz : MvPolynomial ι K)) := by
          rw [← hmk_j, map_mul, map_mul, mul_div_mul_left]
          exact fun h ↦ C_ne_zero.mpr hμj0 (algMap_mvPoly_eq_zero h)
        have hden_v' : algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
            (C μj * (u_den_nz : MvPolynomial ι K)) ≠ 0 := by
          intro h
          have hv'0 := algMap_mvPoly_eq_zero h
          have h0 : f₁ ^ w j = 0 := by rw [← hlam_eq, hv'0, mul_zero]
          exact pow_ne_zero (w j) hf₁_ne h0
        have hden_ne1 : algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
            (f₁ ^ w j) ≠ 0 := by
          intro h
          exact pow_ne_zero (w j) hf₁_ne (algMap_mvPoly_eq_zero h)
        rw [hratio_uv, div_eq_div_iff hden_v' hden_ne1, ← map_mul, ← map_mul]
        congr 1
        calc (C μj * u_num) * f₁ ^ w j =
              (C μj * u_num) * (C lam * (C μj * (u_den_nz : MvPolynomial ι K))) := by
              rw [hlam_eq]
          _ = (C lam * (C μj * u_num)) * (C μj * (u_den_nz : MvPolynomial ι K)) := by ring
  choose f hf_pow hf_ratio using hex_f
  have hfi₁ : f i₁ = f₁ := by
    have hr := hf_ratio i₁
    have hratio1 : veroneseRatio w hd hw₁ i₁ = 1 := hιQ_inj (by
      rw [ιQ_veroneseRatio w hd hw₁ ιQ hιQ_algebraMap i₁, map_one, hw₁, pow_one,
        div_self (fun h ↦ X_ne_zero i₁ (algMap_mvPoly_eq_zero h))])
    have h1 : ιQ (αQ 1) = 1 := by rw [map_one, map_one]
    rw [hratio1, h1, hw₁, pow_one, eq_comm,
      div_eq_iff (fun h ↦ hf₁_ne (algMap_mvPoly_eq_zero h)), one_mul] at hr
    exact IsFractionRing.injective (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) hr
  have hfi₂_eq : f i₂ = C μ * g₂ := by
    have hr2 := hmk₁₂.trans (hf_ratio i₂)
    rw [hw₂, pow_one] at hr2
    have hf₁_alg_ne : algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) f₁ ≠ 0 :=
      fun h ↦ hf₁_ne (algMap_mvPoly_eq_zero h)
    have hg₁_alg_ne : algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) g₁_nz ≠ 0 :=
      fun h ↦ hg₁_ne (algMap_mvPoly_eq_zero h)
    rw [div_eq_div_iff hg₁_alg_ne hf₁_alg_ne, ← map_mul, ← map_mul] at hr2
    have hmul_eq :=
      IsFractionRing.injective (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) hr2
    have hmul_eq' : (f i₂) * (g₁_nz : MvPolynomial ι K) =
        (C μ * g₂) * (g₁_nz : MvPolynomial ι K) := by
      calc f i₂ * (g₁_nz : MvPolynomial ι K) = g₂ * f₁ := hmul_eq.symm
        _ = (C μ * g₂) * (g₁_nz : MvPolynomial ι K) := by dsimp only [f₁]; ring
    exact mul_right_cancel₀ hg₁_ne hmul_eq'
  have hrel_f₁₂ : IsRelPrime (f i₁) (f i₂) := by
    rw [hfi₁, hfi₂_eq]
    intro q hq₁ hq₂
    have hq₁' : q ∣ (g₁_nz : MvPolynomial ι K) := by
      obtain ⟨a, ha⟩ := hq₁
      refine ⟨C μ⁻¹ * a, ?_⟩
      calc (g₁_nz : MvPolynomial ι K) = C (μ⁻¹ * μ) * (g₁_nz : MvPolynomial ι K) := by
            rw [inv_mul_cancel₀ hμ0, map_one, one_mul]
        _ = C μ⁻¹ * (C μ * (g₁_nz : MvPolynomial ι K)) := by rw [map_mul, mul_assoc]
        _ = q * (C μ⁻¹ * a) := by
          change C μ * (g₁_nz : MvPolynomial ι K) = q * a at ha
          rw [ha]; ring
    have hq₂' : q ∣ g₂ := by
      obtain ⟨b, hb⟩ := hq₂
      refine ⟨C μ⁻¹ * b, ?_⟩
      calc g₂ = C (μ⁻¹ * μ) * g₂ := by rw [inv_mul_cancel₀ hμ0, map_one, one_mul]
        _ = C μ⁻¹ * (C μ * g₂) := by rw [map_mul, mul_assoc]
        _ = q * (C μ⁻¹ * b) := by rw [hb]; ring
    exact hrel₁₂ hq₂' hq₁'
  refine ⟨f, ?_, hrel_f₁₂, hf_pow, ?_⟩
  · rwa [hfi₁]
  · intro j; rw [hfi₁]; exact hf_ratio j

private lemma aeval_restrict_weightedVeronese {K : Type*} [Field K] {ι : Type*}
    (w : ι → ℕ) {d : ℕ} (hd : 1 ≤ d) {i₁ : ι} (hw₁ : w i₁ = 1)
    (α : weightedVeroneseSubalgebra K w d ≃ₐ[K] weightedVeroneseSubalgebra K w d)
    (ιQ : FractionRing (weightedVeroneseSubalgebra K w d) →ₐ[K] FractionRing (MvPolynomial ι K))
    (hιQ_inj : Function.Injective ιQ)
    (hιQ_algebraMap : ∀ a : weightedVeroneseSubalgebra K w d,
      ιQ (algebraMap _ (FractionRing _) a) =
        algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) a.1)
    (αQ : FractionRing (weightedVeroneseSubalgebra K w d) ≃ₐ[K]
      FractionRing (weightedVeroneseSubalgebra K w d))
    (hαQ_algebraMap : ∀ a : weightedVeroneseSubalgebra K w d,
      αQ (algebraMap _ (FractionRing _) a) =
        algebraMap _ (FractionRing _) (α a))
    (f : ι → MvPolynomial ι K)
    (hfi₁_ne : f i₁ ≠ 0)
    (hfi₁_pow : f i₁ ^ d = (α ⟨X i₁ ^ d, veronese_X_pow_mem w d i₁ d (by simp [hw₁])⟩).1)
    (hf_ratio : ∀ j : ι, ιQ (αQ (veroneseRatio w hd hw₁ j)) =
      algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (f j) /
        algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (f i₁ ^ w j)) :
    ∀ a : weightedVeroneseSubalgebra K w d, aeval f a.1 = (α a).1 := by
  classical
  let a₁_elt : weightedVeroneseSubalgebra K w d :=
    ⟨X i₁ ^ d, veronese_X_pow_mem w d i₁ d (by simp [hw₁])⟩
  have hβ_restrict_frac : ∀ a : weightedVeroneseSubalgebra K w d,
      algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (aeval f a.1) =
        ιQ (αQ (algebraMap _ (FractionRing _) a)) := by
    intro a
    rcases a with ⟨p, hp⟩
    rw [mem_weightedVeroneseSubalgebra_iff_mem_weightedModSubmodule_zero,
      mem_weightedHomogeneousSubmodule] at hp
    induction hp using IsWeightedHomogeneous.induction_on with
    | zero =>
      have h0 : (⟨0, hp⟩ : weightedVeroneseSubalgebra K w d) = 0 := rfl
      rw [h0, Subalgebra.coe_zero, map_zero, map_zero, map_zero, map_zero, map_zero]
    | add p q hp' hq' ihp ihq =>
      have hp_mem : p ∈ weightedVeroneseSubalgebra K w d := by
        rw [mem_weightedVeroneseSubalgebra_iff_mem_weightedModSubmodule_zero,
          mem_weightedHomogeneousSubmodule]
        exact hp'
      have hq_mem : q ∈ weightedVeroneseSubalgebra K w d := by
        rw [mem_weightedVeroneseSubalgebra_iff_mem_weightedModSubmodule_zero,
          mem_weightedHomogeneousSubmodule]
        exact hq'
      have hsub_add : (⟨p + q, hp⟩ : weightedVeroneseSubalgebra K w d) =
          ⟨p, hp_mem⟩ + ⟨q, hq_mem⟩ := rfl
      rw [hsub_add, Subalgebra.coe_add, map_add, map_add, map_add, map_add, map_add,
        ihp hp_mem, ihq hq_mem]
    | monomial m c hm =>
      have hdvd : d ∣ Finsupp.weight w m := by
        rw [← ZMod.natCast_eq_zero_iff]
        simpa [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum] using hm
      obtain ⟨k, hk⟩ := hdvd
      have hmon_mem : monomial m c ∈ weightedVeroneseSubalgebra K w d := by
        rw [mem_weightedVeroneseSubalgebra_iff_mem_weightedModSubmodule_zero,
          mem_weightedHomogeneousSubmodule]
        exact isWeightedHomogeneous_monomial _ _ _ hm
      have hmon_decomp :
          algebraMap (weightedVeroneseSubalgebra K w d)
              (FractionRing (weightedVeroneseSubalgebra K w d)) ⟨monomial m c, hmon_mem⟩ =
          algebraMap K (FractionRing (weightedVeroneseSubalgebra K w d)) c *
            (algebraMap (weightedVeroneseSubalgebra K w d)
              (FractionRing (weightedVeroneseSubalgebra K w d)) a₁_elt) ^ k *
            ∏ j ∈ m.support, veroneseRatio w hd hw₁ j ^ m j := by
        apply hιQ_inj
        rw [hιQ_algebraMap, map_mul, map_mul, AlgHom.commutes, map_pow, hιQ_algebraMap, map_prod]
        change algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (monomial m c) =
          algebraMap K (FractionRing (MvPolynomial ι K)) c *
            (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (X i₁ ^ d)) ^ k *
            ∏ j ∈ m.support, ιQ (veroneseRatio w hd hw₁ j ^ m j)
        simp only [map_pow, ιQ_veroneseRatio w hd hw₁ ιQ hιQ_algebraMap, div_pow]
        simp only [← map_pow]
        have hprod_alg : ∀ g : ι → MvPolynomial ι K,
            ∏ x ∈ m.support, algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (g x) =
              algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
                (∏ x ∈ m.support, g x) :=
          fun g ↦ (map_prod (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)))
            g m.support).symm
        rw [Finset.prod_div_distrib,
          hprod_alg (fun x ↦ (X x : MvPolynomial ι K) ^ m x),
          hprod_alg (fun x ↦ ((X i₁ : MvPolynomial ι K) ^ w x) ^ m x)]
        have hden_prod : ∏ j ∈ m.support, ((X i₁ : MvPolynomial ι K) ^ w j) ^ m j =
            X i₁ ^ (d * k) := by
          simp only [← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum]
          congr 1
          rw [← hk, Finsupp.weight_apply, Finsupp.sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_eq_mul, mul_comm]
        rw [hden_prod, ← pow_mul, mul_assoc,
          mul_div_cancel₀ _ (fun h ↦ pow_ne_zero (d * k) (X_ne_zero i₁) (algMap_mvPoly_eq_zero h))]
        rw [monomial_eq, map_mul, Finsupp.prod, ← algebraMap_eq,
          ← IsScalarTower.algebraMap_apply K (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))]
      rw [hmon_decomp, map_mul, map_mul, map_mul, map_mul, AlgEquiv.commutes αQ,
        AlgHom.commutes ιQ, map_pow, map_pow, hαQ_algebraMap, hιQ_algebraMap, map_prod, map_prod]
      simp only [map_pow, hf_ratio, div_pow]
      simp only [← map_pow]
      have hprod_alg' : ∀ g : ι → MvPolynomial ι K,
          ∏ x ∈ m.support, algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (g x) =
            algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
              (∏ x ∈ m.support, g x) :=
        fun g ↦ (map_prod (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)))
          g m.support).symm
      rw [← hfi₁_pow, Finset.prod_div_distrib,
        hprod_alg' (fun x ↦ f x ^ m x), hprod_alg' (fun x ↦ (f i₁ ^ w x) ^ m x), ← pow_mul]
      have hden_f : ∏ j ∈ m.support, (f i₁ ^ w j) ^ m j = f i₁ ^ (d * k) := by
        simp only [← pow_mul]
        rw [Finset.prod_pow_eq_pow_sum]
        congr 1
        rw [← hk, Finsupp.weight_apply, Finsupp.sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_eq_mul, mul_comm]
      rw [hden_f, mul_assoc, mul_div_cancel₀ _ (fun h ↦ pow_ne_zero (d * k) hfi₁_ne
        (algMap_mvPoly_eq_zero h))]
      rw [monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod, map_mul,
        ← IsScalarTower.algebraMap_apply K (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))]
      simp only [map_pow, aeval_X]
  intro a
  have hfrac := hβ_restrict_frac a
  rw [hαQ_algebraMap, hιQ_algebraMap] at hfrac
  exact IsFractionRing.injective (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) hfrac

/-- **Lifting automorphisms from weighted Veronese subalgebras** (Theorem 1 polynomial core,
`arXiv:2307.07823v1` Section 4): over a field `K` closed under taking `d`-th roots, given `1 ≤ d`
and two distinct weight-`1` variables `i₁ ≠ i₂`, every `K`-algebra automorphism `α` of
`weightedVeroneseSubalgebra K w d` extends to a `K`-algebra automorphism `β` of `MvPolynomial ι K`
that is `ZMod d`-graded up to a unit twist `r : (ZMod d)ˣ`. -/
theorem exists_weightedVeronese_algEquiv_extension {K : Type*} [Field K] {ι : Type*}
    (w : ι → ℕ) {d : ℕ} (hd : 1 ≤ d)
    (hroot : ∀ c : K, ∃ r : K, r ^ d = c)
    {i₁ i₂ : ι} (hi_ne : i₁ ≠ i₂) (hw₁ : w i₁ = 1) (hw₂ : w i₂ = 1)
    (α : weightedVeroneseSubalgebra K w d ≃ₐ[K] weightedVeroneseSubalgebra K w d) :
    ∃ (β : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K) (r : (ZMod d)ˣ),
      (∀ (s : ZMod d) (p : MvPolynomial ι K),
        p ∈ weightedModSubmodule K w d s → β p ∈ weightedModSubmodule K w d (r.1 * s)) ∧
      ∀ f : weightedVeroneseSubalgebra K w d, (β f.1 : MvPolynomial ι K) = (α f).1 := by
  classical
  let P := MvPolynomial ι K
  let P₀ := weightedVeroneseSubalgebra K w d
  let g_emb : P₀ →ₐ[K] FractionRing P :=
    (IsScalarTower.toAlgHom K P (FractionRing P)).comp P₀.val
  have hg_emb : Function.Injective g_emb :=
    (IsFractionRing.injective P (FractionRing P)).comp Subtype.val_injective
  obtain ⟨ιQ, hιQ_eq⟩ : ∃ f : FractionRing P₀ →ₐ[K] FractionRing P,
      f = IsFractionRing.liftAlgHom hg_emb := ⟨_, rfl⟩
  have hιQ_inj : Function.Injective ιQ := by rw [hιQ_eq]; exact RingHom.injective _
  obtain ⟨αQ, hαQ_eq⟩ : ∃ f : FractionRing P₀ ≃ₐ[K] FractionRing P₀,
      f = IsFractionRing.algEquivOfAlgEquiv α := ⟨_, rfl⟩
  have hιQ_algebraMap : ∀ a : P₀, ιQ (algebraMap P₀ (FractionRing P₀) a) =
      algebraMap P (FractionRing P) a.1 := fun a ↦ by
    rw [hιQ_eq, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; rfl
  have hαQ_algebraMap : ∀ a : P₀, αQ (algebraMap P₀ (FractionRing P₀) a) =
      algebraMap P₀ (FractionRing P₀) (α a) := fun a ↦ by
    rw [hαQ_eq, IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  obtain ⟨f, hf₁_ne, hrel_f₁₂, hf_pow, hf_ratio⟩ :=
    exists_veronese_ratio_lifts w hd hroot hi_ne hw₁ hw₂ α ιQ hιQ_inj
      hιQ_algebraMap αQ hαQ_algebraMap
  let f₁ : P := f i₁
  have hfi₁ : f i₁ = f₁ := rfl
  have hXi₁_pow_mem : ∀ m : ℕ, d ∣ m → X i₁ ^ m ∈ P₀ := fun m hm ↦
    veronese_X_pow_mem w d i₁ m (by simpa [hw₁] using hm)
  let β_hom : P →ₐ[K] P := aeval f
  have hβ_restrict : ∀ a : P₀, β_hom a.1 = (α a).1 :=
    aeval_restrict_weightedVeronese w hd hw₁ α ιQ hιQ_inj hιQ_algebraMap αQ hαQ_algebraMap
      f hf₁_ne (hf_pow i₁) hf_ratio
  let t₂ := veroneseShift w d i₂
  have hg₁_mem : f₁ ^ (w i₂ + t₂) ∈ P₀ := by
    have hX := hXi₁_pow_mem (w i₂ + t₂) (veroneseShift_dvd w hd i₂)
    have h1 := hβ_restrict ⟨X i₁ ^ (w i₂ + t₂), hX⟩
    have h2 : β_hom (X i₁ ^ (w i₂ + t₂)) = f₁ ^ (w i₂ + t₂) := by
      dsimp only [β_hom]; rw [map_pow, aeval_X, hfi₁]
    rw [← h2, h1]
    exact (α ⟨X i₁ ^ (w i₂ + t₂), hX⟩).2
  have hg₂_mem : f i₂ * f₁ ^ t₂ ∈ P₀ := by
    have h1 := hβ_restrict ⟨X i₂ * X i₁ ^ t₂, veroneseNum_mem w hd hw₁ i₂⟩
    have h2 : β_hom (X i₂ * X i₁ ^ t₂) = f i₂ * f₁ ^ t₂ := by
      dsimp only [β_hom]; rw [map_mul, map_pow, aeval_X, aeval_X, hfi₁]
    rw [← h2, h1]
    exact (α ⟨X i₂ * X i₁ ^ t₂, veroneseNum_mem w hd hw₁ i₂⟩).2
  obtain ⟨r₁, hf₁_hom⟩ := isWeightedHomogeneous_of_relPrime_veronese_mul w d
    hf₁_ne (pow_ne_zero (w i₂ + t₂) hf₁_ne) hrel_f₁₂ hg₁_mem hg₂_mem
    (by dsimp only [f₁]; rw [hw₂]; ring)
  have hr₁_unit_prop : IsUnit r₁ :=
    isUnit_deg_of_hom_pow_eq w hd hw₁ α (hXi₁_pow_mem d dvd_rfl) hf₁_hom (hf_pow i₁)
  obtain ⟨r₁_u, hr₁_u⟩ := hr₁_unit_prop
  have hfj_hom : ∀ j : ι, f j ∈ weightedModSubmodule K w d (r₁_u.1 * (w j : ZMod d)) := by
    intro j
    have hprod_mem : f j * f₁ ^ veroneseShift w d j ∈ P₀ := by
      have h1 := hβ_restrict ⟨X j * X i₁ ^ veroneseShift w d j, veroneseNum_mem w hd hw₁ j⟩
      have h2 : β_hom (X j * X i₁ ^ veroneseShift w d j) = f j * f₁ ^ veroneseShift w d j := by
        dsimp only [β_hom]
        rw [map_mul, map_pow, aeval_X, aeval_X, hfi₁]
      rw [← h2, h1]
      exact (α ⟨X j * X i₁ ^ veroneseShift w d j, veroneseNum_mem w hd hw₁ j⟩).2
    rw [mem_weightedVeroneseSubalgebra_iff_mem_weightedModSubmodule_zero] at hprod_mem
    let wm : ι → ZMod d := fun l ↦ (w l : ZMod d)
    have hfin : (fun s ↦ weightedHomogeneousComponent wm s (f j)).HasFiniteSupport :=
      weightedHomogeneousComponent_finsupp (f j)
    have hnotmem : ∀ s, s ∉ hfin.toFinset → weightedHomogeneousComponent wm s (f j) = 0 :=
      fun s hs ↦ by contrapose! hs; exact hfin.mem_toFinset.mpr hs
    have hsum : ∑ s ∈ hfin.toFinset, weightedHomogeneousComponent wm s (f j) = f j := by
      rw [← finsum_eq_sum _ hfin]; exact sum_weightedHomogeneousComponent wm (f j)
    have hf₁t_hom : f₁ ^ veroneseShift w d j ∈
        weightedModSubmodule K w d ((veroneseShift w d j : ZMod d) * r₁_u.1) := by
      rw [mem_weightedHomogeneousSubmodule] at hf₁_hom ⊢
      simpa only [hr₁_u, nsmul_eq_mul] using hf₁_hom.pow (veroneseShift w d j)
    have hzero : ∀ s ∈ hfin.toFinset, s ≠ r₁_u.1 * (w j : ZMod d) →
        weightedHomogeneousComponent wm s (f j) = 0 := by
      intro s _ hsne
      have hdeg_ne : s + (veroneseShift w d j : ZMod d) * r₁_u.1 ≠ 0 := by
        intro h0
        apply hsne
        have hwt_sum : (w j : ZMod d) + (veroneseShift w d j : ZMod d) = 0 := by
          rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
          exact veroneseShift_dvd w hd j
        calc s = (s + (veroneseShift w d j : ZMod d) * r₁_u.1) -
              r₁_u.1 * ((w j : ZMod d) + (veroneseShift w d j : ZMod d)) +
              r₁_u.1 * (w j : ZMod d) := by ring
          _ = 0 - r₁_u.1 * 0 + r₁_u.1 * (w j : ZMod d) := by rw [h0, hwt_sum]
          _ = r₁_u.1 * (w j : ZMod d) := by ring
      have hcomp : weightedHomogeneousComponent wm (s + (veroneseShift w d j : ZMod d) * r₁_u.1)
          (f j * f₁ ^ veroneseShift w d j) = 0 :=
        IsWeightedHomogeneous.weightedHomogeneousComponent_ne _ hprod_mem hdeg_ne
      rw [← hsum, Finset.sum_mul, map_sum, Finset.sum_eq_single s] at hcomp
      · have hmem : weightedHomogeneousComponent wm s (f j) * f₁ ^ veroneseShift w d j ∈
            weightedModSubmodule K w d (s + (veroneseShift w d j : ZMod d) * r₁_u.1) := by
          rw [mem_weightedHomogeneousSubmodule]
          exact (weightedHomogeneousComponent_mem wm (f j) s).mul hf₁t_hom
        rw [hmem.weightedHomogeneousComponent_same] at hcomp
        exact mul_right_cancel₀ (pow_ne_zero (veroneseShift w d j) hf₁_ne)
          (hcomp.trans (zero_mul _).symm)
      · intro s' _ hs's
        have hmem : weightedHomogeneousComponent wm s' (f j) * f₁ ^ veroneseShift w d j ∈
            weightedModSubmodule K w d (s' + (veroneseShift w d j : ZMod d) * r₁_u.1) := by
          rw [mem_weightedHomogeneousSubmodule]
          exact (weightedHomogeneousComponent_mem wm (f j) s').mul hf₁t_hom
        exact hmem.weightedHomogeneousComponent_ne _ (fun h ↦ hs's (add_right_cancel h).symm)
      · intro hs_not; rw [hnotmem s hs_not, zero_mul, map_zero]
    have hfj_eq : f j = weightedHomogeneousComponent wm (r₁_u.1 * (w j : ZMod d)) (f j) :=
      hsum.symm.trans (Finset.sum_eq_single _ (fun s hs hsne ↦ hzero s hs hsne) (hnotmem _))
    change f j ∈ weightedModSubmodule K w d (r₁_u.1 * (w j : ZMod d))
    rw [hfj_eq]
    exact weightedHomogeneousComponent_mem wm (f j) _
  have hβ_graded : ∀ (s : ZMod d) (p : P),
      p ∈ weightedModSubmodule K w d s → β_hom p ∈ weightedModSubmodule K w d (r₁_u.1 * s) :=
    (algHom_maps_weightedModSubmodule_iff w d r₁_u.1 β_hom).mpr fun j ↦ by
      dsimp only [β_hom]
      rw [aeval_X]
      exact hfj_hom j
  -- Step 5: `β_hom` is injective and surjective, hence `β : P ≃ₐ[K] P`.
  have hβ_inj : Function.Injective β_hom := by
    rw [injective_iff_map_eq_zero]
    intro h hβ0
    let wm : ι → ZMod d := fun l ↦ (w l : ZMod d)
    have hfin : (fun s ↦ weightedHomogeneousComponent wm s h).HasFiniteSupport :=
      weightedHomogeneousComponent_finsupp h
    have hnotmem : ∀ s, s ∉ hfin.toFinset → weightedHomogeneousComponent wm s h = 0 :=
      fun s hs ↦ by contrapose! hs; exact hfin.mem_toFinset.mpr hs
    have hsum : ∑ s ∈ hfin.toFinset, weightedHomogeneousComponent wm s h = h := by
      rw [← finsum_eq_sum _ hfin]; exact sum_weightedHomogeneousComponent wm h
    rw [← hsum]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    let hs := weightedHomogeneousComponent wm s h
    have hβs0 : β_hom hs = 0 := by
      have hcomp := congrArg (weightedHomogeneousComponent wm (r₁_u.1 * s)) hβ0
      rw [map_zero, ← hsum, map_sum, map_sum, Finset.sum_eq_single s] at hcomp
      · have hmem := hβ_graded s hs (weightedHomogeneousComponent_mem wm h s)
        rwa [hmem.weightedHomogeneousComponent_same] at hcomp
      · intro s' _ hs's
        have hmem := hβ_graded s' (weightedHomogeneousComponent wm s' h)
          (weightedHomogeneousComponent_mem wm h s')
        refine hmem.weightedHomogeneousComponent_ne _ fun heq ↦ hs's ?_
        calc s' = (r₁_u⁻¹.1 * r₁_u.1) * s' := by rw [Units.inv_mul, one_mul]
          _ = r₁_u⁻¹.1 * (r₁_u.1 * s') := by ring
          _ = r₁_u⁻¹.1 * (r₁_u.1 * s) := by rw [heq]
          _ = (r₁_u⁻¹.1 * r₁_u.1) * s := by ring
          _ = s := by rw [Units.inv_mul, one_mul]
      · intro hs_not; rw [hnotmem s hs_not, map_zero, map_zero]
    have hsd_mem : hs ^ d ∈ P₀ := by
      rw [mem_weightedVeroneseSubalgebra_iff_mem_weightedModSubmodule_zero,
        mem_weightedHomogeneousSubmodule]
      simpa only [nsmul_eq_mul, ZMod.natCast_self, zero_mul] using
        (weightedHomogeneousComponent_mem wm h s).pow d
    have hα_sd : (α ⟨hs ^ d, hsd_mem⟩).1 = 0 := by
      rw [← hβ_restrict ⟨hs ^ d, hsd_mem⟩, map_pow, hβs0, zero_pow (by omega)]
    have hsd0 : hs ^ d = 0 :=
      congrArg Subtype.val (α.injective ((Subtype.ext hα_sd).trans (map_zero α).symm))
    exact (pow_eq_zero_iff (by omega : d ≠ 0)).mp hsd0
  have hβ_surj : Function.Surjective β_hom := by
    intro g
    have hne_d : NeZero d := ⟨by omega⟩
    let wm : ι → ZMod d := fun l ↦ (w l : ZMod d)
    have hfin : (fun s ↦ weightedHomogeneousComponent wm s g).HasFiniteSupport :=
      weightedHomogeneousComponent_finsupp g
    have hsum : ∑ s ∈ hfin.toFinset, weightedHomogeneousComponent wm s g = g := by
      rw [← finsum_eq_sum _ hfin]; exact sum_weightedHomogeneousComponent wm g
    suffices hcomp_surj : ∀ s : ZMod d, ∃ hs : P, β_hom hs = weightedHomogeneousComponent wm s g by
      choose pre hpre using hcomp_surj
      refine ⟨∑ s ∈ hfin.toFinset, pre s, ?_⟩
      rw [map_sum]
      exact (Finset.sum_congr rfl fun s _ ↦ hpre s).trans hsum
    intro s
    let gs := weightedHomogeneousComponent wm s g
    let k := (r₁_u⁻¹ * s).val
    have hk_lt : k < d := ZMod.val_lt _
    have hk_eq : (k : ZMod d) * r₁_u.1 = s := by
      dsimp only [k]
      rw [ZMod.natCast_zmod_val]
      calc (r₁_u⁻¹ * s) * r₁_u.1 = (r₁_u⁻¹.1 * r₁_u.1) * s := by ring
        _ = s := by rw [Units.inv_mul, one_mul]
    have hprod_mem : gs * f₁ ^ (d - k) ∈ P₀ := by
      rw [mem_weightedVeroneseSubalgebra_iff_mem_weightedModSubmodule_zero,
        mem_weightedHomogeneousSubmodule]
      have h1 : IsWeightedHomogeneous wm gs s := weightedHomogeneousComponent_mem wm g s
      have h2 : IsWeightedHomogeneous wm (f₁ ^ (d - k)) ((d - k : ℕ) • r₁_u.1) := by
        rw [mem_weightedHomogeneousSubmodule] at hf₁_hom
        simpa only [hr₁_u] using hf₁_hom.pow (d - k)
      have hmul := h1.mul h2
      have hdeg0 : s + (d - k : ℕ) • r₁_u.1 = 0 := by
        rw [← hk_eq, nsmul_eq_mul, ← add_mul, ← Nat.cast_add,
          Nat.add_sub_of_le (Nat.le_of_lt hk_lt), ZMod.natCast_self, zero_mul]
      rwa [hdeg0] at hmul
    have hgsd_mem : gs ^ d ∈ P₀ := by
      rw [mem_weightedVeroneseSubalgebra_iff_mem_weightedModSubmodule_zero,
        mem_weightedHomogeneousSubmodule]
      simpa only [nsmul_eq_mul, ZMod.natCast_self, zero_mul] using
        (weightedHomogeneousComponent_mem wm g s).pow d
    let a_s := α.symm ⟨gs * f₁ ^ (d - k), hprod_mem⟩
    let b_s := α.symm ⟨gs ^ d, hgsd_mem⟩
    have ha_s_eq : β_hom a_s.1 = gs * f₁ ^ (d - k) := by
      rw [hβ_restrict a_s]; exact congrArg Subtype.val (α.apply_symm_apply _)
    have hb_s_eq : β_hom b_s.1 = gs ^ d := by
      rw [hβ_restrict b_s]; exact congrArg Subtype.val (α.apply_symm_apply _)
    have hβi₁ : β_hom (X i₁) = f₁ := (aeval_X f i₁).trans hfi₁
    have hpow_agree : β_hom (a_s.1 ^ d) = β_hom (b_s.1 * (X i₁ ^ (d - k)) ^ d) := by
      rw [map_pow, ha_s_eq, map_mul, hb_s_eq, map_pow, map_pow, hβi₁, mul_pow, ← pow_mul]
    have hdvd_pow : (X i₁ ^ (d - k)) ^ d ∣ a_s.1 ^ d :=
      ⟨b_s.1, by rw [mul_comm]; exact hβ_inj hpow_agree⟩
    obtain ⟨hs, hhs⟩ :=
      (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by omega : d ≠ 0)).mp hdvd_pow
    refine ⟨hs, ?_⟩
    refine mul_left_cancel₀ (pow_ne_zero (d - k) hf₁_ne) ?_
    calc f₁ ^ (d - k) * β_hom hs = β_hom (X i₁ ^ (d - k) * hs) := by
          rw [map_mul, map_pow, hβi₁]
      _ = β_hom a_s.1 := by rw [← hhs]
      _ = gs * f₁ ^ (d - k) := ha_s_eq
      _ = f₁ ^ (d - k) * gs := mul_comm _ _
  exact ⟨AlgEquiv.ofBijective β_hom ⟨hβ_inj, hβ_surj⟩, r₁_u, hβ_graded, hβ_restrict⟩

end Papers.arxiv_2307_07823
