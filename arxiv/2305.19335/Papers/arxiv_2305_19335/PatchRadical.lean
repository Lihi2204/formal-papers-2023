/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Cummings, Sergio Da Silva, Megumi
   Harada, Jenna Rajchgot, "Gröbner geometry for regular nilpotent Hessenberg Schubert cells",
   arXiv:2305.19335, https://arxiv.org/abs/2305.19335, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107648. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19335.GroebnerBasis

import PaperLib.RingTheory.CohenMacaulay.Unmixed.Macaulay
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.RingTheory.CohenMacaulay.Flat
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Primality and Radicality of Hessenberg Opposite-Borel Patch Ideals

Formalization of Section 2.2 Proposition 2.8 (`[ADGH, Proposition 3.7]`) of
Cummings--Da Silva--Harada--Rajchgot (`arXiv:2305.19335`): for any field $K$, any indecomposable
Hessenberg function $h$, and any permutation $w \in \mathfrak{S}_n$, `hessPatchIdeal K w h` is
prime (hence radical), and over algebraically closed $K$ equals the vanishing ideal of its zero
locus. Main results: `cell_dim_lt_revPerm_dim`, `map_patchTransitionAlgEquiv_hessPatchIdeal`,
`patchTransitionDelta_revPerm_notMem_hessPatchIdeal`, `hessPatchIdeal_ne_top`,
`isPrime_hessPatchIdeal`, `isRadical_hessPatchIdeal`, and `vanishingIdeal_zeroLocus_hessPatchIdeal`.

## Source correspondence and errata

Corresponds to `main.tex` (`arXiv:2305.19335`, Section 2.2,
Proposition 2.8 / `[ADGH, Proposition 3.7]`, together with `mem_zeroLocus_hessPatchIdeal_iff`).
Source discrepancies: none.
-/

@[expose] public section

open AlgebraicGeometry Matrix Module Module.CompleteFlag

namespace Papers.arxiv_2305_19335

/-! ### 1. Tymoczko cell-dimension strict bound for `u ≠ Fin.revPerm` -/

section CellDimBound

private lemma le_of_strictMono {m : ℕ} {g : Fin m → ℕ} (hg : StrictMono g) (i : Fin m) :
    i.val ≤ g i := by
  suffices h : ∀ k (hk : k < m), k ≤ g ⟨k, hk⟩ from h i.val i.isLt
  intro k; induction k with
  | zero => exact fun _ ↦ Nat.zero_le _
  | succ k ih =>
    intro hk; have := ih (Nat.lt_of_succ_lt hk)
    have := hg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k) :
      (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin m) < ⟨k + 1, hk⟩); omega

private lemma eq_one_of_strictMono_perm {m : ℕ} {g : Equiv.Perm (Fin m)} (hg : StrictMono g) :
    g = 1 := by
  have heq := (Finset.sum_eq_sum_iff_of_le fun i _ ↦
    le_of_strictMono (fun _ _ hab ↦ Fin.lt_def.mp (hg hab)) i).mp (Equiv.sum_comp g Fin.val).symm
  ext i; exact (heq i (Finset.mem_univ i)).symm

private lemma card_cellIdx_sub_cellIdealHeight_eq {n : ℕ} {h : Fin n → Fin n}
    (hh : Matrix.IsHessenbergFunction h) {u : Equiv.Perm (Fin n)} (hu : IsHessPerm h u) :
    (TauCeti.permCoxeterSystem n).length u - cellIdealHeight u h = (Finset.univ.filter
      fun p : Fin n × Fin n ↦ p.2 < p.1 ∧ p.1 ≤ h p.2 ∧ u p.1 < u p.2).card := by
  classical
  let AllInv := Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1 ∧ u p.1 < u p.2
  have hlen : (TauCeti.permCoxeterSystem n).length u = AllInv.card := by
    rw [← card_cellIdx u, ← Fintype.card_coe AllInv]
    refine Fintype.card_congr ⟨fun q ↦ ⟨(u.symm q.1.1, q.1.2), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, q.2.2, by simpa using q.2.1⟩⟩,
      fun p ↦ ⟨(u p.1.1, p.1.2), by
        have hp := (Finset.mem_filter.mp p.2).2; exact ⟨hp.2, by simpa using hp.1⟩⟩,
      fun _ ↦ Subtype.ext (Prod.ext (by simp) rfl), fun _ ↦ Subtype.ext (Prod.ext (by simp) rfl)⟩
  have hup : (AllInv.filter fun p ↦ ¬ p.1 ≤ h p.2).card = cellIdealHeight u h := by
    rw [cellIdealHeight_def, ← Fintype.card_coe _]
    refine Fintype.card_congr ⟨fun p ↦ ⟨p.1, not_le.mp (Finset.mem_filter.mp p.2).2, by
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).2
        by_contra hnot
        have := vPerm_apply_add_w_val u p.1.1; have := vPerm_apply_add_w_val u p.1.2
        have := Fin.lt_def.mp h1.2; have := (vPerm u p.1.1).isLt
        have hk : p.1.1 = u.symm ⟨(u p.1.2).val - 1, by omega⟩ :=
          u.injective (Fin.ext (by simp only [Equiv.apply_symm_apply]; omega))
        exact not_le_of_gt (not_le.mp (Finset.mem_filter.mp p.2).2) (hk ▸ hu p.1.2 (by omega))⟩,
      fun q ↦ ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_lt (hh.le_apply q.1.2) q.2.1, by
        have := vPerm_apply_add_w_val u q.1.1; have := vPerm_apply_add_w_val u q.1.2
        exact Fin.lt_def.mpr (by omega)⟩, not_le.mpr q.2.1⟩⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  have hsub : AllInv.filter (fun p ↦ p.1 ≤ h p.2) = Finset.univ.filter
      fun p : Fin n × Fin n ↦ p.2 < p.1 ∧ p.1 ≤ h p.2 ∧ u p.1 < u p.2 := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, AllInv]; tauto
  have hsplit := AllInv.card_filter_add_card_filter_not (fun p ↦ p.1 ≤ h p.2)
  rw [hsub, hup, ← hlen] at hsplit; omega

private lemma exists_lt_succ_of_ne_revPerm {n : ℕ} {u : Equiv.Perm (Fin n)}
    (hne : u ≠ Fin.revPerm) : ∃ (l : Fin n) (hl : l.val + 1 < n), u l < u ⟨l.val + 1, hl⟩ := by
  by_contra hnot; push Not at hnot
  cases n with
  | zero => exact hne (Subsingleton.elim _ _)
  | succ m =>
    have hanti : StrictAnti u := Fin.strictAnti_iff_succ_lt.mpr fun i ↦
      lt_of_le_of_ne (hnot i.castSucc i.succ.isLt) fun heq ↦ by
        have := congrArg Fin.val (u.injective heq); simp at this
    have hg1 : u * Fin.revPerm = 1 :=
      eq_one_of_strictMono_perm fun a b hab ↦ hanti (Fin.rev_lt_rev.mpr hab)
    exact hne (by rw [← mul_one u, show (1 : Equiv.Perm (Fin (m + 1))) = Fin.revPerm * Fin.revPerm
      from by ext; simp, ← mul_assoc, hg1, one_mul])

/-- For an indecomposable Hessenberg function `h` and any Hessenberg permutation `u ≠ Fin.revPerm`,
the Tymoczko cell dimension `ℓ(u) - Λ_{u, h}` is strictly less than
`Fintype.card (PatchIdx (Fin.revPerm (n := n))) - lambdaSize h`. -/
theorem cell_dim_lt_revPerm_dim {n : ℕ} {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h)
    {u : Equiv.Perm (Fin n)} (hu : IsHessPerm h u) (hne : u ≠ Fin.revPerm) :
    (TauCeti.permCoxeterSystem n).length u - cellIdealHeight u h <
      Fintype.card (PatchIdx (Fin.revPerm (n := n))) - lambdaSize h := by
  classical
  rw [card_cellIdx_sub_cellIdealHeight_eq hh.isHessenbergFunction hu, card_patchIdx]
  let SAll := Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1
  let LowerAll := Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1 ∧ p.1 ≤ h p.2
  have hcard_all : SAll.card = n.choose 2 := by
    rw [← Fintype.card_coe SAll, Fintype.card_congr (β := PatchIdx (1 : Equiv.Perm (Fin n)))
      ⟨fun p ↦ ⟨p.1, by simpa [Equiv.Perm.one_def] using (Finset.mem_filter.mp p.2).2⟩,
       fun p ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
         simpa [Equiv.Perm.one_def] using p.2⟩⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩,
      card_patchIdx]
  have hcard_upper : (SAll.filter fun p ↦ ¬ p.1 ≤ h p.2).card = lambdaSize h := by
    rw [lambdaSize_eq_card, ← Fintype.card_coe _]
    exact Fintype.card_congr ⟨fun p ↦ ⟨p.1, not_le.mp (Finset.mem_filter.mp p.2).2⟩,
      fun p ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_lt (hh.le_apply p.1.2) p.2⟩, not_le.mpr p.2⟩⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  have hlow : SAll.filter (fun p ↦ p.1 ≤ h p.2) = LowerAll := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, SAll, LowerAll]
  have hsplit := SAll.card_filter_add_card_filter_not (fun p ↦ p.1 ≤ h p.2)
  rw [hlow, hcard_upper, hcard_all] at hsplit
  rw [show n.choose 2 - lambdaSize h = LowerAll.card by omega]
  obtain ⟨l, hl, hlt⟩ := exists_lt_succ_of_ne_revPerm hne
  let S := Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1 ∧ p.1 ≤ h p.2 ∧ u p.1 < u p.2
  suffices hss : S ⊂ LowerAll from Finset.card_lt_card hss
  rw [Finset.ssubset_iff_subset_ne]; refine ⟨fun p hp ↦ ?_, fun heq ↦ ?_⟩
  · have hp' := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.1, hp'.2.1⟩
  · have hx0 : (⟨l.val + 1, hl⟩, l) ∈ LowerAll := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.lt_def.mpr (Nat.lt_succ_self l.val),
        Fin.le_def.mpr (hh.succ_le_apply_val hl)⟩
    exact lt_asymm hlt (Finset.mem_filter.mp (heq.symm ▸ hx0 : (⟨l.val + 1, hl⟩, l) ∈ S)).2.2.2

end CellDimBound

/-! ### 2. Chart transitions and non-vanishing on the `w₀`-patch -/

section TransitionAndNonvanishing

private lemma coe_gl_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ}
    (g : GL (Fin n) A) : (GeneralLinearGroup.map f g).val = g.val.map f := by
  ext i j; exact GeneralLinearGroup.map_apply f i j g

private lemma map_conj_regNilpotent {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {n : ℕ} (g : GL (Fin n) A) (k l : Fin n) : f ((g⁻¹.val * regNilpotent n A * g.val) k l) =
      ((GeneralLinearGroup.map f g)⁻¹.val * regNilpotent n B * (GeneralLinearGroup.map f g).val)
        k l := by
  have hmat : (g⁻¹.val * regNilpotent n A * g.val).map f =
      (GeneralLinearGroup.map f g)⁻¹.val * regNilpotent n B * (GeneralLinearGroup.map f g).val := by
    rw [Matrix.map_mul, Matrix.map_mul, regNilpotent_map, ← coe_gl_map, ← coe_gl_map, map_inv]
  simpa [Matrix.map_apply] using congrArg (fun M : Matrix (Fin n) (Fin n) B ↦ M k l) hmat

/-- For any monotone `h` and permutations `v, w`, the universal overlap isomorphism
`patchTransitionAlgEquiv R v w` maps the localized ideal `(hessPatchIdeal R w h).map ι_{w, v}`
onto `(hessPatchIdeal R v h).map ι_{v, w}`. -/
theorem map_patchTransitionAlgEquiv_hessPatchIdeal (R : Type*) [CommRing R] {n : ℕ}
    {h : Fin n → Fin n} (hh : Monotone h) (v w : Equiv.Perm (Fin n)) :
    ((hessPatchIdeal R w h).map (algebraMap (MvPolynomial (PatchIdx w) R)
          (Localization.Away (patchTransitionDelta R w v)))).map
        (patchTransitionAlgEquiv R v w).toRingHom =
      (hessPatchIdeal R v h).map (algebraMap (MvPolynomial (PatchIdx v) R)
        (Localization.Away (patchTransitionDelta R v w))) := by
  have hle (a b : Equiv.Perm (Fin n)) :
      ((hessPatchIdeal R b h).map (algebraMap (MvPolynomial (PatchIdx b) R)
          (Localization.Away (patchTransitionDelta R b a)))).map
        (patchTransitionAlgEquiv R a b).toRingHom ≤
      (hessPatchIdeal R a h).map (algebraMap (MvPolynomial (PatchIdx a) R)
        (Localization.Away (patchTransitionDelta R a b))) := by
    let A_ab := Localization.Away (patchTransitionDelta R a b)
    let ι_ab := algebraMap (MvPolynomial (PatchIdx a) R) A_ab
    let f : MvPolynomial (PatchIdx b) R →+* A_ab :=
      (patchTransitionAlgEquiv R a b).toRingHom.comp (algebraMap _ _)
    rw [Ideal.map_map, hessPatchIdeal_def, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨k, l, hkl, rfl⟩, rfl⟩
    let Ga : GL (Fin n) A_ab := GeneralLinearGroup.map ι_ab (patchGenGL R a)
    let B : GL (Fin n) A_ab := patchTransitionBorel R a b
    have hGb : GeneralLinearGroup.map f (patchGenGL R b) = Ga * B⁻¹ := by
      rw [patchGenGL_def, map_patchGL, show f ∘ MvPolynomial.X = patchTransitionCoord R a b from
        funext (patchTransitionAlgEquiv_algebraMap_X R a b)]
      exact eq_mul_inv_of_mul_eq (patchGL_patchTransitionCoord_mul_borel R a b)
    have hB := TauCeti.UpperTriangularGroup.mem_iff.mp
      (patchTransitionBorel_mem_upperTriangular R a b)
    have hBinv := TauCeti.UpperTriangularGroup.mem_iff.mp
      ((TauCeti.upperTriangularGroup (Fin n) A_ab).inv_mem
        (patchTransitionBorel_mem_upperTriangular R a b))
    have hconj : (GeneralLinearGroup.map f (patchGenGL R b))⁻¹.val * regNilpotent n A_ab *
        (GeneralLinearGroup.map f (patchGenGL R b)).val =
        B.val * (Ga⁻¹.val * regNilpotent n A_ab * Ga.val) * (B⁻¹).val := by
      rw [hGb, _root_.mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]
      simp only [Matrix.mul_assoc]
    change f (patchPoly R b k l) ∈ (hessPatchIdeal R a h).map ι_ab
    rw [patchPoly_def, map_conj_regNilpotent, hconj, Matrix.mul_apply]
    refine Ideal.sum_mem _ fun q _ ↦ ?_; rw [Matrix.mul_apply, Finset.sum_mul]
    refine Ideal.sum_mem _ fun r _ ↦ ?_
    by_cases hrk : r < k
    · rw [hB hrk, zero_mul, zero_mul]; exact Ideal.zero_mem _
    · by_cases hlq : l < q
      · rw [hBinv hlq, mul_zero]; exact Ideal.zero_mem _
      · have hqr := lt_of_le_of_lt (hh (not_lt.mp hlq)) (lt_of_lt_of_le hkl (not_lt.mp hrk))
        rw [← map_conj_regNilpotent ι_ab (patchGenGL R a) r q, ← patchPoly_def]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
          (Ideal.mem_map_of_mem _ (patchPoly_mem_hessPatchIdeal R a hqr)))
  refine le_antisymm (hle v w) ?_
  have hback := Ideal.map_mono (f := (patchTransitionAlgEquiv R v w).toRingHom) (hle w v)
  rwa [Ideal.map_map, show (patchTransitionAlgEquiv R v w).toRingHom.comp
      (patchTransitionAlgEquiv R w v).toRingHom = RingHom.id _ from RingHom.ext fun z ↦ by
    change (patchTransitionAlgEquiv R v w) (patchTransitionAlgEquiv R w v z) = z
    rw [← patchTransitionAlgEquiv_symm]; exact (patchTransitionAlgEquiv R w v).symm_apply_apply z,
    Ideal.map_id] at hback

private noncomputable def hankelCoord (K : Type*) [Field K] (n : ℕ)
    (p : PatchIdx (Fin.revPerm (n := n))) : Polynomial K :=
  Polynomial.X ^ ((n - 1 - (p.1.1.val + p.1.2.val)) ^ 2)

private lemma coe_hankelGL_apply (K : Type*) [Field K] {n : ℕ} (i j : Fin n) :
    (patchGL (Fin.revPerm (n := n)) (hankelCoord K n)).val i j =
      if i.val + j.val < n then Polynomial.X ^ ((n - 1 - (i.val + j.val)) ^ 2) else 0 := by
  have hi := i.isLt; have hj := j.isLt
  rcases lt_trichotomy j ((Fin.revPerm (n := n)).symm i) with hlt | rfl | hgt
  · have := Fin.lt_def.mp hlt; simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev] at this
    rw [coe_patchGL_apply_of_lt _ _ hlt, ite_eq_left (by omega)]; rfl
  · have hlt : i.val + ((Fin.revPerm (n := n)).symm i).val < n := by
      simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]; omega
    have hsum : i.val + ((Fin.revPerm (n := n)).symm i).val = n - 1 := by
      simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]; omega
    rw [ite_eq_left hlt, hsum, Nat.sub_self, zero_pow two_ne_zero, pow_zero]
    have heq := coe_patchGL_apply_eq (Fin.revPerm (n := n)) (hankelCoord K n)
      ((Fin.revPerm (n := n)).symm i)
    simpa only [Equiv.apply_symm_apply] using heq
  · have := Fin.lt_def.mp hgt; simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev] at this
    rw [coe_patchGL_apply_of_gt _ _ hgt, ite_eq_right (by omega)]

private lemma regNilpotent_mul_hankelGL_eq (K : Type*) [Field K] {n : ℕ} :
    regNilpotent n (Polynomial K) * (patchGL (Fin.revPerm (n := n)) (hankelCoord K n)).val =
      (patchGL (Fin.revPerm (n := n)) (hankelCoord K n)).val *
        (regNilpotent n (Polynomial K))ᵀ := by
  apply Matrix.ext; intro i j; rw [regNilpotent_mul_apply, Matrix.mul_apply]
  have hrhs : (∑ k : Fin n, (patchGL (Fin.revPerm (n := n)) (hankelCoord K n)).val i k *
        (regNilpotent n (Polynomial K))ᵀ k j) = if hj : j.val + 1 < n then
          (patchGL (Fin.revPerm (n := n)) (hankelCoord K n)).val i ⟨j.val + 1, hj⟩ else 0 := by
    split_ifs with hj
    · rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩ (fun k _ hne ↦ by
          simp only [Matrix.transpose_apply, regNilpotent_apply]
          rw [ite_eq_right (fun heq ↦ hne (Fin.ext heq.symm)), mul_zero]) (by simp)]
      simp [Matrix.transpose_apply, regNilpotent_apply]
    · exact Finset.sum_eq_zero fun k _ ↦ by
        have := k.isLt; simp only [Matrix.transpose_apply, regNilpotent_apply]
        rw [ite_eq_right (by omega), mul_zero]
  rw [hrhs]; have hi := i.isLt; have hj := j.isLt
  split_ifs with h1 h2 h2 <;> simp only [coe_hankelGL_apply]
  · simp [show (⟨i.val + 1, h1⟩ : Fin n).val + j.val = i.val + (⟨j.val + 1, h2⟩ : Fin n).val
      by dsimp; omega]
  · exact ite_eq_right (by omega)
  · exact (ite_eq_right (by omega)).symm

private lemma rearrangement_strict_lt {m : ℕ} {c : Fin m → ℤ} (hc : StrictMono c)
    {σ : Equiv.Perm (Fin m)} (hne : σ ≠ 1) :
    ∑ a : Fin m, c a * (σ a).val < ∑ a : Fin m, c a * a.val := by
  let g : Fin m → ℤ := fun a ↦ a.val
  have hmono : Monovary c g := fun i j hij ↦ (hc (Fin.lt_def.mpr (Int.ofNat_lt.mp hij))).le
  rw [hmono.sum_mul_comp_perm_lt_sum_mul_iff]; intro hmv
  refine hne (eq_one_of_strictMono_perm fun i j hij ↦ by_contra fun hle ↦ ?_)
  have hlt : σ j < σ i := lt_of_le_of_ne (not_lt.mp hle) (σ.injective.ne hij.ne')
  exact (hc hij).not_ge (hmv (show g (σ j) < g (σ i) from Int.ofNat_lt.mpr (Fin.lt_def.mp hlt)))

private lemma strictAnti_add_lt {m n : ℕ} {s : Fin m → Fin n} (hs : StrictAnti s)
    (a : Fin m) : (s a).val + a.val < n := by
  have ha := le_of_strictMono (g := fun b : Fin m ↦ n - 1 - (s b).val) (fun b₁ b₂ hb ↦ by
    have := Fin.lt_def.mp (hs hb); have := (s b₁).isLt; have := (s b₂).isLt; dsimp only; omega) a
  have := (s a).isLt; omega

/-- For any field `K`, indecomposable `h`, and permutation `w`, the chart-transition polynomial
`patchTransitionDelta K Fin.revPerm w` does not belong to `hessPatchIdeal K Fin.revPerm h`. -/
theorem patchTransitionDelta_revPerm_notMem_hessPatchIdeal (K : Type*) [Field K] {n : ℕ}
    {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h) (w : Equiv.Perm (Fin n)) :
    patchTransitionDelta K Fin.revPerm w ∉ hessPatchIdeal K Fin.revPerm h := by
  let φ : MvPolynomial (PatchIdx (Fin.revPerm (n := n))) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval (hankelCoord K n)
  let H : GL (Fin n) (Polynomial K) := patchGL (Fin.revPerm (n := n)) (hankelCoord K n)
  have hle : hessPatchIdeal K Fin.revPerm h ≤ RingHom.ker φ.toRingHom := by
    rw [hessPatchIdeal_def, Ideal.span_le]; rintro _ ⟨k, l, hkl, rfl⟩
    change φ (patchPoly K Fin.revPerm k l) = 0; rw [aeval_patchPoly]
    have hconj : H⁻¹.val * regNilpotent n (Polynomial K) * H.val =
        (regNilpotent n (Polynomial K))ᵀ := by
      rw [Matrix.mul_assoc, regNilpotent_mul_hankelGL_eq, ← Matrix.mul_assoc, Units.inv_mul,
        Matrix.one_mul]
    change (H⁻¹.val * regNilpotent n (Polynomial K) * H.val) k l = 0
    rw [hconj, Matrix.transpose_apply, regNilpotent_apply, ite_eq_right]
    have hlt := hh.lt_of_apply_lt hkl; omega
  intro hmem; have hzero : φ (patchTransitionDelta K Fin.revPerm w) = 0 := hle hmem
  rw [aeval_patchTransitionDelta, leadingBlockMinorProduct_def] at hzero
  obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hzero; let m := k.val + 1
  let eCol : Fin m ≃ {j : Fin n // j ≤ k} :=
    ⟨fun a ↦ ⟨⟨a.val, by have := a.isLt; have := k.isLt; dsimp [m] at *; omega⟩,
       Fin.le_def.mpr (by have := a.isLt; dsimp [m] at *; omega)⟩,
     fun j ↦ ⟨j.1.val, Nat.lt_succ_of_le (Fin.le_def.mp j.2)⟩,
     fun _ ↦ Fin.ext rfl, fun _ ↦ Subtype.ext (Fin.ext rfl)⟩
  let S : Finset (OrderDual (Fin n)) :=
    Finset.univ.image fun j : {j : Fin n // j ≤ k} ↦ OrderDual.toDual (w j.1)
  let iso : Fin m ≃o S := S.orderIsoOfFin (by
    rw [Finset.card_image_of_injective _ (fun a b hab ↦
        Subtype.ext (w.injective (OrderDual.toDual.injective hab))),
      Finset.card_univ, Fintype.card_congr eCol.symm, Fintype.card_fin])
  let eRow : Fin m ≃ {j : Fin n // j ≤ k} :=
    ⟨fun a ↦ ⟨w.symm (OrderDual.ofDual (iso a).1), by
       obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (iso a).2
       have hjeq : w.symm (OrderDual.ofDual (iso a).1) = j.1 := by
         rw [← hj, OrderDual.ofDual_toDual, Equiv.symm_apply_apply]
       exact hjeq ▸ j.2⟩,
     fun j ↦ iso.symm ⟨OrderDual.toDual (w j.1), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩,
     fun _ ↦ by simp, fun _ ↦ Subtype.ext (by simp)⟩
  let s : Fin m → Fin n := fun a ↦ w (eRow a).1
  have hs_anti : StrictAnti s := fun a b hab ↦ by
    have hs_eq (x : Fin m) : s x = OrderDual.ofDual (iso x).1 := by simp [s, eRow]
    rw [hs_eq, hs_eq]; exact OrderDual.toDual_lt_toDual.mp (iso.strictMono hab)
  let M : Matrix {j : Fin n // j ≤ k} {j : Fin n // j ≤ k} (Polynomial K) :=
    (((TauCeti.permutationGL (k := Polynomial K) w)⁻¹ * H : GL (Fin n) (Polynomial K)) :
      Matrix (Fin n) (Fin n) (Polynomial K)).toSquareBlockProp fun j ↦ j ≤ k
  let B : Matrix (Fin m) (Fin m) (Polynomial K) := M.submatrix eRow eCol
  have hB_entry (a b : Fin m) : B a b = H.val (s a) ⟨b.val, by
      have := b.isLt; have := k.isLt; dsimp [m] at *; omega⟩ := by
    change (((TauCeti.permutationGL (k := Polynomial K) w)⁻¹.val * H.val)
      (eRow a).1 (eCol b).1) = _
    rw [← map_inv, TauCeti.permutationGL_coe, inv_inv, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_toPEquiv_mul]; rfl
  have hB_det_zero : B.det = 0 := by
    rw [show B = (M.submatrix eCol eCol).submatrix (eRow.trans eCol.symm) id by ext a b; simp [B],
      Matrix.det_permute, Matrix.det_submatrix_equiv_self]
    change _ * M.det = 0; rw [show M.det = 0 from hk, mul_zero]
  let c : Fin m → ℤ := fun a ↦ (n - 1 : ℤ) - (s a).val
  have hc : StrictMono c := fun a b hab ↦ by have := hs_anti hab; dsimp [c]; omega
  let d₀ : ℕ := ∑ a : Fin m, (n - 1 - ((s a).val + a.val)) ^ 2
  have hprod_eq (σ : Equiv.Perm (Fin m)) (hσ : ∀ a, (s a).val + (σ a).val < n) :
      (∏ a : Fin m, Bᵀ (σ a) a) =
        Polynomial.X ^ ∑ a : Fin m, (n - 1 - ((s a).val + (σ a).val)) ^ 2 := by
    rw [← Finset.prod_pow_eq_pow_sum]; refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [Matrix.transpose_apply, hB_entry, coe_hankelGL_apply, ite_eq_left (hσ a)]
  have hcoeff : (Bᵀ.det).coeff d₀ = 1 := by
    rw [Matrix.det_apply, Polynomial.finsetSum_coeff, Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
    · simp only [Equiv.Perm.sign_one, one_smul]
      rw [hprod_eq 1 (strictAnti_add_lt hs_anti), Polynomial.coeff_X_pow]; simp [d₀]
    · intro σ _ hσ
      rw [Units.smul_def, zsmul_eq_mul, ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
      suffices h0 : (∏ a : Fin m, Bᵀ (σ a) a).coeff d₀ = 0 by rw [h0, mul_zero]
      by_cases hzero : ∀ a : Fin m, (s a).val + (σ a).val < n
      · let d_σ : ℕ := ∑ a : Fin m, (n - 1 - ((s a).val + (σ a).val)) ^ 2
        have hcast (f : Fin m → Fin m) (hf : ∀ a, (s a).val + (f a).val < n) :
            ((∑ a : Fin m, (n - 1 - ((s a).val + (f a).val)) ^ 2 : ℕ) : ℤ) =
              ∑ a : Fin m, c a ^ 2 - 2 * ∑ a : Fin m, c a * (f a).val +
                ∑ a : Fin m, ((f a).val : ℤ) ^ 2 := by
          push_cast; simp_rw [show ∀ a : Fin m, ((n - 1 - ((s a).val + (f a).val) : ℕ) : ℤ) =
              c a - (f a).val from fun a ↦ by have := hf a; dsimp [c]; omega,
            sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        have hlt_int : (d₀ : ℤ) < d_σ := by
          have hid := hcast id (strictAnti_add_lt hs_anti); dsimp only [id_eq] at hid
          rw [hid, hcast σ hzero, Equiv.sum_comp σ (fun x : Fin m ↦ (x.val : ℤ) ^ 2)]
          linarith [rearrangement_strict_lt hc hσ]
        rw [hprod_eq σ hzero, Polynomial.coeff_X_pow,
          ite_eq_right fun heq ↦ (Int.ofNat_lt.mp hlt_int).ne heq]
      · push Not at hzero; obtain ⟨a, ha⟩ := hzero
        rw [Finset.prod_eq_zero (f := fun j ↦ Bᵀ (σ j) j) (Finset.mem_univ a) (by
          rw [Matrix.transpose_apply, hB_entry, coe_hankelGL_apply,
            ite_eq_right (by dsimp only; omega)]), Polynomial.coeff_zero]
    · simp
  rw [Matrix.det_transpose, hB_det_zero, Polynomial.coeff_zero] at hcoeff; exact zero_ne_one hcoeff

/-- Over any field `K`, indecomposable `h`, and permutation `w`, the Hessenberg patch
ideal `hessPatchIdeal K w h` is proper (`≠ ⊤`). -/
theorem hessPatchIdeal_ne_top (K : Type*) [Field K] {n : ℕ} {h : Fin n → Fin n}
    (hh : IsIndecomposableHessenberg h) (w : Equiv.Perm (Fin n)) : hessPatchIdeal K w h ≠ ⊤ := by
  intro htop
  let ι := algebraMap (MvPolynomial (PatchIdx (Fin.revPerm (n := n))) K)
    (Localization.Away (patchTransitionDelta K Fin.revPerm w))
  have h1 : ι 1 ∈ (hessPatchIdeal K Fin.revPerm h).map ι := by
    rw [map_one, ← map_patchTransitionAlgEquiv_hessPatchIdeal K hh.mono Fin.revPerm w, htop,
      Ideal.map_top, Ideal.map_top]; trivial
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers (patchTransitionDelta K Fin.revPerm w))] at h1
  obtain ⟨_, ⟨r, rfl⟩, hmem⟩ := h1; rw [mul_one] at hmem
  exact patchTransitionDelta_revPerm_notMem_hessPatchIdeal K hh w
    ((isPrime_hessPatchIdeal_revPerm K hh).mem_of_pow_mem r hmem)

end TransitionAndNonvanishing

/-! ### 3. Minimal primes avoiding `Δ_{w, w₀}` over algebraically closed fields -/

section MinPrimesKrullDim

private noncomputable def localizationAwayQuotientEquiv {R : Type*} [CommRing R] (I : Ideal R)
    (x : R) : (Localization.Away x ⧸ I.map (algebraMap R (Localization.Away x))) ≃+*
      Localization.Away (Ideal.Quotient.mk I x) := by
  let S := Localization.Away x
  let _ : IsLocalization.Away (Ideal.Quotient.mk I x) (S ⧸ I.map (algebraMap R S)) := by
    change IsLocalization (Submonoid.powers (algebraMap R (R ⧸ I) x)) (S ⧸ I.map (algebraMap R S))
    rw [← Algebra.algebraMapSubmonoid_powers]; exact inferInstance
  exact (IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk I x))
    (S ⧸ I.map (algebraMap R S)) (Localization.Away (Ideal.Quotient.mk I x))).toRingEquiv

private lemma oppBorelChart_revPerm_eq_bruhatCell (K : Type*) [Field K] (n : ℕ) :
    oppBorelChart K (Fin.revPerm (n := n)) = bruhatCell K (Fin.revPerm (n := n)) := by
  refine Set.Subset.antisymm (fun F hF ↦ ?_) (bruhatCell_subset_oppBorelChart _)
  obtain ⟨x, rfl⟩ := mem_oppBorelChart_iff.mp hF; rw [mem_bruhatCell_patchGL_iff]; intro p hp
  have := Fin.lt_def.mp p.2; simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev] at this
  exact absurd (Fin.lt_def.mp hp) (by simp only [Fin.revPerm_apply, Fin.val_rev]; omega)

private lemma exists_subset_of_isIrreducible_subset_biUnion {X ι : Type*} [TopologicalSpace X]
    {V : Set X} (hV : IsIrreducible V) {s : Finset ι} {Z : ι → Set X}
    (hZc : ∀ i ∈ s, IsClosed (Z i)) (hsub : V ⊆ ⋃ i ∈ s, Z i) : ∃ i ∈ s, V ⊆ Z i := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨x, hx⟩ := hV.nonempty; simpa using hsub hx
  | insert a s _ ih =>
    rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hV.isPreirreducible) (Z a)
        (⋃ i ∈ s, Z i) (hZc a (Finset.mem_insert_self a s))
        (s.finite_toSet.isClosed_biUnion fun i hi ↦ hZc i (Finset.mem_insert_of_mem hi))
        (by simpa only [Finset.set_biUnion_insert] using hsub) with ha | hs
    · exact ⟨a, Finset.mem_insert_self a s, ha⟩
    · obtain ⟨i, his, hi⟩ := ih (fun j hj ↦ hZc j (Finset.mem_insert_of_mem hj)) hs
      exact ⟨i, Finset.mem_insert_of_mem his, hi⟩

private noncomputable def cellProj (K : Type*) [Field K] {n : ℕ} (u : Equiv.Perm (Fin n)) :
    MvPolynomial (PatchIdx u) K →ₐ[K] MvPolynomial (CellIdx u) K :=
  MvPolynomial.aeval fun p ↦ if h : p.1.1 < u p.1.2 then MvPolynomial.X ⟨p.1, h, p.2⟩ else 0

private noncomputable def cellIncl (K : Type*) [Field K] {n : ℕ} (u : Equiv.Perm (Fin n)) :
    MvPolynomial (CellIdx u) K →ₐ[K] MvPolynomial (PatchIdx u) K :=
  MvPolynomial.rename fun q ↦ ⟨q.1, q.2.2⟩

private lemma cellProj_surjective (K : Type*) [Field K] {n : ℕ} (u : Equiv.Perm (Fin n)) :
    Function.Surjective (cellProj K u) := fun y ↦ ⟨cellIncl K u y, AlgHom.congr_fun
  (MvPolynomial.algHom_ext fun q ↦ by simp [cellIncl, cellProj, q.2.1] :
    (cellProj K u).comp (cellIncl K u) = AlgHom.id K _) y⟩

private lemma ker_cellProj_le_span (K : Type*) [Field K] {n : ℕ} (u : Equiv.Perm (Fin n)) :
    RingHom.ker (cellProj K u).toRingHom ≤ Ideal.span {f : MvPolynomial (PatchIdx u) K |
      ∃ p : PatchIdx u, u p.1.2 < p.1.1 ∧ f = MvPolynomial.X p} := by
  let J := Ideal.span {f : MvPolynomial (PatchIdx u) K |
    ∃ p : PatchIdx u, u p.1.2 < p.1.1 ∧ f = MvPolynomial.X p}
  have hsub (f : MvPolynomial (PatchIdx u) K) : f - cellIncl K u (cellProj K u f) ∈ J := by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add _ _ hf hg => rw [map_add, map_add, add_sub_add_comm]; exact J.add_mem hf hg
    | mul_X _ p hf =>
      by_cases hp : p.1.1 < u p.1.2
      · rw [map_mul, map_mul, show cellIncl K u (cellProj K u (MvPolynomial.X p)) =
            MvPolynomial.X p by simp [cellProj, cellIncl, hp], ← sub_mul]
        exact J.mul_mem_right _ hf
      · have hgt : u p.1.2 < p.1.1 :=
          lt_of_le_of_ne (not_lt.mp hp) fun heq ↦ p.2.ne (by rw [← heq, Equiv.symm_apply_apply])
        rw [map_mul, show cellProj K u (MvPolynomial.X p) = 0 by simp [cellProj, hp],
          mul_zero, map_zero, sub_zero]
        exact J.mul_mem_left _ (Ideal.subset_span ⟨p, hgt, rfl⟩)
  intro f hf; have := hsub f; rwa [show cellProj K u f = 0 from hf, map_zero, sub_zero] at this

private lemma map_cellProj_hessPatchIdeal (K : Type*) [Field K] {n : ℕ} (u : Equiv.Perm (Fin n))
    (h : Fin n → Fin n) :
    (hessPatchIdeal K u h).map (cellProj K u).toRingHom = hessCellIdeal K u h := by
  have hGL : GeneralLinearGroup.map (cellProj K u).toRingHom (patchGenGL K u) = omegaGenGL K u := by
    rw [patchGenGL_def, omegaGenGL_def, omegaGL_def, map_patchGL]; congr 1; funext p
    change cellProj K u (MvPolynomial.X p) = cellToPatch u MvPolynomial.X p
    rw [cellProj, MvPolynomial.aeval_X, cellToPatch_def]
  have hpoly (k l : Fin n) : (cellProj K u).toRingHom (patchPoly K u k l) = cellPoly K u k l := by
    rw [patchPoly_def, cellPoly_def, map_conj_regNilpotent, hGL]
  rw [hessPatchIdeal_def, hessCellIdeal_def, Ideal.map_span]; congr 1; ext q
  exact ⟨by rintro ⟨_, ⟨k, l, hkl, rfl⟩, rfl⟩; exact ⟨k, l, hkl, hpoly k l⟩,
    by rintro ⟨k, l, hkl, rfl⟩; exact ⟨patchPoly K u k l, ⟨k, l, hkl, rfl⟩, hpoly k l⟩⟩

private lemma exists_min_bruhatCell_of_delta_mem (K : Type*) [Field K] [IsAlgClosed K] {n : ℕ}
    {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h) (w : Equiv.Perm (Fin n))
    {P : Ideal (MvPolynomial (PatchIdx w) K)} [hP : P.IsPrime]
    (hIP : hessPatchIdeal K w h ≤ P) (hΔ : patchTransitionDelta K w Fin.revPerm ∈ P) :
    ∃ (u : Equiv.Perm (Fin n)) (g : MvPolynomial (PatchIdx w) K),
      u ≠ Fin.revPerm ∧ IsHessPerm h u ∧ g ∉ P ∧ patchTransitionDelta K w u ∉ P ∧
        ∀ x ∈ MvPolynomial.zeroLocus K P, MvPolynomial.aeval x g ≠ 0 →
          patchGL w x • stdCompleteFlag K n ∈ bruhatCell K u := by
  classical
  let _ := affineZariskiTopology K (PatchIdx w); let _ := flagZariskiTopology K n
  let V : Set (PatchIdx w → K) := MvPolynomial.zeroLocus K P
  have hV_irr : IsIrreducible V := isIrreducible_affineZariski_of_zeroLocus_isPrime hP
    (MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P)
  let φw : (PatchIdx w → K) → CompleteFlag K n (Fin n → K) :=
    fun x ↦ patchGL w x • stdCompleteFlag K n
  let Z (u : Equiv.Perm (Fin n)) := φw ⁻¹' stdSchubertVariety K (Fin.revPerm * u)
  have hZc (u : Equiv.Perm (Fin n)) : IsClosed (Z u) :=
    (isClosed_flagZariski_stdSchubertVariety _).preimage (continuous_flagZariski_patchGL_smul w)
  have hmemZ (x : PatchIdx w → K) {v : Equiv.Perm (Fin n)} (hv : φw x ∈ bruhatCell K v) :
      x ∈ Z v := by
    change φw x ∈ stdSchubertVariety K (Fin.revPerm * v)
    rw [stdSchubertVariety_revPerm_mul_eq_biUnion_bruhatCell]
    exact Set.mem_iUnion₂.mpr ⟨v, (TauCeti.permCoxeterSystem n).bruhatLE_refl v, hv⟩
  have hV_cov : V ⊆ ⋃ u ∈ Finset.univ.filter (· ≠ Fin.revPerm), Z u := fun x hx ↦ by
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp (iUnion_bruhatCell_eq_univ K n ▸ Set.mem_univ (φw x))
    have hnot : φw x ∉ oppBorelChart K (Fin.revPerm (n := n)) := by
      rw [smul_stdCompleteFlag_mem_oppBorelChart_iff, ← eval_patchTransitionDelta,
        ← MvPolynomial.aeval_eq_eval]; exact not_not.mpr (hx _ hΔ)
    refine Set.mem_iUnion₂.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun heq ↦ hnot ?_⟩,
      hmemZ x hu⟩; rw [oppBorelChart_revPerm_eq_bruhatCell]; exact heq ▸ hu
  obtain ⟨u₀, hu₀_mem, hu₀_sub⟩ :=
    exists_subset_of_isIrreducible_subset_biUnion hV_irr (fun u _ ↦ hZc u) hV_cov
  let T := Finset.univ.filter fun u : Equiv.Perm (Fin n) ↦ u ≠ Fin.revPerm ∧ V ⊆ Z u
  obtain ⟨u, hu_mem, hu_min⟩ := Finset.exists_min_image T (TauCeti.permCoxeterSystem n).length
    ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₀_mem).2, hu₀_sub⟩⟩
  obtain ⟨hu_ne, hV_sub⟩ := (Finset.mem_filter.mp hu_mem).2
  let Llt := Finset.univ.filter fun v : Equiv.Perm (Fin n) ↦
    (TauCeti.permCoxeterSystem n).BruhatLE v u ∧ v ≠ u
  have hnot_sub_Zlt : ¬ V ⊆ ⋃ v ∈ Llt, Z v := fun hsub ↦ by
    obtain ⟨v, hv_mem, hv_sub⟩ :=
      exists_subset_of_isIrreducible_subset_biUnion hV_irr (fun v _ ↦ hZc v) hsub
    obtain ⟨hv_le, hv_ne⟩ := (Finset.mem_filter.mp hv_mem).2
    have hu_rev := (Equiv.Perm.isLongest_revPerm n).length_le u
    exact absurd (hu_min v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun heq ↦ by subst heq; exact (hv_le.length_lt_of_ne hv_ne).not_ge hu_rev, hv_sub⟩))
      (not_le_of_gt (hv_le.length_lt_of_ne hv_ne))
  obtain ⟨x₀, hx₀V, hx₀_not⟩ := Set.not_subset.mp hnot_sub_Zlt
  obtain ⟨Jlt, hJlt⟩ :=
    isClosed_affineZariski_iff.mp (Llt.finite_toSet.isClosed_biUnion fun v _ ↦ hZc v)
  obtain ⟨g, hgJ, hxg⟩ : ∃ g ∈ Jlt, MvPolynomial.aeval x₀ g ≠ 0 := by
    have : x₀ ∉ MvPolynomial.zeroLocus K Jlt := hJlt ▸ hx₀_not
    simpa [MvPolynomial.mem_zeroLocus_iff] using this
  have hcell_on_Dg : ∀ x ∈ V, MvPolynomial.aeval x g ≠ 0 → φw x ∈ bruhatCell K u := by
    intro x hxV hxgx; have hxZu := hV_sub hxV
    change φw x ∈ stdSchubertVariety K (Fin.revPerm * u) at hxZu
    rw [stdSchubertVariety_revPerm_mul_eq_biUnion_bruhatCell] at hxZu
    obtain ⟨v, hvu, hxv⟩ := Set.mem_iUnion₂.mp hxZu
    by_cases heq : v = u
    · exact heq ▸ hxv
    · have hxJ : x ∈ MvPolynomial.zeroLocus K Jlt := hJlt ▸ Set.mem_iUnion₂.mpr
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu, heq⟩, hmemZ x hxv⟩
      exact absurd (hxJ g hgJ) hxgx
  have hu_hess : IsHessPerm h u :=
    (nonempty_regNilpotentHess_inter_bruhatCell_iff_isHessPerm hh.mono u).mp ⟨φw x₀,
      (mem_zeroLocus_hessPatchIdeal_iff w hh.mono x₀).mp
        (MvPolynomial.zeroLocus_anti_mono hIP hx₀V), hcell_on_Dg x₀ hx₀V hxg⟩
  have hΔ_not_P : patchTransitionDelta K w u ∉ P := fun hmem ↦ by
    have hm := bruhatCell_subset_oppBorelChart u (hcell_on_Dg x₀ hx₀V hxg)
    rw [smul_stdCompleteFlag_mem_oppBorelChart_iff, ← eval_patchTransitionDelta,
      ← MvPolynomial.aeval_eq_eval] at hm; exact hm (hx₀V _ hmem)
  exact ⟨u, g, hu_ne, hu_hess, fun hgP ↦ hxg (hx₀V g hgP), hΔ_not_P, hcell_on_Dg⟩

private lemma ringKrullDim_quotient_eq_localization_away (K : Type*) [Field K] {σ : Type*}
    [Finite σ] {P : Ideal (MvPolynomial σ K)} (hP : P.IsPrime) {x : MvPolynomial σ K}
    (hx : x ∉ P) : ringKrullDim (MvPolynomial σ K ⧸ P) =
      ringKrullDim (Localization.Away (Ideal.Quotient.mk P x)) := by
  have : IsDomain (MvPolynomial σ K ⧸ P) := (Ideal.Quotient.isDomain_iff_prime P).mpr hP
  have : Algebra.FiniteType K (MvPolynomial σ K ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K P) Ideal.Quotient.mk_surjective
  have hne0 : Ideal.Quotient.mk P x ≠ 0 := by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  exact (TauCeti.ringKrullDim_localization_away K hne0 _).symm

private lemma ringKrullDim_quotient_lt_of_patchTransitionDelta_revPerm_mem (K : Type*) [Field K]
    [IsAlgClosed K] {n : ℕ} {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h)
    (w : Equiv.Perm (Fin n)) {P : Ideal (MvPolynomial (PatchIdx w) K)} [hP : P.IsPrime]
    (hIP : hessPatchIdeal K w h ≤ P) (hΔ : patchTransitionDelta K w Fin.revPerm ∈ P) :
    ringKrullDim (MvPolynomial (PatchIdx w) K ⧸ P) <
      ((Fintype.card (PatchIdx (Fin.revPerm (n := n))) - lambdaSize h : ℕ) : WithBot ℕ∞) := by
  let Rw := MvPolynomial (PatchIdx w) K
  have hvan := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) P
  obtain ⟨u, g, hu_ne, hu_hess, hg_not_P, hΔwu_not_P, hcell_on_Dg⟩ :=
    exists_min_bruhatCell_of_delta_mem K hh w hIP hΔ
  let Δ := patchTransitionDelta K w u; let Δ' := patchTransitionDelta K u w
  let Awu := Localization.Away Δ; let Auw := Localization.Away Δ'
  let ιwu := algebraMap Rw Awu; let ιuw := algebraMap (MvPolynomial (PatchIdx u) K) Auw
  have hdisj : Disjoint (Submonoid.powers Δ : Set Rw) P := by
    rw [Set.disjoint_left]; rintro _ ⟨m, rfl⟩ hmP; exact hΔwu_not_P (hP.mem_of_pow_mem m hmP)
  let Ploc : Ideal Awu := P.map ιwu
  have hPloc_prime : Ploc.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers _) Awu P hP hdisj
  let e : Awu ≃ₐ[K] Auw := patchTransitionAlgEquiv K u w
  let Qloc : Ideal Auw := Ploc.map (e.toRingEquiv : Awu →+* Auw)
  have hQloc_prime : Qloc.IsPrime := Ideal.map_isPrime_of_equiv e.toRingEquiv
  let Qu : Ideal (MvPolynomial (PatchIdx u) K) := Qloc.comap ιuw
  have hQu_prime : Qu.IsPrime := Ideal.comap_isPrime ιuw Qloc
  have hIu_Qu : hessPatchIdeal K u h ≤ Qu := by
    rw [← Ideal.map_le_iff_le_comap, ← map_patchTransitionAlgEquiv_hessPatchIdeal K hh.mono u w]
    exact Ideal.map_mono (Ideal.map_mono hIP)
  have hker_Qu : RingHom.ker (cellProj K u).toRingHom ≤ Qu := by
    refine (ker_cellProj_le_span K u).trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨q, hq_gt, rfl⟩; obtain ⟨m, Q, hQ⟩ := exists_polynomial_patchTransitionCoord K w u q
    have hgQ_mem : g * Q ∈ P := by
      rw [← hvan, MvPolynomial.mem_vanishingIdeal_iff]; intro x hxV; rw [map_mul]
      by_cases hxgx : MvPolynomial.aeval x g = 0
      · rw [hxgx, zero_mul]
      · have hΔx : MvPolynomial.aeval x Δ ≠ 0 := by
          have hm := bruhatCell_subset_oppBorelChart u (hcell_on_Dg x hxV hxgx)
          rwa [smul_stdCompleteFlag_mem_oppBorelChart_iff, ← eval_patchTransitionDelta,
            ← MvPolynomial.aeval_eq_eval] at hm
        let ev : Awu →ₐ[K] K :=
          { IsLocalization.Away.lift Δ (g := (MvPolynomial.aeval (R := K) x).toRingHom)
              (isUnit_iff_ne_zero.mpr hΔx) with
            commutes' := fun c ↦ by
              rw [IsScalarTower.algebraMap_apply K Rw Awu, RingHom.toFun_eq_coe,
                IsLocalization.Away.lift_eq]; exact (MvPolynomial.aeval x).commutes c }
        let y : PatchIdx u → K := fun p ↦ ev (patchTransitionCoord K w u p)
        have hcomp : (ev.toRingHom ∘ ιwu ∘ MvPolynomial.X) = x := funext fun p ↦ by
          change ev (ιwu (MvPolynomial.X p)) = x p
          rw [show ev (ιwu (MvPolynomial.X p)) = MvPolynomial.aeval x (MvPolynomial.X p) from
            IsLocalization.Away.lift_eq _ (isUnit_iff_ne_zero.mpr hΔx) _, MvPolynomial.aeval_X]
        have hfac := congrArg (GeneralLinearGroup.map ev.toRingHom)
          (patchGL_patchTransitionCoord_mul_borel K w u)
        rw [map_mul, map_patchGL, map_patchGL, map_patchGL, hcomp] at hfac
        have hB : (GeneralLinearGroup.map ev.toRingHom
            (patchTransitionBorel K w u)).val.IsUpperTriangular := by
          rw [coe_gl_map]; exact (TauCeti.UpperTriangularGroup.mem_iff.mp
            (patchTransitionBorel_mem_upperTriangular K w u)).map ev.toRingHom
        have hGL : patchGL u y • stdCompleteFlag K n = patchGL w x • stdCompleteFlag K n := by
          change patchGL u (ev.toRingHom ∘ patchTransitionCoord K w u) • _ = _
          rw [← hfac, mul_smul, (smul_stdCompleteFlag_eq_iff _).mpr hB]
        have hyq := (mem_bruhatCell_patchGL_iff u y).mp (hGL ▸ hcell_on_Dg x hxV hxgx) q hq_gt
        have hevQ := congrArg ev hQ; rw [map_mul, map_pow] at hevQ
        change y q * (ev (ιwu Δ)) ^ m = ev (ιwu Q) at hevQ; rw [hyq, zero_mul] at hevQ
        have hQx : MvPolynomial.aeval x Q = 0 :=
          (IsLocalization.Away.lift_eq _ (isUnit_iff_ne_zero.mpr hΔx) Q).symm.trans hevQ.symm
        rw [hQx, mul_zero]
    have hcoord_mem : patchTransitionCoord K w u q ∈ Ploc := by
      have hunit : IsUnit (ιwu Δ ^ m) :=
        (IsLocalization.Away.algebraMap_isUnit _ : IsUnit (ιwu Δ)).pow m
      refine (Ploc.unit_mul_mem_iff_mem hunit).mp ?_
      rw [mul_comm, show patchTransitionCoord K w u q * ιwu Δ ^ m = ιwu Q from hQ]
      exact Ideal.mem_map_of_mem _ ((hP.mem_or_mem hgQ_mem).resolve_left hg_not_P)
    change ιuw (MvPolynomial.X q) ∈ Qloc
    rw [show ιuw (MvPolynomial.X q) = e (patchTransitionCoord K w u q) by
      rw [← patchTransitionAlgEquiv_algebraMap_X K w u q, ← patchTransitionAlgEquiv_symm K u w]
      exact ((patchTransitionAlgEquiv K u w).apply_symm_apply _).symm]
    exact Ideal.mem_map_of_mem e.toRingEquiv.toRingHom hcoord_mem
  let Qcell : Ideal (MvPolynomial (CellIdx u) K) := Qu.map (cellProj K u).toRingHom
  have hΔuw_not_Qu : Δ' ∉ Qu := fun hmem ↦ hQloc_prime.ne_top
    (Qloc.eq_top_of_isUnit_mem hmem (IsLocalization.Away.algebraMap_isUnit _))
  have hQloc_eq : Qu.map ιuw = Qloc := IsLocalization.map_under (Submonoid.powers Δ') Auw Qloc
  have hcomap_Qcell : Qcell.comap (cellProj K u).toRingHom = Qu := by
    rw [show Qcell = Qu.map (cellProj K u).toRingHom from rfl,
      Ideal.comap_map_of_surjective (cellProj K u).toRingHom (cellProj_surjective K u),
      ← RingHom.ker_eq_comap_bot, sup_of_le_left hker_Qu]
  have eQuCell : (MvPolynomial (PatchIdx u) K ⧸ Qu) ≃+* (MvPolynomial (CellIdx u) K ⧸ Qcell) :=
    RingEquiv.ofBijective (Ideal.quotientMap Qcell (cellProj K u).toRingHom hcomap_Qcell.ge)
      ⟨Ideal.quotientMap_injective' hcomap_Qcell.le,
       Ideal.quotientMap_surjective (cellProj_surjective K u)⟩
  have hcell_dim : ringKrullDim (MvPolynomial (CellIdx u) K ⧸ Qcell) ≤
      ((TauCeti.permCoxeterSystem n).length u - cellIdealHeight u h : ℕ) := by
    have htri := (isTriangularSeq_cellSeqPoly K hu_hess).ringKrullDim_quotient
    rw [span_range_cellSeqPoly K hu_hess, Nat.card_eq_fintype_card, card_cellIdx u] at htri
    exact (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective
      (map_cellProj_hessPatchIdeal K u h ▸ Ideal.map_mono hIu_Qu))).trans_eq htri
  rw [ringKrullDim_quotient_eq_localization_away K hP hΔwu_not_P,
    ← ringKrullDim_eq_of_ringEquiv (localizationAwayQuotientEquiv P _),
    ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv Ploc Qloc e.toRingEquiv rfl),
    ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq hQloc_eq.symm).trans
      (localizationAwayQuotientEquiv Qu _)),
    ← ringKrullDim_quotient_eq_localization_away K hQu_prime hΔuw_not_Qu,
    ringKrullDim_eq_of_ringEquiv eQuCell]
  exact hcell_dim.trans_lt (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr
    (cell_dim_lt_revPerm_dim hh hu_hess hu_ne)))

end MinPrimesKrullDim

/-! ### 4. Macaulay unmixedness and primality over algebraically closed fields -/

section MacaulayUnmixednessAndAlgClosed

private lemma lambdaSize_le_choose_two {n : ℕ} {h : Fin n → Fin n}
    (hh : Matrix.IsHessenbergFunction h) : lambdaSize h ≤ n.choose 2 := by
  rw [lambdaSize_eq_card, ← card_patchIdx (1 : Equiv.Perm (Fin n))]
  refine Fintype.card_le_of_injective
    (fun p : {p : Fin n × Fin n // h p.2 < p.1} ↦ (⟨p.1, ?_⟩ : PatchIdx (1 : Equiv.Perm (Fin n))))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  simpa [Equiv.Perm.one_def] using (hh.le_apply p.1.2).trans_lt p.2

private lemma ringKrullDim_mvPolynomial_patchIdx (K : Type*) [Field K] {n : ℕ}
    (w : Equiv.Perm (Fin n)) :
    ringKrullDim (MvPolynomial (PatchIdx w) K) = (n.choose 2 : WithBot ℕ∞) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, card_patchIdx]

private lemma height_hessPatchIdeal_revPerm (K : Type*) [Field K] {n : ℕ} {h : Fin n → Fin n}
    (hh : IsIndecomposableHessenberg h) :
    (hessPatchIdeal K Fin.revPerm h).height = lambdaSize h := by
  have : (hessPatchIdeal K Fin.revPerm h).IsPrime := isPrime_hessPatchIdeal_revPerm K hh
  have hcat :=
    Ideal.height_add_ringKrullDim_quotient_of_finiteType K (hessPatchIdeal K Fin.revPerm h)
  rw [ringKrullDim_mvPolynomial_patchIdx, ringKrullDim_quotient_hessPatchIdeal_revPerm K hh] at hcat
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top this.ne_top)
  rw [← hd] at hcat ⊢
  have hadd : d + (n.choose 2 - lambdaSize h) = n.choose 2 := by exact_mod_cast (by
    push_cast; exact hcat : ((d + (n.choose 2 - lambdaSize h) : ℕ) : WithBot ℕ∞) =
      (n.choose 2 : WithBot ℕ∞))
  have := lambdaSize_le_choose_two hh.isHessenbergFunction; congr 1; omega

private lemma minimalPrimes_hessPatchIdeal_notMem_delta (K : Type*) [Field K] [IsAlgClosed K]
    {n : ℕ} {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h) (w : Equiv.Perm (Fin n))
    {rs : List (MvPolynomial (PatchIdx w) K)} (hrs_len : rs.length = lambdaSize h)
    (hrs_eq : Ideal.ofList rs = hessPatchIdeal K w h)
    {P : Ideal (MvPolynomial (PatchIdx w) K)} (hPmem : P ∈ (hessPatchIdeal K w h).minimalPrimes) :
    patchTransitionDelta K w Fin.revPerm ∉ P := by
  intro hΔ; let Rw := MvPolynomial (PatchIdx w) K; have hP : P.IsPrime := hPmem.isPrime
  have hP_ht : P.height ≤ lambdaSize h :=
    hrs_len ▸ Ideal.height_le_length_of_mem_minimalPrimes_ofList (hrs_eq.symm ▸ hPmem)
  have hcat := Ideal.height_add_ringKrullDim_quotient_of_finiteType K P
  rw [ringKrullDim_mvPolynomial_patchIdx] at hcat
  have hlt := ringKrullDim_quotient_lt_of_patchTransitionDelta_revPerm_mem K hh w hPmem.le hΔ
  rw [card_patchIdx] at hlt
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (hP_ht.trans_lt (ENat.natCast_lt_top _)).ne
  have hle_lam : d ≤ lambdaSize h := by exact_mod_cast hd ▸ hP_ht
  have : IsDomain (Rw ⧸ P) := (Ideal.Quotient.isDomain_iff_prime P).mpr hP
  have : Algebra.FiniteType K (Rw ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K P) Ideal.Quotient.mk_surjective
  have hdimQ := TauCeti.ringKrullDim_eq_toNat_trdeg K (Rw ⧸ P)
  set m := (Algebra.trdeg K (Rw ⧸ P)).toNat
  have hadd : d + m = n.choose 2 := by exact_mod_cast (by
    rw [← (by rw [← hd]; rfl : (P.height : WithBot ℕ∞) = d), ← hdimQ]; exact hcat :
    (d : WithBot ℕ∞) + (m : WithBot ℕ∞) = (n.choose 2 : WithBot ℕ∞))
  have hm_lt : m < n.choose 2 - lambdaSize h := by rw [hdimQ] at hlt; exact_mod_cast hlt
  have := lambdaSize_le_choose_two hh.isHessenbergFunction; omega

private lemma minimalPrimes_hessPatchIdeal_height_ge (K : Type*) [Field K] {n : ℕ}
    {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h) (w : Equiv.Perm (Fin n))
    {P : Ideal (MvPolynomial (PatchIdx w) K)} (hPmem : P ∈ (hessPatchIdeal K w h).minimalPrimes)
    (hΔ : patchTransitionDelta K w Fin.revPerm ∉ P) : (lambdaSize h : ℕ∞) ≤ P.height := by
  let Rw := MvPolynomial (PatchIdx w) K; let Rw0 := MvPolynomial (PatchIdx (Fin.revPerm (n := n))) K
  let Δ := patchTransitionDelta K w Fin.revPerm; let Δ0 := patchTransitionDelta K Fin.revPerm w
  have hP : P.IsPrime := hPmem.isPrime
  let e := (patchTransitionAlgEquiv K Fin.revPerm w).toRingEquiv
  have hdisj : Disjoint (Submonoid.powers Δ : Set Rw) P := by
    rw [Set.disjoint_left]; rintro _ ⟨m, rfl⟩ hmP; exact hΔ (hP.mem_of_pow_mem m hmP)
  let Ploc := P.map (algebraMap Rw (Localization.Away Δ))
  let Qloc := Ploc.map e.toRingHom; let Q := Qloc.comap (algebraMap Rw0 (Localization.Away Δ0))
  have hPloc_prime : Ploc.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers _) _ P hP hdisj
  have hQloc_prime : Qloc.IsPrime := Ideal.map_isPrime_of_equiv e
  have hQ_prime : Q.IsPrime := Ideal.comap_isPrime _ Qloc
  have hIw0_Q : hessPatchIdeal K Fin.revPerm h ≤ Q := by
    rw [← Ideal.map_le_iff_le_comap,
      ← map_patchTransitionAlgEquiv_hessPatchIdeal K hh.mono Fin.revPerm w]
    exact Ideal.map_mono (Ideal.map_mono hPmem.le)
  have hht_eq : Q.height = P.height := by
    change (Qloc.under Rw0).height = P.height
    rw [IsLocalization.height_under (Submonoid.powers Δ0), show Qloc = Ploc.map e from rfl,
      e.height_map Ploc, IsLocalization.height_map_of_disjoint (Submonoid.powers Δ) P hdisj]
  exact (height_hessPatchIdeal_revPerm K hh).symm.trans_le (hht_eq ▸ Ideal.height_mono hIw0_Q)

private lemma isHeightUnmixed_hessPatchIdeal (K : Type*) [Field K] [IsAlgClosed K] {n : ℕ}
    {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h) (w : Equiv.Perm (Fin n))
    (rs : List (MvPolynomial (PatchIdx w) K)) (hrs_len : rs.length = lambdaSize h)
    (hrs_eq : Ideal.ofList rs = hessPatchIdeal K w h) :
    (hessPatchIdeal K w h).IsHeightUnmixed rs.length := by
  have hIw_le_ht : (rs.length : ℕ∞) ≤ (hessPatchIdeal K w h).height := by
    rw [hrs_len, (hessPatchIdeal K w h).height_eq_inf_minimalPrimes]
    exact le_iInf₂ fun P hPmem ↦ minimalPrimes_hessPatchIdeal_height_ge K hh w hPmem
      (minimalPrimes_hessPatchIdeal_notMem_delta K hh w hrs_len hrs_eq hPmem)
  have hCM : TauCeti.Ring.IsCohenMacaulay (MvPolynomial (PatchIdx w) K) :=
    TauCeti.Ring.isCohenMacaulay_iff_forall_localization.mpr fun p _ ↦
      MvPolynomial.isCohenMacaulay_localization_atPrime (fun q _ ↦ by
        have hq : q = ⊥ := (Ideal.eq_bot_or_top q).resolve_right Ideal.IsPrime.ne_top'
        exact ((IsLocalization.atUnits K q.primeCompl fun x hx ↦ isUnit_iff_ne_zero.mpr
          (by simpa [hq] using hx)).toRingEquiv).isCohenMacaulay_self_iff.mp
          Module.isCohenMacaulay_of_krullDimLE_zero) p
  have hunmix := @TauCeti.Ring.IsCohenMacaulay.isHeightUnmixed_ofList_of_le_height _ _ hCM rs
    (hrs_eq.symm ▸ hessPatchIdeal_ne_top K hh w) (hrs_eq.symm ▸ hIw_le_ht)
  rwa [hrs_eq] at hunmix

private lemma isPrime_hessPatchIdeal_of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K]
    {n : ℕ} {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h) (w : Equiv.Perm (Fin n)) :
    (hessPatchIdeal K w h).IsPrime := by
  let Δ := patchTransitionDelta K w Fin.revPerm; let Δ0 := patchTransitionDelta K Fin.revPerm w
  let rs := List.ofFn fun i : Fin (lambdaSize h) ↦
    patchPoly K w (w0SeqEquiv h i).1.1 (w0SeqEquiv h i).1.2
  have hrs_len : rs.length = lambdaSize h := List.length_ofFn
  have hrs_eq : Ideal.ofList rs = hessPatchIdeal K w h := by
    rw [Ideal.ofList_ofFn, hessPatchIdeal_def]; congr 1; ext p
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨(w0SeqEquiv h i).1.1, (w0SeqEquiv h i).1.2, (w0SeqEquiv h i).2, hi.symm⟩,
      fun ⟨k, l, hkl, hp⟩ ↦ ⟨(w0SeqEquiv h).symm ⟨(k, l), hkl⟩, by simp [hp]⟩⟩
  have hunmix := isHeightUnmixed_hessPatchIdeal K hh w rs hrs_len hrs_eq
  have hreg_Δ : IsSMulRegular (MvPolynomial (PatchIdx w) K ⧸ hessPatchIdeal K w h) Δ := by
    by_contra hnot
    have hmem : Δ ∈ ⋃ P ∈ associatedPrimes (MvPolynomial (PatchIdx w) K)
        (MvPolynomial (PatchIdx w) K ⧸ hessPatchIdeal K w h), (P : Set _) := by
      rw [biUnion_associatedPrimes_eq_compl_regular]; exact hnot
    rw [hunmix.isUnmixed.associatedPrimes_eq] at hmem
    obtain ⟨P, hPmem, hΔP⟩ := Set.mem_iUnion₂.mp hmem
    exact minimalPrimes_hessPatchIdeal_notMem_delta K hh w hrs_len hrs_eq hPmem hΔP
  have hnz : Ideal.Quotient.mk (hessPatchIdeal K w h) Δ ∈
      nonZeroDivisors (MvPolynomial (PatchIdx w) K ⧸ hessPatchIdeal K w h) := by
    rw [mem_nonZeroDivisors_iff_left]; intro y hy; refine hreg_Δ ?_
    change Ideal.Quotient.mk (hessPatchIdeal K w h) Δ * y =
      Ideal.Quotient.mk (hessPatchIdeal K w h) Δ * 0; rw [hy, mul_zero]
  have hinj := IsLocalization.injective (Localization.Away
    (Ideal.Quotient.mk (hessPatchIdeal K w h) Δ)) (Submonoid.powers_le.mpr hnz)
  have e1 := (localizationAwayQuotientEquiv (hessPatchIdeal K w h) Δ).symm
  have e2 := Ideal.quotientEquiv
    ((hessPatchIdeal K w h).map (algebraMap (MvPolynomial (PatchIdx w) K) (Localization.Away Δ)))
    ((hessPatchIdeal K Fin.revPerm h).map
      (algebraMap (MvPolynomial (PatchIdx (Fin.revPerm (n := n))) K) (Localization.Away Δ0)))
    (patchTransitionAlgEquiv K Fin.revPerm w).toRingEquiv
    (map_patchTransitionAlgEquiv_hessPatchIdeal K hh.mono Fin.revPerm w).symm
  have e3 := localizationAwayQuotientEquiv (hessPatchIdeal K Fin.revPerm h) Δ0
  have : IsDomain (MvPolynomial (PatchIdx (Fin.revPerm (n := n))) K ⧸
      hessPatchIdeal K Fin.revPerm h) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr (isPrime_hessPatchIdeal_revPerm K hh)
  have hΔw0_ne0 : Ideal.Quotient.mk (hessPatchIdeal K Fin.revPerm h) Δ0 ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact patchTransitionDelta_revPerm_notMem_hessPatchIdeal K hh w
  have : IsDomain (Localization.Away (Ideal.Quotient.mk (hessPatchIdeal K Fin.revPerm h) Δ0)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hΔw0_ne0)
  let φ := (e3.toRingHom.comp e2.toRingHom).comp (e1.toRingHom.comp (algebraMap
    (MvPolynomial (PatchIdx w) K ⧸ hessPatchIdeal K w h)
    (Localization.Away (Ideal.Quotient.mk (hessPatchIdeal K w h) Δ))))
  have hφ : Function.Injective φ :=
    (e3.injective.comp (e2.injective.comp e1.injective)).comp hinj
  exact (Ideal.Quotient.isDomain_iff_prime _).mp (hφ.isDomain φ)

end MacaulayUnmixednessAndAlgClosed

/-! ### 5. Descent to arbitrary fields -/

section ArbitraryFieldDescent

private lemma comap_map_mvPolynomial_of_injective {K L σ : Type*} [Field K] [Field L]
    [Algebra K L] (I : Ideal (MvPolynomial σ K)) :
    (I.map (MvPolynomial.map (algebraMap K L))).comap (MvPolynomial.map (algebraMap K L)) = I := by
  classical
  refine le_antisymm ?_ Ideal.le_comap_map
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K L)
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective K L))
  let proj (y : MvPolynomial σ L) : MvPolynomial σ K :=
    ∑ d ∈ y.support, MvPolynomial.monomial d (π (y.coeff d))
  have hpc (y) (d : σ →₀ ℕ) : (proj y).coeff d = π (y.coeff d) := by
    simp only [proj, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
      MvPolynomial.mem_support_iff]; split_ifs with h <;> [rfl; rw [not_not.mp h, map_zero]]
  have hpa (y₁ y₂) : proj (y₁ + y₂) = proj y₁ + proj y₂ := by ext d; simp [hpc]
  have hpm (a) : proj (MvPolynomial.map (algebraMap K L) a) = a := by
    ext d; rw [hpc, MvPolynomial.coeff_map]; exact LinearMap.congr_fun hπ (a.coeff d)
  have hpmul (a : MvPolynomial σ K) (b : MvPolynomial σ L) :
      proj (MvPolynomial.map (algebraMap K L) a * b) = a * proj b := by
    induction a using MvPolynomial.induction_on generalizing b with
    | C c =>
      ext d; simp only [MvPolynomial.map_C, hpc, MvPolynomial.coeff_C_mul]
      rw [← Algebra.smul_def, map_smul, smul_eq_mul]
    | add _ _ h₁ h₂ => rw [map_add, add_mul, hpa, h₁, h₂, add_mul]
    | mul_X _ s ha =>
      have hX (y) : proj (MvPolynomial.X s * y) = MvPolynomial.X s * proj y := by
        ext d; rw [hpc, MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_mul']
        split_ifs <;> [exact (hpc y _).symm; exact map_zero π]
      rw [map_mul, MvPolynomial.map_X, mul_assoc, ha, hX, mul_assoc]
  let J : Ideal (MvPolynomial σ L) :=
    { carrier := {y | ∀ r : MvPolynomial σ L, proj (r * y) ∈ I}
      zero_mem' := fun _ ↦ by
        rw [mul_zero, show proj 0 = 0 from by ext d; simp [hpc]]; exact I.zero_mem
      add_mem' := fun h₁ h₂ r ↦ by rw [mul_add, hpa]; exact I.add_mem (h₁ r) (h₂ r)
      smul_mem' := fun s _ hy r ↦ by
        change proj (r * (s • _)) ∈ I; rw [smul_eq_mul, ← mul_assoc]; exact hy (r * s) }
  have hle : I.map (MvPolynomial.map (algebraMap K L)) ≤ J :=
    Ideal.map_le_iff_le_comap.mpr fun a ha r ↦ by rw [mul_comm, hpmul]; exact I.mul_mem_right _ ha
  intro x hx; simpa [one_mul, hpm] using hle hx 1

/-- Over any field `K`, for any indecomposable Hessenberg function `h` and any permutation `w`,
the Hessenberg patch ideal `hessPatchIdeal K w h` is prime. -/
theorem isPrime_hessPatchIdeal (K : Type*) [Field K] {n : ℕ} {h : Fin n → Fin n}
    (hh : IsIndecomposableHessenberg h) (w : Equiv.Perm (Fin n)) :
    (hessPatchIdeal K w h).IsPrime := by
  let L := AlgebraicClosure K; let F := MvPolynomial.map (σ := PatchIdx w) (algebraMap K L)
  have hmap_eq : (hessPatchIdeal K w h).map F = hessPatchIdeal L w h := by
    rw [hessPatchIdeal_def, hessPatchIdeal_def, Ideal.map_span]; congr 1; ext p
    exact ⟨by rintro ⟨_, ⟨k, l, hkl, rfl⟩, rfl⟩; exact ⟨k, l, hkl, map_patchPoly _ w k l⟩,
      by rintro ⟨k, l, hkl, rfl⟩
         exact ⟨patchPoly K w k l, ⟨k, l, hkl, rfl⟩, map_patchPoly _ w k l⟩⟩
  have := isPrime_hessPatchIdeal_of_isAlgClosed L hh w
  rw [← comap_map_mvPolynomial_of_injective (L := L) (hessPatchIdeal K w h), hmap_eq]
  exact Ideal.comap_isPrime F _

/-- Over any field `K`, for any indecomposable Hessenberg function `h` and any permutation `w`,
the Hessenberg patch ideal `hessPatchIdeal K w h` is radical. -/
theorem isRadical_hessPatchIdeal (K : Type*) [Field K] {n : ℕ} {h : Fin n → Fin n}
    (hh : IsIndecomposableHessenberg h) (w : Equiv.Perm (Fin n)) :
    (hessPatchIdeal K w h).IsRadical := (isPrime_hessPatchIdeal K hh w).isRadical

/-- Over any algebraically closed field `K`, for any indecomposable Hessenberg function `h` and
any permutation `w`, `hessPatchIdeal K w h` equals the vanishing ideal of its zero locus (cutting
out `regNilpotentHess K h ∩ oppBorelChart K w` by `mem_zeroLocus_hessPatchIdeal_iff`). -/
theorem vanishingIdeal_zeroLocus_hessPatchIdeal (K : Type*) [Field K] [IsAlgClosed K] {n : ℕ}
    {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h) (w : Equiv.Perm (Fin n)) :
    MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K (hessPatchIdeal K w h)) =
      hessPatchIdeal K w h :=
  let _ := isPrime_hessPatchIdeal K hh w; MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _

end ArbitraryFieldDescent

end Papers.arxiv_2305_19335
