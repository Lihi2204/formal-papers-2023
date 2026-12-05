module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Sara Ugolini, "Encoding
   de Finetti's coherence within Lukasiewicz logic and MV-algebras", arXiv:2303.06963,
   https://arxiv.org/abs/2303.06963. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06963.GeometricStellar

import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

/-!
# Section 5.1 (Preliminaries): Farey Stellar Unimodularization of Rational Triangulations

Proves Farey stellar unimodularization (`exists_unimodular_full_rat_subdivision`) for Section 5.1
of Flaminio and Ugolini (*Encoding de Finetti's coherence within Łukasiewicz logic and
MV-algebras*, `arXiv:2303.06963`): any finite family of integral affine polyhedra
`PolyhedronOfForms (S j)` inside `[0, 1]^n` admits a finite rational triangulation `L` of
`[0, 1]^n` such that:
- every `(n + 1)`-simplex has unimodular homogeneous integer determinant `simplexDet = 1`;
- `L` is compatible with every `PolyhedronOfForms (S j)`;
- every union `⋃ j ∈ J, PolyhedronOfForms (S j)` is a full subcomplex of `L`.

## Main declarations

- `Papers.arxiv_2303_06963.exists_unimodular_full_rat_subdivision`

## Source correspondence

- Section 5.1 preliminaries and Theorem 5.2 (, `main.tex:830-848`) —
  unimodular full rational triangulation machinery used in `CabrerMundici` to construct piecewise
  integral-affine `ℤ`-retractions onto star-shaped rational polyhedra.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_06963

section FareyUnimodularStep

open Geometry McNaughton

private lemma exists_farey_mediant_of_simplexDet_gt_one {n : ℕ} {σ : Finset (Fin n → ℝ)}
    (hcard : σ.card = n + 1) (hrat : ∀ v ∈ σ, v ∈ Set.range (ratToRealVec (n := n)))
    (hind : AffineIndependent ℝ ((↑) : σ → Fin n → ℝ)) (hdet : 1 < simplexDet σ) :
    ∃ (τ : Finset (Fin n → ℝ)) (qRat : Fin n → ℚ),
      τ ⊆ σ ∧ 2 ≤ τ.card ∧
      ratToRealVec qRat ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (Fin n → ℝ))) ∧
      ∀ {σ' : Finset (Fin n → ℝ)}, σ'.card = n + 1 →
        (∀ v ∈ σ', v ∈ Set.range (ratToRealVec (n := n))) →
        AffineIndependent ℝ ((↑) : σ' → Fin n → ℝ) → τ ⊆ σ' →
        ratToRealVec qRat ∉ σ' → ∀ w ∈ τ,
          simplexDet (insert (ratToRealVec qRat) (σ'.erase w)) < simplexDet σ' := by
  classical
  let e : Fin (n + 1) ≃ σ := (σ.equivFin.trans (finCongr hcard)).symm
  let u : Fin (n + 1) → Fin n → ℚ := fun i ↦ (hrat (e i).1 (e i).2).choose
  have hu_spec (i : Fin (n + 1)) : ratToRealVec (u i) = (e i).1 :=
    (hrat (e i).1 (e i).2).choose_spec
  have hu_inj : Function.Injective u := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    rw [← hu_spec i, ← hu_spec j, hij]
  have hσ_eq : Finset.univ.image (ratToRealVec ∘ u) = σ := by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, Function.comp_apply, true_and]
    constructor
    · rintro ⟨i, rfl⟩; rw [hu_spec i]; exact (e i).2
    · intro hv; refine ⟨e.symm ⟨v, hv⟩, ?_⟩
      rw [hu_spec]; simp
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j ↦ homogVec (u i) j
  have hdet_eq : simplexDet σ = M.det.natAbs := by
    rw [← hσ_eq]; exact simplexDet_eq_natAbs_det hu_inj
  let D : ℕ := M.det.natAbs
  have hD_gt1 : 1 < D := by dsimp only [D]; rw [← hdet_eq]; exact hdet
  have hD_pos : 0 < D := lt_trans zero_lt_one hD_gt1
  have hDZ_pos : (0 : ℤ) < (D : ℤ) := Int.natCast_pos.mpr hD_pos
  let sD : ℤ := if 0 < M.det then 1 else -1
  have hsD_det : sD * M.det = (D : ℤ) := by
    dsimp only [sD, D]
    split_ifs with h
    · rw [one_mul]; omega
    · rw [neg_one_mul]; omega
  let coeffOf (z : Fin (n + 1) → ℤ) : Fin (n + 1) → ℤ :=
    fun i ↦ sD * Matrix.vecMul z M.adjugate i
  have hcoeff_mul (z : Fin (n + 1) → ℤ) :
      Matrix.vecMul (coeffOf z) M = (D : ℤ) • z := by
    ext j
    have hvm : Matrix.vecMul (Matrix.vecMul z M.adjugate) M j = M.det * z j := by
      rw [Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one,
        Pi.smul_apply, smul_eq_mul]
    have hpull : Matrix.vecMul (coeffOf z) M j =
        sD * Matrix.vecMul (Matrix.vecMul z M.adjugate) M j := by
      change ∑ i : Fin (n + 1), (sD * Matrix.vecMul z M.adjugate i) * M i j =
        sD * ∑ i : Fin (n + 1), Matrix.vecMul z M.adjugate i * M i j
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hpull, hvm, ← mul_assoc, hsD_det, Pi.smul_apply, smul_eq_mul]
  let quoOf (z : Fin (n + 1) → ℤ) : Fin (n + 1) → ℤ := fun i ↦ coeffOf z i / (D : ℤ)
  let remOf (z : Fin (n + 1) → ℤ) : Fin (n + 1) → ℤ := fun i ↦ coeffOf z i % (D : ℤ)
  have hex_rem : ∃ k : Fin (n + 1), ∃ i : Fin (n + 1), remOf (Pi.single k 1) i ≠ 0 := by
    by_contra hnone; push Not at hnone
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun k i ↦ quoOf (Pi.single k 1) i
    have hBM : B * M = 1 := by
      ext k j
      let ek : Fin (n + 1) → ℤ := Pi.single k 1
      have hmul := congrFun (hcoeff_mul ek) j
      rw [Pi.smul_apply, smul_eq_mul] at hmul
      have hvec : (D : ℤ) * Matrix.vecMul (quoOf ek) M j = (D : ℤ) * ek j := by
        rw [← hmul]
        simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hce : (D : ℤ) * quoOf ek i + remOf ek i = coeffOf ek i :=
          Int.mul_ediv_add_emod _ _
        have hrem : remOf ek i = 0 := hnone k i
        rw [hrem, add_zero] at hce
        rw [← mul_assoc, hce]
      have hq : Matrix.vecMul (quoOf ek) M j = ek j :=
        mul_left_cancel₀ hDZ_pos.ne' hvec
      simpa only [Matrix.mul_apply, B, Matrix.of_apply, Matrix.vecMul, dotProduct,
        Matrix.one_apply, ek, Pi.single_apply, eq_comm] using hq
    have hdet1 := congrArg Matrix.det hBM
    rw [Matrix.det_mul, Matrix.det_one] at hdet1
    have hnat : B.det.natAbs * M.det.natAbs = 1 := by
      rw [← Int.natAbs_mul, hdet1]; decide
    have hd1 : M.det.natAbs = 1 := Nat.eq_one_of_mul_eq_one_left hnat
    exact absurd hd1 (Nat.ne_of_gt hD_gt1)
  obtain ⟨k₀, i₀, hi₀_ne⟩ := hex_rem
  let z₀ : Fin (n + 1) → ℤ := Pi.single k₀ 1
  let f : Fin (n + 1) → ℤ := quoOf z₀
  let r : Fin (n + 1) → ℤ := remOf z₀
  have hr_nn (i : Fin (n + 1)) : 0 ≤ r i := Int.emod_nonneg _ hDZ_pos.ne'
  have hr_lt (i : Fin (n + 1)) : r i < (D : ℤ) := Int.emod_lt_of_pos _ hDZ_pos
  have hi₀_pos : 0 < r i₀ := lt_of_le_of_ne (hr_nn i₀) (Ne.symm hi₀_ne)
  let z' : Fin (n + 1) → ℤ := fun j ↦ z₀ j - Matrix.vecMul f M j
  have hz'_rel (j : Fin (n + 1)) : (D : ℤ) * z' j = ∑ i : Fin (n + 1), r i * M i j := by
    have hmul := congrFun (hcoeff_mul z₀) j
    rw [Pi.smul_apply, smul_eq_mul] at hmul
    change (D : ℤ) * (z₀ j - Matrix.vecMul f M j) = _
    rw [mul_sub, ← hmul]
    simp only [Matrix.vecMul, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hce : (D : ℤ) * f i + r i = coeffOf z₀ i := Int.mul_ediv_add_emod _ _
    change coeffOf z₀ i * M i j - (D : ℤ) * (f i * M i j) = r i * M i j
    rw [← hce]; ring
  let I : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ 0 < r i
  have hi₀_I : i₀ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_pos⟩
  have hI_card : 2 ≤ I.card := by
    by_contra hlt
    have hle1 : I.card ≤ 1 := Nat.le_of_lt_succ (Nat.not_le.mp hlt)
    have hpos1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨i₀, hi₀_I⟩
    have hcard1 : I.card = 1 := Nat.le_antisymm hle1 hpos1
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
    have hai₀ : i₀ = a := Finset.mem_singleton.mp (ha ▸ hi₀_I)
    subst hai₀
    have hr_other : ∀ i : Fin (n + 1), i ≠ i₀ → r i = 0 := fun i hi ↦ by
      by_contra hne
      have hp : 0 < r i := lt_of_le_of_ne (hr_nn i) (Ne.symm hne)
      have hmem : i ∈ ({i₀} : Finset (Fin (n + 1))) :=
        ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩
      exact hi (Finset.mem_singleton.mp hmem)
    have hrel_j (j : Fin (n + 1)) : (D : ℤ) * z' j = r i₀ * M i₀ j := by
      rw [hz'_rel j]
      exact Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hr_other i hi, zero_mul])
        (fun h' ↦ False.elim (h' (Finset.mem_univ i₀)))
    have hnat_j (j : Fin (n + 1)) : D * (z' j).natAbs = (r i₀).natAbs * (M i₀ j).natAbs := by
      have h := congrArg Int.natAbs (hrel_j j)
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
    have hgcd : D * Finset.univ.gcd (fun j ↦ (z' j).natAbs) = (r i₀).natAbs := by
      have h1 : Finset.univ.gcd (fun j ↦ D * (z' j).natAbs) =
          Finset.univ.gcd (fun j ↦ (r i₀).natAbs * (M i₀ j).natAbs) :=
        Finset.gcd_congr rfl fun j _ ↦ hnat_j j
      rw [Finset.gcd_mul_left, Finset.gcd_mul_left] at h1
      have hm1 : Finset.univ.gcd (fun j ↦ (M i₀ j).natAbs) = 1 := gcd_homogVec_eq_one (u i₀)
      simpa only [normalize_eq, hm1, mul_one] using h1
    have hdvd : D ∣ (r i₀).natAbs := ⟨Finset.univ.gcd fun j ↦ (z' j).natAbs, hgcd.symm⟩
    have hr_abs_pos : 0 < (r i₀).natAbs := Int.natAbs_pos.mpr hi₀_pos.ne'
    have hr_abs_lt : (r i₀).natAbs < D := by
      have hltZ := hr_lt i₀
      omega
    have hle_dvd := Nat.le_of_dvd hr_abs_pos hdvd
    omega
  have hz'_last_pos : 0 < z' (Fin.last n) := by
    have hmul := hz'_rel (Fin.last n)
    have hterm_nn (i : Fin (n + 1)) : 0 ≤ r i * M i (Fin.last n) :=
      mul_nonneg (hr_nn i) (homogVec_last_pos (u i)).le
    have hterm_pos : 0 < r i₀ * M i₀ (Fin.last n) :=
      mul_pos hi₀_pos (homogVec_last_pos (u i₀))
    have hsum_pos : 0 < ∑ i : Fin (n + 1), r i * M i (Fin.last n) :=
      lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ i₀))
    rw [← hmul] at hsum_pos
    exact pos_of_mul_pos_right hsum_pos hDZ_pos.le
  let g : ℕ := Finset.univ.gcd fun k : Fin (n + 1) ↦ (z' k).natAbs
  have hg_dvd_last : g ∣ (z' (Fin.last n)).natAbs :=
    Finset.gcd_dvd (Finset.mem_univ (Fin.last n))
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_last (Int.natAbs_pos.mpr hz'_last_pos.ne')
  let qRat : Fin n → ℚ := fun j ↦ (z' j.castSucc : ℚ) / (z' (Fin.last n) : ℚ)
  let w : Fin (n + 1) → ℤ := fun k ↦ z' k / (g : ℤ)
  have hw_mul (k : Fin (n + 1)) : (g : ℤ) * w k = z' k :=
    Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ k)))
  have hw_eq_homog : homogVec qRat = w := by
    refine (eq_homogVec (q := qRat) (w := w) ?_ ?_ ?_).symm
    · exact pos_of_mul_pos_right (hw_mul (Fin.last n) ▸ hz'_last_pos) (Int.natCast_nonneg g)
    · intro i
      have h1 := congrArg (Int.cast (R := ℚ)) (hw_mul i.castSucc)
      have h2 := congrArg (Int.cast (R := ℚ)) (hw_mul (Fin.last n))
      have hg_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      have hwl_ne : (w (Fin.last n) : ℚ) ≠ 0 := by
        intro h0; push_cast at h2; rw [h0, mul_zero] at h2
        exact (Int.cast_ne_zero (α := ℚ)).mpr hz'_last_pos.ne' h2.symm
      rw [div_eq_iff hwl_ne]
      dsimp only [qRat]
      have hzl_ne : (z' (Fin.last n) : ℚ) ≠ 0 :=
        (Int.cast_ne_zero (α := ℚ)).mpr hz'_last_pos.ne'
      apply mul_left_cancel₀ hg_ne
      push_cast at h1 h2
      calc (g : ℚ) * (w i.castSucc : ℚ) = (z' i.castSucc : ℚ) := h1
        _ = ((z' i.castSucc : ℚ) / (z' (Fin.last n) : ℚ)) * (z' (Fin.last n) : ℚ) := by
            rw [div_mul_cancel₀ _ hzl_ne]
        _ = (g : ℚ) *
              (((z' i.castSucc : ℚ) / (z' (Fin.last n) : ℚ)) * (w (Fin.last n) : ℚ)) := by
            rw [← h2]; ring
    · have hmul_abs (k : Fin (n + 1)) : g * (w k).natAbs = (z' k).natAbs := by
        rw [← Int.natAbs_natCast g, ← Int.natAbs_mul, hw_mul k]
      have hgcd : g * Finset.univ.gcd (fun k ↦ (w k).natAbs) = g * 1 := by
        rw [← normalize_eq g, ← Finset.gcd_mul_left]
        simp_rw [hmul_abs]
        simp [g]
      exact Nat.eq_of_mul_eq_mul_left hg_pos hgcd
  have hg_homogVec (k : Fin (n + 1)) : (g : ℤ) * homogVec qRat k = z' k := by
    rw [hw_eq_homog, hw_mul]
  let τ : Finset (Fin n → ℝ) := I.image fun i ↦ ratToRealVec (u i)
  have hτ_sub : τ ⊆ σ := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    rw [hu_spec i]; exact (e i).2
  have hτ_card : 2 ≤ τ.card := by
    dsimp only [τ]
    rw [Finset.card_image_of_injective I fun a b h ↦ hu_inj (ratToRealVec_injective n h)]
    exact hI_card
  have hq_int : ratToRealVec qRat ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (Fin n → ℝ))) := by
    let pI : I → Fin n → ℝ := fun i ↦ ratToRealVec (u i.1)
    have hpI_range : Set.range pI = (τ : Set (Fin n → ℝ)) := by
      ext v; simp [pI, τ]
    have hpI_ind : AffineIndependent ℝ pI := by
      let fI : I → σ := fun i ↦
        ⟨ratToRealVec (u i.1), hτ_sub (Finset.mem_image_of_mem _ i.2)⟩
      have hfI_inj : Function.Injective fI := fun i j hij ↦
        Subtype.ext (hu_inj (ratToRealVec_injective n (congrArg Subtype.val hij)))
      exact hind.comp_embedding ⟨fI, hfI_inj⟩
    rw [← hpI_range, hpI_ind.mem_intrinsicInterior_convexHull_iff]
    let denom : ℝ := (D : ℝ) * (z' (Fin.last n) : ℝ)
    have hdenom_pos : 0 < denom := mul_pos (Nat.cast_pos.mpr hD_pos) (Int.cast_pos.mpr hz'_last_pos)
    let μ : I → ℝ := fun i ↦ ((r i.1 : ℝ) * (M i.1 (Fin.last n) : ℝ)) / denom
    have hsum_div_eq (g : I → ℝ) : (∑ i : I, g i / denom) = (∑ i : I, g i) / denom := by
      simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, ← div_eq_mul_inv]
    refine ⟨μ, fun i ↦ ?_, ?_, ?_⟩
    · have hi_pos : 0 < r i.1 := (Finset.mem_filter.mp i.2).2
      exact div_pos (mul_pos (Int.cast_pos.mpr hi_pos)
        (Int.cast_pos.mpr (homogVec_last_pos (u i.1)))) hdenom_pos
    · have hsum_I : ∑ i : I, (r i.1 : ℝ) * (M i.1 (Fin.last n) : ℝ) =
          ∑ i : Fin (n + 1), (r i : ℝ) * (M i (Fin.last n) : ℝ) := by
        rw [Finset.sum_coe_sort I fun i ↦ (r i : ℝ) * (M i (Fin.last n) : ℝ)]
        exact Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by
          have hr0 : r i = 0 := by
            have hle : r i ≤ 0 := by
              by_contra hlt
              exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_not_ge hlt⟩)
            exact le_antisymm hle (hr_nn i)
          simp [hr0]
      have hmul_R : denom = ∑ i : Fin (n + 1), (r i : ℝ) * (M i (Fin.last n) : ℝ) := by
        have hz := congrArg (Int.cast (R := ℝ)) (hz'_rel (Fin.last n))
        simpa only [denom, Int.cast_mul, Int.cast_natCast, Int.cast_sum] using hz
      dsimp only [μ]
      rw [hsum_div_eq, hsum_I, ← hmul_R, div_self hdenom_pos.ne']
    · have hsum_I_wt : ∑ i : I, μ i = 1 := by
        have hsum_I : ∑ i : I, (r i.1 : ℝ) * (M i.1 (Fin.last n) : ℝ) = denom := by
          rw [Finset.sum_coe_sort I fun i ↦ (r i : ℝ) * (M i (Fin.last n) : ℝ)]
          have hz := congrArg (Int.cast (R := ℝ)) (hz'_rel (Fin.last n))
          have hs : ∑ i : Fin (n + 1), (r i : ℝ) * (M i (Fin.last n) : ℝ) =
              ∑ i ∈ I, (r i : ℝ) * (M i (Fin.last n) : ℝ) :=
            (Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by
              have hr0 : r i = 0 := le_antisymm (not_lt.mp fun hp ↦ hi
                (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)) (hr_nn i)
              simp [hr0]).symm
          rw [← hs]
          simpa only [denom, Int.cast_mul, Int.cast_natCast, Int.cast_sum] using hz.symm
        dsimp only [μ]; rw [hsum_div_eq, hsum_I, div_self hdenom_pos.ne']
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum_I_wt]
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pI, ratToRealVec_apply]
      have hcoord (i : Fin (n + 1)) :
          (M i (Fin.last n) : ℝ) * (u i j : ℝ) = (M i j.castSucc : ℝ) := by
        have hdiv := congrArg (Rat.cast (K := ℝ)) (homogVec_castSucc_div (u i) j)
        push_cast at hdiv
        have hne : (homogVec (u i) (Fin.last n) : ℝ) ≠ 0 :=
          (Int.cast_pos.mpr (homogVec_last_pos (u i))).ne'
        rw [div_eq_iff hne] at hdiv
        exact (mul_comm _ _).trans hdiv.symm
      have hterm (i : I) :
          μ i * (u i.1 j : ℝ) = ((r i.1 : ℝ) * (M i.1 j.castSucc : ℝ)) / denom := by
        dsimp only [μ]; rw [div_mul_eq_mul_div, mul_assoc, hcoord i.1]
      simp_rw [hterm]
      rw [hsum_div_eq]
      rw [Finset.sum_coe_sort I fun i ↦ (r i : ℝ) * (M i j.castSucc : ℝ)]
      have hsum_all : ∑ i ∈ I, (r i : ℝ) * (M i j.castSucc : ℝ) =
          ∑ i : Fin (n + 1), (r i : ℝ) * (M i j.castSucc : ℝ) :=
        Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by
          have hr0 : r i = 0 := le_antisymm (not_lt.mp fun hp ↦ hi
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)) (hr_nn i)
          simp [hr0]
      have hz := congrArg (Int.cast (R := ℝ)) (hz'_rel j.castSucc)
      push_cast at hz
      rw [hsum_all, ← hz]
      have hdz : (D : ℝ) * (z' j.castSucc : ℝ) / ((D : ℝ) * (z' (Fin.last n) : ℝ)) =
          (z' j.castSucc : ℝ) / (z' (Fin.last n) : ℝ) := by
        have hdne : (D : ℝ) ≠ 0 := (Nat.cast_pos.mpr hD_pos).ne'
        field_simp [hdne]
      simpa only [denom, qRat, Rat.cast_div, Rat.cast_intCast] using hdz
  refine ⟨τ, qRat, hτ_sub, hτ_card, hq_int, ?_⟩
  intro σ' hσ'_card hσ'_rat hσ'_ind hτσ' hq_not_σ' w hw
  let e' : Fin (n + 1) ≃ σ' := (σ'.equivFin.trans (finCongr hσ'_card)).symm
  let u' : Fin (n + 1) → Fin n → ℚ := fun i ↦ (hσ'_rat (e' i).1 (e' i).2).choose
  have hu'_spec (i : Fin (n + 1)) : ratToRealVec (u' i) = (e' i).1 :=
    (hσ'_rat (e' i).1 (e' i).2).choose_spec
  have hu'_inj : Function.Injective u' := by
    intro i j hij; apply e'.injective; apply Subtype.ext
    rw [← hu'_spec i, ← hu'_spec j, hij]
  have hσ'_eq : Finset.univ.image (ratToRealVec ∘ u') = σ' := by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, Function.comp_apply, true_and]
    constructor
    · rintro ⟨i, rfl⟩; rw [hu'_spec i]; exact (e' i).2
    · intro hv; refine ⟨e'.symm ⟨v, hv⟩, ?_⟩; rw [hu'_spec]; simp
  let k_w : Fin (n + 1) := e'.symm ⟨w, hτσ' hw⟩
  let u'' : Fin (n + 1) → Fin n → ℚ := Function.update u' k_w qRat
  have hu''_inj : Function.Injective u'' := by
    intro i j hij
    by_cases hi : i = k_w <;> by_cases hj : j = k_w
    · exact hi.trans hj.symm
    · subst hi
      simp only [u'', Function.update_self, Function.update_of_ne hj] at hij
      have hq_mem : ratToRealVec qRat ∈ σ' := by
        rw [hij, hu'_spec j]; exact (e' j).2
      exact False.elim (hq_not_σ' hq_mem)
    · subst hj
      simp only [u'', Function.update_self, Function.update_of_ne hi] at hij
      have hq_mem : ratToRealVec qRat ∈ σ' := by
        rw [← hij, hu'_spec i]; exact (e' i).2
      exact False.elim (hq_not_σ' hq_mem)
    · simp only [u'', Function.update_of_ne hi, Function.update_of_ne hj] at hij
      exact hu'_inj hij
  have hchild_eq : Finset.univ.image (ratToRealVec ∘ u'') =
      insert (ratToRealVec qRat) (σ'.erase w) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, Function.comp_apply, true_and,
      Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i = k_w
      · subst hi; simp [u'']
      · right
        dsimp only [u'']
        rw [Function.update_of_ne hi, hu'_spec i]
        refine ⟨fun heq ↦ hi (e'.injective (Subtype.ext ?_)), (e' i).2⟩
        simpa [k_w] using heq
    · rintro (rfl | ⟨hvw, hvσ'⟩)
      · exact ⟨k_w, by simp [u'']⟩
      · refine ⟨e'.symm ⟨v, hvσ'⟩, ?_⟩
        have hne : e'.symm ⟨v, hvσ'⟩ ≠ k_w := fun heq ↦
          hvw (congrArg Subtype.val (e'.symm.injective (heq.trans rfl)))
        dsimp only [u'']
        rw [Function.update_of_ne hne, hu'_spec]; simp
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j ↦ homogVec (u' i) j
  let M'' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j ↦ homogVec (u'' i) j
  have hM'_det : simplexDet σ' = M'.det.natAbs := by
    rw [← hσ'_eq]; exact simplexDet_eq_natAbs_det hu'_inj
  have hM''_det : simplexDet (insert (ratToRealVec qRat) (σ'.erase w)) = M''.det.natAbs := by
    rw [← hchild_eq]; exact simplexDet_eq_natAbs_det hu''_inj
  have hM''_upd : M'' = M'.updateRow k_w (homogVec qRat) := by
    ext i j
    by_cases hi : i = k_w
    · subst hi; simp [M'', u'', Matrix.updateRow_self]
    · simp [M'', M', u'', Function.update_of_ne hi, Matrix.updateRow_ne hi]
  obtain ⟨i_w, hi_w_I, hi_w_eq⟩ := Finset.mem_image.mp hw
  let idx : I → Fin (n + 1) := fun i ↦
    e'.symm ⟨ratToRealVec (u i.1), hτσ' (Finset.mem_image_of_mem _ i.2)⟩
  have hidx_inj : Function.Injective idx := fun i j hij ↦ by
    have h1 := congrArg (fun k ↦ (e' k).1) hij
    simp only [idx, Equiv.apply_symm_apply] at h1
    exact Subtype.ext (hu_inj (ratToRealVec_injective n h1))
  have hM'_idx (i : I) : M' (idx i) = M i.1 := by
    have hu_eq : u' (idx i) = u i.1 := by
      apply ratToRealVec_injective n
      rw [hu'_spec (idx i)]
      simp [idx]
    ext j; simp [M', M, hu_eq]
  let c' : Fin (n + 1) → ℤ := fun k ↦ if h : ∃ i : I, idx i = k then r h.choose.1 else 0
  have hc'_kw : c' k_w = r i_w := by
    let iw_sub : I := ⟨i_w, hi_w_I⟩
    have hex_iw : idx iw_sub = k_w := by
      apply e'.injective; apply Subtype.ext
      simp only [idx, k_w, Equiv.apply_symm_apply]; exact hi_w_eq
    dsimp only [c']
    split_ifs with hex
    · rw [hidx_inj (hex.choose_spec.trans hex_iw.symm)]
    · exact absurd ⟨iw_sub, hex_iw⟩ hex
  have hsum_c' : (∑ k : Fin (n + 1), c' k • M' k) = (D : ℤ) • z' := by
    have hsum_I : ∑ i : I, r i.1 • M i.1 = (D : ℤ) • z' := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hz'_rel j, Finset.sum_coe_sort I fun i ↦ r i * M i j]
      exact Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by
        have hr0 : r i = 0 := le_antisymm (not_lt.mp fun hp ↦ hi
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)) (hr_nn i)
        rw [hr0, zero_mul]
    rw [← hsum_I]
    have hbij : ∑ k : Fin (n + 1), c' k • M' k =
        ∑ k ∈ (Finset.univ : Finset I).image idx, c' k • M' k := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      intro k _ hk
      have hnex : ¬ ∃ i : I, idx i = k := fun ⟨i, hi⟩ ↦
        hk (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      have hzero : c' k = 0 := by dsimp only [c']; split_ifs; rfl
      rw [hzero, zero_smul]
    rw [hbij, Finset.sum_image (fun a _ b _ hab ↦ hidx_inj hab)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc_eq : c' (idx i) = r i.1 := by
      dsimp only [c']; split_ifs with hex
      · rw [hidx_inj hex.choose_spec]
      · exact absurd ⟨i, rfl⟩ hex
    rw [hc_eq, hM'_idx i]
  have hdet_rel : ((g : ℤ) * (D : ℤ)) * M''.det = r i_w * M'.det := by
    have h1 : ((g : ℤ) * (D : ℤ)) * M''.det =
        (M'.updateRow k_w (((g : ℤ) * (D : ℤ)) • homogVec qRat)).det := by
      rw [hM''_upd, Matrix.det_updateRow_smul]
    have hrow : ((g : ℤ) * (D : ℤ)) • homogVec qRat = (D : ℤ) • z' := by
      ext j; simp only [Pi.smul_apply, smul_eq_mul]
      calc (g : ℤ) * (D : ℤ) * homogVec qRat j
        _ = (D : ℤ) * ((g : ℤ) * homogVec qRat j) := by ring
        _ = (D : ℤ) * z' j := by rw [hg_homogVec j]
    rw [h1, hrow, ← hsum_c', Matrix.det_updateRow_sum, smul_eq_mul, hc'_kw]
  have hnat_rel : g * D * simplexDet (insert (ratToRealVec qRat) (σ'.erase w)) =
      (r i_w).natAbs * simplexDet σ' := by
    have h := congrArg Int.natAbs hdet_rel
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h
    rwa [hM'_det, hM''_det]
  have hσ'_pos : 0 < simplexDet σ' := simplexDet_pos_of_affineIndependent hσ'_card hσ'_rat hσ'_ind
  have hriw_lt : (r i_w).natAbs < D := by
    have h1 := hr_lt i_w; have h0 := hr_nn i_w; omega
  have hmul_le : D * simplexDet (insert (ratToRealVec qRat) (σ'.erase w)) ≤
      g * D * simplexDet (insert (ratToRealVec qRat) (σ'.erase w)) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left D hg_pos)
  have hmul_lt : D * simplexDet (insert (ratToRealVec qRat) (σ'.erase w)) < D * simplexDet σ' :=
    lt_of_le_of_lt (hmul_le.trans_eq hnat_rel) (Nat.mul_lt_mul_of_pos_right hriw_lt hσ'_pos)
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

private noncomputable def fullSimplices {n : ℕ} (K : SimplicialComplex ℝ (Fin n → ℝ))
    (hK_fin : K.faces.Finite) : Finset (Finset (Fin n → ℝ)) :=
  hK_fin.toFinset.filter fun σ ↦ σ.card = n + 1

private lemma mem_fullSimplices {n : ℕ} {K : SimplicialComplex ℝ (Fin n → ℝ)}
    {hK_fin : K.faces.Finite} {σ : Finset (Fin n → ℝ)} :
    σ ∈ fullSimplices K hK_fin ↔ σ ∈ K.faces ∧ σ.card = n + 1 := by
  simp [fullSimplices]

private noncomputable def detMultiset {n : ℕ} (K : SimplicialComplex ℝ (Fin n → ℝ))
    (hK_fin : K.faces.Finite) : Multiset ℕ :=
  (fullSimplices K hK_fin).val.map simplexDet

private structure SubdivInv {n : ℕ} {ι : Type*} (S : ι → Finset (IntAffineForm n))
    (L₀ K : SimplicialComplex ℝ (Fin n → ℝ)) : Prop where
  fin : K.faces.Finite
  space_eq : K.space = unitCube n
  rat_verts : K.vertices ⊆ Set.range (ratToRealVec (n := n))
  subdiv : ∀ s ∈ K.faces, ∃ t ∈ L₀.faces,
    convexHull ℝ (s : Set (Fin n → ℝ)) ⊆ convexHull ℝ (t : Set (Fin n → ℝ))
  compat : ∀ s ∈ K.faces, ∀ j : ι,
    (intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ))) ∩ PolyhedronOfForms (S j)).Nonempty →
    convexHull ℝ (s : Set (Fin n → ℝ)) ⊆ PolyhedronOfForms (S j)

private lemma stellarComplex_subdivInv {n : ℕ} {ι : Type*} (S : ι → Finset (IntAffineForm n))
    {L₀ K : SimplicialComplex ℝ (Fin n → ℝ)} (hK : SubdivInv S L₀ K)
    {τ : Finset (Fin n → ℝ)} (hτ : τ ∈ K.faces) (hcard : 2 ≤ τ.card)
    {qRat : Fin n → ℚ}
    (hq : ratToRealVec qRat ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (Fin n → ℝ)))) :
    SubdivInv S L₀ (stellarComplex K hτ hcard hq) := by
  refine ⟨finite_faces_stellarComplex K hK.fin hτ hcard hq,
    (space_stellarComplex K hτ hcard hq).trans hK.space_eq, fun v hv ↦ ?_, fun s hs ↦ ?_,
    stellarComplex_compat S K hK.compat hτ hcard hq⟩
  · rcases vertices_stellarComplex_subset K hτ hcard hq hv with rfl | hvK
    · exact ⟨qRat, rfl⟩
    · exact hK.rat_verts hvK
  · obtain ⟨F, hF, hsF⟩ := stellarComplex_convexHull_subset K hτ hcard hq hs
    obtain ⟨t, ht, hFt⟩ := hK.subdiv F hF
    exact ⟨t, ht, hsF.trans hFt⟩

private lemma exists_unimodular_of_subdivInv {n : ℕ} {ι : Type*}
    (S : ι → Finset (IntAffineForm n)) (L₀ : SimplicialComplex ℝ (Fin n → ℝ)) :
    ∀ M : Multiset ℕ, ∀ K : SimplicialComplex ℝ (Fin n → ℝ), ∀ hK : SubdivInv S L₀ K,
      detMultiset K hK.fin = M →
      ∃ K' : SimplicialComplex ℝ (Fin n → ℝ), ∃ hK' : SubdivInv S L₀ K',
        ∀ σ ∈ fullSimplices K' hK'.fin, simplexDet σ = 1 := by
  intro M
  refine Multiset.wellFounded_isDershowitzMannaLT.induction
    (C := fun M ↦ ∀ K : SimplicialComplex ℝ (Fin n → ℝ), ∀ hK : SubdivInv S L₀ K,
      detMultiset K hK.fin = M →
      ∃ K' : SimplicialComplex ℝ (Fin n → ℝ), ∃ hK' : SubdivInv S L₀ K',
        ∀ σ ∈ fullSimplices K' hK'.fin, simplexDet σ = 1) M
    fun M ih K hK hM_eq ↦ ?_
  classical
  by_cases hall : ∀ σ ∈ fullSimplices K hK.fin, simplexDet σ ≤ 1
  · refine ⟨K, hK, fun σ hσ ↦ ?_⟩
    obtain ⟨hσ_faces, hσ_card⟩ := mem_fullSimplices.mp hσ
    have hσ_rat : ∀ v ∈ σ, v ∈ Set.range (ratToRealVec (n := n)) := fun v hv ↦
      hK.rat_verts (K.down_closed hσ_faces (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v))
    have hpos := simplexDet_pos_of_affineIndependent hσ_card hσ_rat (K.indep hσ_faces)
    exact Nat.le_antisymm (hall σ hσ) hpos
  · push Not at hall
    obtain ⟨σ, hσ_mem, hσ_gt⟩ := hall
    obtain ⟨hσ_faces, hσ_card⟩ := mem_fullSimplices.mp hσ_mem
    have hσ_rat : ∀ v ∈ σ, v ∈ Set.range (ratToRealVec (n := n)) := fun v hv ↦
      hK.rat_verts (K.down_closed hσ_faces (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v))
    obtain ⟨τ, qRat, hτσ, hτ_card, hq_int, hstep⟩ :=
      exists_farey_mediant_of_simplexDet_gt_one hσ_card hσ_rat (K.indep hσ_faces) hσ_gt
    have hτ_ne : τ.Nonempty := Finset.card_pos.mp (by omega)
    have hτ_faces : τ ∈ K.faces := K.down_closed hσ_faces hτσ hτ_ne
    let K' := stellarComplex K hτ_faces hτ_card hq_int
    have hK' : SubdivInv S L₀ K' := stellarComplex_subdivInv S hK hτ_faces hτ_card hq_int
    let q := ratToRealVec qRat
    have hq_not_K : ∀ F ∈ K.faces, q ∉ F :=
      fun F hF ↦ not_mem_faces_of_mem_intrinsicInterior K hτ_faces hτ_card hq_int hF
    let A := (fullSimplices K hK.fin).filter fun s ↦ ¬ τ ⊆ s
    let B := (fullSimplices K hK.fin).filter fun s ↦ τ ⊆ s
    let B' : Finset (Finset (Fin n → ℝ)) :=
      (B ×ˢ τ).image fun p ↦ insert q (p.1.erase p.2)
    have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun s hsA hsB ↦
      (Finset.mem_filter.mp hsA).2 (Finset.mem_filter.mp hsB).2
    have hAB_eq : fullSimplices K hK.fin = A ∪ B := by
      ext s; simp only [A, B, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ (em (τ ⊆ s)).elim (fun ht ↦ Or.inr ⟨h, ht⟩) (fun hnt ↦ Or.inl ⟨h, hnt⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hAB'_disj : Disjoint A B' := by
      refine Finset.disjoint_left.mpr fun s hsA hsB' ↦ ?_
      have hsK : s ∈ K.faces := (mem_fullSimplices.mp (Finset.mem_filter.mp hsA).1).1
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hsB'
      exact hq_not_K _ hsK (Finset.mem_insert_self _ _)
    have hAB'_eq : fullSimplices K' hK'.fin = A ∪ B' := by
      ext s'
      rw [mem_fullSimplices, Finset.mem_union]
      constructor
      · rintro ⟨hs', hs'_card⟩
        rw [mem_stellarComplex_faces, stellarFaces_def] at hs'
        rcases hs'.2 with ⟨_, hs'K, hnt⟩ | ⟨hqs', hnt, huK⟩
        · exact Or.inl (Finset.mem_filter.mpr ⟨mem_fullSimplices.mpr ⟨hs'K, hs'_card⟩, hnt⟩)
        · right
          have hq_not_u : q ∉ (s'.erase q) ∪ τ := hq_not_K _ huK
          have he_card : (s'.erase q).card = n := by
            rw [Finset.card_erase_of_mem hqs', hs'_card]; simp
          obtain ⟨w, hwτ, hw_not⟩ : ∃ w ∈ τ, w ∉ s'.erase q := by
            by_contra hall'; push Not at hall'; exact hnt hall'
          have hsub_u : insert w (s'.erase q) ⊆ (s'.erase q) ∪ τ :=
            Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ hwτ, Finset.subset_union_left⟩
          have hu_le : ((s'.erase q) ∪ τ).card ≤ n + 1 := by
            have h_ind : AffineIndependent ℝ ((↑) : ((s'.erase q) ∪ τ : Finset _) → Fin n → ℝ) :=
              K.indep huK
            have hle := h_ind.card_le_finrank_succ
            rw [Fintype.card_coe] at hle
            exact hle.trans (Nat.add_le_add_right ((Submodule.finrank_le _).trans_eq
              (Module.finrank_fin_fun ℝ)) 1)
          have hins_card : (insert w (s'.erase q)).card = n + 1 := by
            rw [Finset.card_insert_of_notMem hw_not, he_card]
          have hu_card : ((s'.erase q) ∪ τ).card = n + 1 :=
            le_antisymm hu_le (hins_card ▸ Finset.card_le_card hsub_u)
          have hs'_er_eq : s'.erase q = ((s'.erase q) ∪ τ).erase w := by
            have hsub1 : s'.erase q ⊆ ((s'.erase q) ∪ τ).erase w :=
              Finset.subset_erase.mpr ⟨Finset.subset_union_left, hw_not⟩
            have hc1 : (((s'.erase q) ∪ τ).erase w).card = n := by
              rw [Finset.card_erase_of_mem (Finset.mem_union_right _ hwτ), hu_card]; simp
            exact Finset.eq_of_subset_of_card_le hsub1 (by rw [hc1, he_card])
          have hs'_eq : s' = insert q (((s'.erase q) ∪ τ).erase w) := by
            rw [← hs'_er_eq, Finset.insert_erase hqs']
          exact Finset.mem_image.mpr ⟨((s'.erase q) ∪ τ, w),
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
              ⟨mem_fullSimplices.mpr ⟨huK, hu_card⟩, Finset.subset_union_right⟩, hwτ⟩,
            hs'_eq.symm⟩
      · rintro (hA | hsB')
        · obtain ⟨hs'_full, hnt⟩ := Finset.mem_filter.mp hA
          obtain ⟨hs'K, hs'_card⟩ := mem_fullSimplices.mp hs'_full
          refine ⟨?_, hs'_card⟩
          rw [mem_stellarComplex_faces, stellarFaces_def]
          exact ⟨K.nonempty_of_mem_faces hs'K, Or.inl ⟨hq_not_K s' hs'K, hs'K, hnt⟩⟩
        · obtain ⟨⟨s, w⟩, hsw, rfl⟩ := Finset.mem_image.mp hsB'
          obtain ⟨hs_full, hτs⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hsw).1
          obtain ⟨hsK, hs_card⟩ := mem_fullSimplices.mp hs_full
          have hwτ : w ∈ τ := (Finset.mem_product.mp hsw).2
          have hq_not_s : q ∉ s := hq_not_K s hsK
          have hq_not_er : q ∉ s.erase w := fun hmem ↦ hq_not_s (Finset.mem_of_mem_erase hmem)
          have hser : (insert q (s.erase w)).erase q = s.erase w :=
            Finset.erase_insert hq_not_er
          refine ⟨?_, ?_⟩
          · rw [mem_stellarComplex_faces, stellarFaces_def]
            refine ⟨⟨q, Finset.mem_insert_self _ _⟩, Or.inr ⟨Finset.mem_insert_self _ _, ?_, ?_⟩⟩
            · rw [hser]; exact fun hsub ↦ Finset.notMem_erase w s (hsub hwτ)
            · rw [hser]
              have hu : (s.erase w) ∪ τ = s := by
                ext y; simp only [Finset.mem_union, Finset.mem_erase]
                exact ⟨fun h ↦ h.elim And.right (fun hy ↦ hτs hy),
                  fun hy ↦ if heq : y = w then Or.inr (heq ▸ hwτ) else Or.inl ⟨heq, hy⟩⟩
              rwa [hu]
          · rw [Finset.card_insert_of_notMem hq_not_er,
              Finset.card_erase_of_mem (hτs hwτ), hs_card]
            simp
    let X := A.val.map simplexDet
    let Y := B'.val.map simplexDet
    let Z := B.val.map simplexDet
    have hAB_val : (A ∪ B).val = A.val + B.val := by
      rw [← Finset.disjUnion_eq_union A B hAB_disj]; rfl
    have hAB'_val : (A ∪ B').val = A.val + B'.val := by
      rw [← Finset.disjUnion_eq_union A B' hAB'_disj]; rfl
    have hM_split : M = X + Z := by
      rw [← hM_eq, detMultiset, hAB_eq, hAB_val, Multiset.map_add]
    have hM'_split : detMultiset K' hK'.fin = X + Y := by
      rw [detMultiset, hAB'_eq, hAB'_val, Multiset.map_add]
    have hZ_ne : Z ≠ 0 := by
      intro h0
      have hB_mem : σ ∈ B := Finset.mem_filter.mpr ⟨hσ_mem, hτσ⟩
      have hmem_Z : simplexDet σ ∈ Z := Multiset.mem_map.mpr ⟨σ, hB_mem, rfl⟩
      rw [h0] at hmem_Z
      exact Multiset.notMem_zero _ hmem_Z
    have hYZ : ∀ y ∈ Y, ∃ z ∈ Z, y < z := by
      intro y hy
      obtain ⟨s', hs'B', rfl⟩ := Multiset.mem_map.mp hy
      obtain ⟨⟨s, w⟩, hsw, rfl⟩ := Finset.mem_image.mp hs'B'
      obtain ⟨hs_full, hτs⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hsw).1
      obtain ⟨hsK, hs_card⟩ := mem_fullSimplices.mp hs_full
      have hwτ : w ∈ τ := (Finset.mem_product.mp hsw).2
      have hs_rat : ∀ v ∈ s, v ∈ Set.range (ratToRealVec (n := n)) := fun v hv ↦
        hK.rat_verts (K.down_closed hsK (Finset.singleton_subset_iff.mpr hv)
          (Finset.singleton_nonempty v))
      refine ⟨simplexDet s, Multiset.mem_map.mpr
        ⟨s, Finset.mem_filter.mpr ⟨hs_full, hτs⟩, rfl⟩,
        hstep hs_card hs_rat (K.indep hsK) hτs (hq_not_K s hsK) w hwτ⟩
    have hlt_DM : Multiset.IsDershowitzMannaLT (detMultiset K' hK'.fin) M :=
      ⟨X, Y, Z, hZ_ne, hM'_split, hM_split, hYZ⟩
    exact ih (detMultiset K' hK'.fin) hlt_DM K' hK' rfl

/-- **Farey stellar unimodularization**: for every finite family `S : ι → Finset (IntAffineForm n)`
of integral affine polyhedra, there exists a finite rational simplicial complex `L` on
`unitCube n` such that:
1. every `(n + 1)`-simplex of `L` is unimodular (`simplexDet σ = 1`);
2. every face extends to an `(n + 1)`-simplex;
3. `L` is compatible with every `PolyhedronOfForms (S j)`;
4. every union `P = ⋃ j ∈ J, PolyhedronOfForms (S j)` is a full subcomplex of `L`. -/
theorem exists_unimodular_full_rat_subdivision {n : ℕ} {ι : Type*} [Finite ι]
    (S : ι → Finset (IntAffineForm n)) :
    ∃ L : SimplicialComplex ℝ (Fin n → ℝ), L.faces.Finite ∧ L.space = unitCube n ∧
      L.vertices ⊆ Set.range (ratToRealVec (n := n)) ∧
      (∀ τ ∈ L.faces, ∃ σ ∈ L.faces, τ ⊆ σ ∧ σ.card = n + 1) ∧
      (∀ σ ∈ L.faces, σ.card = n + 1 → simplexDet σ = 1) ∧
      (∀ s ∈ L.faces, ∀ j : ι,
        (intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ))) ∩
          PolyhedronOfForms (S j)).Nonempty →
        convexHull ℝ (s : Set (Fin n → ℝ)) ⊆ PolyhedronOfForms (S j)) ∧
      (∀ J : Set ι, let P : Set (Fin n → ℝ) := ⋃ j ∈ J, PolyhedronOfForms (S j)
        (∀ t ∈ L.faces, convexHull ℝ ((t : Set (Fin n → ℝ)) ∩ P) ⊆ P) ∧
        (∀ x ∈ P, ∃ t ∈ L.faces,
          x ∈ convexHull ℝ (t : Set (Fin n → ℝ)) ∧
          convexHull ℝ (t : Set (Fin n → ℝ)) ⊆ P)) := by
  classical
  obtain ⟨L₀, hL₀_fin, hL₀_space, hL₀_rat, -, hL₀_compat, hL₀_full⟩ :=
    exists_full_rat_subdivision_of_union S
  have hInv₀ : SubdivInv S L₀ L₀ :=
    ⟨hL₀_fin, hL₀_space, hL₀_rat, fun s hs ↦ ⟨s, hs, Set.Subset.rfl⟩, hL₀_compat⟩
  obtain ⟨L, hL, hL_det1⟩ :=
    exists_unimodular_of_subdivInv S L₀ (detMultiset L₀ hL₀_fin) L₀ hInv₀ rfl
  refine ⟨L, hL.fin, hL.space_eq, hL.rat_verts,
    fun τ hτ ↦ SimplicialComplex.exists_subset_card_eq_succ_of_space_eq_unitCube
      hL.fin hL.space_eq hτ,
    fun σ hσ hcard ↦ hL_det1 σ (mem_fullSimplices.mpr ⟨hσ, hcard⟩),
    hL.compat, fun J ↦ ?_⟩
  dsimp only
  let P : Set (Fin n → ℝ) := ⋃ j ∈ J, PolyhedronOfForms (S j)
  refine ⟨fun s hs ↦ ?_, fun x hxP ↦ ?_⟩
  · let sP : Finset (Fin n → ℝ) := s.filter fun v ↦ v ∈ P
    rw [show (s : Set (Fin n → ℝ)) ∩ P = (sP : Set (Fin n → ℝ)) from by ext v; simp [sP]]
    by_cases hsP_ne : sP.Nonempty
    · obtain ⟨t, ht, hsPt⟩ := hL.subdiv sP (L.down_closed hs (Finset.filter_subset _ _) hsP_ne)
      have hsub_t : (sP : Set (Fin n → ℝ)) ⊆ convexHull ℝ ((t : Set (Fin n → ℝ)) ∩ P) := by
        intro v hv
        have hv_mem := Finset.mem_filter.mp hv
        have hv_hull : v ∈ convexHull ℝ (t : Set (Fin n → ℝ)) :=
          hsPt (subset_convexHull ℝ _ hv)
        obtain ⟨t₀, ht₀, ht₀_sub, hv_int⟩ :=
          SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior ht hv_hull
        obtain ⟨j, hj, hv_j⟩ := Set.mem_iUnion₂.mp hv_mem.2
        have ht₀_P : convexHull ℝ (t₀ : Set (Fin n → ℝ)) ⊆ P :=
          (hL₀_compat t₀ ht₀ j ⟨v, hv_int, hv_j⟩).trans
            (Set.subset_biUnion_of_mem (u := fun j ↦ PolyhedronOfForms (S j)) hj)
        have ht₀_in_tP : (t₀ : Set (Fin n → ℝ)) ⊆ (t : Set (Fin n → ℝ)) ∩ P := fun u hu ↦
          ⟨ht₀_sub hu, ht₀_P (subset_convexHull ℝ _ hu)⟩
        exact convexHull_mono ht₀_in_tP (intrinsicInterior_subset hv_int)
      exact (convexHull_min hsub_t (convex_convexHull ℝ _)).trans ((hL₀_full J).1 t ht)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hsP_ne]; simp
  · obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hxP
    have hx_space : x ∈ L.space := hL.space_eq.symm ▸ PolyhedronOfForms.subset_unitCube (S j) hxj
    obtain ⟨t, ⟨ht, hxt⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hx_space
    exact ⟨t, ht, intrinsicInterior_subset hxt, (hL.compat t ht j ⟨x, hxt, hxj⟩).trans
      (Set.subset_biUnion_of_mem (u := fun j ↦ PolyhedronOfForms (S j)) hj)⟩

end FareyUnimodularStep

end Papers.arxiv_2303_06963
