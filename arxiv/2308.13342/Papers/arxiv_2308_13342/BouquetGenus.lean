module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Criel Merino, Iain Moffatt, Steven Noble,
   "The critical group of a combinatorial map", arXiv:2308.13342,
   https://arxiv.org/abs/2308.13342, DOI: https://doi.org/10.5070/c65365550. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13342.BouquetPivot

import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic
import PaperLib.Combinatorics.RibbonGraph.EdgeDeletion
import PaperLib.GroupTheory.Perm.FirstReturn.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Bouquet Genus--Rank Formula, Bouchet Invertibility, and Principal Unimodularity

Completes Section 4 (`\label{sec:bouquet}`) of Criel Merino, Iain Moffatt, and Steven Noble,
*The critical group of a combinatorial map* (`arXiv:2308.13342v2`), under standard Lean axioms:

1. **Zero-interlace plane-bouquet base case**:
   `mapGenus_eq_zero_of_bouquetInterlaceMatrix_eq_zero` and
   `isPlaneMap_of_bouquetInterlaceMatrix_eq_zero`.
2. **Bouquet Genus--Rank Theorem (`\label{thm:rank}`)**:
   `rank_bouquetInterlaceMatrix_eq_two_mul_mapGenus` and
   `mapGenus_eq_half_rank_bouquetInterlaceMatrix`.
3. **Bouchet's Bouquet Invertibility Theorem (`\label{thm:Bouchetbouq}`)**:
   `interlaceMatrix_mulVec_symmDiff_of_isSpanningQuasiTree`,
   `bouquetInterlaceMatrix_mul_chmutovDual`, `chmutovDual_mul_bouquetInterlaceMatrix`,
   `isQuasiTree_iff_isUnit_det_bouquetInterlaceMatrix`, and
   `inv_bouquetInterlaceMatrix_eq_chmutovDual`.
4. **Principal Unimodularity & Minor Corollaries (`\label{cor:matrixisPU}`,
   `\label{cor:bouquets}`)**: `isPrincipallyUnimodular_interlaceMatrix`,
   `isPrincipallyUnimodular_bouquetInterlaceMatrix`, and
   `det_finsetSubmatrix_bouquetInterlaceMatrix`.
-/

public section

namespace Papers.arxiv_2308_13342

open Equiv
open scoped Matrix

universe u

/-! ### 1. Zero-interlacing base case and Bouquet Genus--Rank Theorem (`\label{thm:rank}`) -/

private lemma zpow_mem_pair_of_swap' {D : Type*} {σ : Equiv.Perm D} {a b : D}
    (hab : σ a = b) (hba : σ b = a) (k : ℤ) :
    (σ ^ k) a = a ∨ (σ ^ k) a = b := by
  induction k using Int.induction_on with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    rcases ih with h | h
    · rw [h]; exact Or.inr hab
    · rw [h]; exact Or.inl hba
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    have hia : σ⁻¹ a = b := by rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact hba.symm
    have hib : σ⁻¹ b = a := by rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact hab.symm
    rcases ih with h | h
    · rw [h]; exact Or.inr hia
    · rw [h]; exact Or.inl hib

private lemma zpow_mem_quad_of_cycle {D : Type*} {σ : Equiv.Perm D} {a b c d : D}
    (hab : σ a = b) (hbc : σ b = c) (hcd : σ c = d) (hda : σ d = a) (k : ℤ) :
    (σ ^ k) a = a ∨ (σ ^ k) a = b ∨ (σ ^ k) a = c ∨ (σ ^ k) a = d := by
  induction k using Int.induction_on with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    rcases ih with h | h | h | h
    · rw [h]; exact Or.inr (Or.inl hab)
    · rw [h]; exact Or.inr (Or.inr (Or.inl hbc))
    · rw [h]; exact Or.inr (Or.inr (Or.inr hcd))
    · rw [h]; exact Or.inl hda
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    have hia : σ⁻¹ a = d := by rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact hda.symm
    have hib : σ⁻¹ b = a := by rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact hab.symm
    have hic : σ⁻¹ c = b := by rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact hbc.symm
    have hid : σ⁻¹ d = c := by rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact hcd.symm
    rcases ih with h | h | h | h
    · rw [h]; exact Or.inr (Or.inr (Or.inr hia))
    · rw [h]; exact Or.inl hib
    · rw [h]; exact Or.inr (Or.inl hic)
    · rw [h]; exact Or.inr (Or.inr (Or.inl hid))

private lemma orbitCount_eq_add_one_of_fixed_pt {D : Type*} [Finite D] (σ : Equiv.Perm D)
    {d₀ : D} {U : Set D} (hd₀U : d₀ ∉ U) (hfix : σ d₀ = d₀)
    (hmeet : ∀ d : D, d ≠ d₀ → ∃ u ∈ U, σ.SameCycle d u) :
    TauCeti.orbitCount σ = TauCeti.orbitCount (firstReturn σ U) + 1 := by
  classical
  rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def]
  let Q₁ := Quotient (Equiv.Perm.SameCycle.setoid (firstReturn σ U))
  let Q₂ := Quotient (Equiv.Perm.SameCycle.setoid σ)
  let φ : Q₁ ⊕ Unit → Q₂
    | Sum.inl q => Quotient.liftOn q (fun x : {u : D // u ∈ U} ↦ (Quotient.mk _ x.1 : Q₂))
        (fun _ _ h ↦ Quotient.sound (sameCycle_firstReturn_iff.mp h))
    | Sum.inr () => Quotient.mk _ d₀
  have hnot_sc (u : D) (hu : u ∈ U) : ¬ σ.SameCycle d₀ u := fun hsc ↦ by
    have heq := hsc.eq_of_left hfix
    exact hd₀U (heq ▸ hu)
  have hbij : Function.Bijective φ := by
    refine ⟨fun x y hxy ↦ ?_, fun q ↦ ?_⟩
    · rcases x with qx | ⟨⟩ <;> rcases y with qy | ⟨⟩
      · obtain ⟨ux, rfl⟩ := Quotient.exists_rep qx
        obtain ⟨uy, rfl⟩ := Quotient.exists_rep qy
        exact congrArg Sum.inl (Quotient.sound (sameCycle_firstReturn_iff.mpr (Quotient.exact hxy)))
      · obtain ⟨ux, rfl⟩ := Quotient.exists_rep qx
        exact False.elim (hnot_sc ux.1 ux.2 (Quotient.exact hxy).symm)
      · obtain ⟨uy, rfl⟩ := Quotient.exists_rep qy
        exact False.elim (hnot_sc uy.1 uy.2 (Quotient.exact hxy))
      · rfl
    · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
      by_cases hd : d = d₀
      · subst hd; exact ⟨Sum.inr (), rfl⟩
      · obtain ⟨u, hu, hsc⟩ := hmeet d hd
        exact ⟨Sum.inl (Quotient.mk _ ⟨u, hu⟩), Quotient.sound hsc.symm⟩
  let _ : Fintype Q₁ := Fintype.ofFinite Q₁
  let _ : Fintype Q₂ := Fintype.ofFinite Q₂
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Fintype.card_congr (Equiv.ofBijective φ hbij), Fintype.card_sum, Fintype.card_punit]

private lemma exists_adjacent_dart_of_bouquetInterlaceMatrix_eq_zero {B : PaperLib.RibbonGraph.{u}}
    [Nonempty B.D] (hB : IsBouquet B) (ω : MapOrientation B)
    (h0 : bouquetInterlaceMatrix B ω = 0) :
    ∃ d₀ : B.D, B.rot d₀ = B.edgeRev d₀ := by
  classical
  let τ : Equiv.Perm B.D := B.rot
  have hτ : IsCyclicPerm τ := (isBouquet_iff_isCyclicPerm_rot B).mp hB
  let stepFn : B.D → ℕ := fun d ↦ cyclicIdx hτ d (B.edgeRev d)
  obtain ⟨d₀, -, hd₀_min⟩ := Finset.exists_min_image Finset.univ stepFn Finset.univ_nonempty
  refine ⟨d₀, ?_⟩
  let s := stepFn d₀
  have hs_spec := cyclicIdx_spec hτ d₀ (B.edgeRev d₀)
  have hs_pos : 0 < s := Nat.pos_of_ne_zero fun h ↦ by
    have hp := hs_spec.2
    change (τ ^ s) d₀ = B.edgeRev d₀ at hp
    rw [h, pow_zero, Equiv.Perm.one_apply] at hp
    exact B.edgeRev_ne d₀ hp.symm
  by_contra hne1
  have hs_gt1 : 1 < s := by
    have : s ≠ 1 := fun h1 ↦ hne1 (by simpa [s, stepFn, h1] using hs_spec.2)
    omega
  let e := B.edgeOf d₀
  let ω' : MapOrientation B := if d₀ = ω.head e then ω else ω.reverseEdges {e}
  have hω'_head : ω'.head e = d₀ := by
    dsimp only [ω']
    split_ifs with hd
    · exact hd.symm
    · simp only [MapOrientation.reverseEdges_head, Finset.mem_singleton, ↓reduceIte]
      rcases B.edgeOf_eq_edgeOf_iff.mp (ω.edgeOf_head e) with h | h
      · exact absurd h.symm hd
      · rw [← MapOrientation.edgeRev_head, h, B.edgeRev_apply_apply]
  have hω'_tail : ω'.tail e = B.edgeRev d₀ := by
    rw [← MapOrientation.edgeRev_head, hω'_head]
  have h0' : bouquetInterlaceMatrix B ω' = 0 := by
    dsimp only [ω']
    split_ifs
    · exact h0
    · rw [bouquetInterlaceMatrix_def, interlaceMatrix_reverseEdges, ← bouquetInterlaceMatrix_def,
        h0]
      ext i j; simp [matrixNegSet_apply]
  let d₁ := τ d₀
  have hd₁_idx : cyclicIdx hτ d₀ d₁ = 1 := by
    simpa using cyclicIdx_pow hτ d₀ (lt_trans hs_gt1 hs_spec.1)
  have hd₁_ne_d₀ : d₁ ≠ d₀ := fun h ↦ by
    have := congrArg (cyclicIdx hτ d₀) h
    rw [hd₁_idx, cyclicIdx_zero] at this; omega
  have hd₁_ne_rev : d₁ ≠ B.edgeRev d₀ := fun h ↦ by
    have := congrArg (cyclicIdx hτ d₀) h
    rw [hd₁_idx] at this
    change 1 = s at this; omega
  let g := B.edgeOf d₁
  have hs_steps : headToTailSteps B ω' τ e = s := by
    rw [headToTailSteps_eq_cyclicIdx ω' hτ e, hω'_head, hω'_tail]
  have hd₁_mem : d₁ ∈ dartInterval B ω' τ e := by
    rw [mem_dartInterval_iff_cyclicIdx ω' hτ e, hω'_head, hs_steps, hd₁_idx]
    exact ⟨Nat.zero_lt_one, hs_gt1⟩
  have heg0 : interlaceEntry B ω' τ e g = 0 := by
    simpa [bouquetInterlaceMatrix_apply] using congrFun (congrFun h0' e) g
  rw [interlaceEntry_eq_dartInterval_diff ω' hτ e g] at heg0
  have hrev_mem : B.edgeRev d₁ ∈ dartInterval B ω' τ e := by
    rcases B.edgeOf_eq_edgeOf_iff.mp (ω'.edgeOf_head g) with hh | ht
    · have hh' : ω'.head g = d₁ := hh
      have ht' : ω'.tail g = B.edgeRev d₁ := by rw [← MapOrientation.edgeRev_head, hh']
      rw [hh', ht'] at heg0
      by_contra hnot; simp [hd₁_mem, hnot] at heg0
    · have ht' : ω'.tail g = d₁ := by
        rw [← MapOrientation.edgeRev_head, ht, B.edgeRev_apply_apply]
      have hh' : ω'.head g = B.edgeRev d₁ := ht
      rw [hh', ht'] at heg0
      by_contra hnot; simp [hd₁_mem, hnot] at heg0
  rw [mem_dartInterval_iff_cyclicIdx ω' hτ e, hω'_head, hs_steps] at hrev_mem
  set j := cyclicIdx hτ d₀ (B.edgeRev d₁)
  have hj_spec : j < Fintype.card B.D ∧ (τ ^ j) d₀ = B.edgeRev d₁ :=
    cyclicIdx_spec hτ d₀ (B.edgeRev d₁)
  have hj_ne1 : j ≠ 1 := fun h ↦
    B.edgeRev_ne d₁ (hj_spec.2.symm.trans (by rw [h, pow_one]))
  have hj_gt1 : 1 < j := by change 0 < j ∧ j < s at hrev_mem; omega
  have hstep_d₁ : stepFn d₁ = j - 1 := by
    refine (cyclic_pos_pow_eq_iff hτ d₁ (cyclicIdx_spec hτ d₁ _).1
      (lt_trans (by omega : j - 1 < s) hs_spec.1)).mp ?_
    rw [(cyclicIdx_spec hτ d₁ _).2]
    symm
    change (τ ^ (j - 1)) ((τ ^ 1) d₀) = B.edgeRev d₁
    rw [← Equiv.Perm.mul_apply, ← pow_add, show j - 1 + 1 = j by omega, hj_spec.2]
  have hmin := hd₀_min d₁ (Finset.mem_univ d₁)
  change s ≤ stepFn d₁ at hmin
  omega

/-- Every bouquet whose interlace matrix is identically `0` has genus `0`. -/
theorem mapGenus_eq_zero_of_bouquetInterlaceMatrix_eq_zero {B : PaperLib.RibbonGraph.{u}}
    (hB : IsBouquet B) (ω : MapOrientation B) (h0 : bouquetInterlaceMatrix B ω = 0) :
    mapGenus B = 0 := by
  classical
  suffices ∀ n : ℕ, ∀ (B : PaperLib.RibbonGraph.{u}), IsBouquet B →
      ∀ ω : MapOrientation B, bouquetInterlaceMatrix B ω = 0 → B.edgeCount = n →
        mapGenus B = 0 from this B.edgeCount B hB ω h0 rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro B hB ω h0 hn
    by_cases hD : IsEmpty B.D
    · exact mapGenus_of_isEmpty B
    · rw [not_isEmpty_iff] at hD
      obtain ⟨d₀, hrot_d₀⟩ := exists_adjacent_dart_of_bouquetInterlaceMatrix_eq_zero hB ω h0
      let e := B.edgeOf d₀
      let X : Finset B.Edge := {e}ᶜ
      let U : Set B.D := {d : B.D | B.edgeOf d ∈ X}
      have hτ : IsCyclicPerm B.rot := (isBouquet_iff_isCyclicPerm_rot B).mp hB
      have hfix_d₀ : B.facePerm d₀ = d₀ := by
        rw [B.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply, ← hrot_d₀,
          Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      by_cases hX : X = ∅
      · have he_univ : ({e} : Finset B.Edge) = Finset.univ := by
          ext x
          simp only [Finset.mem_singleton, Finset.mem_univ, iff_true]
          by_contra hx
          have hxX : x ∈ X := Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hx)
          simp [hX] at hxX
        have hedge1 : B.edgeCount = 1 := by
          rw [B.edgeCount_def, ← Finset.card_univ, ← he_univ, Finset.card_singleton]
        have hU_empty : ∀ d : B.D, d = d₀ ∨ d = B.edgeRev d₀ := fun d ↦ by
          have hm : B.edgeOf d ∈ ({e} : Finset B.Edge) := he_univ.symm ▸ Finset.mem_univ _
          exact B.edgeOf_eq_edgeOf_iff.mp (Finset.mem_singleton.mp hm)
        have hrot_rev : B.rot (B.edgeRev d₀) = d₀ := by
          rcases hU_empty (B.rot (B.edgeRev d₀)) with h | h
          · exact h
          · exact absurd (B.rot.injective (h.trans hrot_d₀.symm)) (B.edgeRev_ne d₀)
        have hfp_id : B.facePerm = 1 := by
          ext d
          rcases hU_empty d with rfl | rfl
          · exact hfix_d₀
          · rw [B.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply, B.edgeRev_apply_apply,
              Equiv.Perm.inv_eq_iff_eq, Equiv.Perm.one_apply]
            exact hrot_rev.symm
        have hcardD : Fintype.card B.D = 2 := by
          have h := B.two_mul_edgeCount; omega
        have hfc : mapFaceCount B = 2 := by
          rw [mapFaceCount_of_nonempty, B.faceCount_eq_orbitCount, hfp_id,
            TauCeti.orbitCount_one, Nat.card_eq_fintype_card, hcardD]
        have hg := two_mul_mapGenus_eq hB.isConnectedMap
        rw [(isBouquet_iff B).mp hB, hedge1, hfc] at hg
        omega
      · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hX
        obtain ⟨u₀, hu₀_eq⟩ := B.edgeOf_surjective f₀
        have hu₀ : u₀ ∈ U := show B.edgeOf u₀ ∈ X from hu₀_eq.symm ▸ hf₀
        let B' := inducedSubmap B X
        have hD' : Nonempty B'.D := ⟨⟨u₀, hu₀⟩⟩
        have hB' : IsBouquet B' :=
          (isBouquet_iff_isCyclicPerm_rot B').mpr (hτ.firstReturn U)
        have h0' : bouquetInterlaceMatrix B' (ω.toInducedSubmap X) = 0 := by
          have hsub := bouquetInterlaceMatrix_submap_eq B ω X
          rw [h0] at hsub
          ext i j
          have := congrFun (congrFun hsub (inducedSubmapEdgeEquiv B X i))
            (inducedSubmapEdgeEquiv B X j)
          dsimp only [B']
          simpa [finsetSubmatrix_apply] using this.symm
        have hn' : B'.edgeCount < n := by
          rw [edgeCount_inducedSubmap, ← hn, B.edgeCount_def]
          exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h ↦ by
            have heX : e ∈ X := h ▸ Finset.mem_univ e
            simp [X] at heX)
        have hg' : mapGenus B' = 0 := ih B'.edgeCount hn' B' hB' (ω.toInducedSubmap X) h0' rfl
        have hrot_eq : (B'.rot : Perm {d : B.D // d ∈ U}) =
            (inducedSubmap (partialDual B {e}) ({e}ᶜ)).rot := by
          refine (rot_inducedSubmap B X).trans (Eq.trans ?_
            (rot_inducedSubmap (partialDual B {e}) ({e}ᶜ)).symm)
          change firstReturn B.rot U = firstReturn (edgeRevRestrict B {e} * B.rot) U
          let iU : DecidablePred (· ∈ U) := Classical.decPred _
          rw [firstReturn_eq_perm B.rot U iU,
            firstReturn_eq_perm (edgeRevRestrict B {e} * B.rot) U iU]
          ext x
          simp only [Equiv.Perm.coe_firstReturn_apply]
          let π := edgeRevRestrict B {e} * B.rot
          have hsingle : edgeRevRestrict B {e} = Equiv.swap d₀ (B.edgeRev d₀) :=
            edgeRevRestrict_singleton B d₀
          have hU_iff (z : B.D) : z ∈ U ↔ z ≠ d₀ ∧ z ≠ B.edgeRev d₀ := by
            simp only [U, X, Set.mem_ofPred, Finset.mem_compl, Finset.mem_singleton, e]
            exact ⟨fun h ↦ ⟨fun hd ↦ h (hd ▸ rfl), fun hd ↦ h (hd ▸ B.edgeOf_edgeRev d₀)⟩,
              fun ⟨h1, h2⟩ h ↦ (B.edgeOf_eq_edgeOf_iff.mp h).elim h1 h2⟩
          by_cases hx1 : B.rot x.1 ∈ U
          · have hπx : π x.1 = B.rot x.1 := by
              obtain ⟨h1, h2⟩ := (hU_iff _).mp hx1
              change edgeRevRestrict B {e} (B.rot x.1) = _
              rw [hsingle, Equiv.swap_apply_of_ne_of_ne h1 h2]
            have ht1 : @Equiv.Perm.firstReturnTime B.D _ B.rot (· ∈ U) iU x = 1 := by
              rw [@Equiv.Perm.firstReturnTime_eq_iff B.D _ B.rot (· ∈ U) iU]
              exact ⟨Nat.zero_lt_one, by simpa using hx1, fun k hk0 hk1 ↦ by omega⟩
            have ht2 : @Equiv.Perm.firstReturnTime B.D _ π (· ∈ U) iU x = 1 := by
              rw [@Equiv.Perm.firstReturnTime_eq_iff B.D _ π (· ∈ U) iU]
              exact ⟨Nat.zero_lt_one, by simpa [hπx] using hx1, fun k hk0 hk1 ↦ by omega⟩
            rw [ht1, ht2, pow_one, pow_one, hπx]
          · have hx_ne : x.1 ≠ d₀ := ((hU_iff x.1).mp x.2).1
            have hrotx_ne_rev : B.rot x.1 ≠ B.edgeRev d₀ :=
              fun h ↦ hx_ne (B.rot.injective (h.trans hrot_d₀.symm))
            have hrotx_d₀ : B.rot x.1 = d₀ := by
              by_contra hd; exact hx1 ((hU_iff _).mpr ⟨hd, hrotx_ne_rev⟩)
            let w := B.rot (B.edgeRev d₀)
            have hw_ne_rev : w ≠ B.edgeRev d₀ := fun h ↦
              (B.edgeRev_ne d₀).symm (B.rot.injective (hrot_d₀.trans h.symm))
            have hw_ne_d₀ : w ≠ d₀ := fun h ↦ by
              rcases zpow_mem_pair_of_swap' hrot_d₀ h (isCyclicPerm_iff.mp hτ d₀ u₀).choose with
                hc | hc
              · exact ((hU_iff u₀).mp hu₀).1
                  ((isCyclicPerm_iff.mp hτ d₀ u₀).choose_spec.symm.trans hc)
              · exact ((hU_iff u₀).mp hu₀).2
                  ((isCyclicPerm_iff.mp hτ d₀ u₀).choose_spec.symm.trans hc)
            have hwU : w ∈ U := (hU_iff w).mpr ⟨hw_ne_d₀, hw_ne_rev⟩
            have hp1 : (B.rot ^ 1) x.1 = d₀ := by simpa using hrotx_d₀
            have hp2 : (B.rot ^ 2) x.1 = B.edgeRev d₀ := by
              rw [show (2 : ℕ) = 1 + 1 from rfl, pow_add, pow_one, Equiv.Perm.mul_apply, hrotx_d₀,
                hrot_d₀]
            have hp3 : (B.rot ^ 3) x.1 = w := by
              rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, Equiv.Perm.mul_apply, hp2]
            have ht1 : @Equiv.Perm.firstReturnTime B.D _ B.rot (· ∈ U) iU x = 3 := by
              rw [@Equiv.Perm.firstReturnTime_eq_iff B.D _ B.rot (· ∈ U) iU]
              refine ⟨by omega, hp3 ▸ hwU, fun k hk0 hk3 ↦ ?_⟩
              have hk12 : k = 1 ∨ k = 2 := by omega
              rcases hk12 with rfl | rfl
              · rw [hp1]; exact fun h ↦ ((hU_iff d₀).mp h).1 rfl
              · rw [hp2]; exact fun h ↦ ((hU_iff _).mp h).2 rfl
            have hπ1 : π x.1 = B.edgeRev d₀ := by
              change edgeRevRestrict B {e} (B.rot x.1) = _
              rw [hrotx_d₀, hsingle, Equiv.swap_apply_left]
            have hq1 : (π ^ 1) x.1 = B.edgeRev d₀ := by rw [pow_one]; exact hπ1
            have hq2 : (π ^ 2) x.1 = w := by
              rw [show (2 : ℕ) = 1 + 1 from rfl, pow_add, pow_one, Equiv.Perm.mul_apply, hπ1]
              change edgeRevRestrict B {e} w = w
              rw [hsingle, Equiv.swap_apply_of_ne_of_ne hw_ne_d₀ hw_ne_rev]
            have ht2 : @Equiv.Perm.firstReturnTime B.D _ π (· ∈ U) iU x = 2 := by
              rw [@Equiv.Perm.firstReturnTime_eq_iff B.D _ π (· ∈ U) iU]
              refine ⟨by omega, hq2 ▸ hwU, fun k hk0 hk2 ↦ ?_⟩
              have hk1 : k = 1 := by omega
              rw [hk1, hq1]; exact fun h ↦ ((hU_iff _).mp h).2 rfl
            rw [ht1, ht2, hp3, hq2]
        have hfp_B' : B'.facePerm = firstReturn B.facePerm U := by
          let B'' := inducedSubmap (partialDual B {e}) ({e}ᶜ)
          have her : (B'.edgeRev : Perm {d : B.D // d ∈ U}) = B''.edgeRev := by ext x; rfl
          have hfp_eq : (B'.facePerm : Perm {d : B.D // d ∈ U}) = B''.facePerm := by
            rw [B'.facePerm_eq_rot_inv_mul_edgeRev, B''.facePerm_eq_rot_inv_mul_edgeRev]
            exact congrArg₂ (· * ·) (congrArg Inv.inv hrot_eq) her
          exact hfp_eq.trans (facePerm_inducedSubmap_partialDual_compl B {e})
        have hd₀U : d₀ ∉ U := by simp [U, X, e]
        have hmeet : ∀ d : B.D, d ≠ d₀ → ∃ u ∈ U, B.facePerm.SameCycle d u := fun d hd ↦ by
          by_cases hdU : d ∈ U
          · exact ⟨d, hdU, Equiv.Perm.SameCycle.refl _ d⟩
          · have hd_rev : d = B.edgeRev d₀ := by
              simp only [U, X, Set.mem_ofPred, Finset.mem_compl, Finset.mem_singleton, not_not]
                at hdU
              exact (B.edgeOf_eq_edgeOf_iff.mp hdU).resolve_left hd
            subst hd_rev
            let v := B.facePerm (B.edgeRev d₀)
            have hv_eq : v = B.rot⁻¹ d₀ := by
              dsimp only [v]
              rw [B.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply, B.edgeRev_apply_apply]
            have hv_ne_d₀ : v ≠ d₀ := fun h ↦ by
              have h1 : B.rot v = d₀ := by
                rw [hv_eq, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
              rw [h] at h1
              exact (B.edgeRev_ne d₀) (hrot_d₀.symm.trans h1)
            have hv_ne_rev : v ≠ B.edgeRev d₀ := fun h ↦ by
              have hrev_rot : B.rot (B.edgeRev d₀) = d₀ := by
                have := congrArg B.rot (hv_eq.symm.trans h)
                rwa [Equiv.Perm.inv_def, Equiv.apply_symm_apply, eq_comm] at this
              rcases zpow_mem_pair_of_swap' hrot_d₀ hrev_rot
                  (isCyclicPerm_iff.mp hτ d₀ u₀).choose with hc | hc
              · exact (fun h' : u₀ = d₀ ↦ hd₀U (h' ▸ hu₀))
                  ((isCyclicPerm_iff.mp hτ d₀ u₀).choose_spec.symm.trans hc)
              · have hrevU : B.edgeRev d₀ ∉ U := by simp [U, X, e, B.edgeOf_edgeRev]
                exact (fun h' : u₀ = B.edgeRev d₀ ↦ hrevU (h' ▸ hu₀))
                  ((isCyclicPerm_iff.mp hτ d₀ u₀).choose_spec.symm.trans hc)
            have hvU : v ∈ U := by
              simp only [U, X, Set.mem_ofPred, Finset.mem_compl, Finset.mem_singleton, e]
              exact fun h ↦ (B.edgeOf_eq_edgeOf_iff.mp h).elim hv_ne_d₀ hv_ne_rev
            exact ⟨v, hvU, ⟨1, by simp [v]⟩⟩
        have hfc : mapFaceCount B = mapFaceCount B' + 1 := by
          rw [mapFaceCount_of_nonempty B, mapFaceCount_of_nonempty B',
            B.faceCount_eq_orbitCount, B'.faceCount_eq_orbitCount, hfp_B']
          exact orbitCount_eq_add_one_of_fixed_pt B.facePerm hd₀U hfix_d₀ hmeet
        have hedge : B.edgeCount = B'.edgeCount + 1 := by
          rw [edgeCount_inducedSubmap, B.edgeCount_def]
          have := Finset.card_compl_add_card ({e} : Finset B.Edge)
          simpa [X] using this.symm
        have hgB := two_mul_mapGenus_eq hB.isConnectedMap
        have hgB' := two_mul_mapGenus_eq hB'.isConnectedMap
        rw [(isBouquet_iff B).mp hB, hedge, hfc] at hgB
        rw [(isBouquet_iff B').mp hB', hg'] at hgB'
        omega

/-- Every bouquet whose interlace matrix is `0` is a plane map. -/
theorem isPlaneMap_of_bouquetInterlaceMatrix_eq_zero {B : PaperLib.RibbonGraph.{u}}
    (hB : IsBouquet B) (ω : MapOrientation B) (h0 : bouquetInterlaceMatrix B ω = 0) :
    IsPlaneMap B :=
  (isPlaneMap_iff B).mpr
    ⟨hB.isConnectedMap, mapGenus_eq_zero_of_bouquetInterlaceMatrix_eq_zero hB ω h0⟩

/-- **Theorem 4.1 (`\label{thm:rank}`)**: for any directed bouquet `(B, ω)`, the rank over `ℝ` of
its interlace matrix equals `2 * mapGenus B`. -/
theorem rank_bouquetInterlaceMatrix_eq_two_mul_mapGenus {B : PaperLib.RibbonGraph.{u}}
    (hB : IsBouquet B) (ω : MapOrientation B) :
    ((bouquetInterlaceMatrix B ω).map (Int.castRingHom ℝ)).rank = 2 * mapGenus B := by
  classical
  suffices ∀ n : ℕ, ∀ (B : PaperLib.RibbonGraph.{u}), IsBouquet B →
      ∀ ω : MapOrientation B, B.edgeCount = n →
        ((bouquetInterlaceMatrix B ω).map (Int.castRingHom ℝ)).rank = 2 * mapGenus B from
    this B.edgeCount B hB ω rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro B hB ω hn
    by_cases h0 : bouquetInterlaceMatrix B ω = 0
    · rw [mapGenus_eq_zero_of_bouquetInterlaceMatrix_eq_zero hB ω h0, h0]
      simp
    · have hex : ∃ e f : B.Edge, bouquetInterlaceMatrix B ω e f ≠ 0 := by
        by_contra! hall
        exact h0 (Matrix.ext hall)
      obtain ⟨e, f, hne⟩ := hex
      have hef : e ≠ f := fun h ↦ by subst h; simp at hne
      have hinter : AreInterlacedEdges B e f := (areInterlacedEdges_iff ω e f).mpr hne
      have hinter' : AreInterlacedIn B B.rot e f := by rwa [← areInterlacedEdges_def]
      have hτ : IsCyclicPerm B.rot := (isBouquet_iff_isCyclicPerm_rot B).mp hB
      let B₁ := partialDual B {e, f}
      have hB₁ : IsBouquet B₁ := (isBouquet_iff_isCyclicPerm_rot B₁).mpr
        (isCyclicPerm_edgeRevRestrict_pair_mul_of_areInterlacedIn hτ hinter')
      let X : Finset B.Edge := ({e, f} : Finset B.Edge)ᶜ
      let X₁ : Finset B₁.Edge := X
      let B₂ := inducedSubmap B₁ X₁
      have hB₂ : IsBouquet B₂ := by
        rw [isBouquet_iff_isCyclicPerm_rot]
        exact ((isBouquet_iff_isCyclicPerm_rot B₁).mp hB₁).firstReturn _
      let AR : Matrix B.Edge B.Edge ℝ := (bouquetInterlaceMatrix B ω).map (Int.castRingHom ℝ)
      have hSkewR : ARᵀ = -AR := by
        ext i j
        simpa [AR] using congrArg (Int.cast : ℤ → ℝ)
          (congrFun (congrFun (bouquetInterlaceMatrix_transpose B ω) i) j)
      have hdiagR : ∀ i, AR i i = 0 := fun i ↦ by simp [AR]
      have hzR : AR e f = 1 ∨ AR e f = -1 := by
        rcases interlaceEntry_mem_range B ω B.rot e f with h1 | hm1 | hz0
        · left; simp [AR, h1]
        · right; simp [AR, hm1]
        · exact absurd ((bouquetInterlaceMatrix_apply B ω e f).trans hz0) hne
      have hrank_step : AR.rank =
          2 + ((bouquetInterlaceMatrix B₂ ((ω.toPartialDual {e, f}).toInducedSubmap X₁)).map
            (Int.castRingHom ℝ)).rank := by
        rw [rank_eq_two_add_rank_skewPivot_compl hSkewR hdiagR hef hzR]
        congr 1
        have hpiv := bouquetInterlaceMatrix_partialDual_pair hB ω hinter
        have hsub := bouquetInterlaceMatrix_submap_eq B₁ (ω.toPartialDual {e, f}) X₁
        let eX : {x : B.Edge // x ∈ X} ≃ B₂.Edge :=
          ⟨fun x ↦ (inducedSubmapEdgeEquiv B₁ X₁).symm x,
           fun y ↦ inducedSubmapEdgeEquiv B₁ X₁ y,
           fun x ↦ (inducedSubmapEdgeEquiv B₁ X₁).apply_symm_apply x,
           fun y ↦ (inducedSubmapEdgeEquiv B₁ X₁).symm_apply_apply y⟩
        have hmap : finsetSubmatrix (skewPivot AR e f) X =
            (((bouquetInterlaceMatrix B₂ ((ω.toPartialDual {e, f}).toInducedSubmap X₁)).map
              (Int.castRingHom ℝ)).submatrix eX eX) := by
          ext i j
          let i₁ : {x : B₁.Edge // x ∈ X₁} := i
          let j₁ : {x : B₁.Edge // x ∈ X₁} := j
          have hm : skewPivot AR e f i.1 j.1 =
              ((skewPivot (bouquetInterlaceMatrix B ω) e f i.1 j.1 : ℤ) : ℝ) := by
            have := congrFun (congrFun
              (map_skewPivot (Int.castRingHom ℝ) (bouquetInterlaceMatrix B ω) e f) i.1) j.1
            simpa [AR] using this.symm
          have hp : bouquetInterlaceMatrix B₁ (ω.toPartialDual {e, f}) i₁.1 j₁.1 =
              skewPivot (bouquetInterlaceMatrix B ω) e f i.1 j.1 :=
            congrFun (congrFun hpiv i.1) j.1
          have hs := congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun hsub i₁) j₁)
          rw [finsetSubmatrix_apply, Matrix.submatrix_apply] at hs
          exact (finsetSubmatrix_apply _ _ _ _).trans
            (hm.trans ((congrArg (Int.cast : ℤ → ℝ) hp.symm).trans hs))
        rw [hmap, Matrix.rank_submatrix]
      have hn₂ : B₂.edgeCount + 2 = B.edgeCount := by
        rw [edgeCount_inducedSubmap]
        change X.card + 2 = B.edgeCount
        rw [B.edgeCount_def]
        have hc := Finset.card_compl_add_card ({e, f} : Finset B.Edge)
        rwa [Finset.card_pair hef] at hc
      have ih₂ := ih B₂.edgeCount (by omega) B₂ hB₂
        ((ω.toPartialDual {e, f}).toInducedSubmap X₁) rfl
      rw [hrank_step, ih₂]
      have : Nonempty B.D := by obtain ⟨d, _⟩ := B.edgeOf_surjective e; exact ⟨d⟩
      by_cases hX : X = ∅
      · have huniv : ({e, f} : Finset B.Edge) = Finset.univ := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
          by_contra hx
          have hxX : x ∈ X := Finset.mem_compl.mpr
            (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hx)
          simp [hX] at hxX
        have hB₁_chm : B₁ = chmutovDual B := by
          dsimp only [B₁]; rw [huniv]; rfl
        have hfc1 : mapFaceCount B = 1 := by
          rw [← mapVertexCount_chmutovDual, ← hB₁_chm]; exact (isBouquet_iff B₁).mp hB₁
        have hedge2 : B.edgeCount = 2 := by
          rw [B.edgeCount_def, ← Finset.card_univ, ← huniv, Finset.card_pair hef]
        have hD₂ : IsEmpty B₂.D := ⟨fun d ↦ by
          have hm : B.edgeOf d.1 ∈ X := d.2
          simp [hX] at hm⟩
        rw [mapGenus_of_isEmpty B₂]
        have hgB := two_mul_mapGenus_eq hB.isConnectedMap
        rw [(isBouquet_iff B).mp hB, hedge2, hfc1] at hgB
        omega
      · obtain ⟨g₀, hg₀⟩ := Finset.nonempty_iff_ne_empty.mpr hX
        obtain ⟨u₀, hu₀_eq⟩ := B.edgeOf_surjective g₀
        let U : Set B.D := {d : B.D | B.edgeOf d ∈ X}
        have hu₀ : u₀ ∈ U := show B.edgeOf u₀ ∈ X from hu₀_eq.symm ▸ hg₀
        have : Nonempty B₂.D := ⟨⟨u₀, hu₀⟩⟩
        have hfp₂ : B₂.facePerm = firstReturn B.facePerm U :=
          facePerm_inducedSubmap_partialDual_compl B {e, f}
        have hmeet : ∀ d : B.D, ∃ u ∈ U, B.facePerm.SameCycle d u := by
          intro d
          by_contra! hno
          rw [areInterlacedIn_def] at hinter'
          rcases hinter' with ⟨_, a₁, b₁, ha₁, hb₁, p1, p2, p3, p4⟩
          let a₂ := B.edgeRev a₁; let b₂ := B.edgeRev b₁
          let S : Set B.D := {a₁, a₂, b₁, b₂}
          have hUS : ∀ z : B.D, z ∉ U ↔ z ∈ S := fun z ↦ by
            simp only [U, X, S, a₂, b₂, Set.mem_ofPred, Finset.mem_compl, Finset.mem_insert,
              Finset.mem_singleton, not_not, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro (hz | hz)
              · rcases B.edgeOf_eq_edgeOf_iff.mp (hz.trans ha₁.symm) with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
              · rcases B.edgeOf_eq_edgeOf_iff.mp (hz.trans hb₁.symm) with rfl | rfl
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr rfl))
            · rintro (rfl | rfl | rfl | rfl)
              · exact Or.inl ha₁
              · exact Or.inl ((B.edgeOf_edgeRev a₁).trans ha₁)
              · exact Or.inr hb₁
              · exact Or.inr ((B.edgeOf_edgeRev b₁).trans hb₁)
          let O : Set B.D := {z : B.D | B.facePerm.SameCycle d z}
          have hOS : ∀ z ∈ O, z ∈ S := fun z hz ↦ (hUS z).mp fun hzU ↦ hno z hzU hz
          have ha_ne : a₁ ≠ a₂ := (B.edgeRev_ne a₁).symm
          have hb_ne : b₁ ≠ b₂ := (B.edgeRev_ne b₁).symm
          have hne1 : a₁ ≠ b₁ := fun h ↦ hef (ha₁.symm.trans ((congrArg B.edgeOf h).trans hb₁))
          have hne2 : a₁ ≠ b₂ := fun h ↦
            hef (ha₁.symm.trans ((congrArg B.edgeOf h).trans ((B.edgeOf_edgeRev b₁).trans hb₁)))
          have hne3 : a₂ ≠ b₁ := fun h ↦ hef (ha₁.symm.trans
            ((B.edgeOf_edgeRev a₁).symm.trans ((congrArg B.edgeOf h).trans hb₁)))
          have hne4 : a₂ ≠ b₂ := fun h ↦ hef (ha₁.symm.trans
            ((B.edgeOf_edgeRev a₁).symm.trans
              ((congrArg B.edgeOf h).trans ((B.edgeOf_edgeRev b₁).trans hb₁))))
          have hfr_step {y w : B.D} (hy : y ∈ S) (hroty : B.rot y = w) (hw : w ∈ S) :
              (firstReturn B.rot S ⟨y, hy⟩).1 = w := by
            have := firstReturn_apply_of_mem (τ := B.rot) (S := S) (x := ⟨y, hy⟩) (hroty ▸ hw)
            exact (congrArg Subtype.val this).trans hroty
          have hfr_inj (u : {z : B.D // z ∈ S}) :
              (u.1 = a₁ → (firstReturn B.rot S u).1 = b₁) ∧
              (u.1 = b₁ → (firstReturn B.rot S u).1 = a₂) ∧
              (u.1 = a₂ → (firstReturn B.rot S u).1 = b₂) ∧
              (u.1 = b₂ → (firstReturn B.rot S u).1 = a₁) := by
            refine ⟨fun hu ↦ ?_, fun hu ↦ ?_, fun hu ↦ ?_, fun hu ↦ ?_⟩
            · have : u = ⟨a₁, Or.inl rfl⟩ := Subtype.ext hu
              rw [this]; exact congrArg Subtype.val p1
            · have : u = ⟨b₁, Or.inr (Or.inr (Or.inl rfl))⟩ := Subtype.ext hu
              rw [this]; exact congrArg Subtype.val p2
            · have : u = ⟨a₂, Or.inr (Or.inl rfl)⟩ := Subtype.ext hu
              rw [this]; exact congrArg Subtype.val p3
            · have : u = ⟨b₂, Or.inr (Or.inr (Or.inr rfl))⟩ := Subtype.ext hu
              rw [this]; exact congrArg Subtype.val p4
          have hfp_vals :
              (a₁ ∈ O → B.facePerm a₁ = b₁ ∧ B.rot b₁ = a₂) ∧
              (b₁ ∈ O → B.facePerm b₁ = a₂ ∧ B.rot a₂ = b₂) ∧
              (a₂ ∈ O → B.facePerm a₂ = b₂ ∧ B.rot b₂ = a₁) ∧
              (b₂ ∈ O → B.facePerm b₂ = a₁ ∧ B.rot a₁ = b₁) := by
            have step (x : B.D) (hxO : x ∈ O) :
                ∃ hS : B.facePerm x ∈ S,
                  B.rot (B.facePerm x) = B.edgeRev x ∧
                  (firstReturn B.rot S ⟨B.facePerm x, hS⟩).1 = B.edgeRev x := by
              have hyS : B.facePerm x ∈ S := hOS _ (hxO.trans ⟨1, by simp⟩)
              have hrot_y : B.rot (B.facePerm x) = B.edgeRev x := by
                rw [B.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply,
                  Equiv.Perm.inv_def, Equiv.apply_symm_apply]
              have hrevS : B.edgeRev x ∈ S := (hUS _).mp fun h ↦
                (hUS x).mpr (hOS x hxO) (by simpa [U, B.edgeOf_edgeRev] using h)
              exact ⟨hyS, hrot_y, hfr_step hyS hrot_y hrevS⟩
            refine ⟨fun hO ↦ ?_, fun hO ↦ ?_, fun hO ↦ ?_, fun hO ↦ ?_⟩
            · obtain ⟨hyS, hrot_y, hfr_y⟩ := step a₁ hO
              have hinj := hfr_inj ⟨B.facePerm a₁, hyS⟩
              have hy : B.facePerm a₁ = b₁ := by
                have hyS' := hyS
                simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hyS'
                rcases hyS' with h | h | h | h
                · exact absurd ((hinj.1 h).symm.trans hfr_y) hne3.symm
                · exact absurd ((hinj.2.2.1 h).symm.trans hfr_y) hne4.symm
                · exact h
                · exact absurd ((hinj.2.2.2 h).symm.trans hfr_y) ha_ne
              exact ⟨hy, hy ▸ hrot_y⟩
            · obtain ⟨hyS, hrot_y, hfr_y⟩ := step b₁ hO
              have hinj := hfr_inj ⟨B.facePerm b₁, hyS⟩
              have hy : B.facePerm b₁ = a₂ := by
                have hyS' := hyS
                simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hyS'
                rcases hyS' with h | h | h | h
                · exact absurd ((hinj.1 h).symm.trans hfr_y) hb_ne
                · exact h
                · exact absurd ((hinj.2.1 h).symm.trans hfr_y) hne4
                · exact absurd ((hinj.2.2.2 h).symm.trans hfr_y) hne2
              exact ⟨hy, hy ▸ hrot_y⟩
            · obtain ⟨hyS, hrot_y, hfr_y⟩ := step a₂ hO
              have hinj := hfr_inj ⟨B.facePerm a₂, hyS⟩
              have hy : B.facePerm a₂ = b₂ := by
                have hrev : B.edgeRev a₂ = a₁ := B.edgeRev_apply_apply a₁
                rw [hrev] at hfr_y hrot_y
                have hyS' := hyS
                simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hyS'
                rcases hyS' with h | h | h | h
                · exact absurd ((hinj.1 h).symm.trans hfr_y) hne1.symm
                · exact absurd ((hinj.2.2.1 h).symm.trans hfr_y) hne2.symm
                · exact absurd ((hinj.2.1 h).symm.trans hfr_y) ha_ne.symm
                · exact h
              exact ⟨hy, hy ▸ (by simpa [a₂] using hrot_y)⟩
            · obtain ⟨hyS, hrot_y, hfr_y⟩ := step b₂ hO
              have hinj := hfr_inj ⟨B.facePerm b₂, hyS⟩
              have hy : B.facePerm b₂ = a₁ := by
                have hrev : B.edgeRev b₂ = b₁ := B.edgeRev_apply_apply b₁
                rw [hrev] at hfr_y hrot_y
                have hyS' := hyS
                simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hyS'
                rcases hyS' with h | h | h | h
                · exact h
                · exact absurd ((hinj.2.2.1 h).symm.trans hfr_y) hb_ne.symm
                · exact absurd ((hinj.2.1 h).symm.trans hfr_y) hne3
                · exact absurd ((hinj.2.2.2 h).symm.trans hfr_y) hne1
              exact ⟨hy, hy ▸ (by simpa [b₂] using hrot_y)⟩
          have hdO : d ∈ O := Equiv.Perm.SameCycle.refl _ d
          have ha₁O : a₁ ∈ O := by
            have hdS := hOS d hdO
            simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hdS
            rcases hdS with rfl | rfl | rfl | rfl
            · exact hdO
            · have hb₂O : b₂ ∈ O := (hfp_vals.2.2.1 hdO).1 ▸ hdO.trans ⟨1, by simp⟩
              exact (hfp_vals.2.2.2 hb₂O).1 ▸ hb₂O.trans ⟨1, by simp⟩
            · have ha₂O : a₂ ∈ O := (hfp_vals.2.1 hdO).1 ▸ hdO.trans ⟨1, by simp⟩
              have hb₂O : b₂ ∈ O := (hfp_vals.2.2.1 ha₂O).1 ▸ ha₂O.trans ⟨1, by simp⟩
              exact (hfp_vals.2.2.2 hb₂O).1 ▸ hb₂O.trans ⟨1, by simp⟩
            · exact (hfp_vals.2.2.2 hdO).1 ▸ hdO.trans ⟨1, by simp⟩
          obtain ⟨hfp_a₁, hrot_b₁⟩ := hfp_vals.1 ha₁O
          have hb₁O : b₁ ∈ O := hfp_a₁ ▸ ha₁O.trans ⟨1, by simp⟩
          obtain ⟨hfp_b₁, hrot_a₂⟩ := hfp_vals.2.1 hb₁O
          have ha₂O : a₂ ∈ O := hfp_b₁ ▸ hb₁O.trans ⟨1, by simp⟩
          obtain ⟨hfp_a₂, hrot_b₂⟩ := hfp_vals.2.2.1 ha₂O
          have hb₂O : b₂ ∈ O := hfp_a₂ ▸ ha₂O.trans ⟨1, by simp⟩
          obtain ⟨_, hrot_a₁⟩ := hfp_vals.2.2.2 hb₂O
          obtain ⟨k, hk⟩ := isCyclicPerm_iff.mp hτ a₁ u₀
          have hu₀S : u₀ ∈ S := by
            rcases zpow_mem_quad_of_cycle hrot_a₁ hrot_b₁ hrot_a₂ hrot_b₂ k with h | h | h | h <;>
              rw [← hk, h]
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr rfl))
          exact (hUS u₀).mpr hu₀S hu₀
        have hfc : mapFaceCount B₂ = mapFaceCount B := by
          rw [mapFaceCount_of_nonempty B₂, mapFaceCount_of_nonempty B,
            B₂.faceCount_eq_orbitCount, B.faceCount_eq_orbitCount, hfp₂]
          exact (orbitCount_firstReturn_eq_iff B.facePerm U).mpr hmeet
        have hgB := two_mul_mapGenus_eq hB.isConnectedMap
        have hgB₂ := two_mul_mapGenus_eq hB₂.isConnectedMap
        rw [(isBouquet_iff B).mp hB, ← hn₂] at hgB
        rw [(isBouquet_iff B₂).mp hB₂, hfc] at hgB₂
        omega

/-- Real division formulation of Theorem 4.1 (`\label{thm:rank}`):
`g(B) = rank_ℝ A(B) / 2`. -/
theorem mapGenus_eq_half_rank_bouquetInterlaceMatrix {B : PaperLib.RibbonGraph.{u}}
    (hB : IsBouquet B) (ω : MapOrientation B) :
    (mapGenus B : ℝ) = ((bouquetInterlaceMatrix B ω).map (Int.castRingHom ℝ)).rank / 2 := by
  rw [rank_bouquetInterlaceMatrix_eq_two_mul_mapGenus hB ω, Nat.cast_mul, Nat.cast_ofNat,
    mul_div_cancel_left₀ _ two_ne_zero]

/-! ### 2. Bouchet's Bouquet Invertibility Theorem & PU Corollaries (`\label{thm:Bouchetbouq}`,
`\label{cor:matrixisPU}`, `\label{cor:bouquets}`) -/

private lemma det_ne_zero_iff_rank_eq_card_real {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matrix E E ℝ) :
    M.det ≠ 0 ↔ M.rank = Fintype.card E := by
  constructor
  · intro hdet
    have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
    obtain ⟨u, rfl⟩ := hunit
    exact Matrix.rank_unit u
  · intro hrank
    have hfin : Module.finrank ℝ (LinearMap.range M.mulVecLin) =
        Module.finrank ℝ (E → ℝ) := by
      simpa [Matrix.rank, Module.finrank_pi] using hrank
    have htop : LinearMap.range M.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq hfin
    have hsurj : Function.Surjective M.mulVecLin := LinearMap.range_eq_top.mp htop
    let N : Matrix E E ℝ := Matrix.of fun i j ↦ (hsurj (Pi.single j 1)).choose i
    have hMN : M * N = 1 := by
      ext i j
      change (M.mulVecLin (fun k ↦ (hsurj (Pi.single j 1)).choose k)) i = (1 : Matrix E E ℝ) i j
      rw [(hsurj (Pi.single j 1)).choose_spec, Pi.single_apply, Matrix.one_apply]
    intro h0
    have := congrArg Matrix.det hMN
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this

/-- Nonvanishing of `det (bouquetInterlaceMatrix B ω)` characterizes quasi-tree bouquets. -/
theorem det_bouquetInterlaceMatrix_ne_zero_iff_isQuasiTree {B : PaperLib.RibbonGraph.{u}}
    (hB : IsBouquet B) (ω : MapOrientation B) :
    (bouquetInterlaceMatrix B ω).det ≠ 0 ↔ IsQuasiTree B := by
  have hcast : (((bouquetInterlaceMatrix B ω).map (Int.castRingHom ℝ)).det ≠ 0) ↔
      (bouquetInterlaceMatrix B ω).det ≠ 0 := by
    have hd : ((bouquetInterlaceMatrix B ω).map (Int.castRingHom ℝ)).det =
        ((bouquetInterlaceMatrix B ω).det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) (bouquetInterlaceMatrix B ω)).symm
    rw [hd]
    exact_mod_cast Iff.rfl
  rw [← hcast, det_ne_zero_iff_rank_eq_card_real,
    rank_bouquetInterlaceMatrix_eq_two_mul_mapGenus hB ω, ← B.edgeCount_def, isQuasiTree_iff B]
  have hg := two_mul_mapGenus_eq hB.isConnectedMap
  have hpos := mapFaceCount_pos B
  rw [(isBouquet_iff B).mp hB] at hg
  omega

/-- Mixed-vector pivot exchange between ANY two spanning quasi-trees `T₁, T₂` of a combinatorial
map `M`. -/
theorem interlaceMatrix_mulVec_symmDiff_of_isSpanningQuasiTree {M : PaperLib.RibbonGraph.{u}}
    {T₁ T₂ : Finset M.Edge} (hT₁ : IsSpanningQuasiTree M T₁) (hT₂ : IsSpanningQuasiTree M T₂)
    (ω : MapOrientation M) (x : M.Edge → ℤ) :
    interlaceMatrix M ω T₂ *ᵥ
        (fun j ↦ if j ∈ symmDiff T₁ T₂ then -(interlaceMatrix M ω T₁ *ᵥ x) j else x j) =
      fun i ↦ if i ∈ symmDiff T₁ T₂ then -x i else (interlaceMatrix M ω T₁ *ᵥ x) i := by
  classical
  suffices ∀ k : ℕ, ∀ T : Finset M.Edge, IsSpanningQuasiTree M T →
      (symmDiff T₁ T).card = k →
      interlaceMatrix M ω T *ᵥ
          (fun j ↦ if j ∈ symmDiff T₁ T then -(interlaceMatrix M ω T₁ *ᵥ x) j else x j) =
        fun i ↦ if i ∈ symmDiff T₁ T then -x i else (interlaceMatrix M ω T₁ *ᵥ x) i from
    this (symmDiff T₁ T₂).card T₂ hT₂ rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro T hT hk
    let S := symmDiff T₁ T
    by_cases hS : S = ∅
    · have hTT : T = T₁ := by
        ext e
        have he := Finset.eq_empty_iff_forall_notMem.mp hS e
        simp only [S, Finset.mem_symmDiff] at he
        tauto
      subst hTT
      simp [symmDiff_self]
    · let B_T := partialDual M T
      have hBT : IsBouquet B_T :=
        (isSpanningQuasiTree_iff_isBouquet_partialDual M T).mp hT
      let SB : Finset B_T.Edge := S
      have hS_sqt : IsSpanningQuasiTree B_T SB :=
        (isSpanningQuasiTree_partialDual_symmDiff_iff M T T₁).mp hT₁
      let sub := inducedSubmap B_T SB
      have hsub_B : IsBouquet sub :=
        (isBouquet_iff_isCyclicPerm_rot sub).mpr
          (((isBouquet_iff_isCyclicPerm_rot B_T).mp hBT).firstReturn _)
      have hsub_Q : IsQuasiTree sub := (isSpanningQuasiTree_iff B_T SB).mp hS_sqt |>.1
      have hrank_pos : 0 < ((bouquetInterlaceMatrix sub
          ((ω.toPartialDual T).toInducedSubmap SB)).map (Int.castRingHom ℝ)).rank := by
        rw [rank_bouquetInterlaceMatrix_eq_two_mul_mapGenus hsub_B]
        have hg := two_mul_mapGenus_eq hsub_B.isConnectedMap
        rw [(isBouquet_iff sub).mp hsub_B, (isQuasiTree_iff sub).mp hsub_Q,
          edgeCount_inducedSubmap] at hg
        have hScard : 0 < SB.card := (Finset.nonempty_iff_ne_empty.mpr hS).card_pos
        omega
      have hsub_ne : bouquetInterlaceMatrix sub ((ω.toPartialDual T).toInducedSubmap SB) ≠ 0 := by
        intro h0; rw [h0] at hrank_pos; simp at hrank_pos
      have hex : ∃ i j : sub.Edge,
          bouquetInterlaceMatrix sub ((ω.toPartialDual T).toInducedSubmap SB) i j ≠ 0 := by
        by_contra! hall; exact hsub_ne (Matrix.ext hall)
      obtain ⟨i₀, j₀, hij_ne⟩ := hex
      let eB := inducedSubmapEdgeEquiv B_T SB i₀
      let fB := inducedSubmapEdgeEquiv B_T SB j₀
      let e : M.Edge := eB.1
      let f : M.Edge := fB.1
      have heS : e ∈ S := eB.2
      have hfS : f ∈ S := fB.2
      have hef_ne_zero : interlaceMatrix M ω T e f ≠ 0 := by
        have hpd : bouquetInterlaceMatrix B_T (ω.toPartialDual T) eB.1 fB.1 =
            interlaceMatrix M ω T e f :=
          congrFun (congrFun (bouquetInterlaceMatrix_partialDual M ω T) e) f
        rw [← hpd]
        have hsub_eq := congrFun (congrFun
          (bouquetInterlaceMatrix_submap_eq B_T (ω.toPartialDual T) SB) eB) fB
        rw [finsetSubmatrix_apply] at hsub_eq
        simp only [eB, fB, Matrix.submatrix_apply, Equiv.symm_apply_apply] at hsub_eq ⊢
        rwa [hsub_eq]
      have hef : e ≠ f := fun h ↦ by
        rw [h, interlaceMatrix_diag] at hef_ne_zero
        exact hef_ne_zero rfl
      have hinter : AreInterlacedIn M (partialDual M T).rot e f :=
        (areInterlacedIn_partialDual_iff ω T e f).mpr hef_ne_zero
      let T' := symmDiff T {e, f}
      have hT' : IsSpanningQuasiTree M T' :=
        (isSpanningQuasiTree_symmDiff_pair_iff hT e f).mpr hinter
      have hT_back : symmDiff T' {e, f} = T := by
        dsimp [T']; rw [symmDiff_symmDiff_cancel_right]
      have hS'_eq : symmDiff T₁ T' = (S.erase e).erase f := by
        ext g
        simp only [T', S, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_erase]
        by_cases hge : g = e
        · rw [hge]
          have heS' := heS
          simp only [S, Finset.mem_symmDiff] at heS'
          simp only [not_true_eq_false, hef, or_false, true_and]
          tauto
        · by_cases hgf : g = f
          · rw [hgf]
            have hfS' := hfS
            simp only [S, Finset.mem_symmDiff] at hfS'
            simp only [or_true, not_true_eq_false, hef.symm, true_and]
            tauto
          · simp [hge, hgf]
      have hcard' : (symmDiff T₁ T').card + 2 = k := by
        rw [hS'_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hef.symm, hfS⟩),
          Finset.card_erase_of_mem heS]
        have hSk : S.card = k := hk
        have : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨e, heS, f, hfS, hef⟩
        omega
      have ih' := ih (symmDiff T₁ T').card (by omega) T' hT' rfl
      have hinter' : AreInterlacedIn M (partialDual M T').rot e f := by
        rw [← isSpanningQuasiTree_symmDiff_pair_iff hT' e f, hT_back]; exact hT
      have hpiv := interlaceMatrix_symmDiff_pair_eq_skewPivot hT' ω hinter'
      rw [hT_back] at hpiv
      have hz' : interlaceMatrix M ω T' e f ^ 2 = 1 := by
        have hne' := (areInterlacedIn_partialDual_iff ω T' e f).mp hinter'
        rw [interlaceMatrix_apply] at hne' ⊢
        rcases interlaceEntry_mem_range M ω (partialDual M T').rot e f with h1 | hm1 | h0
        · rw [h1]; norm_num
        · rw [hm1]; norm_num
        · exact absurd h0 hne'
      have hexch := skewPivot_mulVec_symmDiff (interlaceMatrix_transpose M ω T')
        (interlaceMatrix_diag M ω T') hef hz' ih'
      have hsymm_S : symmDiff (symmDiff T₁ T') {e, f} = S := by
        ext g; simp only [T', S, Finset.mem_symmDiff]; tauto
      rwa [← hpiv, hsymm_S] at hexch

/-- Canonical definitional edge equivalence `M.Edge ≃ (chmutovDual M).Edge`. -/
def chmutovDualEdgeEquiv (M : PaperLib.RibbonGraph.{u}) : M.Edge ≃ (chmutovDual M).Edge :=
  Equiv.refl M.Edge

private lemma submatrix_bouquetInterlaceMatrix_chmutovDual (M : PaperLib.RibbonGraph.{u})
    (ω : MapOrientation M) :
    (bouquetInterlaceMatrix (chmutovDual M) (ω.toPartialDual Finset.univ)).submatrix
        (chmutovDualEdgeEquiv M) (chmutovDualEdgeEquiv M) =
      interlaceMatrix M ω Finset.univ := by
  ext i j
  exact congrFun (congrFun (bouquetInterlaceMatrix_partialDual M ω Finset.univ) i) j

/-- **Theorem 4.2 (`\label{thm:Bouchetbouq}`, right inverse)**: for any bouquet `B` that is also a
quasi-tree, `A(B) * A(B^*) = 1` over `ℤ`. -/
theorem bouquetInterlaceMatrix_mul_chmutovDual {B : PaperLib.RibbonGraph.{u}}
    (hB : IsBouquet B) (hQ : IsQuasiTree B) (ω : MapOrientation B) :
    bouquetInterlaceMatrix B ω *
        (bouquetInterlaceMatrix (chmutovDual B) (ω.toPartialDual Finset.univ)).submatrix
          (chmutovDualEdgeEquiv B) (chmutovDualEdgeEquiv B) = 1 := by
  classical
  rw [submatrix_bouquetInterlaceMatrix_chmutovDual]
  have h0 : IsSpanningQuasiTree B ∅ := by
    rw [isSpanningQuasiTree_iff_isBouquet_partialDual, partialDual_empty]; exact hB
  have huniv : IsSpanningQuasiTree B Finset.univ := by
    rw [isSpanningQuasiTree_iff_isBouquet_partialDual, ← chmutovDual_def,
      isBouquet_iff (chmutovDual B), mapVertexCount_chmutovDual]
    exact (isQuasiTree_iff B).mp hQ
  have hcomm : interlaceMatrix B ω Finset.univ * bouquetInterlaceMatrix B ω = 1 := by
    ext i j
    let x : B.Edge → ℤ := Pi.single j 1
    have hvec := congrFun
      (interlaceMatrix_mulVec_symmDiff_of_isSpanningQuasiTree h0 huniv ω x) i
    have hsd : symmDiff (∅ : Finset B.Edge) Finset.univ = Finset.univ := by
      ext g; simp [Finset.mem_symmDiff]
    rw [hsd, ← bouquetInterlaceMatrix_def] at hvec
    simp only [Finset.mem_univ, ↓reduceIte] at hvec
    have hlin : (interlaceMatrix B ω Finset.univ *ᵥ
        fun k ↦ -(bouquetInterlaceMatrix B ω *ᵥ x) k) i =
        -((interlaceMatrix B ω Finset.univ * bouquetInterlaceMatrix B ω) i j) := by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, x, Pi.single_apply]
    have hx : -x i = -(1 : Matrix B.Edge B.Edge ℤ) i j := by
      simp [x, Pi.single_apply, Matrix.one_apply]
    rw [hlin, hx, neg_inj] at hvec
    exact hvec
  have hSkew1 := bouquetInterlaceMatrix_transpose B ω
  have hSkew2 := interlaceMatrix_transpose B ω Finset.univ
  have ht := congrArg Matrix.transpose hcomm
  rwa [Matrix.transpose_mul, hSkew1, hSkew2, neg_mul_neg, Matrix.transpose_one] at ht

/-- **Theorem 4.2 (`\label{thm:Bouchetbouq}`, left inverse)**: for any bouquet `B` that is also a
quasi-tree, `A(B^*) * A(B) = 1` over `ℤ`. -/
theorem chmutovDual_mul_bouquetInterlaceMatrix {B : PaperLib.RibbonGraph.{u}}
    (hB : IsBouquet B) (hQ : IsQuasiTree B) (ω : MapOrientation B) :
    (bouquetInterlaceMatrix (chmutovDual B) (ω.toPartialDual Finset.univ)).submatrix
        (chmutovDualEdgeEquiv B) (chmutovDualEdgeEquiv B) *
      bouquetInterlaceMatrix B ω = 1 := by
  have hr := bouquetInterlaceMatrix_mul_chmutovDual hB hQ ω
  rw [submatrix_bouquetInterlaceMatrix_chmutovDual] at hr ⊢
  have hSkew1 := bouquetInterlaceMatrix_transpose B ω
  have hSkew2 := interlaceMatrix_transpose B ω Finset.univ
  have ht := congrArg Matrix.transpose hr
  rwa [Matrix.transpose_mul, hSkew1, hSkew2, neg_mul_neg, Matrix.transpose_one] at ht

/-- **Theorem 4.2 (`\label{thm:Bouchetbouq}`)**: for a directed bouquet `(B, ω)`, `A(B)` is
invertible (over `ℤ` or `ℝ`) if and only if `B` is a quasi-tree, in which case `A(B)⁻¹ = A(B^*)`.
-/
theorem isQuasiTree_iff_isUnit_det_bouquetInterlaceMatrix {B : PaperLib.RibbonGraph.{u}}
    (hB : IsBouquet B) (ω : MapOrientation B) :
    IsQuasiTree B ↔ IsUnit (bouquetInterlaceMatrix B ω).det := by
  refine ⟨fun hQ ↦ ?_, fun hu ↦ (det_bouquetInterlaceMatrix_ne_zero_iff_isQuasiTree hB ω).mp
    hu.ne_zero⟩
  have hmul := congrArg Matrix.det (bouquetInterlaceMatrix_mul_chmutovDual hB hQ ω)
  rw [Matrix.det_mul, Matrix.det_one] at hmul
  exact IsUnit.of_mul_eq_one _ hmul

/-- Explicit nonsingular inverse formula `(A(B))⁻¹ = A(B^*)` of Theorem 4.2
(`\label{thm:Bouchetbouq}`). -/
theorem inv_bouquetInterlaceMatrix_eq_chmutovDual {B : PaperLib.RibbonGraph.{u}}
    (hB : IsBouquet B) (hQ : IsQuasiTree B) (ω : MapOrientation B) :
    (bouquetInterlaceMatrix B ω)⁻¹ =
      (bouquetInterlaceMatrix (chmutovDual B) (ω.toPartialDual Finset.univ)).submatrix
        (chmutovDualEdgeEquiv B) (chmutovDualEdgeEquiv B) :=
  Matrix.inv_eq_right_inv (bouquetInterlaceMatrix_mul_chmutovDual hB hQ ω)

/-- Every bouquet interlace matrix is principally unimodular. -/
theorem isPrincipallyUnimodular_bouquetInterlaceMatrix {B : PaperLib.RibbonGraph.{u}}
    (hB : IsBouquet B) (ω : MapOrientation B) :
    IsPrincipallyUnimodular (bouquetInterlaceMatrix B ω) := by
  rw [isPrincipallyUnimodular_iff]
  intro X hdet
  have hsub := bouquetInterlaceMatrix_submap_eq B ω X
  have hdet_eq : (finsetSubmatrix (bouquetInterlaceMatrix B ω) X).det =
      (bouquetInterlaceMatrix (inducedSubmap B X) (ω.toInducedSubmap X)).det := by
    rw [hsub, Matrix.det_submatrix_equiv_self]
  rw [hdet_eq] at hdet
  have hBX : IsBouquet (inducedSubmap B X) :=
    (isBouquet_iff_isCyclicPerm_rot _).mpr
      (((isBouquet_iff_isCyclicPerm_rot B).mp hB).firstReturn _)
  have hQX : IsQuasiTree (inducedSubmap B X) :=
    (det_bouquetInterlaceMatrix_ne_zero_iff_isQuasiTree hBX _).mp hdet
  have hu := (isQuasiTree_iff_isUnit_det_bouquetInterlaceMatrix hBX (ω.toInducedSubmap X)).mp hQX
  rw [isUnimodularMatrix_iff, hdet_eq]
  exact Int.isUnit_iff.mp hu

/-- **Corollary 4.3 (`\label{cor:matrixisPU}`)**: for any connected map `M`, orientation `ω`, and
spanning quasi-tree `T` of `M`, `interlaceMatrix M ω T` is principally unimodular over `ℤ` (and
hence over `ℝ`). -/
theorem isPrincipallyUnimodular_interlaceMatrix {M : PaperLib.RibbonGraph.{u}}
    {T : Finset M.Edge} (hT : IsSpanningQuasiTree M T) (ω : MapOrientation M) :
    IsPrincipallyUnimodular (interlaceMatrix M ω T) := by
  let B := partialDual M T
  have hB : IsBouquet B := (isSpanningQuasiTree_iff_isBouquet_partialDual M T).mp hT
  have hpu := isPrincipallyUnimodular_bouquetInterlaceMatrix hB (ω.toPartialDual T)
  rw [isPrincipallyUnimodular_iff] at hpu ⊢
  intro X hdet
  let XB : Finset B.Edge := X
  let φX : {x : B.Edge // x ∈ XB} ≃ {x : M.Edge // x ∈ X} :=
    ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsub : finsetSubmatrix (bouquetInterlaceMatrix B (ω.toPartialDual T)) XB =
      (finsetSubmatrix (interlaceMatrix M ω T) X).submatrix φX φX := by
    ext i j
    exact (finsetSubmatrix_apply _ XB i j).trans
      ((congrFun (congrFun (bouquetInterlaceMatrix_partialDual M ω T) i.1) j.1).trans
        (finsetSubmatrix_apply _ X (φX i) (φX j)).symm)
  have hdet_eq : (finsetSubmatrix (bouquetInterlaceMatrix B (ω.toPartialDual T)) XB).det =
      (finsetSubmatrix (interlaceMatrix M ω T) X).det := by
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have hu := hpu XB (hdet_eq.symm ▸ hdet)
  rw [isUnimodularMatrix_iff] at hu ⊢
  rwa [← hdet_eq]

/-- **Corollary 4.4 (`\label{cor:bouquets}`)**: for any directed bouquet `(B, ω)` and edge subset
`X : Finset B.Edge`, `det (A(B)[X]) = 1` if `X` is a spanning quasi-tree of `B` and `0` otherwise.
-/
theorem det_finsetSubmatrix_bouquetInterlaceMatrix {B : PaperLib.RibbonGraph.{u}}
    (hB : IsBouquet B) (ω : MapOrientation B) (X : Finset B.Edge) :
    (finsetSubmatrix (bouquetInterlaceMatrix B ω) X).det =
      @ite ℤ (IsSpanningQuasiTree B X) (Classical.propDecidable _) 1 0 := by
  classical
  have hBX : IsBouquet (inducedSubmap B X) :=
    (isBouquet_iff_isCyclicPerm_rot _).mpr
      (((isBouquet_iff_isCyclicPerm_rot B).mp hB).firstReturn _)
  have hsqt_iff : IsSpanningQuasiTree B X ↔ IsQuasiTree (inducedSubmap B X) := by
    simp [isSpanningQuasiTree_iff, (isBouquet_iff _).mp hBX, (isBouquet_iff B).mp hB]
  have hsub := bouquetInterlaceMatrix_submap_eq B ω X
  have hdet_eq : (finsetSubmatrix (bouquetInterlaceMatrix B ω) X).det =
      (bouquetInterlaceMatrix (inducedSubmap B X) (ω.toInducedSubmap X)).det := by
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have hpu := isPrincipallyUnimodular_bouquetInterlaceMatrix hB ω
  have hSkew := bouquetInterlaceMatrix_transpose B ω
  split_ifs with hX
  · have hne : (finsetSubmatrix (bouquetInterlaceMatrix B ω) X).det ≠ 0 := by
      rw [hdet_eq, det_bouquetInterlaceMatrix_ne_zero_iff_isQuasiTree hBX]
      exact hsqt_iff.mp hX
    exact (det_finsetSubmatrix_eq_one_iff_ne_zero_of_skewSymm_pu hSkew hpu X).mpr hne
  · by_contra hne
    exact hX (hsqt_iff.mpr ((det_bouquetInterlaceMatrix_ne_zero_iff_isQuasiTree hBX _).mp
      (hdet_eq ▸ hne)))

end Papers.arxiv_2308_13342
