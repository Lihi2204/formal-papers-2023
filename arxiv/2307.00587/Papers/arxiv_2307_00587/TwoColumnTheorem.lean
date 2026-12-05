module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamar Friedmann, Phil Hanlon, Michelle L.
   Wachs, "A New Presentation for Specht Modules with Distinct Parts", arXiv:2307.00587,
   https://arxiv.org/abs/2307.00587, DOI: https://doi.org/10.37236/12554. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00587.EigenvalueComputation

import PaperLib.RepresentationTheory.Symmetric.GarnirPresentation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.FDRep.Endomorphism
import TauCeti.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.Rep.DirectSum.Character

/-!
# Eigenspace Decompositions and the Two-Column Theorem

From Theorem `\label{eigens}` (`garnirMap_eq_eigenvalue_smul`) and the multiplicity-free Pieri
decomposition of $V_{n,m}$ (`twoColumnFDRep_nonempty_iso_pieri`), this file establishes the
eigenspace decomposition of the Garnir operator $\varphi : V_{n,m} \to V_{n,m}$, Corollaries
`\label{eigencor1}` and `\label{eigencor2}`, the two-column characterization Theorem
`\label{twocolth}`, and the Final Remarks decomposition of $V_{n,n}/G_{n,n}$.

## Main declarations

* `Papers.arxiv_2307_00587.garnirEigenspace`,
  `Papers.arxiv_2307_00587.garnirEigenspaceFDRep`: the $c$-eigenspace of $\varphi$ as a
  subrepresentation of $V_{n,m}$ and as an object of `FDRep k (Equiv.Perm (Fin (n + m)))`.
* `Papers.arxiv_2307_00587.garnirEigenspaceFDRep_nonempty_iso_directSum`: for every scalar
  $c \in k$, the $c$-eigenspace of $\varphi$ is isomorphic to the direct sum of the Specht
  modules $S^{2^i 1^{n+m-2i}}_k$ over all $0 \le i \le m$ with $(w_i : k) = c$.
* `Papers.arxiv_2307_00587.eigencor1_eigenspace`,
  `Papers.arxiv_2307_00587.eigencor1_ker`: Corollary `\label{eigencor1}` and equation
  `\label{nulleq}` for $m < n$.
* `Papers.arxiv_2307_00587.eigencor2_ker`, `Papers.arxiv_2307_00587.eigencor2_two`:
  Corollary `\label{eigencor2}` and equation `\label{d=n}` for $m = n$.
* `Papers.arxiv_2307_00587.garnirMaxQuotientModule_self_nonempty_iso`: Final Remarks
  irreducible decomposition of $V_{n,n} / G_{n,n}$.
* `Papers.arxiv_2307_00587.twocolth_iff`, `Papers.arxiv_2307_00587.twocolth`,
  `Papers.arxiv_2307_00587.garnirMaxSubmodule_twoColumn_eq_garnirSubmodule_iff`:
  Theorem `\label{twocolth}` and its submodule equality form.

## Source correspondence

* `Papers.arxiv_2307_00587.eigencor1_eigenspace`, `Papers.arxiv_2307_00587.eigencor1_ker`:
  Corollary `\label{eigencor1}` and equation `\label{nulleq}` in `arXiv:2307.00587`.
* `Papers.arxiv_2307_00587.eigencor2_ker`, `Papers.arxiv_2307_00587.eigencor2_two`:
  Corollary `\label{eigencor2}` and equation `\label{d=n}` in `arXiv:2307.00587`.
* `Papers.arxiv_2307_00587.twocolth`: Theorem `\label{twocolth}` in `arXiv:2307.00587`.
* `Papers.arxiv_2307_00587.garnirMaxQuotientModule_self_nonempty_iso`: Final Remarks
  (`main.tex:605`) in `arXiv:2307.00587`.

## Formalization Notes

* None.
-/

public section

open scoped BigOperators DirectSum

namespace Papers.arxiv_2307_00587

open CategoryTheory TauCeti

/-! ## Eigenspaces of $\varphi$ -/

/-- The $c$-eigenspace of the Garnir operator $\varphi : V_{n,m} \to V_{n,m}$, viewed as a
subrepresentation of `twoColumnTabloidRep k n m`. -/
noncomputable def garnirEigenspace (k : Type*) [CommRing k] {n m : ℕ} (hm : m ≤ n) (c : k) :
    Subrepresentation (twoColumnTabloidRep k n m) where
  toSubmodule := LinearMap.ker ((garnirMap k hm).toLinearMap - c • LinearMap.id)
  apply_mem_toSubmodule σ v hv := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hv ⊢
    have hcomm := LinearMap.congr_fun ((garnirMap k hm).isIntertwining' σ) v
    change (garnirMap k hm).toLinearMap (twoColumnTabloidRep k n m σ v) =
      twoColumnTabloidRep k n m σ ((garnirMap k hm).toLinearMap v) at hcomm
    rw [hcomm, hv, map_smul]

/-- Membership in `garnirEigenspace k hm c`. -/
theorem mem_garnirEigenspace_iff (k : Type*) [CommRing k] {n m : ℕ} (hm : m ≤ n) (c : k)
    (v : twoColumnTabloidSpace k n m) :
    v ∈ (garnirEigenspace k hm c).toSubmodule ↔ garnirMap k hm v = c • v := by
  change v ∈ LinearMap.ker ((garnirMap k hm).toLinearMap - c • LinearMap.id) ↔ _
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero]
  rfl

/-- At $c = 0$, `garnirEigenspace k hm 0` coincides with `(garnirMap k hm).ker`. -/
theorem garnirEigenspace_zero_eq_ker (k : Type*) [CommRing k] {n m : ℕ} (hm : m ≤ n) :
    garnirEigenspace k hm 0 = (garnirMap k hm).ker := by
  apply Subrepresentation.toSubmodule_injective
  ext v
  rw [mem_garnirEigenspace_iff, zero_smul]
  rfl

/-- The $c$-eigenspace of $\varphi$ viewed as an object of
`FDRep k (Equiv.Perm (Fin (n + m)))`. -/
noncomputable def garnirEigenspaceFDRep (k : Type*) [Field k] {n m : ℕ} (hm : m ≤ n) (c : k) :
    FDRep k (Equiv.Perm (Fin (n + m))) :=
  FDRep.of ((garnirEigenspace k hm c).toRepresentation.comp
    (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom)

private theorem garnirEigenspaceFDRep_zero_eq_ker (k : Type*) [Field k] {n m : ℕ} (hm : m ≤ n) :
    garnirEigenspaceFDRep k hm 0 =
      FDRep.of (((garnirMap k hm).ker.toRepresentation).comp
        (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom) :=
  congrArg
    (fun S : Subrepresentation (twoColumnTabloidRep k n m) ↦
      FDRep.of (S.toRepresentation.comp (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom))
    (garnirEigenspace_zero_eq_ker k hm)

/-! ## Internal direct-sum decomposition of $V_{n,m}$ into Specht summands -/

private noncomputable def spechtSummand (k : Type*) [Field k] [CharZero k] {n m : ℕ}
    (hm : m ≤ n) (i : Fin (m + 1)) : Subrepresentation (twoColumnTabloidRep k n m) :=
  Classical.choose (eigRfvT_mem_spechtSubrep k hm (Nat.lt_succ_iff.mp i.2))

private theorem spechtSummand_isIrreducible (k : Type*) [Field k] [CharZero k] {n m : ℕ}
    (hm : m ≤ n) (i : Fin (m + 1)) :
    Representation.IsIrreducible (spechtSummand k hm i).toRepresentation :=
  (Classical.choose_spec (eigRfvT_mem_spechtSubrep k hm (Nat.lt_succ_iff.mp i.2))).1

private theorem spechtSummand_nonempty_iso (k : Type*) [Field k] [CharZero k] {n m : ℕ}
    (hm : m ≤ n) (i : Fin (m + 1)) :
    Nonempty (FDRep.of ((spechtSummand k hm i).toRepresentation.comp
        (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom) ≅
      spechtModule (R := k) (twoColumnIdxPartition hm (Nat.lt_succ_iff.mp i.2))) :=
  (Classical.choose_spec (eigRfvT_mem_spechtSubrep k hm (Nat.lt_succ_iff.mp i.2))).2.1

private theorem garnirMap_spechtSummand (k : Type*) [Field k] [CharZero k] {n m : ℕ}
    (hm : m ≤ n) (i : Fin (m + 1)) {w : twoColumnTabloidSpace k n m}
    (hw : w ∈ (spechtSummand k hm i).toSubmodule) :
    garnirMap k hm w = (garnirEigenvalue n m i.1 : k) • w :=
  garnirMap_eq_eigenvalue_smul k hm (Nat.lt_succ_iff.mp i.2) (spechtSummand k hm i)
    (spechtSummand_isIrreducible k hm i) (spechtSummand_nonempty_iso k hm i) w hw

private noncomputable def spechtSummandSumMap (k : Type*) [Field k] [CharZero k] {n m : ℕ}
    (hm : m ≤ n) :
    (∀ i : Fin (m + 1), (spechtSummand k hm i).toSubmodule) →ₗ[k] twoColumnTabloidSpace k n m where
  toFun f := ∑ i : Fin (m + 1), (f i : twoColumnTabloidSpace k n m)
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum]

private theorem twoColumnVFDRep_nonempty_iso_pieri (k : Type*) [Field k] [CharZero k] {n m : ℕ}
    (hm : m ≤ n) :
    Nonempty (FDRep.of ((twoColumnTabloidRep k n m).comp
        (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom) ≅
      FDRep.of (Representation.directSum fun i : Fin (m + 1) ↦
        (spechtModule (R := k) (twoColumnIdxPartition hm (Nat.lt_succ_iff.mp i.2))).ρ)) := by
  apply FDRep.nonempty_iso_of_character_eq
  ext π
  rw [← twoColumnFDRep_def k hm, character_twoColumnFDRep k hm π, FDRep.character_of,
    Representation.char_directSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [FDRep.character_ρ]

private theorem spechtSummandSumMap_bijective (k : Type*) [Field k] [CharZero k] {n m : ℕ}
    (hm : m ≤ n) :
    Function.Bijective (spechtSummandSumMap k hm) := by
  let V := twoColumnTabloidRep k n m
  let V_FD : FDRep k (Equiv.Perm (Fin (n + m))) :=
    FDRep.of ((twoColumnTabloidRep k n m).comp
      (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom)
  have hV_eq : twoColumnFDRep k hm = V_FD := twoColumnFDRep_def k hm
  let P_FD : FDRep k (Equiv.Perm (Fin (n + m))) :=
    FDRep.of (Representation.directSum fun i : Fin (m + 1) ↦
      (spechtModule (R := k) (twoColumnIdxPartition hm (Nat.lt_succ_iff.mp i.2))).ρ)
  let W := spechtSummand k hm
  let Φ := spechtSummandSumMap k hm
  let Isub : Submodule k (twoColumnTabloidSpace k n m) := LinearMap.range Φ
  let I : Subrepresentation V :=
    { toSubmodule := Isub
      apply_mem_toSubmodule := fun σ v hv ↦ by
        rcases hv with ⟨f, rfl⟩
        refine ⟨fun i ↦ ⟨V σ (f i : twoColumnTabloidSpace k n m),
          (W i).apply_mem_toSubmodule σ (f i).2⟩, ?_⟩
        simp [Φ, spechtSummandSumMap, map_sum] }
  have hWleI : ∀ i : Fin (m + 1), (W i).toSubmodule ≤ I.toSubmodule := by
    intro i v hv
    refine ⟨Function.update (0 : ∀ j : Fin (m + 1), (W j).toSubmodule) i ⟨v, hv⟩, ?_⟩
    change ∑ j : Fin (m + 1),
      (Function.update (0 : ∀ j : Fin (m + 1), (W j).toSubmodule) i ⟨v, hv⟩ j :
        twoColumnTabloidSpace k n m) = v
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsurj : Function.Surjective Φ := by
    obtain ⟨p, hp⟩ :=
      I.subtype.exists_leftInverse_of_injective (Subrepresentation.subtype_injective I)
    let C : Subrepresentation V := p.ker
    have hdisj : I.toSubmodule ⊓ C.toSubmodule = ⊥ := by
      rw [eq_bot_iff]
      intro v ⟨hvI, hvC⟩
      have h0 : p v = 0 := hvC
      have h1 : p (I.subtype ⟨v, hvI⟩) = ⟨v, hvI⟩ :=
        congrArg (fun f : I.toRepresentation.IntertwiningMap I.toRepresentation ↦
          f ⟨v, hvI⟩) hp
      have h2 : p (I.subtype ⟨v, hvI⟩) = p v := by rw [Subrepresentation.coe_subtype]
      rw [h2, h0] at h1
      rw [Submodule.mem_bot]
      exact congrArg Subtype.val h1.symm
    have htop : I.toSubmodule ⊔ C.toSubmodule = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv1 : (p v : twoColumnTabloidSpace k n m) ∈ I.toSubmodule := (p v).2
      have hv2 : v - (p v : twoColumnTabloidSpace k n m) ∈ C.toSubmodule := by
        change p (v - (p v : twoColumnTabloidSpace k n m)) = 0
        rw [map_sub]
        have h1 : p (I.subtype (p v)) = p v :=
          congrArg (fun f : I.toRepresentation.IntertwiningMap I.toRepresentation ↦ f (p v)) hp
        have h2 : p (I.subtype (p v)) = p (p v : twoColumnTabloidSpace k n m) := by
          rw [Subrepresentation.coe_subtype]
        rw [← h2, h1, sub_self]
      have hsum : v = (p v : twoColumnTabloidSpace k n m) +
          (v - (p v : twoColumnTabloidSpace k n m)) := by abel
      rw [hsum]
      exact Submodule.add_mem_sup hv1 hv2
    have hCbot : C.toSubmodule = ⊥ := by
      by_contra hCne
      obtain ⟨c, hcC, hcne⟩ : ∃ c ∈ C.toSubmodule, c ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hCne
        rw [eq_bot_iff]
        exact fun v hv ↦ (Submodule.mem_bot k).mpr (hall v hv)
      obtain ⟨isoP⟩ := twoColumnVFDRep_nonempty_iso_pieri k hm
      let eP := FDRep.isoToEquiv isoP
      have hne0 : eP.toLinearEquiv c ≠ 0 := by
        intro h0
        exact hcne (eP.toLinearEquiv.injective (h0.trans (map_zero _).symm))
      have hex : ∃ i : Fin (m + 1), (eP.toLinearEquiv c) i ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne0
        exact DFinsupp.ext fun i ↦ hall i
      obtain ⟨i, hi_ne⟩ := hex
      let S_i := spechtModule (R := k) (twoColumnIdxPartition hm (Nat.lt_succ_iff.mp i.2))
      let W_i_FD := FDRep.of ((W i).toRepresentation.comp
        (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom)
      obtain ⟨isoW⟩ := spechtSummand_nonempty_iso k hm i
      let eW := FDRep.isoToEquiv isoW
      let ρC : Representation k (Equiv.Perm (Fin (n + m))) C.toSubmodule :=
        C.toRepresentation.comp (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom
      let ρWi : Representation k (Equiv.Perm (Fin (n + m))) (W i).toSubmodule :=
        (W i).toRepresentation.comp (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom
      let projLin : (⨁ j : Fin (m + 1),
          spechtModule (R := k) (twoColumnIdxPartition hm (Nat.lt_succ_iff.mp j.2))) →ₗ[k] S_i :=
        DirectSum.component k (Fin (m + 1))
          (fun j : Fin (m + 1) ↦ (spechtModule (R := k)
            (twoColumnIdxPartition hm (Nat.lt_succ_iff.mp j.2)))) i
      let fLin : C.toSubmodule →ₗ[k] (W i).toSubmodule :=
        eW.toLinearEquiv.symm.toLinearMap.comp
          (projLin.comp (eP.toLinearEquiv.toLinearMap.comp C.toSubmodule.subtype))
      let fInt : ρC.IntertwiningMap ρWi :=
        { toLinearMap := fLin
          isIntertwining' := fun σ ↦ by
            apply LinearMap.ext
            intro x
            have hP := LinearMap.congr_fun (eP.isIntertwining' σ) (x : twoColumnTabloidSpace k n m)
            have hW := LinearMap.congr_fun (eW.symm.isIntertwining' σ)
              (projLin (eP.toLinearEquiv (x : twoColumnTabloidSpace k n m)))
            change eW.toLinearEquiv.symm (projLin (eP.toLinearEquiv
                (twoColumnTabloidRep k n m ((twoColumnCardEquiv hm).symm.permCongr σ)
                  (x : twoColumnTabloidSpace k n m)))) =
              ρWi σ (eW.toLinearEquiv.symm (projLin (eP.toLinearEquiv x)))
            have hP' : eP.toLinearEquiv
                (twoColumnTabloidRep k n m ((twoColumnCardEquiv hm).symm.permCongr σ)
                  (x : twoColumnTabloidSpace k n m)) =
                P_FD.ρ σ (eP.toLinearEquiv x) := hP
            rw [hP']
            have hproj : projLin (P_FD.ρ σ (eP.toLinearEquiv x)) =
                S_i.ρ σ (projLin (eP.toLinearEquiv x)) := by
              change (Representation.directSum
                (fun j : Fin (m + 1) ↦ (spechtModule (R := k)
                  (twoColumnIdxPartition hm (Nat.lt_succ_iff.mp j.2))).ρ) σ
                (eP.toLinearEquiv x)) i = _
              rw [Representation.directSum_apply]
              rfl
            rw [hproj]
            exact hW }
      have hfne : fInt ⟨c, hcC⟩ ≠ 0 := by
        intro h0
        apply hi_ne
        have h1 : eW.toLinearEquiv (eW.toLinearEquiv.symm (projLin (eP.toLinearEquiv c))) = 0 := by
          simpa [fInt, fLin] using congrArg eW.toLinearEquiv h0
        rwa [eW.toLinearEquiv.apply_symm_apply] at h1
      have hfrange : fInt.range.toSubmodule = ⊤ := by
        let Rsub : Subrepresentation (W i).toRepresentation :=
          { toSubmodule := fInt.range.toSubmodule
            apply_mem_toSubmodule := fun τ w hw ↦ by
              have hmem := fInt.range.apply_mem_toSubmodule
                ((twoColumnCardEquiv hm).permCongr τ) hw
              have hinv : (twoColumnCardEquiv hm).symm.permCongr
                  ((twoColumnCardEquiv hm).permCongr τ) = τ := by
                ext x; simp [Equiv.permCongr_apply]
              simpa [ρWi, hinv] using hmem }
        have hIrr := spechtSummand_isIrreducible k hm i
        rcases hIrr.eq_bot_or_eq_top Rsub with hbot | htop'
        · exfalso
          have hmem : fInt ⟨c, hcC⟩ ∈ Rsub.toSubmodule := ⟨⟨c, hcC⟩, rfl⟩
          rw [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hmem
          exact hfne hmem
        · exact congrArg Subrepresentation.toSubmodule htop'
      have hfsurj : Function.Surjective fInt := fun y ↦ by
        have hy : y ∈ fInt.range.toSubmodule := by rw [hfrange]; trivial
        exact hy
      let K : Subrepresentation ρC := fInt.ker
      obtain ⟨q, hq⟩ :=
        K.subtype.exists_leftInverse_of_injective (Subrepresentation.subtype_injective K)
      let Q : Subrepresentation ρC := q.ker
      have hQinj : Function.Injective (fInt.toLinearMap.comp Q.toSubmodule.subtype) := by
        intro x₁ x₂ hx
        have hsub : (x₁ : C.toSubmodule) - (x₂ : C.toSubmodule) ∈ K.toSubmodule := by
          change fInt ((x₁ : C.toSubmodule) - (x₂ : C.toSubmodule)) = 0
          rw [map_sub]
          exact sub_eq_zero.mpr hx
        have hq0 : q ((x₁ : C.toSubmodule) - (x₂ : C.toSubmodule)) = 0 := by
          rw [map_sub]
          exact sub_eq_zero.mpr (x₁.2.trans x₂.2.symm)
        have h1 : q (K.subtype ⟨_, hsub⟩) = ⟨_, hsub⟩ :=
          congrArg (fun g : K.toRepresentation.IntertwiningMap K.toRepresentation ↦ g _) hq
        have h2 : q (K.subtype ⟨_, hsub⟩) = q ((x₁ : C.toSubmodule) - (x₂ : C.toSubmodule)) := by
          rw [Subrepresentation.coe_subtype]
        rw [h2, hq0] at h1
        exact Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val h1.symm))
      have hQsurj : Function.Surjective (fInt.toLinearMap.comp Q.toSubmodule.subtype) := fun y ↦ by
        obtain ⟨x, rfl⟩ := hfsurj y
        have hxQ : x - (q x : C.toSubmodule) ∈ Q.toSubmodule := by
          change q (x - (q x : C.toSubmodule)) = 0
          rw [map_sub]
          have h1 : q (K.subtype (q x)) = q x :=
            congrArg (fun g : K.toRepresentation.IntertwiningMap K.toRepresentation ↦ g (q x)) hq
          have h2 : q (K.subtype (q x)) = q (q x : C.toSubmodule) := by
            rw [Subrepresentation.coe_subtype]
          rw [← h2, h1, sub_self]
        refine ⟨⟨x - (q x : C.toSubmodule), hxQ⟩, ?_⟩
        change fInt (x - (q x : C.toSubmodule)) = fInt x
        rw [map_sub, show fInt (q x : C.toSubmodule) = 0 from (q x).2, sub_zero]
      let eQ : Q.toSubmodule ≃ₗ[k] (W i).toSubmodule :=
        LinearEquiv.ofBijective (fInt.toLinearMap.comp Q.toSubmodule.subtype) ⟨hQinj, hQsurj⟩
      let ψLin : (W i).toSubmodule →ₗ[k] twoColumnTabloidSpace k n m :=
        C.toSubmodule.subtype.comp (Q.toSubmodule.subtype.comp eQ.symm.toLinearMap)
      have hψ_equiv : ∀ σ (w : (W i).toSubmodule),
          ψLin (ρWi σ w) =
            twoColumnTabloidRep k n m ((twoColumnCardEquiv hm).symm.permCongr σ) (ψLin w) := by
        intro σ w
        have hcomm : eQ (Q.toRepresentation σ (eQ.symm w)) = ρWi σ w := by
          have h1 := LinearMap.congr_fun (fInt.isIntertwining' σ) (eQ.symm w : C.toSubmodule)
          change fInt (ρC σ (eQ.symm w : C.toSubmodule)) = ρWi σ w
          exact h1.trans (congrArg (ρWi σ) (eQ.apply_symm_apply w))
        have hsymm : eQ.symm (ρWi σ w) = Q.toRepresentation σ (eQ.symm w) := by
          apply eQ.injective
          rw [eQ.apply_symm_apply, hcomm]
        change ((eQ.symm (ρWi σ w) : C.toSubmodule) : twoColumnTabloidSpace k n m) = _
        rw [hsymm]
        rfl
      let ι₁ : W_i_FD ⟶ V_FD :=
        (FDRep.forget₂HomLinearEquiv W_i_FD V_FD)
          (Rep.ofHom ⟨(W i).toSubmodule.subtype, fun _ ↦ by ext; rfl⟩)
      let ι₂ : W_i_FD ⟶ V_FD :=
        (FDRep.forget₂HomLinearEquiv W_i_FD V_FD)
          (Rep.ofHom ⟨ψLin, fun σ ↦ by ext w; exact hψ_equiv σ w⟩)
      let φ₁ : S_i ⟶ V_FD := isoW.inv ≫ ι₁
      let φ₂ : S_i ⟶ V_FD := isoW.inv ≫ ι₂
      have hI_mem : ∀ x : S_i, φ₁.hom.hom.hom x ∈ I.toSubmodule := fun x ↦ by
        have h : φ₁.hom.hom.hom x = (isoW.inv.hom.hom.hom x : twoColumnTabloidSpace k n m) := by
          change ι₁.hom.hom.hom (isoW.inv.hom.hom.hom x) = _
          exact FDRep.forget₂HomLinearEquiv_apply W_i_FD V_FD _ (isoW.inv.hom.hom.hom x)
        rw [h]
        exact hWleI i (isoW.inv.hom.hom.hom x).2
      have hC_mem : ∀ x : S_i, φ₂.hom.hom.hom x ∈ C.toSubmodule := fun x ↦ by
        have h : φ₂.hom.hom.hom x = ψLin (isoW.inv.hom.hom.hom x) := by
          change ι₂.hom.hom.hom (isoW.inv.hom.hom.hom x) = _
          exact FDRep.forget₂HomLinearEquiv_apply W_i_FD V_FD _ (isoW.inv.hom.hom.hom x)
        rw [h]
        exact (eQ.symm (isoW.inv.hom.hom.hom x) : C.toSubmodule).2
      have hφ₁_ne : φ₁ ≠ 0 := by
        intro h0
        have : Nontrivial (W i).toSubmodule := (spechtSummand_isIrreducible k hm i).nontrivial
        obtain ⟨w, hw⟩ := exists_ne (0 : (W i).toSubmodule)
        have h := congrArg (fun g : S_i ⟶ V_FD ↦ g.hom.hom.hom (isoW.hom.hom.hom w)) h0
        have h1 : φ₁.hom.hom.hom (isoW.hom.hom.hom w) = (w : twoColumnTabloidSpace k n m) := by
          change ι₁.hom.hom.hom ((isoW.hom ≫ isoW.inv).hom.hom.hom w) = _
          rw [isoW.hom_inv_id]
          exact FDRep.forget₂HomLinearEquiv_apply W_i_FD V_FD _ w
        rw [h1] at h
        exact hw (Subtype.ext h)
      have hφ₂_ne : φ₂ ≠ 0 := by
        intro h0
        have : Nontrivial (W i).toSubmodule := (spechtSummand_isIrreducible k hm i).nontrivial
        obtain ⟨w, hw⟩ := exists_ne (0 : (W i).toSubmodule)
        have h := congrArg (fun g : S_i ⟶ V_FD ↦ g.hom.hom.hom (isoW.hom.hom.hom w)) h0
        have h2 : φ₂.hom.hom.hom (isoW.hom.hom.hom w) = ψLin w := by
          change ι₂.hom.hom.hom ((isoW.hom ≫ isoW.inv).hom.hom.hom w) = _
          rw [isoW.hom_inv_id]
          exact FDRep.forget₂HomLinearEquiv_apply W_i_FD V_FD _ w
        rw [h2] at h
        have hw0 : eQ.symm w = 0 := Subtype.ext (Subtype.ext h)
        exact hw (eQ.symm.injective (hw0.trans (LinearMap.map_zero eQ.symm.toLinearMap).symm))
      have hfin1 : Module.finrank k (S_i ⟶ V_FD) = 1 := by
        rw [← hV_eq]
        exact (finrank_hom_spechtModule_twoColumnFDRep k hm _).trans
          (ite_eq_left_iff.mpr (fun h ↦ absurd ⟨i.1, Nat.lt_succ_iff.mp i.2, rfl⟩ h))
      obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' φ₁ hφ₁_ne).mp hfin1 φ₂
      apply hφ₂_ne
      ext x
      have hax : φ₂.hom.hom.hom x = a • φ₁.hom.hom.hom x := by
        have := congrArg (fun g : S_i ⟶ V_FD ↦ g.hom.hom.hom x) ha
        exact this.symm
      have hmem : φ₂.hom.hom.hom x ∈ I.toSubmodule ⊓ C.toSubmodule :=
        ⟨hax ▸ I.toSubmodule.smul_mem a (hI_mem x), hC_mem x⟩
      rw [hdisj, Submodule.mem_bot] at hmem
      exact hmem
    have hItop : I.toSubmodule = ⊤ := by
      rw [hCbot, sup_bot_eq] at htop
      exact htop
    intro v
    have hv : v ∈ I.toSubmodule := by rw [hItop]; trivial
    exact hv
  have hfin : Module.finrank k (∀ i : Fin (m + 1), (W i).toSubmodule) =
      Module.finrank k (twoColumnTabloidSpace k n m) := by
    rw [Module.finrank_pi_fintype]
    have hsumW : ∑ i : Fin (m + 1), Module.finrank k (W i).toSubmodule =
        ∑ i : Fin (m + 1), Module.finrank k
          (spechtModule (R := k) (twoColumnIdxPartition hm (Nat.lt_succ_iff.mp i.2))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨isoW⟩ := spechtSummand_nonempty_iso k hm i
      exact (FDRep.isoToEquiv isoW).toLinearEquiv.finrank_eq
    rw [hsumW]
    obtain ⟨isoP⟩ := twoColumnVFDRep_nonempty_iso_pieri k hm
    have hfinP : Module.finrank k (twoColumnTabloidSpace k n m) =
        Module.finrank k P_FD :=
      (FDRep.isoToEquiv isoP).toLinearEquiv.finrank_eq
    rw [hfinP]
    have hDS : Module.finrank k P_FD =
        ∑ i : Fin (m + 1), Module.finrank k
          (spechtModule (R := k) (twoColumnIdxPartition hm (Nat.lt_succ_iff.mp i.2))) := by
      let e := DirectSum.linearEquivFunOnFintype k (Fin (m + 1))
        (fun i : Fin (m + 1) ↦ (spechtModule (R := k)
          (twoColumnIdxPartition hm (Nat.lt_succ_iff.mp i.2))))
      exact e.finrank_eq.trans (Module.finrank_pi_fintype _)
    exact hDS.symm
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩

/-! ## General eigenspace decomposition of $\varphi$ -/

/-- For any characteristic-zero field `k`, integers $m \le n$, and scalar $c \in k$, the
$c$-eigenspace of the Garnir operator $\varphi : V_{n,m} \to V_{n,m}$ is isomorphic as an
$S_{n+m}$-module to the direct sum of the Specht modules $S^{2^i 1^{n+m-2i}}_k$ over all
$0 \le i \le m$ with $(w_i : k) = c$. -/
theorem garnirEigenspaceFDRep_nonempty_iso_directSum (k : Type*) [Field k] [CharZero k]
    {n m : ℕ} (hm : m ≤ n) (c : k) :
    Nonempty (garnirEigenspaceFDRep k hm c ≅
      FDRep.of (Representation.directSum
        fun i : {i : Fin (m + 1) // (garnirEigenvalue n m i.1 : k) = c} ↦
          (spechtModule (R := k) (twoColumnIdxPartition hm (Nat.lt_succ_iff.mp i.1.2))).ρ)) := by
  classical
  let W := spechtSummand k hm
  let ΦEquiv : (∀ i : Fin (m + 1), (W i).toSubmodule) ≃ₗ[k] twoColumnTabloidSpace k n m :=
    LinearEquiv.ofBijective (spechtSummandSumMap k hm) (spechtSummandSumMap_bijective k hm)
  let I_c := {i : Fin (m + 1) // (garnirEigenvalue n m i.1 : k) = c}
  have hmem_iff : ∀ f : ∀ i : Fin (m + 1), (W i).toSubmodule,
      ΦEquiv f ∈ (garnirEigenspace k hm c).toSubmodule ↔
        ∀ i : Fin (m + 1), (garnirEigenvalue n m i.1 : k) ≠ c → f i = 0 := by
    intro f
    rw [mem_garnirEigenspace_iff]
    have hL : garnirMap k hm (ΦEquiv f) =
        ΦEquiv (fun i ↦ (garnirEigenvalue n m i.1 : k) • f i) := by
      change garnirMap k hm (∑ i : Fin (m + 1), (f i : twoColumnTabloidSpace k n m)) =
        ∑ i : Fin (m + 1), ((garnirEigenvalue n m i.1 : k) • f i : twoColumnTabloidSpace k n m)
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact garnirMap_spechtSummand k hm i (f i).2
    have hR : c • ΦEquiv f = ΦEquiv (fun i ↦ c • f i) := by
      rw [← map_smul]; rfl
    rw [hL, hR]
    constructor
    · intro heq i hne
      have hi := congrFun (ΦEquiv.injective heq) i
      have hsub : ((garnirEigenvalue n m i.1 : k) - c) • f i = 0 := by
        rw [sub_smul, hi, sub_self]
      rcases smul_eq_zero.mp hsub with hsc | hfi
      · exact absurd (sub_eq_zero.mp hsc) hne
      · exact hfi
    · intro hall
      congr 1
      funext i
      by_cases heq : (garnirEigenvalue n m i.1 : k) = c
      · rw [heq]
      · rw [hall i heq, smul_zero, smul_zero]
  let inc : (∀ j : I_c, (W j.1).toSubmodule) →ₗ[k] (garnirEigenspace k hm c).toSubmodule :=
    { toFun := fun g ↦
        ⟨ΦEquiv (fun i ↦ if h : (garnirEigenvalue n m i.1 : k) = c then g ⟨i, h⟩ else 0),
         (hmem_iff _).mpr (fun i hne ↦ by simp [hne])⟩
      map_add' := fun g₁ g₂ ↦ Subtype.ext <| by
        change ΦEquiv _ = ΦEquiv _ + ΦEquiv _
        rw [← map_add]
        congr 1
        funext i
        by_cases h : (garnirEigenvalue n m i.1 : k) = c <;> simp [h]
      map_smul' := fun a g ↦ Subtype.ext <| by
        change ΦEquiv _ = a • ΦEquiv _
        rw [← map_smul]
        congr 1
        funext i
        by_cases h : (garnirEigenvalue n m i.1 : k) = c <;> simp [h] }
  have hinc_bij : Function.Bijective inc := by
    constructor
    · intro g₁ g₂ h
      have hval : (inc g₁ : twoColumnTabloidSpace k n m) = (inc g₂ : twoColumnTabloidSpace k n m) :=
        congrArg Subtype.val h
      have hf := ΦEquiv.injective hval
      funext ⟨i, hi⟩
      have := congrFun hf i
      simpa [hi] using this
    · rintro ⟨v, hv⟩
      set f := ΦEquiv.symm v
      have hf : ∀ i : Fin (m + 1), (garnirEigenvalue n m i.1 : k) ≠ c → f i = 0 :=
        (hmem_iff f).mp (by simpa [f] using hv)
      refine ⟨fun j ↦ f j.1, Subtype.ext ?_⟩
      change ΦEquiv _ = v
      have hfeq : (fun i ↦ if h : (garnirEigenvalue n m i.1 : k) = c then f i else 0) = f := by
        funext i
        split_ifs with h
        · rfl
        · exact (hf i h).symm
      rw [hfeq]
      exact ΦEquiv.apply_symm_apply v
  let eEig : (∀ j : I_c, (W j.1).toSubmodule) ≃ₗ[k] (garnirEigenspace k hm c).toSubmodule :=
    LinearEquiv.ofBijective inc hinc_bij
  let isoW : ∀ j : I_c,
      FDRep.of ((W j.1).toRepresentation.comp
        (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom) ≅
      spechtModule (R := k) (twoColumnIdxPartition hm (Nat.lt_succ_iff.mp j.1.2)) :=
    fun j ↦ Classical.choice (spechtSummand_nonempty_iso k hm j.1)
  let eCoord : (∀ j : I_c, (W j.1).toSubmodule) ≃ₗ[k]
      (∀ j : I_c, spechtModule (R := k) (twoColumnIdxPartition hm (Nat.lt_succ_iff.mp j.1.2))) :=
    LinearEquiv.piCongrRight fun j ↦ (FDRep.isoToEquiv (isoW j)).toLinearEquiv
  let DS_FD : FDRep k (Equiv.Perm (Fin (n + m))) :=
    FDRep.of (Representation.directSum fun j : I_c ↦
      (spechtModule (R := k) (twoColumnIdxPartition hm (Nat.lt_succ_iff.mp j.1.2))).ρ)
  let eDS := DirectSum.linearEquivFunOnFintype k I_c
    (fun j : I_c ↦ spechtModule (R := k) (twoColumnIdxPartition hm (Nat.lt_succ_iff.mp j.1.2)))
  let invEquiv : DS_FD ≃ₗ[k] garnirEigenspaceFDRep k hm c :=
    eDS.trans (eCoord.symm.trans eEig)
  have hinc_val : ∀ g : ∀ j : I_c, (W j.1).toSubmodule,
      (inc g).val =
        ∑ i : Fin (m + 1),
          if h : (garnirEigenvalue n m i.1 : k) = c then
            (g ⟨i, h⟩).val
          else 0 := fun g ↦ by
    have h1 : (inc g).val =
        ∑ i : Fin (m + 1),
          ((if h : (garnirEigenvalue n m i.1 : k) = c then g ⟨i, h⟩ else 0 :
            (W i).toSubmodule)).val := rfl
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> rfl
  refine ⟨(LinearEquiv.toFDRepIso invEquiv fun σ x ↦ ?_).symm⟩
  let τ := (twoColumnCardEquiv hm).symm.permCongr σ
  apply Subtype.ext
  have hL : (invEquiv (DS_FD.ρ σ x)).val = (inc (eCoord.symm (eDS (DS_FD.ρ σ x)))).val := rfl
  have hR : ((garnirEigenspaceFDRep k hm c).ρ σ (invEquiv x)).val =
      twoColumnTabloidRep k n m τ (inc (eCoord.symm (eDS x))).val := rfl
  rw [hL, hR, hinc_val, hinc_val, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · let j : I_c := ⟨i, hi⟩
    have hxj : eDS (DS_FD.ρ σ x) j =
        (spechtModule (R := k)
          (twoColumnIdxPartition hm (Nat.lt_succ_iff.mp j.1.2))).ρ σ (eDS x j) := by
      change (Representation.directSum
        (fun j : I_c ↦ (spechtModule (R := k)
          (twoColumnIdxPartition hm (Nat.lt_succ_iff.mp j.1.2))).ρ) σ x) j = _
      rw [Representation.directSum_apply]
      rfl
    have heq := LinearMap.congr_fun ((FDRep.isoToEquiv (isoW j)).symm.isIntertwining' σ) (eDS x j)
    have hval : ((FDRep.isoToEquiv (isoW j)).toLinearEquiv.symm
        ((spechtModule (R := k) (twoColumnIdxPartition hm (Nat.lt_succ_iff.mp j.1.2))).ρ σ
          (eDS x j))).val =
        twoColumnTabloidRep k n m τ
          ((FDRep.isoToEquiv (isoW j)).toLinearEquiv.symm (eDS x j)).val :=
      congrArg (fun z : (W j.1).toSubmodule ↦ z.val) heq
    rw [show (eCoord.symm (eDS (DS_FD.ρ σ x)) j).val =
        ((FDRep.isoToEquiv (isoW j)).toLinearEquiv.symm (eDS (DS_FD.ρ σ x) j)).val from rfl,
      hxj, hval]
    rfl
  · simp

/-! ## Corollaries `eigencor1` and `eigencor2`, Theorem `twocolth`, and Final Remarks -/

private theorem directSumUniqueNonemptyIso {k G : Type*} [Field k] [CharZero k]
    [Group G] [Finite G] {ι : Type} [Unique ι]
    (V : ι → FDRep k G) :
    Nonempty (FDRep.of (Representation.directSum fun i : ι ↦ (V i).ρ) ≅ V default) := by
  classical
  apply FDRep.nonempty_iso_of_character_eq
  ext g
  rw [FDRep.character_of, Representation.char_directSum, Finset.univ_unique, Finset.sum_singleton,
    FDRep.character_ρ]

private theorem directSumEquivNonemptyIso {k G : Type*} [Field k] [CharZero k]
    [Group G] [Finite G] {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    (eι : ι₁ ≃ ι₂) (V : ι₂ → FDRep k G) :
    Nonempty (FDRep.of (Representation.directSum fun i : ι₁ ↦ (V (eι i)).ρ) ≅
      FDRep.of (Representation.directSum fun j : ι₂ ↦ (V j).ρ)) := by
  classical
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite ι₂
  apply FDRep.nonempty_iso_of_character_eq
  ext g
  rw [FDRep.character_of, FDRep.character_of, Representation.char_directSum,
    Representation.char_directSum]
  exact Fintype.sum_equiv eι _ _ fun _ ↦ rfl

/-- For integers $m < n$ and $0 \le i \le m$ over a characteristic-zero field `k`, the
$w_i$-eigenspace of $\varphi$ is isomorphic as an $S_{n+m}$-module to $S^{2^i 1^{n+m-2i}}_k$. -/
theorem eigencor1_eigenspace (k : Type*) [Field k] [CharZero k] {n m i : ℕ}
    (hmn : m < n) (hi : i ≤ m) :
    Nonempty (garnirEigenspaceFDRep k (le_of_lt hmn) (garnirEigenvalue n m i : k) ≅
      spechtModule (R := k) (twoColumnIdxPartition (le_of_lt hmn) hi)) := by
  classical
  let hm := le_of_lt hmn
  obtain ⟨iso1⟩ := garnirEigenspaceFDRep_nonempty_iso_directSum k hm (garnirEigenvalue n m i : k)
  let I_i := {j : Fin (m + 1) //
    (garnirEigenvalue n m j.1 : k) = (garnirEigenvalue n m i : k)}
  let i₀ : I_i := ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩
  let instU : Unique I_i :=
    { default := i₀
      uniq := fun ⟨j, hj⟩ ↦ Subtype.ext (garnirEigenvalue_cast_injective_of_lt k hmn hj) }
  obtain ⟨iso2⟩ := @directSumUniqueNonemptyIso k _ _ _ _ _ I_i instU
    (fun j ↦ spechtModule (R := k) (twoColumnIdxPartition hm (Nat.lt_succ_iff.mp j.1.2)))
  exact ⟨iso1 ≪≫ iso2⟩

/-- For integers $m < n$ over any characteristic-zero field `k`, the kernel of $\varphi$ is
isomorphic as an $S_{n+m}$-module to $S^{2^m 1^{n-m}}_k$. -/
theorem eigencor1_ker (k : Type*) [Field k] [CharZero k] {n m : ℕ} (hmn : m < n) :
    Nonempty (FDRep.of (((garnirMap k (le_of_lt hmn)).ker.toRepresentation).comp
        (twoColumnCardEquiv (le_of_lt hmn)).symm.permCongrHom.toMonoidHom) ≅
      spechtModule (R := k) (twoColumnPartition (le_of_lt hmn))) := by
  let hm := le_of_lt hmn
  obtain ⟨iso⟩ := eigencor1_eigenspace k hmn (le_refl m)
  have hker : garnirEigenspaceFDRep k hm (garnirEigenvalue n m m : k) =
      FDRep.of (((garnirMap k hm).ker.toRepresentation).comp
        (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom) := by
    rw [garnirEigenvalue_at_max, Int.cast_zero]
    exact garnirEigenspaceFDRep_zero_eq_ker k hm
  have hpart : twoColumnIdxPartition hm (le_refl m) = twoColumnPartition hm :=
    twoColumnIdxPartition_eq_twoColumnPartition hm
  exact ⟨(CategoryTheory.eqToIso hker).symm ≪≫ iso ≪≫
    CategoryTheory.eqToIso (congrArg (spechtModule (R := k)) hpart)⟩

/-- When $m = n$ over any characteristic-zero field `k`, the kernel of $\varphi$ is isomorphic
as an $S_{2n}$-module to $\bigoplus_{0 \le i \le n,\, n - i\text{ even}} S^{2^i 1^{2n-2i}}_k$. -/
theorem eigencor2_ker (k : Type*) [Field k] [CharZero k] (n : ℕ) :
    Nonempty (FDRep.of (((garnirMap k (le_refl n)).ker.toRepresentation).comp
        (twoColumnCardEquiv (le_refl n)).symm.permCongrHom.toMonoidHom) ≅
      FDRep.of (Representation.directSum
        fun i : {i : Fin (n + 1) // Even (n - i.1)} ↦
          (spechtModule (R := k)
            (twoColumnIdxPartition (le_refl n) (Nat.lt_succ_iff.mp i.1.2))).ρ)) := by
  classical
  obtain ⟨iso1⟩ := garnirEigenspaceFDRep_nonempty_iso_directSum k (le_refl n) (0 : k)
  have hker := garnirEigenspaceFDRep_zero_eq_ker k (le_refl n)
  have hiff : ∀ i : Fin (n + 1), (garnirEigenvalue n n i.1 : k) = 0 ↔ Even (n - i.1) := by
    intro i
    rw [garnirEigenvalue_self]
    split_ifs with he
    · simp [he]
    · simp [he]
  let eι : {i : Fin (n + 1) // (garnirEigenvalue n n i.1 : k) = 0} ≃
      {i : Fin (n + 1) // Even (n - i.1)} :=
    Equiv.subtypeEquivRight hiff
  obtain ⟨iso2⟩ := directSumEquivNonemptyIso eι
    (fun i : {i : Fin (n + 1) // Even (n - i.1)} ↦
      spechtModule (R := k) (twoColumnIdxPartition (le_refl n) (Nat.lt_succ_iff.mp i.1.2)))
  exact ⟨(CategoryTheory.eqToIso hker).symm ≪≫ iso1 ≪≫ iso2⟩

/-- When $m = n$ over any characteristic-zero field `k`, the $2$-eigenspace of $\varphi$ is
isomorphic as an $S_{2n}$-module to
$\bigoplus_{0 \le i \le n,\, n - i\text{ odd}} S^{2^i 1^{2n-2i}}_k$. -/
theorem eigencor2_two (k : Type*) [Field k] [CharZero k] (n : ℕ) :
    Nonempty (garnirEigenspaceFDRep k (le_refl n) (2 : k) ≅
      FDRep.of (Representation.directSum
        fun i : {i : Fin (n + 1) // Odd (n - i.1)} ↦
          (spechtModule (R := k)
            (twoColumnIdxPartition (le_refl n) (Nat.lt_succ_iff.mp i.1.2))).ρ)) := by
  classical
  obtain ⟨iso1⟩ := garnirEigenspaceFDRep_nonempty_iso_directSum k (le_refl n) (2 : k)
  have hiff : ∀ i : Fin (n + 1), (garnirEigenvalue n n i.1 : k) = 2 ↔ Odd (n - i.1) := by
    intro i
    rw [garnirEigenvalue_self]
    split_ifs with he
    · simp [Nat.not_odd_iff_even.mpr he]
    · simp [Nat.not_even_iff_odd.mp he]
  let eι : {i : Fin (n + 1) // (garnirEigenvalue n n i.1 : k) = 2} ≃
      {i : Fin (n + 1) // Odd (n - i.1)} :=
    Equiv.subtypeEquivRight hiff
  obtain ⟨iso2⟩ := directSumEquivNonemptyIso eι
    (fun i : {i : Fin (n + 1) // Odd (n - i.1)} ↦
      spechtModule (R := k) (twoColumnIdxPartition (le_refl n) (Nat.lt_succ_iff.mp i.1.2)))
  exact ⟨iso1 ≪≫ iso2⟩

/-- When $m = n$ over any characteristic-zero field `k`, the quotient $V_{n,n} / G_{n,n}$
decomposes as
$V_{n,n} / G_{n,n} \cong_{S_{2n}} \bigoplus_{0 \le i \le n,\, n - i\text{ even}}
S^{2^i 1^{2n-2i}}_k$. -/
theorem garnirMaxQuotientModule_self_nonempty_iso (k : Type*) [Field k] [CharZero k] (n : ℕ) :
    Nonempty (SymmetricGroup.garnirMaxQuotientModule k (twoColumnPartition (le_refl n)) ≅
      FDRep.of (Representation.directSum
        fun i : {i : Fin (n + 1) // Even (n - i.1)} ↦
          (spechtModule (R := k)
            (twoColumnIdxPartition (le_refl n) (Nat.lt_succ_iff.mp i.1.2))).ρ)) := by
  obtain ⟨iso1⟩ := garnirKerFDRep_nonempty_iso_garnirMaxQuotientModule k (le_refl n)
  obtain ⟨iso2⟩ := eigencor2_ker k n
  exact ⟨iso1.symm ≪≫ iso2⟩

/-- Exact two-column characterization for all $m \le n$: over any characteristic-zero field `k`,
$V_{n,m} / G_{n,m} \cong_{S_{n+m}} S^{2^m 1^{n-m}}_k$ if and only if $m < n$ or $m \le 1$. -/
theorem twocolth_iff (k : Type*) [Field k] [CharZero k] {n m : ℕ} (hm : m ≤ n) :
    Nonempty (SymmetricGroup.garnirMaxQuotientModule k (twoColumnPartition hm) ≅
        spechtModule (R := k) (twoColumnPartition hm)) ↔
      m < n ∨ m ≤ 1 := by
  constructor
  · intro ⟨iso⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨hge, hm2⟩ := hnot
    have hmn : m = n := le_antisymm hm hge
    subst hmn
    obtain ⟨isoEven⟩ := garnirMaxQuotientModule_self_nonempty_iso k m
    have hfinEq : Module.finrank k (spechtModule (R := k) (twoColumnPartition (le_refl m))) =
        Module.finrank k (FDRep.of (Representation.directSum
          fun i : {i : Fin (m + 1) // Even (m - i.1)} ↦
            (spechtModule (R := k)
              (twoColumnIdxPartition (le_refl m) (Nat.lt_succ_iff.mp i.1.2))).ρ)) :=
      (FDRep.isoToEquiv (iso.symm ≪≫ isoEven)).toLinearEquiv.finrank_eq
    let Ieven := {i : Fin (m + 1) // Even (m - i.1)}
    let eDS := DirectSum.linearEquivFunOnFintype k Ieven
      (fun i : Ieven ↦ spechtModule (R := k)
        (twoColumnIdxPartition (le_refl m) (Nat.lt_succ_iff.mp i.1.2)))
    have hfinSum : Module.finrank k (FDRep.of (Representation.directSum
          fun i : Ieven ↦ (spechtModule (R := k)
            (twoColumnIdxPartition (le_refl m) (Nat.lt_succ_iff.mp i.1.2))).ρ)) =
        ∑ i : Ieven, Module.finrank k (spechtModule (R := k)
          (twoColumnIdxPartition (le_refl m) (Nat.lt_succ_iff.mp i.1.2))) :=
      eDS.finrank_eq.trans (Module.finrank_pi_fintype _)
    rw [hfinSum] at hfinEq
    let iTop : Ieven := ⟨⟨m, Nat.lt_succ_self m⟩, by simp⟩
    let iSub : Ieven := ⟨⟨m - 2, by omega⟩, by
      have hsub : m - (m - 2) = 2 := by omega
      rw [hsub]
      exact ⟨1, rfl⟩⟩
    have hne : iTop ≠ iSub := fun h ↦ by
      have hv := congrArg (fun x : Ieven ↦ x.1.1) h
      dsimp [iTop, iSub] at hv
      omega
    have hpair : Module.finrank k (spechtModule (R := k)
            (twoColumnIdxPartition (le_refl m) (Nat.lt_succ_iff.mp iTop.1.2))) +
          Module.finrank k (spechtModule (R := k)
            (twoColumnIdxPartition (le_refl m) (Nat.lt_succ_iff.mp iSub.1.2))) ≤
        ∑ i : Ieven, Module.finrank k (spechtModule (R := k)
          (twoColumnIdxPartition (le_refl m) (Nat.lt_succ_iff.mp i.1.2))) := by
      have hle := Finset.sum_le_univ_sum_of_nonneg (s := ({iTop, iSub} : Finset Ieven))
        (f := fun i : Ieven ↦ Module.finrank k (spechtModule (R := k)
          (twoColumnIdxPartition (le_refl m) (Nat.lt_succ_iff.mp i.1.2)))) (fun _ ↦ Nat.zero_le _)
      rwa [Finset.sum_pair hne] at hle
    have htop_eq : twoColumnIdxPartition (le_refl m) (Nat.lt_succ_iff.mp iTop.1.2) =
        twoColumnPartition (le_refl m) := twoColumnIdxPartition_eq_twoColumnPartition (le_refl m)
    have hpos : 0 < Module.finrank k (spechtModule (R := k)
        (twoColumnIdxPartition (le_refl m) (Nat.lt_succ_iff.mp iSub.1.2))) := by
      obtain ⟨isoW⟩ := spechtSummand_nonempty_iso k (le_refl m) iSub.1
      have : Nontrivial (spechtSummand k (le_refl m) iSub.1).toSubmodule :=
        (spechtSummand_isIrreducible k (le_refl m) iSub.1).nontrivial
      rw [← (FDRep.isoToEquiv isoW).toLinearEquiv.finrank_eq]
      exact Module.finrank_pos
    rw [htop_eq] at hpair
    omega
  · rintro (hmn | hm1)
    · obtain ⟨iso1⟩ := garnirKerFDRep_nonempty_iso_garnirMaxQuotientModule k hm
      obtain ⟨iso2⟩ := eigencor1_ker k hmn
      exact ⟨iso1.symm ≪≫ iso2⟩
    · by_cases hlt : m < n
      · obtain ⟨iso1⟩ := garnirKerFDRep_nonempty_iso_garnirMaxQuotientModule k hm
        obtain ⟨iso2⟩ := eigencor1_ker k hlt
        exact ⟨iso1.symm ≪≫ iso2⟩
      · have hmn : m = n := by omega
        subst hmn
        obtain ⟨isoEven⟩ := garnirMaxQuotientModule_self_nonempty_iso k m
        let Ieven := {i : Fin (m + 1) // Even (m - i.1)}
        let iTop : Ieven := ⟨⟨m, Nat.lt_succ_self m⟩, by simp⟩
        let instU : Unique Ieven :=
          { default := iTop
            uniq := fun ⟨⟨j, hj⟩, hev⟩ ↦ Subtype.ext (Fin.ext (by
              rcases hev with ⟨r, hr⟩
              dsimp [iTop] at hr ⊢
              omega)) }
        obtain ⟨isoU⟩ := @directSumUniqueNonemptyIso k _ _ _ _ _ Ieven instU
          (fun i ↦ spechtModule (R := k)
            (twoColumnIdxPartition (le_refl m) (Nat.lt_succ_iff.mp i.1.2)))
        have htop_eq : twoColumnIdxPartition (le_refl m) (Nat.lt_succ_iff.mp iTop.1.2) =
            twoColumnPartition hm :=
          twoColumnIdxPartition_eq_twoColumnPartition (le_refl m)
        exact ⟨isoEven ≪≫ isoU ≪≫ CategoryTheory.eqToIso (congrArg (spechtModule (R := k)) htop_eq)⟩

/-- Two-column maximal Garnir presentation: for $1 \le n$ and $m \le n$, over any
characteristic-zero field `k`, $V_{n,m} / G_{n,m} \cong_{S_{n+m}} S^{2^m 1^{n-m}}_k$ if and
only if $m < n$ or $m = n = 1$. -/
theorem twocolth (k : Type*) [Field k] [CharZero k] {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) :
    Nonempty (SymmetricGroup.garnirMaxQuotientModule k (twoColumnPartition hm) ≅
        spechtModule (R := k) (twoColumnPartition hm)) ↔
      m < n ∨ (m = 1 ∧ n = 1) := by
  rw [twocolth_iff k hm]
  omega

/-- Submodule equality form of the two-column maximal Garnir characterization: over any
characteristic-zero field `k`, for $m \le n$,
$G^{2^m 1^{n-m},\max}_k = G^{2^m 1^{n-m}}_k$ if and only if $m < n$ or $m \le 1$. -/
theorem garnirMaxSubmodule_twoColumn_eq_garnirSubmodule_iff (k : Type*) [Field k] [CharZero k]
    {n m : ℕ} (hm : m ≤ n) :
    SymmetricGroup.garnirMaxSubmodule k (twoColumnDiagram n m) =
        SymmetricGroup.garnirSubmodule k (twoColumnDiagram n m) ↔
      m < n ∨ m ≤ 1 := by
  rw [← twocolth_iff k hm]
  constructor
  · intro heq
    rw [← ofPartition_twoColumnPartition hm] at heq
    have hrep : SymmetricGroup.garnirMaxSubrepresentation k
          (YoungDiagram.ofPartition (twoColumnPartition hm)) =
        SymmetricGroup.garnirSubrepresentation k
          (YoungDiagram.ofPartition (twoColumnPartition hm)) :=
      Subrepresentation.ext (by
        rw [SymmetricGroup.garnirMaxSubrepresentation_toSubmodule,
          SymmetricGroup.garnirSubrepresentation_toSubmodule, heq])
    refine ⟨CategoryTheory.eqToIso ?_ ≪≫
      SymmetricGroup.garnirQuotientIsoSpechtModule k (twoColumnPartition hm)⟩
    exact congrArg
      (fun S : Subrepresentation (SymmetricGroup.columnTabloidRep k
            (YoungDiagram.ofPartition (twoColumnPartition hm))) ↦
        FDRep.of (S.quotient.comp
          (finCongr (YoungDiagram.card_ofPartition
            (twoColumnPartition hm)).symm).permCongrHom.toMonoidHom))
      hrep
  · intro ⟨iso⟩
    rw [← ofPartition_twoColumnPartition hm]
    set μ := YoungDiagram.ofPartition (twoColumnPartition hm)
    have hle : SymmetricGroup.garnirMaxSubmodule k μ ≤ SymmetricGroup.garnirSubmodule k μ :=
      SymmetricGroup.garnirMaxSubmodule_le_garnirSubmodule k μ
    have hfinQ : Module.finrank k (SymmetricGroup.columnTabloidSpace k μ ⧸
          SymmetricGroup.garnirMaxSubmodule k μ) =
        Module.finrank k (SymmetricGroup.columnTabloidSpace k μ ⧸
          SymmetricGroup.garnirSubmodule k μ) := by
      have h1 : Module.finrank k
            (SymmetricGroup.garnirMaxQuotientModule k (twoColumnPartition hm)) =
          Module.finrank k (spechtModule (R := k) (twoColumnPartition hm)) :=
        (FDRep.isoToEquiv iso).toLinearEquiv.finrank_eq
      have h2 : Module.finrank k
            (SymmetricGroup.garnirQuotientModule k (twoColumnPartition hm)) =
          Module.finrank k (spechtModule (R := k) (twoColumnPartition hm)) :=
        (FDRep.isoToEquiv (SymmetricGroup.garnirQuotientIsoSpechtModule k
          (twoColumnPartition hm))).toLinearEquiv.finrank_eq
      have hq1 : Module.finrank k (SymmetricGroup.columnTabloidSpace k μ ⧸
            SymmetricGroup.garnirMaxSubmodule k μ) =
          Module.finrank k (SymmetricGroup.garnirMaxQuotientModule k (twoColumnPartition hm)) :=
        (Submodule.quotEquivOfEq _ _
          (SymmetricGroup.garnirMaxSubrepresentation_toSubmodule k μ).symm).finrank_eq
      have hq2 : Module.finrank k (SymmetricGroup.columnTabloidSpace k μ ⧸
            SymmetricGroup.garnirSubmodule k μ) =
          Module.finrank k (SymmetricGroup.garnirQuotientModule k (twoColumnPartition hm)) :=
        (Submodule.quotEquivOfEq _ _
          (SymmetricGroup.garnirSubrepresentation_toSubmodule k μ).symm).finrank_eq
      exact hq1.trans ((h1.trans h2.symm).trans hq2.symm)
    have hadd1 := Submodule.finrank_quotient_add_finrank (SymmetricGroup.garnirMaxSubmodule k μ)
    have hadd2 := Submodule.finrank_quotient_add_finrank (SymmetricGroup.garnirSubmodule k μ)
    have hfinEq : Module.finrank k (SymmetricGroup.garnirMaxSubmodule k μ) =
        Module.finrank k (SymmetricGroup.garnirSubmodule k μ) := by omega
    exact Submodule.eq_of_le_of_finrank_eq hle hfinEq

end Papers.arxiv_2307_00587
