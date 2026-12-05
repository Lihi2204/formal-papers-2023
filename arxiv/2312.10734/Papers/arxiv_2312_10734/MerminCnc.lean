module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selman Ipek, Cihan Okay, "The degenerate
   vertices of the $2$-qubit $\Lambda$-polytope and their update rules", arXiv:2312.10734 (v1),
   https://arxiv.org/abs/2312.10734v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10734.ChshHalfspaces

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Classification of Maximal Non-Local cnc Sets and Canonical Mermin Vertices

This module classifies all non-local closed non-contextual (cnc) subsets of the two-qubit Pauli
index group $E$ into subsets of the $6$ $\bar T_1$ and $9$ $\bar T_2$ maximal non-local cnc sets,
proves the magic-square parity obstruction for $\{0\} \cup E^{\mathrm{nl}}$, characterizes union
cnc sets $I \cup I'$ by $|I \cap I'| = 2$, counts the $8$ outcome assignments per maximal non-local
cnc set, and realizes canonical vertex parameters in `merminT1VertexFinset` and
`merminT2VertexFinset`, under standard Lean axioms.

## Main declarations

- `isNonLocalCncSet_t1BarCncOf`, `isNonLocalCncSet_t2BarCncOf`,
  `isNonLocalCncSet_of_mem_maxNonLocalCncFinset`, `not_isCncSet_zeroOrNonLocalFinset`,
  `isCncSet_union_iff_card_inter_eq_two`, `nonLocalCncSet_structure`,
  `isMaxNonLocalCncSet_iff_mem`:
  classification of non-local and maximal non-local cnc sets into the $6$ $\bar T_1$ and $9$
  $\bar T_2$ sets.
- `card_merminVertexParam_with_Ω`:
  exact count ($8$) of zero-padded outcome assignments over each maximal non-local cnc set.
- `repT1BarParam`, `merminVertex_repT1BarParam`, `repT1BarVertex_mem_merminT1VertexFinset`,
  `canonVParam`, `merminVertex_canonVParam`, `canonV_mem_merminT2VertexFinset`, `canonVPrimeParam`,
  `merminVertex_canonVPrimeParam`, `canonVPrime_mem_merminT2VertexFinset`:
  canonical `MerminVertexParam` realizations of `repT1BarVertex`, `canonV`, and `canonVPrime`.

## Source correspondence

- `ClassInt-v32.tex` (`arXiv:2312.10734v1`):
  - Section 3.1 (lines 620–715), Theorem 3.1 and Equations (16)–(17): classification of
    non-local and maximal non-local cnc sets, $8$-assignment fiber counts, and canonical vertex
    realizations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_10734

@[simp] private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl
@[simp] private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

/-! ### 1. Classification of Non-Local and Maximal Non-Local cnc Sets -/

/-- Every `t1BarCncOf k` ($k \in \mathrm{Fin}\,6$) is a non-local cnc set. -/
lemma isNonLocalCncSet_t1BarCncOf (k : Fin 6) : IsNonLocalCncSet (t1BarCncOf k) := by
  let p := merminVertexParamEquiv.symm (Sum.inl k, (0, 0, 0))
  have hpΩ : p.Ω = t1BarCncOf k := merminVertexParamEquiv_symm_inl_Ω k (0, 0, 0)
  have h0 : (0 : PauliIdx) ∈ t1BarCncOf k := by fin_cases k <;> decide
  have hcl : IsClosedPauliSet (t1BarCncOf k) := by
    rw [isClosedPauliSet_iff]
    fin_cases k <;> decide
  have hnl : ∀ a ∈ t1BarCncOf k, a ≠ 0 → IsNonLocalPauli a := by
    fin_cases k <;> decide
  exact (isNonLocalCncSet_iff _).mpr ⟨(isCncSet_iff _).mpr ⟨h0, hcl, ⟨p.γ, hpΩ ▸ p.hγ⟩⟩, hnl⟩

/-- Every `t2BarCncOf i j` ($i, j \in \mathrm{Fin}\,3$) is a non-local cnc set. -/
lemma isNonLocalCncSet_t2BarCncOf (i j : Fin 3) : IsNonLocalCncSet (t2BarCncOf i j) := by
  let p := merminVertexParamEquiv.symm (Sum.inr (i, j), (0, 0, 0))
  have hpΩ : p.Ω = t2BarCncOf i j := merminVertexParamEquiv_symm_inr_Ω (i, j) (0, 0, 0)
  have h0 : (0 : PauliIdx) ∈ t2BarCncOf i j := by fin_cases i <;> fin_cases j <;> decide
  have hcl : IsClosedPauliSet (t2BarCncOf i j) := by
    rw [isClosedPauliSet_iff]
    fin_cases i <;> fin_cases j <;> decide
  have hnl : ∀ a ∈ t2BarCncOf i j, a ≠ 0 → IsNonLocalPauli a := by
    fin_cases i <;> fin_cases j <;> decide
  exact (isNonLocalCncSet_iff _).mpr ⟨(isCncSet_iff _).mpr ⟨h0, hcl, ⟨p.γ, hpΩ ▸ p.hγ⟩⟩, hnl⟩

/-- Every $\Omega \in \mathrm{maxNonLocalCncFinset}$ is a non-local cnc set. -/
lemma isNonLocalCncSet_of_mem_maxNonLocalCncFinset {Ω : Finset PauliIdx}
    (hΩ : Ω ∈ maxNonLocalCncFinset) : IsNonLocalCncSet Ω := by
  rcases (mem_maxNonLocalCncFinset_iff Ω).mp hΩ with ht1 | ht2
  · obtain ⟨k, rfl⟩ := (mem_t1BarCncFinset_iff_exists Ω).mp ((mem_t1BarCncFinset_iff Ω).mpr ht1)
    exact isNonLocalCncSet_t1BarCncOf k
  · obtain ⟨i, j, rfl⟩ :=
      (mem_t2BarCncFinset_iff_exists Ω).mp ((mem_t2BarCncFinset_iff Ω).mpr ht2)
    exact isNonLocalCncSet_t2BarCncOf i j

/-- The full $10$-element set `{0} ∪ E^{\mathrm{nl}}` admits no non-contextual outcome assignment
(by the Mermin–Peres magic-square parity obstruction), hence is not a cnc set. -/
theorem not_isCncSet_zeroOrNonLocalFinset : ¬ IsCncSet zeroOrNonLocalFinset := by
  intro hcnc
  obtain ⟨_, _, γ, hγ⟩ := (isCncSet_iff _).mp hcnc
  have hmem : ∀ a : NonLocalPauli, a.1 ∈ (zeroOrNonLocalFinset : Set PauliIdx) := fun a =>
    Finset.mem_coe.mpr ((mem_zeroOrNonLocalFinset_iff a.1).mpr (Or.inr a.2))
  have hm0 : idxXX + idxYY = idxZZ ∧ pauliBeta idxXX idxYY = 1 := by decide
  have hm1 : idxXY + idxYZ = idxZX ∧ pauliBeta idxXY idxYZ = 1 := by decide
  have hm2 : idxXZ + idxYX = idxZY ∧ pauliBeta idxXZ idxYX = 1 := by decide
  have hm3 : idxXX + idxYZ = idxZY ∧ pauliBeta idxXX idxYZ = 0 := by decide
  have hm4 : idxXY + idxYX = idxZZ ∧ pauliBeta idxXY idxYX = 0 := by decide
  have hm5 : idxXZ + idxYY = idxZX ∧ pauliBeta idxXZ idxYY = 0 := by decide
  have e0 := hγ idxXX (hmem pXX) idxYY (hmem pYY) (by decide)
  have e1 := hγ idxXY (hmem pXY) idxYZ (hmem pYZ) (by decide)
  have e2 := hγ idxXZ (hmem pXZ) idxYX (hmem pYX) (by decide)
  have e3 := hγ idxXX (hmem pXX) idxYZ (hmem pYZ) (by decide)
  have e4 := hγ idxXY (hmem pXY) idxYX (hmem pYX) (by decide)
  have e5 := hγ idxXZ (hmem pXZ) idxYY (hmem pYY) (by decide)
  rw [hm0.1, hm0.2] at e0
  rw [hm1.1, hm1.2] at e1
  rw [hm2.1, hm2.2] at e2
  rw [hm3.1, hm3.2, zero_add] at e3
  rw [hm4.1, hm4.2, zero_add] at e4
  rw [hm5.1, hm5.2, zero_add] at e5
  have h20 : (2 : ZMod 2) = 0 := rfl
  have h11 : ∀ x : ZMod 2, x + x = 0 := fun x => by
    calc x + x = 2 * x := (two_mul x).symm
      _ = 0 := by rw [h20, zero_mul]
  have h01 : (0 : ZMod 2) = 1 := by
    calc (0 : ZMod 2)
        = (γ idxXX + γ idxYY) + (γ idxXY + γ idxYZ) + (γ idxXZ + γ idxYX) +
            (γ idxXX + γ idxYZ) + (γ idxXY + γ idxYX) + (γ idxXZ + γ idxYY) := by
          rw [add_assoc (γ idxXX) _ _, ← add_assoc (γ idxYY) _ _]
          ring_nf; simp [h20, h11]
      _ = (1 + γ idxZZ) + (1 + γ idxZX) + (1 + γ idxZY) +
            γ idxZY + γ idxZZ + γ idxZX := by
          rw [e0, e1, e2, e3, e4, e5]
      _ = 1 := by
          have h13 : (1 : ZMod 2) + 1 + 1 = 1 := rfl
          calc (1 + γ idxZZ) + (1 + γ idxZX) + (1 + γ idxZY) + γ idxZY + γ idxZZ + γ idxZX
              = (1 + 1 + 1) + (γ idxZZ + γ idxZZ) + (γ idxZX + γ idxZX) + (γ idxZY + γ idxZY) := by
                ring
            _ = 1 := by rw [h13, h11, h11, h11, add_zero, add_zero, add_zero]
  exact zero_ne_one h01

private lemma closed_superset_t1Bar_eq_all {k : Fin 6} {Ω : Finset PauliIdx}
    (hcl : IsClosedPauliSet Ω) (hsub : Ω ⊆ zeroOrNonLocalFinset)
    (hk : t1BarCncOf k ⊂ Ω) : Ω = zeroOrNonLocalFinset := by
  have hcl' := (isClosedPauliSet_iff _).mp hcl
  obtain ⟨e, heΩ, he_not⟩ := Finset.exists_of_ssubset hk
  have he0 : e ≠ 0 := fun h => he_not (h ▸ by fin_cases k <;> decide)
  have henl : IsNonLocalPauli e := by
    rcases (mem_zeroOrNonLocalFinset_iff e).mp (hsub heΩ) with rfl | h
    · exact absurd rfl he0
    · exact h
  let q := nonLocalPauliEquiv ⟨e, henl⟩
  have he_eq : (jointNonLocal q.1 q.2).1 = e :=
    congrArg Subtype.val (nonLocalPauliEquiv.symm_apply_apply ⟨e, henl⟩)
  have hstep1 : ∀ (k : Fin 6) (r c : Fin 3), (jointNonLocal r c).1 ∉ t1BarCncOf k →
      ∀ x ∈ nonLocalPauliFinset,
        x ∈ t1BarCncOf k ∨ x = (jointNonLocal r c).1 ∨
        (∃ a ∈ t1BarCncOf k, symplecticOmega a (jointNonLocal r c).1 = 0 ∧
          a + (jointNonLocal r c).1 = x) ∨
        (∃ a ∈ t1BarCncOf k, ∃ b ∈ t1BarCncOf k,
          symplecticOmega a (jointNonLocal r c).1 = 0 ∧
          symplecticOmega (a + (jointNonLocal r c).1) b = 0 ∧
          (a + (jointNonLocal r c).1) + b = x) ∨
        (∃ a ∈ t1BarCncOf k, ∃ b ∈ t1BarCncOf k, ∃ d ∈ t1BarCncOf k,
          symplecticOmega a (jointNonLocal r c).1 = 0 ∧
          symplecticOmega (a + (jointNonLocal r c).1) b = 0 ∧
          symplecticOmega ((a + (jointNonLocal r c).1) + b) d = 0 ∧
          ((a + (jointNonLocal r c).1) + b) + d = x) := by
    intro k' r c
    fin_cases k' <;> fin_cases r <;> fin_cases c <;> decide
  refine Finset.Subset.antisymm hsub fun x hx => ?_
  rcases (mem_zeroOrNonLocalFinset_iff x).mp hx with rfl | hxnl
  · exact hk.1 (by fin_cases k <;> decide)
  · have hrc_not : (jointNonLocal q.1 q.2).1 ∉ t1BarCncOf k := he_eq.symm ▸ he_not
    have heΩ' : (jointNonLocal q.1 q.2).1 ∈ Ω := he_eq.symm ▸ heΩ
    rcases hstep1 k q.1 q.2 hrc_not x (mem_nonLocalPauliFinset_iff.mpr hxnl) with
      h1 | rfl | ⟨a, ha, hω1, rfl⟩ | ⟨a, ha, b, hb, hω1, hω2, rfl⟩ |
        ⟨a, ha, b, hb, d, hd, hω1, hω2, hω3, rfl⟩
    · exact hk.1 h1
    · exact heΩ'
    · exact hcl' a (hk.1 ha) _ heΩ' hω1
    · exact hcl' _ (hcl' a (hk.1 ha) _ heΩ' hω1) b (hk.1 hb) hω2
    · exact hcl' _ (hcl' _ (hcl' a (hk.1 ha) _ heΩ' hω1) b (hk.1 hb) hω2) d (hk.1 hd) hω3

private lemma closed_superset_t2Bar_eq_all {i j : Fin 3} {Ω : Finset PauliIdx}
    (hcl : IsClosedPauliSet Ω) (hsub : Ω ⊆ zeroOrNonLocalFinset)
    (hij : t2BarCncOf i j ⊂ Ω) : Ω = zeroOrNonLocalFinset := by
  have hcl' := (isClosedPauliSet_iff _).mp hcl
  obtain ⟨e, heΩ, he_not⟩ := Finset.exists_of_ssubset hij
  have he0 : e ≠ 0 := fun h => he_not (h ▸ by fin_cases i <;> fin_cases j <;> decide)
  have henl : IsNonLocalPauli e := by
    rcases (mem_zeroOrNonLocalFinset_iff e).mp (hsub heΩ) with rfl | h
    · exact absurd rfl he0
    · exact h
  let q := nonLocalPauliEquiv ⟨e, henl⟩
  have he_eq : (jointNonLocal q.1 q.2).1 = e :=
    congrArg Subtype.val (nonLocalPauliEquiv.symm_apply_apply ⟨e, henl⟩)
  have hstep : ∀ (i' j' r c : Fin 3), (jointNonLocal r c).1 ∉ t2BarCncOf i' j' →
      ∀ x ∈ nonLocalPauliFinset,
        x ∈ t2BarCncOf i' j' ∨ x = (jointNonLocal r c).1 ∨
        (∃ a ∈ t2BarCncOf i' j', symplecticOmega a (jointNonLocal r c).1 = 0 ∧
          a + (jointNonLocal r c).1 = x) ∨
        (∃ a ∈ t2BarCncOf i' j', ∃ b ∈ t2BarCncOf i' j',
          symplecticOmega a (jointNonLocal r c).1 = 0 ∧
          symplecticOmega (a + (jointNonLocal r c).1) b = 0 ∧
          (a + (jointNonLocal r c).1) + b = x) := by
    intro i' j' r c
    fin_cases i' <;> fin_cases j' <;> fin_cases r <;> fin_cases c <;> decide
  refine Finset.Subset.antisymm hsub fun x hx => ?_
  rcases (mem_zeroOrNonLocalFinset_iff x).mp hx with rfl | hxnl
  · exact hij.1 (by fin_cases i <;> fin_cases j <;> decide)
  · have hrc_not : (jointNonLocal q.1 q.2).1 ∉ t2BarCncOf i j := he_eq.symm ▸ he_not
    have heΩ' : (jointNonLocal q.1 q.2).1 ∈ Ω := he_eq.symm ▸ heΩ
    rcases hstep i j q.1 q.2 hrc_not x (mem_nonLocalPauliFinset_iff.mpr hxnl) with
      h1 | rfl | ⟨a, ha, hω1, rfl⟩ | ⟨a, ha, b, hb, hω1, hω2, rfl⟩
    · exact hij.1 h1
    · exact heΩ'
    · exact hcl' a (hij.1 ha) _ heΩ' hω1
    · exact hcl' _ (hcl' a (hij.1 ha) _ heΩ' hω1) b (hij.1 hb) hω2

/-- For two distinct non-local maximal isotropic subspaces $I, I'$, their union $I \cup I'$ is a
cnc set if and only if $|I \cap I'| = 2$. -/
theorem isCncSet_union_iff_card_inter_eq_two {I I' : Finset PauliIdx}
    (hI : I ∈ nonLocalMaxIsotropicFinset) (hI' : I' ∈ nonLocalMaxIsotropicFinset)
    (hne : I ≠ I') :
    IsCncSet (I ∪ I') ↔ (I ∩ I').card = 2 := by
  constructor
  · intro hcnc
    obtain ⟨k1, rfl⟩ := (mem_nonLocalMaxIsotropicFinset_iff I).mp hI
    obtain ⟨k2, rfl⟩ := (mem_nonLocalMaxIsotropicFinset_iff I').mp hI'
    have hk12 : k1 ≠ k2 := fun h => hne (h ▸ rfl)
    have hnotcl : ∀ a b : Fin 6, a ≠ b → (nonLocalIsoSubspace a ∩ nonLocalIsoSubspace b).card ≠ 2 →
        ¬ IsClosedPauliSet (nonLocalIsoSubspace a ∪ nonLocalIsoSubspace b) := by
      intro a b
      fin_cases a <;> fin_cases b <;> decide
    by_contra hcard
    exact hnotcl k1 k2 hk12 hcard ((isCncSet_iff _).mp hcnc).2.1
  · intro hcard
    have ht2 : IsT2BarCncSet (I ∪ I') := (isT2BarCncSet_iff _).mpr ⟨I, hI, I', hI', hcard, rfl⟩
    exact ((isNonLocalCncSet_iff _).mp (isNonLocalCncSet_of_mem_maxNonLocalCncFinset
      ((mem_maxNonLocalCncFinset_iff _).mpr (Or.inr ht2)))).1

/-- Classification of all non-local cnc sets: every non-local cnc set $\Omega$ is contained in
some $\Omega_{\max} \in \mathrm{maxNonLocalCncFinset}$; moreover, if
$\Omega \notin \mathrm{maxNonLocalCncFinset}$, then either $|\Omega| \le 3$ or
$\Omega \in \mathrm{nonLocalMaxIsotropicFinset}$. -/
lemma nonLocalCncSet_structure {Ω : Finset PauliIdx} (hΩ : IsNonLocalCncSet Ω) :
    (∃ M ∈ maxNonLocalCncFinset, Ω ⊆ M) ∧
      (Ω ∉ maxNonLocalCncFinset → Ω.card ≤ 3 ∨ Ω ∈ nonLocalMaxIsotropicFinset) := by
  obtain ⟨hcnc, hnlΩ⟩ := (isNonLocalCncSet_iff _).mp hΩ
  obtain ⟨h0, hcl, _⟩ := (isCncSet_iff _).mp hcnc
  have hcl' := (isClosedPauliSet_iff _).mp hcl
  have hsub0 : Ω ⊆ zeroOrNonLocalFinset := fun a ha => by
    by_cases ha0 : a = 0
    · simp [ha0]
    · exact (mem_zeroOrNonLocalFinset_iff a).mpr (Or.inr (hnlΩ a ha ha0))
  have hne_all : Ω ≠ zeroOrNonLocalFinset := fun h =>
    not_isCncSet_zeroOrNonLocalFinset (h ▸ hcnc)
  by_cases hcomm : ∃ a ∈ Ω, ∃ b ∈ Ω, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ symplecticOmega a b = 0
  · obtain ⟨a, haΩ, b, hbΩ, ha0, hb0, hab, hω⟩ := hcomm
    have hanl : IsNonLocalPauli a := hnlΩ a haΩ ha0
    have hbnl : IsNonLocalPauli b := hnlΩ b hbΩ hb0
    let p1 := nonLocalPauliEquiv ⟨a, hanl⟩
    let p2 := nonLocalPauliEquiv ⟨b, hbnl⟩
    have ha_eq : (jointNonLocal p1.1 p1.2).1 = a :=
      congrArg Subtype.val (nonLocalPauliEquiv.symm_apply_apply ⟨a, hanl⟩)
    have hb_eq : (jointNonLocal p2.1 p2.2).1 = b :=
      congrArg Subtype.val (nonLocalPauliEquiv.symm_apply_apply ⟨b, hbnl⟩)
    have hiso : ∀ i1 j1 i2 j2 : Fin 3, (i1, j1) ≠ (i2, j2) →
        symplecticOmega (jointNonLocal i1 j1).1 (jointNonLocal i2 j2).1 = 0 →
        ∃ k : Fin 6, ∀ x ∈ zeroOrNonLocalFinset,
          x ∈ nonLocalIsoSubspace k ↔
            x = 0 ∨ x = (jointNonLocal i1 j1).1 ∨ x = (jointNonLocal i2 j2).1 ∨
              x = (jointNonLocal i1 j1).1 + (jointNonLocal i2 j2).1 := by
      intro i1 j1 i2 j2
      fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2 <;> decide
    have hp12 : p1 ≠ p2 := fun h => hab (ha_eq.symm.trans (by rw [h]; exact hb_eq))
    obtain ⟨k, hk_ext⟩ := hiso p1.1 p1.2 p2.1 p2.2 hp12 (by rwa [ha_eq, hb_eq])
    have hk_sub_zero : nonLocalIsoSubspace k ⊆ zeroOrNonLocalFinset := by
      fin_cases k <;> decide
    have hI_sub : nonLocalIsoSubspace k ⊆ Ω := fun x hx => by
      rcases (hk_ext x (hk_sub_zero hx)).mp hx with rfl | hx1 | hx2 | hx3
      · exact h0
      · exact hx1 ▸ ha_eq ▸ haΩ
      · exact hx2 ▸ hb_eq ▸ hbΩ
      · rw [hx3, ha_eq, hb_eq]; exact hcl' a haΩ b hbΩ hω
    by_cases hI_eq : Ω = nonLocalIsoSubspace k
    · subst hI_eq
      have hsup : ∀ k' : Fin 6, ∃ i j : Fin 3, nonLocalIsoSubspace k' ⊆ t2BarCncOf i j := by
        intro k'; fin_cases k' <;> decide
      obtain ⟨i, j, hij⟩ := hsup k
      have hm : t2BarCncOf i j ∈ maxNonLocalCncFinset :=
        (mem_maxNonLocalCncFinset_iff _).mpr (Or.inr
          ((mem_t2BarCncFinset_iff _).mp ((mem_t2BarCncFinset_iff_exists _).mpr ⟨i, j, rfl⟩)))
      exact ⟨⟨t2BarCncOf i j, hm, hij⟩,
        fun _ => Or.inr ((mem_nonLocalMaxIsotropicFinset_iff _).mpr ⟨k, rfl⟩)⟩
    · obtain ⟨d, hdΩ, hd_not⟩ := Finset.exists_of_ssubset
        (Finset.ssubset_iff_subset_ne.mpr ⟨hI_sub, Ne.symm hI_eq⟩)
      have hd0 : d ≠ 0 := fun h => hd_not (h ▸ (isMaxIsotropic_nonLocalIsoSubspace k).1)
      have hdnl : IsNonLocalPauli d := hnlΩ d hdΩ hd0
      let pd := nonLocalPauliEquiv ⟨d, hdnl⟩
      have hd_eq : (jointNonLocal pd.1 pd.2).1 = d :=
        congrArg Subtype.val (nonLocalPauliEquiv.symm_apply_apply ⟨d, hdnl⟩)
      have htri2 : ∀ (k' : Fin 6) (r c : Fin 3),
          (jointNonLocal r c).1 ∉ nonLocalIsoSubspace k' →
          ∃ k2 : Fin 6,
            (jointNonLocal r c).1 ∈ nonLocalIsoSubspace k2 ∧
            (nonLocalIsoSubspace k' ∩ nonLocalIsoSubspace k2).card = 2 := by
        intro k' r c
        fin_cases k' <;> fin_cases r <;> fin_cases c <;> decide
      obtain ⟨k2, hd2, hcard2⟩ := htri2 k pd.1 pd.2 (hd_eq.symm ▸ hd_not)
      have hinter_er : ((nonLocalIsoSubspace k ∩ nonLocalIsoSubspace k2).erase 0).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr
          ⟨(isMaxIsotropic_nonLocalIsoSubspace k).1, (isMaxIsotropic_nonLocalIsoSubspace k2).1⟩),
          hcard2]
      obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega :
        0 < ((nonLocalIsoSubspace k ∩ nonLocalIsoSubspace k2).erase 0).card)
      have hy0_ne : y0 ≠ 0 := (Finset.mem_erase.mp hy0).1
      have hyk : y0 ∈ nonLocalIsoSubspace k :=
        (Finset.mem_inter.mp (Finset.mem_erase.mp hy0).2).1
      have hy2 : y0 ∈ nonLocalIsoSubspace k2 :=
        (Finset.mem_inter.mp (Finset.mem_erase.mp hy0).2).2
      let y : NonLocalPauli := ⟨y0, (isNonLocalMaxIsotropic_nonLocalIsoSubspace k).2 y0 hyk hy0_ne⟩
      have hne_yd : y ≠ ⟨d, hdnl⟩ := fun heq => hd_not (by
        have hval : y0 = d := congrArg Subtype.val heq
        exact hval ▸ hyk)
      have hd2' : d ∈ nonLocalIsoSubspace k2 := by
        rw [← hd_eq]
        exact hd2
      have hnl2 := isNonLocalMaxIsotropic_nonLocalIsoSubspace k2
      have hωyd : symplecticOmega y0 d = 0 := hnl2.1.2.2.1 y0 hy2 d hd2'
      have hy0d : y0 ≠ d := fun heq => hne_yd (Subtype.ext heq)
      have hy0_add_d_ne : y0 + d ≠ 0 := fun hadd => hy0d (by
        calc y0 = y0 + (d + d) := by rw [CharTwo.add_self_eq_zero, add_zero]
          _ = (y0 + d) + d := (add_assoc _ _ _).symm
          _ = d := by rw [hadd, zero_add])
      have hk2_eq : nonLocalIsoSubspace k2 = {0, y0, d, y0 + d} := by
        have hsub : ({0, y0, d, y0 + d} : Finset PauliIdx) ⊆ nonLocalIsoSubspace k2 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          exacts [hnl2.1.1, hy2, hd2', hnl2.1.2.1 y0 hy2 d hd2']
        have hcard4 : ({0, y0, d, y0 + d} : Finset PauliIdx).card = 4 := by
          have hd_ne_sum : d ≠ y0 + d := fun h =>
            hy0_ne.symm (add_right_cancel ((zero_add d).trans h))
          have hy0_ne_sum : y0 ≠ y0 + d := fun h =>
            hd0.symm (add_left_cancel ((add_zero y0).trans h))
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hd_ne_sum]
          · simp [hy0d, hy0_ne_sum]
          · simp [hy0_ne.symm, hd0.symm, hy0_add_d_ne.symm]
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hnl2.1.2.2.2, hcard4])).symm
      have hk2_sub : nonLocalIsoSubspace k2 ⊆ Ω := fun x hx => by
        rw [hk2_eq] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact h0
        · exact hI_sub hyk
        · exact hdΩ
        · exact hcl' _ (hI_sub hyk) _ hdΩ hωyd
      have ht2_mem : nonLocalIsoSubspace k ∪ nonLocalIsoSubspace k2 ∈ t2BarCncFinset :=
        (mem_t2BarCncFinset_iff _).mpr ((isT2BarCncSet_iff _).mpr
          ⟨_, (mem_nonLocalMaxIsotropicFinset_iff _).mpr ⟨k, rfl⟩,
           _, (mem_nonLocalMaxIsotropicFinset_iff _).mpr ⟨k2, rfl⟩, hcard2, rfl⟩)
      obtain ⟨i, j, hij_eq⟩ := (mem_t2BarCncFinset_iff_exists _).mp ht2_mem
      have ht2_sub : t2BarCncOf i j ⊆ Ω :=
        hij_eq ▸ Finset.union_subset hI_sub hk2_sub
      have ht2_eq : Ω = t2BarCncOf i j := by
        by_contra hne2
        exact hne_all (closed_superset_t2Bar_eq_all hcl hsub0
          (Finset.ssubset_iff_subset_ne.mpr ⟨ht2_sub, Ne.symm hne2⟩))
      have hm : t2BarCncOf i j ∈ maxNonLocalCncFinset :=
        (mem_maxNonLocalCncFinset_iff _).mpr (Or.inr
          ((mem_t2BarCncFinset_iff _).mp ((mem_t2BarCncFinset_iff_exists _).mpr ⟨i, j, rfl⟩)))
      exact ⟨⟨t2BarCncOf i j, hm, ht2_eq.le⟩, fun hnot => absurd (ht2_eq ▸ hm) hnot⟩
  · push Not at hcomm
    have hanti : ∀ a ∈ Ω.erase 0, ∀ b ∈ Ω.erase 0, a ≠ b → symplecticOmega a b = 1 := by
      intro a ha b hb hab
      have h01 := zmod2_cases (symplecticOmega a b)
      rcases h01 with h0ω | h1ω
      · exact absurd h0ω (hcomm a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
          (Finset.ne_of_mem_erase ha) (Finset.ne_of_mem_erase hb) hab)
      · exact h1ω
    by_cases hle1 : (Ω.erase 0).card ≤ 1
    · have hcard : Ω.card ≤ 2 := by
        have hc := Finset.card_erase_of_mem h0; omega
      obtain ⟨k, hk⟩ : ∃ k : Fin 6, Ω ⊆ t1BarCncOf k := by
        rcases Nat.eq_zero_or_pos (Ω.erase 0).card with h0c | hpos
        · refine ⟨0, fun x hx => ?_⟩
          by_cases hx0 : x = 0
          · subst hx0; decide
          · exact absurd (Finset.mem_erase.mpr ⟨hx0, hx⟩) (Finset.card_eq_zero.mp h0c ▸ by simp)
        · have hc1 : (Ω.erase 0).card = 1 := by omega
          obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hc1
          have haΩ : a ∈ Ω := Finset.mem_of_mem_erase (ha_eq ▸ Finset.mem_singleton_self a)
          have ha0 : a ≠ 0 := Finset.ne_of_mem_erase (ha_eq ▸ Finset.mem_singleton_self a)
          let pa := nonLocalPauliEquiv ⟨a, hnlΩ a haΩ ha0⟩
          have ha_eq' : (jointNonLocal pa.1 pa.2).1 = a :=
            congrArg Subtype.val (nonLocalPauliEquiv.symm_apply_apply ⟨a, hnlΩ a haΩ ha0⟩)
          have hmem_row : ∀ r c : Fin 3,
              (0 : PauliIdx) ∈ t1BarCncOf (r.castAdd 3) ∧
              (jointNonLocal r c).1 ∈ t1BarCncOf (r.castAdd 3) := by
            intro r c; fin_cases r <;> fin_cases c <;> decide
          refine ⟨pa.1.castAdd 3, fun x hx => ?_⟩
          by_cases hx0 : x = 0
          · exact hx0 ▸ (hmem_row pa.1 pa.2).1
          · have hxa : x = a := Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_erase.mpr ⟨hx0, hx⟩)
            rw [hxa, ← ha_eq']
            exact (hmem_row pa.1 pa.2).2
      have hm : t1BarCncOf k ∈ maxNonLocalCncFinset :=
        (mem_maxNonLocalCncFinset_iff _).mpr (Or.inl
          ((mem_t1BarCncFinset_iff _).mp ((mem_t1BarCncFinset_iff_exists _).mpr ⟨k, rfl⟩)))
      exact ⟨⟨t1BarCncOf k, hm, hk⟩, fun _ => Or.inl (by omega)⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Ω.erase 0).card)
      let pa := nonLocalPauliEquiv
        ⟨a, hnlΩ a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)⟩
      let pb := nonLocalPauliEquiv
        ⟨b, hnlΩ b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)⟩
      have ha_eq : (jointNonLocal pa.1 pa.2).1 = a :=
        congrArg Subtype.val (nonLocalPauliEquiv.symm_apply_apply _)
      have hb_eq : (jointNonLocal pb.1 pb.2).1 = b :=
        congrArg Subtype.val (nonLocalPauliEquiv.symm_apply_apply _)
      have hpair : ∀ i1 j1 i2 j2 : Fin 3,
          symplecticOmega (jointNonLocal i1 j1).1 (jointNonLocal i2 j2).1 = 1 →
          ∃ k : Fin 6, ∀ r c : Fin 3,
            ((jointNonLocal r c).1 = (jointNonLocal i1 j1).1 ∨
              symplecticOmega (jointNonLocal i1 j1).1 (jointNonLocal r c).1 = 1) →
            ((jointNonLocal r c).1 = (jointNonLocal i2 j2).1 ∨
              symplecticOmega (jointNonLocal i2 j2).1 (jointNonLocal r c).1 = 1) →
            (jointNonLocal r c).1 ∈ t1BarCncOf k := by
        intro i1 j1 i2 j2
        fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2 <;> decide
      obtain ⟨k, hmem_k⟩ := hpair pa.1 pa.2 pb.1 pb.2
        (by rw [ha_eq, hb_eq]; exact hanti a ha b hb hab)
      have hsub_k : Ω ⊆ t1BarCncOf k := fun x hx => by
        by_cases hx0 : x = 0
        · subst hx0; fin_cases k <;> decide
        · have hxe : x ∈ Ω.erase 0 := Finset.mem_erase.mpr ⟨hx0, hx⟩
          let px := nonLocalPauliEquiv ⟨x, hnlΩ x hx hx0⟩
          have hx_eq : (jointNonLocal px.1 px.2).1 = x :=
            congrArg Subtype.val (nonLocalPauliEquiv.symm_apply_apply _)
          rw [← hx_eq]
          refine hmem_k px.1 px.2 ?_ ?_
          · by_cases hax : x = a
            · exact Or.inl (hx_eq.trans (hax.trans ha_eq.symm))
            · exact Or.inr (by rw [ha_eq, hx_eq]; exact hanti a ha x hxe (Ne.symm hax))
          · by_cases hbx : x = b
            · exact Or.inl (hx_eq.trans (hbx.trans hb_eq.symm))
            · exact Or.inr (by rw [hb_eq, hx_eq]; exact hanti b hb x hxe (Ne.symm hbx))
      have hm : t1BarCncOf k ∈ maxNonLocalCncFinset :=
        (mem_maxNonLocalCncFinset_iff _).mpr (Or.inl
          ((mem_t1BarCncFinset_iff _).mp ((mem_t1BarCncFinset_iff_exists _).mpr ⟨k, rfl⟩)))
      refine ⟨⟨t1BarCncOf k, hm, hsub_k⟩, fun hnot => Or.inl ?_⟩
      have hne_k : Ω ≠ t1BarCncOf k := fun h => hnot (h ▸ hm)
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_k, hne_k⟩)
      rw [card_t1BarCncOf] at hlt
      omega

/-- Sharp classification of maximal non-local cnc sets: `IsMaxNonLocalCncSet Ω` holds if and only
if $\Omega \in \mathrm{maxNonLocalCncFinset}$ ($6$ of type $\bar T_1$ and $9$ of type
$\bar T_2$). -/
theorem isMaxNonLocalCncSet_iff_mem (Ω : Finset PauliIdx) :
    IsMaxNonLocalCncSet Ω ↔ Ω ∈ maxNonLocalCncFinset := by
  rw [isMaxNonLocalCncSet_iff]
  constructor
  · rintro ⟨hΩ, hmax⟩
    obtain ⟨⟨M, hM, hsub⟩, _⟩ := nonLocalCncSet_structure hΩ
    exact hmax M (isNonLocalCncSet_of_mem_maxNonLocalCncFinset hM) hsub ▸ hM
  · intro hΩ
    refine ⟨isNonLocalCncSet_of_mem_maxNonLocalCncFinset hΩ, fun Ω' hΩ' hsub => ?_⟩
    by_contra hne
    obtain ⟨hcnc', hnl'⟩ := (isNonLocalCncSet_iff _).mp hΩ'
    have hcl' := ((isCncSet_iff _).mp hcnc').2.1
    have hss : Ω ⊂ Ω' := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩
    have hsub0 : Ω' ⊆ zeroOrNonLocalFinset := fun a ha => by
      by_cases ha0 : a = 0
      · simp [ha0]
      · exact (mem_zeroOrNonLocalFinset_iff a).mpr (Or.inr (hnl' a ha ha0))
    have hall : Ω' = zeroOrNonLocalFinset := by
      rcases (mem_maxNonLocalCncFinset_iff Ω).mp hΩ with ht1 | ht2
      · obtain ⟨k, rfl⟩ :=
          (mem_t1BarCncFinset_iff_exists Ω).mp ((mem_t1BarCncFinset_iff Ω).mpr ht1)
        exact closed_superset_t1Bar_eq_all hcl' hsub0 hss
      · obtain ⟨i, j, rfl⟩ :=
          (mem_t2BarCncFinset_iff_exists Ω).mp ((mem_t2BarCncFinset_iff Ω).mpr ht2)
        exact closed_superset_t2Bar_eq_all hcl' hsub0 hss
    exact not_isCncSet_zeroOrNonLocalFinset (hall ▸ hcnc')

/-- Each maximal non-local cnc set $\Omega \in \mathrm{maxNonLocalCncFinset}$ admits exactly $8$
zero-padded outcome assignments (`MerminVertexParam` bundles). -/
theorem card_merminVertexParam_with_Ω {Ω : Finset PauliIdx} (hΩ : Ω ∈ maxNonLocalCncFinset) :
    (Finset.univ.filter (fun p : MerminVertexParam => p.Ω = Ω)).card = 8 := by
  rcases (mem_maxNonLocalCncFinset_iff Ω).mp hΩ with ht1 | ht2
  · obtain ⟨k, rfl⟩ := (mem_t1BarCncFinset_iff_exists Ω).mp ((mem_t1BarCncFinset_iff Ω).mpr ht1)
    let f : ZMod 2 × ZMod 2 × ZMod 2 → MerminVertexParam :=
      fun c => merminVertexParamEquiv.symm (Sum.inl k, c)
    have hf_inj : Function.Injective f := fun c1 c2 h =>
      (Prod.mk.inj (merminVertexParamEquiv.symm.injective h)).2
    have hset : Finset.univ.filter (fun p : MerminVertexParam => p.Ω = t1BarCncOf k) =
        Finset.univ.image f := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hp
        have heq := merminVertexParamEquiv.symm_apply_apply p
        rcases hm : merminVertexParamEquiv p with ⟨k' | q, c⟩
        · rw [hm] at heq
          have hΩeq : t1BarCncOf k' = p.Ω :=
            (merminVertexParamEquiv_symm_inl_Ω k' c).symm.trans (congrArg MerminVertexParam.Ω heq)
          have hk' : k' = k := t1BarCncOf_injective (hΩeq.trans hp)
          subst hk'
          exact ⟨c, heq⟩
        · exfalso
          rw [hm] at heq
          have hq : t2BarCncOf q.1 q.2 = t1BarCncOf k :=
            ((merminVertexParamEquiv_symm_inr_Ω q c).symm.trans
              (congrArg MerminVertexParam.Ω heq)).trans hp
          exact Finset.disjoint_right.mp disjoint_t1BarCncFinset_t2BarCncFinset
            ((mem_t2BarCncFinset_iff_exists _).mpr ⟨q.1, q.2, hq⟩)
            ((mem_t1BarCncFinset_iff_exists _).mpr ⟨k, rfl⟩)
      · rintro ⟨c, rfl⟩
        exact merminVertexParamEquiv_symm_inl_Ω k c
    rw [hset, Finset.card_image_of_injective _ hf_inj]
    decide
  · obtain ⟨i, j, rfl⟩ :=
      (mem_t2BarCncFinset_iff_exists Ω).mp ((mem_t2BarCncFinset_iff Ω).mpr ht2)
    let f : ZMod 2 × ZMod 2 × ZMod 2 → MerminVertexParam :=
      fun c => merminVertexParamEquiv.symm (Sum.inr (i, j), c)
    have hf_inj : Function.Injective f := fun c1 c2 h =>
      (Prod.mk.inj (merminVertexParamEquiv.symm.injective h)).2
    have hset : Finset.univ.filter (fun p : MerminVertexParam => p.Ω = t2BarCncOf i j) =
        Finset.univ.image f := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hp
        have heq := merminVertexParamEquiv.symm_apply_apply p
        rcases hm : merminVertexParamEquiv p with ⟨k' | q, c⟩
        · exfalso
          rw [hm] at heq
          have hk' : t1BarCncOf k' = t2BarCncOf i j :=
            ((merminVertexParamEquiv_symm_inl_Ω k' c).symm.trans
              (congrArg MerminVertexParam.Ω heq)).trans hp
          exact Finset.disjoint_left.mp disjoint_t1BarCncFinset_t2BarCncFinset
            ((mem_t1BarCncFinset_iff_exists _).mpr ⟨k', hk'⟩)
            ((mem_t2BarCncFinset_iff_exists _).mpr ⟨i, j, rfl⟩)
        · rw [hm] at heq
          have hΩeq : t2BarCncOf q.1 q.2 = p.Ω :=
            (merminVertexParamEquiv_symm_inr_Ω q c).symm.trans (congrArg MerminVertexParam.Ω heq)
          have hq : q = (i, j) := t2BarCncOf_injective (hΩeq.trans hp)
          subst hq
          exact ⟨c, heq⟩
      · rintro ⟨c, rfl⟩
        exact merminVertexParamEquiv_symm_inr_Ω (i, j) c
    rw [hset, Finset.card_image_of_injective _ hf_inj]
    decide

/-- Canonical `MerminVertexParam` realizing `repT1BarVertex`. -/
noncomputable def repT1BarParam : MerminVertexParam :=
  merminVertexParamEquiv.symm (Sum.inl 0, (0, 0, 0))

/-- `merminVertex repT1BarParam` equals `repT1BarVertex`. -/
@[simp] lemma merminVertex_repT1BarParam : merminVertex repT1BarParam = repT1BarVertex := by
  ext a
  obtain ⟨⟨i, j⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
  change merminVertex repT1BarParam (jointNonLocal i j) = repT1BarVertex (jointNonLocal i j)
  rw [repT1BarVertex_def, mkNonLocalVec_jointNonLocal, merminVertex_apply, repT1BarParam,
    merminVertexParamEquiv_symm_inl_Ω, merminVertexParamEquiv_symm_inl_γ]
  have hmem : ∀ r c : Fin 3,
      ((jointNonLocal r c).1 ∈ t1BarCncOf 0 ↔ r = 0) ∧
      mkT1BarGamma 0 (0, 0, 0) (jointNonLocal r c).1 = 0 := by decide
  obtain ⟨hm, hg⟩ := hmem i j
  fin_cases i <;> fin_cases j <;> simp_all

/-- `repT1BarVertex` belongs to `merminT1VertexFinset`. -/
lemma repT1BarVertex_mem_merminT1VertexFinset : repT1BarVertex ∈ merminT1VertexFinset := by
  rw [mem_merminT1VertexFinset_iff]
  exact ⟨repT1BarParam, (mem_t1BarCncFinset_iff_exists _).mpr
    ⟨0, (merminVertexParamEquiv_symm_inl_Ω 0 (0, 0, 0)).symm⟩, merminVertex_repT1BarParam⟩

/-- Canonical `MerminVertexParam` realizing `canonV`. -/
noncomputable def canonVParam : MerminVertexParam :=
  merminVertexParamEquiv.symm (Sum.inr (2, 2), (0, 0, 0))

/-- `merminVertex canonVParam` equals `canonV`. -/
@[simp] lemma merminVertex_canonVParam : merminVertex canonVParam = canonV := by
  ext a
  obtain ⟨⟨i, j⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
  change merminVertex canonVParam (jointNonLocal i j) = canonV (jointNonLocal i j)
  rw [canonV_def, mkNonLocalVec_jointNonLocal, merminVertex_apply, canonVParam,
    merminVertexParamEquiv_symm_inr_Ω, merminVertexParamEquiv_symm_inr_γ]
  have hmem : ∀ r c : Fin 3,
      ((jointNonLocal r c).1 ∈ t2BarCncOf 2 2 ↔ (r = 0 ∧ c = 0) ∨ (r = 0 ∧ c = 1) ∨
        (r = 1 ∧ c = 0) ∨ (r = 1 ∧ c = 1) ∨ (r = 2 ∧ c = 2)) ∧
      mkT2BarGamma 2 2 (0, 0, 0) (jointNonLocal r c).1 =
        if r = 1 ∧ c = 1 then 1 else 0 := by decide
  obtain ⟨hm, hg⟩ := hmem i j
  fin_cases i <;> fin_cases j <;> simp_all

/-- `canonV` belongs to `merminT2VertexFinset`. -/
lemma canonV_mem_merminT2VertexFinset : canonV ∈ merminT2VertexFinset := by
  rw [mem_merminT2VertexFinset_iff]
  exact ⟨canonVParam, (mem_t2BarCncFinset_iff_exists _).mpr
    ⟨2, 2, (merminVertexParamEquiv_symm_inr_Ω (2, 2) (0, 0, 0)).symm⟩, merminVertex_canonVParam⟩

/-- Canonical `MerminVertexParam` realizing `canonVPrime`. -/
noncomputable def canonVPrimeParam : MerminVertexParam :=
  merminVertexParamEquiv.symm (Sum.inr (0, 0), (0, 1, 1))

/-- `merminVertex canonVPrimeParam` equals `canonVPrime`. -/
@[simp] lemma merminVertex_canonVPrimeParam : merminVertex canonVPrimeParam = canonVPrime := by
  ext a
  obtain ⟨⟨i, j⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
  change merminVertex canonVPrimeParam (jointNonLocal i j) = canonVPrime (jointNonLocal i j)
  rw [canonVPrime_def, mkNonLocalVec_jointNonLocal, merminVertex_apply, canonVPrimeParam,
    merminVertexParamEquiv_symm_inr_Ω, merminVertexParamEquiv_symm_inr_γ]
  have hmem : ∀ r c : Fin 3,
      ((jointNonLocal r c).1 ∈ t2BarCncOf 0 0 ↔ (r = 0 ∧ c = 0) ∨ (r = 1 ∧ c = 1) ∨
        (r = 1 ∧ c = 2) ∨ (r = 2 ∧ c = 1) ∨ (r = 2 ∧ c = 2)) ∧
      mkT2BarGamma 0 0 (0, 1, 1) (jointNonLocal r c).1 =
        if (r = 1 ∧ c = 1) ∨ (r = 1 ∧ c = 2) ∨ (r = 2 ∧ c = 1) then 1 else 0 := by decide
  obtain ⟨hm, hg⟩ := hmem i j
  fin_cases i <;> fin_cases j <;> simp_all

/-- `canonVPrime` belongs to `merminT2VertexFinset`. -/
lemma canonVPrime_mem_merminT2VertexFinset : canonVPrime ∈ merminT2VertexFinset := by
  rw [mem_merminT2VertexFinset_iff]
  exact ⟨canonVPrimeParam, (mem_t2BarCncFinset_iff_exists _).mpr
    ⟨0, 0, (merminVertexParamEquiv_symm_inr_Ω (0, 0) (0, 1, 1)).symm⟩,
    merminVertex_canonVPrimeParam⟩

end Papers.arxiv_2312_10734
