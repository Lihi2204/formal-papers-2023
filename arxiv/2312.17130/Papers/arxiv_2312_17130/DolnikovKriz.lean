module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Steiner, "Hadwiger’s conjecture and
   topological bounds", arXiv:2312.17130 (v2), https://arxiv.org/abs/2312.17130, DOI:
   https://doi.org/10.1016/j.ejc.2024.104033. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17130.Defs

import PaperLib.Topology.BorsukUlam.OctahedralTucker

/-!
# The Dol'nikov–Kříž Lower Bound on the Chromatic Number

This module formalizes the Dol'nikov–Kříž theorem from Section 1 of Raphael Steiner, *"Hadwiger's
conjecture and topological bounds"* (`arXiv:2312.17130v2`), proving via the octahedral Tucker lemma
(`octahedral_tucker_fin`) that every graph `G` admitting a Kneser representation `H` on a finite
vertex type `V` without empty hyperedges (`∅ ∉ E(H)`) satisfies
`twoColorabilityDefect H ≤ G.chromaticNumber`.

## Main declarations

* `dolnikov_kriz_colorable`: if `IsKneserRepresentation G H` with `[Finite V]` and `∅ ∉ E(H)`,
  then `G.Colorable k → twoColorabilityDefect H ≤ (k : ℕ∞)`.
* `dolnikov_kriz_chromaticNumber`: if `IsKneserRepresentation G H` with `[Finite V]` and
  `∅ ∉ E(H)`, then `twoColorabilityDefect H ≤ G.chromaticNumber`.

## Source correspondence

Corresponds to `main.tex`, Section 1 (`main.tex:134-136`): the
Dol'nikov–Kříž theorem (`dolnikov_kriz_colorable`, `dolnikov_kriz_chromaticNumber`).

## Formalization Notes

In Definition 3 and the Dol'nikov–Kříž theorem (`main.tex:125-136`), hypergraphs in Kneser and
colorability-defect theory implicitly exclude the empty hyperedge (`∅ ∉ E(H)`, equivalently
`H.HasNonemptyEdges`); see `exists_empty_hyperedge_not_twoColorableAfterDeletion` in `Defs.lean`
and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_17130

open SimpleGraph Finset Hypergraph

section DolnikovKrizBound

variable {V W : Type*}

private def dkVpos {N : ℕ} (eV : V ≃ Fin N) (σ : Fin N → SignType) : Set V := {v | σ (eV v) = 1}
private def dkVneg {N : ℕ} (eV : V ≃ Fin N) (σ : Fin N → SignType) : Set V := {v | σ (eV v) = -1}
private def dkUzero [Fintype V] {N : ℕ} (eV : V ≃ Fin N) (σ : Fin N → SignType) : Finset V :=
  Finset.univ.filter fun v ↦ σ (eV v) = 0

private lemma dkUzero_card_add_signSupport [Fintype V] {N : ℕ} (eV : V ≃ Fin N)
    (σ : Fin N → SignType) :
    (dkUzero eV σ).card + (SignVec.signSupport σ).card = N := by
  classical
  have hcard_supp : (SignVec.signSupport σ).card =
      (Finset.univ.filter fun v : V ↦ σ (eV v) ≠ 0).card := by
    refine Finset.card_bij (fun i _ ↦ eV.symm i) ?_ ?_ ?_
    · intro i hi; simp only [SignVec.mem_signSupport] at hi; simp [hi]
    · intro _ _ _ _ h; exact eV.symm.injective h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨eV v, SignVec.mem_signSupport.mpr hv, eV.symm_apply_apply v⟩
  have hsdiff : (Finset.univ.filter fun v : V ↦ σ (eV v) ≠ 0) = Finset.univ \ dkUzero eV σ := by
    ext v; simp [dkUzero]
  rw [hcard_supp, hsdiff, add_comm,
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (dkUzero eV σ)),
    Finset.card_univ, Fintype.card_congr eV, Fintype.card_fin]

private noncomputable def dkLabel [Fintype V] {N k : ℕ} (H : Hypergraph V)
    (colH : (hypergraphKneserGraph H).Coloring (Fin k)) (eV : V ≃ Fin N)
    (σ : {σ : Fin N → SignType // σ ≠ 0}) : ℤ := by
  classical
  exact if k < (dkUzero eV σ.1).card then
    (let i := (SignVec.signSupport σ.1).min' (SignVec.signSupport_nonempty_iff.mpr σ.2);
     (σ.1 i : ℤ) * ((k + (SignVec.signSupport σ.1).card : ℕ) : ℤ))
  else if ∃ e ∈ E(H), e ⊆ dkVpos eV σ.1 then
    (let mp := sInf {m : ℕ | ∃ e : E(H), e.1 ⊆ dkVpos eV σ.1 ∧ (colH e).val = m};
     if ∃ e ∈ E(H), e ⊆ dkVneg eV σ.1 then
       (let mn := sInf {m : ℕ | ∃ e : E(H), e.1 ⊆ dkVneg eV σ.1 ∧ (colH e).val = m};
        if mp ≤ mn then ((mp : ℤ) + 1) else -((mn : ℤ) + 1))
     else ((mp : ℤ) + 1))
  else
    (let mn := sInf {m : ℕ | ∃ e : E(H), e.1 ⊆ dkVneg eV σ.1 ∧ (colH e).val = m};
     -((mn : ℤ) + 1))

private lemma dkMinColor_mem {k : ℕ} {H : Hypergraph V}
    (colH : (hypergraphKneserGraph H).Coloring (Fin k)) {S : Set V}
    (hS : ∃ e ∈ E(H), e ⊆ S) :
    ∃ e : E(H), e.1 ⊆ S ∧ (colH e).val = sInf {m : ℕ | ∃ e : E(H), e.1 ⊆ S ∧ (colH e).val = m} := by
  have hne : {m : ℕ | ∃ e : E(H), e.1 ⊆ S ∧ (colH e).val = m}.Nonempty :=
    ⟨(colH ⟨hS.choose, hS.choose_spec.1⟩).val, ⟨hS.choose, hS.choose_spec.1⟩, hS.choose_spec.2, rfl⟩
  exact Nat.sInf_mem hne

private lemma dkPosNeg_col_ne {N k : ℕ} {H : Hypergraph V} (hH : ∅ ∉ E(H))
    (colH : (hypergraphKneserGraph H).Coloring (Fin k)) (eV : V ≃ Fin N)
    (σ : Fin N → SignType) {ep en : E(H)} (hp : ep.1 ⊆ dkVpos eV σ) (hn : en.1 ⊆ dkVneg eV σ) :
    (colH ep).val ≠ (colH en).val := fun hcol_eq ↦ colH.valid
  ((hypergraphKneserGraph_adj_iff_disjoint hH ep en).mpr <|
    Set.disjoint_left.mpr fun v hvp hvn ↦ by
      have h1 : σ (eV v) = 1 := hp hvp; have h2 : σ (eV v) = -1 := hn hvn; rw [h1] at h2; cases h2)
  (Fin.ext hcol_eq)

private lemma dkLabel_neg [Fintype V] {N k : ℕ} {H : Hypergraph V} (hH : ∅ ∉ E(H))
    (colH : (hypergraphKneserGraph H).Coloring (Fin k)) (eV : V ≃ Fin N)
    (hmono : ∀ σ : Fin N → SignType, (dkUzero eV σ).card ≤ k →
      ∃ e ∈ E(H), e ⊆ dkVpos eV σ ∨ e ⊆ dkVneg eV σ)
    (σ : {σ : Fin N → SignType // σ ≠ 0}) :
    dkLabel H colH eV (-σ) = -dkLabel H colH eV σ := by
  have hU : dkUzero eV (-σ).1 = dkUzero eV σ.1 := by ext v; simp [dkUzero]
  have hV1 : dkVpos eV (-σ).1 = dkVneg eV σ.1 := by ext v; simp [dkVpos, dkVneg, neg_eq_iff_eq_neg]
  have hV2 : dkVneg eV (-σ).1 = dkVpos eV σ.1 := by ext v; simp [dkVpos, dkVneg, neg_eq_iff_eq_neg]
  by_cases hgt : k < (dkUzero eV σ.1).card
  · simp only [dkLabel, hU, hgt, ↓reduceIte]
    have hsupp : SignVec.signSupport (-σ).1 = SignVec.signSupport σ.1 :=
      SignVec.signSupport_neg σ.1
    have hmin : (SignVec.signSupport (-σ).1).min' (SignVec.signSupport_nonempty_iff.mpr (-σ).2) =
        (SignVec.signSupport σ.1).min' (SignVec.signSupport_nonempty_iff.mpr σ.2) :=
      le_antisymm (Finset.min'_le _ _ (by rw [hsupp]; exact Finset.min'_mem _ _))
        (Finset.min'_le _ _ (by rw [← hsupp]; exact Finset.min'_mem _ _))
    rw [hmin, hsupp, SignVec.val_neg_nonzero, Pi.neg_apply, SignType.coe_neg, neg_mul]
  · simp only [dkLabel, hU, hgt, ↓reduceIte]; rw [hV1, hV2]
    by_cases hp : ∃ e ∈ E(H), e ⊆ dkVpos eV σ.1 <;> by_cases hn : ∃ e ∈ E(H), e ⊆ dkVneg eV σ.1
    · simp only [hp, hn, ↓reduceIte]
      obtain ⟨ep, hepsub, hepcol⟩ := dkMinColor_mem colH hp
      obtain ⟨en, hensub, hencol⟩ := dkMinColor_mem colH hn
      have hne_col := dkPosNeg_col_ne hH colH eV σ.1 hepsub hensub
      split_ifs <;> omega
    · simp only [hp, hn, ↓reduceIte]
    · simp only [hp, hn, ↓reduceIte]; ring
    · obtain ⟨e, he, hsub | hsub⟩ := hmono σ.1 (not_lt.mp hgt)
      · exact absurd ⟨e, he, hsub⟩ hp
      · exact absurd ⟨e, he, hsub⟩ hn

private lemma dkLabel_range_and_no_comp [Fintype V] {N k : ℕ} {H : Hypergraph V} (hH : ∅ ∉ E(H))
    (colH : (hypergraphKneserGraph H).Coloring (Fin k)) (eV : V ≃ Fin N)
    (hkN : k < N)
    (hmono : ∀ σ : Fin N → SignType, (dkUzero eV σ).card ≤ k →
      ∃ e ∈ E(H), e ⊆ dkVpos eV σ ∨ e ⊆ dkVneg eV σ) :
    (∀ σ : {σ : Fin N → SignType // σ ≠ 0},
      1 ≤ (dkLabel H colH eV σ).natAbs ∧ (dkLabel H colH eV σ).natAbs ≤ N - 1) ∧
    (∀ σ τ : {σ : Fin N → SignType // σ ≠ 0},
      SignVec.FaceLE σ.1 τ.1 → dkLabel H colH eV σ ≠ -dkLabel H colH eV τ) := by
  have hmin_lt : ∀ (S : Set V), (∃ e ∈ E(H), e ⊆ S) →
      sInf {m : ℕ | ∃ e : E(H), e.1 ⊆ S ∧ (colH e).val = m} < k := by
    intro S hS; obtain ⟨e', _, hcol⟩ := dkMinColor_mem colH hS; rw [← hcol]; exact (colH e').isLt
  have hA : ∀ ρ : {σ : Fin N → SignType // σ ≠ 0}, k < (dkUzero eV ρ.1).card →
      (dkLabel H colH eV ρ).natAbs = k + (SignVec.signSupport ρ.1).card ∧
      k + 1 ≤ (dkLabel H colH eV ρ).natAbs ∧ (dkLabel H colH eV ρ).natAbs ≤ N - 1 := by
    intro ρ hgt
    have hsupp_pos : 1 ≤ (SignVec.signSupport ρ.1).card :=
      Finset.card_pos.mpr (SignVec.signSupport_nonempty_iff.mpr ρ.2)
    have hcard := dkUzero_card_add_signSupport eV ρ.1
    simp only [dkLabel, hgt, ↓reduceIte]
    let i := (SignVec.signSupport ρ.1).min' (SignVec.signSupport_nonempty_iff.mpr ρ.2)
    have hi : ρ.1 i ≠ 0 := SignVec.mem_signSupport.mp (Finset.min'_mem _ _)
    have hsgn : (ρ.1 i : ℤ).natAbs = 1 := by
      rcases SignType.trichotomy (ρ.1 i) with h | h | h <;> simp_all
    rw [Int.natAbs_mul, hsgn, one_mul, Int.natAbs_natCast]; exact ⟨rfl, by omega, by omega⟩
  have hB : ∀ ρ : {σ : Fin N → SignType // σ ≠ 0}, ¬ k < (dkUzero eV ρ.1).card →
      1 ≤ (dkLabel H colH eV ρ).natAbs ∧ (dkLabel H colH eV ρ).natAbs ≤ k := by
    intro ρ hle; simp only [dkLabel, hle, ↓reduceIte]
    split_ifs with hp hn hcmp
    · have := hmin_lt (dkVpos eV ρ.1) hp; omega
    · rw [Int.natAbs_neg]; have := hmin_lt (dkVneg eV ρ.1) hn; omega
    · have := hmin_lt (dkVpos eV ρ.1) hp; omega
    · obtain ⟨e, he, hsub | hsub⟩ := hmono ρ.1 (not_lt.mp hle)
      · exact absurd ⟨e, he, hsub⟩ hp
      · rw [Int.natAbs_neg]; have := hmin_lt (dkVneg eV ρ.1) ⟨e, he, hsub⟩; omega
  refine ⟨fun ρ ↦ ?_, fun σ τ hface hcomp ↦ ?_⟩
  · by_cases hgt : k < (dkUzero eV ρ.1).card
    · exact ⟨by have := (hA ρ hgt).2.1; omega, (hA ρ hgt).2.2⟩
    · exact ⟨(hB ρ hgt).1, by have := (hB ρ hgt).2; omega⟩
  · have hU_le : (dkUzero eV τ.1).card ≤ (dkUzero eV σ.1).card := by
      have := SignVec.card_signSupport_le_of_faceLE hface
      have h1 := dkUzero_card_add_signSupport eV σ.1; have h2 := dkUzero_card_add_signSupport eV τ.1
      omega
    have habs_eq : (dkLabel H colH eV σ).natAbs = (dkLabel H colH eV τ).natAbs := by
      rw [hcomp, Int.natAbs_neg]
    by_cases hgtτ : k < (dkUzero eV τ.1).card
    · have hgtσ : k < (dkUzero eV σ.1).card := lt_of_lt_of_le hgtτ hU_le
      have heq_card : (SignVec.signSupport σ.1).card = (SignVec.signSupport τ.1).card := by
        have h1 := (hA σ hgtσ).1; have h2 := (hA τ hgtτ).1; omega
      obtain rfl : σ = τ :=
        Subtype.ext (SignVec.eq_of_faceLE_of_card_signSupport_eq hface heq_card)
      have hpos := (hA σ hgtσ).2.1; omega
    · by_cases hgtσ : k < (dkUzero eV σ.1).card
      · have h1 := (hA σ hgtσ).2.1; have h2 := (hB τ hgtτ).2; omega
      · have hpos_witness : ∀ ρ : {σ : Fin N → SignType // σ ≠ 0},
            ¬ k < (dkUzero eV ρ.1).card → 0 < dkLabel H colH eV ρ →
            ∃ e : E(H), e.1 ⊆ dkVpos eV ρ.1 ∧ ((colH e).val : ℤ) + 1 = dkLabel H colH eV ρ := by
          intro ρ hle hpos; simp only [dkLabel, hle, ↓reduceIte] at hpos ⊢
          split_ifs at hpos ⊢ with hp hn <;> try omega
          all_goals obtain ⟨e, hesub, hecol⟩ := dkMinColor_mem colH hp; exact ⟨e, hesub, by omega⟩
        have hneg_witness : ∀ ρ : {σ : Fin N → SignType // σ ≠ 0},
            ¬ k < (dkUzero eV ρ.1).card → dkLabel H colH eV ρ < 0 →
            ∃ e : E(H), e.1 ⊆ dkVneg eV ρ.1 ∧ -(((colH e).val : ℤ) + 1) = dkLabel H colH eV ρ := by
          intro ρ hle hneg; simp only [dkLabel, hle, ↓reduceIte] at hneg ⊢
          split_ifs at hneg ⊢ with hp hn <;> try omega
          · obtain ⟨e, hesub, hecol⟩ := dkMinColor_mem colH hn; exact ⟨e, hesub, by omega⟩
          · obtain ⟨e, he, hsub | hsub⟩ := hmono ρ.1 (not_lt.mp hle)
            · exact absurd ⟨e, he, hsub⟩ hp
            · obtain ⟨e', hesub, hecol⟩ := dkMinColor_mem colH ⟨e, he, hsub⟩
              exact ⟨e', hesub, by omega⟩
        rcases lt_trichotomy (dkLabel H colH eV σ) 0 with hσ_neg | hσ_zero | hσ_pos
        · obtain ⟨en, hensub, hencol⟩ := hneg_witness σ hgtσ hσ_neg
          obtain ⟨ep, hepsub, hepcol⟩ := hpos_witness τ hgtτ (by omega)
          exact dkPosNeg_col_ne hH colH eV τ.1 hepsub
            (hensub.trans fun v hv ↦ (hface (eV v) (by simp [dkVneg] at hv; simp [hv])).trans hv)
            (by omega)
        · have := (hB σ hgtσ).1; simp [hσ_zero] at this
        · obtain ⟨ep, hepsub, hepcol⟩ := hpos_witness σ hgtσ hσ_pos
          obtain ⟨en, hensub, hencol⟩ := hneg_witness τ hgtτ (by omega)
          exact dkPosNeg_col_ne hH colH eV τ.1
            (hepsub.trans fun v hv ↦ (hface (eV v) (by simp [dkVpos] at hv; simp [hv])).trans hv)
            hensub (by omega)

/-- **Dol'nikov–Kříž theorem** (colorability form): for a hypergraph `H` on a finite vertex type
`V` with `∅ ∉ E(H)` and `IsKneserRepresentation G H`, `G.Colorable k` implies
`twoColorabilityDefect H ≤ (k : ℕ∞)`. -/
theorem dolnikov_kriz_colorable [Finite V] {H : Hypergraph V} (hH : ∅ ∉ E(H))
    {G : SimpleGraph W} (hrep : IsKneserRepresentation G H) {k : ℕ} (hcol : G.Colorable k) :
    twoColorabilityDefect H ≤ (k : ℕ∞) := by
  cases nonempty_fintype V
  let N : ℕ := Fintype.card V
  by_cases hNk : N ≤ k
  · have huniv : IsTwoColorableAfterDeletion H ((Finset.univ : Finset V) : Set V) := by
      refine ⟨fun _ ↦ false, fun e he hdisj ↦ ?_⟩
      exfalso; apply hH; convert he using 1
      ext x; simp only [Set.mem_empty_iff_false, false_iff]
      exact fun hx ↦ Set.disjoint_left.mp hdisj hx (by simp)
    exact (twoColorabilityDefect_le_card huniv).trans (by simpa [N] using hNk)
  push Not at hNk
  obtain ⟨iso⟩ := hrep; obtain ⟨colG⟩ := hcol
  let colH : (hypergraphKneserGraph H).Coloring (Fin k) := colG.comp iso.toHom
  let eV : V ≃ Fin N := Fintype.equivFin V
  by_contra hlt; push Not at hlt
  have hmono : ∀ σ : Fin N → SignType, (dkUzero eV σ).card ≤ k →
      ∃ e ∈ E(H), e ⊆ dkVpos eV σ ∨ e ⊆ dkVneg eV σ := by
    intro σ hU
    have hnot2 : ¬ IsTwoColorableAfterDeletion H (dkUzero eV σ) := fun h2 ↦ by
      have hle : twoColorabilityDefect H ≤ (k : ℕ∞) :=
        (twoColorabilityDefect_le_card h2).trans (Nat.cast_le.mpr hU)
      exact not_lt_of_ge hle hlt
    simp only [isTwoColorableAfterDeletion_def, not_exists] at hnot2
    have hspec := hnot2 (fun v ↦ decide (σ (eV v) = 1)); push Not at hspec
    obtain ⟨e, he, hdisj, hnot_both⟩ := hspec
    refine ⟨e, he, ?_⟩
    by_cases hneg : ∃ x ∈ e, decide (σ (eV x) = 1) = false
    · right; intro y hy
      have hy0 : σ (eV y) ≠ 0 := fun h0 ↦ Set.disjoint_left.mp hdisj hy
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h0⟩))
      have hy1 : σ (eV y) ≠ 1 := fun h1 ↦ hnot_both hneg y hy (decide_eq_true h1)
      cases h : σ (eV y)
      · exact absurd h hy0
      · exact h
      · exact absurd h hy1
    · left; intro y hy; by_contra hy1; exact hneg ⟨y, hy, decide_eq_false hy1⟩
  obtain ⟨hrange, hno_comp⟩ := dkLabel_range_and_no_comp hH colH eV hNk hmono
  obtain ⟨σ, τ, hface, hcomp⟩ := octahedral_tucker_fin (by omega : 1 ≤ N)
    (dkLabel H colH eV) (dkLabel_neg hH colH eV hmono)
    (fun σ h0 ↦ by have := (hrange σ).1; simp [h0] at this) (fun σ ↦ (hrange σ).2)
  exact hno_comp σ τ hface hcomp

/-- **Dol'nikov–Kříž theorem** (chromatic number form): if `H` is a hypergraph on a finite vertex
type `V` with `∅ ∉ E(H)` and `IsKneserRepresentation G H`, then
`twoColorabilityDefect H ≤ G.chromaticNumber`. -/
theorem dolnikov_kriz_chromaticNumber [Finite V] {H : Hypergraph V} (hH : ∅ ∉ E(H))
    {G : SimpleGraph W} (hrep : IsKneserRepresentation G H) :
    twoColorabilityDefect H ≤ G.chromaticNumber := by
  by_cases htop : G.chromaticNumber = ⊤
  · simp [htop]
  · exact (dolnikov_kriz_colorable hH hrep (colorable_of_chromaticNumber_ne_top htop)).trans_eq
      (ENat.natCast_toNat htop)

end DolnikovKrizBound

end Papers.arxiv_2312_17130
