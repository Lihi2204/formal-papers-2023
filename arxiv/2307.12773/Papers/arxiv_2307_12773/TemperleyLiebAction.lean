module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Heson, Shannon Starr, Jacob Thornton,
   "Violation of Ferromagnetic Ordering of Energy Levels in Spin Rings for the Singlet",
   arXiv:2307.12773 (v1), https://arxiv.org/abs/2307.12773. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12773.HulthenBasis
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Temperley–Lieb Action on Hulthén Basis Vectors and Perron–Frobenius Irreducibility

Formalizes the diagrammatic Temperley–Lieb action of ferromagnetic Heisenberg bond interactions on
the Hulthén bracket basis of `QuantumInformation.QubitSpace L`, the resulting real matrix
representations of the open-chain and spin-ring Hamiltonians, and the entrywise nonnegativity and
strong-connectivity irreducibility (`Matrix.IsIrreducible`) of their shifted negatives (Section 2,
lines 433–458; Appendix C, lines 1637–1681 of Heson, Starr, Thornton, `arXiv:2307.12773v1`).

## Main declarations

* `Papers.arxiv_2307_12773.tlAdjStep`, `heisenbergBond_hulthenHalfVec`: combinatorial and
  algebraic action of adjacent bonds $(i, i+1)$ on `TauCeti.HalfDiagram L k` and `hulthenHalfVec`.
* `Papers.arxiv_2307_12773.tlWrapStep`, `heisenbergBond_wrap_hulthenSingletVec`: wrap-around bond
  $(L-1, 0)$ action on `TauCeti.PlanarMatching L` and `hulthenSingletVec M`.
* `Papers.arxiv_2307_12773.openChainBondMatrix`, `openChainHulthenMatrix`,
  `openChainShiftMatrix`, `openChainHamiltonian_hulthenHalfVec`,
  `openChainHamiltonian_sum_hulthenHalfVec`: open-chain Hulthén matrix representation.
* `Papers.arxiv_2307_12773.ringWrapMatrix`, `ringSingletMatrix`, `ringSingletShiftMatrix`,
  `ringHamiltonian_hulthenSingletVec`, `ringHamiltonian_sum_hulthenSingletVec`: spin-ring singlet
  Hulthén matrix representation.
* `Papers.arxiv_2307_12773.canonicalHalfDiagram`, `openChainShiftMatrix_nonneg`,
  `openChainShiftMatrix_diag_pos`, `openChainShiftMatrix_isIrreducible`,
  `ringSingletShiftMatrix_nonneg`, `ringSingletShiftMatrix_isIrreducible`: Perron–Frobenius
  nonnegativity and irreducibility.

## Formalization Notes

None in this module.
-/

public section

open QuantumInformation
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2307_12773

/-! ### Combinatorial Temperley–Lieb action on half-diagrams -/

section CombinatorialAction

variable {L k : ℕ}

private def tlAdjConj (σ : Equiv.Perm (Fin L)) (α β : Fin L) : Equiv.Perm (Fin L) :=
  if σ α = α then Equiv.swap α (σ β) else Equiv.swap β (σ α)

private lemma tlAdjConj_symm (σ : Equiv.Perm (Fin L)) (α β : Fin L) :
    (tlAdjConj σ α β).symm = tlAdjConj σ α β := by
  unfold tlAdjConj; split_ifs <;> exact Equiv.symm_swap _ _

private def tlAdjPerm (σ : Equiv.Perm (Fin L)) (α β : Fin L) : Equiv.Perm (Fin L) :=
  (tlAdjConj σ α β).permCongr σ

private lemma tlAdjPerm_apply (σ : Equiv.Perm (Fin L)) (α β x : Fin L) :
    tlAdjPerm σ α β x = tlAdjConj σ α β (σ (tlAdjConj σ α β x)) := by
  simp [tlAdjPerm, tlAdjConj_symm]

private lemma tlAdjPerm_involutive {σ : Equiv.Perm (Fin L)} (hinv : Function.Involutive σ)
    (α β : Fin L) : Function.Involutive (tlAdjPerm σ α β) := fun x ↦ by simp [tlAdjPerm, hinv _]

private lemma card_fixed_tlAdjPerm (σ : Equiv.Perm (Fin L)) (α β : Fin L) :
    (Finset.univ.filter fun x : Fin L ↦ tlAdjPerm σ α β x = x).card =
      (Finset.univ.filter fun x : Fin L ↦ σ x = x).card := by
  set c := tlAdjConj σ α β
  refine Finset.card_bij (fun x _ ↦ c.symm x) ?_ (fun _ _ _ _ h ↦ c.symm.injective h) ?_
  · intro x hx
    have hx' : c (σ (c.symm x)) = x := by simpa [tlAdjPerm, c] using (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.injective (by simpa [c] using hx')⟩
  · intro y hy
    refine ⟨c y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Equiv.symm_apply_apply c y⟩
    simp [tlAdjPerm, c, (Finset.mem_filter.mp hy).2]

private lemma tlAdjPerm_of_arc {σ : Equiv.Perm (Fin L)} {α β : Fin L} (hαβ : α ≠ β)
    (h : σ α = β) : tlAdjPerm σ α β = σ := by
  have hne : σ α ≠ α := by rw [h]; exact hαβ.symm
  ext x; rw [tlAdjPerm_apply, tlAdjConj, ite_eq_right hne, h, Equiv.swap_self]; simp

private lemma tlAdjPerm_of_defects {σ : Equiv.Perm (Fin L)} {α β : Fin L}
    (hα : σ α = α) (hβ : σ β = β) : tlAdjPerm σ α β = σ := by
  ext x; simp only [tlAdjPerm_apply, tlAdjConj, ite_eq_left hα, hβ]
  by_cases hxα : x = α; · subst hxα; simp [hα, hβ]
  by_cases hxβ : x = β; · subst hxβ; simp [hα, hβ]
  have h1 : σ x ≠ α := fun h ↦ hxα (σ.injective (h.trans hα.symm))
  have h2 : σ x ≠ β := fun h ↦ hxβ (σ.injective (h.trans hβ.symm))
  simp [Equiv.swap_apply_of_ne_of_ne hxα hxβ, Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma tlAdjPerm_case3a {σ : Equiv.Perm (Fin L)} (hinv : Function.Involutive σ)
    {α β : Fin L} (hαβ : α ≠ β) (hα : σ α ≠ α) (hβ : σ β = β) :
    tlAdjPerm σ α β α = β ∧ tlAdjPerm σ α β β = α ∧ tlAdjPerm σ α β (σ α) = σ α ∧
    ∀ x, x ≠ α → x ≠ β → x ≠ σ α → tlAdjPerm σ α β x = σ x := by
  refine ⟨by simp [tlAdjPerm_apply, tlAdjConj, hα, Equiv.swap_apply_of_ne_of_ne hαβ hα.symm],
    by simp [tlAdjPerm_apply, tlAdjConj, hα, hinv α, Equiv.swap_apply_of_ne_of_ne hαβ hα.symm],
    by simp [tlAdjPerm_apply, tlAdjConj, hα, hβ], fun x hxα hxβ hxγ ↦ ?_⟩
  have h1 : σ x ≠ β := fun h ↦ hxβ (σ.injective (h.trans hβ.symm))
  have h2 : σ x ≠ σ α := fun h ↦ hxα (σ.injective h)
  simp [tlAdjPerm_apply, tlAdjConj, hα, Equiv.swap_apply_of_ne_of_ne hxβ hxγ,
    Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma tlAdjPerm_case3b {σ : Equiv.Perm (Fin L)} (hinv : Function.Involutive σ)
    {α β : Fin L} (hαβ : α ≠ β) (hα : σ α = α) (hβ : σ β ≠ β) :
    tlAdjPerm σ α β α = β ∧ tlAdjPerm σ α β β = α ∧ tlAdjPerm σ α β (σ β) = σ β ∧
    ∀ x, x ≠ α → x ≠ β → x ≠ σ β → tlAdjPerm σ α β x = σ x := by
  refine ⟨by simp [tlAdjPerm_apply, tlAdjConj, hα, hinv β,
      Equiv.swap_apply_of_ne_of_ne hαβ.symm hβ.symm],
    by simp [tlAdjPerm_apply, tlAdjConj, hα, Equiv.swap_apply_of_ne_of_ne hαβ.symm hβ.symm],
    by simp [tlAdjPerm_apply, tlAdjConj, hα], fun x hxα hxβ hxγ ↦ ?_⟩
  have h1 : σ x ≠ α := fun h ↦ hxα (σ.injective (h.trans hα.symm))
  have h2 : σ x ≠ σ β := fun h ↦ hxβ (σ.injective h)
  simp [tlAdjPerm_apply, tlAdjConj, hα, Equiv.swap_apply_of_ne_of_ne hxα hxγ,
    Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma tlAdjPerm_case4 {σ : Equiv.Perm (Fin L)} (hinv : Function.Involutive σ)
    {α β : Fin L} (hαβ : α ≠ β) (hα : σ α ≠ α) (hβ : σ β ≠ β) (_harc : σ α ≠ β) :
    tlAdjPerm σ α β α = β ∧ tlAdjPerm σ α β β = α ∧
    tlAdjPerm σ α β (σ α) = σ β ∧ tlAdjPerm σ α β (σ β) = σ α ∧
    ∀ x, x ≠ α → x ≠ β → x ≠ σ α → x ≠ σ β → tlAdjPerm σ α β x = σ x := by
  have hab : σ α ≠ σ β := fun h ↦ hαβ (σ.injective h)
  refine ⟨by simp [tlAdjPerm_apply, tlAdjConj, hα, Equiv.swap_apply_of_ne_of_ne hαβ hα.symm],
    by simp [tlAdjPerm_apply, tlAdjConj, hα, hinv α, Equiv.swap_apply_of_ne_of_ne hαβ hα.symm],
    by simp [tlAdjPerm_apply, tlAdjConj, hα, Equiv.swap_apply_of_ne_of_ne hβ hab.symm],
    by simp [tlAdjPerm_apply, tlAdjConj, hα, hinv β, Equiv.swap_apply_of_ne_of_ne hβ hab.symm],
    fun x hxα hxβ hxa hxb ↦ ?_⟩
  have h1 : σ x ≠ β := fun h ↦ hxb (σ.injective (by rw [h, hinv β]))
  have h2 : σ x ≠ σ α := fun h ↦ hxα (σ.injective h)
  simp [tlAdjPerm_apply, tlAdjConj, hα, Equiv.swap_apply_of_ne_of_ne hxβ hxa,
    Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma no_between_adj {α β x : Fin L} (hadj : β.1 = α.1 + 1) : ¬ (α < x ∧ x < β) := by
  rintro ⟨h1, h2⟩; exact absurd (show α.1 < x.1 ∧ x.1 < β.1 from ⟨h1, h2⟩) (by omega)

private lemma adj_uIoo_iff {α β u v : Fin L} (hadj : β.1 = α.1 + 1)
    (huα : u ≠ α) (huβ : u ≠ β) (hvα : v ≠ α) (hvβ : v ≠ β) :
    α ∈ Set.uIoo u v ↔ β ∈ Set.uIoo u v := by
  have h1 : u.1 ≠ α.1 := fun h ↦ huα (Fin.ext h); have h2 : u.1 ≠ β.1 := fun h ↦ huβ (Fin.ext h)
  have h3 : v.1 ≠ α.1 := fun h ↦ hvα (Fin.ext h); have h4 : v.1 ≠ β.1 := fun h ↦ hvβ (Fin.ext h)
  simp only [Set.uIoo, Set.mem_Ioo]
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv, max_eq_right huv]; simp only [Fin.lt_def]; omega
  · rw [min_eq_right hvu, max_eq_left hvu]; simp only [Fin.lt_def]; omega

private lemma isHalfDiagram_case3 {σ τ : Equiv.Perm (Fin L)} (hσ : σ.IsHalfDiagram)
    (hτinv : Function.Involutive τ) {α β γ : Fin L} (hadj : β.1 = α.1 + 1)
    (hτα : τ α = β) (hτβ : τ β = α) (hτγ : τ γ = γ)
    (hother : ∀ x, x ≠ α → x ≠ β → x ≠ γ → τ x = σ x)
    (hγ_no_cover : ∀ u, u < σ u → u < γ → γ < σ u → False) : τ.IsHalfDiagram := by
  obtain ⟨_, hnc, hdef⟩ := Equiv.Perm.isHalfDiagram_iff.mp hσ
  rw [Equiv.Perm.isNoncrossingMatching_iff] at hnc
  have hαβ : α < β := Fin.lt_def.mpr (by omega); have hne : α ≠ β := hαβ.ne
  refine Equiv.Perm.isHalfDiagram_iff.mpr ⟨hτinv,
    Equiv.Perm.isNoncrossingMatching_iff.mpr fun u v huv hvτ hlt ↦ ?_,
    fun u x hux hxu hx ↦ ?_⟩
  · have huα : u ≠ α := fun h ↦ by subst h; rw [hτα] at hvτ; exact no_between_adj hadj ⟨huv, hvτ⟩
    have huβ : u ≠ β := fun h ↦ by subst h; rw [hτβ] at hvτ; exact lt_asymm hαβ (huv.trans hvτ)
    have huγ : u ≠ γ := fun h ↦ by subst h; rw [hτγ] at hvτ; exact lt_asymm huv hvτ
    have hvα : v ≠ α := fun h ↦ by
      subst h; rw [hother u huα huβ huγ] at hvτ hlt; rw [hτα] at hlt
      exact no_between_adj hadj ⟨hvτ, hlt⟩
    have hvβ : v ≠ β := fun h ↦ by subst h; rw [hτβ] at hlt; exact lt_asymm hαβ (hvτ.trans hlt)
    have hvγ : v ≠ γ := fun h ↦ by subst h; rw [hτγ] at hlt; exact lt_asymm hvτ hlt
    rw [hother u huα huβ huγ] at hvτ hlt; rw [hother v hvα hvβ hvγ] at hlt; exact hnc huv hvτ hlt
  · have huα : u ≠ α := fun h ↦ by subst h; rw [hτα] at hxu; exact no_between_adj hadj ⟨hux, hxu⟩
    have huβ : u ≠ β := fun h ↦ by subst h; rw [hτβ] at hxu; exact lt_asymm hαβ (hux.trans hxu)
    have huγ : u ≠ γ := fun h ↦ by subst h; rw [hτγ] at hxu; exact lt_asymm hux hxu
    rw [hother u huα huβ huγ] at hxu
    have hxα : x ≠ α := fun h ↦ by subst h; rw [hτα] at hx; exact hne hx.symm
    have hxβ : x ≠ β := fun h ↦ by subst h; rw [hτβ] at hx; exact hne hx
    have hxγ : x ≠ γ := fun h ↦ by subst h; exact hγ_no_cover u (hux.trans hxu) hux hxu
    rw [hother x hxα hxβ hxγ] at hx; exact hdef hux hxu hx

private lemma case4_order_tri {σ : Equiv.Perm (Fin L)} (hσ : σ.IsHalfDiagram)
    {α β : Fin L} (hadj : β.1 = α.1 + 1)
    (hα : σ α ≠ α) (hβ : σ β ≠ β) (harc : σ α ≠ β) :
    (σ β < σ α ∧ σ α < α) ∨ (σ α < α ∧ β < σ β) ∨ (β < σ β ∧ σ β < σ α) := by
  obtain ⟨hinv, hnc, -⟩ := Equiv.Perm.isHalfDiagram_iff.mp hσ
  rw [Equiv.Perm.isNoncrossingMatching_iff] at hnc
  have hαβ : α < β := Fin.lt_def.mpr (by omega)
  have hbα : σ β ≠ α := fun h ↦ harc (by rw [← h, hinv β])
  have hab : σ α ≠ σ β := fun h ↦ hαβ.ne (σ.injective h)
  have ha_side : σ α < α ∨ β < σ α := by
    rcases lt_or_gt_of_ne hα with h | h; · exact Or.inl h
    exact Or.inr (Fin.lt_def.mpr (by
      have h1 : α.1 < (σ α).1 := h; have h2 : (σ α).1 ≠ β.1 := fun he ↦ harc (Fin.ext he); omega))
  have hb_side : σ β < α ∨ β < σ β := by
    rcases lt_or_gt_of_ne hβ with h | h; swap; · exact Or.inr h
    exact Or.inl (Fin.lt_def.mpr (by
      have h1 : (σ β).1 < β.1 := h; have h2 : (σ β).1 ≠ α.1 := fun he ↦ hbα (Fin.ext he); omega))
  rcases ha_side with ha | ha <;> rcases hb_side with hb | hb
  · rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact absurd (by simpa [hinv α, hinv β] using hαβ) (hnc hlt (by simpa [hinv α] using hb))
    · exact Or.inl ⟨hgt, ha⟩
  · exact Or.inr (Or.inl ⟨ha, hb⟩)
  · exact absurd (by simpa [hinv β] using ha) (hnc hb (by simpa [hinv β] using hαβ))
  · rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact absurd hlt (hnc hαβ ha)
    · exact Or.inr (Or.inr ⟨hb, hgt⟩)

private lemma case4_uIoo_xor {α β a b z : Fin L} (hadj : β.1 = α.1 + 1)
    (hord : (b < a ∧ a < α) ∨ (a < α ∧ β < b) ∨ (β < b ∧ b < a))
    (hzα : z ≠ α) (hzβ : z ≠ β) (hza : z ≠ a) (hzb : z ≠ b) :
    (z ∈ Set.uIoo a b) ↔ (z ∈ Set.uIoo a α ↔ z ∉ Set.uIoo β b) := by
  have hαβ : α < β := Fin.lt_def.mpr (by omega)
  have h1 : z.1 ≠ α.1 := fun h ↦ hzα (Fin.ext h); have h2 : z.1 ≠ β.1 := fun h ↦ hzβ (Fin.ext h)
  have h3 : z.1 ≠ a.1 := fun h ↦ hza (Fin.ext h); have h4 : z.1 ≠ b.1 := fun h ↦ hzb (Fin.ext h)
  rcases hord with ⟨hba, haα⟩ | ⟨haα, hβb⟩ | ⟨hβb, hba⟩
  · have hbβ : b < β := (hba.trans haα).trans hαβ
    rw [Set.uIoo_of_gt hba, Set.uIoo_of_lt haα, Set.uIoo_of_gt hbβ]
    simp only [Set.mem_Ioo, Fin.lt_def, hadj] at hba haα hbβ ⊢; omega
  · have hab : a < b := (haα.trans hαβ).trans hβb
    rw [Set.uIoo_of_lt hab, Set.uIoo_of_lt haα, Set.uIoo_of_lt hβb]
    simp only [Set.mem_Ioo, Fin.lt_def, hadj] at haα hβb hab ⊢; omega
  · have hαa : α < a := (hαβ.trans hβb).trans hba
    rw [Set.uIoo_of_gt hba, Set.uIoo_of_gt hαa, Set.uIoo_of_lt hβb]
    simp only [Set.mem_Ioo, Fin.lt_def, hadj] at hβb hba hαa ⊢; omega

private lemma isHalfDiagram_tlAdjPerm {σ : Equiv.Perm (Fin L)} (hσ : σ.IsHalfDiagram)
    {α β : Fin L} (hadj : β.1 = α.1 + 1) : (tlAdjPerm σ α β).IsHalfDiagram := by
  obtain ⟨hinv, hnc, hdef⟩ := Equiv.Perm.isHalfDiagram_iff.mp hσ
  have hαβ : α < β := Fin.lt_def.mpr (by omega); have hne : α ≠ β := hαβ.ne
  by_cases harc : σ α = β; · rwa [tlAdjPerm_of_arc hne harc]
  by_cases hdd : σ α = α ∧ σ β = β; · rwa [tlAdjPerm_of_defects hdd.1 hdd.2]
  set τ := tlAdjPerm σ α β; have hτinv : Function.Involutive τ := tlAdjPerm_involutive hinv α β
  by_cases hβ : σ β = β
  · have hα : σ α ≠ α := fun h ↦ hdd ⟨h, hβ⟩
    obtain ⟨hτα, hτβ, hτγ, hτother⟩ := tlAdjPerm_case3a hinv hne hα hβ
    refine isHalfDiagram_case3 hσ hτinv hadj hτα hτβ hτγ hτother fun u _ hux hxu ↦ ?_
    have hαin : α ∈ Set.Ioo u (σ u) := by simpa [hinv α] using hnc.apply_mem_Ioo hinv hux hxu
    have hσu_ne : σ u ≠ β := fun he ↦ (hαin.1.trans hαβ).ne (σ.injective (he.trans hβ.symm))
    have h1 : α.1 < (σ u).1 := hαin.2; have h2 : (σ u).1 ≠ β.1 := fun he ↦ hσu_ne (Fin.ext he)
    exact hdef (hαin.1.trans hαβ) (Fin.lt_def.mpr (by omega)) hβ
  · by_cases hα : σ α = α
    · obtain ⟨hτα, hτβ, hτγ, hτother⟩ := tlAdjPerm_case3b hinv hne hα hβ
      refine isHalfDiagram_case3 hσ hτinv hadj hτα hτβ hτγ hτother fun u hu hux hxu ↦ ?_
      have hβin : β ∈ Set.Ioo u (σ u) := by simpa [hinv β] using hnc.apply_mem_Ioo hinv hux hxu
      have hu_ne : u ≠ α := fun he ↦ by subst he; exact lt_irrefl _ (hα ▸ hu)
      have h1 : u.1 < β.1 := hβin.1; have h2 : u.1 ≠ α.1 := fun he ↦ hu_ne (Fin.ext he)
      exact hdef (Fin.lt_def.mpr (by omega)) (hαβ.trans hβin.2) hα
    · obtain ⟨hτα, hτβ, hτa, hτb, hτother⟩ := tlAdjPerm_case4 hinv hne hα hβ harc
      set a := σ α; set b := σ β; have hord := case4_order_tri hσ hadj hα hβ harc
      have hbα : b ≠ α := fun h ↦ harc (show σ α = β by rw [← h, hinv β])
      have hab : a ≠ b := fun h ↦ hne (σ.injective h)
      have hα' : α ≠ a := Ne.symm hα; have hβ' : β ≠ b := Ne.symm hβ
      have hab_mem : ∀ v, v ∈ Set.uIoo a b → τ v ∈ Set.uIoo a b := fun v hv ↦ by
        have hva : v ≠ a := fun h ↦ by
          rcases le_total a b with h1 | h2
          · exact absurd h (by simpa [Set.uIoo, min_eq_left h1] using hv.1 : a < v).ne'
          · exact absurd h (by simpa [Set.uIoo, max_eq_left h2] using hv.2 : v < a).ne
        have hvb : v ≠ b := fun h ↦ by
          rcases le_total a b with h1 | h2
          · exact absurd h (by simpa [Set.uIoo, max_eq_right h1] using hv.2 : v < b).ne
          · exact absurd h (by simpa [Set.uIoo, min_eq_right h2] using hv.1 : b < v).ne'
        by_cases hvα : v = α
        · rw [hvα, hτα]; exact (adj_uIoo_iff hadj hα'.symm harc hbα hβ'.symm).mp (hvα ▸ hv)
        by_cases hvβ : v = β
        · rw [hvβ, hτβ]; exact (adj_uIoo_iff hadj hα'.symm harc hbα hβ'.symm).mpr (hvβ ▸ hv)
        rw [hτother v hvα hvβ hva hvb]
        have hσv : σ v ≠ α ∧ σ v ≠ β ∧ σ v ≠ a ∧ σ v ≠ b :=
          ⟨fun h ↦ hva (σ.injective (by rw [h, hinv α])),
           fun h ↦ hvb (σ.injective (by rw [h, hinv β])),
           fun h ↦ hvα (σ.injective h), fun h ↦ hvβ (σ.injective h)⟩
        have hv_xor := (case4_uIoo_xor hadj hord hvα hvβ hva hvb).mp hv
        have h1 : σ v ∈ Set.uIoo a α ↔ v ∈ Set.uIoo a α := by
          have := hnc.apply_mem_uIoo_iff hinv a v; rwa [show σ a = α from hinv α] at this
        exact (case4_uIoo_xor hadj hord hσv.1 hσv.2.1 hσv.2.2.1 hσv.2.2.2).mpr
          ⟨fun h ↦ mt (hnc.apply_mem_uIoo_iff hinv β v).mp (hv_xor.mp (h1.mp h)),
           fun h ↦ h1.mpr (hv_xor.mpr (mt (hnc.apply_mem_uIoo_iff hinv β v).mpr h))⟩
      have hab_def : ∀ x, x ∈ Set.uIoo a b → x ≠ α → x ≠ β → x ≠ a → x ≠ b → σ x ≠ x :=
        fun x hmem hxα hxβ hxa hxb hx ↦ by
          rw [case4_uIoo_xor hadj hord hxα hxβ hxa hxb] at hmem
          by_cases h1 : x ∈ Set.uIoo a α
          · rcases lt_or_gt_of_ne hα with ha | ha
            · rw [Set.uIoo_of_lt ha] at h1; exact hdef h1.1 (by simpa [a, hinv α] using h1.2) hx
            · rw [Set.uIoo_of_gt ha] at h1; exact hdef h1.1 h1.2 hx
          · have h2 : x ∈ Set.uIoo β b := by tauto
            rcases lt_or_gt_of_ne hβ with hb | hb
            · rw [Set.uIoo_of_gt hb] at h2; exact hdef h2.1 (by simpa [b, hinv β] using h2.2) hx
            · rw [Set.uIoo_of_lt hb] at h2; exact hdef h2.1 h2.2 hx
      refine Equiv.Perm.isHalfDiagram_iff.mpr ⟨hτinv,
        Equiv.Perm.isNoncrossingMatching_of_forall_apply_mem_uIoo fun u v hv ↦ ?_,
        fun u x hux hxu hx ↦ ?_⟩
      · by_cases huα : u = α
        · subst huα; rw [hτα, Set.uIoo_of_lt hαβ] at hv; exact absurd hv (no_between_adj hadj)
        by_cases huβ : u = β
        · subst huβ; rw [hτβ, Set.uIoo_of_gt hαβ] at hv; exact absurd hv (no_between_adj hadj)
        by_cases hua : u = a; · subst hua; rw [hτa] at hv ⊢; exact hab_mem v hv
        by_cases hub : u = b; · subst hub; rw [hτb, Set.uIoo_comm] at hv ⊢; exact hab_mem v hv
        rw [hτother u huα huβ hua hub] at hv ⊢
        have hadj_u := adj_uIoo_iff hadj huα huβ
          (fun h ↦ hua (σ.injective (h.trans (hinv α).symm)))
          (fun h ↦ hub (σ.injective (h.trans (hinv β).symm)))
        by_cases hvα : v = α; · subst hvα; rw [hτα]; exact hadj_u.mp hv
        by_cases hvβ : v = β; · subst hvβ; rw [hτβ]; exact hadj_u.mpr hv
        by_cases hva : v = a
        · subst hva; rw [hτa]; exact (hnc.apply_mem_uIoo_iff hinv u β).mpr
            (hadj_u.mp (by simpa [a, hinv α] using (hnc.apply_mem_uIoo_iff hinv u a).mpr hv))
        by_cases hvb : v = b
        · subst hvb; rw [hτb]; exact (hnc.apply_mem_uIoo_iff hinv u α).mpr
            (hadj_u.mpr (by simpa [b, hinv β] using (hnc.apply_mem_uIoo_iff hinv u b).mpr hv))
        rw [hτother v hvα hvβ hva hvb]; exact (hnc.apply_mem_uIoo_iff hinv u v).mpr hv
      · have hx_ne : x ≠ α ∧ x ≠ β ∧ x ≠ a ∧ x ≠ b :=
          ⟨fun h ↦ hne (by subst h; rw [hτα] at hx; exact hx.symm),
           fun h ↦ hne (by subst h; rw [hτβ] at hx; exact hx),
           fun h ↦ hab (by subst h; rw [hτa] at hx; exact hx.symm),
           fun h ↦ hab (by subst h; rw [hτb] at hx; exact hx)⟩
        rw [hτother x hx_ne.1 hx_ne.2.1 hx_ne.2.2.1 hx_ne.2.2.2] at hx
        by_cases huα : u = α; · subst huα; rw [hτα] at hxu; exact no_between_adj hadj ⟨hux, hxu⟩
        by_cases huβ : u = β; · subst huβ; rw [hτβ] at hxu; exact lt_asymm hαβ (hux.trans hxu)
        by_cases hua : u = a
        · subst hua; rw [hτa] at hxu
          exact hab_def x (Set.mem_uIoo_of_lt hux hxu) hx_ne.1 hx_ne.2.1 hx_ne.2.2.1 hx_ne.2.2.2 hx
        by_cases hub : u = b
        · subst hub; rw [hτb] at hxu
          exact hab_def x (Set.uIoo_comm (a := a) (b := b) ▸ Set.mem_uIoo_of_lt hux hxu)
            hx_ne.1 hx_ne.2.1 hx_ne.2.2.1 hx_ne.2.2.2 hx
        rw [hτother u huα huβ hua hub] at hxu; exact hdef hux hxu hx

/-- The combinatorial Temperley–Lieb action of the adjacent bond $(i, i+1)$ on a half-diagram
`D : TauCeti.HalfDiagram L k` (Appendix C, lines 1637–1681). It fixes `D` when $(i, i+1)$ is an
arc or a defect pair, and otherwise pairs $(i, i+1)$ while turning a single former partner into a
defect or reconnecting the two former partners. -/
def tlAdjStep {L k : ℕ} (i : Fin (L - 1)) (D : TauCeti.HalfDiagram L k) :
    TauCeti.HalfDiagram L k :=
  ⟨tlAdjPerm D.val ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩, isHalfDiagram_tlAdjPerm D.2.1 rfl,
    (card_fixed_tlAdjPerm D.val ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩).trans D.2.2⟩

private lemma tlAdjStep_val (i : Fin (L - 1)) (D : TauCeti.HalfDiagram L k) :
    (tlAdjStep i D).val = tlAdjPerm D.val ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by rfl

/-- If $(i, i+1)$ is already an arc of `D`, then `tlAdjStep i D = D`. -/
lemma tlAdjStep_of_arc (i : Fin (L - 1)) {D : TauCeti.HalfDiagram L k}
    (h : D.val ⟨i.1, by omega⟩ = ⟨i.1 + 1, by omega⟩) : tlAdjStep i D = D :=
  Subtype.ext (tlAdjPerm_of_arc (fun he ↦ by have := congrArg Fin.val he; simp at this) h)

/-- If both $i$ and $i+1$ are defects of `D`, then `tlAdjStep i D = D`. -/
lemma tlAdjStep_of_defects (i : Fin (L - 1)) {D : TauCeti.HalfDiagram L k}
    (h1 : D.val ⟨i.1, by omega⟩ = ⟨i.1, by omega⟩)
    (h2 : D.val ⟨i.1 + 1, by omega⟩ = ⟨i.1 + 1, by omega⟩) : tlAdjStep i D = D :=
  Subtype.ext (tlAdjPerm_of_defects h1 h2)

/-- Whenever $i$ and $i+1$ are not both defects, `tlAdjStep i D` pairs $i$ with $i+1$. -/
lemma tlAdjStep_val_left (i : Fin (L - 1)) {D : TauCeti.HalfDiagram L k}
    (hdd : ¬ (D.val ⟨i.1, by omega⟩ = ⟨i.1, by omega⟩ ∧
      D.val ⟨i.1 + 1, by omega⟩ = ⟨i.1 + 1, by omega⟩)) :
    (tlAdjStep i D).val ⟨i.1, by omega⟩ = ⟨i.1 + 1, by omega⟩ := by
  have hinv := (Equiv.Perm.isHalfDiagram_iff.mp D.2.1).1
  have hne : (⟨i.1, by omega⟩ : Fin L) ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  by_cases harc : D.val ⟨i.1, by omega⟩ = ⟨i.1 + 1, by omega⟩; · rw [tlAdjStep_of_arc i harc, harc]
  by_cases hβ : D.val ⟨i.1 + 1, by omega⟩ = ⟨i.1 + 1, by omega⟩
  · exact (tlAdjPerm_case3a hinv hne (fun h ↦ hdd ⟨h, hβ⟩) hβ).1
  by_cases hα : D.val ⟨i.1, by omega⟩ = ⟨i.1, by omega⟩
  · exact (tlAdjPerm_case3b hinv hne hα hβ).1
  · exact (tlAdjPerm_case4 hinv hne hα hβ harc).1

/-- If $(i, i+1)$ is neither an existing arc nor a defect pair, then `tlAdjStep i D ≠ D`. -/
lemma tlAdjStep_ne_self (i : Fin (L - 1)) {D : TauCeti.HalfDiagram L k}
    (harc : D.val ⟨i.1, by omega⟩ ≠ ⟨i.1 + 1, by omega⟩)
    (hdd : ¬ (D.val ⟨i.1, by omega⟩ = ⟨i.1, by omega⟩ ∧
      D.val ⟨i.1 + 1, by omega⟩ = ⟨i.1 + 1, by omega⟩)) :
    tlAdjStep i D ≠ D := fun h ↦ by
  have hv := congrArg (fun E : TauCeti.HalfDiagram L k ↦ E.val ⟨i.1, by omega⟩) h
  rw [tlAdjStep_val_left i hdd] at hv; exact harc hv.symm

end CombinatorialAction

/-! ### Exact algebraic action of `heisenbergBond` on Hulthén vectors -/

section AlgebraicAction

variable {L k : ℕ}

private lemma singletOp_comp_singletProdOp (u v : Fin L) (s : Finset (Fin L)) (p : Fin L → Fin L) :
    singletOp u v ∘ₗ singletProdOp s p = singletProdOp s p ∘ₗ singletOp u v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [singletProdOp_empty]
  | insert a s ha ih =>
    rw [singletProdOp_insert ha, ← LinearMap.comp_assoc, singletOp_comm u v a (p a),
      LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]

private lemma singletProdOp_congr {s : Finset (Fin L)} {p q : Fin L → Fin L}
    (h : ∀ u ∈ s, p u = q u) : singletProdOp s p = singletProdOp s q := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [singletProdOp_empty, singletProdOp_empty]
  | insert a s ha ih =>
    rw [singletProdOp_insert ha, singletProdOp_insert ha, h a (Finset.mem_insert_self a s),
      ih fun u hu ↦ h u (Finset.mem_insert_of_mem hu)]

private lemma singletProdOp_insert_two {s : Finset (Fin L)} {u v : Fin L}
    (huv : u ≠ v) (hu : u ∉ s) (hv : v ∉ s) (p : Fin L → Fin L) :
    singletProdOp (insert u (insert v s)) p =
      singletProdOp s p ∘ₗ (singletOp u (p u) ∘ₗ singletOp v (p v)) := by
  rw [singletProdOp_insert (by simp [huv, hu]), singletProdOp_insert hv,
    singletOp_comp_singletProdOp v (p v), ← LinearMap.comp_assoc,
    singletOp_comp_singletProdOp u (p u), LinearMap.comp_assoc]

private lemma leftEndpoints_eq_insert_two {E : TauCeti.HalfDiagram L k} {u₁ v₁ u₂ v₂ : Fin L}
    {S : Finset (Fin L)} (h1 : u₁ < v₁) (h2 : u₂ < v₂) (hE1 : E.val u₁ = v₁) (hE2 : E.val u₂ = v₂)
    (_h12 : u₁ ≠ u₂) (h1v2 : u₁ ≠ v₂) (h2v1 : u₂ ≠ v₁)
    (hS : ∀ x, x ∈ S ↔ x < E.val x ∧ x ≠ u₁ ∧ x ≠ v₁ ∧ x ≠ u₂ ∧ x ≠ v₂) :
    leftEndpoints E = insert u₁ (insert u₂ S) := by
  have hinv := (Equiv.Perm.isHalfDiagram_iff.mp E.2.1).1
  ext x; simp only [mem_leftEndpoints, Finset.mem_insert, hS]
  by_cases hx1 : x = u₁; · rw [hx1]; simp [hE1, h1]
  by_cases hx2 : x = u₂; · rw [hx2]; simp [hE2, h2]
  by_cases hxv1 : x = v₁
  · rw [hxv1, show E.val v₁ = u₁ by rw [← hE1, hinv]]; simp [not_lt.mpr h1.le, h1.ne', h2v1.symm]
  by_cases hxv2 : x = v₂
  · rw [hxv2, show E.val v₂ = u₂ by rw [← hE2, hinv]]; simp [not_lt.mpr h2.le, h2.ne', h1v2.symm]
  simp [hx1, hx2, hxv1, hxv2]

private lemma heisenbergBond_comp_singletProdOp_of_disjoint {α β : Fin L} (hαβ : α ≠ β)
    (s : Finset (Fin L)) (p : Fin L → Fin L) (hs : ∀ u ∈ s, u ≠ α ∧ u ≠ β ∧ p u ≠ α ∧ p u ≠ β) :
    heisenbergBond α β ∘ₗ singletProdOp s p = singletProdOp s p ∘ₗ heisenbergBond α β := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [singletProdOp_empty]
  | insert a s ha ih =>
    have ha_d := hs a (Finset.mem_insert_self a s)
    have hcomm : heisenbergBond α β ∘ₗ singletOp a (p a) =
        singletOp a (p a) ∘ₗ heisenbergBond α β := by
      rw [heisenbergBond_eq_half_sub_permOp hαβ]
      simp only [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.sub_comp, LinearMap.comp_sub,
        LinearMap.id_comp, LinearMap.comp_id, permOp_comp_singletOp,
        Equiv.swap_apply_of_ne_of_ne ha_d.1 ha_d.2.1,
        Equiv.swap_apply_of_ne_of_ne ha_d.2.2.1 ha_d.2.2.2]
    rw [singletProdOp_insert ha, ← LinearMap.comp_assoc, hcomm, LinearMap.comp_assoc,
      ih fun u hu ↦ hs u (Finset.mem_insert_of_mem hu), ← LinearMap.comp_assoc]

private lemma heisenbergBond_allUpKet {α β : Fin L} (hαβ : α ≠ β) :
    heisenbergBond α β (allUpKet L) = 0 := by
  rw [heisenbergBond_eq_half_sub_permOp hαβ, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, permOp_allUpKet, sub_self, smul_zero]

private lemma heisenbergBond_singletOp_self {α β : Fin L} (hαβ : α ≠ β) :
    heisenbergBond α β (singletOp α β (allUpKet L)) = singletOp α β (allUpKet L) := by
  rw [heisenbergBond_eq_half_sub_permOp hαβ, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, ← LinearMap.comp_apply, permOp_comp_singletOp, Equiv.swap_apply_left,
    Equiv.swap_apply_right, singletOp_swap α β, LinearMap.comp_apply, permOp_allUpKet,
    LinearMap.neg_apply, sub_neg_eq_add, ← two_smul ℂ, smul_smul]; norm_num

private lemma heisenbergBond_singletOp_left {α β γ : Fin L} (hαβ : α ≠ β)
    (hγα : γ ≠ α) (hγβ : γ ≠ β) :
    heisenbergBond α β (singletOp γ α (allUpKet L)) =
      (-(1 / 2 : ℂ)) • singletOp α β (allUpKet L) := by
  rw [heisenbergBond_eq_half_sub_permOp hαβ, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, ← LinearMap.comp_apply, permOp_comp_singletOp,
    Equiv.swap_apply_of_ne_of_ne hγα hγβ, Equiv.swap_apply_left, LinearMap.comp_apply,
    permOp_allUpKet]
  simp only [singletOp_def, LinearMap.smul_apply, LinearMap.sub_apply, ← smul_sub, smul_smul]
  have hsub : (spinMinus γ (allUpKet L) - spinMinus α (allUpKet L)) -
      (spinMinus γ (allUpKet L) - spinMinus β (allUpKet L)) =
      -(spinMinus α (allUpKet L) - spinMinus β (allUpKet L)) := by abel
  rw [hsub, smul_neg, ← neg_smul]; congr 1; ring

private lemma heisenbergBond_singletOp_right {α β γ : Fin L} (hαβ : α ≠ β)
    (hγα : γ ≠ α) (hγβ : γ ≠ β) :
    heisenbergBond α β (singletOp β γ (allUpKet L)) =
      (-(1 / 2 : ℂ)) • singletOp α β (allUpKet L) := by
  have hswap : heisenbergBond α β = heisenbergBond β α := by
    rw [heisenbergBond_eq_half_sub_permOp hαβ, heisenbergBond_eq_half_sub_permOp hαβ.symm,
      Equiv.swap_comm]
  rw [hswap, singletOp_swap γ β, LinearMap.neg_apply, map_neg,
    heisenbergBond_singletOp_left hαβ.symm hγβ hγα, singletOp_swap α β, LinearMap.neg_apply,
    smul_neg, neg_neg]

private lemma heisenbergBond_singletOp_two {α β a b : Fin L} (hαβ : α ≠ β)
    (haα : a ≠ α) (haβ : a ≠ β) (hbα : b ≠ α) (hbβ : b ≠ β) :
    heisenbergBond α β (singletOp α a (singletOp β b (allUpKet L))) =
      (1 / 2 : ℂ) • singletOp α β (singletOp a b (allUpKet L)) := by
  rw [heisenbergBond_eq_half_sub_permOp hαβ, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.comp_assoc,
    permOp_comp_singletOp, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne haα haβ,
    LinearMap.comp_assoc, permOp_comp_singletOp, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hbα hbβ, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, permOp_allUpKet]; congr 1
  simp only [singletOp_def, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub,
    ← smul_sub, smul_smul]; congr 1
  have h1 : spinMinus β (spinMinus α (allUpKet L)) = spinMinus α (spinMinus β (allUpKet L)) := by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun (spinMinus_comm β α) (allUpKet L)
  have h2 : spinMinus a (spinMinus α (allUpKet L)) = spinMinus α (spinMinus a (allUpKet L)) := by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun (spinMinus_comm a α) (allUpKet L)
  have h3 : spinMinus a (spinMinus β (allUpKet L)) = spinMinus β (spinMinus a (allUpKet L)) := by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun (spinMinus_comm a β) (allUpKet L)
  rw [h1, h2, h3]; abel

private lemma hulthenHalfVec_case3_step {D D' : TauCeti.HalfDiagram L k} {α β u : Fin L}
    (hne : α ≠ β) {S : Finset (Fin L)} (hu : u ∈ leftEndpoints D) (hαS : α ∉ S)
    (hS_eq : (leftEndpoints D).erase u = S) (hD' : leftEndpoints D' = insert α S)
    (hdisj : ∀ x ∈ S, x ≠ α ∧ x ≠ β ∧ D.val x ≠ α ∧ D.val x ≠ β)
    (hcongr : ∀ x ∈ S, D'.val x = D.val x) (hD'α : D'.val α = β)
    (hcore : heisenbergBond α β (singletOp u (D.val u) (allUpKet L)) =
      (-(1 / 2 : ℂ)) • singletOp α β (allUpKet L)) :
    heisenbergBond α β (hulthenHalfVec D) = (-(1 / 2 : ℂ)) • hulthenHalfVec D' := by
  rw [hulthenHalfVec_def, hulthenHalfVec_def, ← Finset.insert_erase hu, hS_eq, hD',
    singletProdOp_insert (by rw [← hS_eq]; exact Finset.notMem_erase u _),
    singletProdOp_insert hαS, singletOp_comp_singletProdOp, singletOp_comp_singletProdOp,
    LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.comp_apply,
    heisenbergBond_comp_singletProdOp_of_disjoint hne S D.val hdisj, LinearMap.comp_apply,
    hcore, map_smul, hD'α, singletProdOp_congr hcongr]

private lemma hulthenHalfVec_case4_step {D D' : TauCeti.HalfDiagram L k} {α β u₁ u₂ u₁' u₂' : Fin L}
    (hne : α ≠ β) {S : Finset (Fin L)} (h12 : u₁ ≠ u₂) (hu₁ : u₁ ∉ S) (hu₂ : u₂ ∉ S)
    (h12' : u₁' ≠ u₂') (hu₁' : u₁' ∉ S) (hu₂' : u₂' ∉ S)
    (hD : leftEndpoints D = insert u₁ (insert u₂ S))
    (hD' : leftEndpoints D' = insert u₁' (insert u₂' S))
    (hdisj : ∀ x ∈ S, x ≠ α ∧ x ≠ β ∧ D.val x ≠ α ∧ D.val x ≠ β)
    (hcongr : ∀ x ∈ S, D'.val x = D.val x)
    (hcore : heisenbergBond α β (singletOp u₁ (D.val u₁) (singletOp u₂ (D.val u₂) (allUpKet L))) =
      (-(1 / 2 : ℂ)) • singletOp u₁' (D'.val u₁') (singletOp u₂' (D'.val u₂') (allUpKet L))) :
    heisenbergBond α β (hulthenHalfVec D) = (-(1 / 2 : ℂ)) • hulthenHalfVec D' := by
  rw [hulthenHalfVec_def, hulthenHalfVec_def, hD, hD',
    singletProdOp_insert_two h12 hu₁ hu₂, singletProdOp_insert_two h12' hu₁' hu₂',
    LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.comp_apply,
    heisenbergBond_comp_singletProdOp_of_disjoint hne S D.val hdisj, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, hcore, map_smul, singletProdOp_congr hcongr]

/-- Exact algebraic action of the nearest-neighbor Heisenberg bond operator
$h^{\mathrm{FM}}_{i,i+1}$ on a Hulthén bracket vector `hulthenHalfVec D` (Appendix C,
lines 1637–1681): it fixes `hulthenHalfVec D` when $(i, i+1)$ is an arc, annihilates it when both
$i$ and $i+1$ are defects, and otherwise maps it to $-\frac{1}{2}$ times
`hulthenHalfVec (tlAdjStep i D)`. -/
theorem heisenbergBond_hulthenHalfVec (i : Fin (L - 1)) (D : TauCeti.HalfDiagram L k) :
    heisenbergBond ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (hulthenHalfVec D) =
      if D.val ⟨i.1, by omega⟩ = ⟨i.1 + 1, by omega⟩ then hulthenHalfVec D
      else if D.val ⟨i.1, by omega⟩ = ⟨i.1, by omega⟩ ∧
          D.val ⟨i.1 + 1, by omega⟩ = ⟨i.1 + 1, by omega⟩ then 0
      else (-(1 / 2 : ℂ)) • hulthenHalfVec (tlAdjStep i D) := by
  classical
  set α : Fin L := ⟨i.1, by omega⟩; set β : Fin L := ⟨i.1 + 1, by omega⟩
  have hα_val : α.1 = i.1 := rfl; have hβ_val : β.1 = i.1 + 1 := rfl
  have hαβ : α < β := Fin.lt_def.mpr (by omega); have hne : α ≠ β := hαβ.ne
  obtain ⟨hinv, _, hdef⟩ := Equiv.Perm.isHalfDiagram_iff.mp D.2.1
  by_cases harc : D.val α = β
  · rw [ite_eq_left harc]; set S := (leftEndpoints D).erase α
    have hαmem : α ∈ leftEndpoints D := (mem_leftEndpoints D α).mpr (harc.symm ▸ hαβ)
    have hdisj : ∀ u ∈ S, u ≠ α ∧ u ≠ β ∧ D.val u ≠ α ∧ D.val u ≠ β := fun u hu ↦ by
      have huα : u ≠ α := Finset.ne_of_mem_erase hu
      have hult : u < D.val u := (mem_leftEndpoints D u).mp (Finset.mem_of_mem_erase hu)
      have hβeq : D.val β = α := by rw [← harc, hinv α]
      have huβ : u ≠ β := fun h ↦ by
        have hβlt : β < D.val β := h ▸ hult; rw [hβeq] at hβlt; exact lt_asymm hαβ hβlt
      exact ⟨huα, huβ, fun h ↦ huβ (D.val.injective (h.trans hβeq.symm)),
        fun h ↦ huα (D.val.injective (h.trans harc.symm))⟩
    rw [hulthenHalfVec_def, ← Finset.insert_erase hαmem,
      singletProdOp_insert (Finset.notMem_erase _ _), singletOp_comp_singletProdOp,
      LinearMap.comp_apply, ← LinearMap.comp_apply,
      heisenbergBond_comp_singletProdOp_of_disjoint hne S D.val hdisj, LinearMap.comp_apply, harc,
      heisenbergBond_singletOp_self hne]
  rw [ite_eq_right harc]
  by_cases hdd : D.val α = α ∧ D.val β = β
  · rw [ite_eq_left hdd]
    have hdisj : ∀ u ∈ leftEndpoints D, u ≠ α ∧ u ≠ β ∧ D.val u ≠ α ∧ D.val u ≠ β := fun u hu ↦ by
      have hult : u < D.val u := (mem_leftEndpoints D u).mp hu
      have huα : u ≠ α := fun h ↦ by subst h; exact lt_irrefl _ (hdd.1 ▸ hult)
      have huβ : u ≠ β := fun h ↦ by subst h; exact lt_irrefl _ (hdd.2 ▸ hult)
      exact ⟨huα, huβ, fun h ↦ huα (D.val.injective (h.trans hdd.1.symm)),
        fun h ↦ huβ (D.val.injective (h.trans hdd.2.symm))⟩
    rw [hulthenHalfVec_def, ← LinearMap.comp_apply,
      heisenbergBond_comp_singletProdOp_of_disjoint hne (leftEndpoints D) D.val hdisj,
      LinearMap.comp_apply, heisenbergBond_allUpKet hne, map_zero]
  rw [ite_eq_right hdd]; set D' := tlAdjStep i D
  by_cases hβ : D.val β = β
  · have hα : D.val α ≠ α := fun h ↦ hdd ⟨h, hβ⟩
    obtain ⟨hτα, hτβ, hτγ, hτother⟩ := tlAdjPerm_case3a hinv hne hα hβ
    have hγα : D.val α < α := by
      rcases lt_or_gt_of_ne hα with h | h; · exact h
      have h1 : α.1 < (D.val α).1 := h
      have h2 : (D.val α).1 ≠ β.1 := fun he ↦ harc (Fin.ext he)
      exact absurd hβ (hdef hαβ (Fin.lt_def.mpr (by omega)))
    set γ := D.val α; set S := (leftEndpoints D).erase γ
    have hγmem : γ ∈ leftEndpoints D := (mem_leftEndpoints D γ).mpr (by simpa [γ, hinv α] using hγα)
    have hαS : α ∉ S := fun h ↦
      lt_asymm hγα ((mem_leftEndpoints D α).mp (Finset.mem_of_mem_erase h))
    have hdisj : ∀ u ∈ S, u ≠ α ∧ u ≠ β ∧ D.val u ≠ α ∧ D.val u ≠ β := fun u hu ↦ by
      have huγ : u ≠ γ := Finset.ne_of_mem_erase hu
      have hult : u < D.val u := (mem_leftEndpoints D u).mp (Finset.mem_of_mem_erase hu)
      have huα : u ≠ α := fun h ↦ by subst h; exact lt_asymm hγα hult
      have huβ : u ≠ β := fun h ↦ by subst h; exact lt_irrefl _ (hβ ▸ hult)
      exact ⟨huα, huβ, fun h ↦ huγ (D.val.injective (h.trans (hinv α).symm)),
        fun h ↦ huβ (D.val.injective (h.trans hβ.symm))⟩
    refine hulthenHalfVec_case3_step hne hγmem hαS rfl ?_ hdisj
      (fun u hu ↦ hτother u (hdisj u hu).1 (hdisj u hu).2.1 (Finset.ne_of_mem_erase hu)) hτα
      (by rw [show D.val γ = α from hinv α]; exact heisenbergBond_singletOp_left hne hγα.ne harc)
    ext u; simp only [mem_leftEndpoints, Finset.mem_insert, S, Finset.mem_erase]
    by_cases huα : u = α; · subst huα; rw [tlAdjStep_val, hτα]; simp [hαβ]
    by_cases huβ : u = β; · subst huβ; rw [tlAdjStep_val, hτβ]; simp [not_lt.mpr hαβ.le, hβ, huα]
    by_cases huγ : u = γ; · subst huγ; rw [tlAdjStep_val, hτγ]; simp [huα]
    rw [tlAdjStep_val, hτother u huα huβ huγ]; simp [huα, huγ]
  · by_cases hα : D.val α = α
    · obtain ⟨hτα, hτβ, hτγ, hτother⟩ := tlAdjPerm_case3b hinv hne hα hβ
      have hγα' : D.val β ≠ α := fun h ↦ hne.symm (D.val.injective (h.trans hα.symm))
      have hβγ : β < D.val β := by
        rcases lt_or_gt_of_ne hβ with h | h; swap; · exact h
        have h1 : (D.val β).1 < β.1 := h; have h2 : (D.val β).1 ≠ α.1 := fun he ↦ hγα' (Fin.ext he)
        exact absurd hα (hdef (a := D.val β) (x := α) (Fin.lt_def.mpr (by omega))
          (by simpa [hinv β] using hαβ))
      set γ := D.val β; set S := (leftEndpoints D).erase β
      have hβmem : β ∈ leftEndpoints D := (mem_leftEndpoints D β).mpr hβγ
      have hαS : α ∉ S := fun h ↦ by
        have h1 : α < D.val α := (mem_leftEndpoints D α).mp (Finset.mem_of_mem_erase h)
        rw [hα] at h1; exact lt_irrefl α h1
      have hdisj : ∀ u ∈ S, u ≠ α ∧ u ≠ β ∧ D.val u ≠ α ∧ D.val u ≠ β := fun u hu ↦ by
        have huβ : u ≠ β := Finset.ne_of_mem_erase hu
        have hult : u < D.val u := (mem_leftEndpoints D u).mp (Finset.mem_of_mem_erase hu)
        have huα : u ≠ α := fun h ↦ by subst h; exact lt_irrefl _ (hα ▸ hult)
        have huγ : u ≠ γ := fun h ↦ by
          subst h; rw [show D.val γ = β from hinv β] at hult; exact lt_asymm hβγ hult
        exact ⟨huα, huβ, fun h ↦ huα (D.val.injective (h.trans hα.symm)),
          fun h ↦ huγ (D.val.injective (h.trans (hinv β).symm))⟩
      have hcongr : ∀ u ∈ S, D'.val u = D.val u := fun u hu ↦ by
        have huγ : u ≠ γ := fun h ↦ by
          subst h; have hult := (mem_leftEndpoints D γ).mp (Finset.mem_of_mem_erase hu)
          rw [show D.val γ = β from hinv β] at hult; exact lt_asymm hβγ hult
        exact hτother u (hdisj u hu).1 (hdisj u hu).2.1 huγ
      refine hulthenHalfVec_case3_step hne hβmem hαS rfl ?_ hdisj hcongr hτα
        (heisenbergBond_singletOp_right hne hγα' hβγ.ne')
      ext u; simp only [mem_leftEndpoints, Finset.mem_insert, S, Finset.mem_erase]
      by_cases huα : u = α; · subst huα; rw [tlAdjStep_val, hτα]; simp [hαβ]
      by_cases huβ : u = β; · subst huβ; rw [tlAdjStep_val, hτβ]; simp [not_lt.mpr hαβ.le, huα]
      by_cases huγ : u = γ
      · subst huγ
        have hnot : ¬ γ < D.val γ := by rw [show D.val γ = β from hinv β]; exact not_lt.mpr hβγ.le
        rw [tlAdjStep_val, hτγ]; simp [huα, hnot]
      rw [tlAdjStep_val, hτother u huα huβ huγ]; simp [huα, huβ]
    · obtain ⟨hτα, hτβ, hτa, hτb, hτother⟩ := tlAdjPerm_case4 hinv hne hα hβ harc
      set a := D.val α; set b := D.val β
      have hord := case4_order_tri D.2.1 rfl hα hβ harc
      have hbα : b ≠ α := fun h ↦ harc (show D.val α = β by rw [← h, hinv β])
      have hab : a ≠ b := fun h ↦ hne (D.val.injective h)
      have hα' : α ≠ a := Ne.symm hα; have hβ' : β ≠ b := Ne.symm hβ
      set S := (leftEndpoints D).filter fun u ↦ u ≠ α ∧ u ≠ β ∧ u ≠ a ∧ u ≠ b
      have hdisj : ∀ u ∈ S, u ≠ α ∧ u ≠ β ∧ D.val u ≠ α ∧ D.val u ≠ β := fun u hu ↦ by
        obtain ⟨_, huα, huβ, hua, hub⟩ := Finset.mem_filter.mp hu
        exact ⟨huα, huβ, fun h ↦ hua (D.val.injective (h.trans (hinv α).symm)),
          fun h ↦ hub (D.val.injective (h.trans (hinv β).symm))⟩
      have hcongr : ∀ u ∈ S, D'.val u = D.val u := fun u hu ↦ by
        obtain ⟨_, huα, huβ, hua, hub⟩ := Finset.mem_filter.mp hu; exact hτother u huα huβ hua hub
      have hS_D : ∀ x, x ∈ S ↔ x < D.val x ∧ x ≠ α ∧ x ≠ β ∧ x ≠ a ∧ x ≠ b := fun x ↦ by simp [S]
      have hS_D' : ∀ x, x ∈ S ↔ x < D'.val x ∧ x ≠ α ∧ x ≠ β ∧ x ≠ a ∧ x ≠ b := fun x ↦ by
        simp only [hS_D]
        exact ⟨fun h ↦ ⟨by
            rw [tlAdjStep_val, hτother x h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2]; exact h.1, h.2⟩,
          fun h ↦ ⟨by
            have hlt := h.1; rw [tlAdjStep_val, hτother x h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2] at hlt
            exact hlt, h.2⟩⟩
      have hnotS : α ∉ S ∧ β ∉ S ∧ a ∉ S ∧ b ∉ S :=
        ⟨fun h ↦ (hS_D α).mp h |>.2.1 rfl, fun h ↦ (hS_D β).mp h |>.2.2.1 rfl,
         fun h ↦ (hS_D a).mp h |>.2.2.2.1 rfl, fun h ↦ (hS_D b).mp h |>.2.2.2.2 rfl⟩
      have h2 := heisenbergBond_singletOp_two hne hα harc hbα hβ
      rcases hord with ⟨hba, haα⟩ | ⟨haα, hβb⟩ | ⟨hβb, hba⟩
      · refine hulthenHalfVec_case4_step hne hab hnotS.2.2.1 hnotS.2.2.2
          hbα.symm hnotS.1 hnotS.2.2.2
          (leftEndpoints_eq_insert_two haα ((hba.trans haα).trans hαβ) (hinv α) (hinv β)
            hab harc hbα fun x ↦ by rw [hS_D]; tauto)
          (leftEndpoints_eq_insert_two hαβ hba hτα hτb hbα.symm hα' hβ'.symm
            fun x ↦ by rw [hS_D']; tauto) hdisj hcongr ?_
        simp only [show D.val a = α from hinv α, show D.val b = β from hinv β,
          show D'.val α = β from hτα, show D'.val b = a from hτb,
          singletOp_swap α a, singletOp_swap β b, LinearMap.neg_apply, map_neg, neg_neg, h2,
          singletOp_swap b a, smul_neg, ← neg_smul]
      · refine hulthenHalfVec_case4_step hne harc hnotS.2.2.1 hnotS.2.1 hα' hnotS.1 hnotS.2.2.1
          (leftEndpoints_eq_insert_two haα hβb (hinv α) rfl harc hab hne.symm
            fun x ↦ by rw [hS_D]; tauto)
          (leftEndpoints_eq_insert_two hαβ ((haα.trans hαβ).trans hβb) hτα hτa
            hα' hbα.symm harc fun x ↦ by rw [hS_D']) hdisj hcongr ?_
        simp only [show D.val a = α from hinv α, show D.val β = b from rfl,
          show D'.val α = β from hτα, show D'.val a = b from hτa,
          singletOp_swap α a, LinearMap.neg_apply, map_neg, h2, ← neg_smul]
      · refine hulthenHalfVec_case4_step hne hne hnotS.1 hnotS.2.1 hbα.symm hnotS.1 hnotS.2.2.2
          (leftEndpoints_eq_insert_two ((hαβ.trans hβb).trans hba) hβb rfl rfl
            hne hbα.symm (Ne.symm harc) fun x ↦ by rw [hS_D]; tauto)
          (leftEndpoints_eq_insert_two hαβ hba hτα hτb hbα.symm hα' hβ'.symm
            fun x ↦ by rw [hS_D']; tauto) hdisj hcongr ?_
        simp only [show D.val α = a from rfl, show D.val β = b from rfl,
          show D'.val α = β from hτα, show D'.val b = a from hτb,
          h2, singletOp_swap b a, LinearMap.neg_apply, map_neg, smul_neg, ← neg_smul]

end AlgebraicAction

/-! ### Wrap-around bond on planar matchings -/

section WrapAroundBond

variable {L : ℕ}

private lemma finRotate_last_val {L : ℕ} (hL : 2 ≤ L) :
    finRotate L ⟨L - 1, by omega⟩ = ⟨0, by omega⟩ := by
  cases L with | zero => omega | succ n => simpa [Fin.last] using (finRotate_last (n := n))

private lemma finRotate_zero_val {L : ℕ} (hL : 2 ≤ L) :
    finRotate L ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
  cases L with
  | zero => omega
  | succ n => exact Fin.ext (coe_finRotate_of_ne_last
      (fun h ↦ by have := congrArg Fin.val h; simp [Fin.last] at this; omega))

private lemma rotate_val_zero_eq_one_iff (hL : 2 ≤ L) (M : TauCeti.PlanarMatching L) :
    ((TauCeti.HalfDiagram.zeroEquivPlanarMatching L).symm
      (TauCeti.PlanarMatching.rotate L M)).val ⟨0, by omega⟩ = ⟨1, by omega⟩ ↔
    M.1.val ⟨0, by omega⟩ = ⟨L - 1, by omega⟩ := by
  have hr := TauCeti.PlanarMatching.rotate_apply_val_apply M ⟨L - 1, by omega⟩
  rw [finRotate_last_val hL] at hr
  constructor
  · intro h01
    have h01' : (TauCeti.PlanarMatching.rotate L M).1.val ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
      simpa using h01
    rw [h01', ← finRotate_zero_val hL] at hr
    have hlast : M.1.val ⟨L - 1, by omega⟩ = ⟨0, by omega⟩ := (finRotate L).injective hr.symm
    rw [← hlast, M.1.2.involutive]
  · intro h0L
    have hlast : M.1.val ⟨L - 1, by omega⟩ = ⟨0, by omega⟩ := by rw [← h0L, M.1.2.involutive]
    rw [hlast, finRotate_zero_val hL] at hr; simpa using hr

/-- Combinatorial Temperley–Lieb action of the wrap-around bond $(L-1, 0)$ on a planar matching
`M : TauCeti.PlanarMatching L` for $L \ge 2$, defined by conjugating `tlAdjStep` at bond $(0, 1)$
with `TauCeti.PlanarMatching.rotate L` (Appendix C, lines 1637–1681). -/
def tlWrapStep (hL : 2 ≤ L) (M : TauCeti.PlanarMatching L) : TauCeti.PlanarMatching L :=
  (TauCeti.PlanarMatching.rotate L).symm (TauCeti.HalfDiagram.zeroEquivPlanarMatching L
    (tlAdjStep ⟨0, by omega⟩
      ((TauCeti.HalfDiagram.zeroEquivPlanarMatching L).symm (TauCeti.PlanarMatching.rotate L M))))

/-- Definitional unfolding of `tlWrapStep`. -/
lemma tlWrapStep_def (hL : 2 ≤ L) (M : TauCeti.PlanarMatching L) :
    tlWrapStep hL M = (TauCeti.PlanarMatching.rotate L).symm
      (TauCeti.HalfDiagram.zeroEquivPlanarMatching L (tlAdjStep ⟨0, by omega⟩
        ((TauCeti.HalfDiagram.zeroEquivPlanarMatching L).symm (TauCeti.PlanarMatching.rotate L M))))
      := by rfl

/-- If $(0, L-1)$ is not already an arc of `M`, then `tlWrapStep hL M ≠ M`. -/
lemma tlWrapStep_ne_self (hL : 2 ≤ L) {M : TauCeti.PlanarMatching L}
    (h : M.1.val ⟨0, by omega⟩ ≠ ⟨L - 1, by omega⟩) : tlWrapStep hL M ≠ M := by
  intro heq; set e := TauCeti.HalfDiagram.zeroEquivPlanarMatching L
  set D₁ := e.symm (TauCeti.PlanarMatching.rotate L M)
  have hD₁ : tlAdjStep ⟨0, by omega⟩ D₁ = D₁ := by
    apply e.injective; apply (TauCeti.PlanarMatching.rotate L).symm.injective
    simpa [tlWrapStep_def, D₁, e] using heq
  exact tlAdjStep_ne_self ⟨0, by omega⟩ (mt (rotate_val_zero_eq_one_iff hL M).mp h)
    (fun hd ↦ (TauCeti.PlanarMatching.rotate L M).1.apply_ne ⟨0, by omega⟩
      (by simpa [D₁, e] using hd.1)) hD₁

/-- Exact algebraic action of the wrap-around Heisenberg bond $h^{\mathrm{FM}}_{L-1, 0}$ on a
singlet Hulthén bracket vector `hulthenSingletVec M` for even $L \ge 2$ (Appendix C,
lines 1637–1681). -/
theorem heisenbergBond_wrap_hulthenSingletVec (hL : Even L) (hL2 : 2 ≤ L)
    (M : TauCeti.PlanarMatching L) :
    heisenbergBond ⟨L - 1, by omega⟩ ⟨0, by omega⟩ (hulthenSingletVec M) =
      if M.1.val ⟨0, by omega⟩ = ⟨L - 1, by omega⟩ then hulthenSingletVec M
      else (-(1 / 2 : ℂ)) • hulthenSingletVec (tlWrapStep hL2 M) := by
  set e := TauCeti.HalfDiagram.zeroEquivPlanarMatching L
  set M₁ := TauCeti.PlanarMatching.rotate L M; set D₁ := e.symm M₁
  have hsym0 : (finRotate L).symm ⟨0, by omega⟩ = ⟨L - 1, by omega⟩ :=
    (Equiv.symm_apply_eq (finRotate L)).mpr (finRotate_last_val hL2).symm
  have hsym1 : (finRotate L).symm ⟨1, by omega⟩ = ⟨0, by omega⟩ :=
    (Equiv.symm_apply_eq (finRotate L)).mpr (finRotate_zero_val hL2).symm
  have hconj : translationOp L (heisenbergBond ⟨0, by omega⟩ ⟨1, by omega⟩ (hulthenSingletVec M₁)) =
      heisenbergBond ⟨L - 1, by omega⟩ ⟨0, by omega⟩ (translationOp L (hulthenSingletVec M₁)) := by
    simpa [translationOp_def, hsym0, hsym1] using LinearMap.congr_fun
      (permOp_comp_heisenbergBond (finRotate L).symm ⟨0, by omega⟩ ⟨1, by omega⟩)
      (hulthenSingletVec M₁)
  have htr : translationOp L (hulthenSingletVec M₁) = (-1 : ℂ) • hulthenSingletVec M := by
    rw [translationOp_hulthenSingletVec hL hL2 M₁]; simp [M₁]
  have hstep := heisenbergBond_hulthenHalfVec (⟨0, by omega⟩ : Fin (L - 1)) D₁
  have hdd : ¬ (D₁.val ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ D₁.val ⟨1, by omega⟩ = ⟨1, by omega⟩) :=
    fun hd ↦ M₁.1.apply_ne ⟨0, by omega⟩ (by simpa [D₁, e] using hd.1)
  rw [htr, map_smul] at hconj
  by_cases h0L : M.1.val ⟨0, by omega⟩ = ⟨L - 1, by omega⟩
  · rw [ite_eq_left h0L]; rw [ite_eq_left ((rotate_val_zero_eq_one_iff hL2 M).mpr h0L)] at hstep
    have hstep' : heisenbergBond ⟨0, by omega⟩ ⟨1, by omega⟩ (hulthenSingletVec M₁) =
        hulthenSingletVec M₁ := by simpa [hulthenSingletVec_def, D₁, e] using hstep
    rw [hstep', htr] at hconj
    exact smul_right_injective (QubitSpace L) (by norm_num : (-1 : ℂ) ≠ 0) hconj.symm
  · rw [ite_eq_right h0L]
    rw [ite_eq_right (mt (rotate_val_zero_eq_one_iff hL2 M).mp h0L), ite_eq_right hdd] at hstep
    have hstep' : heisenbergBond ⟨0, by omega⟩ ⟨1, by omega⟩ (hulthenSingletVec M₁) =
        (-(1 / 2 : ℂ)) • hulthenSingletVec (e (tlAdjStep ⟨0, by omega⟩ D₁)) := by
      simpa [hulthenSingletVec_def, D₁, e] using hstep
    rw [hstep', map_smul, translationOp_hulthenSingletVec hL hL2, smul_comm] at hconj
    exact smul_right_injective (QubitSpace L) (by norm_num : (-1 : ℂ) ≠ 0)
      (by simpa [tlWrapStep_def, D₁, M₁, e] using hconj.symm)

end WrapAroundBond

/-! ### Real Hulthén matrices for open chain and spin ring -/

section HulthenMatrices

variable {L k : ℕ}

/-- Real matrix of the adjacent Heisenberg bond $h^{\mathrm{FM}}_{i,i+1}$ in the Hulthén basis
`hulthenHalfVec` on `TauCeti.HalfDiagram L k` (column `D` gives the expansion of
$h^{\mathrm{FM}}_{i,i+1} \Phi_D$). -/
noncomputable def openChainBondMatrix {L k : ℕ} (i : Fin (L - 1)) :
    Matrix (TauCeti.HalfDiagram L k) (TauCeti.HalfDiagram L k) ℝ := fun D' D ↦
  if D.val ⟨i.1, by omega⟩ = ⟨i.1 + 1, by omega⟩ then if D' = D then 1 else 0
  else if D.val ⟨i.1, by omega⟩ = ⟨i.1, by omega⟩ ∧
      D.val ⟨i.1 + 1, by omega⟩ = ⟨i.1 + 1, by omega⟩ then 0
  else if D' = tlAdjStep i D then -(1 / 2 : ℝ) else 0

/-- Definitional unfolding of `openChainBondMatrix`. -/
lemma openChainBondMatrix_def (i : Fin (L - 1)) (D' D : TauCeti.HalfDiagram L k) :
    openChainBondMatrix i D' D =
      if D.val ⟨i.1, by omega⟩ = ⟨i.1 + 1, by omega⟩ then if D' = D then 1 else 0
      else if D.val ⟨i.1, by omega⟩ = ⟨i.1, by omega⟩ ∧
          D.val ⟨i.1 + 1, by omega⟩ = ⟨i.1 + 1, by omega⟩ then 0
      else if D' = tlAdjStep i D then -(1 / 2 : ℝ) else 0 := by rfl

/-- Real matrix of the open-chain Hamiltonian $H^{\mathrm{FM}}(C_L)$ in the Hulthén basis on
`TauCeti.HalfDiagram L k`. -/
noncomputable def openChainHulthenMatrix (L k : ℕ) :
    Matrix (TauCeti.HalfDiagram L k) (TauCeti.HalfDiagram L k) ℝ :=
  ∑ i : Fin (L - 1), openChainBondMatrix i

/-- Definitional unfolding of `openChainHulthenMatrix`. -/
lemma openChainHulthenMatrix_def (L k : ℕ) :
    openChainHulthenMatrix L k = ∑ i : Fin (L - 1), openChainBondMatrix i := by rfl

/-- Shifted negative open-chain Hulthén matrix $(L + 1)\mathbbm{1} - M(H^{\mathrm{FM}}(C_L))$,
which is entrywise nonnegative and irreducible for Perron–Frobenius analysis. -/
noncomputable def openChainShiftMatrix (L k : ℕ) :
    Matrix (TauCeti.HalfDiagram L k) (TauCeti.HalfDiagram L k) ℝ :=
  ((L + 1 : ℝ)) • 1 - openChainHulthenMatrix L k

/-- Definitional unfolding of `openChainShiftMatrix`. -/
lemma openChainShiftMatrix_def (L k : ℕ) :
    openChainShiftMatrix L k = ((L + 1 : ℝ)) • 1 - openChainHulthenMatrix L k := by rfl

/-- Matrix-expansion formula for a single adjacent Heisenberg bond on `hulthenHalfVec`. -/
lemma heisenbergBond_hulthenHalfVec_eq_sum (i : Fin (L - 1)) (D : TauCeti.HalfDiagram L k) :
    heisenbergBond ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (hulthenHalfVec D) =
      ∑ D' : TauCeti.HalfDiagram L k, (openChainBondMatrix i D' D : ℂ) • hulthenHalfVec D' := by
  rw [heisenbergBond_hulthenHalfVec i D]
  by_cases harc : D.val ⟨i.1, by omega⟩ = ⟨i.1 + 1, by omega⟩
  · simp [openChainBondMatrix_def, harc]
  by_cases hdd : D.val ⟨i.1, by omega⟩ = ⟨i.1, by omega⟩ ∧
      D.val ⟨i.1 + 1, by omega⟩ = ⟨i.1 + 1, by omega⟩; · simp [openChainBondMatrix_def, hdd]
  simp only [openChainBondMatrix_def, ite_eq_right harc, ite_eq_right hdd]
  rw [Finset.sum_eq_single (tlAdjStep i D) (fun _ _ hne ↦ by simp [hne])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

/-- Basis-action correspondence for the open-chain Hamiltonian $H^{\mathrm{FM}}(C_L)$ on
`hulthenHalfVec D`. -/
theorem openChainHamiltonian_hulthenHalfVec (D : TauCeti.HalfDiagram L k) :
    openChainHamiltonian L (hulthenHalfVec D) =
      ∑ D' : TauCeti.HalfDiagram L k,
        (openChainHulthenMatrix L k D' D : ℂ) • hulthenHalfVec D' := by
  rw [openChainHamiltonian_def, LinearMap.sum_apply, openChainHulthenMatrix_def]
  simp_rw [heisenbergBond_hulthenHalfVec_eq_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun D' _ ↦ by
    rw [Matrix.sum_apply, Complex.ofReal_sum, Finset.sum_smul]

private lemma mulVec_basis_apply {ι : Type*} [Fintype ι]
    (H : QubitSpace L →ₗ[ℂ] QubitSpace L) (b : ι → QubitSpace L) (A : Matrix ι ι ℝ)
    (hb : ∀ x, H (b x) = ∑ y, (A y x : ℂ) • b y) (v : ι → ℂ) :
    H (∑ x, v x • b x) = ∑ y, (A.map (algebraMap ℝ ℂ) *ᵥ v) y • b y := by
  rw [map_sum]; simp_rw [map_smul, hb, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_smul, Matrix.mulVec, dotProduct]
  congr 1; exact Finset.sum_congr rfl fun x _ ↦ by simp [mul_comm]

/-- Matrix-vector (`mulVec`) correspondence for $H^{\mathrm{FM}}(C_L)$ on linear combinations of
Hulthén bracket vectors `hulthenHalfVec`. -/
theorem openChainHamiltonian_sum_hulthenHalfVec (v : TauCeti.HalfDiagram L k → ℂ) :
    openChainHamiltonian L (∑ D : TauCeti.HalfDiagram L k, v D • hulthenHalfVec D) =
      ∑ D' : TauCeti.HalfDiagram L k,
        ((openChainHulthenMatrix L k).map (algebraMap ℝ ℂ) *ᵥ v) D' • hulthenHalfVec D' :=
  mulVec_basis_apply (openChainHamiltonian L) hulthenHalfVec (openChainHulthenMatrix L k)
    openChainHamiltonian_hulthenHalfVec v

/-- Real matrix of the wrap-around bond $h^{\mathrm{FM}}_{L-1, 0}$ in the singlet Hulthén basis
`hulthenSingletVec` on `TauCeti.PlanarMatching L` for $L \ge 2$. -/
noncomputable def ringWrapMatrix {L : ℕ} (hL2 : 2 ≤ L) :
    Matrix (TauCeti.PlanarMatching L) (TauCeti.PlanarMatching L) ℝ := fun M' M ↦
  if M.1.val ⟨0, by omega⟩ = ⟨L - 1, by omega⟩ then if M' = M then 1 else 0
  else if M' = tlWrapStep hL2 M then -(1 / 2 : ℝ) else 0

/-- Definitional unfolding of `ringWrapMatrix`. -/
lemma ringWrapMatrix_def (hL2 : 2 ≤ L) (M' M : TauCeti.PlanarMatching L) :
    ringWrapMatrix hL2 M' M =
      if M.1.val ⟨0, by omega⟩ = ⟨L - 1, by omega⟩ then if M' = M then 1 else 0
      else if M' = tlWrapStep hL2 M then -(1 / 2 : ℝ) else 0 := by rfl

/-- Real matrix of the spin-ring Hamiltonian $H^{\mathrm{FM}}(T_L)$ in the singlet Hulthén basis
`hulthenSingletVec` on `TauCeti.PlanarMatching L` for $L \ge 2$. -/
noncomputable def ringSingletMatrix {L : ℕ} (hL2 : 2 ≤ L) :
    Matrix (TauCeti.PlanarMatching L) (TauCeti.PlanarMatching L) ℝ :=
  Matrix.submatrix (openChainHulthenMatrix L 0)
    (TauCeti.HalfDiagram.zeroEquivPlanarMatching L).symm
    (TauCeti.HalfDiagram.zeroEquivPlanarMatching L).symm + ringWrapMatrix hL2

/-- Definitional unfolding of `ringSingletMatrix`. -/
lemma ringSingletMatrix_def (hL2 : 2 ≤ L) :
    ringSingletMatrix hL2 =
      Matrix.submatrix (openChainHulthenMatrix L 0)
        (TauCeti.HalfDiagram.zeroEquivPlanarMatching L).symm
        (TauCeti.HalfDiagram.zeroEquivPlanarMatching L).symm + ringWrapMatrix hL2 := by rfl

/-- Shifted negative spin-ring Hulthén matrix $(L + 1)\mathbbm{1} - M(H^{\mathrm{FM}}(T_L))$ on
`TauCeti.PlanarMatching L` for $L \ge 2$. -/
noncomputable def ringSingletShiftMatrix {L : ℕ} (hL2 : 2 ≤ L) :
    Matrix (TauCeti.PlanarMatching L) (TauCeti.PlanarMatching L) ℝ :=
  ((L + 1 : ℝ)) • 1 - ringSingletMatrix hL2

/-- Definitional unfolding of `ringSingletShiftMatrix`. -/
lemma ringSingletShiftMatrix_def (hL2 : 2 ≤ L) :
    ringSingletShiftMatrix hL2 = ((L + 1 : ℝ)) • 1 - ringSingletMatrix hL2 := by rfl

/-- Basis-action correspondence for the spin-ring Hamiltonian $H^{\mathrm{FM}}(T_L)$ on
`hulthenSingletVec M` for even $L \ge 2$. -/
theorem ringHamiltonian_hulthenSingletVec (hL : Even L) (hL2 : 2 ≤ L)
    (M : TauCeti.PlanarMatching L) :
    ringHamiltonian L (hulthenSingletVec M) =
      ∑ M' : TauCeti.PlanarMatching L, (ringSingletMatrix hL2 M' M : ℂ) • hulthenSingletVec M' := by
  rw [ringHamiltonian_eq_openChain_add_wrap hL2, LinearMap.add_apply]
  have hopen : openChainHamiltonian L (hulthenSingletVec M) =
      ∑ M' : TauCeti.PlanarMatching L,
        (openChainHulthenMatrix L 0 ((TauCeti.HalfDiagram.zeroEquivPlanarMatching L).symm M')
          ((TauCeti.HalfDiagram.zeroEquivPlanarMatching L).symm M) : ℂ) • hulthenSingletVec M' := by
    rw [hulthenSingletVec_def, openChainHamiltonian_hulthenHalfVec,
      ← Equiv.sum_comp (TauCeti.HalfDiagram.zeroEquivPlanarMatching L).symm]
    simp_rw [← hulthenSingletVec_def]
  have hwrap : heisenbergBond ⟨L - 1, by omega⟩ ⟨0, by omega⟩ (hulthenSingletVec M) =
      ∑ M' : TauCeti.PlanarMatching L, (ringWrapMatrix hL2 M' M : ℂ) • hulthenSingletVec M' := by
    rw [heisenbergBond_wrap_hulthenSingletVec hL hL2 M]
    by_cases h0L : M.1.val ⟨0, by omega⟩ = ⟨L - 1, by omega⟩; · simp [ringWrapMatrix_def, h0L]
    simp only [ringWrapMatrix_def, ite_eq_right h0L]
    rw [Finset.sum_eq_single (tlWrapStep hL2 M) (fun _ _ hne ↦ by simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  rw [hopen, hwrap, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun M' _ ↦ by
    rw [ringSingletMatrix_def, Matrix.add_apply, Matrix.submatrix_apply, Complex.ofReal_add,
      add_smul]

/-- Matrix-vector (`mulVec`) correspondence for $H^{\mathrm{FM}}(T_L)$ on linear combinations of
singlet Hulthén bracket vectors `hulthenSingletVec` for even $L \ge 2$. -/
theorem ringHamiltonian_sum_hulthenSingletVec (hL : Even L) (hL2 : 2 ≤ L)
    (v : TauCeti.PlanarMatching L → ℂ) :
    ringHamiltonian L (∑ M : TauCeti.PlanarMatching L, v M • hulthenSingletVec M) =
      ∑ M' : TauCeti.PlanarMatching L,
        ((ringSingletMatrix hL2).map (algebraMap ℝ ℂ) *ᵥ v) M' • hulthenSingletVec M' :=
  mulVec_basis_apply (ringHamiltonian L) hulthenSingletVec (ringSingletMatrix hL2)
    (ringHamiltonian_hulthenSingletVec hL hL2) v

end HulthenMatrices

/-! ### Nonnegativity and Perron–Frobenius irreducibility -/

section Irreducibility

variable {L k : ℕ}

private lemma openChainBondMatrix_offDiag_nonpos (i : Fin (L - 1))
    {D' D : TauCeti.HalfDiagram L k} (_hne : D' ≠ D) : openChainBondMatrix i D' D ≤ 0 := by
  rw [openChainBondMatrix_def]; split_ifs <;> norm_num

private lemma openChainBondMatrix_diag_le_one (i : Fin (L - 1)) (D : TauCeti.HalfDiagram L k) :
    openChainBondMatrix i D D ≤ 1 := by rw [openChainBondMatrix_def]; split_ifs <;> norm_num

private lemma openChainHulthenMatrix_diag_le (L k : ℕ) (D : TauCeti.HalfDiagram L k) :
    openChainHulthenMatrix L k D D ≤ ((L - 1 : ℕ) : ℝ) := by
  rw [openChainHulthenMatrix_def, Matrix.sum_apply]
  simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (L - 1))))
    fun i _ ↦ openChainBondMatrix_diag_le_one i D

/-- Every diagonal entry of `openChainShiftMatrix L k` is strictly positive. -/
theorem openChainShiftMatrix_diag_pos (L k : ℕ) (D : TauCeti.HalfDiagram L k) :
    0 < openChainShiftMatrix L k D D := by
  rw [openChainShiftMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one]
  have hle := openChainHulthenMatrix_diag_le L k D
  have hsub : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
  linarith

/-- Every entry of `openChainShiftMatrix L k` is nonnegative. -/
theorem openChainShiftMatrix_nonneg (L k : ℕ) (D' D : TauCeti.HalfDiagram L k) :
    0 ≤ openChainShiftMatrix L k D' D := by
  by_cases hEq : D' = D; · subst hEq; exact (openChainShiftMatrix_diag_pos L k D').le
  rw [openChainShiftMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hEq,
    smul_zero, zero_sub, openChainHulthenMatrix_def, Matrix.sum_apply, neg_nonneg]
  exact Finset.sum_nonpos fun i _ ↦ openChainBondMatrix_offDiag_nonpos i hEq

private lemma openChainShiftMatrix_tlAdjStep_pos (i : Fin (L - 1)) {D : TauCeti.HalfDiagram L k}
    (harc : D.val ⟨i.1, by omega⟩ ≠ ⟨i.1 + 1, by omega⟩)
    (hdd : ¬ (D.val ⟨i.1, by omega⟩ = ⟨i.1, by omega⟩ ∧
      D.val ⟨i.1 + 1, by omega⟩ = ⟨i.1 + 1, by omega⟩)) :
    0 < openChainShiftMatrix L k (tlAdjStep i D) D := by
  have hne := tlAdjStep_ne_self i harc hdd
  rw [openChainShiftMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne,
    smul_zero, zero_sub, openChainHulthenMatrix_def, Matrix.sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos' (fun j _ ↦ neg_nonneg.mpr (openChainBondMatrix_offDiag_nonpos j hne))
    ⟨i, Finset.mem_univ i, ?_⟩
  rw [openChainBondMatrix_def, ite_eq_right harc, ite_eq_right hdd, ite_eq_left rfl]; norm_num

private lemma card_filter_fin_ge (L r : ℕ) (hr : r ≤ L) :
    (Finset.univ.filter fun x : Fin L ↦ r ≤ x.1).card = L - r := by
  refine (Finset.card_bij (fun (j : Fin (L - r)) _ ↦ (⟨r + j.1, by omega⟩ : Fin L))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    fun x hx ↦ ?_).symm.trans (Fintype.card_fin (L - r))
  have hge : r ≤ x.1 := (Finset.mem_filter.mp hx).2
  exact ⟨⟨x.1 - r, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩

private def canonicalFun {L k : ℕ} (_hk : k ≤ L) (he : Even (L + k)) (x : Fin L) : Fin L :=
  if hx : x.1 < L - k then
    if h2 : x.1 % 2 = 0 then ⟨x.1 + 1, by have := Nat.even_iff.mp he; omega⟩
    else ⟨x.1 - 1, by omega⟩
  else x

private lemma canonicalFun_involutive {L k : ℕ} (hk : k ≤ L) (he : Even (L + k)) :
    Function.Involutive (canonicalFun hk he) := by
  have hev := Nat.even_iff.mp he; intro x; unfold canonicalFun
  by_cases h1 : x.1 < L - k
  · rw [dite_eq_left h1]; by_cases h2 : x.1 % 2 = 0
    · rw [dite_eq_left h2, dite_eq_left (by simp; omega), dite_eq_right (by simp; omega)]; ext; simp
    · rw [dite_eq_right h2, dite_eq_left (by simp; omega), dite_eq_left (by simp; omega)]
      ext; simp; omega
  · rw [dite_eq_right h1, dite_eq_right h1]

private lemma canonicalFun_le_succ {L k : ℕ} (hk : k ≤ L) (he : Even (L + k)) (x : Fin L) :
    (canonicalFun hk he x).1 ≤ x.1 + 1 := by unfold canonicalFun; split_ifs <;> simp; omega

/-- The canonical flat half-diagram on `L` points with `k` defects (when $k \le L$ and $L + k$ is
even), having adjacent arcs $(0, 1), (2, 3), \dots, (L-k-2, L-k-1)$ followed by defects at
$L-k, \dots, L-1$. -/
def canonicalHalfDiagram {L k : ℕ} (hk : k ≤ L) (he : Even (L + k)) : TauCeti.HalfDiagram L k :=
  ⟨(canonicalFun_involutive hk he).toPerm _,
    Equiv.Perm.isHalfDiagram_iff.mpr ⟨canonicalFun_involutive hk he,
      Equiv.Perm.isNoncrossingMatching_iff.mpr fun a b hab hba _ ↦ by
        have hle := canonicalFun_le_succ hk he a
        have h1 : a.1 < b.1 := hab; have h2 : b.1 < (canonicalFun hk he a).1 := hba; omega,
      fun a x hax hxa _ ↦ by
        have hle := canonicalFun_le_succ hk he a
        have h1 : a.1 < x.1 := hax; have h2 : x.1 < (canonicalFun hk he a).1 := hxa; omega⟩,
    by
      obtain ⟨r, hr⟩ := he
      have hfix : ∀ x : Fin L, canonicalFun hk ⟨r, hr⟩ x = x ↔ L - k ≤ x.1 := fun x ↦ by
        unfold canonicalFun; split_ifs with h1 h2
        · exact ⟨fun h ↦ by have := congrArg Fin.val h; simp at this, fun _ ↦ by omega⟩
        · exact ⟨fun h ↦ by have := congrArg Fin.val h; simp at this; omega, fun _ ↦ by omega⟩
        · exact ⟨fun _ ↦ Nat.le_of_not_lt h1, fun _ ↦ rfl⟩
      have hfilt : (Finset.univ.filter fun x : Fin L ↦
          (canonicalFun_involutive hk ⟨r, hr⟩).toPerm _ x = x) =
          Finset.univ.filter fun x : Fin L ↦ L - k ≤ x.1 := Finset.filter_congr fun x _ ↦ hfix x
      rw [hfilt, card_filter_fin_ge L (L - k) (Nat.sub_le L k)]; omega⟩

private def arcLenSum (D : TauCeti.HalfDiagram L k) : ℕ :=
  ∑ a ∈ leftEndpoints D, ((D.val a : ℕ) - (a : ℕ) - 1)

private lemma arcLenSum_eq_insert_two {E : TauCeti.HalfDiagram L k} {u₁ u₂ : Fin L}
    {R : Finset (Fin L)} (h12 : u₁ ≠ u₂) (hu₁ : u₁ ∉ R) (hu₂ : u₂ ∉ R)
    (hE : leftEndpoints E = insert u₁ (insert u₂ R)) :
    arcLenSum E = ((E.val u₁ : ℕ) - (u₁ : ℕ) - 1) + ((E.val u₂ : ℕ) - (u₂ : ℕ) - 1) +
      ∑ u ∈ R, ((E.val u : ℕ) - (u : ℕ) - 1) := by
  unfold arcLenSum
  rw [hE, Finset.sum_insert (by simp [h12, hu₁]), Finset.sum_insert hu₂, add_assoc]

private def defectWeight (D : TauCeti.HalfDiagram L k) : ℕ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin L ↦ D.val x = x), (L - (x : ℕ))

private def diagramMeasure (D : TauCeti.HalfDiagram L k) : ℕ :=
  (L * L + 1) * arcLenSum D + defectWeight D

private lemma defectWeight_lt (D : TauCeti.HalfDiagram L k) : defectWeight D < L * L + 1 := by
  have h1 : defectWeight D ≤ (Finset.univ.filter fun x : Fin L ↦ D.val x = x).card * L := by
    simpa [defectWeight] using Finset.sum_le_sum
      (s := Finset.univ.filter fun x : Fin L ↦ D.val x = x) fun x _ ↦ Nat.sub_le L x.1
  have h2 : (Finset.univ.filter fun x : Fin L ↦ D.val x = x).card * L ≤ L * L := by
    simpa using Nat.mul_le_mul_right L
      (Finset.card_filter_le Finset.univ (fun x : Fin L ↦ D.val x = x))
  omega

private lemma eq_canonical_of_flat_of_no_defect_arc {L k : ℕ} (hk : k ≤ L) (he : Even (L + k))
    (D : TauCeti.HalfDiagram L k)
    (hflat : ∀ a : Fin L, a < D.val a → (D.val a : ℕ) = a.1 + 1)
    (hno : ∀ d : Fin L, ∀ hd : d.1 + 2 < L,
      D.val d = d → D.val ⟨d.1 + 1, by omega⟩ ≠ ⟨d.1 + 2, hd⟩) :
    D = canonicalHalfDiagram hk he := by
  have hinv := (Equiv.Perm.isHalfDiagram_iff.mp D.2.1).1; obtain ⟨r, hr⟩ := he
  have hdef_right : ∀ d : Fin L, D.val d = d → ∀ x : Fin L, d ≤ x → D.val x = x := by
    intro d hd; suffices h : ∀ n : ℕ, ∀ (hn : n < L), d.1 ≤ n → D.val ⟨n, hn⟩ = ⟨n, hn⟩ from
      fun x hx ↦ h x.1 x.2 hx
    intro n; induction n with
    | zero => intro hn _; exact (show (⟨0, hn⟩ : Fin L) = d by ext; simp; omega) ▸ hd
    | succ m ih =>
      intro hn hle; rcases eq_or_lt_of_le hle with hEq | hlt
      · exact (show (⟨m + 1, hn⟩ : Fin L) = d by ext; simp; omega) ▸ hd
      · have hm : D.val ⟨m, by omega⟩ = ⟨m, by omega⟩ := ih (by omega) (by omega)
        set y : Fin L := ⟨m + 1, hn⟩
        rcases lt_trichotomy (D.val y) y with hlt' | hEq' | hgt'
        · have h1 := hflat (D.val y) (by simpa [hinv y] using hlt'); rw [hinv y] at h1
          have hdm : D.val y = ⟨m, by omega⟩ := Fin.ext (by simp [y] at h1 ⊢; omega)
          exact absurd (congrArg Fin.val (D.val.injective (hdm.trans hm.symm))) (by simp [y])
        · exact hEq'
        · have h1 := hflat y hgt'
          have hlt2 : m + 2 < L := by have := (D.val y).2; simp [y] at h1; omega
          exact absurd (Fin.ext h1) (hno ⟨m, by omega⟩ hlt2 hm)
  have hdef_iff : ∀ x : Fin L, D.val x = x ↔ L - k ≤ x.1 := by
    by_cases hk0 : k = 0
    · intro x
      have hcard0 : (Finset.univ.filter fun x : Fin L ↦ D.val x = x).card = 0 := hk0 ▸ D.2.2
      have hne : D.val x ≠ x :=
        Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hcard0) (Finset.mem_univ x)
      exact ⟨fun h ↦ absurd h hne, fun h ↦ by omega⟩
    · have hne_set : (Finset.univ.filter fun x : Fin L ↦ D.val x = x).Nonempty :=
        Finset.card_pos.mp (D.2.2.symm ▸ Nat.pos_of_ne_zero hk0)
      set d₀ := (Finset.univ.filter fun x : Fin L ↦ D.val x = x).min' hne_set
      have hd₀ : D.val d₀ = d₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hne_set)).2
      have hset : Finset.univ.filter (fun x : Fin L ↦ D.val x = x) =
          Finset.univ.filter (fun x : Fin L ↦ d₀.1 ≤ x.1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hx ↦ Fin.le_def.mp (Finset.min'_le
            (Finset.univ.filter fun y : Fin L ↦ D.val y = y) x
            (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)),
          fun hx ↦ hdef_right d₀ hd₀ x (Fin.le_def.mpr hx)⟩
      have hd₀_val : (d₀ : ℕ) = L - k := by
        have h2 : (Finset.univ.filter fun x : Fin L ↦ d₀.1 ≤ x.1).card = k := hset ▸ D.2.2
        rw [card_filter_fin_ge L (d₀ : ℕ) d₀.2.le] at h2
        have hd₀_lt : (d₀ : ℕ) < L := d₀.2; omega
      intro x; rw [← hd₀_val]; simpa using Finset.ext_iff.mp hset x
  have harc_val : ∀ n : ℕ, ∀ (hn : n < L - k),
      D.val ⟨n, by omega⟩ =
        if hev : n % 2 = 0 then ⟨n + 1, by omega⟩ else ⟨n - 1, by omega⟩ := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn; have hne : D.val ⟨n, by omega⟩ ≠ ⟨n, by omega⟩ := fun h ↦ by
        have hle := (hdef_iff ⟨n, by omega⟩).mp h; simp only at hle; omega
      by_cases hev2 : n % 2 = 0
      · rw [dite_eq_left hev2]; rcases lt_or_gt_of_ne hne with hlt | hgt
        · exfalso; have h1 := hflat (D.val ⟨n, by omega⟩)
            (show D.val ⟨n, by omega⟩ < D.val (D.val ⟨n, by omega⟩) by rw [hinv]; exact hlt)
          rw [hinv] at h1
          have hprev : D.val ⟨n, by omega⟩ = ⟨n - 1, by omega⟩ := Fin.ext (by simp at h1 ⊢; omega)
          have hnp : n ≠ 0 := fun h0 ↦ by subst h0; exact Nat.not_lt_zero _ hlt
          have hih := ih (n - 1) (by omega) (by omega); rw [dite_eq_right (by omega)] at hih
          have h2 : D.val ⟨n - 1, by omega⟩ = ⟨n, by omega⟩ := by rw [← hprev, hinv]
          rw [hih] at h2; have := congrArg Fin.val h2; simp at this; omega
        · exact Fin.ext (hflat ⟨n, by omega⟩ hgt)
      · rw [dite_eq_right hev2]
        have hih := ih (n - 1) (by omega) (by omega); rw [dite_eq_left (by omega)] at hih
        have hstep : (⟨(n - 1) + 1, by omega⟩ : Fin L) = ⟨n, by omega⟩ := Fin.ext (by simp; omega)
        rw [hstep] at hih; rw [← hih, hinv]
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  change D.val x = canonicalFun hk ⟨r, hr⟩ x; unfold canonicalFun
  split_ifs with hx h2
  · have h := harc_val x.1 hx; rw [dite_eq_left h2] at h; simpa using h
  · have h := harc_val x.1 hx; rw [dite_eq_right h2] at h; simpa using h
  · exact (hdef_iff x).mpr (Nat.le_of_not_lt hx)

private lemma exists_descent_reversible {L k : ℕ} (hk : k ≤ L) (he : Even (L + k))
    (D : TauCeti.HalfDiagram L k) (hD : D ≠ canonicalHalfDiagram hk he) :
    ∃ P : TauCeti.HalfDiagram L k,
      diagramMeasure P < diagramMeasure D ∧
      0 < openChainShiftMatrix L k P D ∧ 0 < openChainShiftMatrix L k D P := by
  classical
  obtain ⟨hinv, hnc, hdef⟩ := Equiv.Perm.isHalfDiagram_iff.mp D.2.1
  by_cases hflat : arcLenSum D = 0
  · have hflat_all : ∀ a : Fin L, a < D.val a → (D.val a : ℕ) = a.1 + 1 := fun a hlt ↦ by
      have h0 := (Finset.sum_eq_zero_iff.mp hflat) a ((mem_leftEndpoints D a).mpr hlt)
      have : a.1 < (D.val a).1 := hlt; omega
    obtain ⟨d, hd, hdd_eq, hda_eq⟩ : ∃ d : Fin L, ∃ hd : d.1 + 2 < L,
        D.val d = d ∧ D.val ⟨d.1 + 1, by omega⟩ = ⟨d.1 + 2, hd⟩ := by
      by_contra hno; push Not at hno
      exact hD (eq_canonical_of_flat_of_no_defect_arc hk he D hflat_all hno)
    set d₁ : Fin L := ⟨d.1 + 1, by omega⟩; set d₂ : Fin L := ⟨d.1 + 2, hd⟩
    have hda' : D.val d₁ = d₂ := hda_eq; set P := tlAdjStep (⟨d.1, by omega⟩ : Fin (L - 1)) D
    have hne01 : d ≠ d₁ := fun h ↦ by have := congrArg Fin.val h; simp [d₁] at this
    have hne12 : d₁ ≠ d₂ := fun h ↦ by have := congrArg Fin.val h; simp [d₁, d₂] at this
    have hne02 : d ≠ d₂ := fun h ↦ by have := congrArg Fin.val h; simp [d₂] at this
    have hposPD : 0 < openChainShiftMatrix L k P D :=
      openChainShiftMatrix_tlAdjStep_pos ⟨d.1, by omega⟩ (by rw [hdd_eq]; exact hne01)
        (fun h ↦ hne12 (hda'.symm.trans (show D.val d₁ = d₁ from h.2)).symm)
    obtain ⟨hPd, hPd₁, hPd₂, hPother⟩ :=
      tlAdjPerm_case3b hinv hne01 hdd_eq (by rw [hda']; exact hne12.symm)
    rw [hda'] at hPd₂ hPother
    have htl_eq : tlAdjStep ⟨d.1 + 1, by omega⟩ P = D := by
      obtain ⟨hQd₁, hQd₂, hQd, hQother⟩ :=
        tlAdjPerm_case3a (Equiv.Perm.isHalfDiagram_iff.mp P.2.1).1 hne12
          (by rw [show P.val d₁ = d from hPd₁]; exact hne01) hPd₂
      rw [show P.val d₁ = d from hPd₁] at hQd hQother; refine Subtype.ext (Equiv.ext fun x ↦ ?_)
      by_cases hx0 : x = d; · rw [hx0]; exact hQd.trans hdd_eq.symm
      by_cases hx1 : x = d₁; · rw [hx1]; exact hQd₁.trans hda'.symm
      by_cases hx2 : x = d₂; · rw [hx2]; exact hQd₂.trans (by rw [← hda', hinv])
      exact (hQother x hx1 hx2 hx0).trans (hPother x hx0 hx1 hx2)
    have hposDP : 0 < openChainShiftMatrix L k D P :=
      htl_eq ▸ openChainShiftMatrix_tlAdjStep_pos ⟨d.1 + 1, by omega⟩
        (by rw [show P.val d₁ = d from hPd₁]; exact hne02)
        (fun h ↦ hne01 ((show P.val d₁ = d from hPd₁).symm.trans h.1))
    have hP_flat : arcLenSum P = 0 := Finset.sum_eq_zero fun a ha ↦ by
      have hlt : a < P.val a := (mem_leftEndpoints P a).mp ha
      by_cases ha0 : a = d; · rw [ha0, show P.val d = d₁ from hPd]; simp [d₁]
      by_cases ha1 : a = d₁
      · rw [ha1, show P.val d₁ = d from hPd₁] at hlt
        exact absurd (show d₁.1 < d.1 from hlt) (by simp [d₁])
      by_cases ha2 : a = d₂; · rw [ha2, show P.val d₂ = d₂ from hPd₂] at hlt; simp at hlt
      rw [show P.val a = D.val a from hPother a ha0 ha1 ha2] at hlt ⊢
      have := hflat_all a hlt; omega
    have hdef_set : Finset.univ.filter (fun x : Fin L ↦ P.val x = x) =
        insert d₂ ((Finset.univ.filter fun x : Fin L ↦ D.val x = x).erase d) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase]
      by_cases hx0 : x = d; · rw [hx0]; simp [show P.val d = d₁ from hPd, hne01.symm, hne02]
      by_cases hx1 : x = d₁
      · rw [hx1]; simp [show P.val d₁ = d from hPd₁, hne01, hne12, hda', hne12.symm]
      by_cases hx2 : x = d₂; · rw [hx2]; simp [show P.val d₂ = d₂ from hPd₂]
      simp [show P.val x = D.val x from hPother x hx0 hx1 hx2, hx0, hx2]
    have hd_mem : d ∈ Finset.univ.filter (fun x : Fin L ↦ D.val x = x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ d, hdd_eq⟩
    have hd₂_not : d₂ ∉ (Finset.univ.filter fun x : Fin L ↦ D.val x = x).erase d := fun h ↦ by
      have h2 : D.val d₂ = d₂ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
      rw [← hda', hinv] at h2; exact hne12 (hda'.symm.trans h2.symm).symm
    have hdw_lt : defectWeight P < defectWeight D := by
      unfold defectWeight
      rw [hdef_set, Finset.sum_insert hd₂_not, ← Finset.add_sum_erase _ _ hd_mem]
      simp only [d₂]; omega
    exact ⟨P, by unfold diagramMeasure; rw [hflat, hP_flat]; omega, hposPD, hposDP⟩
  · set S := (leftEndpoints D).filter fun a ↦ a.1 + 1 < (D.val a).1
    have hS : S.Nonempty := by
      by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
      exact hflat (Finset.sum_eq_zero fun a ha ↦ by
        have hnot : ¬ a.1 + 1 < (D.val a).1 := fun hlt ↦
          Finset.notMem_empty a (hE ▸ Finset.mem_filter.mpr ⟨ha, hlt⟩)
        have : a.1 < (D.val a).1 := (mem_leftEndpoints D a).mp ha; omega)
    obtain ⟨a, haS, hamin⟩ := Finset.exists_min_image S (fun a ↦ (D.val a).1 - a.1) hS
    obtain ⟨_, ha_long⟩ := Finset.mem_filter.mp haS
    set b := D.val a; have hb_eq : b.1 = (D.val a).1 := rfl
    have ha_lt_L : a.1 + 2 < L := by have := b.2; omega
    set a₁ : Fin L := ⟨a.1 + 1, by omega⟩; set a₂ : Fin L := ⟨a.1 + 2, ha_lt_L⟩
    have ha₁_val : a₁.1 = a.1 + 1 := rfl; have ha₂_val : a₂.1 = a.1 + 2 := rfl
    have haa₁ : a < a₁ := Fin.lt_def.mpr (by omega)
    have ha₁b : a₁ < b := Fin.lt_def.mpr (by change a.1 + 1 < b.1; exact ha_long)
    have ha₁_ne : D.val a₁ ≠ a₁ := hdef haa₁ ha₁b
    have ha₁_in : D.val a₁ ∈ Set.Ioo a b := hnc.apply_mem_Ioo hinv haa₁ ha₁b
    have ha₁_lt : a₁ < D.val a₁ := Fin.lt_def.mpr (by
      have h1 : a.1 < (D.val a₁).1 := ha₁_in.1
      have h2 : (D.val a₁).1 ≠ a₁.1 := fun he ↦ ha₁_ne (Fin.ext he); omega)
    have ha₁_partner : D.val a₁ = a₂ := by
      have hnot : ¬ a₁.1 + 1 < (D.val a₁).1 := fun hlt ↦ by
        have hle := hamin a₁ (Finset.mem_filter.mpr ⟨(mem_leftEndpoints D a₁).mpr ha₁_lt, hlt⟩)
        have h1 : (D.val a₁).1 < b.1 := ha₁_in.2; omega
      have hgt : a₁.1 < (D.val a₁).1 := ha₁_lt; exact Fin.ext (by omega)
    have ha₂b : a₂ < b := ha₁_partner ▸ ha₁_in.2; have ha₁a₂ : a₁ < a₂ := Fin.lt_def.mpr (by omega)
    set P := tlAdjStep (⟨a.1, by omega⟩ : Fin (L - 1)) D
    have hposPD : 0 < openChainShiftMatrix L k P D :=
      openChainShiftMatrix_tlAdjStep_pos ⟨a.1, by omega⟩ ha₁b.ne' (fun h ↦ ha₁_ne h.2)
    obtain ⟨hPa, hPa₁, hPb, hPa₂, hPother⟩ :=
      tlAdjPerm_case4 hinv haa₁.ne (haa₁.trans ha₁b).ne' ha₁_ne ha₁b.ne'
    rw [ha₁_partner] at hPb hPa₂ hPother
    have hP_arc : P.val a₁ ≠ a₂ := by rw [show P.val a₁ = a from hPa₁]; exact (haa₁.trans ha₁a₂).ne
    have htl_eq : tlAdjStep ⟨a.1 + 1, by omega⟩ P = D := by
      obtain ⟨hQa₁, hQa₂, hQa, hQb, hQother⟩ :=
        tlAdjPerm_case4 (Equiv.Perm.isHalfDiagram_iff.mp P.2.1).1 ha₁a₂.ne
          (by rw [show P.val a₁ = a from hPa₁]; exact haa₁.ne)
          (by rw [show P.val a₂ = b from hPa₂]; exact ha₂b.ne') hP_arc
      rw [show P.val a₁ = a from hPa₁, show P.val a₂ = b from hPa₂] at hQa hQb hQother
      refine Subtype.ext (Equiv.ext fun x ↦ ?_)
      by_cases hx0 : x = a; · rw [hx0]; exact hQa
      by_cases hx1 : x = a₁; · rw [hx1]; exact hQa₁.trans ha₁_partner.symm
      by_cases hx2 : x = a₂; · rw [hx2]; exact hQa₂.trans (by rw [← ha₁_partner, hinv])
      by_cases hxb : x = b; · rw [hxb]; exact hQb.trans (hinv a).symm
      exact (hQother x hx1 hx2 hx0 hxb).trans (hPother x hx0 hx1 hxb hx2)
    have hposDP : 0 < openChainShiftMatrix L k D P :=
      htl_eq ▸ openChainShiftMatrix_tlAdjStep_pos ⟨a.1 + 1, by omega⟩ hP_arc
        (fun h ↦ haa₁.ne ((show P.val a₁ = a from hPa₁).symm.trans h.1))
    set R := (leftEndpoints D).filter fun u ↦ u ≠ a ∧ u ≠ a₁ ∧ u ≠ a₂ ∧ u ≠ b
    have hR_D : ∀ x, x ∈ R ↔ x < D.val x ∧ x ≠ a ∧ x ≠ a₁ ∧ x ≠ a₂ ∧ x ≠ b := fun x ↦ by simp [R]
    have hR_P : ∀ x, x ∈ R ↔ x < P.val x ∧ x ≠ a ∧ x ≠ a₁ ∧ x ≠ a₂ ∧ x ≠ b := fun x ↦ by
      simp only [hR_D]
      exact ⟨fun h ↦ ⟨by rw [show P.val x = D.val x from
            hPother x h.2.1 h.2.2.1 h.2.2.2.2 h.2.2.2.1]; exact h.1, h.2⟩,
        fun h ↦ ⟨by rw [← show P.val x = D.val x from
            hPother x h.2.1 h.2.2.1 h.2.2.2.2 h.2.2.2.1]; exact h.1, h.2⟩⟩
    have hleftD : leftEndpoints D = insert a (insert a₁ R) :=
      leftEndpoints_eq_insert_two (haa₁.trans ha₁b) ha₁a₂ rfl ha₁_partner
        haa₁.ne (haa₁.trans ha₁a₂).ne ha₁b.ne fun x ↦ by rw [hR_D]; tauto
    have hleftP : leftEndpoints P = insert a (insert a₂ R) :=
      leftEndpoints_eq_insert_two haa₁ ha₂b (show P.val a = a₁ from hPa)
        (show P.val a₂ = b from hPa₂) (haa₁.trans ha₁a₂).ne (haa₁.trans ha₁b).ne ha₁a₂.ne'
        fun x ↦ by rw [hR_P]
    have harc_lt : arcLenSum P < arcLenSum D := by
      have hRsum : ∑ u ∈ R, ((P.val u : ℕ) - (u : ℕ) - 1) =
          ∑ u ∈ R, ((D.val u : ℕ) - (u : ℕ) - 1) :=
        Finset.sum_congr rfl fun u hu ↦ by
          obtain ⟨_, hu0, hu1, hu2, hub⟩ := Finset.mem_filter.mp hu
          rw [show P.val u = D.val u from hPother u hu0 hu1 hub hu2]
      rw [arcLenSum_eq_insert_two (haa₁.trans ha₁a₂).ne
          (fun h ↦ (hR_D a).mp h |>.2.1 rfl) (fun h ↦ (hR_D a₂).mp h |>.2.2.2.1 rfl) hleftP,
        arcLenSum_eq_insert_two haa₁.ne
          (fun h ↦ (hR_D a).mp h |>.2.1 rfl) (fun h ↦ (hR_D a₁).mp h |>.2.2.1 rfl) hleftD,
        hRsum, show P.val a = a₁ from hPa, show P.val a₂ = b from hPa₂, ha₁_partner, ← hb_eq]
      have hlt2 : a₂.1 < b.1 := ha₂b; omega
    exact ⟨P, by have := defectWeight_lt P; unfold diagramMeasure; nlinarith, hposPD, hposDP⟩

/-- Strong-connectivity irreducibility of `openChainShiftMatrix L k` whenever $k \le L$ and $L + k$
is even (Section 2, lines 433–458). -/
theorem openChainShiftMatrix_isIrreducible (hk : k ≤ L) (he : Even (L + k)) :
    (openChainShiftMatrix L k).IsIrreducible := by
  refine ⟨openChainShiftMatrix_nonneg L k, ?_⟩
  let : Quiver (TauCeti.HalfDiagram L k) := (openChainShiftMatrix L k).toQuiver
  set D₀ := canonicalHalfDiagram hk he
  have hreach : ∀ n : ℕ, ∀ D : TauCeti.HalfDiagram L k, diagramMeasure D = n →
      Nonempty (Quiver.Path D D₀) ∧ Nonempty (Quiver.Path D₀ D) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro D hmeas
      by_cases hEq : D = D₀; · subst hEq; exact ⟨⟨Quiver.Path.nil⟩, ⟨Quiver.Path.nil⟩⟩
      obtain ⟨P, hlt, hPD, hDP⟩ := exists_descent_reversible hk he D hEq
      obtain ⟨⟨p₁⟩, ⟨p₂⟩⟩ := ih (diagramMeasure P) (hmeas ▸ hlt) P rfl
      exact ⟨⟨(Quiver.Path.nil.cons (PLift.up hDP)).comp p₁⟩, ⟨p₂.cons (PLift.up hPD)⟩⟩
  intro D₁ D₂
  obtain ⟨⟨p₁⟩, -⟩ := hreach (diagramMeasure D₁) D₁ rfl; obtain ⟨-, ⟨p₂⟩⟩ := hreach _ D₂ rfl
  refine ⟨(p₁.cons (PLift.up (openChainShiftMatrix_diag_pos L k D₀))).comp p₂, ?_⟩
  simp [Quiver.Path.length_comp]

private lemma ringWrapMatrix_offDiag_nonpos (hL2 : 2 ≤ L) {M' M : TauCeti.PlanarMatching L}
    (_hne : M' ≠ M) : ringWrapMatrix hL2 M' M ≤ 0 := by
  rw [ringWrapMatrix_def]; split_ifs <;> norm_num

private lemma ringWrapMatrix_diag_le_one (hL2 : 2 ≤ L) (M : TauCeti.PlanarMatching L) :
    ringWrapMatrix hL2 M M ≤ 1 := by rw [ringWrapMatrix_def]; split_ifs <;> norm_num

/-- Every diagonal entry of `ringSingletShiftMatrix hL2` is strictly positive. -/
theorem ringSingletShiftMatrix_diag_pos (hL2 : 2 ≤ L) (M : TauCeti.PlanarMatching L) :
    0 < ringSingletShiftMatrix hL2 M M := by
  rw [ringSingletShiftMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, ringSingletMatrix_def, Matrix.add_apply, Matrix.submatrix_apply]
  have h1 := openChainHulthenMatrix_diag_le L 0
    ((TauCeti.HalfDiagram.zeroEquivPlanarMatching L).symm M)
  have h2 := ringWrapMatrix_diag_le_one hL2 M
  have hsub : ((L - 1 : ℕ) : ℝ) + 1 = (L : ℝ) := by
    have : (L - 1) + 1 = L := Nat.sub_add_cancel (by omega); exact_mod_cast this
  linarith

private lemma ringSingletShiftMatrix_offDiag_ge (hL2 : 2 ≤ L) {M' M : TauCeti.PlanarMatching L}
    (hne : M' ≠ M) :
    openChainShiftMatrix L 0 ((TauCeti.HalfDiagram.zeroEquivPlanarMatching L).symm M')
      ((TauCeti.HalfDiagram.zeroEquivPlanarMatching L).symm M) ≤
    ringSingletShiftMatrix hL2 M' M := by
  set e := TauCeti.HalfDiagram.zeroEquivPlanarMatching L
  have hne' : e.symm M' ≠ e.symm M := e.symm.injective.ne hne
  have hwrap := ringWrapMatrix_offDiag_nonpos hL2 hne
  rw [ringSingletShiftMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne,
    smul_zero, zero_sub, ringSingletMatrix_def, Matrix.add_apply, Matrix.submatrix_apply,
    openChainShiftMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne',
    smul_zero, zero_sub]
  linarith

/-- Every entry of `ringSingletShiftMatrix hL2` is nonnegative. -/
theorem ringSingletShiftMatrix_nonneg (hL2 : 2 ≤ L) (M' M : TauCeti.PlanarMatching L) :
    0 ≤ ringSingletShiftMatrix hL2 M' M := by
  by_cases hEq : M' = M; · subst hEq; exact (ringSingletShiftMatrix_diag_pos hL2 M').le
  exact (openChainShiftMatrix_nonneg L 0 _ _).trans (ringSingletShiftMatrix_offDiag_ge hL2 hEq)

/-- Strong-connectivity irreducibility of `ringSingletShiftMatrix hL2` for even $L \ge 2$
(Section 2, lines 433–458; Appendix C, lines 1637–1681). -/
theorem ringSingletShiftMatrix_isIrreducible (hL : Even L) (hL2 : 2 ≤ L) :
    (ringSingletShiftMatrix hL2).IsIrreducible := by
  refine ⟨ringSingletShiftMatrix_nonneg hL2, ?_⟩
  have hirr := openChainShiftMatrix_isIrreducible (L := L) (k := 0) (Nat.zero_le L)
    (by simpa using hL)
  set e := TauCeti.HalfDiagram.zeroEquivPlanarMatching L
  have hlift : ∀ {D₁ D₂ : TauCeti.HalfDiagram L 0}
      (p : @Quiver.Path _ (openChainShiftMatrix L 0).toQuiver D₁ D₂),
      ∃ q : @Quiver.Path _ (ringSingletShiftMatrix hL2).toQuiver (e D₁) (e D₂),
        @Quiver.Path.length _ (ringSingletShiftMatrix hL2).toQuiver _ _ q =
          @Quiver.Path.length _ (openChainShiftMatrix L 0).toQuiver _ _ p := by
    intro D₁ D₂ p; induction p with
    | nil => exact ⟨@Quiver.Path.nil _ (ringSingletShiftMatrix hL2).toQuiver _, rfl⟩
    | @cons B C r edge ih =>
      obtain ⟨q, hq⟩ := ih
      have hedge : 0 < ringSingletShiftMatrix hL2 (e B) (e C) := by
        by_cases hEq : B = C; · subst hEq; exact ringSingletShiftMatrix_diag_pos hL2 (e B)
        have h1 : 0 < openChainShiftMatrix L 0 (e.symm (e B)) (e.symm (e C)) := by
          simpa using edge.down
        exact h1.trans_le (ringSingletShiftMatrix_offDiag_ge hL2 (e.injective.ne hEq))
      exact ⟨@Quiver.Path.cons _ (ringSingletShiftMatrix hL2).toQuiver _ _ _ q (PLift.up hedge),
        congrArg Nat.succ hq⟩
  intro M₁ M₂; obtain ⟨p, hp⟩ := hirr.connected (e.symm M₁) (e.symm M₂); obtain ⟨q, hq⟩ := hlift p
  generalize hx : e (e.symm M₁) = X, hy : e (e.symm M₂) = Y at q hq
  obtain rfl := hx.symm.trans (Equiv.apply_symm_apply e M₁)
  obtain rfl := hy.symm.trans (Equiv.apply_symm_apply e M₂); exact ⟨q, hq ▸ hp⟩

end Irreducibility

end Papers.arxiv_2307_12773
