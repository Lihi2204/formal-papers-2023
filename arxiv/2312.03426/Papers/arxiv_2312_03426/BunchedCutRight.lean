module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Agata Ciabattoni, Didier
   Galmiche, Marianna Girlando, Dominique Larchey-Wendling, Daniel Méry, Nicola Olivetti,
   Revantha Ramanayake, "Internal and External Calculi: Ordering the Jungle without Being Lost
   in Translations", arXiv:2312.03426, https://arxiv.org/abs/2312.03426, DOI:
   https://doi.org/10.18778/0138-0680.2025.02. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03426.BunchedWeakening
import Mathlib.Data.Set.Finite.Basic

/-!
# Bunched Implications Logic BI: Right-Derivation Inversion for `GBI` Multicut

This module provides the base-case reductions, principal cut reductions, and right-derivation case
analysis (`BunchedCutAux.multicut_right`) for monotone multicut admissibility in repaired `GBI`,
consumed by `BunchedCutElim.lean`.

## Main declarations

- `Papers.arxiv_2312_03426.BunchedCutAux.multicut_id_left`,
  `Papers.arxiv_2312_03426.BunchedCutAux.multicut_id_right`,
  `Papers.arxiv_2312_03426.BunchedCutAux.multicut_bot_right`.
- `Papers.arxiv_2312_03426.BunchedCutAux.multicut_imp`,
  `Papers.arxiv_2312_03426.BunchedCutAux.multicut_and`.
- `Papers.arxiv_2312_03426.BunchedCutAux.multicut_right`: height-reducing right-derivation
  inversion lemma for monotone multicut in `GBI`.

## Source correspondence

- `main.tex` (`\label{fig:gbi-logical-rules}`, lines 3144–3461, 3866–3876): right-premise multicut
  reductions supporting `GBI` cut admissibility.
-/

public section

namespace Papers.arxiv_2312_03426

namespace BunchedCutAux

universe u v

section RightMulticut

variable {P : Type u} {L : Type v}

private lemma multiset_ac {α : Type*} :
    Std.Associative (α := Multiset α) (· + ·) ∧ Std.Commutative (α := Multiset α) (· + ·) :=
  ⟨⟨Multiset.add_assoc⟩, ⟨Multiset.add_comm⟩⟩

/-- Propagate freshness across two constraints already occurring in `C`. -/
lemma not_mem_letters_cons2 {x : L} {c₁ c₂ : BILabel L × BILabel L}
    {C : Multiset (BILabel L × BILabel L)} {Γ Δ : Multiset (BIFormula P × BILabel L)}
    (h₁ : c₁ ∈ C) (h₂ : c₂ ∈ C) (hx : x ∉ (⟨C, Γ, Δ⟩ : GBISeq P L).letters) :
    x ∉ (⟨c₁ ::ₘ c₂ ::ₘ C, Γ, Δ⟩ : GBISeq P L).letters :=
  not_mem_letters_of_sub
    (fun _ hc ↦ (Multiset.mem_cons.mp hc).elim (fun h ↦ h ▸ h₁) fun hc' ↦
      (Multiset.mem_cons.mp hc').elim (fun h ↦ h ▸ h₂) id)
    (fun _ h ↦ h) (fun _ h ↦ h) hx

/-- Multicut when the left derivation ends in an identity axiom on the cut formula. -/
theorem multicut_id_left {A : BIFormula P} {M₂ : Multiset (BILabel L)}
    {C : Multiset (BILabel L × BILabel L)} {Γ Δ : Multiset (BIFormula P × BILabel L)}
    {ℓ₁ : BILabel L} (hle : ∀ ℓ₂ ∈ M₂, (ℓ₁, ℓ₂) ∈ C) (hΓ : (A, ℓ₁) ∈ Γ)
    (d₂ : GBIDeriv ⟨C, M₂.map (A, ·) + Γ, Δ⟩) : Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) := by
  induction M₂ using Multiset.induction_on generalizing C Γ with
  | empty => exact ⟨d₂.castSeq rfl (by simp) rfl⟩
  | cons ℓ₂ M₂' ih =>
    obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem (hle ℓ₂ (Multiset.mem_cons_self _ _))
    have d' : GBIDeriv ⟨(ℓ₁, ℓ₂) ::ₘ C', (A, ℓ₁) ::ₘ (M₂'.map (A, ·) + Γ), Δ⟩ :=
      .kL (d₂.castSeq rfl (by simp [Multiset.map_cons, Multiset.cons_add]) rfl)
    obtain ⟨d''⟩ := GBIDeriv.admit_ant_dup (Multiset.mem_add.mpr (Or.inr hΓ)) d'
    exact ih (fun x hx ↦ hle x (Multiset.mem_cons_of_mem hx)) hΓ d''

/-- Multicut when the right derivation ends in an identity axiom on the cut formula. -/
theorem multicut_id_right {A : BIFormula P} {M₁ : Multiset (BILabel L)}
    {C : Multiset (BILabel L × BILabel L)} {Γ Δ : Multiset (BIFormula P × BILabel L)}
    {ℓ₂ : BILabel L} (hle : ∀ ℓ₁ ∈ M₁, (ℓ₁, ℓ₂) ∈ C) (hΔ : (A, ℓ₂) ∈ Δ)
    (d₁ : GBIDeriv ⟨C, Γ, M₁.map (A, ·) + Δ⟩) : Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) := by
  induction M₁ using Multiset.induction_on generalizing C Δ with
  | empty => exact ⟨d₁.castSeq rfl rfl (by simp)⟩
  | cons ℓ₁ M₁' ih =>
    obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem (hle ℓ₁ (Multiset.mem_cons_self _ _))
    have d' : GBIDeriv ⟨(ℓ₁, ℓ₂) ::ₘ C', Γ, (A, ℓ₂) ::ₘ (M₁'.map (A, ·) + Δ)⟩ :=
      .kR (d₁.castSeq rfl rfl (by simp [Multiset.map_cons, Multiset.cons_add]))
    obtain ⟨d''⟩ := GBIDeriv.admit_suc_dup (Multiset.mem_add.mpr (Or.inr hΔ)) d'
    exact ih (fun x hx ↦ hle x (Multiset.mem_cons_of_mem hx)) hΔ d''

private lemma admit_compat₁ {op : BIOp} {C : Multiset (BILabel L × BILabel L)}
    {Γ Δ : Multiset (BIFormula P × BILabel L)} {ℓ₀ ℓ₁ ℓ₂ ℓ : BILabel L}
    (hle : (ℓ₀, ℓ₁) ∈ C) (happ : (BILabel.opApp op ℓ₁ ℓ₂, ℓ) ∈ C)
    (d : GBIDeriv ⟨(.opApp op ℓ₀ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩) : Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) := by
  have ⟨_, _⟩ := multiset_ac (α := BILabel L × BILabel L)
  obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem hle
  rcases Multiset.mem_cons.mp happ with heq | happ'
  · obtain ⟨hL, hR⟩ := Prod.mk.inj heq
    have dw : GBIDeriv ⟨(.opApp op (.opApp op ℓ₁ ℓ₂) ℓ₂, ℓ₁) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ₁) ::ₘ
        (.opApp op ℓ₁ ℓ₂, ℓ₁) ::ₘ C', Γ, Δ⟩ :=
      (d.wkL (C₁ := {(ℓ₀, ℓ₁)}) (Γ₁ := 0)).castSeq
        (by rw [← hL, ← hR]; simp only [← Multiset.singleton_add]; ac_rfl) (by simp) rfl
    have dc : GBIDeriv ⟨(.opApp op ℓ₁ ℓ₂, ℓ₁) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ₁) ::ₘ C', Γ, Δ⟩ :=
      .compat₁ op dw
    obtain ⟨d'⟩ := GBIDeriv.admit_cons_dup (Multiset.mem_cons_self _ _) dc
    exact ⟨d'.castSeq (by rw [← hL, ← hR]) rfl rfl⟩
  · obtain ⟨C'', rfl⟩ := Multiset.exists_cons_of_mem happ'
    exact ⟨GBIDerivGen.compat₁ op (d.castSeq (by simp only [← Multiset.singleton_add]) rfl rfl)⟩

/-- Multicut when the left derivation ends in `aBotR` on the cut label. -/
theorem multicut_bot_right [Infinite L] {A : BIFormula P} {M₂ : Multiset (BILabel L)}
    {C : Multiset (BILabel L × BILabel L)} {Γ Δ : Multiset (BIFormula P × BILabel L)}
    {ℓ₁ : BILabel L} (hle : ∀ ℓ₂ ∈ M₂, (ℓ₁, ℓ₂) ∈ C) (hb : (.bot, ℓ₁) ∈ C)
    (d₂ : GBIDeriv ⟨C, M₂.map (A, ·) + Γ, Δ⟩) : Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) := by
  have ⟨_, _⟩ := multiset_ac (α := BILabel L × BILabel L)
  have d₂w : GBIDeriv ⟨M₂.map (.bot, ·) + C, M₂.map (A, ·) + Γ, Δ⟩ :=
    (d₂.wkL (C₁ := M₂.map (.bot, ·)) (Γ₁ := 0)).castSeq (by ac_rfl) (by simp) rfl
  obtain ⟨d'⟩ := GBIDeriv.elim_bot (C_bot := 0) (C := M₂.map (.bot, ·) + C)
    (Γ_bot := M₂.map (A, ·)) (Γ := Γ) (d₂w.castSeq (by simp) rfl rfl)
    (fun _ hc ↦ absurd hc (Multiset.notMem_zero _))
    (fun f hf ↦ by
      obtain ⟨ℓ₂, hℓ₂, rfl⟩ := Multiset.mem_map.mp hf
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨ℓ₂, hℓ₂, rfl⟩)))
  exact GBIDeriv.admit_trans_right_map hb M₂ hle d'

/-- Principal cut reduction for multiplicative and additive implication (`impR` vs `impL`). -/
theorem multicut_imp [Infinite L] {op : BIOp} {B D : BIFormula P}
    {C : Multiset (BILabel L × BILabel L)} {Γ Δ : Multiset (BIFormula P × BILabel L)}
    {ℓ₁ ℓ₂ ℓ₁' ℓ₂' : BILabel L} {l₁ l₂ : L}
    (hle : (ℓ₁, ℓ₂) ∈ C) (happ : (BILabel.opApp op ℓ₂ ℓ₁', ℓ₂') ∈ C)
    (hne : l₁ ≠ l₂)
    (hl₁ : l₁ ∉ (⟨C, Γ, (.opImp op B D, ℓ₁) ::ₘ Δ⟩ : GBISeq P L).letters)
    (hl₂ : l₂ ∉ (⟨C, Γ, (.opImp op B D, ℓ₁) ::ₘ Δ⟩ : GBISeq P L).letters)
    (d₁₀ : GBIDeriv ⟨(.opApp op ℓ₁ (.letter l₁), .letter l₂) ::ₘ C,
      (B, .letter l₁) ::ₘ Γ, (D, .letter l₂) ::ₘ Δ⟩)
    (d₂₁ : GBIDeriv ⟨C, Γ, (B, ℓ₁') ::ₘ Δ⟩) (d₂₂ : GBIDeriv ⟨C, (D, ℓ₂') ::ₘ Γ, Δ⟩)
    (cutB : ∀ {C' : Multiset (BILabel L × BILabel L)}
        {Γ' Δ' : Multiset (BIFormula P × BILabel L)} {ℓa ℓb : BILabel L}, (ℓa, ℓb) ∈ C' →
      GBIDeriv ⟨C', Γ', (B, ℓa) ::ₘ Δ'⟩ → GBIDeriv ⟨C', (B, ℓb) ::ₘ Γ', Δ'⟩ →
      Nonempty (GBIDeriv ⟨C', Γ', Δ'⟩))
    (cutD : ∀ {C' : Multiset (BILabel L × BILabel L)}
        {Γ' Δ' : Multiset (BIFormula P × BILabel L)} {ℓa ℓb : BILabel L}, (ℓa, ℓb) ∈ C' →
      GBIDeriv ⟨C', Γ', (D, ℓa) ::ₘ Δ'⟩ → GBIDeriv ⟨C', (D, ℓb) ::ₘ Γ', Δ'⟩ →
      Nonempty (GBIDeriv ⟨C', Γ', Δ'⟩)) : Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) := by
  have ⟨_, _⟩ := multiset_ac (α := BILabel L × BILabel L)
  have ⟨_, _⟩ := multiset_ac (α := BIFormula P × BILabel L)
  obtain ⟨d₁₀s, _⟩ := rename_impR_terms hne hl₁ hl₂ d₁₀ ℓ₁' ℓ₂'
  let c0 : BILabel L × BILabel L := (.opApp op ℓ₁ ℓ₁', ℓ₂')
  have d₁₀' : GBIDeriv ⟨(ℓ₁', ℓ₁') ::ₘ c0 ::ₘ C, (B, ℓ₁') ::ₘ Γ, (D, ℓ₂') ::ₘ Δ⟩ :=
    (d₁₀s.wkL (C₁ := {(ℓ₁', ℓ₁')}) (Γ₁ := 0)).castSeq
      (by simp only [c0, ← Multiset.singleton_add]; ac_rfl) (Multiset.add_zero _) rfl
  have d₂₁' : GBIDeriv ⟨(ℓ₁', ℓ₁') ::ₘ c0 ::ₘ C, Γ, (B, ℓ₁') ::ₘ (D, ℓ₂') ::ₘ Δ⟩ :=
    ((d₂₁.wkL (C₁ := (ℓ₁', ℓ₁') ::ₘ {c0}) (Γ₁ := 0)).wkR (Δ₁ := {(D, ℓ₂')})).castSeq
      (by simp only [← Multiset.singleton_add]; ac_rfl) (Multiset.add_zero _)
      (by simp only [← Multiset.singleton_add]; ac_rfl)
  obtain ⟨dB⟩ := cutB (Multiset.mem_cons_self _ _) d₂₁' d₁₀'
  have dBr : GBIDeriv ⟨c0 ::ₘ C, Γ, (D, ℓ₂') ::ₘ Δ⟩ := .refl ℓ₁' dB
  have dB' : GBIDeriv ⟨(ℓ₂', ℓ₂') ::ₘ c0 ::ₘ C, Γ, (D, ℓ₂') ::ₘ Δ⟩ :=
    (dBr.wkL (C₁ := {(ℓ₂', ℓ₂')}) (Γ₁ := 0)).castSeq
      (by simp only [← Multiset.singleton_add]; ac_rfl) (Multiset.add_zero _) rfl
  have d₂₂' : GBIDeriv ⟨(ℓ₂', ℓ₂') ::ₘ c0 ::ₘ C, (D, ℓ₂') ::ₘ Γ, Δ⟩ :=
    (d₂₂.wkL (C₁ := (ℓ₂', ℓ₂') ::ₘ {c0}) (Γ₁ := 0)).castSeq
      (by simp only [← Multiset.singleton_add]; ac_rfl) (Multiset.add_zero _) rfl
  obtain ⟨dD⟩ := cutD (Multiset.mem_cons_self _ _) dB' d₂₂'
  have dD' : GBIDeriv ⟨c0 ::ₘ C, Γ, Δ⟩ := .refl ℓ₂' dD
  exact admit_compat₁ hle happ dD'

/-- Principal cut reduction for multiplicative and additive conjunction (`mAndR`/`aAndR` vs
`andL`). -/
theorem multicut_and [Infinite L] {op : BIOp} {B D : BIFormula P}
    {C : Multiset (BILabel L × BILabel L)} {Γ Δ : Multiset (BIFormula P × BILabel L)}
    {ℓ₁ ℓ₂ ℓ₁' ℓ₂' : BILabel L} {l₁ l₂ : L}
    (hle : (ℓ₁, ℓ₂) ∈ C) (happ : (BILabel.opApp op ℓ₁' ℓ₂', ℓ₁) ∈ C)
    (d₁₁ : GBIDeriv ⟨C, Γ, (B, ℓ₁') ::ₘ Δ⟩) (d₁₂ : GBIDeriv ⟨C, Γ, (D, ℓ₂') ::ₘ Δ⟩)
    (hne : l₁ ≠ l₂)
    (hl₁ : l₁ ∉ (⟨C, (.opAnd op B D, ℓ₂) ::ₘ Γ, Δ⟩ : GBISeq P L).letters)
    (hl₂ : l₂ ∉ (⟨C, (.opAnd op B D, ℓ₂) ::ₘ Γ, Δ⟩ : GBISeq P L).letters)
    (d₂₀ : GBIDeriv ⟨(.opApp op (.letter l₁) (.letter l₂), ℓ₂) ::ₘ C,
      (B, .letter l₁) ::ₘ (D, .letter l₂) ::ₘ Γ, Δ⟩)
    (cutB : ∀ {C' : Multiset (BILabel L × BILabel L)}
        {Γ' Δ' : Multiset (BIFormula P × BILabel L)} {ℓa ℓb : BILabel L}, (ℓa, ℓb) ∈ C' →
      GBIDeriv ⟨C', Γ', (B, ℓa) ::ₘ Δ'⟩ → GBIDeriv ⟨C', (B, ℓb) ::ₘ Γ', Δ'⟩ →
      Nonempty (GBIDeriv ⟨C', Γ', Δ'⟩))
    (cutD : ∀ {C' : Multiset (BILabel L × BILabel L)}
        {Γ' Δ' : Multiset (BIFormula P × BILabel L)} {ℓa ℓb : BILabel L}, (ℓa, ℓb) ∈ C' →
      GBIDeriv ⟨C', Γ', (D, ℓa) ::ₘ Δ'⟩ → GBIDeriv ⟨C', (D, ℓb) ::ₘ Γ', Δ'⟩ →
      Nonempty (GBIDeriv ⟨C', Γ', Δ'⟩)) : Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) := by
  have ⟨_, _⟩ := multiset_ac (α := BILabel L × BILabel L)
  have ⟨_, _⟩ := multiset_ac (α := BIFormula P × BILabel L)
  obtain ⟨d₂₀s, _⟩ := rename_andL_terms hne hl₁ hl₂ d₂₀ ℓ₁' ℓ₂'
  let c0 : BILabel L × BILabel L := (.opApp op ℓ₁' ℓ₂', ℓ₂)
  have d₂₀' : GBIDeriv ⟨(ℓ₁', ℓ₁') ::ₘ c0 ::ₘ C, (B, ℓ₁') ::ₘ (D, ℓ₂') ::ₘ Γ, Δ⟩ :=
    (d₂₀s.wkL (C₁ := {(ℓ₁', ℓ₁')}) (Γ₁ := 0)).castSeq
      (by simp only [c0, ← Multiset.singleton_add]; ac_rfl) (Multiset.add_zero _) rfl
  have d₁₁' : GBIDeriv ⟨(ℓ₁', ℓ₁') ::ₘ c0 ::ₘ C, (D, ℓ₂') ::ₘ Γ, (B, ℓ₁') ::ₘ Δ⟩ :=
    (d₁₁.wkL (C₁ := (ℓ₁', ℓ₁') ::ₘ {c0}) (Γ₁ := {(D, ℓ₂')})).castSeq
      (by simp only [← Multiset.singleton_add]; ac_rfl)
      (by simp only [← Multiset.singleton_add]; ac_rfl) rfl
  obtain ⟨dB⟩ := cutB (Multiset.mem_cons_self _ _) d₁₁' d₂₀'
  have dBr : GBIDeriv ⟨c0 ::ₘ C, (D, ℓ₂') ::ₘ Γ, Δ⟩ := .refl ℓ₁' dB
  have dB' : GBIDeriv ⟨(ℓ₂', ℓ₂') ::ₘ c0 ::ₘ C, (D, ℓ₂') ::ₘ Γ, Δ⟩ :=
    (dBr.wkL (C₁ := {(ℓ₂', ℓ₂')}) (Γ₁ := 0)).castSeq
      (by simp only [← Multiset.singleton_add]; ac_rfl) (Multiset.add_zero _) rfl
  have d₁₂' : GBIDeriv ⟨(ℓ₂', ℓ₂') ::ₘ c0 ::ₘ C, Γ, (D, ℓ₂') ::ₘ Δ⟩ :=
    (d₁₂.wkL (C₁ := (ℓ₂', ℓ₂') ::ₘ {c0}) (Γ₁ := 0)).castSeq
      (by simp only [← Multiset.singleton_add]; ac_rfl) (Multiset.add_zero _) rfl
  obtain ⟨dD⟩ := cutD (Multiset.mem_cons_self _ _) d₁₂' dB'
  have dD' : GBIDeriv ⟨c0 ::ₘ C, Γ, Δ⟩ := .refl ℓ₂' dD
  exact GBIDeriv.admit_trans happ hle dD'

/-- Case-inversion on the right derivation `d₂` during monotone multicut admissibility: commutes
all non-principal rules on `d₂` above `d₁` and exposes the principal right-rule premises. -/
theorem multicut_right [Infinite L] {A : BIFormula P} {h₁ h₂ : ℕ}
    {C : Multiset (BILabel L × BILabel L)} {Γ Δ : Multiset (BIFormula P × BILabel L)}
    {M₁ M₂ : Multiset (BILabel L)}
    (hle : ∀ ℓ₁ ∈ M₁, ∀ ℓ₂ ∈ M₂, (ℓ₁, ℓ₂) ∈ C)
    (d₁ : GBIDeriv ⟨C, Γ, M₁.map (A, ·) + Δ⟩) (hd₁ : d₁.height = h₁)
    (d₂ : GBIDeriv ⟨C, M₂.map (A, ·) + Γ, Δ⟩) (hd₂ : d₂.height = h₂)
    (stepH : ∀ {C' : Multiset (BILabel L × BILabel L)}
        {Γ' Δ' : Multiset (BIFormula P × BILabel L)} {M₁' M₂' : Multiset (BILabel L)},
        (∀ ℓ₁ ∈ M₁', ∀ ℓ₂ ∈ M₂', (ℓ₁, ℓ₂) ∈ C') →
        ∀ (x₁ : GBIDeriv ⟨C', Γ', M₁'.map (A, ·) + Δ'⟩)
          (x₂ : GBIDeriv ⟨C', M₂'.map (A, ·) + Γ', Δ'⟩),
          x₁.height + x₂.height < h₁ + h₂ → Nonempty (GBIDeriv ⟨C', Γ', Δ'⟩))
    (haBot : A ≠ .aBot)
    (hmTop : ∀ {ℓ₂ : BILabel L}, (∀ ℓ₁ ∈ M₁, (ℓ₁, ℓ₂) ∈ C) → A = .mTop →
      Nonempty (GBIDeriv ⟨(.mUnit, ℓ₂) ::ₘ C, Γ, Δ⟩) → Nonempty (GBIDeriv ⟨C, Γ, Δ⟩))
    (haTop : ∀ {ℓ₂ : BILabel L}, (∀ ℓ₁ ∈ M₁, (ℓ₁, ℓ₂) ∈ C) → A = .aTop →
      Nonempty (GBIDeriv ⟨(.aUnit, ℓ₂) ::ₘ C, Γ, Δ⟩) → Nonempty (GBIDeriv ⟨C, Γ, Δ⟩))
    (hPP : ∀ {ℓ₂ : BILabel L}, (∀ ℓ₁ ∈ M₁, (ℓ₁, ℓ₂) ∈ C) →
      ((∃ (op : BIOp) (ℓ₁' ℓ₂' : BILabel L) (B D : BIFormula P),
          A = .opImp op B D ∧ (.opApp op ℓ₂ ℓ₁', ℓ₂') ∈ C ∧
          Nonempty (GBIDeriv ⟨C, Γ, (B, ℓ₁') ::ₘ Δ⟩) ∧
          Nonempty (GBIDeriv ⟨C, (D, ℓ₂') ::ₘ Γ, Δ⟩)) ∨
       (∃ (op : BIOp) (B D : BIFormula P) (l₁ l₂ : L),
          A = .opAnd op B D ∧ l₁ ≠ l₂ ∧
          l₁ ∉ (⟨C, (.opAnd op B D, ℓ₂) ::ₘ Γ, Δ⟩ : GBISeq P L).letters ∧
          l₂ ∉ (⟨C, (.opAnd op B D, ℓ₂) ::ₘ Γ, Δ⟩ : GBISeq P L).letters ∧
          Nonempty (GBIDeriv ⟨(.opApp op (.letter l₁) (.letter l₂), ℓ₂) ::ₘ C,
            (B, .letter l₁) ::ₘ (D, .letter l₂) ::ₘ Γ, Δ⟩)) ∨
       (∃ (B D : BIFormula P), A = .aOr B D ∧
          Nonempty (GBIDeriv ⟨C, (B, ℓ₂) ::ₘ Γ, Δ⟩) ∧
          Nonempty (GBIDeriv ⟨C, (D, ℓ₂) ::ₘ Γ, Δ⟩))) →
      Nonempty (GBIDeriv ⟨C, Γ, Δ⟩)) :
    Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) := by
  have ⟨_, _⟩ := multiset_ac (α := BILabel L × BILabel L)
  have ⟨_, _⟩ := multiset_ac (α := BIFormula P × BILabel L)
  have hle_cons : ∀ (c₀ : BILabel L × BILabel L),
      ∀ ℓ₁ ∈ M₁, ∀ ℓ₂ ∈ M₂, (ℓ₁, ℓ₂) ∈ c₀ ::ₘ C :=
    fun c₀ ℓ₁ h1 ℓ₂ h2 ↦ Multiset.mem_cons_of_mem (hle ℓ₁ h1 ℓ₂ h2)
  have hle_add : ∀ (C_add : Multiset (BILabel L × BILabel L)),
      ∀ ℓ₁ ∈ M₁, ∀ ℓ₂ ∈ M₂, (ℓ₁, ℓ₂) ∈ C_add + C :=
    fun C_add ℓ₁ h1 ℓ₂ h2 ↦ Multiset.mem_add.mpr (Or.inr (hle ℓ₁ h1 ℓ₂ h2))
  have perm_d2_cons : ∀ {C_add : Multiset (BILabel L × BILabel L)}
      (d₂₀ : GBIDeriv ⟨C_add + C, M₂.map (A, ·) + Γ, Δ⟩), d₂₀.height < h₂ →
      (GBIDeriv ⟨C_add + C, Γ, Δ⟩ → GBIDeriv ⟨C, Γ, Δ⟩) →
      Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) := by
    intro C_add d₂₀ hlt mk
    obtain ⟨d₁w, h₁w⟩ := GBIDeriv.wk_height d₁ (C₁ := C_add) (Γ₁ := 0) (Δ₁ := 0)
    obtain ⟨d'⟩ := stepH (C' := C_add + C) (Γ' := Γ) (Δ' := Δ) (M₁' := M₁) (M₂' := M₂)
      (hle_add C_add)
      (d₁w.castSeq (by ac_rfl) (Multiset.add_zero _) (Multiset.add_zero _)) d₂₀
      (by rw [GBIDerivGen.height_castSeq]; omega)
    exact ⟨mk d'⟩
  generalize hS₂ : (⟨C, M₂.map (A, ·) + Γ, Δ⟩ : GBISeq P L) = S₂ at d₂ hd₂
  cases d₂ with
  | aBotR => cases hS₂; exact ⟨.aBotR⟩
  | @id C' Γ' Δ' ℓ B =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂
    rcases multiset_mem_map_split (A, ·) hΓ with ⟨ℓ₂, M₂', rfl, heq, _⟩ | ⟨Γ'', rfl, _⟩
    · obtain ⟨hAB, hℓ⟩ := Prod.mk.inj heq
      exact multicut_id_right (fun ℓ₁ h1 ↦ hle ℓ₁ h1 ℓ₂ (Multiset.mem_cons_self _ _))
        (by rw [hΔ, ← hAB, ← hℓ]; exact Multiset.mem_cons_self _ _) d₁
    · exact ⟨(GBIDerivGen.id (C := C) (Γ := Γ'') (Δ := Δ')).castSeq rfl rfl hΔ.symm⟩
  | mTopR => cases hS₂; exact ⟨.mTopR⟩
  | aTopR => cases hS₂; exact ⟨.aTopR⟩
  | @aBotL C' Γ' Δ' ℓ d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hC hΔ
    rcases multiset_mem_map_split (A, ·) hΓ with ⟨_, _, _, heq, _⟩ | ⟨Γ'', rfl, rfl⟩
    · exact absurd (Prod.mk.inj heq).1 haBot
    · obtain ⟨d₁w, h₁w⟩ := GBIDeriv.wk_height d₁ (C₁ := {(.bot, ℓ)}) (Γ₁ := 0) (Δ₁ := 0)
      obtain ⟨d₂₀w, h₂₀w⟩ := GBIDeriv.wk_height d₂₀ (C₁ := 0) (Γ₁ := {(.aBot, ℓ)}) (Δ₁ := 0)
      obtain ⟨d'⟩ := stepH (C' := (.bot, ℓ) ::ₘ C) (Γ' := (.aBot, ℓ) ::ₘ Γ'') (Δ' := Δ)
        (M₁' := M₁) (M₂' := M₂) (hle_cons (.bot, ℓ))
        (d₁w.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl)
          (Multiset.add_zero _) (Multiset.add_zero _))
        (d₂₀w.castSeq (Multiset.add_zero _)
          (by simp only [← Multiset.singleton_add]; ac_rfl) (Multiset.add_zero _))
        (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
            simp at hd₂; omega)
      exact GBIDeriv.admit_ant_dup (Multiset.mem_cons_self _ _) (.aBotL d')
  | @mTopL C' Γ' Δ' ℓ d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hC hΔ
    rcases multiset_mem_map_split (A, ·) hΓ with ⟨ℓ₂, M₂', rfl, heq, rfl⟩ | ⟨Γ'', rfl, rfl⟩
    · obtain ⟨hA, hℓ⟩ := Prod.mk.inj heq
      obtain ⟨d₁w, h₁w⟩ := GBIDeriv.wk_height d₁ (C₁ := {(.mUnit, ℓ)}) (Γ₁ := 0) (Δ₁ := 0)
      obtain ⟨d'⟩ := stepH (C' := (.mUnit, ℓ) ::ₘ C) (Γ' := Γ) (Δ' := Δ)
        (M₁' := M₁) (M₂' := M₂')
        (fun a ha b hb ↦ Multiset.mem_cons_of_mem (hle a ha b (Multiset.mem_cons_of_mem hb)))
        (d₁w.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl)
          (Multiset.add_zero _) (Multiset.add_zero _))
        d₂₀ (by rw [GBIDerivGen.height_castSeq]; simp at hd₂; omega)
      exact hmTop (fun a ha ↦ by rw [← hℓ]; exact hle a ha ℓ₂ (Multiset.mem_cons_self _ _)) hA ⟨d'⟩
    · obtain ⟨d₁w, h₁w⟩ := GBIDeriv.wk_height d₁ (C₁ := {(.mUnit, ℓ)}) (Γ₁ := 0) (Δ₁ := 0)
      obtain ⟨d₂₀w, h₂₀w⟩ := GBIDeriv.wk_height d₂₀ (C₁ := 0) (Γ₁ := {(.mTop, ℓ)}) (Δ₁ := 0)
      obtain ⟨d'⟩ := stepH (C' := (.mUnit, ℓ) ::ₘ C) (Γ' := (.mTop, ℓ) ::ₘ Γ'') (Δ' := Δ)
        (M₁' := M₁) (M₂' := M₂) (hle_cons (.mUnit, ℓ))
        (d₁w.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl)
          (Multiset.add_zero _) (Multiset.add_zero _))
        (d₂₀w.castSeq (Multiset.add_zero _)
          (by simp only [← Multiset.singleton_add]; ac_rfl) (Multiset.add_zero _))
        (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
            simp at hd₂; omega)
      exact GBIDeriv.admit_ant_dup (Multiset.mem_cons_self _ _) (.mTopL d')
  | @aTopL C' Γ' Δ' ℓ d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hC hΔ
    rcases multiset_mem_map_split (A, ·) hΓ with ⟨ℓ₂, M₂', rfl, heq, rfl⟩ | ⟨Γ'', rfl, rfl⟩
    · obtain ⟨hA, hℓ⟩ := Prod.mk.inj heq
      obtain ⟨d₁w, h₁w⟩ := GBIDeriv.wk_height d₁ (C₁ := {(.aUnit, ℓ)}) (Γ₁ := 0) (Δ₁ := 0)
      obtain ⟨d'⟩ := stepH (C' := (.aUnit, ℓ) ::ₘ C) (Γ' := Γ) (Δ' := Δ)
        (M₁' := M₁) (M₂' := M₂')
        (fun a ha b hb ↦ Multiset.mem_cons_of_mem (hle a ha b (Multiset.mem_cons_of_mem hb)))
        (d₁w.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl)
          (Multiset.add_zero _) (Multiset.add_zero _))
        d₂₀ (by rw [GBIDerivGen.height_castSeq]; simp at hd₂; omega)
      exact haTop (fun a ha ↦ by rw [← hℓ]; exact hle a ha ℓ₂ (Multiset.mem_cons_self _ _)) hA ⟨d'⟩
    · obtain ⟨d₁w, h₁w⟩ := GBIDeriv.wk_height d₁ (C₁ := {(.aUnit, ℓ)}) (Γ₁ := 0) (Δ₁ := 0)
      obtain ⟨d₂₀w, h₂₀w⟩ := GBIDeriv.wk_height d₂₀ (C₁ := 0) (Γ₁ := {(.aTop, ℓ)}) (Δ₁ := 0)
      obtain ⟨d'⟩ := stepH (C' := (.aUnit, ℓ) ::ₘ C) (Γ' := (.aTop, ℓ) ::ₘ Γ'') (Δ' := Δ)
        (M₁' := M₁) (M₂' := M₂) (hle_cons (.aUnit, ℓ))
        (d₁w.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl)
          (Multiset.add_zero _) (Multiset.add_zero _))
        (d₂₀w.castSeq (Multiset.add_zero _)
          (by simp only [← Multiset.singleton_add]; ac_rfl) (Multiset.add_zero _))
        (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
            simp at hd₂; omega)
      exact GBIDeriv.admit_ant_dup (Multiset.mem_cons_self _ _) (.aTopL d')
  | @impL op C' Γ' Δ' ℓ ℓ₁' ℓ₂' B D d₂₁ d₂₂ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hΔ
    rcases multiset_mem_map_split (A, ·) hΓ with ⟨ℓ₂, M₂', rfl, heq, rfl⟩ | ⟨Γ'', rfl, rfl⟩
    · obtain ⟨hA, hℓ⟩ := Prod.mk.inj heq
      obtain ⟨d₁w₁, h₁w₁⟩ := GBIDeriv.wk_height d₁ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(B, ℓ₁')})
      obtain ⟨d₂₁'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := (B, ℓ₁') ::ₘ Δ)
        (M₁' := M₁) (M₂' := ℓ₂ ::ₘ M₂') hle
        (d₁w₁.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
          (by simp only [← Multiset.singleton_add]; ac_rfl))
        (d₂₁.castSeq hC.symm (by simp only [Multiset.map_cons, Multiset.cons_add, hA, hℓ]) rfl)
        (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
            simp at hd₂; omega)
      obtain ⟨d₁w₂, h₁w₂⟩ := GBIDeriv.wk_height d₁ (C₁ := 0) (Γ₁ := {(D, ℓ₂')}) (Δ₁ := 0)
      obtain ⟨d₂₂'⟩ := stepH (C' := C) (Γ' := (D, ℓ₂') ::ₘ Γ) (Δ' := Δ)
        (M₁' := M₁) (M₂' := ℓ₂ ::ₘ M₂') hle
        (d₁w₂.castSeq (Multiset.add_zero _)
          (by simp only [← Multiset.singleton_add]; ac_rfl) (Multiset.add_zero _))
        (d₂₂.castSeq hC.symm (by
            simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons, hA, hℓ]
            exact Multiset.cons_swap _ _ _) rfl)
        (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
            simp at hd₂; omega)
      exact hPP (fun a ha ↦ by rw [← hℓ]; exact hle a ha ℓ₂ (Multiset.mem_cons_self _ _))
        (Or.inl ⟨op, ℓ₁', ℓ₂', B, D, hA, hC ▸ Multiset.mem_cons_self _ _, ⟨d₂₁'⟩, ⟨d₂₂'⟩⟩)
    · obtain ⟨d₁w₁, h₁w₁⟩ := GBIDeriv.wk_height d₁ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(B, ℓ₁')})
      obtain ⟨d₂₁'⟩ := stepH (C' := C) (Γ' := (.opImp op B D, ℓ) ::ₘ Γ'')
        (Δ' := (B, ℓ₁') ::ₘ Δ) (M₁' := M₁) (M₂' := M₂) hle
        (d₁w₁.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
          (by simp only [← Multiset.singleton_add]; ac_rfl))
        (d₂₁.castSeq hC.symm (Multiset.add_cons _ _ _).symm rfl)
        (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
            simp at hd₂; omega)
      obtain ⟨d₁w₂, h₁w₂⟩ := GBIDeriv.wk_height d₁ (C₁ := 0) (Γ₁ := {(D, ℓ₂')}) (Δ₁ := 0)
      obtain ⟨d₂₂'⟩ := stepH (C' := C) (Γ' := (D, ℓ₂') ::ₘ (.opImp op B D, ℓ) ::ₘ Γ'')
        (Δ' := Δ) (M₁' := M₁) (M₂' := M₂) hle
        (d₁w₂.castSeq (Multiset.add_zero _)
          (by simp only [← Multiset.singleton_add]; exact Multiset.add_comm _ _)
          (Multiset.add_zero _))
        (d₂₂.castSeq hC.symm (by simp only [← Multiset.singleton_add]; ac_rfl) rfl)
        (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
            simp at hd₂; omega)
      exact ⟨(GBIDerivGen.impL op (d₂₁'.castSeq hC rfl rfl)
        (d₂₂'.castSeq hC (Multiset.cons_swap _ _ _) rfl)).castSeq hC.symm rfl rfl⟩
  | @impR op C' Γ' Δ' ℓ B D l₁ l₂ hne hl₁ hl₂ d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hC
    let S₀ : GBISeq P L := ⟨C, Γ, (.opImp op B D, ℓ) ::ₘ Δ⟩
    obtain ⟨l₁', l₂', hne', hf₁', hf₂'⟩ := exists_fresh_two S₀.letters S₀.letters_finite
    obtain ⟨d₂₀s, h₂₀s⟩ := rename_impR_terms hne hl₁ hl₂ d₂₀ (.letter l₁') (.letter l₂')
    obtain ⟨d₂₀w, h₂₀w⟩ := GBIDeriv.wk_height d₂₀s
      (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(.opImp op B D, ℓ)})
    obtain ⟨d₁w, h₁w⟩ := GBIDeriv.wk_height d₁
      (C₁ := {(.opApp op ℓ (.letter l₁'), .letter l₂')})
      (Γ₁ := {(B, .letter l₁')}) (Δ₁ := {(D, .letter l₂')})
    obtain ⟨d'⟩ := stepH (C' := (.opApp op ℓ (.letter l₁'), .letter l₂') ::ₘ C)
      (Γ' := (B, .letter l₁') ::ₘ Γ) (Δ' := (D, .letter l₂') ::ₘ Δ)
      (M₁' := M₁) (M₂' := M₂) (hle_cons (.opApp op ℓ (.letter l₁'), .letter l₂'))
      (d₁w.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl)
        (by simp only [← Multiset.singleton_add]; ac_rfl)
        (by simp only [← Multiset.singleton_add]; ac_rfl))
      (d₂₀w.castSeq (Multiset.add_zero _)
        (by rw [← hΓ]; simp only [Multiset.add_zero, ← Multiset.singleton_add]; ac_rfl)
        (by rw [hΔ]; simp only [← Multiset.singleton_add]; ac_rfl))
      (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
          simp at hd₂; omega)
    exact GBIDeriv.admit_suc_dup (hΔ ▸ Multiset.mem_cons_self _ _) (.impR op hne' hf₁' hf₂' d')
  | @andL op C' Γ' Δ' ℓ B D l₁ l₂ hne hl₁ hl₂ d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hC hΔ
    rcases multiset_mem_map_split (A, ·) hΓ with ⟨ℓ₂, M₂', rfl, heq, rfl⟩ | ⟨Γ'', rfl, rfl⟩
    · obtain ⟨hA, hℓ⟩ := Prod.mk.inj heq
      let S₀ : GBISeq P L := ⟨C, (.opAnd op B D, ℓ) ::ₘ Γ, Δ⟩
      obtain ⟨l₁', l₂', hne', hf₁', hf₂'⟩ := exists_fresh_two S₀.letters S₀.letters_finite
      obtain ⟨d₂₀s, h₂₀s⟩ := rename_andL_terms hne hl₁ hl₂ d₂₀ (.letter l₁') (.letter l₂')
      obtain ⟨d₁w, h₁w⟩ := GBIDeriv.wk_height d₁
        (C₁ := {(.opApp op (.letter l₁') (.letter l₂'), ℓ)})
        (Γ₁ := {(B, .letter l₁'), (D, .letter l₂')}) (Δ₁ := 0)
      obtain ⟨d₂₀'⟩ := stepH
        (C' := (.opApp op (.letter l₁') (.letter l₂'), ℓ) ::ₘ C)
        (Γ' := (B, .letter l₁') ::ₘ (D, .letter l₂') ::ₘ Γ) (Δ' := Δ)
        (M₁' := M₁) (M₂' := M₂')
        (fun a ha b hb ↦ Multiset.mem_cons_of_mem
          (hle a ha b (Multiset.mem_cons_of_mem hb)))
        (d₁w.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl)
          (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
          (Multiset.add_zero _))
        (d₂₀s.castSeq rfl (by
            rw [Multiset.add_comm (M₂'.map (A, ·)) Γ, ← Multiset.cons_add,
              ← Multiset.cons_add, Multiset.add_comm]) rfl)
        (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
            simp at hd₂; omega)
      exact hPP (ℓ₂ := ℓ) (fun a ha ↦ hℓ ▸ hle a ha ℓ₂ (Multiset.mem_cons_self _ _))
        (Or.inr (Or.inl ⟨op, B, D, l₁', l₂', hA, hne', hf₁', hf₂', ⟨d₂₀'⟩⟩))
    · let S₀ : GBISeq P L := ⟨C, (.opAnd op B D, ℓ) ::ₘ Γ'', Δ⟩
      obtain ⟨l₁', l₂', hne', hf₁', hf₂'⟩ := exists_fresh_two S₀.letters S₀.letters_finite
      obtain ⟨d₂₀s, h₂₀s⟩ := rename_andL_terms hne hl₁ hl₂ d₂₀ (.letter l₁') (.letter l₂')
      obtain ⟨d₂₀w, h₂₀w⟩ := GBIDeriv.wk_height d₂₀s
        (C₁ := 0) (Γ₁ := {(.opAnd op B D, ℓ)}) (Δ₁ := 0)
      obtain ⟨d₁w, h₁w⟩ := GBIDeriv.wk_height d₁
        (C₁ := {(.opApp op (.letter l₁') (.letter l₂'), ℓ)})
        (Γ₁ := {(B, .letter l₁'), (D, .letter l₂')}) (Δ₁ := 0)
      obtain ⟨d'⟩ := stepH
        (C' := (.opApp op (.letter l₁') (.letter l₂'), ℓ) ::ₘ C)
        (Γ' := (B, .letter l₁') ::ₘ (D, .letter l₂') ::ₘ (.opAnd op B D, ℓ) ::ₘ Γ'')
        (Δ' := Δ) (M₁' := M₁) (M₂' := M₂)
        (hle_cons (.opApp op (.letter l₁') (.letter l₂'), ℓ))
        (d₁w.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl)
          (by rw [Multiset.add_comm]
              simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add])
          (Multiset.add_zero _))
        (d₂₀w.castSeq (Multiset.add_zero _)
          (by simp only [← Multiset.singleton_add]; ac_rfl) (Multiset.add_zero _))
        (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
            simp at hd₂; omega)
      have hfa₁ := not_mem_letters_of_sub (fun _ h ↦ h)
        (fun _ hf ↦ (Multiset.mem_cons.mp hf).elim (fun h ↦ h ▸ Multiset.mem_cons_self _ _) id)
        (fun _ h ↦ h) hf₁'
      have hfa₂ := not_mem_letters_of_sub (fun _ h ↦ h)
        (fun _ hf ↦ (Multiset.mem_cons.mp hf).elim (fun h ↦ h ▸ Multiset.mem_cons_self _ _) id)
        (fun _ h ↦ h) hf₂'
      exact GBIDeriv.admit_ant_dup (Multiset.mem_cons_self _ _) (.andL op hne' hfa₁ hfa₂ d')
  | @aAndR C' Γ' Δ' ℓ ℓ₁' ℓ₂' B D d₂₁ d₂₂ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂
    obtain ⟨d₁w₁, h₁w₁⟩ := GBIDeriv.wk_height d₁ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(B, ℓ₁')})
    obtain ⟨d₂₁w, h₂₁w⟩ := GBIDeriv.wk_height d₂₁ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(.aAnd B D, ℓ)})
    obtain ⟨d₁'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := (B, ℓ₁') ::ₘ Δ)
      (M₁' := M₁) (M₂' := M₂) hle
      (d₁w₁.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
        (by simp only [← Multiset.singleton_add]; ac_rfl))
      (d₂₁w.castSeq (by rw [hC, Multiset.add_zero]) (by rw [hΓ, Multiset.add_zero])
        (by rw [hΔ]; simp only [← Multiset.singleton_add]; ac_rfl))
      (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
          simp at hd₂; omega)
    obtain ⟨d₁w₂, h₁w₂⟩ := GBIDeriv.wk_height d₁ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(D, ℓ₂')})
    obtain ⟨d₂₂w, h₂₂w⟩ := GBIDeriv.wk_height d₂₂ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(.aAnd B D, ℓ)})
    obtain ⟨d₂'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := (D, ℓ₂') ::ₘ Δ)
      (M₁' := M₁) (M₂' := M₂) hle
      (d₁w₂.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
        (by simp only [← Multiset.singleton_add]; ac_rfl))
      (d₂₂w.castSeq (by rw [hC, Multiset.add_zero]) (by rw [hΓ, Multiset.add_zero])
        (by rw [hΔ]; simp only [← Multiset.singleton_add]; ac_rfl))
      (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
          simp at hd₂; omega)
    exact GBIDeriv.admit_suc_dup (hΔ ▸ Multiset.mem_cons_self _ _)
      ((GBIDerivGen.aAndR (d₁'.castSeq hC rfl rfl) (d₂'.castSeq hC rfl rfl)).castSeq
        hC.symm rfl rfl)
  | @mAndR C' Γ' Δ' ℓ ℓ₁' ℓ₂' B D d₂₁ d₂₂ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂
    obtain ⟨d₁w₁, h₁w₁⟩ := GBIDeriv.wk_height d₁ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(B, ℓ₁')})
    obtain ⟨d₁'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := (B, ℓ₁') ::ₘ Δ)
      (M₁' := M₁) (M₂' := M₂) hle
      (d₁w₁.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
        (by simp only [← Multiset.singleton_add]; ac_rfl))
      (d₂₁.castSeq hC.symm hΓ.symm (by rw [hΔ]; exact Multiset.cons_swap _ _ _))
      (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
          simp at hd₂; omega)
    obtain ⟨d₁w₂, h₁w₂⟩ := GBIDeriv.wk_height d₁ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(D, ℓ₂')})
    obtain ⟨d₂'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := (D, ℓ₂') ::ₘ Δ)
      (M₁' := M₁) (M₂' := M₂) hle
      (d₁w₂.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
        (by simp only [← Multiset.singleton_add]; ac_rfl))
      (d₂₂.castSeq hC.symm hΓ.symm (by rw [hΔ]; exact Multiset.cons_swap _ _ _))
      (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
          simp at hd₂; omega)
    exact ⟨(GBIDerivGen.mAndR
      (d₁'.castSeq hC rfl (by rw [hΔ]; exact Multiset.cons_swap _ _ _))
      (d₂'.castSeq hC rfl (by rw [hΔ]; exact Multiset.cons_swap _ _ _))).castSeq
        hC.symm rfl hΔ.symm⟩
  | @aOrL C' Γ' Δ' ℓ B D d₂₁ d₂₂ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hC hΔ
    rcases multiset_mem_map_split (A, ·) hΓ with ⟨ℓ₂, M₂', rfl, heq, rfl⟩ | ⟨Γ'', rfl, rfl⟩
    · obtain ⟨hA, hℓ⟩ := Prod.mk.inj heq
      obtain ⟨d₁w₁, h₁w₁⟩ := GBIDeriv.wk_height d₁ (C₁ := 0) (Γ₁ := {(B, ℓ)}) (Δ₁ := 0)
      obtain ⟨d₂₁'⟩ := stepH (C' := C) (Γ' := (B, ℓ) ::ₘ Γ) (Δ' := Δ)
        (M₁' := M₁) (M₂' := M₂') (fun a ha b hb ↦ hle a ha b (Multiset.mem_cons_of_mem hb))
        (d₁w₁.castSeq (Multiset.add_zero _)
          (by simp only [← Multiset.singleton_add]; ac_rfl) (Multiset.add_zero _))
        (d₂₁.castSeq rfl (Multiset.add_cons _ _ _).symm rfl)
        (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
            simp at hd₂; omega)
      obtain ⟨d₁w₂, h₁w₂⟩ := GBIDeriv.wk_height d₁ (C₁ := 0) (Γ₁ := {(D, ℓ)}) (Δ₁ := 0)
      obtain ⟨d₂₂'⟩ := stepH (C' := C) (Γ' := (D, ℓ) ::ₘ Γ) (Δ' := Δ)
        (M₁' := M₁) (M₂' := M₂') (fun a ha b hb ↦ hle a ha b (Multiset.mem_cons_of_mem hb))
        (d₁w₂.castSeq (Multiset.add_zero _)
          (by simp only [← Multiset.singleton_add]; ac_rfl) (Multiset.add_zero _))
        (d₂₂.castSeq rfl (Multiset.add_cons _ _ _).symm rfl)
        (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
            simp at hd₂; omega)
      exact hPP (ℓ₂ := ℓ) (fun a ha ↦ hℓ ▸ hle a ha ℓ₂ (Multiset.mem_cons_self _ _))
        (Or.inr (Or.inr ⟨B, D, hA, ⟨d₂₁'⟩, ⟨d₂₂'⟩⟩))
    · obtain ⟨d₁w₁, h₁w₁⟩ := GBIDeriv.wk_height d₁ (C₁ := 0) (Γ₁ := {(B, ℓ)}) (Δ₁ := 0)
      obtain ⟨d₂₁w, h₂₁w⟩ := GBIDeriv.wk_height d₂₁ (C₁ := 0) (Γ₁ := {(.aOr B D, ℓ)}) (Δ₁ := 0)
      obtain ⟨d₁'⟩ := stepH (C' := C) (Γ' := (B, ℓ) ::ₘ (.aOr B D, ℓ) ::ₘ Γ'')
        (Δ' := Δ) (M₁' := M₁) (M₂' := M₂) hle
        (d₁w₁.castSeq (Multiset.add_zero _)
          (by rw [Multiset.add_comm]; simp only [Multiset.singleton_add]) (Multiset.add_zero _))
        (d₂₁w.castSeq (Multiset.add_zero _)
          (by simp only [← Multiset.singleton_add]; ac_rfl) (Multiset.add_zero _))
        (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
            simp at hd₂; omega)
      obtain ⟨d₁w₂, h₁w₂⟩ := GBIDeriv.wk_height d₁ (C₁ := 0) (Γ₁ := {(D, ℓ)}) (Δ₁ := 0)
      obtain ⟨d₂₂w, h₂₂w⟩ := GBIDeriv.wk_height d₂₂ (C₁ := 0) (Γ₁ := {(.aOr B D, ℓ)}) (Δ₁ := 0)
      obtain ⟨d₂'⟩ := stepH (C' := C) (Γ' := (D, ℓ) ::ₘ (.aOr B D, ℓ) ::ₘ Γ'')
        (Δ' := Δ) (M₁' := M₁) (M₂' := M₂) hle
        (d₁w₂.castSeq (Multiset.add_zero _)
          (by rw [Multiset.add_comm]; simp only [Multiset.singleton_add]) (Multiset.add_zero _))
        (d₂₂w.castSeq (Multiset.add_zero _)
          (by simp only [← Multiset.singleton_add]; ac_rfl) (Multiset.add_zero _))
        (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
            simp at hd₂; omega)
      exact GBIDeriv.admit_ant_dup (Multiset.mem_cons_self _ _) (.aOrL d₁' d₂')
  | @aOrR₁ C' Γ' Δ' ℓ B D d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hC
    obtain ⟨d₁w, h₁w⟩ := GBIDeriv.wk_height d₁ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(B, ℓ)})
    obtain ⟨d₂₀w, h₂₀w⟩ := GBIDeriv.wk_height d₂₀ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(.aOr B D, ℓ)})
    obtain ⟨d'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := (B, ℓ) ::ₘ Δ)
      (M₁' := M₁) (M₂' := M₂) hle
      (d₁w.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
        (by simp only [← Multiset.singleton_add]; ac_rfl))
      (d₂₀w.castSeq (Multiset.add_zero _) (by rw [hΓ, Multiset.add_zero])
        (by rw [hΔ]; simp only [← Multiset.singleton_add]; ac_rfl))
      (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
          simp at hd₂; omega)
    exact GBIDeriv.admit_suc_dup (hΔ ▸ Multiset.mem_cons_self _ _) (.aOrR₁ d')
  | @aOrR₂ C' Γ' Δ' ℓ B D d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hC
    obtain ⟨d₁w, h₁w⟩ := GBIDeriv.wk_height d₁ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(D, ℓ)})
    obtain ⟨d₂₀w, h₂₀w⟩ := GBIDeriv.wk_height d₂₀ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(.aOr B D, ℓ)})
    obtain ⟨d'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := (D, ℓ) ::ₘ Δ)
      (M₁' := M₁) (M₂' := M₂) hle
      (d₁w.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
        (by simp only [← Multiset.singleton_add]; ac_rfl))
      (d₂₀w.castSeq (Multiset.add_zero _) (by rw [hΓ, Multiset.add_zero])
        (by rw [hΔ]; simp only [← Multiset.singleton_add]; ac_rfl))
      (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
          simp at hd₂; omega)
    exact GBIDeriv.admit_suc_dup (hΔ ▸ Multiset.mem_cons_self _ _) (.aOrR₂ d')
  | @refl C' Γ' Δ' ℓ d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hC hΔ
    exact perm_d2_cons (d₂₀.castSeq (Multiset.singleton_add _ _).symm hΓ.symm rfl)
      (by rw [GBIDerivGen.height_castSeq]; simp at hd₂; omega)
      fun d' ↦ .refl ℓ (d'.castSeq (Multiset.singleton_add _ _) rfl rfl)
  | @trans C' Γ' Δ' ℓ₀ ℓ₁ ℓ d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hΔ
    exact perm_d2_cons (d₂₀.castSeq (by rw [← hC, Multiset.singleton_add]) hΓ.symm rfl)
      (by rw [GBIDerivGen.height_castSeq]; simp at hd₂; omega)
      fun d' ↦ (GBIDerivGen.trans
        (d'.castSeq (by rw [← hC, Multiset.singleton_add]) rfl rfl)).castSeq hC.symm rfl rfl
  | @idemA C' Γ' Δ' ℓ d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hC hΔ
    exact perm_d2_cons (d₂₀.castSeq (Multiset.singleton_add _ _).symm hΓ.symm rfl)
      (by rw [GBIDerivGen.height_castSeq]; simp at hd₂; omega)
      fun d' ↦ .idemA ℓ (d'.castSeq (Multiset.singleton_add _ _) rfl rfl)
  | @unit₁ op C' Γ' Δ' ℓ d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hC hΔ
    exact perm_d2_cons (d₂₀.castSeq (Multiset.singleton_add _ _).symm hΓ.symm rfl)
      (by rw [GBIDerivGen.height_castSeq]; simp at hd₂; omega)
      fun d' ↦ .unit₁ op ℓ (d'.castSeq (Multiset.singleton_add _ _) rfl rfl)
  | @unit₂ op C' Γ' Δ' ℓ d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hC hΔ
    exact perm_d2_cons (d₂₀.castSeq (Multiset.singleton_add _ _).symm hΓ.symm rfl)
      (by rw [GBIDerivGen.height_castSeq]; simp at hd₂; omega)
      fun d' ↦ .unit₂ op ℓ (d'.castSeq (Multiset.singleton_add _ _) rfl rfl)
  | @exch op C' Γ' Δ' ℓ₁ ℓ₂ ℓ d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hΔ
    obtain ⟨d₁w, h₁w⟩ := GBIDeriv.wk_height d₁ (C₁ := {(.opApp op ℓ₂ ℓ₁, ℓ)}) (Γ₁ := 0) (Δ₁ := 0)
    obtain ⟨d₂₀w, h₂₀w⟩ := GBIDeriv.wk_height d₂₀
      (C₁ := {(.opApp op ℓ₁ ℓ₂, ℓ)}) (Γ₁ := 0) (Δ₁ := 0)
    obtain ⟨d'⟩ := stepH (C' := (.opApp op ℓ₂ ℓ₁, ℓ) ::ₘ C) (Γ' := Γ) (Δ' := Δ)
      (M₁' := M₁) (M₂' := M₂) (hle_cons (.opApp op ℓ₂ ℓ₁, ℓ))
      (d₁w.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl)
        (Multiset.add_zero _) (Multiset.add_zero _))
      (d₂₀w.castSeq (by rw [hC]; simp only [← Multiset.singleton_add]; ac_rfl)
        (by rw [hΓ, Multiset.add_zero]) (Multiset.add_zero _))
      (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
          simp at hd₂; omega)
    exact GBIDeriv.admit_cons_dup (hC ▸ Multiset.mem_cons_self _ _) (.exch op d')
  | @assoc₁ op C' Γ' Δ' ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ l₀ h₀ d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hΔ
    obtain ⟨l₀', hf₀'⟩ := (⟨C, Γ, Δ⟩ : GBISeq P L).letters_finite.exists_notMem
    obtain ⟨d₂₀s, h₂₀s⟩ := rename_assoc₁_term h₀ d₂₀ (.letter l₀')
    let c1 : BILabel L × BILabel L := (.opApp op ℓ₃ ℓ₂, .letter l₀')
    let c2 : BILabel L × BILabel L := (.opApp op ℓ₄ (.letter l₀'), ℓ)
    obtain ⟨d₁w, h₁w⟩ := GBIDeriv.wk_height d₁ (C₁ := {c1, c2}) (Γ₁ := 0) (Δ₁ := 0)
    obtain ⟨d₂₀w, h₂₀w⟩ := GBIDeriv.wk_height d₂₀s
      (C₁ := {(.opApp op ℓ₄ ℓ₃, ℓ₁), (.opApp op ℓ₁ ℓ₂, ℓ)}) (Γ₁ := 0) (Δ₁ := 0)
    obtain ⟨d'⟩ := stepH (C' := {c1, c2} + C) (Γ' := Γ) (Δ' := Δ) (M₁' := M₁) (M₂' := M₂)
      (hle_add {c1, c2})
      (d₁w.castSeq (by ac_rfl) (Multiset.add_zero _) (Multiset.add_zero _))
      (d₂₀w.castSeq (by
          rw [hC]; simp only [c1, c2, Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
        (by rw [hΓ, Multiset.add_zero]) (Multiset.add_zero _))
      (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
          simp at hd₂; omega)
    have hfa := not_mem_letters_cons2 (hC ▸ Multiset.mem_cons_self _ _)
      (hC ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) hf₀'
    have d'' : GBIDeriv ⟨(.opApp op ℓ₄ ℓ₃, ℓ₁) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩ :=
      .assoc₁ op hfa (d'.castSeq
        (by simp only [c1, c2, Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
        rfl rfl)
    obtain ⟨d₃⟩ := GBIDeriv.admit_cons_dup
      (Multiset.mem_cons_of_mem (hC ▸ Multiset.mem_cons_self _ _)) d''
    exact GBIDeriv.admit_cons_dup
      (hC ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) d₃
  | @assoc₂ op C' Γ' Δ' ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ l₀ h₀ d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hΔ
    obtain ⟨l₀', hf₀'⟩ := (⟨C, Γ, Δ⟩ : GBISeq P L).letters_finite.exists_notMem
    obtain ⟨d₂₀s, h₂₀s⟩ := rename_assoc₂_term h₀ d₂₀ (.letter l₀')
    let c1 : BILabel L × BILabel L := (.opApp op ℓ₁ ℓ₄, .letter l₀')
    let c2 : BILabel L × BILabel L := (.opApp op (.letter l₀') ℓ₃, ℓ)
    obtain ⟨d₁w, h₁w⟩ := GBIDeriv.wk_height d₁ (C₁ := {c1, c2}) (Γ₁ := 0) (Δ₁ := 0)
    obtain ⟨d₂₀w, h₂₀w⟩ := GBIDeriv.wk_height d₂₀s
      (C₁ := {(.opApp op ℓ₄ ℓ₃, ℓ₂), (.opApp op ℓ₁ ℓ₂, ℓ)}) (Γ₁ := 0) (Δ₁ := 0)
    obtain ⟨d'⟩ := stepH (C' := {c1, c2} + C) (Γ' := Γ) (Δ' := Δ) (M₁' := M₁) (M₂' := M₂)
      (hle_add {c1, c2})
      (d₁w.castSeq (by ac_rfl) (Multiset.add_zero _) (Multiset.add_zero _))
      (d₂₀w.castSeq (by
          rw [hC]; simp only [c1, c2, Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
        (by rw [hΓ, Multiset.add_zero]) (Multiset.add_zero _))
      (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
          simp at hd₂; omega)
    have hfa := not_mem_letters_cons2 (hC ▸ Multiset.mem_cons_self _ _)
      (hC ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) hf₀'
    have d'' : GBIDeriv ⟨(.opApp op ℓ₄ ℓ₃, ℓ₂) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩ :=
      .assoc₂ op hfa (d'.castSeq
        (by simp only [c1, c2, Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
        rfl rfl)
    obtain ⟨d₃⟩ := GBIDeriv.admit_cons_dup
      (Multiset.mem_cons_of_mem (hC ▸ Multiset.mem_cons_self _ _)) d''
    exact GBIDeriv.admit_cons_dup
      (hC ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) d₃
  | @projA₁ C' Γ' Δ' ℓ₁ ℓ₂ ℓ d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hΔ
    exact perm_d2_cons (d₂₀.castSeq (by rw [← hC, Multiset.singleton_add]) hΓ.symm rfl)
      (by rw [GBIDerivGen.height_castSeq]; simp at hd₂; omega)
      fun d' ↦ (GBIDerivGen.projA₁
        (d'.castSeq (by rw [← hC, Multiset.singleton_add]) rfl rfl)).castSeq hC.symm rfl rfl
  | @projA₂ C' Γ' Δ' ℓ₁ ℓ₂ ℓ d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hΔ
    exact perm_d2_cons (d₂₀.castSeq (by rw [← hC, Multiset.singleton_add]) hΓ.symm rfl)
      (by rw [GBIDerivGen.height_castSeq]; simp at hd₂; omega)
      fun d' ↦ (GBIDerivGen.projA₂
        (d'.castSeq (by rw [← hC, Multiset.singleton_add]) rfl rfl)).castSeq hC.symm rfl rfl
  | @projM₁ C' Γ' Δ' ℓ₁ ℓ₂ ℓ hside d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hΔ
    exact perm_d2_cons (d₂₀.castSeq (by rw [← hC, Multiset.singleton_add]) hΓ.symm rfl)
      (by rw [GBIDerivGen.height_castSeq]; simp at hd₂; omega)
      fun d' ↦ (GBIDerivGen.projM₁ hside
        (d'.castSeq (by rw [← hC, Multiset.singleton_add]) rfl rfl)).castSeq hC.symm rfl rfl
  | @projM₂ C' Γ' Δ' ℓ₁ ℓ₂ ℓ hside d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hΔ
    exact perm_d2_cons (d₂₀.castSeq (by rw [← hC, Multiset.singleton_add]) hΓ.symm rfl)
      (by rw [GBIDerivGen.height_castSeq]; simp at hd₂; omega)
      fun d' ↦ (GBIDerivGen.projM₂ hside
        (d'.castSeq (by rw [← hC, Multiset.singleton_add]) rfl rfl)).castSeq hC.symm rfl rfl
  | @projMAbs₁ C' Γ' Δ' ℓ₂ ℓ habs d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hΔ
    exact perm_d2_cons (d₂₀.castSeq (by rw [← hC, Multiset.singleton_add]) hΓ.symm rfl)
      (by rw [GBIDerivGen.height_castSeq]; simp at hd₂; omega)
      fun d' ↦ (GBIDerivGen.projMAbs₁ habs
        (d'.castSeq (by rw [← hC, Multiset.singleton_add]) rfl rfl)).castSeq hC.symm rfl rfl
  | @projMAbs₂ C' Γ' Δ' ℓ₁ ℓ habs d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hΔ
    exact perm_d2_cons (d₂₀.castSeq (by rw [← hC, Multiset.singleton_add]) hΓ.symm rfl)
      (by rw [GBIDerivGen.height_castSeq]; simp at hd₂; omega)
      fun d' ↦ (GBIDerivGen.projMAbs₂ habs
        (d'.castSeq (by rw [← hC, Multiset.singleton_add]) rfl rfl)).castSeq hC.symm rfl rfl
  | @compat₁ op C' Γ' Δ' ℓ₀ ℓ₁ ℓ₂ ℓ d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hΔ
    exact perm_d2_cons (d₂₀.castSeq (by rw [← hC, Multiset.singleton_add]) hΓ.symm rfl)
      (by rw [GBIDerivGen.height_castSeq]; simp at hd₂; omega)
      fun d' ↦ (GBIDerivGen.compat₁ op
        (d'.castSeq (by rw [← hC, Multiset.singleton_add]) rfl rfl)).castSeq hC.symm rfl rfl
  | @compat₂ op C' Γ' Δ' ℓ₀ ℓ₁ ℓ₂ ℓ d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hΔ
    exact perm_d2_cons (d₂₀.castSeq (by rw [← hC, Multiset.singleton_add]) hΓ.symm rfl)
      (by rw [GBIDerivGen.height_castSeq]; simp at hd₂; omega)
      fun d' ↦ (GBIDerivGen.compat₂ op
        (d'.castSeq (by rw [← hC, Multiset.singleton_add]) rfl rfl)).castSeq hC.symm rfl rfl
  | @kL C' Γ' Δ' ℓ ℓ₁ X d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hΔ
    rcases multiset_mem_map_split (A, ·) hΓ with ⟨ℓ₂, M₂', rfl, heq, rfl⟩ | ⟨Γ'', rfl, rfl⟩
    · obtain ⟨hAX, hℓ⟩ := Prod.mk.inj heq
      obtain ⟨d₁w, h₁w⟩ := GBIDeriv.wk_height d₁ (C₁ := M₁.map (·, ℓ₁)) (Γ₁ := 0) (Δ₁ := 0)
      obtain ⟨d₂₀w, h₂₀w⟩ := GBIDeriv.wk_height d₂₀ (C₁ := M₁.map (·, ℓ₁)) (Γ₁ := 0) (Δ₁ := 0)
      obtain ⟨d'⟩ := stepH (C' := M₁.map (·, ℓ₁) + C) (Γ' := Γ) (Δ' := Δ)
        (M₁' := M₁) (M₂' := ℓ₁ ::ₘ M₂')
        (fun a ha b hb ↦ by
          rcases Multiset.mem_cons.mp hb with rfl | hb'
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨a, ha, rfl⟩))
          · exact Multiset.mem_add.mpr (Or.inr (hle a ha b (Multiset.mem_cons_of_mem hb'))))
        (d₁w.castSeq (by ac_rfl) (Multiset.add_zero _) (Multiset.add_zero _))
        (d₂₀w.castSeq (by rw [← hC]; ac_rfl)
          (by simp only [Multiset.add_zero, Multiset.map_cons, Multiset.cons_add, hAX])
          (Multiset.add_zero _))
        (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
            simp at hd₂; omega)
      exact GBIDeriv.admit_trans_left_map (hC ▸ Multiset.mem_cons_self _ _) M₁
        (fun a ha ↦ by rw [← hℓ]; exact hle a ha ℓ₂ (Multiset.mem_cons_self _ _)) d'
    · obtain ⟨d₁w, h₁w⟩ := GBIDeriv.wk_height d₁ (C₁ := 0) (Γ₁ := {(X, ℓ₁)}) (Δ₁ := 0)
      obtain ⟨d₂₀w, h₂₀w⟩ := GBIDeriv.wk_height d₂₀ (C₁ := 0) (Γ₁ := {(X, ℓ)}) (Δ₁ := 0)
      obtain ⟨d'⟩ := stepH (C' := C) (Γ' := (X, ℓ₁) ::ₘ (X, ℓ) ::ₘ Γ'') (Δ' := Δ)
        (M₁' := M₁) (M₂' := M₂) hle
        (d₁w.castSeq (Multiset.add_zero _)
          (by rw [Multiset.add_comm, Multiset.singleton_add]) (Multiset.add_zero _))
        (d₂₀w.castSeq (by rw [← hC, Multiset.add_zero])
          (by rw [Multiset.add_comm _ {(X, ℓ)}, Multiset.singleton_add, Multiset.cons_swap,
            Multiset.add_comm (M₂.map (A, ·)) Γ'', ← Multiset.cons_add, ← Multiset.cons_add,
            Multiset.add_comm])
          (Multiset.add_zero _))
        (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
            simp at hd₂; omega)
      exact GBIDeriv.admit_ant_dup (Multiset.mem_cons_self _ _)
        ((GBIDerivGen.kL (d'.castSeq hC rfl rfl)).castSeq hC.symm rfl rfl)
  | @kR C' Γ' Δ' ℓ ℓ₁ X d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hΓ
    obtain ⟨d₁w, h₁w⟩ := GBIDeriv.wk_height d₁ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(X, ℓ₁)})
    obtain ⟨d₂₀w, h₂₀w⟩ := GBIDeriv.wk_height d₂₀ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(X, ℓ)})
    obtain ⟨d'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := (X, ℓ₁) ::ₘ Δ)
      (M₁' := M₁) (M₂' := M₂) hle
      (d₁w.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
        (by simp only [← Multiset.singleton_add]; ac_rfl))
      (d₂₀w.castSeq (by rw [← hC, Multiset.add_zero]) (Multiset.add_zero _)
        (by rw [hΔ, Multiset.add_comm _ {(X, ℓ)}, Multiset.singleton_add, Multiset.cons_swap]))
      (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
          simp at hd₂; omega)
    exact GBIDeriv.admit_suc_dup (hΔ ▸ Multiset.mem_cons_self _ _)
      ((GBIDerivGen.kR (d'.castSeq hC rfl rfl)).castSeq hC.symm rfl rfl)
  | @wkL C₀ C₁ Γ₀ Γ₁ Δ' d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hΔ
    obtain ⟨M₂₀, M₂₁, Γ₀', Γ₁', rfl, rfl, rfl, rfl⟩ := multiset_split_map (A, ·) hΓ
    obtain ⟨d₂₀w, h₂₀w⟩ := GBIDeriv.wk_height d₂₀
      (C₁ := C₁) (Γ₁ := M₂₁.map (A, ·) + Γ₁') (Δ₁ := 0)
    exact stepH (C' := C) (Γ' := Γ₀' + Γ₁') (Δ' := Δ)
      (M₁' := M₁) (M₂' := M₂₀ + M₂₁) hle d₁
      (d₂₀w.castSeq hC.symm (by simp only [Multiset.map_add]; ac_rfl) (Multiset.add_zero _))
      (by rw [GBIDerivGen.height_castSeq]; simp at hd₂; omega)
  | @wkR C' Γ' Δ₀ Δ₁ d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hC
    obtain ⟨d₂₀w, h₂₀w⟩ := GBIDeriv.wk_height d₂₀ (C₁ := 0) (Γ₁ := 0) (Δ₁ := Δ₁)
    exact stepH (C' := C) (Γ' := Γ) (Δ' := Δ) (M₁' := M₁) (M₂' := M₂) hle d₁
      (d₂₀w.castSeq (Multiset.add_zero _) (by rw [hΓ, Multiset.add_zero]) hΔ.symm)
      (by rw [GBIDerivGen.height_castSeq]; simp at hd₂; omega)
  | @ctrL C₀ C₁ Γ₀ Γ₁ Δ' d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hΔ
    obtain ⟨M₂₀, M₂₁, Γ₀', Γ₁', rfl, rfl, rfl, rfl⟩ := multiset_split_map (A, ·) hΓ
    obtain ⟨d₁w, h₁w⟩ := GBIDeriv.wk_height d₁ (C₁ := C₁) (Γ₁ := Γ₁') (Δ₁ := 0)
    obtain ⟨d'⟩ := stepH (C' := C₀ + C₁ + C₁) (Γ' := Γ₀' + Γ₁' + Γ₁') (Δ' := Δ)
      (M₁' := M₁) (M₂' := M₂₀ + M₂₁ + M₂₁)
      (fun a ha b hb ↦ Multiset.mem_add.mpr (Or.inl (hC ▸ hle a ha b (by
        rcases Multiset.mem_add.mp hb with hb01 | hb1
        · exact hb01
        · exact Multiset.mem_add.mpr (Or.inr hb1)))))
      (d₁w.castSeq (by rw [← hC]) rfl (Multiset.add_zero _))
      (d₂₀.castSeq rfl (by simp only [Multiset.map_add]; ac_rfl) rfl)
      (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
          simp at hd₂; omega)
    exact ⟨(GBIDerivGen.ctrL d').castSeq hC.symm rfl rfl⟩
  | @ctrR C' Γ' Δ₀ Δ₁ d₂₀ =>
    obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₂; subst hC
    obtain ⟨d₁w, h₁w⟩ := GBIDeriv.wk_height d₁ (C₁ := 0) (Γ₁ := 0) (Δ₁ := Δ₁)
    obtain ⟨d'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := Δ₀ + Δ₁ + Δ₁)
      (M₁' := M₁) (M₂' := M₂) hle
      (d₁w.castSeq (Multiset.add_zero _) (Multiset.add_zero _) (by rw [← hΔ, Multiset.add_assoc]))
      (d₂₀.castSeq rfl hΓ.symm rfl)
      (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
          simp at hd₂; omega)
    exact ⟨(GBIDerivGen.ctrR d').castSeq rfl rfl hΔ.symm⟩

end RightMulticut

end BunchedCutAux

end Papers.arxiv_2312_03426
