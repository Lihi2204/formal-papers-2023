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

public import Papers.arxiv_2312_03426.BunchedCutRight
import Mathlib.Data.Set.Finite.Basic

/-!
# Bunched Implications Logic BI: Monotone Multicut and Cut Admissibility for `GBI`

This module proves multi-label monotone multicut admissibility (`GBIDeriv.multicut`) and
single-formula cut admissibility (`GBIDeriv.cut`) for the repaired labeled sequent calculus `GBI`
(`BunchedGBI.lean`, building on height-preserving weakening and absorbing-bottom elimination in
`BunchedWeakening.lean` and the right-derivation inversion in `BunchedCutRight.lean`), supporting
the full `LBI`-to-`GBI` proof translation (`\label{thm:BI-TranslationThm-BTOL}` in
`BunchedTranslation.lean`, including `(CUT)`).

## Main declarations

- `Papers.arxiv_2312_03426.GBIDeriv.multicut`: multi-label monotone multicut admissibility in
  repaired `GBI`.
- `Papers.arxiv_2312_03426.GBIDeriv.cut`: single-formula cut admissibility in repaired `GBI`.

## Source correspondence

- `main.tex` (`\label{fig:gbi-logical-rules}`, lines 3144–3461, 3866–3876): cut admissibility of
  `GBI`
  supporting translation of `LBI` derivations with `(CUT)`.
-/

public section

namespace Papers.arxiv_2312_03426

universe u v

section CutAdmissibility

variable {P : Type u} {L : Type v}

private lemma multiset_ac {α : Type*} :
    Std.Associative (α := Multiset α) (· + ·) ∧ Std.Commutative (α := Multiset α) (· + ·) :=
  ⟨⟨Multiset.add_assoc⟩, ⟨Multiset.add_comm⟩⟩

private lemma opImp_inj {op₁ op₂ : BIOp} {B₁ B₂ D₁ D₂ : BIFormula P}
    (h : BIFormula.opImp op₁ B₁ D₁ = BIFormula.opImp op₂ B₂ D₂) :
    op₁ = op₂ ∧ B₁ = B₂ ∧ D₁ = D₂ := by
  cases op₁ <;> cases op₂ <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

private lemma opAnd_inj {op₁ op₂ : BIOp} {B₁ B₂ D₁ D₂ : BIFormula P}
    (h : BIFormula.opAnd op₁ B₁ D₁ = BIFormula.opAnd op₂ B₂ D₂) :
    op₁ = op₂ ∧ B₁ = B₂ ∧ D₁ = D₂ := by
  cases op₁ <;> cases op₂ <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

private lemma size_opImp (op : BIOp) (B D : BIFormula P) :
    (BIFormula.opImp op B D).size = 1 + B.size + D.size := by
  cases op <;> rfl

private lemma size_opAnd (op : BIOp) (B D : BIFormula P) :
    (BIFormula.opAnd op B D).size = 1 + B.size + D.size := by
  cases op <;> rfl

private lemma multiset_cons_add_singleton {α : Type*} (a b : α) (s : Multiset α) :
    (a ::ₘ s) + {b} = b ::ₘ a ::ₘ s := by
  rw [Multiset.cons_add, Multiset.add_comm s {b}, Multiset.singleton_add, Multiset.cons_swap]

private lemma not_mem_letters_dup_suc {P : Type u} {L : Type v} {x : L}
    {C : Multiset (BILabel L × BILabel L)} {Γ Δ : Multiset (BIFormula P × BILabel L)}
    {f : BIFormula P × BILabel L} (hx : x ∉ (⟨C, Γ, f ::ₘ Δ⟩ : GBISeq P L).letters) :
    x ∉ (⟨C, Γ, f ::ₘ f ::ₘ Δ⟩ : GBISeq P L).letters :=
  not_mem_letters_of_sub (fun _ h ↦ h) (fun _ h ↦ h) (fun _ hz ↦ by
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · exact Multiset.mem_cons_self _ _
    · exact hz) hx

private lemma not_mem_letters_dup_ant {P : Type u} {L : Type v} {x : L}
    {C : Multiset (BILabel L × BILabel L)} {Γ Γ' Δ : Multiset (BIFormula P × BILabel L)}
    {f : BIFormula P × BILabel L} (hΓ : Γ = f ::ₘ Γ')
    (hx : x ∉ (⟨C, Γ, Δ⟩ : GBISeq P L).letters) :
    x ∉ (⟨C, f ::ₘ Γ, Δ⟩ : GBISeq P L).letters :=
  not_mem_letters_of_sub (fun _ h ↦ h) (fun _ hz ↦ by
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · exact hΓ ▸ Multiset.mem_cons_self _ _
    · exact hz) (fun _ h ↦ h) hx

private lemma multicut_aux [Infinite L] :
    ∀ (s : ℕ) (A : BIFormula P), A.size = s →
      ∀ (h : ℕ) {C : Multiset (BILabel L × BILabel L)}
        {Γ Δ : Multiset (BIFormula P × BILabel L)} {M₁ M₂ : Multiset (BILabel L)},
        (∀ ℓ₁ ∈ M₁, ∀ ℓ₂ ∈ M₂, (ℓ₁, ℓ₂) ∈ C) →
        ∀ (d₁ : GBIDeriv ⟨C, Γ, M₁.map (A, ·) + Δ⟩)
          (d₂ : GBIDeriv ⟨C, M₂.map (A, ·) + Γ, Δ⟩),
          d₁.height + d₂.height = h →
          Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) := by
  have ⟨_, _⟩ := multiset_ac (α := BILabel L × BILabel L)
  have ⟨_, _⟩ := multiset_ac (α := BIFormula P × BILabel L)
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ihS =>
    intro A hA h
    induction h using Nat.strong_induction_on with
    | ind h ihH =>
      intro C Γ Δ M₁ M₂ hle d₁ d₂ hh
      have cutSub : ∀ {B : BIFormula P}, B.size < s →
          ∀ {C' : Multiset (BILabel L × BILabel L)}
            {Γ' Δ' : Multiset (BIFormula P × BILabel L)} {ℓ₁ ℓ₂ : BILabel L},
            (ℓ₁, ℓ₂) ∈ C' →
            GBIDeriv ⟨C', Γ', (B, ℓ₁) ::ₘ Δ'⟩ →
            GBIDeriv ⟨C', (B, ℓ₂) ::ₘ Γ', Δ'⟩ →
            Nonempty (GBIDeriv ⟨C', Γ', Δ'⟩) := by
        intro B hB C' Γ' Δ' ℓ₁ ℓ₂ h12 x₁ x₂
        exact ihS B.size hB B rfl (x₁.height + x₂.height)
          (M₁ := {ℓ₁}) (M₂ := {ℓ₂})
          (fun a ha b hb ↦ by
            rw [Multiset.mem_singleton.mp ha, Multiset.mem_singleton.mp hb]; exact h12)
          (x₁.castSeq rfl rfl (by simp))
          (x₂.castSeq rfl (by simp) rfl) rfl
      generalize hd₁ : d₁.height = h₁
      have stepH : ∀ {C' : Multiset (BILabel L × BILabel L)}
          {Γ' Δ' : Multiset (BIFormula P × BILabel L)} {M₁' M₂' : Multiset (BILabel L)},
          (∀ ℓ₁ ∈ M₁', ∀ ℓ₂ ∈ M₂', (ℓ₁, ℓ₂) ∈ C') →
          ∀ (x₁ : GBIDeriv ⟨C', Γ', M₁'.map (A, ·) + Δ'⟩)
            (x₂ : GBIDeriv ⟨C', M₂'.map (A, ·) + Γ', Δ'⟩),
            x₁.height + x₂.height < h₁ + d₂.height →
            Nonempty (GBIDeriv ⟨C', Γ', Δ'⟩) :=
        fun hle' x₁ x₂ hlt ↦ ihH (x₁.height + x₂.height) (by rw [← hh, hd₁]; exact hlt)
          hle' x₁ x₂ rfl
      have hle_cons : ∀ (c₀ : BILabel L × BILabel L),
          ∀ ℓ₁ ∈ M₁, ∀ ℓ₂ ∈ M₂, (ℓ₁, ℓ₂) ∈ c₀ ::ₘ C :=
        fun c₀ ℓ₁ h1 ℓ₂ h2 ↦ Multiset.mem_cons_of_mem (hle ℓ₁ h1 ℓ₂ h2)
      have hle_add : ∀ (C_add : Multiset (BILabel L × BILabel L)),
          ∀ ℓ₁ ∈ M₁, ∀ ℓ₂ ∈ M₂, (ℓ₁, ℓ₂) ∈ C_add + C :=
        fun C_add ℓ₁ h1 ℓ₂ h2 ↦ Multiset.mem_add.mpr (Or.inr (hle ℓ₁ h1 ℓ₂ h2))
      have perm_d1_cons : ∀ {C_add : Multiset (BILabel L × BILabel L)}
          (d₁₀ : GBIDeriv ⟨C_add + C, Γ, M₁.map (A, ·) + Δ⟩), d₁₀.height < h₁ →
          (GBIDeriv ⟨C_add + C, Γ, Δ⟩ → GBIDeriv ⟨C, Γ, Δ⟩) →
          Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) := by
        intro C_add d₁₀ hlt mk
        obtain ⟨d₂w, h₂w⟩ := GBIDeriv.wk_height d₂ (C₁ := C_add) (Γ₁ := 0) (Δ₁ := 0)
        obtain ⟨d'⟩ := stepH (C' := C_add + C) (Γ' := Γ) (Δ' := Δ) (M₁' := M₁) (M₂' := M₂)
          (hle_add C_add) d₁₀
          (d₂w.castSeq (by ac_rfl) (Multiset.add_zero _) (Multiset.add_zero _))
          (by rw [GBIDerivGen.height_castSeq]; omega)
        exact ⟨mk d'⟩
      have step_d1_unitL : ∀ {c₀ : BILabel L × BILabel L} {f₀ : BIFormula P × BILabel L}
          {C' : Multiset (BILabel L × BILabel L)} {Γ' : Multiset (BIFormula P × BILabel L)},
          C = C' → Γ = f₀ ::ₘ Γ' →
          ∀ (d₁₀ : GBIDeriv ⟨c₀ ::ₘ C', Γ', M₁.map (A, ·) + Δ⟩), d₁₀.height < h₁ →
          (GBIDeriv ⟨c₀ ::ₘ C, Γ, Δ⟩ → GBIDeriv ⟨C, f₀ ::ₘ Γ, Δ⟩) →
          Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) := by
        intro c₀ f₀ C' Γ' hC hΓ d₁₀ hlt mk
        subst hC
        obtain ⟨d₂w, h₂w⟩ := GBIDeriv.wk_height d₂ (C₁ := {c₀}) (Γ₁ := 0) (Δ₁ := 0)
        obtain ⟨d₁₀w, h₁₀w⟩ := GBIDeriv.wk_height d₁₀ (C₁ := 0) (Γ₁ := {f₀}) (Δ₁ := 0)
        obtain ⟨d'⟩ := stepH (C' := c₀ ::ₘ C) (Γ' := Γ) (Δ' := Δ) (M₁' := M₁) (M₂' := M₂)
          (hle_cons c₀)
          (d₁₀w.castSeq (Multiset.add_zero _)
            (by rw [hΓ, Multiset.add_comm, Multiset.singleton_add]) (Multiset.add_zero _))
          (d₂w.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl)
            (Multiset.add_zero _) (Multiset.add_zero _))
          (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; omega)
        exact GBIDeriv.admit_ant_dup (hΓ ▸ Multiset.mem_cons_self _ _) (mk d')
      have handle_d2 := BunchedCutAux.multicut_right hle d₁ hd₁ d₂ rfl stepH
      generalize hS₁ : (⟨C, Γ, M₁.map (A, ·) + Δ⟩ : GBISeq P L) = S₁ at d₁ hd₁
      cases d₁ with
      | @aBotR C' Γ' Δ' ℓ B =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hΓ
        rcases multiset_mem_map_split (A, ·) hΔ with ⟨ℓ₁, M₁', rfl, heq, _⟩ | ⟨Δ'', rfl, _⟩
        · obtain ⟨_, rfl⟩ := Prod.mk.inj heq
          exact BunchedCutAux.multicut_bot_right
            (fun ℓ₂ h2 ↦ hle _ (Multiset.mem_cons_self _ _) ℓ₂ h2)
            (hC ▸ Multiset.mem_cons_self _ _) d₂
        · exact ⟨(GBIDerivGen.aBotR (C := C') (Γ := Γ) (Δ := Δ'')).castSeq hC.symm rfl rfl⟩
      | @id C' Γ' Δ' ℓ B =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hC
        rcases multiset_mem_map_split (A, ·) hΔ with ⟨ℓ₁, M₁', rfl, heq, _⟩ | ⟨Δ'', rfl, _⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact BunchedCutAux.multicut_id_left
            (fun ℓ₂ h2 ↦ hle _ (Multiset.mem_cons_self _ _) ℓ₂ h2)
            (hΓ ▸ Multiset.mem_cons_self _ _) d₂
        · exact ⟨(GBIDerivGen.id (C := C) (Γ := Γ') (Δ := Δ'')).castSeq rfl hΓ.symm rfl⟩
      | @mTopR C' Γ' Δ' ℓ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hΓ
        rcases multiset_mem_map_split (A, ·) hΔ with ⟨ℓ₁, M₁', rfl, heq, _⟩ | ⟨Δ'', rfl, _⟩
        · obtain ⟨hA', rfl⟩ := Prod.mk.inj heq
          refine handle_d2 (by rw [hA']; intro h; cases h)
            (fun {ℓ₂} hℓ₂ _ ⟨d'⟩ ↦ GBIDeriv.admit_trans
              (hC ▸ Multiset.mem_cons_self _ _) (hℓ₂ _ (Multiset.mem_cons_self _ _)) d')
            (fun _ h _ ↦ by rw [hA'] at h; cases h) ?_
          rintro ℓ₂ _ (⟨op', _, _, _, _, hA'', _, _⟩ |
            ⟨op', _, _, _, _, hA'', _, _, _, _⟩ | ⟨_, _, hA'', _, _⟩)
          · rw [hA'] at hA''; cases op' <;> cases hA''
          · rw [hA'] at hA''; cases op' <;> cases hA''
          · rw [hA'] at hA''; cases hA''
        · exact ⟨(GBIDerivGen.mTopR (C := C') (Γ := Γ) (Δ := Δ'')).castSeq hC.symm rfl rfl⟩
      | @aTopR C' Γ' Δ' ℓ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hΓ
        rcases multiset_mem_map_split (A, ·) hΔ with ⟨ℓ₁, M₁', rfl, heq, _⟩ | ⟨Δ'', rfl, _⟩
        · obtain ⟨hA', rfl⟩ := Prod.mk.inj heq
          refine handle_d2 (by rw [hA']; intro h; cases h)
            (fun _ h _ ↦ by rw [hA'] at h; cases h)
            (fun {ℓ₂} hℓ₂ _ ⟨d'⟩ ↦ GBIDeriv.admit_trans
              (hC ▸ Multiset.mem_cons_self _ _) (hℓ₂ _ (Multiset.mem_cons_self _ _)) d') ?_
          rintro ℓ₂ _ (⟨op', _, _, _, _, hA'', _, _⟩ |
            ⟨op', _, _, _, _, hA'', _, _, _, _⟩ | ⟨_, _, hA'', _, _⟩)
          · rw [hA'] at hA''; cases op' <;> cases hA''
          · rw [hA'] at hA''; cases op' <;> cases hA''
          · rw [hA'] at hA''; cases hA''
        · exact ⟨(GBIDerivGen.aTopR (C := C') (Γ := Γ) (Δ := Δ'')).castSeq hC.symm rfl rfl⟩
      | @aBotL C' Γ' Δ' ℓ d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁
        exact step_d1_unitL hC hΓ (d₁₀.castSeq rfl rfl hΔ.symm)
          (by rw [GBIDerivGen.height_castSeq]; simp at hd₁; omega) fun d' ↦ .aBotL d'
      | @mTopL C' Γ' Δ' ℓ d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁
        exact step_d1_unitL hC hΓ (d₁₀.castSeq rfl rfl hΔ.symm)
          (by rw [GBIDerivGen.height_castSeq]; simp at hd₁; omega) fun d' ↦ .mTopL d'
      | @aTopL C' Γ' Δ' ℓ d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁
        exact step_d1_unitL hC hΓ (d₁₀.castSeq rfl rfl hΔ.symm)
          (by rw [GBIDerivGen.height_castSeq]; simp at hd₁; omega) fun d' ↦ .aTopL d'
      | @impL op C' Γ' Δ' ℓ ℓ₁ ℓ₂ B D d₁₁ d₁₂ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hΔ
        obtain ⟨d₂w₁, h₂w₁⟩ := GBIDeriv.wk_height d₂ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(B, ℓ₁)})
        obtain ⟨d₁'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := (B, ℓ₁) ::ₘ Δ)
          (M₁' := M₁) (M₂' := M₂) hle
          (d₁₁.castSeq hC.symm hΓ.symm (by simp only [← Multiset.singleton_add]; ac_rfl))
          (d₂w₁.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
            (by simp only [← Multiset.singleton_add]; ac_rfl))
          (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
        obtain ⟨d₂w₂, h₂w₂⟩ := GBIDeriv.wk_height d₂ (C₁ := 0) (Γ₁ := {(D, ℓ₂)}) (Δ₁ := 0)
        obtain ⟨d₂'⟩ := stepH (C' := C) (Γ' := (D, ℓ₂) ::ₘ Γ) (Δ' := Δ)
          (M₁' := M₁) (M₂' := M₂) hle
          (d₁₂.castSeq hC.symm (by rw [hΓ]; exact Multiset.cons_swap _ _ _) rfl)
          (d₂w₂.castSeq (Multiset.add_zero _)
            (by simp only [← Multiset.singleton_add]; ac_rfl) (Multiset.add_zero _))
          (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
        exact ⟨(GBIDerivGen.impL op (d₁'.castSeq hC hΓ rfl)
          (d₂'.castSeq hC (by rw [hΓ]; exact Multiset.cons_swap _ _ _) rfl)).castSeq
            hC.symm hΓ.symm rfl⟩
      | @impR op C' Γ' Δ' ℓ₁ B D l₁ l₂ hne hl₁ hl₂ d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hC hΓ
        rcases multiset_mem_map_split (A, ·) hΔ with ⟨ℓ, M₁', rfl, heq, rfl⟩ | ⟨Δ'', rfl, rfl⟩
        · obtain ⟨hA', rfl⟩ := Prod.mk.inj heq
          refine handle_d2 (by rw [hA']; intro h; cases op <;> cases h)
            (fun _ h _ ↦ by rw [hA'] at h; cases op <;> cases h)
            (fun _ h _ ↦ by rw [hA'] at h; cases op <;> cases h) ?_
          rintro ℓ₂ hℓ₂ (⟨op', ℓ₁', ℓ₂', B', D', hA'', happ, ⟨d₂₁⟩, ⟨d₂₂⟩⟩ |
            ⟨op', _, _, _, _, hA'', _, _, _, _⟩ | ⟨_, _, hA'', _, _⟩)
          · rw [hA'] at hA''
            obtain ⟨rfl, rfl, rfl⟩ := opImp_inj hA''
            let S₀ : GBISeq P L := ⟨C, Γ, (.opImp op B D, ℓ) ::ₘ Δ⟩
            obtain ⟨l₁', l₂', hne', hf₁', hf₂'⟩ := exists_fresh_two S₀.letters S₀.letters_finite
            obtain ⟨d₁₀s, h₁₀s⟩ := rename_impR_terms hne hl₁ hl₂ d₁₀ (.letter l₁') (.letter l₂')
            obtain ⟨d₂w, h₂w⟩ := GBIDeriv.wk_height d₂
              (C₁ := {(.opApp op ℓ (.letter l₁'), .letter l₂')})
              (Γ₁ := {(B, .letter l₁')}) (Δ₁ := {(D, .letter l₂')})
            obtain ⟨d₁₀'⟩ := stepH
              (C' := (.opApp op ℓ (.letter l₁'), .letter l₂') ::ₘ C)
              (Γ' := (B, .letter l₁') ::ₘ Γ) (Δ' := (D, .letter l₂') ::ₘ Δ)
              (M₁' := M₁') (M₂' := M₂)
              (fun a ha b hb ↦ Multiset.mem_cons_of_mem
                (hle a (Multiset.mem_cons_of_mem ha) b hb))
              (d₁₀s.castSeq rfl rfl (by simp only [← Multiset.singleton_add]; ac_rfl))
              (d₂w.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl)
                (by simp only [← Multiset.singleton_add]; ac_rfl)
                (by simp only [← Multiset.singleton_add]; ac_rfl))
              (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]
                  simp at hd₁; omega)
            exact BunchedCutAux.multicut_imp
              (hℓ₂ ℓ (Multiset.mem_cons_self _ _)) happ hne' hf₁' hf₂' d₁₀' d₂₁ d₂₂
              (fun hC' x₁ x₂ ↦ cutSub (by rw [← hA, hA', size_opImp]; omega) hC' x₁ x₂)
              (fun hC' x₁ x₂ ↦ cutSub (by rw [← hA, hA', size_opImp]; omega) hC' x₁ x₂)
          · rw [hA'] at hA''; cases op <;> cases op' <;> cases hA''
          · rw [hA'] at hA''; cases op <;> cases hA''
        · let S₀ : GBISeq P L := ⟨C, Γ, (.opImp op B D, ℓ₁) ::ₘ Δ''⟩
          obtain ⟨l₁', l₂', hne', hf₁', hf₂'⟩ := exists_fresh_two S₀.letters S₀.letters_finite
          obtain ⟨d₁₀s, h₁₀s⟩ := rename_impR_terms hne hl₁ hl₂ d₁₀ (.letter l₁') (.letter l₂')
          obtain ⟨d₁₀w, h₁₀w⟩ := GBIDeriv.wk_height d₁₀s
            (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(.opImp op B D, ℓ₁)})
          obtain ⟨d₂w, h₂w⟩ := GBIDeriv.wk_height d₂
            (C₁ := {(.opApp op ℓ₁ (.letter l₁'), .letter l₂')})
            (Γ₁ := {(B, .letter l₁')}) (Δ₁ := {(D, .letter l₂')})
          obtain ⟨d'⟩ := stepH
            (C' := (.opApp op ℓ₁ (.letter l₁'), .letter l₂') ::ₘ C)
            (Γ' := (B, .letter l₁') ::ₘ Γ)
            (Δ' := (D, .letter l₂') ::ₘ (.opImp op B D, ℓ₁) ::ₘ Δ'')
            (M₁' := M₁) (M₂' := M₂)
            (hle_cons (.opApp op ℓ₁ (.letter l₁'), .letter l₂'))
            (d₁₀w.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
              (by simp only [← Multiset.singleton_add]; ac_rfl))
            (d₂w.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl)
              (by simp only [← Multiset.singleton_add]; ac_rfl)
              (multiset_cons_add_singleton _ _ _))
            (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
          have hfa₁ := not_mem_letters_dup_suc hf₁'
          have hfa₂ := not_mem_letters_dup_suc hf₂'
          exact GBIDeriv.admit_suc_dup (Multiset.mem_cons_self _ _)
            (.impR op hne' hfa₁ hfa₂ d')
      | @andL op C' Γ' Δ' ℓ B D l₁ l₂ hne hl₁ hl₂ d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hC
        let S₀ : GBISeq P L := ⟨C, Γ, Δ⟩
        obtain ⟨l₁', l₂', hne', hf₁', hf₂'⟩ := exists_fresh_two S₀.letters S₀.letters_finite
        obtain ⟨d₁₀s, h₁₀s⟩ := rename_andL_terms hne hl₁ hl₂ d₁₀ (.letter l₁') (.letter l₂')
        obtain ⟨d₁₀w, h₁₀w⟩ := GBIDeriv.wk_height d₁₀s
          (C₁ := 0) (Γ₁ := {(.opAnd op B D, ℓ)}) (Δ₁ := 0)
        obtain ⟨d₂w, h₂w⟩ := GBIDeriv.wk_height d₂
          (C₁ := {(.opApp op (.letter l₁') (.letter l₂'), ℓ)})
          (Γ₁ := {(B, .letter l₁'), (D, .letter l₂')}) (Δ₁ := 0)
        obtain ⟨d'⟩ := stepH
          (C' := (.opApp op (.letter l₁') (.letter l₂'), ℓ) ::ₘ C)
          (Γ' := (B, .letter l₁') ::ₘ (D, .letter l₂') ::ₘ Γ) (Δ' := Δ)
          (M₁' := M₁) (M₂' := M₂) (hle_cons (.opApp op (.letter l₁') (.letter l₂'), ℓ))
          (d₁₀w.castSeq (Multiset.add_zero _)
            (by rw [hΓ, Multiset.cons_add, Multiset.cons_add, Multiset.add_comm Γ',
              Multiset.singleton_add])
            (by rw [← hΔ, Multiset.add_zero]))
          (d₂w.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl)
            (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
            (Multiset.add_zero _))
          (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
        have hfa₁ := not_mem_letters_dup_ant hΓ hf₁'
        have hfa₂ := not_mem_letters_dup_ant hΓ hf₂'
        exact GBIDeriv.admit_ant_dup (hΓ ▸ Multiset.mem_cons_self _ _)
          (.andL op hne' hfa₁ hfa₂ d')
      | @aAndR C' Γ' Δ' ℓ ℓ₁' ℓ₂' B D d₁₁ d₁₂ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hΓ
        rcases multiset_mem_map_split (A, ·) hΔ with ⟨ℓ₁, M₁', rfl, heq, rfl⟩ | ⟨Δ'', rfl, rfl⟩
        · obtain ⟨hA', rfl⟩ := Prod.mk.inj heq
          refine handle_d2 (by rw [hA']; intro h; cases h)
            (fun _ h _ ↦ by rw [hA'] at h; cases h)
            (fun _ h _ ↦ by rw [hA'] at h; cases h) ?_
          rintro ℓ₂ hℓ₂ (⟨op', _, _, _, _, hA'', _, _⟩ |
            ⟨op', B', D', l₁, l₂, hA'', hne, hl₁, hl₂, ⟨d₂₀⟩⟩ | ⟨_, _, hA'', _, _⟩)
          · rw [hA'] at hA''; cases op' <;> cases hA''
          · rw [hA'] at hA''
            obtain ⟨rfl, rfl, rfl⟩ := opAnd_inj (op₁ := .add) hA''
            obtain ⟨d₂w₁, h₂w₁⟩ := GBIDeriv.wk_height d₂ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(B, ℓ₁')})
            obtain ⟨d₁₁'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := (B, ℓ₁') ::ₘ Δ)
              (M₁' := M₁') (M₂' := M₂)
              (fun a ha b hb ↦ hle a (Multiset.mem_cons_of_mem ha) b hb)
              (d₁₁.castSeq hC.symm rfl (by simp only [← Multiset.singleton_add]; ac_rfl))
              (d₂w₁.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
                (by simp only [← Multiset.singleton_add]; ac_rfl))
              (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
            obtain ⟨d₂w₂, h₂w₂⟩ := GBIDeriv.wk_height d₂ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(D, ℓ₂')})
            obtain ⟨d₁₂'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := (D, ℓ₂') ::ₘ Δ)
              (M₁' := M₁') (M₂' := M₂)
              (fun a ha b hb ↦ hle a (Multiset.mem_cons_of_mem ha) b hb)
              (d₁₂.castSeq hC.symm rfl (by simp only [← Multiset.singleton_add]; ac_rfl))
              (d₂w₂.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
                (by simp only [← Multiset.singleton_add]; ac_rfl))
              (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
            exact BunchedCutAux.multicut_and (op := .add) (hℓ₂ _ (Multiset.mem_cons_self _ _))
              (hC ▸ Multiset.mem_cons_self _ _) d₁₁' d₁₂' hne hl₁ hl₂ d₂₀
              (fun hC' x₁ x₂ ↦ cutSub (by rw [← hA, hA']; simp; omega) hC' x₁ x₂)
              (fun hC' x₁ x₂ ↦ cutSub (by rw [← hA, hA']; simp; omega) hC' x₁ x₂)
          · rw [hA'] at hA''; cases hA''
        · obtain ⟨d₁₁w, h₁₁w⟩ := GBIDeriv.wk_height d₁₁
            (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(.aAnd B D, ℓ)})
          obtain ⟨d₂w₁, h₂w₁⟩ := GBIDeriv.wk_height d₂ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(B, ℓ₁')})
          obtain ⟨d₁'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := (B, ℓ₁') ::ₘ (.aAnd B D, ℓ) ::ₘ Δ'')
            (M₁' := M₁) (M₂' := M₂) hle
            (d₁₁w.castSeq (by rw [← hC, Multiset.add_zero]) (Multiset.add_zero _)
              (by simp only [← Multiset.singleton_add]; ac_rfl))
            (d₂w₁.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
              (multiset_cons_add_singleton _ _ _))
            (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
          obtain ⟨d₁₂w, h₁₂w⟩ := GBIDeriv.wk_height d₁₂
            (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(.aAnd B D, ℓ)})
          obtain ⟨d₂w₂, h₂w₂⟩ := GBIDeriv.wk_height d₂ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(D, ℓ₂')})
          obtain ⟨d₂'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := (D, ℓ₂') ::ₘ (.aAnd B D, ℓ) ::ₘ Δ'')
            (M₁' := M₁) (M₂' := M₂) hle
            (d₁₂w.castSeq (by rw [← hC, Multiset.add_zero]) (Multiset.add_zero _)
              (by simp only [← Multiset.singleton_add]; ac_rfl))
            (d₂w₂.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
              (multiset_cons_add_singleton _ _ _))
            (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
          exact GBIDeriv.admit_suc_dup (Multiset.mem_cons_self _ _)
            ((GBIDerivGen.aAndR (d₁'.castSeq hC rfl rfl) (d₂'.castSeq hC rfl rfl)).castSeq
              hC.symm rfl rfl)
      | @mAndR C' Γ' Δ' ℓ ℓ₁' ℓ₂' B D d₁₁ d₁₂ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hΓ
        rcases multiset_mem_map_split (A, ·) hΔ with ⟨ℓ₁, M₁', rfl, heq, rfl⟩ | ⟨Δ'', rfl, rfl⟩
        · obtain ⟨hA', rfl⟩ := Prod.mk.inj heq
          refine handle_d2 (by rw [hA']; intro h; cases h)
            (fun _ h _ ↦ by rw [hA'] at h; cases h)
            (fun _ h _ ↦ by rw [hA'] at h; cases h) ?_
          rintro ℓ₂ hℓ₂ (⟨op', _, _, _, _, hA'', _, _⟩ |
            ⟨op', B', D', l₁, l₂, hA'', hne, hl₁, hl₂, ⟨d₂₀⟩⟩ | ⟨_, _, hA'', _, _⟩)
          · rw [hA'] at hA''; cases op' <;> cases hA''
          · rw [hA'] at hA''
            obtain ⟨rfl, rfl, rfl⟩ := opAnd_inj (op₁ := .mul) hA''
            obtain ⟨d₂w₁, h₂w₁⟩ := GBIDeriv.wk_height d₂ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(B, ℓ₁')})
            obtain ⟨d₁₁'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := (B, ℓ₁') ::ₘ Δ)
              (M₁' := ℓ₁ ::ₘ M₁') (M₂' := M₂) hle
              (d₁₁.castSeq hC.symm rfl (by
                simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons, hA']
                exact Multiset.cons_swap _ _ _))
              (d₂w₁.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
                (by simp only [← Multiset.singleton_add]; ac_rfl))
              (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
            obtain ⟨d₂w₂, h₂w₂⟩ := GBIDeriv.wk_height d₂ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(D, ℓ₂')})
            obtain ⟨d₁₂'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := (D, ℓ₂') ::ₘ Δ)
              (M₁' := ℓ₁ ::ₘ M₁') (M₂' := M₂) hle
              (d₁₂.castSeq hC.symm rfl (by
                simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons, hA']
                exact Multiset.cons_swap _ _ _))
              (d₂w₂.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
                (by simp only [← Multiset.singleton_add]; ac_rfl))
              (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
            exact BunchedCutAux.multicut_and (op := .mul) (hℓ₂ _ (Multiset.mem_cons_self _ _))
              (hC ▸ Multiset.mem_cons_self _ _) d₁₁' d₁₂' hne hl₁ hl₂ d₂₀
              (fun hC' x₁ x₂ ↦ cutSub (by rw [← hA, hA']; simp; omega) hC' x₁ x₂)
              (fun hC' x₁ x₂ ↦ cutSub (by rw [← hA, hA']; simp; omega) hC' x₁ x₂)
          · rw [hA'] at hA''; cases hA''
        · obtain ⟨d₂w₁, h₂w₁⟩ := GBIDeriv.wk_height d₂ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(B, ℓ₁')})
          obtain ⟨d₁'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := (B, ℓ₁') ::ₘ (.mAnd B D, ℓ) ::ₘ Δ'')
            (M₁' := M₁) (M₂' := M₂) hle
            (d₁₁.castSeq hC.symm rfl (by simp only [← Multiset.singleton_add]; ac_rfl))
            (d₂w₁.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
              (multiset_cons_add_singleton _ _ _))
            (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
          obtain ⟨d₂w₂, h₂w₂⟩ := GBIDeriv.wk_height d₂ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(D, ℓ₂')})
          obtain ⟨d₂'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := (D, ℓ₂') ::ₘ (.mAnd B D, ℓ) ::ₘ Δ'')
            (M₁' := M₁) (M₂' := M₂) hle
            (d₁₂.castSeq hC.symm rfl (by simp only [← Multiset.singleton_add]; ac_rfl))
            (d₂w₂.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
              (multiset_cons_add_singleton _ _ _))
            (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
          exact ⟨(GBIDerivGen.mAndR
            (d₁'.castSeq hC rfl (Multiset.cons_swap _ _ _))
            (d₂'.castSeq hC rfl (Multiset.cons_swap _ _ _))).castSeq hC.symm rfl rfl⟩
      | @aOrL C' Γ' Δ' ℓ B D d₁₁ d₁₂ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hC hΔ
        obtain ⟨d₁₁w, h₁₁w⟩ := GBIDeriv.wk_height d₁₁ (C₁ := 0) (Γ₁ := {(B.aOr D, ℓ)}) (Δ₁ := 0)
        obtain ⟨d₂w₁, h₂w₁⟩ := GBIDeriv.wk_height d₂ (C₁ := 0) (Γ₁ := {(B, ℓ)}) (Δ₁ := 0)
        obtain ⟨d₁'⟩ := stepH (C' := C) (Γ' := (B, ℓ) ::ₘ Γ) (Δ' := Δ)
          (M₁' := M₁) (M₂' := M₂) hle
          (d₁₁w.castSeq (Multiset.add_zero _)
            (by rw [hΓ, multiset_cons_add_singleton, Multiset.cons_swap])
            (Multiset.add_zero _))
          (d₂w₁.castSeq (Multiset.add_zero _)
            (by simp only [← Multiset.singleton_add]; ac_rfl) (Multiset.add_zero _))
          (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
        obtain ⟨d₁₂w, h₁₂w⟩ := GBIDeriv.wk_height d₁₂ (C₁ := 0) (Γ₁ := {(B.aOr D, ℓ)}) (Δ₁ := 0)
        obtain ⟨d₂w₂, h₂w₂⟩ := GBIDeriv.wk_height d₂ (C₁ := 0) (Γ₁ := {(D, ℓ)}) (Δ₁ := 0)
        obtain ⟨d₂'⟩ := stepH (C' := C) (Γ' := (D, ℓ) ::ₘ Γ) (Δ' := Δ)
          (M₁' := M₁) (M₂' := M₂) hle
          (d₁₂w.castSeq (Multiset.add_zero _)
            (by rw [hΓ, multiset_cons_add_singleton, Multiset.cons_swap])
            (Multiset.add_zero _))
          (d₂w₂.castSeq (Multiset.add_zero _)
            (by simp only [← Multiset.singleton_add]; ac_rfl) (Multiset.add_zero _))
          (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
        exact GBIDeriv.admit_ant_dup (hΓ ▸ Multiset.mem_cons_self _ _) (.aOrL d₁' d₂')
      | @aOrR₁ C' Γ' Δ' ℓ B D d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hC hΓ
        rcases multiset_mem_map_split (A, ·) hΔ with ⟨ℓ₁, M₁', rfl, heq, rfl⟩ | ⟨Δ'', rfl, rfl⟩
        · obtain ⟨hA', rfl⟩ := Prod.mk.inj heq
          refine handle_d2 (by rw [hA']; intro h; cases h)
            (fun _ h _ ↦ by rw [hA'] at h; cases h)
            (fun _ h _ ↦ by rw [hA'] at h; cases h) ?_
          rintro ℓ₂ hℓ₂ (⟨op', _, _, _, _, hA'', _, _⟩ |
            ⟨op', _, _, _, _, hA'', _, _, _, _⟩ | ⟨B', D', hA'', ⟨d₂₁⟩, _⟩)
          · rw [hA'] at hA''; cases op' <;> cases hA''
          · rw [hA'] at hA''; cases op' <;> cases hA''
          · rw [hA'] at hA''; obtain ⟨rfl, rfl⟩ := BIFormula.aOr.inj hA''
            obtain ⟨d₂w, h₂w⟩ := GBIDeriv.wk_height d₂ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(B, ℓ₁)})
            obtain ⟨d₁₀'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := (B, ℓ₁) ::ₘ Δ)
              (M₁' := M₁') (M₂' := M₂)
              (fun a ha b hb ↦ hle a (Multiset.mem_cons_of_mem ha) b hb)
              (d₁₀.castSeq rfl rfl (by simp only [← Multiset.singleton_add]; ac_rfl))
              (d₂w.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
                (by simp only [← Multiset.singleton_add]; ac_rfl))
              (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
            exact cutSub (by rw [← hA, hA']; simp; omega)
              (hℓ₂ _ (Multiset.mem_cons_self _ _)) d₁₀' d₂₁
        · obtain ⟨d₁₀w, h₁₀w⟩ := GBIDeriv.wk_height d₁₀ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(.aOr B D, ℓ)})
          obtain ⟨d₂w, h₂w⟩ := GBIDeriv.wk_height d₂ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(B, ℓ)})
          obtain ⟨d'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := (B, ℓ) ::ₘ (.aOr B D, ℓ) ::ₘ Δ'')
            (M₁' := M₁) (M₂' := M₂) hle
            (d₁₀w.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
              (by simp only [← Multiset.singleton_add]; ac_rfl))
            (d₂w.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
              (multiset_cons_add_singleton _ _ _))
            (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
          exact GBIDeriv.admit_suc_dup (Multiset.mem_cons_self _ _) (.aOrR₁ d')
      | @aOrR₂ C' Γ' Δ' ℓ B D d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hC hΓ
        rcases multiset_mem_map_split (A, ·) hΔ with ⟨ℓ₁, M₁', rfl, heq, rfl⟩ | ⟨Δ'', rfl, rfl⟩
        · obtain ⟨hA', rfl⟩ := Prod.mk.inj heq
          refine handle_d2 (by rw [hA']; intro h; cases h)
            (fun _ h _ ↦ by rw [hA'] at h; cases h)
            (fun _ h _ ↦ by rw [hA'] at h; cases h) ?_
          rintro ℓ₂ hℓ₂ (⟨op', _, _, _, _, hA'', _, _⟩ |
            ⟨op', _, _, _, _, hA'', _, _, _, _⟩ | ⟨B', D', hA'', _, ⟨d₂₂⟩⟩)
          · rw [hA'] at hA''; cases op' <;> cases hA''
          · rw [hA'] at hA''; cases op' <;> cases hA''
          · rw [hA'] at hA''; obtain ⟨rfl, rfl⟩ := BIFormula.aOr.inj hA''
            obtain ⟨d₂w, h₂w⟩ := GBIDeriv.wk_height d₂ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(D, ℓ₁)})
            obtain ⟨d₁₀'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := (D, ℓ₁) ::ₘ Δ)
              (M₁' := M₁') (M₂' := M₂)
              (fun a ha b hb ↦ hle a (Multiset.mem_cons_of_mem ha) b hb)
              (d₁₀.castSeq rfl rfl (by simp only [← Multiset.singleton_add]; ac_rfl))
              (d₂w.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
                (by simp only [← Multiset.singleton_add]; ac_rfl))
              (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
            exact cutSub (by rw [← hA, hA']; simp; omega)
              (hℓ₂ _ (Multiset.mem_cons_self _ _)) d₁₀' d₂₂
        · obtain ⟨d₁₀w, h₁₀w⟩ := GBIDeriv.wk_height d₁₀ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(.aOr B D, ℓ)})
          obtain ⟨d₂w, h₂w⟩ := GBIDeriv.wk_height d₂ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(D, ℓ)})
          obtain ⟨d'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := (D, ℓ) ::ₘ (.aOr B D, ℓ) ::ₘ Δ'')
            (M₁' := M₁) (M₂' := M₂) hle
            (d₁₀w.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
              (by simp only [← Multiset.singleton_add]; ac_rfl))
            (d₂w.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
              (multiset_cons_add_singleton _ _ _))
            (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
          exact GBIDeriv.admit_suc_dup (Multiset.mem_cons_self _ _) (.aOrR₂ d')
      | @refl C' Γ' Δ' ℓ d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hC hΓ
        exact perm_d1_cons (d₁₀.castSeq (Multiset.singleton_add _ _).symm rfl hΔ.symm)
          (by rw [GBIDerivGen.height_castSeq]; simp at hd₁; omega)
          fun d' ↦ .refl ℓ (d'.castSeq (Multiset.singleton_add _ _) rfl rfl)
      | @trans C' Γ' Δ' ℓ₀ ℓ₁ ℓ d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hΓ
        exact perm_d1_cons (d₁₀.castSeq (by rw [← hC, Multiset.singleton_add]) rfl hΔ.symm)
          (by rw [GBIDerivGen.height_castSeq]; simp at hd₁; omega)
          fun d' ↦ (GBIDerivGen.trans
            (d'.castSeq (by rw [← hC, Multiset.singleton_add]) rfl rfl)).castSeq hC.symm rfl rfl
      | @idemA C' Γ' Δ' ℓ d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hC hΓ
        exact perm_d1_cons (d₁₀.castSeq (Multiset.singleton_add _ _).symm rfl hΔ.symm)
          (by rw [GBIDerivGen.height_castSeq]; simp at hd₁; omega)
          fun d' ↦ .idemA ℓ (d'.castSeq (Multiset.singleton_add _ _) rfl rfl)
      | @unit₁ op C' Γ' Δ' ℓ d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hC hΓ
        exact perm_d1_cons (d₁₀.castSeq (Multiset.singleton_add _ _).symm rfl hΔ.symm)
          (by rw [GBIDerivGen.height_castSeq]; simp at hd₁; omega)
          fun d' ↦ .unit₁ op ℓ (d'.castSeq (Multiset.singleton_add _ _) rfl rfl)
      | @unit₂ op C' Γ' Δ' ℓ d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hC hΓ
        exact perm_d1_cons (d₁₀.castSeq (Multiset.singleton_add _ _).symm rfl hΔ.symm)
          (by rw [GBIDerivGen.height_castSeq]; simp at hd₁; omega)
          fun d' ↦ .unit₂ op ℓ (d'.castSeq (Multiset.singleton_add _ _) rfl rfl)
      | @exch op C' Γ' Δ' ℓ₁ ℓ₂ ℓ d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hΓ
        obtain ⟨d₂w, h₂w⟩ := GBIDeriv.wk_height d₂
          (C₁ := {(.opApp op ℓ₂ ℓ₁, ℓ)}) (Γ₁ := 0) (Δ₁ := 0)
        obtain ⟨d₁₀w, h₁₀w⟩ := GBIDeriv.wk_height d₁₀
          (C₁ := {(.opApp op ℓ₁ ℓ₂, ℓ)}) (Γ₁ := 0) (Δ₁ := 0)
        obtain ⟨d'⟩ := stepH (C' := (.opApp op ℓ₂ ℓ₁, ℓ) ::ₘ C) (Γ' := Γ) (Δ' := Δ)
          (M₁' := M₁) (M₂' := M₂) (hle_cons (.opApp op ℓ₂ ℓ₁, ℓ))
          (d₁₀w.castSeq (by rw [hC]; simp only [← Multiset.singleton_add]; ac_rfl)
            (Multiset.add_zero _) (by rw [hΔ, Multiset.add_zero]))
          (d₂w.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl)
            (Multiset.add_zero _) (Multiset.add_zero _))
          (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
        exact GBIDeriv.admit_cons_dup (hC ▸ Multiset.mem_cons_self _ _) (.exch op d')
      | @assoc₁ op C' Γ' Δ' ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ l₀ h₀ d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hΓ
        obtain ⟨l₀', hf₀'⟩ := (⟨C, Γ, Δ⟩ : GBISeq P L).letters_finite.exists_notMem
        obtain ⟨d₁₀s, h₁₀s⟩ := rename_assoc₁_term h₀ d₁₀ (.letter l₀')
        let c1 : BILabel L × BILabel L := (.opApp op ℓ₃ ℓ₂, .letter l₀')
        let c2 : BILabel L × BILabel L := (.opApp op ℓ₄ (.letter l₀'), ℓ)
        obtain ⟨d₂w, h₂w⟩ := GBIDeriv.wk_height d₂ (C₁ := {c1, c2}) (Γ₁ := 0) (Δ₁ := 0)
        obtain ⟨d₁₀w, h₁₀w⟩ := GBIDeriv.wk_height d₁₀s
          (C₁ := {(.opApp op ℓ₄ ℓ₃, ℓ₁), (.opApp op ℓ₁ ℓ₂, ℓ)}) (Γ₁ := 0) (Δ₁ := 0)
        obtain ⟨d'⟩ := stepH (C' := {c1, c2} + C) (Γ' := Γ) (Δ' := Δ) (M₁' := M₁) (M₂' := M₂)
          (hle_add {c1, c2})
          (d₁₀w.castSeq (by
              rw [hC]; simp only [c1, c2, Multiset.insert_eq_cons, ← Multiset.singleton_add]
              ac_rfl)
            (Multiset.add_zero _) (by rw [hΔ, Multiset.add_zero]))
          (d₂w.castSeq (by ac_rfl) (Multiset.add_zero _) (Multiset.add_zero _))
          (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
        have hfa := BunchedCutAux.not_mem_letters_cons2 (hC ▸ Multiset.mem_cons_self _ _)
          (hC ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) hf₀'
        have d'' : GBIDeriv ⟨(.opApp op ℓ₄ ℓ₃, ℓ₁) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩ :=
          .assoc₁ op hfa (d'.castSeq
            (by simp only [c1, c2, Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
            rfl rfl)
        obtain ⟨d₃⟩ := GBIDeriv.admit_cons_dup
          (Multiset.mem_cons_of_mem (hC ▸ Multiset.mem_cons_self _ _)) d''
        exact GBIDeriv.admit_cons_dup
          (hC ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) d₃
      | @assoc₂ op C' Γ' Δ' ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ l₀ h₀ d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hΓ
        obtain ⟨l₀', hf₀'⟩ := (⟨C, Γ, Δ⟩ : GBISeq P L).letters_finite.exists_notMem
        obtain ⟨d₁₀s, h₁₀s⟩ := rename_assoc₂_term h₀ d₁₀ (.letter l₀')
        let c1 : BILabel L × BILabel L := (.opApp op ℓ₁ ℓ₄, .letter l₀')
        let c2 : BILabel L × BILabel L := (.opApp op (.letter l₀') ℓ₃, ℓ)
        obtain ⟨d₂w, h₂w⟩ := GBIDeriv.wk_height d₂ (C₁ := {c1, c2}) (Γ₁ := 0) (Δ₁ := 0)
        obtain ⟨d₁₀w, h₁₀w⟩ := GBIDeriv.wk_height d₁₀s
          (C₁ := {(.opApp op ℓ₄ ℓ₃, ℓ₂), (.opApp op ℓ₁ ℓ₂, ℓ)}) (Γ₁ := 0) (Δ₁ := 0)
        obtain ⟨d'⟩ := stepH (C' := {c1, c2} + C) (Γ' := Γ) (Δ' := Δ) (M₁' := M₁) (M₂' := M₂)
          (hle_add {c1, c2})
          (d₁₀w.castSeq (by
              rw [hC]; simp only [c1, c2, Multiset.insert_eq_cons, ← Multiset.singleton_add]
              ac_rfl)
            (Multiset.add_zero _) (by rw [hΔ, Multiset.add_zero]))
          (d₂w.castSeq (by ac_rfl) (Multiset.add_zero _) (Multiset.add_zero _))
          (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
        have hfa := BunchedCutAux.not_mem_letters_cons2 (hC ▸ Multiset.mem_cons_self _ _)
          (hC ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) hf₀'
        have d'' : GBIDeriv ⟨(.opApp op ℓ₄ ℓ₃, ℓ₂) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩ :=
          .assoc₂ op hfa (d'.castSeq
            (by simp only [c1, c2, Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
            rfl rfl)
        obtain ⟨d₃⟩ := GBIDeriv.admit_cons_dup
          (Multiset.mem_cons_of_mem (hC ▸ Multiset.mem_cons_self _ _)) d''
        exact GBIDeriv.admit_cons_dup
          (hC ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) d₃
      | @projA₁ C' Γ' Δ' ℓ₁ ℓ₂ ℓ d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hΓ
        exact perm_d1_cons (d₁₀.castSeq (by rw [← hC, Multiset.singleton_add]) rfl hΔ.symm)
          (by rw [GBIDerivGen.height_castSeq]; simp at hd₁; omega)
          fun d' ↦ (GBIDerivGen.projA₁
            (d'.castSeq (by rw [← hC, Multiset.singleton_add]) rfl rfl)).castSeq hC.symm rfl rfl
      | @projA₂ C' Γ' Δ' ℓ₁ ℓ₂ ℓ d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hΓ
        exact perm_d1_cons (d₁₀.castSeq (by rw [← hC, Multiset.singleton_add]) rfl hΔ.symm)
          (by rw [GBIDerivGen.height_castSeq]; simp at hd₁; omega)
          fun d' ↦ (GBIDerivGen.projA₂
            (d'.castSeq (by rw [← hC, Multiset.singleton_add]) rfl rfl)).castSeq hC.symm rfl rfl
      | @projM₁ C' Γ' Δ' ℓ₁ ℓ₂ ℓ hside d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hΓ
        exact perm_d1_cons (d₁₀.castSeq (by rw [← hC, Multiset.singleton_add]) rfl hΔ.symm)
          (by rw [GBIDerivGen.height_castSeq]; simp at hd₁; omega)
          fun d' ↦ (GBIDerivGen.projM₁ hside
            (d'.castSeq (by rw [← hC, Multiset.singleton_add]) rfl rfl)).castSeq hC.symm rfl rfl
      | @projM₂ C' Γ' Δ' ℓ₁ ℓ₂ ℓ hside d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hΓ
        exact perm_d1_cons (d₁₀.castSeq (by rw [← hC, Multiset.singleton_add]) rfl hΔ.symm)
          (by rw [GBIDerivGen.height_castSeq]; simp at hd₁; omega)
          fun d' ↦ (GBIDerivGen.projM₂ hside
            (d'.castSeq (by rw [← hC, Multiset.singleton_add]) rfl rfl)).castSeq hC.symm rfl rfl
      | @projMAbs₁ C' Γ' Δ' ℓ₂ ℓ habs d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hΓ
        exact perm_d1_cons (d₁₀.castSeq (by rw [← hC, Multiset.singleton_add]) rfl hΔ.symm)
          (by rw [GBIDerivGen.height_castSeq]; simp at hd₁; omega)
          fun d' ↦ (GBIDerivGen.projMAbs₁ habs
            (d'.castSeq (by rw [← hC, Multiset.singleton_add]) rfl rfl)).castSeq hC.symm rfl rfl
      | @projMAbs₂ C' Γ' Δ' ℓ₁ ℓ habs d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hΓ
        exact perm_d1_cons (d₁₀.castSeq (by rw [← hC, Multiset.singleton_add]) rfl hΔ.symm)
          (by rw [GBIDerivGen.height_castSeq]; simp at hd₁; omega)
          fun d' ↦ (GBIDerivGen.projMAbs₂ habs
            (d'.castSeq (by rw [← hC, Multiset.singleton_add]) rfl rfl)).castSeq hC.symm rfl rfl
      | @compat₁ op C' Γ' Δ' ℓ₀ ℓ₁ ℓ₂ ℓ d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hΓ
        exact perm_d1_cons (d₁₀.castSeq (by rw [← hC, Multiset.singleton_add]) rfl hΔ.symm)
          (by rw [GBIDerivGen.height_castSeq]; simp at hd₁; omega)
          fun d' ↦ (GBIDerivGen.compat₁ op
            (d'.castSeq (by rw [← hC, Multiset.singleton_add]) rfl rfl)).castSeq hC.symm rfl rfl
      | @compat₂ op C' Γ' Δ' ℓ₀ ℓ₁ ℓ₂ ℓ d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hΓ
        exact perm_d1_cons (d₁₀.castSeq (by rw [← hC, Multiset.singleton_add]) rfl hΔ.symm)
          (by rw [GBIDerivGen.height_castSeq]; simp at hd₁; omega)
          fun d' ↦ (GBIDerivGen.compat₂ op
            (d'.castSeq (by rw [← hC, Multiset.singleton_add]) rfl rfl)).castSeq hC.symm rfl rfl
      | @kL C' Γ' Δ' ℓ ℓ₁ X d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hΔ
        obtain ⟨d₂w, h₂w⟩ := GBIDeriv.wk_height d₂ (C₁ := 0) (Γ₁ := {(X, ℓ₁)}) (Δ₁ := 0)
        obtain ⟨d₁₀w, h₁₀w⟩ := GBIDeriv.wk_height d₁₀ (C₁ := 0) (Γ₁ := {(X, ℓ)}) (Δ₁ := 0)
        obtain ⟨d'⟩ := stepH (C' := C) (Γ' := (X, ℓ₁) ::ₘ Γ) (Δ' := Δ)
          (M₁' := M₁) (M₂' := M₂) hle
          (d₁₀w.castSeq (by rw [← hC, Multiset.add_zero])
            (by rw [hΓ, multiset_cons_add_singleton, Multiset.cons_swap]) (Multiset.add_zero _))
          (d₂w.castSeq (Multiset.add_zero _)
            (by simp only [← Multiset.singleton_add]; ac_rfl) (Multiset.add_zero _))
          (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
        exact GBIDeriv.admit_ant_dup (hΓ ▸ Multiset.mem_cons_self _ _)
          ((GBIDerivGen.kL (d'.castSeq hC rfl rfl)).castSeq hC.symm rfl rfl)
      | @kR C' Γ' Δ' ℓ ℓ₀ X d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hΓ
        rcases multiset_mem_map_split (A, ·) hΔ with ⟨ℓ₁, M₁', rfl, heq, rfl⟩ | ⟨Δ'', rfl, rfl⟩
        · obtain ⟨hAX, rfl⟩ := Prod.mk.inj heq
          obtain ⟨d₁₀w, h₁₀w⟩ := GBIDeriv.wk_height d₁₀
            (C₁ := M₂.map (ℓ₀, ·)) (Γ₁ := 0) (Δ₁ := 0)
          obtain ⟨d₂w, h₂w⟩ := GBIDeriv.wk_height d₂ (C₁ := M₂.map (ℓ₀, ·)) (Γ₁ := 0) (Δ₁ := 0)
          obtain ⟨d'⟩ := stepH (C' := M₂.map (ℓ₀, ·) + C) (Γ' := Γ) (Δ' := Δ)
            (M₁' := ℓ₀ ::ₘ M₁') (M₂' := M₂)
            (fun a ha b hb ↦ by
              rcases Multiset.mem_cons.mp ha with rfl | ha'
              · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨b, hb, rfl⟩))
              · exact Multiset.mem_add.mpr (Or.inr (hle a (Multiset.mem_cons_of_mem ha') b hb)))
            (d₁₀w.castSeq (by rw [← hC]; ac_rfl) (Multiset.add_zero _)
              (by simp only [Multiset.add_zero, Multiset.map_cons, Multiset.cons_add, hAX]))
            (d₂w.castSeq (by ac_rfl) (Multiset.add_zero _) (Multiset.add_zero _))
            (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
          exact GBIDeriv.admit_trans_right_map (hC ▸ Multiset.mem_cons_self _ _) M₂
            (fun b hb ↦ hle ℓ₁ (Multiset.mem_cons_self _ _) b hb) d'
        · obtain ⟨d₂w, h₂w⟩ := GBIDeriv.wk_height d₂ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(X, ℓ₀)})
          obtain ⟨d₁₀w, h₁₀w⟩ := GBIDeriv.wk_height d₁₀ (C₁ := 0) (Γ₁ := 0) (Δ₁ := {(X, ℓ)})
          obtain ⟨d'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := (X, ℓ₀) ::ₘ (X, ℓ) ::ₘ Δ'')
            (M₁' := M₁) (M₂' := M₂) hle
            (d₁₀w.castSeq (by rw [← hC, Multiset.add_zero]) (Multiset.add_zero _)
              (by rw [Multiset.add_comm _ {(X, ℓ)}, Multiset.singleton_add, Multiset.cons_swap,
                Multiset.add_comm (M₁.map (A, ·)) Δ'', ← Multiset.cons_add, ← Multiset.cons_add,
                Multiset.add_comm]))
            (d₂w.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
              (by simp only [← Multiset.singleton_add]; ac_rfl))
            (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
          exact GBIDeriv.admit_suc_dup (Multiset.mem_cons_self _ _)
            ((GBIDerivGen.kR (d'.castSeq hC rfl rfl)).castSeq hC.symm rfl rfl)
      | @wkL C₀ C₁ Γ₀ Γ₁ Δ' d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁
        obtain ⟨d₁₀w, h₁₀w⟩ := GBIDeriv.wk_height d₁₀ (C₁ := C₁) (Γ₁ := Γ₁) (Δ₁ := 0)
        exact stepH (C' := C) (Γ' := Γ) (Δ' := Δ) (M₁' := M₁) (M₂' := M₂) hle
          (d₁₀w.castSeq hC.symm hΓ.symm (by rw [hΔ, Multiset.add_zero])) d₂
          (by rw [GBIDerivGen.height_castSeq]; simp at hd₁; omega)
      | @wkR C' Γ' Δ₀ Δ₁ d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hC hΓ
        obtain ⟨M₁₀, M₁₁, Δ₀', Δ₁', rfl, rfl, rfl, rfl⟩ := multiset_split_map (A, ·) hΔ
        obtain ⟨d₁₀w, h₁₀w⟩ := GBIDeriv.wk_height d₁₀
          (C₁ := 0) (Γ₁ := 0) (Δ₁ := M₁₁.map (A, ·) + Δ₁')
        exact stepH (C' := C) (Γ' := Γ) (Δ' := Δ₀' + Δ₁')
          (M₁' := M₁₀ + M₁₁) (M₂' := M₂) hle
          (d₁₀w.castSeq (Multiset.add_zero _) (Multiset.add_zero _)
            (by simp only [Multiset.map_add]; ac_rfl)) d₂
          (by rw [GBIDerivGen.height_castSeq]; simp at hd₁; omega)
      | @ctrL C₀ C₁ Γ₀ Γ₁ Δ' d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁
        obtain ⟨d₂w, h₂w⟩ := GBIDeriv.wk_height d₂ (C₁ := C₁) (Γ₁ := Γ₁) (Δ₁ := 0)
        obtain ⟨d'⟩ := stepH (C' := C₀ + C₁ + C₁) (Γ' := Γ₀ + Γ₁ + Γ₁) (Δ' := Δ)
          (M₁' := M₁) (M₂' := M₂)
          (fun a ha b hb ↦ hC ▸ Multiset.mem_add.mpr (Or.inl (hle a ha b hb)))
          (d₁₀.castSeq rfl rfl hΔ.symm)
          (d₂w.castSeq (by rw [← hC]) (by rw [← hΓ, Multiset.add_assoc]) (Multiset.add_zero _))
          (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
        exact ⟨(GBIDerivGen.ctrL d').castSeq hC.symm hΓ.symm rfl⟩
      | @ctrR C' Γ' Δ₀ Δ₁ d₁₀ =>
        obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS₁; subst hC hΓ
        obtain ⟨M₁₀, M₁₁, Δ₀', Δ₁', rfl, rfl, rfl, rfl⟩ := multiset_split_map (A, ·) hΔ
        obtain ⟨d₂w, h₂w⟩ := GBIDeriv.wk_height d₂ (C₁ := 0) (Γ₁ := 0) (Δ₁ := Δ₁')
        obtain ⟨d'⟩ := stepH (C' := C) (Γ' := Γ) (Δ' := Δ₀' + Δ₁' + Δ₁')
          (M₁' := M₁₀ + M₁₁ + M₁₁) (M₂' := M₂)
          (fun a ha b hb ↦ hle a (by
            rcases Multiset.mem_add.mp ha with ha01 | ha1
            · exact ha01
            · exact Multiset.mem_add.mpr (Or.inr ha1)) b hb)
          (d₁₀.castSeq rfl rfl (by simp only [Multiset.map_add]; ac_rfl))
          (d₂w.castSeq (Multiset.add_zero _) (Multiset.add_zero _) (by ac_rfl))
          (by rw [GBIDerivGen.height_castSeq, GBIDerivGen.height_castSeq]; simp at hd₁; omega)
        exact ⟨.ctrR d'⟩

/-- Multi-label monotone multicut admissibility in repaired `GBI`. -/
theorem GBIDeriv.multicut [Infinite L] {A : BIFormula P}
    {C : Multiset (BILabel L × BILabel L)} {Γ Δ : Multiset (BIFormula P × BILabel L)}
    {M₁ M₂ : Multiset (BILabel L)}
    (hle : ∀ ℓ₁ ∈ M₁, ∀ ℓ₂ ∈ M₂, (ℓ₁, ℓ₂) ∈ C)
    (d₁ : GBIDeriv ⟨C, Γ, M₁.map (A, ·) + Δ⟩)
    (d₂ : GBIDeriv ⟨C, M₂.map (A, ·) + Γ, Δ⟩) :
    Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) :=
  multicut_aux A.size A rfl (d₁.height + d₂.height) hle d₁ d₂ rfl

/-- Cut admissibility in repaired `GBI`: if `C, Γ ⇒ A : ℓ, Δ` and `C, A : ℓ, Γ ⇒ Δ` are both
provable, then `C, Γ ⇒ Δ` is provable. -/
theorem GBIDeriv.cut [Infinite L] {A : BIFormula P} {ℓ : BILabel L}
    {C : Multiset (BILabel L × BILabel L)} {Γ Δ : Multiset (BIFormula P × BILabel L)}
    (d₁ : GBIDeriv ⟨C, Γ, (A, ℓ) ::ₘ Δ⟩) (d₂ : GBIDeriv ⟨C, (A, ℓ) ::ₘ Γ, Δ⟩) :
    Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) := by
  have ⟨_, _⟩ := multiset_ac (α := BILabel L × BILabel L)
  have d₁' : GBIDeriv ⟨(ℓ, ℓ) ::ₘ C, Γ, ({ℓ} : Multiset (BILabel L)).map (A, ·) + Δ⟩ :=
    (d₁.wkL (C₁ := {(ℓ, ℓ)}) (Γ₁ := 0)).castSeq
      (by simp only [← Multiset.singleton_add]; ac_rfl) (by simp) (by simp)
  have d₂' : GBIDeriv ⟨(ℓ, ℓ) ::ₘ C, ({ℓ} : Multiset (BILabel L)).map (A, ·) + Γ, Δ⟩ :=
    (d₂.wkL (C₁ := {(ℓ, ℓ)}) (Γ₁ := 0)).castSeq
      (by simp only [← Multiset.singleton_add]; ac_rfl) (by simp) rfl
  obtain ⟨d⟩ := GBIDeriv.multicut (M₁ := {ℓ}) (M₂ := {ℓ})
    (fun a ha b hb ↦ by
      rw [Multiset.mem_singleton.mp ha, Multiset.mem_singleton.mp hb]
      exact Multiset.mem_cons_self _ _) d₁' d₂'
  exact ⟨.refl ℓ d⟩

end CutAdmissibility

end Papers.arxiv_2312_03426
