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

public import Papers.arxiv_2312_03426.BunchedGBI
import Mathlib.Data.Set.Finite.Basic

/-!
# Bunched Implications Logic BI: Weakening and Absorbing-Bottom Elimination for `GBI`

This module proves height-preserving combined weakening (`GBIDeriv.wk_height`), fresh-label
renaming helpers, admissible structural rules (`GBIDeriv.admit_trans`,
`GBIDeriv.admit_bot_opApp₁`/`₂`), and absorbing-bottom elimination (`GBIDeriv.elim_bot`) for the
repaired labeled sequent calculus `GBI` (`BunchedGBI.lean`). These results form the structural
backbone of multi-label monotone multicut and cut admissibility (`BunchedCutElim.lean`).

## Main declarations

- `Papers.arxiv_2312_03426.GBIDerivGen.castSeq`: componentwise sequent-equality transport on `GBI`
  derivations preserving height.
- `Papers.arxiv_2312_03426.GBIDeriv.wk_height`: height-preserving combined left/right weakening
  in repaired `GBI`.
- `Papers.arxiv_2312_03426.GBIDeriv.admit_trans`,
  `Papers.arxiv_2312_03426.GBIDeriv.admit_trans_right_map`,
  `Papers.arxiv_2312_03426.GBIDeriv.admit_trans_left_map`: admissible transitivity rules
  handling both distinct and coincident premise constraints.
- `Papers.arxiv_2312_03426.GBIDeriv.elim_bot`: elimination of constraints and antecedent
  formulas whose labels are bounded below by $\varpi$ in repaired `GBI`.

## Source correspondence

- `main.tex` (`\label{fig:gbi-logical-rules}`, lines
  3144–3461): structural admissibility properties of `GBI`.
-/

@[expose] public section

namespace Papers.arxiv_2312_03426

universe u v

section BunchedWeakening

variable {P : Type u} {L : Type v}

private lemma multiset_ac {α : Type*} :
    Std.Associative (α := Multiset α) (· + ·) ∧ Std.Commutative (α := Multiset α) (· + ·) :=
  ⟨⟨Multiset.add_assoc⟩, ⟨Multiset.add_comm⟩⟩

/-- Transport a `GBI` derivation along componentwise sequent equalities. -/
def GBIDerivGen.castSeq {absProj : Bool} {C₁ C₂ : Multiset (BILabel L × BILabel L)}
    {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (BIFormula P × BILabel L)}
    (d : GBIDerivGen absProj ⟨C₁, Γ₁, Δ₁⟩) (hC : C₁ = C₂) (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂) :
    GBIDerivGen absProj ⟨C₂, Γ₂, Δ₂⟩ := by
  subst hC; subst hΓ; subst hΔ; exact d

@[simp] theorem GBIDerivGen.height_castSeq {absProj : Bool}
    {C₁ C₂ : Multiset (BILabel L × BILabel L)}
    {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (BIFormula P × BILabel L)}
    (d : GBIDerivGen absProj ⟨C₁, Γ₁, Δ₁⟩) (hC : C₁ = C₂) (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂) :
    (d.castSeq hC hΓ hΔ).height = d.height := by
  subst hC; subst hΓ; subst hΔ; rfl

/-- Refined splitting of an equality `A + B = X + Y` of multisets. -/
theorem multiset_split_add {α : Type*} {A B X Y : Multiset α} (h : A + B = X + Y) :
    ∃ A₁ A₂ B₁ B₂, A = A₁ + A₂ ∧ B = B₁ + B₂ ∧ X = A₁ + B₁ ∧ Y = A₂ + B₂ := by
  induction A using Multiset.induction_on generalizing B X Y with
  | empty =>
    rw [Multiset.zero_add] at h
    exact ⟨0, 0, X, Y, by simp, h, by simp, by simp⟩
  | cons a A' ih =>
    have ha : a ∈ X + Y := by rw [← h, Multiset.cons_add]; exact Multiset.mem_cons_self _ _
    rcases Multiset.mem_add.mp ha with hX | hY
    · obtain ⟨X', rfl⟩ := Multiset.exists_cons_of_mem hX
      have h' : A' + B = X' + Y := (Multiset.cons_inj_right a).mp (by
        simpa [Multiset.cons_add] using h)
      obtain ⟨A₁, A₂, B₁, B₂, rfl, rfl, rfl, rfl⟩ := ih h'
      exact ⟨a ::ₘ A₁, A₂, B₁, B₂, (Multiset.cons_add _ _ _).symm, rfl,
        (Multiset.cons_add _ _ _).symm, rfl⟩
    · obtain ⟨Y', rfl⟩ := Multiset.exists_cons_of_mem hY
      have h' : A' + B = X + Y' := (Multiset.cons_inj_right a).mp (by
        simpa [Multiset.cons_add, Multiset.add_cons] using h)
      obtain ⟨A₁, A₂, B₁, B₂, rfl, rfl, rfl, rfl⟩ := ih h'
      exact ⟨A₁, a ::ₘ A₂, B₁, B₂, (Multiset.add_cons _ _ _).symm, rfl, rfl,
        (Multiset.cons_add _ _ _).symm⟩

/-- Refined splitting of an equality `M.map f + B = X + Y` of multisets. -/
theorem multiset_split_map {α β : Type*} (f : α → β) {M : Multiset α} {B X Y : Multiset β}
    (h : M.map f + B = X + Y) :
    ∃ M₁ M₂ B₁ B₂, M = M₁ + M₂ ∧ B = B₁ + B₂ ∧ X = M₁.map f + B₁ ∧ Y = M₂.map f + B₂ := by
  induction M using Multiset.induction_on generalizing B X Y with
  | empty =>
    simp only [Multiset.map_zero, Multiset.zero_add] at h
    exact ⟨0, 0, X, Y, by simp, h, by simp, by simp⟩
  | cons a M' ih =>
    have ha : f a ∈ X + Y := by
      rw [← h, Multiset.map_cons, Multiset.cons_add]; exact Multiset.mem_cons_self _ _
    rcases Multiset.mem_add.mp ha with hX | hY
    · obtain ⟨X', rfl⟩ := Multiset.exists_cons_of_mem hX
      have h' : M'.map f + B = X' + Y := (Multiset.cons_inj_right (f a)).mp (by
        simpa [Multiset.map_cons, Multiset.cons_add] using h)
      obtain ⟨M₁, M₂, B₁, B₂, rfl, rfl, rfl, rfl⟩ := ih h'
      exact ⟨a ::ₘ M₁, M₂, B₁, B₂, (Multiset.cons_add _ _ _).symm, rfl,
        by simp [Multiset.map_cons, Multiset.cons_add], rfl⟩
    · obtain ⟨Y', rfl⟩ := Multiset.exists_cons_of_mem hY
      have h' : M'.map f + B = X + Y' := (Multiset.cons_inj_right (f a)).mp (by
        simpa [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons] using h)
      obtain ⟨M₁, M₂, B₁, B₂, rfl, rfl, rfl, rfl⟩ := ih h'
      exact ⟨M₁, a ::ₘ M₂, B₁, B₂, (Multiset.add_cons _ _ _).symm, rfl, rfl,
        by simp [Multiset.map_cons, Multiset.cons_add]⟩

/-- Splitting a single element `x ::ₘ R` against a sum `A + B`. -/
theorem multiset_mem_add_split {α : Type*} {A B R : Multiset α} {x : α} (h : A + B = x ::ₘ R) :
    (∃ A', A = x ::ₘ A' ∧ R = A' + B) ∨ (∃ B', B = x ::ₘ B' ∧ R = A + B') := by
  have hx : x ∈ A + B := h ▸ Multiset.mem_cons_self x R
  rcases Multiset.mem_add.mp hx with hA | hB
  · obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem hA
    exact Or.inl ⟨A', rfl, ((Multiset.cons_inj_right x).mp (by
      simpa [Multiset.cons_add] using h)).symm⟩
  · obtain ⟨B', rfl⟩ := Multiset.exists_cons_of_mem hB
    exact Or.inr ⟨B', rfl, ((Multiset.cons_inj_right x).mp (by
      simpa [Multiset.add_cons] using h)).symm⟩

/-- Splitting a single element `x ::ₘ R` against `M.map f + B`. -/
theorem multiset_mem_map_split {α β : Type*} (f : α → β) {M : Multiset α} {B R : Multiset β}
    {x : β} (h : M.map f + B = x ::ₘ R) :
    (∃ a M', M = a ::ₘ M' ∧ f a = x ∧ R = M'.map f + B) ∨
    (∃ B', B = x ::ₘ B' ∧ R = M.map f + B') := by
  have hx : x ∈ M.map f + B := h ▸ Multiset.mem_cons_self x R
  rcases Multiset.mem_add.mp hx with hM | hB
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hM
    obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem ha
    exact Or.inl ⟨a, M', rfl, rfl, ((Multiset.cons_inj_right (f a)).mp (by
      simpa [Multiset.map_cons, Multiset.cons_add] using h)).symm⟩
  · obtain ⟨B', rfl⟩ := Multiset.exists_cons_of_mem hB
    exact Or.inr ⟨B', rfl, ((Multiset.cons_inj_right x).mp (by
      simpa [Multiset.add_cons] using h)).symm⟩

/-- Freshness distributes over componentwise addition of `GBI` sequents. -/
theorem not_mem_letters_add {x : L} {C₀ C₁ : Multiset (BILabel L × BILabel L)}
    {Γ₀ Γ₁ Δ₀ Δ₁ : Multiset (BIFormula P × BILabel L)}
    (hx : x ∉ (⟨C₀, Γ₀, Δ₀⟩ : GBISeq P L).letters ∪ (⟨C₁, Γ₁, Δ₁⟩ : GBISeq P L).letters) :
    x ∉ (⟨C₀ + C₁, Γ₀ + Γ₁, Δ₀ + Δ₁⟩ : GBISeq P L).letters := by
  intro hm; apply hx
  simp only [GBISeq.mem_letters_iff, Set.mem_union, Multiset.mem_add] at hm ⊢
  rcases hm with ⟨c, hc | hc, h⟩ | ⟨f, hf | hf, h⟩ | ⟨f, hf | hf, h⟩
  · exact Or.inl (Or.inl ⟨c, hc, h⟩)
  · exact Or.inr (Or.inl ⟨c, hc, h⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨f, hf, h⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨f, hf, h⟩))
  · exact Or.inl (Or.inr (Or.inr ⟨f, hf, h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨f, hf, h⟩))

/-- Freshness is inherited by sub-sequents. -/
theorem not_mem_letters_of_sub {x : L} {C₁ C₂ : Multiset (BILabel L × BILabel L)}
    {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (BIFormula P × BILabel L)}
    (hC : ∀ c ∈ C₁, c ∈ C₂) (hΓ : ∀ f ∈ Γ₁, f ∈ Γ₂) (hΔ : ∀ f ∈ Δ₁, f ∈ Δ₂)
    (hx : x ∉ (⟨C₂, Γ₂, Δ₂⟩ : GBISeq P L).letters) :
    x ∉ (⟨C₁, Γ₁, Δ₁⟩ : GBISeq P L).letters := by
  intro hm; apply hx
  rw [GBISeq.mem_letters_iff] at hm ⊢
  rcases hm with ⟨c, hc, h⟩ | ⟨f, hf, h⟩ | ⟨f, hf, h⟩
  · exact Or.inl ⟨c, hC c hc, h⟩
  · exact Or.inr (Or.inl ⟨f, hΓ f hf, h⟩)
  · exact Or.inr (Or.inr ⟨f, hΔ f hf, h⟩)

private lemma subst_fresh_two [DecidableEq L] {S : GBISeq P L} {l₁ l₂ : L}
    (h₁ : l₁ ∉ S.letters) (h₂ : l₂ ∉ S.letters) (t₁ t₂ : BILabel L) :
    S.subst (fun x ↦ if x = l₁ then t₁ else if x = l₂ then t₂ else .letter x) = S := by
  refine GBISeq.ext ?_ ?_ ?_
  · rw [GBISeq.subst_cons, map_cons_congr (σ₂ := .letter) fun c hc x hx ↦ by
      simp [show x ≠ l₁ from fun h ↦
              h₁ ((GBISeq.mem_letters_iff _ _).mpr (Or.inl ⟨c, hc, h ▸ hx⟩)),
            show x ≠ l₂ from fun h ↦
              h₂ ((GBISeq.mem_letters_iff _ _).mpr (Or.inl ⟨c, hc, h ▸ hx⟩))]]
    simp
  · rw [GBISeq.subst_ant, map_form_congr (σ₂ := .letter) fun f hf x hx ↦ by
      simp [show x ≠ l₁ from fun h ↦
              h₁ ((GBISeq.mem_letters_iff _ _).mpr (Or.inr (Or.inl ⟨f, hf, h ▸ hx⟩))),
            show x ≠ l₂ from fun h ↦
              h₂ ((GBISeq.mem_letters_iff _ _).mpr (Or.inr (Or.inl ⟨f, hf, h ▸ hx⟩)))]]
    simp
  · rw [GBISeq.subst_suc, map_form_congr (σ₂ := .letter) fun f hf x hx ↦ by
      simp [show x ≠ l₁ from fun h ↦
              h₁ ((GBISeq.mem_letters_iff _ _).mpr (Or.inr (Or.inr ⟨f, hf, h ▸ hx⟩))),
            show x ≠ l₂ from fun h ↦
              h₂ ((GBISeq.mem_letters_iff _ _).mpr (Or.inr (Or.inr ⟨f, hf, h ▸ hx⟩)))]]
    simp

private lemma subst_fresh_one [DecidableEq L] {S : GBISeq P L} {l₀ : L}
    (h₀ : l₀ ∉ S.letters) (t₀ : BILabel L) :
    S.subst (fun x ↦ if x = l₀ then t₀ else .letter x) = S := by
  refine GBISeq.ext ?_ ?_ ?_
  · rw [GBISeq.subst_cons, map_cons_congr (σ₂ := .letter) fun c hc x hx ↦ by
      simp [show x ≠ l₀ from fun h ↦
              h₀ ((GBISeq.mem_letters_iff _ _).mpr (Or.inl ⟨c, hc, h ▸ hx⟩))]]
    simp
  · rw [GBISeq.subst_ant, map_form_congr (σ₂ := .letter) fun f hf x hx ↦ by
      simp [show x ≠ l₀ from fun h ↦
              h₀ ((GBISeq.mem_letters_iff _ _).mpr (Or.inr (Or.inl ⟨f, hf, h ▸ hx⟩)))]]
    simp
  · rw [GBISeq.subst_suc, map_form_congr (σ₂ := .letter) fun f hf x hx ↦ by
      simp [show x ≠ l₀ from fun h ↦
              h₀ ((GBISeq.mem_letters_iff _ _).mpr (Or.inr (Or.inr ⟨f, hf, h ▸ hx⟩)))]]
    simp

private lemma subst_label_fresh_two [DecidableEq L] {ℓ : BILabel L} {l₁ l₂ : L}
    (h₁ : l₁ ∉ ℓ.letters) (h₂ : l₂ ∉ ℓ.letters) (t₁ t₂ : BILabel L) :
    ℓ.subst (fun x ↦ if x = l₁ then t₁ else if x = l₂ then t₂ else .letter x) = ℓ := by
  rw [BILabel.subst_congr (σ₂ := .letter) fun x hx ↦ by
    simp [show x ≠ l₁ from fun h ↦ h₁ (h ▸ hx), show x ≠ l₂ from fun h ↦ h₂ (h ▸ hx)]]
  exact BILabel.subst_id ℓ

private lemma subst_label_fresh_one [DecidableEq L] {ℓ : BILabel L} {l₀ : L}
    (h₀ : l₀ ∉ ℓ.letters) (t₀ : BILabel L) :
    ℓ.subst (fun x ↦ if x = l₀ then t₀ else .letter x) = ℓ := by
  rw [BILabel.subst_congr (σ₂ := .letter) fun x hx ↦ by
    simp [show x ≠ l₀ from fun h ↦ h₀ (h ▸ hx)]]
  exact BILabel.subst_id ℓ

private lemma gbiSeq_subst_components {C : Multiset (BILabel L × BILabel L)}
    {Γ Δ : Multiset (BIFormula P × BILabel L)} {σ : L → BILabel L}
    (hbase : (⟨C, Γ, Δ⟩ : GBISeq P L).subst σ = ⟨C, Γ, Δ⟩) :
    C.map (fun c ↦ (c.1.subst σ, c.2.subst σ)) = C ∧
    Γ.map (fun f ↦ (f.1, f.2.subst σ)) = Γ ∧
    Δ.map (fun f ↦ (f.1, f.2.subst σ)) = Δ :=
  ⟨by simpa only [GBISeq.subst_cons] using congrArg GBISeq.cons hbase,
   by simpa only [GBISeq.subst_ant] using congrArg GBISeq.ant hbase,
   by simpa only [GBISeq.subst_suc] using congrArg GBISeq.suc hbase⟩

/-- Height-preserving renaming of the two eigenvariables in an `impR` premise to arbitrary labels
`t₁, t₂`. -/
theorem rename_impR_terms [Infinite L] {op : BIOp} {C Γ Δ} {ℓ : BILabel L} {A B : BIFormula P}
    {l₁ l₂ : L} (hne : l₁ ≠ l₂)
    (h₁ : l₁ ∉ (⟨C, Γ, (.opImp op A B, ℓ) ::ₘ Δ⟩ : GBISeq P L).letters)
    (h₂ : l₂ ∉ (⟨C, Γ, (.opImp op A B, ℓ) ::ₘ Δ⟩ : GBISeq P L).letters)
    (d₀ : GBIDeriv ⟨(.opApp op ℓ (.letter l₁), .letter l₂) ::ₘ C,
      (A, .letter l₁) ::ₘ Γ, (B, .letter l₂) ::ₘ Δ⟩) (t₁ t₂ : BILabel L) :
    ∃ d₀' : GBIDeriv ⟨(.opApp op ℓ t₁, t₂) ::ₘ C, (A, t₁) ::ₘ Γ, (B, t₂) ::ₘ Δ⟩,
      d₀'.height ≤ d₀.height := by
  classical
  let σ : L → BILabel L := fun x ↦ if x = l₁ then t₁ else if x = l₂ then t₂ else .letter x
  obtain ⟨d₀s, h₀s⟩ := d₀.subst_exists σ
  have hbase := subst_fresh_two (S := ⟨C, Γ, Δ⟩) (l₁ := l₁) (l₂ := l₂)
    (fun hm ↦ h₁ (by
      rw [GBISeq.mem_letters_iff] at hm ⊢
      rcases hm with h | h | ⟨f, hf, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨f, Multiset.mem_cons_of_mem hf, h⟩)))
    (fun hm ↦ h₂ (by
      rw [GBISeq.mem_letters_iff] at hm ⊢
      rcases hm with h | h | ⟨f, hf, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨f, Multiset.mem_cons_of_mem hf, h⟩))) t₁ t₂
  have hℓ := subst_label_fresh_two (ℓ := ℓ) (l₁ := l₁) (l₂ := l₂)
    (fun hm ↦ h₁ ((GBISeq.mem_letters_iff _ _).mpr
      (Or.inr (Or.inr ⟨(_, ℓ), Multiset.mem_cons_self _ _, hm⟩))))
    (fun hm ↦ h₂ ((GBISeq.mem_letters_iff _ _).mpr
      (Or.inr (Or.inr ⟨(_, ℓ), Multiset.mem_cons_self _ _, hm⟩)))) t₁ t₂
  obtain ⟨hC, hΓ, hΔ⟩ := gbiSeq_subst_components hbase
  have hseq : (⟨(.opApp op ℓ (.letter l₁), .letter l₂) ::ₘ C, (A, .letter l₁) ::ₘ Γ,
      (B, .letter l₂) ::ₘ Δ⟩ : GBISeq P L).subst σ =
      ⟨(.opApp op ℓ t₁, t₂) ::ₘ C, (A, t₁) ::ₘ Γ, (B, t₂) ::ₘ Δ⟩ :=
    GBISeq.ext (by simp [σ, hne.symm, hℓ, hC]) (by simp [σ, hΓ]) (by simp [σ, hne.symm, hΔ])
  exact ⟨hseq ▸ d₀s, by simp [h₀s]⟩

/-- Height-preserving renaming of the two eigenvariables in an `andL` premise to arbitrary labels
`t₁, t₂`. -/
theorem rename_andL_terms [Infinite L] {op : BIOp} {C Γ Δ} {ℓ : BILabel L} {A B : BIFormula P}
    {l₁ l₂ : L} (hne : l₁ ≠ l₂)
    (h₁ : l₁ ∉ (⟨C, (.opAnd op A B, ℓ) ::ₘ Γ, Δ⟩ : GBISeq P L).letters)
    (h₂ : l₂ ∉ (⟨C, (.opAnd op A B, ℓ) ::ₘ Γ, Δ⟩ : GBISeq P L).letters)
    (d₀ : GBIDeriv ⟨(.opApp op (.letter l₁) (.letter l₂), ℓ) ::ₘ C,
      (A, .letter l₁) ::ₘ (B, .letter l₂) ::ₘ Γ, Δ⟩) (t₁ t₂ : BILabel L) :
    ∃ d₀' : GBIDeriv ⟨(.opApp op t₁ t₂, ℓ) ::ₘ C, (A, t₁) ::ₘ (B, t₂) ::ₘ Γ, Δ⟩,
      d₀'.height ≤ d₀.height := by
  classical
  let σ : L → BILabel L := fun x ↦ if x = l₁ then t₁ else if x = l₂ then t₂ else .letter x
  obtain ⟨d₀s, h₀s⟩ := d₀.subst_exists σ
  have hbase := subst_fresh_two (S := ⟨C, Γ, Δ⟩) (l₁ := l₁) (l₂ := l₂)
    (fun hm ↦ h₁ (by
      rw [GBISeq.mem_letters_iff] at hm ⊢
      rcases hm with h | ⟨f, hf, h⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨f, Multiset.mem_cons_of_mem hf, h⟩)
      · exact Or.inr (Or.inr h)))
    (fun hm ↦ h₂ (by
      rw [GBISeq.mem_letters_iff] at hm ⊢
      rcases hm with h | ⟨f, hf, h⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨f, Multiset.mem_cons_of_mem hf, h⟩)
      · exact Or.inr (Or.inr h))) t₁ t₂
  have hℓ := subst_label_fresh_two (ℓ := ℓ) (l₁ := l₁) (l₂ := l₂)
    (fun hm ↦ h₁ ((GBISeq.mem_letters_iff _ _).mpr
      (Or.inr (Or.inl ⟨(_, ℓ), Multiset.mem_cons_self _ _, hm⟩))))
    (fun hm ↦ h₂ ((GBISeq.mem_letters_iff _ _).mpr
      (Or.inr (Or.inl ⟨(_, ℓ), Multiset.mem_cons_self _ _, hm⟩)))) t₁ t₂
  obtain ⟨hC, hΓ, hΔ⟩ := gbiSeq_subst_components hbase
  have hseq : (⟨(.opApp op (.letter l₁) (.letter l₂), ℓ) ::ₘ C,
      (A, .letter l₁) ::ₘ (B, .letter l₂) ::ₘ Γ, Δ⟩ : GBISeq P L).subst σ =
      ⟨(.opApp op t₁ t₂, ℓ) ::ₘ C, (A, t₁) ::ₘ (B, t₂) ::ₘ Γ, Δ⟩ :=
    GBISeq.ext (by simp [σ, hne.symm, hℓ, hC]) (by simp [σ, hne.symm, hΓ]) (by simp [σ, hΔ])
  exact ⟨hseq ▸ d₀s, by simp [h₀s]⟩

/-- Height-preserving renaming of the eigenvariable in an `assoc₁` premise to an arbitrary label
`t₀`. -/
theorem rename_assoc₁_term [Infinite L] {op : BIOp} {C Γ Δ} {ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ : BILabel L} {l₀ : L}
    (h₀ : l₀ ∉ (⟨(.opApp op ℓ₄ ℓ₃, ℓ₁) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩ : GBISeq P L).letters)
    (d₀ : GBIDeriv ⟨(.opApp op ℓ₃ ℓ₂, .letter l₀) ::ₘ (.opApp op ℓ₄ (.letter l₀), ℓ) ::ₘ C, Γ, Δ⟩)
    (t₀ : BILabel L) :
    ∃ d₀' : GBIDeriv ⟨(.opApp op ℓ₃ ℓ₂, t₀) ::ₘ (.opApp op ℓ₄ t₀, ℓ) ::ₘ C, Γ, Δ⟩,
      d₀'.height ≤ d₀.height := by
  classical
  let σ : L → BILabel L := fun x ↦ if x = l₀ then t₀ else .letter x
  obtain ⟨d₀s, h₀s⟩ := d₀.subst_exists σ
  have hbase := subst_fresh_one (S := ⟨C, Γ, Δ⟩) (l₀ := l₀) (fun hm ↦ h₀ (by
    rw [GBISeq.mem_letters_iff] at hm ⊢
    rcases hm with ⟨c, hc, h⟩ | h | h
    · exact Or.inl ⟨c, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc), h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h))) t₀
  have h4 := subst_label_fresh_one (ℓ := ℓ₄) (l₀ := l₀)
    (fun hm ↦ h₀ ((GBISeq.mem_letters_iff _ _).mpr (Or.inl ⟨_, Multiset.mem_cons_self _ _,
      Or.inl (by rw [BILabel.letters_opApp]; exact Or.inl hm)⟩))) t₀
  have h3 := subst_label_fresh_one (ℓ := ℓ₃) (l₀ := l₀)
    (fun hm ↦ h₀ ((GBISeq.mem_letters_iff _ _).mpr (Or.inl ⟨_, Multiset.mem_cons_self _ _,
      Or.inl (by rw [BILabel.letters_opApp]; exact Or.inr hm)⟩))) t₀
  have h2 := subst_label_fresh_one (ℓ := ℓ₂) (l₀ := l₀)
    (fun hm ↦ h₀ ((GBISeq.mem_letters_iff _ _).mpr
      (Or.inl ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
        Or.inl (by rw [BILabel.letters_opApp]; exact Or.inr hm)⟩))) t₀
  have hℓ := subst_label_fresh_one (ℓ := ℓ) (l₀ := l₀)
    (fun hm ↦ h₀ ((GBISeq.mem_letters_iff _ _).mpr
      (Or.inl ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), Or.inr hm⟩))) t₀
  obtain ⟨hC, hΓ, hΔ⟩ := gbiSeq_subst_components hbase
  have hseq : (⟨(.opApp op ℓ₃ ℓ₂, .letter l₀) ::ₘ (.opApp op ℓ₄ (.letter l₀), ℓ) ::ₘ C,
      Γ, Δ⟩ : GBISeq P L).subst σ =
      ⟨(.opApp op ℓ₃ ℓ₂, t₀) ::ₘ (.opApp op ℓ₄ t₀, ℓ) ::ₘ C, Γ, Δ⟩ :=
    GBISeq.ext (by simp [σ, h4, h3, h2, hℓ, hC]) (by simp [σ, hΓ]) (by simp [σ, hΔ])
  exact ⟨hseq ▸ d₀s, by simp [h₀s]⟩

/-- Height-preserving renaming of the eigenvariable in an `assoc₂` premise to an arbitrary label
`t₀`. -/
theorem rename_assoc₂_term [Infinite L] {op : BIOp} {C Γ Δ} {ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ : BILabel L} {l₀ : L}
    (h₀ : l₀ ∉ (⟨(.opApp op ℓ₄ ℓ₃, ℓ₂) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩ : GBISeq P L).letters)
    (d₀ : GBIDeriv ⟨(.opApp op ℓ₁ ℓ₄, .letter l₀) ::ₘ (.opApp op (.letter l₀) ℓ₃, ℓ) ::ₘ C, Γ, Δ⟩)
    (t₀ : BILabel L) :
    ∃ d₀' : GBIDeriv ⟨(.opApp op ℓ₁ ℓ₄, t₀) ::ₘ (.opApp op t₀ ℓ₃, ℓ) ::ₘ C, Γ, Δ⟩,
      d₀'.height ≤ d₀.height := by
  classical
  let σ : L → BILabel L := fun x ↦ if x = l₀ then t₀ else .letter x
  obtain ⟨d₀s, h₀s⟩ := d₀.subst_exists σ
  have hbase := subst_fresh_one (S := ⟨C, Γ, Δ⟩) (l₀ := l₀) (fun hm ↦ h₀ (by
    rw [GBISeq.mem_letters_iff] at hm ⊢
    rcases hm with ⟨c, hc, h⟩ | h | h
    · exact Or.inl ⟨c, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc), h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h))) t₀
  have h4 := subst_label_fresh_one (ℓ := ℓ₄) (l₀ := l₀)
    (fun hm ↦ h₀ ((GBISeq.mem_letters_iff _ _).mpr (Or.inl ⟨_, Multiset.mem_cons_self _ _,
      Or.inl (by rw [BILabel.letters_opApp]; exact Or.inl hm)⟩))) t₀
  have h3 := subst_label_fresh_one (ℓ := ℓ₃) (l₀ := l₀)
    (fun hm ↦ h₀ ((GBISeq.mem_letters_iff _ _).mpr (Or.inl ⟨_, Multiset.mem_cons_self _ _,
      Or.inl (by rw [BILabel.letters_opApp]; exact Or.inr hm)⟩))) t₀
  have h1 := subst_label_fresh_one (ℓ := ℓ₁) (l₀ := l₀)
    (fun hm ↦ h₀ ((GBISeq.mem_letters_iff _ _).mpr
      (Or.inl ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
        Or.inl (by rw [BILabel.letters_opApp]; exact Or.inl hm)⟩))) t₀
  have hℓ := subst_label_fresh_one (ℓ := ℓ) (l₀ := l₀)
    (fun hm ↦ h₀ ((GBISeq.mem_letters_iff _ _).mpr
      (Or.inl ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), Or.inr hm⟩))) t₀
  obtain ⟨hC, hΓ, hΔ⟩ := gbiSeq_subst_components hbase
  have hseq : (⟨(.opApp op ℓ₁ ℓ₄, .letter l₀) ::ₘ (.opApp op (.letter l₀) ℓ₃, ℓ) ::ₘ C,
      Γ, Δ⟩ : GBISeq P L).subst σ =
      ⟨(.opApp op ℓ₁ ℓ₄, t₀) ::ₘ (.opApp op t₀ ℓ₃, ℓ) ::ₘ C, Γ, Δ⟩ :=
    GBISeq.ext (by simp [σ, h4, h3, h1, hℓ, hC]) (by simp [σ, hΓ]) (by simp [σ, hΔ])
  exact ⟨hseq ▸ d₀s, by simp [h₀s]⟩

private lemma wk_height_aux [Infinite L] :
    ∀ (n : ℕ) {S : GBISeq P L} (d : GBIDeriv S), d.height = n →
      ∀ C₁ Γ₁ Δ₁, ∃ d' : GBIDeriv ⟨S.cons + C₁, S.ant + Γ₁, S.suc + Δ₁⟩, d'.height ≤ n := by
  have ⟨_, _⟩ := multiset_ac (α := BILabel L × BILabel L)
  have ⟨_, _⟩ := multiset_ac (α := BIFormula P × BILabel L)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S d hd C₁ Γ₁ Δ₁
    have step : ∀ {C' Γ' Δ'} (d₀ : GBIDeriv ⟨C', Γ', Δ'⟩), d₀.height < n →
        ∀ Cw Γw Δw, ∃ d₀' : GBIDeriv ⟨C' + Cw, Γ' + Γw, Δ' + Δw⟩, d₀'.height ≤ d₀.height :=
      fun d₀ hlt Cw Γw Δw ↦ ih d₀.height hlt d₀ rfl Cw Γw Δw
    cases d with
    | aBotR =>
      exact ⟨GBIDerivGen.aBotR.castSeq (Multiset.cons_add _ _ _).symm rfl
        (Multiset.cons_add _ _ _).symm, by simp⟩
    | id =>
      exact ⟨GBIDerivGen.id.castSeq rfl (Multiset.cons_add _ _ _).symm
        (Multiset.cons_add _ _ _).symm, by simp⟩
    | mTopR =>
      exact ⟨GBIDerivGen.mTopR.castSeq (Multiset.cons_add _ _ _).symm rfl
        (Multiset.cons_add _ _ _).symm, by simp⟩
    | aTopR =>
      exact ⟨GBIDerivGen.aTopR.castSeq (Multiset.cons_add _ _ _).symm rfl
        (Multiset.cons_add _ _ _).symm, by simp⟩
    | aBotL d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨(GBIDerivGen.aBotL (d₀'.castSeq (Multiset.cons_add _ _ _) rfl rfl)).castSeq
        rfl (Multiset.cons_add _ _ _).symm rfl, by simp at hd ⊢; omega⟩
    | mTopL d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨(GBIDerivGen.mTopL (d₀'.castSeq (Multiset.cons_add _ _ _) rfl rfl)).castSeq
        rfl (Multiset.cons_add _ _ _).symm rfl, by simp at hd ⊢; omega⟩
    | aTopL d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨(GBIDerivGen.aTopL (d₀'.castSeq (Multiset.cons_add _ _ _) rfl rfl)).castSeq
        rfl (Multiset.cons_add _ _ _).symm rfl, by simp at hd ⊢; omega⟩
    | impL op d₁ d₂ =>
      obtain ⟨d₁', h₁'⟩ := step d₁ (by simp at hd; omega) C₁ Γ₁ Δ₁
      obtain ⟨d₂', h₂'⟩ := step d₂ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨(GBIDerivGen.impL op
        (d₁'.castSeq (Multiset.cons_add _ _ _) (Multiset.cons_add _ _ _) (Multiset.cons_add _ _ _))
        (d₂'.castSeq (Multiset.cons_add _ _ _) (by simp only [Multiset.cons_add]) rfl)).castSeq
        (Multiset.cons_add _ _ _).symm (Multiset.cons_add _ _ _).symm rfl, by simp at hd ⊢; omega⟩
    | @impR op C Γ Δ ℓ A B l₁ l₂ hne h₁ h₂ d₀ =>
      let S₀ : GBISeq P L := ⟨C, Γ, (.opImp op A B, ℓ) ::ₘ Δ⟩
      obtain ⟨l₁', l₂', hne', hf₁', hf₂'⟩ := exists_fresh_two
        (S₀.letters ∪ (⟨C₁, Γ₁, Δ₁⟩ : GBISeq P L).letters)
        (Set.Finite.union S₀.letters_finite (⟨C₁, Γ₁, Δ₁⟩ : GBISeq P L).letters_finite)
      obtain ⟨d₀s, h₀s⟩ := rename_impR_terms hne h₁ h₂ d₀ (.letter l₁') (.letter l₂')
      obtain ⟨d₀', h₀'⟩ := step d₀s (by simp at hd; omega) C₁ Γ₁ Δ₁
      have hf₁'' : l₁' ∉ (⟨C + C₁, Γ + Γ₁,
          (.opImp op A B, ℓ) ::ₘ (Δ + Δ₁)⟩ : GBISeq P L).letters := by
        simpa only [Multiset.cons_add] using not_mem_letters_add hf₁'
      have hf₂'' : l₂' ∉ (⟨C + C₁, Γ + Γ₁,
          (.opImp op A B, ℓ) ::ₘ (Δ + Δ₁)⟩ : GBISeq P L).letters := by
        simpa only [Multiset.cons_add] using not_mem_letters_add hf₂'
      exact ⟨(GBIDerivGen.impR op hne' hf₁'' hf₂''
        (d₀'.castSeq (Multiset.cons_add _ _ _) (Multiset.cons_add _ _ _)
          (Multiset.cons_add _ _ _))).castSeq rfl rfl (Multiset.cons_add _ _ _).symm,
        by simp at hd ⊢; omega⟩
    | @andL op C Γ Δ ℓ A B l₁ l₂ hne h₁ h₂ d₀ =>
      let S₀ : GBISeq P L := ⟨C, (.opAnd op A B, ℓ) ::ₘ Γ, Δ⟩
      obtain ⟨l₁', l₂', hne', hf₁', hf₂'⟩ := exists_fresh_two
        (S₀.letters ∪ (⟨C₁, Γ₁, Δ₁⟩ : GBISeq P L).letters)
        (Set.Finite.union S₀.letters_finite (⟨C₁, Γ₁, Δ₁⟩ : GBISeq P L).letters_finite)
      obtain ⟨d₀s, h₀s⟩ := rename_andL_terms hne h₁ h₂ d₀ (.letter l₁') (.letter l₂')
      obtain ⟨d₀', h₀'⟩ := step d₀s (by simp at hd; omega) C₁ Γ₁ Δ₁
      have hf₁'' : l₁' ∉ (⟨C + C₁, (.opAnd op A B, ℓ) ::ₘ (Γ + Γ₁),
          Δ + Δ₁⟩ : GBISeq P L).letters := by
        simpa only [Multiset.cons_add] using not_mem_letters_add hf₁'
      have hf₂'' : l₂' ∉ (⟨C + C₁, (.opAnd op A B, ℓ) ::ₘ (Γ + Γ₁),
          Δ + Δ₁⟩ : GBISeq P L).letters := by
        simpa only [Multiset.cons_add] using not_mem_letters_add hf₂'
      let d₀'' : GBIDeriv ⟨(.opApp op (.letter l₁') (.letter l₂'), ℓ) ::ₘ (C + C₁),
          (A, .letter l₁') ::ₘ (B, .letter l₂') ::ₘ (Γ + Γ₁), Δ + Δ₁⟩ :=
        d₀'.castSeq (Multiset.cons_add _ _ _) (by simp only [Multiset.cons_add]) rfl
      exact ⟨(GBIDerivGen.andL op hne' hf₁'' hf₂'' d₀'').castSeq
        rfl (Multiset.cons_add _ _ _).symm rfl, by dsimp only [d₀'']; simp at hd ⊢; omega⟩
    | aAndR d₁ d₂ =>
      obtain ⟨d₁', h₁'⟩ := step d₁ (by simp at hd; omega) C₁ Γ₁ Δ₁
      obtain ⟨d₂', h₂'⟩ := step d₂ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨(GBIDerivGen.aAndR
        (d₁'.castSeq (Multiset.cons_add _ _ _) rfl (Multiset.cons_add _ _ _))
        (d₂'.castSeq (Multiset.cons_add _ _ _) rfl (Multiset.cons_add _ _ _))).castSeq
        (Multiset.cons_add _ _ _).symm rfl (Multiset.cons_add _ _ _).symm, by simp at hd ⊢; omega⟩
    | mAndR d₁ d₂ =>
      obtain ⟨d₁', h₁'⟩ := step d₁ (by simp at hd; omega) C₁ Γ₁ Δ₁
      obtain ⟨d₂', h₂'⟩ := step d₂ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨(GBIDerivGen.mAndR
        (d₁'.castSeq (Multiset.cons_add _ _ _) rfl (by simp only [Multiset.cons_add]))
        (d₂'.castSeq (Multiset.cons_add _ _ _) rfl (by simp only [Multiset.cons_add]))).castSeq
        (Multiset.cons_add _ _ _).symm rfl (Multiset.cons_add _ _ _).symm, by simp at hd ⊢; omega⟩
    | aOrL d₁ d₂ =>
      obtain ⟨d₁', h₁'⟩ := step d₁ (by simp at hd; omega) C₁ Γ₁ Δ₁
      obtain ⟨d₂', h₂'⟩ := step d₂ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨(GBIDerivGen.aOrL (d₁'.castSeq rfl (Multiset.cons_add _ _ _) rfl)
        (d₂'.castSeq rfl (Multiset.cons_add _ _ _) rfl)).castSeq
        rfl (Multiset.cons_add _ _ _).symm rfl, by simp at hd ⊢; omega⟩
    | aOrR₁ d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨(GBIDerivGen.aOrR₁ (d₀'.castSeq rfl rfl (Multiset.cons_add _ _ _))).castSeq
        rfl rfl (Multiset.cons_add _ _ _).symm, by simp at hd ⊢; omega⟩
    | aOrR₂ d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨(GBIDerivGen.aOrR₂ (d₀'.castSeq rfl rfl (Multiset.cons_add _ _ _))).castSeq
        rfl rfl (Multiset.cons_add _ _ _).symm, by simp at hd ⊢; omega⟩
    | refl ℓ d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨.refl ℓ (d₀'.castSeq (Multiset.cons_add _ _ _) rfl rfl), by simp at hd ⊢; omega⟩
    | @trans C Γ Δ ℓ₀ ℓ₁ ℓ d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ Δ₁
      let d₀'' : GBIDeriv ⟨(ℓ₀, ℓ) ::ₘ (ℓ₀, ℓ₁) ::ₘ (ℓ₁, ℓ) ::ₘ (C + C₁),
          Γ + Γ₁, Δ + Δ₁⟩ :=
        d₀'.castSeq (by simp only [Multiset.cons_add]) rfl rfl
      exact ⟨(GBIDerivGen.trans d₀'').castSeq (by simp only [Multiset.cons_add]) rfl rfl,
        by dsimp only [d₀'']; simp at hd ⊢; omega⟩
    | idemA ℓ d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨.idemA ℓ (d₀'.castSeq (Multiset.cons_add _ _ _) rfl rfl), by simp at hd ⊢; omega⟩
    | unit₁ op ℓ d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨.unit₁ op ℓ (d₀'.castSeq (Multiset.cons_add _ _ _) rfl rfl), by simp at hd ⊢; omega⟩
    | unit₂ op ℓ d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨.unit₂ op ℓ (d₀'.castSeq (Multiset.cons_add _ _ _) rfl rfl), by simp at hd ⊢; omega⟩
    | exch op d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨(GBIDerivGen.exch op (d₀'.castSeq (Multiset.cons_add _ _ _) rfl rfl)).castSeq
        (Multiset.cons_add _ _ _).symm rfl rfl, by simp at hd ⊢; omega⟩
    | @assoc₁ op C Γ Δ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ l₀ h₀ d₀ =>
      let S₀ : GBISeq P L := ⟨(.opApp op ℓ₄ ℓ₃, ℓ₁) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩
      obtain ⟨l₀', hf₀'⟩ := (Set.Finite.union S₀.letters_finite
        (⟨C₁, Γ₁, Δ₁⟩ : GBISeq P L).letters_finite).exists_notMem
      obtain ⟨d₀s, h₀s⟩ := rename_assoc₁_term h₀ d₀ (.letter l₀')
      obtain ⟨d₀', h₀'⟩ := step d₀s (by simp at hd; omega) C₁ Γ₁ Δ₁
      have hf₀'' : l₀' ∉ (⟨(.opApp op ℓ₄ ℓ₃, ℓ₁) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ (C + C₁),
          Γ + Γ₁, Δ + Δ₁⟩ : GBISeq P L).letters := by
        simpa only [Multiset.cons_add] using not_mem_letters_add hf₀'
      let d₀'' : GBIDeriv ⟨(.opApp op ℓ₃ ℓ₂, .letter l₀') ::ₘ
          (.opApp op ℓ₄ (.letter l₀'), ℓ) ::ₘ (C + C₁), Γ + Γ₁, Δ + Δ₁⟩ :=
        d₀'.castSeq (by simp only [Multiset.cons_add]) rfl rfl
      exact ⟨(GBIDerivGen.assoc₁ op hf₀'' d₀'').castSeq (by simp only [Multiset.cons_add]) rfl rfl,
        by dsimp only [d₀'']; simp at hd ⊢; omega⟩
    | @assoc₂ op C Γ Δ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ l₀ h₀ d₀ =>
      let S₀ : GBISeq P L := ⟨(.opApp op ℓ₄ ℓ₃, ℓ₂) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩
      obtain ⟨l₀', hf₀'⟩ := (Set.Finite.union S₀.letters_finite
        (⟨C₁, Γ₁, Δ₁⟩ : GBISeq P L).letters_finite).exists_notMem
      obtain ⟨d₀s, h₀s⟩ := rename_assoc₂_term h₀ d₀ (.letter l₀')
      obtain ⟨d₀', h₀'⟩ := step d₀s (by simp at hd; omega) C₁ Γ₁ Δ₁
      have hf₀'' : l₀' ∉ (⟨(.opApp op ℓ₄ ℓ₃, ℓ₂) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ (C + C₁),
          Γ + Γ₁, Δ + Δ₁⟩ : GBISeq P L).letters := by
        simpa only [Multiset.cons_add] using not_mem_letters_add hf₀'
      let d₀'' : GBIDeriv ⟨(.opApp op ℓ₁ ℓ₄, .letter l₀') ::ₘ
          (.opApp op (.letter l₀') ℓ₃, ℓ) ::ₘ (C + C₁), Γ + Γ₁, Δ + Δ₁⟩ :=
        d₀'.castSeq (by simp only [Multiset.cons_add]) rfl rfl
      exact ⟨(GBIDerivGen.assoc₂ op hf₀'' d₀'').castSeq (by simp only [Multiset.cons_add]) rfl rfl,
        by dsimp only [d₀'']; simp at hd ⊢; omega⟩
    | projA₁ d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨(GBIDerivGen.projA₁ (d₀'.castSeq (by simp only [Multiset.cons_add]) rfl rfl)).castSeq
        (Multiset.cons_add _ _ _).symm rfl rfl, by simp at hd ⊢; omega⟩
    | projA₂ d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨(GBIDerivGen.projA₂ (d₀'.castSeq (by simp only [Multiset.cons_add]) rfl rfl)).castSeq
        (Multiset.cons_add _ _ _).symm rfl rfl, by simp at hd ⊢; omega⟩
    | projM₁ hside d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨(GBIDerivGen.projM₁ hside
        (d₀'.castSeq (by simp only [Multiset.cons_add]) rfl rfl)).castSeq
        (Multiset.cons_add _ _ _).symm rfl rfl, by simp at hd ⊢; omega⟩
    | projM₂ hside d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨(GBIDerivGen.projM₂ hside
        (d₀'.castSeq (by simp only [Multiset.cons_add]) rfl rfl)).castSeq
        (Multiset.cons_add _ _ _).symm rfl rfl, by simp at hd ⊢; omega⟩
    | projMAbs₁ habs d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨(GBIDerivGen.projMAbs₁ habs
        (d₀'.castSeq (by simp only [Multiset.cons_add]) rfl rfl)).castSeq
        (Multiset.cons_add _ _ _).symm rfl rfl, by simp at hd ⊢; omega⟩
    | projMAbs₂ habs d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨(GBIDerivGen.projMAbs₂ habs
        (d₀'.castSeq (by simp only [Multiset.cons_add]) rfl rfl)).castSeq
        (Multiset.cons_add _ _ _).symm rfl rfl, by simp at hd ⊢; omega⟩
    | @compat₁ op C Γ Δ ℓ₀ ℓ₁ ℓ₂ ℓ d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ Δ₁
      let d₀'' : GBIDeriv ⟨(.opApp op ℓ₀ ℓ₂, ℓ) ::ₘ (ℓ₀, ℓ₁) ::ₘ
          (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ (C + C₁), Γ + Γ₁, Δ + Δ₁⟩ :=
        d₀'.castSeq (by simp only [Multiset.cons_add]) rfl rfl
      exact ⟨(GBIDerivGen.compat₁ op d₀'').castSeq (by simp only [Multiset.cons_add]) rfl rfl,
        by dsimp only [d₀'']; simp at hd ⊢; omega⟩
    | @compat₂ op C Γ Δ ℓ₀ ℓ₁ ℓ₂ ℓ d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ Δ₁
      let d₀'' : GBIDeriv ⟨(.opApp op ℓ₁ ℓ₀, ℓ) ::ₘ (ℓ₀, ℓ₂) ::ₘ
          (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ (C + C₁), Γ + Γ₁, Δ + Δ₁⟩ :=
        d₀'.castSeq (by simp only [Multiset.cons_add]) rfl rfl
      exact ⟨(GBIDerivGen.compat₂ op d₀'').castSeq (by simp only [Multiset.cons_add]) rfl rfl,
        by dsimp only [d₀'']; simp at hd ⊢; omega⟩
    | kL d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨(GBIDerivGen.kL
        (d₀'.castSeq (Multiset.cons_add _ _ _) (Multiset.cons_add _ _ _) rfl)).castSeq
        (Multiset.cons_add _ _ _).symm (Multiset.cons_add _ _ _).symm rfl, by simp at hd ⊢; omega⟩
    | kR d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨(GBIDerivGen.kR
        (d₀'.castSeq (Multiset.cons_add _ _ _) rfl (Multiset.cons_add _ _ _))).castSeq
        (Multiset.cons_add _ _ _).symm rfl (Multiset.cons_add _ _ _).symm, by simp at hd ⊢; omega⟩
    | @wkL C' C'' Γ' Γ'' Δ d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) (C'' + C₁) (Γ'' + Γ₁) Δ₁
      exact ⟨d₀'.castSeq (by ac_rfl) (by ac_rfl) rfl, by simp at hd ⊢; omega⟩
    | @wkR C Γ Δ' Δ'' d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ (Δ'' + Δ₁)
      exact ⟨d₀'.castSeq rfl rfl (by ac_rfl), by simp at hd ⊢; omega⟩
    | @ctrL C' C'' Γ' Γ'' Δ d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨(GBIDerivGen.ctrL (C₀ := C' + C₁) (C₁ := C'') (Γ₀ := Γ' + Γ₁) (Γ₁ := Γ'')
        (d₀'.castSeq (by ac_rfl) (by ac_rfl) rfl)).castSeq
        (by ac_rfl) (by ac_rfl) rfl, by simp at hd ⊢; omega⟩
    | @ctrR C Γ Δ' Δ'' d₀ =>
      obtain ⟨d₀', h₀'⟩ := step d₀ (by simp at hd; omega) C₁ Γ₁ Δ₁
      exact ⟨(GBIDerivGen.ctrR (Δ₀ := Δ' + Δ₁) (Δ₁ := Δ'')
        (d₀'.castSeq rfl rfl (by ac_rfl))).castSeq
        rfl rfl (by ac_rfl), by simp at hd ⊢; omega⟩

/-- Height-preserving combined left/right weakening in repaired `GBI`. -/
theorem GBIDeriv.wk_height [Infinite L] {C₀ C₁ : Multiset (BILabel L × BILabel L)}
    {Γ₀ Γ₁ Δ₀ Δ₁ : Multiset (BIFormula P × BILabel L)} (d : GBIDeriv ⟨C₀, Γ₀, Δ₀⟩) :
    ∃ d' : GBIDeriv ⟨C₀ + C₁, Γ₀ + Γ₁, Δ₀ + Δ₁⟩, d'.height ≤ d.height :=
  wk_height_aux d.height d rfl C₁ Γ₁ Δ₁

/-- Contract a duplicate constraint already present in `C`. -/
theorem GBIDeriv.admit_cons_dup {C : Multiset (BILabel L × BILabel L)}
    {Γ Δ : Multiset (BIFormula P × BILabel L)} {c : BILabel L × BILabel L} (hc : c ∈ C)
    (d : GBIDeriv ⟨c ::ₘ C, Γ, Δ⟩) : Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) := by
  have ⟨_, _⟩ := multiset_ac (α := BILabel L × BILabel L)
  obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem hc
  exact ⟨(GBIDerivGen.ctrL (C₀ := C') (C₁ := {c}) (Γ₀ := Γ) (Γ₁ := 0)
    (d.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl) (by simp) rfl)).castSeq
    (by simp only [← Multiset.singleton_add]; ac_rfl) (by simp) rfl⟩

/-- Contract a duplicate antecedent formula already present in `Γ`. -/
theorem GBIDeriv.admit_ant_dup {C : Multiset (BILabel L × BILabel L)}
    {Γ Δ : Multiset (BIFormula P × BILabel L)} {f : BIFormula P × BILabel L} (hf : f ∈ Γ)
    (d : GBIDeriv ⟨C, f ::ₘ Γ, Δ⟩) : Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) := by
  have ⟨_, _⟩ := multiset_ac (α := BIFormula P × BILabel L)
  obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hf
  exact ⟨(GBIDerivGen.ctrL (C₀ := C) (C₁ := 0) (Γ₀ := Γ') (Γ₁ := {f})
    (d.castSeq (by simp) (by simp only [← Multiset.singleton_add]; ac_rfl) rfl)).castSeq
    (by simp) (by simp only [← Multiset.singleton_add]; ac_rfl) rfl⟩

/-- Contract a duplicate succedent formula already present in `Δ`. -/
theorem GBIDeriv.admit_suc_dup {C : Multiset (BILabel L × BILabel L)}
    {Γ Δ : Multiset (BIFormula P × BILabel L)} {f : BIFormula P × BILabel L} (hf : f ∈ Δ)
    (d : GBIDeriv ⟨C, Γ, f ::ₘ Δ⟩) : Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) := by
  have ⟨_, _⟩ := multiset_ac (α := BIFormula P × BILabel L)
  obtain ⟨Δ', rfl⟩ := Multiset.exists_cons_of_mem hf
  exact ⟨(GBIDerivGen.ctrR (Δ₀ := Δ') (Δ₁ := {f})
    (d.castSeq rfl rfl (by simp only [← Multiset.singleton_add]; ac_rfl))).castSeq
    rfl rfl (by simp only [← Multiset.singleton_add]; ac_rfl)⟩

/-- Admissible transitivity rule handling both distinct and coincident premise constraints. -/
theorem GBIDeriv.admit_trans {C : Multiset (BILabel L × BILabel L)}
    {Γ Δ : Multiset (BIFormula P × BILabel L)} {ℓ₀ ℓ₁ ℓ : BILabel L}
    (h₁ : (ℓ₀, ℓ₁) ∈ C) (h₂ : (ℓ₁, ℓ) ∈ C) (d : GBIDeriv ⟨(ℓ₀, ℓ) ::ₘ C, Γ, Δ⟩) :
    Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) := by
  obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem h₁
  rcases Multiset.mem_cons.mp h₂ with heq | h₂'
  · cases heq; exact GBIDeriv.admit_cons_dup (Multiset.mem_cons_self _ _) d
  · obtain ⟨C'', rfl⟩ := Multiset.exists_cons_of_mem h₂'
    exact ⟨.trans d⟩

/-- Eliminate a multiset of right-derived transitive constraints `M.map (ℓ₀, ·)` using
`(ℓ₀, ℓ₁) ∈ C` and `∀ ℓ ∈ M, (ℓ₁, ℓ) ∈ C`. -/
theorem GBIDeriv.admit_trans_right_map {C : Multiset (BILabel L × BILabel L)}
    {Γ Δ : Multiset (BIFormula P × BILabel L)} {ℓ₀ ℓ₁ : BILabel L}
    (h₁ : (ℓ₀, ℓ₁) ∈ C) (M : Multiset (BILabel L)) (h₂ : ∀ ℓ ∈ M, (ℓ₁, ℓ) ∈ C)
    (d : GBIDeriv ⟨M.map (ℓ₀, ·) + C, Γ, Δ⟩) : Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) := by
  induction M using Multiset.induction_on generalizing C with
  | empty => exact ⟨d.castSeq (by simp) rfl rfl⟩
  | cons a M' ih =>
    have h1' : (ℓ₀, ℓ₁) ∈ M'.map (ℓ₀, ·) + C := Multiset.mem_add.mpr (Or.inr h₁)
    have h2' : (ℓ₁, a) ∈ M'.map (ℓ₀, ·) + C :=
      Multiset.mem_add.mpr (Or.inr (h₂ a (Multiset.mem_cons_self _ _)))
    obtain ⟨d'⟩ := GBIDeriv.admit_trans h1' h2'
      (d.castSeq (by simp [Multiset.map_cons, Multiset.cons_add]) rfl rfl)
    exact ih h₁ (fun x hx ↦ h₂ x (Multiset.mem_cons_of_mem hx)) d'

/-- Eliminate a multiset of left-derived transitive constraints `M.map (·, ℓ₂)` using
`∀ ℓ ∈ M, (ℓ, ℓ₁) ∈ C` and `(ℓ₁, ℓ₂) ∈ C`. -/
theorem GBIDeriv.admit_trans_left_map {C : Multiset (BILabel L × BILabel L)}
    {Γ Δ : Multiset (BIFormula P × BILabel L)} {ℓ₁ ℓ₂ : BILabel L}
    (h₂ : (ℓ₁, ℓ₂) ∈ C) (M : Multiset (BILabel L)) (h₁ : ∀ ℓ ∈ M, (ℓ, ℓ₁) ∈ C)
    (d : GBIDeriv ⟨M.map (·, ℓ₂) + C, Γ, Δ⟩) : Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) := by
  induction M using Multiset.induction_on generalizing C with
  | empty => exact ⟨d.castSeq (by simp) rfl rfl⟩
  | cons a M' ih =>
    have h1' : (a, ℓ₁) ∈ M'.map (·, ℓ₂) + C :=
      Multiset.mem_add.mpr (Or.inr (h₁ a (Multiset.mem_cons_self _ _)))
    have h2' : (ℓ₁, ℓ₂) ∈ M'.map (·, ℓ₂) + C := Multiset.mem_add.mpr (Or.inr h₂)
    obtain ⟨d'⟩ := GBIDeriv.admit_trans h1' h2'
      (d.castSeq (by simp [Multiset.map_cons, Multiset.cons_add]) rfl rfl)
    exact ih h₂ (fun x hx ↦ h₁ x (Multiset.mem_cons_of_mem hx)) d'

/-- Admissible left-child bottom propagation through `opApp op ℓ₁ ℓ₂ ≤ ℓ` in repaired `GBI`. -/
theorem GBIDeriv.admit_bot_opApp₁ {op : BIOp} {C : Multiset (BILabel L × BILabel L)}
    {Γ Δ : Multiset (BIFormula P × BILabel L)} {ℓ₁ ℓ₂ ℓ : BILabel L}
    (hb : (.bot, ℓ₁) ∈ C) (happ : (.opApp op ℓ₁ ℓ₂, ℓ) ∈ C)
    (d : GBIDeriv ⟨(.bot, ℓ) ::ₘ C, Γ, Δ⟩) : Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) := by
  have ⟨_, _⟩ := multiset_ac (α := BILabel L × BILabel L)
  obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem hb
  rcases Multiset.mem_cons.mp happ with heq | happ'
  · cases op <;> cases heq
  · obtain ⟨C'', rfl⟩ := Multiset.exists_cons_of_mem happ'
    have dw : GBIDeriv ⟨(.bot, ℓ) ::ₘ (.opApp op .bot ℓ₂, ℓ) ::ₘ
        (.bot, ℓ₁) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C'', Γ, Δ⟩ :=
      (d.wkL (C₁ := {(.opApp op .bot ℓ₂, ℓ)}) (Γ₁ := 0)).castSeq
        (by simp only [← Multiset.singleton_add]; ac_rfl) (by simp) rfl
    have dp : GBIDeriv ⟨(.opApp op .bot ℓ₂, ℓ) ::ₘ
        (.bot, ℓ₁) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C'', Γ, Δ⟩ := by
      cases op
      · exact .projMAbs₁ rfl dw
      · exact .projA₁ dw
    exact ⟨.compat₁ op dp⟩

/-- Admissible right-child bottom propagation through `opApp op ℓ₁ ℓ₂ ≤ ℓ` in repaired `GBI`. -/
theorem GBIDeriv.admit_bot_opApp₂ {op : BIOp} {C : Multiset (BILabel L × BILabel L)}
    {Γ Δ : Multiset (BIFormula P × BILabel L)} {ℓ₁ ℓ₂ ℓ : BILabel L}
    (hb : (.bot, ℓ₂) ∈ C) (happ : (.opApp op ℓ₁ ℓ₂, ℓ) ∈ C)
    (d : GBIDeriv ⟨(.bot, ℓ) ::ₘ C, Γ, Δ⟩) : Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) := by
  have ⟨_, _⟩ := multiset_ac (α := BILabel L × BILabel L)
  obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem hb
  rcases Multiset.mem_cons.mp happ with heq | happ'
  · cases op <;> cases heq
  · obtain ⟨C'', rfl⟩ := Multiset.exists_cons_of_mem happ'
    have dw : GBIDeriv ⟨(.bot, ℓ) ::ₘ (.opApp op ℓ₁ .bot, ℓ) ::ₘ
        (.bot, ℓ₂) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C'', Γ, Δ⟩ :=
      (d.wkL (C₁ := {(.opApp op ℓ₁ .bot, ℓ)}) (Γ₁ := 0)).castSeq
        (by simp only [← Multiset.singleton_add]; ac_rfl) (by simp) rfl
    have dp : GBIDeriv ⟨(.opApp op ℓ₁ .bot, ℓ) ::ₘ
        (.bot, ℓ₂) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C'', Γ, Δ⟩ := by
      cases op
      · exact .projMAbs₂ rfl dw
      · exact .projA₂ dw
    exact ⟨.compat₂ op dp⟩

/-- Derive any sequent containing `(.bot, ℓ) ∈ C` and `(A, ℓ) ∈ Δ` by `aBotR`. -/
theorem GBIDeriv.aBotR_of_mem {C : Multiset (BILabel L × BILabel L)}
    {Γ Δ : Multiset (BIFormula P × BILabel L)} {ℓ : BILabel L} {A : BIFormula P}
    (hb : (.bot, ℓ) ∈ C) (hΔ : (A, ℓ) ∈ Δ) : Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) := by
  obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem hb
  obtain ⟨Δ', rfl⟩ := Multiset.exists_cons_of_mem hΔ
  exact ⟨.aBotR⟩

private lemma elim_bot_aux [Infinite L] :
    ∀ (n : ℕ) {C_bot C : Multiset (BILabel L × BILabel L)}
      {Γ_bot Γ Δ : Multiset (BIFormula P × BILabel L)}
      (d : GBIDeriv ⟨C_bot + C, Γ_bot + Γ, Δ⟩), d.height = n →
      (∀ c ∈ C_bot, (.bot, c.2) ∈ C) → (∀ f ∈ Γ_bot, (.bot, f.2) ∈ C) →
      Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) := by
  have ⟨_, _⟩ := multiset_ac (α := BILabel L × BILabel L)
  have ⟨_, _⟩ := multiset_ac (α := BIFormula P × BILabel L)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C_bot C Γ_bot Γ Δ d hd hCb hΓb
    have rec_step : ∀ {Cb' C' : Multiset (BILabel L × BILabel L)}
        {Γb' Γ' Δ' : Multiset (BIFormula P × BILabel L)}
        (d₀ : GBIDeriv ⟨Cb' + C', Γb' + Γ', Δ'⟩), d₀.height < n →
        (∀ c ∈ Cb', (.bot, c.2) ∈ C') → (∀ f ∈ Γb', (.bot, f.2) ∈ C') →
        Nonempty (GBIDeriv ⟨C', Γ', Δ'⟩) :=
      fun d₀ hlt h1 h2 ↦ ih d₀.height hlt d₀ rfl h1 h2
    have hCb_cons : ∀ (c₀ : BILabel L × BILabel L), ∀ c ∈ C_bot, (.bot, c.2) ∈ c₀ ::ₘ C :=
      fun c₀ c hc ↦ Multiset.mem_cons_of_mem (hCb c hc)
    have hΓb_cons : ∀ (c₀ : BILabel L × BILabel L), ∀ f ∈ Γ_bot, (.bot, f.2) ∈ c₀ ::ₘ C :=
      fun c₀ f hf ↦ Multiset.mem_cons_of_mem (hΓb f hf)
    have elim_proj : ∀ {c_p c_c : BILabel L × BILabel L} {C' : Multiset (BILabel L × BILabel L)}
        {Γ' : Multiset (BIFormula P × BILabel L)},
        C_bot + C = c_c ::ₘ C' → Γ_bot + Γ = Γ' →
        ∀ (d₀ : GBIDeriv ⟨c_p ::ₘ c_c ::ₘ C', Γ', Δ⟩), c_p.2 = c_c.2 → d₀.height < n →
        (∀ {C'' : Multiset (BILabel L × BILabel L)},
          GBIDeriv ⟨c_p ::ₘ c_c ::ₘ C'', Γ, Δ⟩ → GBIDeriv ⟨c_c ::ₘ C'', Γ, Δ⟩) →
        Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) := by
      intro c_p c_c C' Γ' hC hΓ d₀ h2 hlt mk
      rcases multiset_mem_add_split hC with ⟨Cb', rfl, rfl⟩ | ⟨C'', rfl, rfl⟩
      · exact rec_step (Cb' := c_p ::ₘ c_c ::ₘ Cb') (C' := C) (Γb' := Γ_bot) (Γ' := Γ)
          (d₀.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl) hΓ.symm rfl)
          (by simpa only [GBIDerivGen.height_castSeq] using hlt)
          (fun c hc ↦ (Multiset.mem_cons.mp hc).elim
            (fun h ↦ by subst h; rw [h2]; exact hCb c_c (Multiset.mem_cons_self _ _)) (hCb c)) hΓb
      · obtain ⟨d'⟩ := rec_step (Cb' := C_bot) (C' := c_p ::ₘ c_c ::ₘ C'')
          (Γb' := Γ_bot) (Γ' := Γ)
          (d₀.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl) hΓ.symm rfl)
          (by simpa only [GBIDerivGen.height_castSeq] using hlt)
          (hCb_cons _) (hΓb_cons _)
        exact ⟨mk d'⟩
    generalize hS : (⟨C_bot + C, Γ_bot + Γ, Δ⟩ : GBISeq P L) = S at d hd
    cases d with
    | @aBotR C' Γ' Δ' ℓ A =>
      obtain ⟨hC, _, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      have hb : (.bot, ℓ) ∈ C := by
        rcases multiset_mem_add_split hC with ⟨_, h1, _⟩ | ⟨_, h2, _⟩
        · exact hCb (.bot, ℓ) (h1 ▸ Multiset.mem_cons_self _ _)
        · exact h2 ▸ Multiset.mem_cons_self _ _
      exact GBIDeriv.aBotR_of_mem hb (Multiset.mem_cons_self _ _)
    | @id C' Γ' Δ' ℓ A =>
      obtain ⟨_, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      rcases multiset_mem_add_split hΓ with ⟨_, h1, _⟩ | ⟨Γ'', rfl, _⟩
      · exact GBIDeriv.aBotR_of_mem (hΓb (A, ℓ) (h1 ▸ Multiset.mem_cons_self _ _))
          (Multiset.mem_cons_self _ _)
      · exact ⟨.id⟩
    | @mTopR C' Γ' Δ' ℓ =>
      obtain ⟨hC, _, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      rcases multiset_mem_add_split hC with ⟨_, h1, _⟩ | ⟨C'', rfl, _⟩
      · exact GBIDeriv.aBotR_of_mem (hCb (.mUnit, ℓ) (h1 ▸ Multiset.mem_cons_self _ _))
          (Multiset.mem_cons_self _ _)
      · exact ⟨.mTopR⟩
    | @aTopR C' Γ' Δ' ℓ =>
      obtain ⟨hC, _, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      rcases multiset_mem_add_split hC with ⟨_, h1, _⟩ | ⟨C'', rfl, _⟩
      · exact GBIDeriv.aBotR_of_mem (hCb (.aUnit, ℓ) (h1 ▸ Multiset.mem_cons_self _ _))
          (Multiset.mem_cons_self _ _)
      · exact ⟨.aTopR⟩
    | @aBotL C' Γ' Δ' ℓ d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      rcases multiset_mem_add_split hΓ with ⟨Γb', rfl, rfl⟩ | ⟨Γ'', rfl, rfl⟩
      · exact rec_step (d₀.castSeq (by rw [← hC, Multiset.cons_add]) rfl rfl)
          (by simp at hd ⊢; omega)
          (fun c hc ↦ by
            rcases Multiset.mem_cons.mp hc with rfl | hc'
            · exact hΓb (.aBot, ℓ) (Multiset.mem_cons_self _ _)
            · exact hCb c hc')
          (fun f hf ↦ hΓb f (Multiset.mem_cons_of_mem hf))
      · obtain ⟨d'⟩ := rec_step (d₀.castSeq (by rw [← hC, Multiset.add_cons]) rfl rfl)
          (by simp at hd ⊢; omega) (hCb_cons _) (hΓb_cons _)
        exact ⟨.aBotL d'⟩
    | @mTopL C' Γ' Δ' ℓ d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      rcases multiset_mem_add_split hΓ with ⟨Γb', rfl, rfl⟩ | ⟨Γ'', rfl, rfl⟩
      · exact rec_step (d₀.castSeq (by rw [← hC, Multiset.cons_add]) rfl rfl)
          (by simp at hd ⊢; omega)
          (fun c hc ↦ by
            rcases Multiset.mem_cons.mp hc with rfl | hc'
            · exact hΓb (.mTop, ℓ) (Multiset.mem_cons_self _ _)
            · exact hCb c hc')
          (fun f hf ↦ hΓb f (Multiset.mem_cons_of_mem hf))
      · obtain ⟨d'⟩ := rec_step (d₀.castSeq (by rw [← hC, Multiset.add_cons]) rfl rfl)
          (by simp at hd ⊢; omega) (hCb_cons _) (hΓb_cons _)
        exact ⟨.mTopL d'⟩
    | @aTopL C' Γ' Δ' ℓ d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      rcases multiset_mem_add_split hΓ with ⟨Γb', rfl, rfl⟩ | ⟨Γ'', rfl, rfl⟩
      · exact rec_step (d₀.castSeq (by rw [← hC, Multiset.cons_add]) rfl rfl)
          (by simp at hd ⊢; omega)
          (fun c hc ↦ by
            rcases Multiset.mem_cons.mp hc with rfl | hc'
            · exact hΓb (.aTop, ℓ) (Multiset.mem_cons_self _ _)
            · exact hCb c hc')
          (fun f hf ↦ hΓb f (Multiset.mem_cons_of_mem hf))
      · obtain ⟨d'⟩ := rec_step (d₀.castSeq (by rw [← hC, Multiset.add_cons]) rfl rfl)
          (by simp at hd ⊢; omega) (hCb_cons _) (hΓb_cons _)
        exact ⟨.aTopL d'⟩
    | @impL op C' Γ' Δ' ℓ ℓ₁ ℓ₂ A B d₁ d₂ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      rcases multiset_mem_add_split hC with ⟨Cb', rfl, rfl⟩ | ⟨C'', rfl, rfl⟩
      · have hbot2 : (.bot, ℓ₂) ∈ C := hCb (_, ℓ₂) (Multiset.mem_cons_self _ _)
        exact rec_step (Cb' := (.opApp op ℓ ℓ₁, ℓ₂) ::ₘ Cb') (C' := C)
          (Γb' := (B, ℓ₂) ::ₘ Γ_bot) (Γ' := Γ)
          (d₂.castSeq (Multiset.cons_add _ _ _).symm
            (by rw [Multiset.cons_swap, ← hΓ, Multiset.cons_add]) rfl)
          (by simp at hd ⊢; omega) hCb
          (fun f hf ↦ by
            rcases Multiset.mem_cons.mp hf with rfl | hf'
            · exact hbot2
            · exact hΓb f hf')
      · rcases multiset_mem_add_split hΓ with ⟨Γb', rfl, rfl⟩ | ⟨Γ'', rfl, rfl⟩
        · have hbotℓ : (.bot, ℓ) ∈ (.opApp op ℓ ℓ₁, ℓ₂) ::ₘ C'' :=
            hΓb (_, ℓ) (Multiset.mem_cons_self _ _)
          obtain ⟨d₂w, h₂w⟩ := GBIDeriv.wk_height d₂ (C₁ := {(.bot, ℓ₂)}) (Γ₁ := 0) (Δ₁ := 0)
          obtain ⟨d'⟩ := rec_step (Cb' := C_bot) (C' := (.bot, ℓ₂) ::ₘ (.opApp op ℓ ℓ₁, ℓ₂) ::ₘ C'')
            (Γb' := (B, ℓ₂) ::ₘ (.opImp op A B, ℓ) ::ₘ Γb') (Γ' := Γ)
            (d₂w.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl)
              (by simp only [Multiset.add_zero, ← Multiset.singleton_add]; ac_rfl)
              (Multiset.add_zero Δ))
            (by simp at hd ⊢; omega) (hCb_cons _)
            (fun f hf ↦ by
              rcases Multiset.mem_cons.mp hf with rfl | hf'
              · exact Multiset.mem_cons_self _ _
              · exact Multiset.mem_cons_of_mem (hΓb f hf'))
          exact GBIDeriv.admit_bot_opApp₁ hbotℓ (Multiset.mem_cons_self _ _) d'
        · obtain ⟨d₁'⟩ := rec_step (Cb' := C_bot) (C' := (.opApp op ℓ ℓ₁, ℓ₂) ::ₘ C'')
            (Γb' := Γ_bot) (Γ' := (.opImp op A B, ℓ) ::ₘ Γ'')
            (d₁.castSeq (Multiset.add_cons _ _ _).symm (Multiset.add_cons _ _ _).symm rfl)
            (by simp at hd ⊢; omega) hCb hΓb
          obtain ⟨d₂'⟩ := rec_step (Cb' := C_bot) (C' := (.opApp op ℓ ℓ₁, ℓ₂) ::ₘ C'')
            (Γb' := Γ_bot) (Γ' := (.opImp op A B, ℓ) ::ₘ (B, ℓ₂) ::ₘ Γ'')
            (d₂.castSeq (Multiset.add_cons _ _ _).symm
              (by simp only [← Multiset.singleton_add]; ac_rfl) rfl)
            (by simp at hd ⊢; omega) hCb hΓb
          exact ⟨.impL op d₁' d₂'⟩
    | @impR op C' Γ' Δ' ℓ A B l₁ l₂ hne h₁ h₂ d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      have h1' : l₁ ∉ (⟨C, Γ, (.opImp op A B, ℓ) ::ₘ Δ'⟩ : GBISeq P L).letters :=
        not_mem_letters_of_sub (fun c hc ↦ hC ▸ Multiset.mem_add.mpr (Or.inr hc))
          (fun f hf ↦ hΓ ▸ Multiset.mem_add.mpr (Or.inr hf)) (fun _ h ↦ h) h₁
      have h2' : l₂ ∉ (⟨C, Γ, (.opImp op A B, ℓ) ::ₘ Δ'⟩ : GBISeq P L).letters :=
        not_mem_letters_of_sub (fun c hc ↦ hC ▸ Multiset.mem_add.mpr (Or.inr hc))
          (fun f hf ↦ hΓ ▸ Multiset.mem_add.mpr (Or.inr hf)) (fun _ h ↦ h) h₂
      obtain ⟨d'⟩ := rec_step
        (d₀.castSeq (by rw [← hC, Multiset.add_cons]) (by rw [← hΓ, Multiset.add_cons]) rfl)
        (by simp at hd ⊢; omega) (hCb_cons _) (hΓb_cons _)
      exact ⟨.impR op hne h1' h2' d'⟩
    | @andL op C' Γ' Δ' ℓ A B l₁ l₂ hne h₁ h₂ d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      rcases multiset_mem_add_split hΓ with ⟨Γb', rfl, rfl⟩ | ⟨Γ'', rfl, rfl⟩
      · have hbotℓ : (.bot, ℓ) ∈ C := hΓb (_, ℓ) (Multiset.mem_cons_self _ _)
        obtain ⟨d₀s, h₀s⟩ := rename_andL_terms hne h₁ h₂ d₀ .bot .bot
        obtain ⟨d₀w, h₀w⟩ := GBIDeriv.wk_height d₀s (C₁ := {(.bot, .bot)}) (Γ₁ := 0) (Δ₁ := 0)
        obtain ⟨d'⟩ := rec_step (Cb' := (.opApp op .bot .bot, ℓ) ::ₘ C_bot)
          (C' := (.bot, .bot) ::ₘ C) (Γb' := (A, .bot) ::ₘ (B, .bot) ::ₘ Γb') (Γ' := Γ)
          (d₀w.castSeq (by rw [← hC]; simp only [← Multiset.singleton_add]; ac_rfl)
            (by simp only [Multiset.add_zero, Multiset.cons_add]) (Multiset.add_zero Δ))
          (by simp at hd ⊢; omega)
          (fun c hc ↦ by
            rcases Multiset.mem_cons.mp hc with rfl | hc'
            · exact Multiset.mem_cons_of_mem hbotℓ
            · exact Multiset.mem_cons_of_mem (hCb c hc'))
          (fun f hf ↦ by
            rcases Multiset.mem_cons.mp hf with rfl | hf'
            · exact Multiset.mem_cons_self _ _
            · rcases Multiset.mem_cons.mp hf' with rfl | hf''
              · exact Multiset.mem_cons_self _ _
              · exact Multiset.mem_cons_of_mem (hΓb f (Multiset.mem_cons_of_mem hf'')))
        exact ⟨.refl .bot d'⟩
      · have h1' : l₁ ∉ (⟨C, (.opAnd op A B, ℓ) ::ₘ Γ'', Δ⟩ : GBISeq P L).letters :=
          not_mem_letters_of_sub (fun c hc ↦ hC ▸ Multiset.mem_add.mpr (Or.inr hc))
            (fun f hf ↦ by
              rcases Multiset.mem_cons.mp hf with rfl | hf'
              · exact Multiset.mem_cons_self _ _
              · exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hf')))
            (fun _ h ↦ h) h₁
        have h2' : l₂ ∉ (⟨C, (.opAnd op A B, ℓ) ::ₘ Γ'', Δ⟩ : GBISeq P L).letters :=
          not_mem_letters_of_sub (fun c hc ↦ hC ▸ Multiset.mem_add.mpr (Or.inr hc))
            (fun f hf ↦ by
              rcases Multiset.mem_cons.mp hf with rfl | hf'
              · exact Multiset.mem_cons_self _ _
              · exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hf')))
            (fun _ h ↦ h) h₂
        obtain ⟨d'⟩ := rec_step (Cb' := C_bot)
          (C' := (.opApp op (.letter l₁) (.letter l₂), ℓ) ::ₘ C) (Γb' := Γ_bot)
          (Γ' := (A, .letter l₁) ::ₘ (B, .letter l₂) ::ₘ Γ'')
          (d₀.castSeq (by rw [← hC, Multiset.add_cons])
            (by simp only [← Multiset.singleton_add]; ac_rfl) rfl)
          (by simp at hd ⊢; omega) (hCb_cons _) (hΓb_cons _)
        exact ⟨.andL op hne h1' h2' d'⟩
    | @aAndR C' Γ' Δ' ℓ ℓ₁ ℓ₂ A B d₁ d₂ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      rcases multiset_mem_add_split hC with ⟨_, h1, _⟩ | ⟨C'', rfl, rfl⟩
      · exact GBIDeriv.aBotR_of_mem (hCb (_, ℓ) (h1 ▸ Multiset.mem_cons_self _ _))
          (Multiset.mem_cons_self _ _)
      · obtain ⟨d₁'⟩ := rec_step (Cb' := C_bot) (C' := (.aApp ℓ₁ ℓ₂, ℓ) ::ₘ C'')
          (Γb' := Γ_bot) (Γ' := Γ)
          (d₁.castSeq (Multiset.add_cons _ _ _).symm hΓ.symm rfl)
          (by simp at hd ⊢; omega) hCb hΓb
        obtain ⟨d₂'⟩ := rec_step (Cb' := C_bot) (C' := (.aApp ℓ₁ ℓ₂, ℓ) ::ₘ C'')
          (Γb' := Γ_bot) (Γ' := Γ)
          (d₂.castSeq (Multiset.add_cons _ _ _).symm hΓ.symm rfl)
          (by simp at hd ⊢; omega) hCb hΓb
        exact ⟨.aAndR d₁' d₂'⟩
    | @mAndR C' Γ' Δ' ℓ ℓ₁ ℓ₂ A B d₁ d₂ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      rcases multiset_mem_add_split hC with ⟨_, h1, _⟩ | ⟨C'', rfl, rfl⟩
      · exact GBIDeriv.aBotR_of_mem (hCb (_, ℓ) (h1 ▸ Multiset.mem_cons_self _ _))
          (Multiset.mem_cons_self _ _)
      · obtain ⟨d₁'⟩ := rec_step (Cb' := C_bot) (C' := (.mApp ℓ₁ ℓ₂, ℓ) ::ₘ C'')
          (Γb' := Γ_bot) (Γ' := Γ)
          (d₁.castSeq (Multiset.add_cons _ _ _).symm hΓ.symm rfl)
          (by simp at hd ⊢; omega) hCb hΓb
        obtain ⟨d₂'⟩ := rec_step (Cb' := C_bot) (C' := (.mApp ℓ₁ ℓ₂, ℓ) ::ₘ C'')
          (Γb' := Γ_bot) (Γ' := Γ)
          (d₂.castSeq (Multiset.add_cons _ _ _).symm hΓ.symm rfl)
          (by simp at hd ⊢; omega) hCb hΓb
        exact ⟨.mAndR d₁' d₂'⟩
    | @aOrL C' Γ' Δ' ℓ A B d₁ d₂ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      rcases multiset_mem_add_split hΓ with ⟨Γb', rfl, rfl⟩ | ⟨Γ'', rfl, rfl⟩
      · exact rec_step (Cb' := C_bot) (C' := C) (Γb' := (A, ℓ) ::ₘ Γb') (Γ' := Γ)
          (d₁.castSeq hC.symm (Multiset.cons_add _ _ _).symm rfl)
          (by simp at hd ⊢; omega) hCb
          (fun f hf ↦ by
            rcases Multiset.mem_cons.mp hf with rfl | hf'
            · exact hΓb (.aOr A B, ℓ) (Multiset.mem_cons_self _ _)
            · exact hΓb f (Multiset.mem_cons_of_mem hf'))
      · obtain ⟨d₁'⟩ := rec_step (Cb' := C_bot) (C' := C) (Γb' := Γ_bot) (Γ' := (A, ℓ) ::ₘ Γ'')
          (d₁.castSeq hC.symm (Multiset.add_cons _ _ _).symm rfl)
          (by simp at hd ⊢; omega) hCb hΓb
        obtain ⟨d₂'⟩ := rec_step (Cb' := C_bot) (C' := C) (Γb' := Γ_bot) (Γ' := (B, ℓ) ::ₘ Γ'')
          (d₂.castSeq hC.symm (Multiset.add_cons _ _ _).symm rfl)
          (by simp at hd ⊢; omega) hCb hΓb
        exact ⟨.aOrL d₁' d₂'⟩
    | @aOrR₁ C' Γ' Δ' ℓ A B d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      obtain ⟨d'⟩ := rec_step (d₀.castSeq hC.symm hΓ.symm rfl) (by simp at hd ⊢; omega) hCb hΓb
      exact ⟨.aOrR₁ d'⟩
    | @aOrR₂ C' Γ' Δ' ℓ A B d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      obtain ⟨d'⟩ := rec_step (d₀.castSeq hC.symm hΓ.symm rfl) (by simp at hd ⊢; omega) hCb hΓb
      exact ⟨.aOrR₂ d'⟩
    | @refl C' Γ' Δ' ℓ d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      obtain ⟨d'⟩ := rec_step (d₀.castSeq (by rw [← hC, Multiset.add_cons]) hΓ.symm rfl)
        (by simp at hd ⊢; omega) (hCb_cons _) (hΓb_cons _)
      exact ⟨.refl ℓ d'⟩
    | @trans C' Γ' Δ' ℓ₀ ℓ₁ ℓ d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      rcases multiset_mem_add_split hC with ⟨Cb₁, rfl, hR⟩ | ⟨C₁, rfl, hR⟩
      · rcases multiset_mem_add_split hR.symm with ⟨Cb₂, rfl, rfl⟩ | ⟨C₂, rfl, rfl⟩
        · exact rec_step (Cb' := (ℓ₀, ℓ) ::ₘ (ℓ₀, ℓ₁) ::ₘ (ℓ₁, ℓ) ::ₘ Cb₂) (C' := C)
            (Γb' := Γ_bot) (Γ' := Γ)
            (d₀.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl) hΓ.symm rfl)
            (by simp at hd ⊢; omega)
            (fun c hc ↦ by
              rcases Multiset.mem_cons.mp hc with rfl | hc'
              · exact hCb (ℓ₁, ℓ) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
              · exact hCb c hc') hΓb
        · have hb1 : (.bot, ℓ₁) ∈ (ℓ₁, ℓ) ::ₘ C₂ := hCb (ℓ₀, ℓ₁) (Multiset.mem_cons_self _ _)
          obtain ⟨d₀w, h₀w⟩ := GBIDeriv.wk_height d₀ (C₁ := {(.bot, ℓ)}) (Γ₁ := 0) (Δ₁ := 0)
          obtain ⟨d'⟩ := rec_step (Cb' := (ℓ₀, ℓ) ::ₘ (ℓ₀, ℓ₁) ::ₘ Cb₁)
            (C' := (.bot, ℓ) ::ₘ (ℓ₁, ℓ) ::ₘ C₂) (Γb' := Γ_bot) (Γ' := Γ)
            (d₀w.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl)
              (by simp [hΓ.symm]) (Multiset.add_zero Δ))
            (by simp at hd ⊢; omega)
            (fun c hc ↦ by
              rcases Multiset.mem_cons.mp hc with rfl | hc'
              · exact Multiset.mem_cons_self _ _
              · exact Multiset.mem_cons_of_mem (hCb c hc')) (hΓb_cons _)
          exact GBIDeriv.admit_trans hb1 (Multiset.mem_cons_self _ _) d'
      · rcases multiset_mem_add_split hR.symm with ⟨Cb₂, rfl, rfl⟩ | ⟨C₂, rfl, rfl⟩
        · exact rec_step (Cb' := (ℓ₀, ℓ) ::ₘ (ℓ₁, ℓ) ::ₘ Cb₂) (C' := (ℓ₀, ℓ₁) ::ₘ C₁)
            (Γb' := Γ_bot) (Γ' := Γ)
            (d₀.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl) hΓ.symm rfl)
            (by simp at hd ⊢; omega)
            (fun c hc ↦ by
              rcases Multiset.mem_cons.mp hc with rfl | hc'
              · exact hCb (ℓ₁, ℓ) (Multiset.mem_cons_self _ _)
              · exact hCb c hc') hΓb
        · obtain ⟨d'⟩ := rec_step (Cb' := C_bot)
            (C' := (ℓ₀, ℓ) ::ₘ (ℓ₀, ℓ₁) ::ₘ (ℓ₁, ℓ) ::ₘ C₂) (Γb' := Γ_bot) (Γ' := Γ)
            (d₀.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl) hΓ.symm rfl)
            (by simp at hd ⊢; omega) (hCb_cons _) (hΓb_cons _)
          exact ⟨.trans d'⟩
    | @idemA C' Γ' Δ' ℓ d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      obtain ⟨d'⟩ := rec_step (d₀.castSeq (by rw [← hC, Multiset.add_cons]) hΓ.symm rfl)
        (by simp at hd ⊢; omega) (hCb_cons _) (hΓb_cons _)
      exact ⟨.idemA ℓ d'⟩
    | @unit₁ op C' Γ' Δ' ℓ d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      obtain ⟨d'⟩ := rec_step (d₀.castSeq (by rw [← hC, Multiset.add_cons]) hΓ.symm rfl)
        (by simp at hd ⊢; omega) (hCb_cons _) (hΓb_cons _)
      exact ⟨.unit₁ op ℓ d'⟩
    | @unit₂ op C' Γ' Δ' ℓ d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      obtain ⟨d'⟩ := rec_step (d₀.castSeq (by rw [← hC, Multiset.add_cons]) hΓ.symm rfl)
        (by simp at hd ⊢; omega) (hCb_cons _) (hΓb_cons _)
      exact ⟨.unit₂ op ℓ d'⟩
    | @exch op C' Γ' Δ' ℓ₁ ℓ₂ ℓ d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      rcases multiset_mem_add_split hC with ⟨Cb', rfl, rfl⟩ | ⟨C'', rfl, rfl⟩
      · exact rec_step (Cb' := (.opApp op ℓ₂ ℓ₁, ℓ) ::ₘ Cb') (C' := C) (Γb' := Γ_bot) (Γ' := Γ)
          (d₀.castSeq (Multiset.cons_add _ _ _).symm hΓ.symm rfl)
          (by simp at hd ⊢; omega)
          (fun c hc ↦ by
            rcases Multiset.mem_cons.mp hc with rfl | hc'
            · exact hCb (.opApp op ℓ₁ ℓ₂, ℓ) (Multiset.mem_cons_self _ _)
            · exact hCb c (Multiset.mem_cons_of_mem hc')) hΓb
      · obtain ⟨d'⟩ := rec_step (Cb' := C_bot) (C' := (.opApp op ℓ₂ ℓ₁, ℓ) ::ₘ C'')
          (Γb' := Γ_bot) (Γ' := Γ)
          (d₀.castSeq (Multiset.add_cons _ _ _).symm hΓ.symm rfl)
          (by simp at hd ⊢; omega)
          (fun c hc ↦ by
            have h := hCb c hc
            rcases Multiset.mem_cons.mp h with heq | h'
            · cases op <;> cases heq
            · exact Multiset.mem_cons_of_mem h')
          (fun f hf ↦ by
            have h := hΓb f hf
            rcases Multiset.mem_cons.mp h with heq | h'
            · cases op <;> cases heq
            · exact Multiset.mem_cons_of_mem h')
        exact ⟨.exch op d'⟩
    | @assoc₁ op C' Γ' Δ' ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ l₀ h₀ d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      rcases multiset_mem_add_split hC with ⟨Cb₁, rfl, hR⟩ | ⟨C₁, rfl, hR⟩
      · rcases multiset_mem_add_split hR.symm with ⟨Cb₂, rfl, rfl⟩ | ⟨C₂, rfl, rfl⟩
        · have hbℓ : (.bot, ℓ) ∈ C :=
            hCb (_, ℓ) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
          obtain ⟨d₀s, h₀s⟩ := rename_assoc₁_term h₀ d₀ .bot
          obtain ⟨d₀w, h₀w⟩ := GBIDeriv.wk_height d₀s (C₁ := {(.bot, .bot)}) (Γ₁ := 0) (Δ₁ := 0)
          obtain ⟨d'⟩ := rec_step
            (Cb' := (.opApp op ℓ₃ ℓ₂, .bot) ::ₘ (.opApp op ℓ₄ .bot, ℓ) ::ₘ Cb₂)
            (C' := (.bot, .bot) ::ₘ C) (Γb' := Γ_bot) (Γ' := Γ)
            (d₀w.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl)
              (by simp [hΓ.symm]) (Multiset.add_zero Δ))
            (by simp at hd ⊢; omega)
            (fun c hc ↦ by
              rcases Multiset.mem_cons.mp hc with rfl | hc'
              · exact Multiset.mem_cons_self _ _
              · rcases Multiset.mem_cons.mp hc' with rfl | hc''
                · exact Multiset.mem_cons_of_mem hbℓ
                · exact Multiset.mem_cons_of_mem
                    (hCb c (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc''))))
            (hΓb_cons _)
          exact ⟨.refl .bot d'⟩
        · have hb1 : (.bot, ℓ₁) ∈ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C₂ :=
            hCb (_, ℓ₁) (Multiset.mem_cons_self _ _)
          obtain ⟨d₀s, h₀s⟩ := rename_assoc₁_term h₀ d₀ .bot
          obtain ⟨d₀w, h₀w⟩ := GBIDeriv.wk_height d₀s
            (C₁ := {(.bot, .bot), (.bot, ℓ), (.opApp op ℓ₁ ℓ₂, ℓ)}) (Γ₁ := 0) (Δ₁ := 0)
          obtain ⟨d'⟩ := rec_step
            (Cb' := (.opApp op ℓ₃ ℓ₂, .bot) ::ₘ (.opApp op ℓ₄ .bot, ℓ) ::ₘ Cb₁)
            (C' := (.bot, .bot) ::ₘ (.bot, ℓ) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C₂)
            (Γb' := Γ_bot) (Γ' := Γ)
            (d₀w.castSeq
              (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
              (by simp [hΓ.symm]) (Multiset.add_zero Δ))
            (by simp at hd ⊢; omega)
            (fun c hc ↦ by
              rcases Multiset.mem_cons.mp hc with rfl | hc'
              · exact Multiset.mem_cons_self _ _
              · rcases Multiset.mem_cons.mp hc' with rfl | hc''
                · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
                · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
                    (hCb c (Multiset.mem_cons_of_mem hc''))))
            (fun f hf ↦ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (hΓb f hf)))
          exact GBIDeriv.admit_bot_opApp₁ hb1 (Multiset.mem_cons_self _ _) (.refl .bot d')
      · rcases multiset_mem_add_split hR.symm with ⟨Cb₂, rfl, rfl⟩ | ⟨C₂, rfl, rfl⟩
        · have hbℓ : (.bot, ℓ) ∈ (.opApp op ℓ₄ ℓ₃, ℓ₁) ::ₘ C₁ :=
            hCb (_, ℓ) (Multiset.mem_cons_self _ _)
          obtain ⟨d₀s, h₀s⟩ := rename_assoc₁_term h₀ d₀ .bot
          obtain ⟨d₀w, h₀w⟩ := GBIDeriv.wk_height d₀s
            (C₁ := {(.bot, .bot), (.opApp op ℓ₄ ℓ₃, ℓ₁)}) (Γ₁ := 0) (Δ₁ := 0)
          obtain ⟨d'⟩ := rec_step
            (Cb' := (.opApp op ℓ₃ ℓ₂, .bot) ::ₘ (.opApp op ℓ₄ .bot, ℓ) ::ₘ Cb₂)
            (C' := (.bot, .bot) ::ₘ (.opApp op ℓ₄ ℓ₃, ℓ₁) ::ₘ C₁)
            (Γb' := Γ_bot) (Γ' := Γ)
            (d₀w.castSeq
              (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
              (by simp [hΓ.symm]) (Multiset.add_zero Δ))
            (by simp at hd ⊢; omega)
            (fun c hc ↦ by
              rcases Multiset.mem_cons.mp hc with rfl | hc'
              · exact Multiset.mem_cons_self _ _
              · rcases Multiset.mem_cons.mp hc' with rfl | hc''
                · exact Multiset.mem_cons_of_mem hbℓ
                · exact Multiset.mem_cons_of_mem (hCb c (Multiset.mem_cons_of_mem hc'')))
            (hΓb_cons _)
          exact ⟨.refl .bot d'⟩
        · have h0' : l₀ ∉ (⟨(.opApp op ℓ₄ ℓ₃, ℓ₁) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C₂,
              Γ, Δ⟩ : GBISeq P L).letters :=
            not_mem_letters_of_sub (fun c hc ↦ by
              rcases Multiset.mem_cons.mp hc with rfl | hc'
              · exact Multiset.mem_cons_self _ _
              · rcases Multiset.mem_cons.mp hc' with rfl | hc''
                · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
                · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
                    (Multiset.mem_add.mpr (Or.inr hc''))))
              (fun f hf ↦ hΓ ▸ Multiset.mem_add.mpr (Or.inr hf)) (fun _ h ↦ h) h₀
          obtain ⟨d'⟩ := rec_step (Cb' := C_bot)
            (C' := (.opApp op ℓ₃ ℓ₂, .letter l₀) ::ₘ (.opApp op ℓ₄ (.letter l₀), ℓ) ::ₘ C₂)
            (Γb' := Γ_bot) (Γ' := Γ)
            (d₀.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl) hΓ.symm rfl)
            (by simp at hd ⊢; omega)
            (fun c hc ↦ by
              have h := hCb c hc
              rcases Multiset.mem_cons.mp h with heq | h'
              · cases op <;> cases heq
              · rcases Multiset.mem_cons.mp h' with heq | h''
                · cases op <;> cases heq
                · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h''))
            (fun f hf ↦ by
              have h := hΓb f hf
              rcases Multiset.mem_cons.mp h with heq | h'
              · cases op <;> cases heq
              · rcases Multiset.mem_cons.mp h' with heq | h''
                · cases op <;> cases heq
                · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h''))
          exact ⟨.assoc₁ op h0' d'⟩
    | @assoc₂ op C' Γ' Δ' ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ l₀ h₀ d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      rcases multiset_mem_add_split hC with ⟨Cb₁, rfl, hR⟩ | ⟨C₁, rfl, hR⟩
      · rcases multiset_mem_add_split hR.symm with ⟨Cb₂, rfl, rfl⟩ | ⟨C₂, rfl, rfl⟩
        · have hbℓ : (.bot, ℓ) ∈ C :=
            hCb (_, ℓ) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
          obtain ⟨d₀s, h₀s⟩ := rename_assoc₂_term h₀ d₀ .bot
          obtain ⟨d₀w, h₀w⟩ := GBIDeriv.wk_height d₀s (C₁ := {(.bot, .bot)}) (Γ₁ := 0) (Δ₁ := 0)
          obtain ⟨d'⟩ := rec_step
            (Cb' := (.opApp op ℓ₁ ℓ₄, .bot) ::ₘ (.opApp op .bot ℓ₃, ℓ) ::ₘ Cb₂)
            (C' := (.bot, .bot) ::ₘ C) (Γb' := Γ_bot) (Γ' := Γ)
            (d₀w.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl)
              (by simp [hΓ.symm]) (Multiset.add_zero Δ))
            (by simp at hd ⊢; omega)
            (fun c hc ↦ by
              rcases Multiset.mem_cons.mp hc with rfl | hc'
              · exact Multiset.mem_cons_self _ _
              · rcases Multiset.mem_cons.mp hc' with rfl | hc''
                · exact Multiset.mem_cons_of_mem hbℓ
                · exact Multiset.mem_cons_of_mem
                    (hCb c (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc''))))
            (hΓb_cons _)
          exact ⟨.refl .bot d'⟩
        · have hb2 : (.bot, ℓ₂) ∈ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C₂ :=
            hCb (_, ℓ₂) (Multiset.mem_cons_self _ _)
          obtain ⟨d₀s, h₀s⟩ := rename_assoc₂_term h₀ d₀ .bot
          obtain ⟨d₀w, h₀w⟩ := GBIDeriv.wk_height d₀s
            (C₁ := {(.bot, .bot), (.bot, ℓ), (.opApp op ℓ₁ ℓ₂, ℓ)}) (Γ₁ := 0) (Δ₁ := 0)
          obtain ⟨d'⟩ := rec_step
            (Cb' := (.opApp op ℓ₁ ℓ₄, .bot) ::ₘ (.opApp op .bot ℓ₃, ℓ) ::ₘ Cb₁)
            (C' := (.bot, .bot) ::ₘ (.bot, ℓ) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C₂)
            (Γb' := Γ_bot) (Γ' := Γ)
            (d₀w.castSeq
              (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
              (by simp [hΓ.symm]) (Multiset.add_zero Δ))
            (by simp at hd ⊢; omega)
            (fun c hc ↦ by
              rcases Multiset.mem_cons.mp hc with rfl | hc'
              · exact Multiset.mem_cons_self _ _
              · rcases Multiset.mem_cons.mp hc' with rfl | hc''
                · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
                · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
                    (hCb c (Multiset.mem_cons_of_mem hc''))))
            (fun f hf ↦ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (hΓb f hf)))
          exact GBIDeriv.admit_bot_opApp₂ hb2 (Multiset.mem_cons_self _ _) (.refl .bot d')
      · rcases multiset_mem_add_split hR.symm with ⟨Cb₂, rfl, rfl⟩ | ⟨C₂, rfl, rfl⟩
        · have hbℓ : (.bot, ℓ) ∈ (.opApp op ℓ₄ ℓ₃, ℓ₂) ::ₘ C₁ :=
            hCb (_, ℓ) (Multiset.mem_cons_self _ _)
          obtain ⟨d₀s, h₀s⟩ := rename_assoc₂_term h₀ d₀ .bot
          obtain ⟨d₀w, h₀w⟩ := GBIDeriv.wk_height d₀s
            (C₁ := {(.bot, .bot), (.opApp op ℓ₄ ℓ₃, ℓ₂)}) (Γ₁ := 0) (Δ₁ := 0)
          obtain ⟨d'⟩ := rec_step
            (Cb' := (.opApp op ℓ₁ ℓ₄, .bot) ::ₘ (.opApp op .bot ℓ₃, ℓ) ::ₘ Cb₂)
            (C' := (.bot, .bot) ::ₘ (.opApp op ℓ₄ ℓ₃, ℓ₂) ::ₘ C₁)
            (Γb' := Γ_bot) (Γ' := Γ)
            (d₀w.castSeq
              (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
              (by simp [hΓ.symm]) (Multiset.add_zero Δ))
            (by simp at hd ⊢; omega)
            (fun c hc ↦ by
              rcases Multiset.mem_cons.mp hc with rfl | hc'
              · exact Multiset.mem_cons_self _ _
              · rcases Multiset.mem_cons.mp hc' with rfl | hc''
                · exact Multiset.mem_cons_of_mem hbℓ
                · exact Multiset.mem_cons_of_mem (hCb c (Multiset.mem_cons_of_mem hc'')))
            (hΓb_cons _)
          exact ⟨.refl .bot d'⟩
        · have h0' : l₀ ∉ (⟨(.opApp op ℓ₄ ℓ₃, ℓ₂) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C₂,
              Γ, Δ⟩ : GBISeq P L).letters :=
            not_mem_letters_of_sub (fun c hc ↦ by
              rcases Multiset.mem_cons.mp hc with rfl | hc'
              · exact Multiset.mem_cons_self _ _
              · rcases Multiset.mem_cons.mp hc' with rfl | hc''
                · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
                · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
                    (Multiset.mem_add.mpr (Or.inr hc''))))
              (fun f hf ↦ hΓ ▸ Multiset.mem_add.mpr (Or.inr hf)) (fun _ h ↦ h) h₀
          obtain ⟨d'⟩ := rec_step (Cb' := C_bot)
            (C' := (.opApp op ℓ₁ ℓ₄, .letter l₀) ::ₘ (.opApp op (.letter l₀) ℓ₃, ℓ) ::ₘ C₂)
            (Γb' := Γ_bot) (Γ' := Γ)
            (d₀.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl) hΓ.symm rfl)
            (by simp at hd ⊢; omega)
            (fun c hc ↦ by
              have h := hCb c hc
              rcases Multiset.mem_cons.mp h with heq | h'
              · cases op <;> cases heq
              · rcases Multiset.mem_cons.mp h' with heq | h''
                · cases op <;> cases heq
                · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h''))
            (fun f hf ↦ by
              have h := hΓb f hf
              rcases Multiset.mem_cons.mp h with heq | h'
              · cases op <;> cases heq
              · rcases Multiset.mem_cons.mp h' with heq | h''
                · cases op <;> cases heq
                · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h''))
          exact ⟨.assoc₂ op h0' d'⟩
    | @projA₁ C' Γ' Δ' ℓ₁ ℓ₂ ℓ d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      exact elim_proj hC hΓ d₀ rfl (by simp at hd ⊢; omega) (fun d' ↦ .projA₁ d')
    | @projA₂ C' Γ' Δ' ℓ₁ ℓ₂ ℓ d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      exact elim_proj hC hΓ d₀ rfl (by simp at hd ⊢; omega) (fun d' ↦ .projA₂ d')
    | @projM₁ C' Γ' Δ' ℓ₁ ℓ₂ ℓ hside d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      exact elim_proj hC hΓ d₀ rfl (by simp at hd ⊢; omega) (fun d' ↦ .projM₁ hside d')
    | @projM₂ C' Γ' Δ' ℓ₁ ℓ₂ ℓ hside d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      exact elim_proj hC hΓ d₀ rfl (by simp at hd ⊢; omega) (fun d' ↦ .projM₂ hside d')
    | @projMAbs₁ C' Γ' Δ' ℓ₂ ℓ habs d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      exact elim_proj hC hΓ d₀ rfl (by simp at hd ⊢; omega) (fun d' ↦ .projMAbs₁ habs d')
    | @projMAbs₂ C' Γ' Δ' ℓ₁ ℓ habs d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      exact elim_proj hC hΓ d₀ rfl (by simp at hd ⊢; omega) (fun d' ↦ .projMAbs₂ habs d')
    | @compat₁ op C' Γ' Δ' ℓ₀ ℓ₁ ℓ₂ ℓ d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      rcases multiset_mem_add_split hC with ⟨Cb₁, rfl, hR⟩ | ⟨C₁, rfl, hR⟩
      · rcases multiset_mem_add_split hR.symm with ⟨Cb₂, rfl, rfl⟩ | ⟨C₂, rfl, rfl⟩
        · exact rec_step
            (Cb' := (.opApp op ℓ₀ ℓ₂, ℓ) ::ₘ (ℓ₀, ℓ₁) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ Cb₂)
            (C' := C) (Γb' := Γ_bot) (Γ' := Γ)
            (d₀.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl) hΓ.symm rfl)
            (by simp at hd ⊢; omega)
            (fun c hc ↦ (Multiset.mem_cons.mp hc).elim
              (fun h ↦ by
                subst h
                exact hCb (.opApp op ℓ₁ ℓ₂, ℓ)
                  (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
              (hCb c)) hΓb
        · have hb1 : (.bot, ℓ₁) ∈ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C₂ :=
            hCb (_, ℓ₁) (Multiset.mem_cons_self _ _)
          obtain ⟨d₀w, h₀w⟩ := GBIDeriv.wk_height d₀ (C₁ := {(.bot, ℓ)}) (Γ₁ := 0) (Δ₁ := 0)
          obtain ⟨d'⟩ := rec_step (Cb' := (.opApp op ℓ₀ ℓ₂, ℓ) ::ₘ (ℓ₀, ℓ₁) ::ₘ Cb₁)
            (C' := (.bot, ℓ) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C₂) (Γb' := Γ_bot) (Γ' := Γ)
            (d₀w.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl)
              (by simp [hΓ.symm]) (Multiset.add_zero Δ)) (by simp at hd ⊢; omega)
            (fun c hc ↦ (Multiset.mem_cons.mp hc).elim
              (fun h ↦ h ▸ Multiset.mem_cons_self _ _)
              (fun hc' ↦ Multiset.mem_cons_of_mem (hCb c hc'))) (hΓb_cons _)
          exact GBIDeriv.admit_bot_opApp₁ hb1 (Multiset.mem_cons_self _ _) d'
      · rcases multiset_mem_add_split hR.symm with ⟨Cb₂, rfl, rfl⟩ | ⟨C₂, rfl, rfl⟩
        · exact rec_step (Cb' := (.opApp op ℓ₀ ℓ₂, ℓ) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ Cb₂)
            (C' := (ℓ₀, ℓ₁) ::ₘ C₁) (Γb' := Γ_bot) (Γ' := Γ)
            (d₀.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl) hΓ.symm rfl)
            (by simp at hd ⊢; omega)
            (fun c hc ↦ (Multiset.mem_cons.mp hc).elim
              (fun h ↦ by subst h; exact hCb (.opApp op ℓ₁ ℓ₂, ℓ) (Multiset.mem_cons_self _ _))
              (hCb c)) hΓb
        · obtain ⟨d'⟩ := rec_step (Cb' := C_bot)
            (C' := (.opApp op ℓ₀ ℓ₂, ℓ) ::ₘ (ℓ₀, ℓ₁) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C₂)
            (Γb' := Γ_bot) (Γ' := Γ)
            (d₀.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl) hΓ.symm rfl)
            (by simp at hd ⊢; omega) (hCb_cons _) (hΓb_cons _)
          exact ⟨.compat₁ op d'⟩
    | @compat₂ op C' Γ' Δ' ℓ₀ ℓ₁ ℓ₂ ℓ d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      rcases multiset_mem_add_split hC with ⟨Cb₁, rfl, hR⟩ | ⟨C₁, rfl, hR⟩
      · rcases multiset_mem_add_split hR.symm with ⟨Cb₂, rfl, rfl⟩ | ⟨C₂, rfl, rfl⟩
        · exact rec_step
            (Cb' := (.opApp op ℓ₁ ℓ₀, ℓ) ::ₘ (ℓ₀, ℓ₂) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ Cb₂)
            (C' := C) (Γb' := Γ_bot) (Γ' := Γ)
            (d₀.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl) hΓ.symm rfl)
            (by simp at hd ⊢; omega)
            (fun c hc ↦ (Multiset.mem_cons.mp hc).elim
              (fun h ↦ by
                subst h
                exact hCb (.opApp op ℓ₁ ℓ₂, ℓ)
                  (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
              (hCb c)) hΓb
        · have hb2 : (.bot, ℓ₂) ∈ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C₂ :=
            hCb (_, ℓ₂) (Multiset.mem_cons_self _ _)
          obtain ⟨d₀w, h₀w⟩ := GBIDeriv.wk_height d₀ (C₁ := {(.bot, ℓ)}) (Γ₁ := 0) (Δ₁ := 0)
          obtain ⟨d'⟩ := rec_step (Cb' := (.opApp op ℓ₁ ℓ₀, ℓ) ::ₘ (ℓ₀, ℓ₂) ::ₘ Cb₁)
            (C' := (.bot, ℓ) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C₂) (Γb' := Γ_bot) (Γ' := Γ)
            (d₀w.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl)
              (by simp [hΓ.symm]) (Multiset.add_zero Δ)) (by simp at hd ⊢; omega)
            (fun c hc ↦ (Multiset.mem_cons.mp hc).elim
              (fun h ↦ h ▸ Multiset.mem_cons_self _ _)
              (fun hc' ↦ Multiset.mem_cons_of_mem (hCb c hc'))) (hΓb_cons _)
          exact GBIDeriv.admit_bot_opApp₂ hb2 (Multiset.mem_cons_self _ _) d'
      · rcases multiset_mem_add_split hR.symm with ⟨Cb₂, rfl, rfl⟩ | ⟨C₂, rfl, rfl⟩
        · exact rec_step (Cb' := (.opApp op ℓ₁ ℓ₀, ℓ) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ Cb₂)
            (C' := (ℓ₀, ℓ₂) ::ₘ C₁) (Γb' := Γ_bot) (Γ' := Γ)
            (d₀.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl) hΓ.symm rfl)
            (by simp at hd ⊢; omega)
            (fun c hc ↦ (Multiset.mem_cons.mp hc).elim
              (fun h ↦ by subst h; exact hCb (.opApp op ℓ₁ ℓ₂, ℓ) (Multiset.mem_cons_self _ _))
              (hCb c)) hΓb
        · obtain ⟨d'⟩ := rec_step (Cb' := C_bot)
            (C' := (.opApp op ℓ₁ ℓ₀, ℓ) ::ₘ (ℓ₀, ℓ₂) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C₂)
            (Γb' := Γ_bot) (Γ' := Γ)
            (d₀.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl) hΓ.symm rfl)
            (by simp at hd ⊢; omega) (hCb_cons _) (hΓb_cons _)
          exact ⟨.compat₂ op d'⟩
    | @kL C' Γ' Δ' ℓ ℓ₁ A d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      rcases multiset_mem_add_split hC with ⟨Cb', rfl, rfl⟩ | ⟨C'', rfl, rfl⟩
      · rcases multiset_mem_add_split hΓ with ⟨Γb', rfl, rfl⟩ | ⟨Γ'', rfl, rfl⟩
        · exact rec_step (Cb' := (ℓ, ℓ₁) ::ₘ Cb') (C' := C) (Γb' := (A, ℓ₁) ::ₘ Γb') (Γ' := Γ)
            (d₀.castSeq (Multiset.cons_add _ _ _).symm (Multiset.cons_add _ _ _).symm rfl)
            (by simp at hd ⊢; omega) hCb
            (fun f hf ↦ (Multiset.mem_cons.mp hf).elim
              (fun h ↦ h ▸ hCb (ℓ, ℓ₁) (Multiset.mem_cons_self _ _))
              (fun hf' ↦ hΓb f (Multiset.mem_cons_of_mem hf')))
        · obtain ⟨d'⟩ := rec_step (Cb' := (ℓ, ℓ₁) ::ₘ Cb') (C' := C)
            (Γb' := (A, ℓ₁) ::ₘ Γ_bot) (Γ' := Γ'')
            (d₀.castSeq (Multiset.cons_add _ _ _).symm
              (by simp only [← Multiset.singleton_add]; ac_rfl) rfl)
            (by simp at hd ⊢; omega) hCb
            (fun f hf ↦ (Multiset.mem_cons.mp hf).elim
              (fun h ↦ h ▸ hCb (ℓ, ℓ₁) (Multiset.mem_cons_self _ _)) (hΓb f))
          exact ⟨(d'.wkL (C₁ := 0) (Γ₁ := {(A, ℓ)})).castSeq
            (by simp) (by rw [Multiset.add_comm, Multiset.singleton_add]) rfl⟩
      · rcases multiset_mem_add_split hΓ with ⟨Γb', rfl, rfl⟩ | ⟨Γ'', rfl, rfl⟩
        · have hbℓ : (.bot, ℓ) ∈ (ℓ, ℓ₁) ::ₘ C'' := hΓb (_, ℓ) (Multiset.mem_cons_self _ _)
          obtain ⟨d₀w, h₀w⟩ := GBIDeriv.wk_height d₀ (C₁ := {(.bot, ℓ₁)}) (Γ₁ := 0) (Δ₁ := 0)
          obtain ⟨d'⟩ := rec_step (Cb' := C_bot) (C' := (.bot, ℓ₁) ::ₘ (ℓ, ℓ₁) ::ₘ C'')
            (Γb' := (A, ℓ₁) ::ₘ Γb') (Γ' := Γ)
            (d₀w.castSeq (by simp only [← Multiset.singleton_add]; ac_rfl)
              (by simp only [Multiset.add_zero, Multiset.cons_add]) (Multiset.add_zero Δ))
            (by simp at hd ⊢; omega) (hCb_cons _)
            (fun f hf ↦ (Multiset.mem_cons.mp hf).elim
              (fun h ↦ h ▸ Multiset.mem_cons_self _ _)
              (fun hf' ↦ Multiset.mem_cons_of_mem (hΓb f (Multiset.mem_cons_of_mem hf'))))
          exact GBIDeriv.admit_trans hbℓ (Multiset.mem_cons_self _ _) d'
        · obtain ⟨d'⟩ := rec_step (Cb' := C_bot) (C' := (ℓ, ℓ₁) ::ₘ C'')
            (Γb' := Γ_bot) (Γ' := (A, ℓ₁) ::ₘ Γ'')
            (d₀.castSeq (Multiset.add_cons _ _ _).symm (Multiset.add_cons _ _ _).symm rfl)
            (by simp at hd ⊢; omega) hCb hΓb
          exact ⟨.kL d'⟩
    | @kR C' Γ' Δ' ℓ ℓ₁ A d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      rcases multiset_mem_add_split hC with ⟨_, h1, _⟩ | ⟨C'', rfl, rfl⟩
      · exact GBIDeriv.aBotR_of_mem (hCb (_, ℓ) (h1 ▸ Multiset.mem_cons_self _ _))
          (Multiset.mem_cons_self _ _)
      · obtain ⟨d'⟩ := rec_step (Cb' := C_bot) (C' := (ℓ₁, ℓ) ::ₘ C'') (Γb' := Γ_bot) (Γ' := Γ)
          (d₀.castSeq (Multiset.add_cons _ _ _).symm hΓ.symm rfl)
          (by simp at hd ⊢; omega) hCb hΓb
        exact ⟨.kR d'⟩
    | @wkL C₀ C₁ Γ₀ Γ₁ Δ' d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      obtain ⟨Cb₀, Cb₁, C₀', C₁', rfl, rfl, rfl, rfl⟩ := multiset_split_add hC
      obtain ⟨Γb₀, Γb₁, Γ₀', Γ₁', rfl, rfl, rfl, rfl⟩ := multiset_split_add hΓ
      obtain ⟨d₀w, h₀w⟩ := GBIDeriv.wk_height d₀ (C₁ := C₁') (Γ₁ := Γ₁') (Δ₁ := 0)
      exact rec_step (Cb' := Cb₀) (C' := C₀' + C₁') (Γb' := Γb₀) (Γ' := Γ₀' + Γ₁')
        (d₀w.castSeq (by ac_rfl) (by ac_rfl) (Multiset.add_zero Δ)) (by simp at hd ⊢; omega)
        (fun c hc ↦ hCb c (Multiset.mem_add.mpr (Or.inl hc)))
        (fun f hf ↦ hΓb f (Multiset.mem_add.mpr (Or.inl hf)))
    | @wkR C' Γ' Δ₀ Δ₁ d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      obtain ⟨d'⟩ := rec_step (d₀.castSeq hC.symm hΓ.symm rfl) (by simp at hd ⊢; omega) hCb hΓb
      exact ⟨.wkR d'⟩
    | @ctrL C₀ C₁ Γ₀ Γ₁ Δ' d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      obtain ⟨Cb₀, Cb₁, C₀', C₁', rfl, rfl, rfl, rfl⟩ := multiset_split_add hC
      obtain ⟨Γb₀, Γb₁, Γ₀', Γ₁', rfl, rfl, rfl, rfl⟩ := multiset_split_add hΓ
      obtain ⟨d'⟩ := rec_step (Cb' := Cb₀ + Cb₁ + Cb₁) (C' := C₀' + C₁' + C₁')
        (Γb' := Γb₀ + Γb₁ + Γb₁) (Γ' := Γ₀' + Γ₁' + Γ₁')
        (d₀.castSeq (by ac_rfl) (by ac_rfl) rfl) (by simp at hd ⊢; omega)
        (fun c hc ↦ Multiset.mem_add.mpr (Or.inl (hCb c (by
          rcases Multiset.mem_add.mp hc with h | h
          · exact h
          · exact Multiset.mem_add.mpr (Or.inr h)))))
        (fun f hf ↦ Multiset.mem_add.mpr (Or.inl (hΓb f (by
          rcases Multiset.mem_add.mp hf with h | h
          · exact h
          · exact Multiset.mem_add.mpr (Or.inr h)))))
      exact ⟨.ctrL d'⟩
    | @ctrR C' Γ' Δ₀ Δ₁ d₀ =>
      obtain ⟨hC, hΓ, hΔ⟩ := GBISeq.mk.inj hS; subst hΔ
      obtain ⟨d'⟩ := rec_step (d₀.castSeq hC.symm hΓ.symm rfl) (by simp at hd ⊢; omega) hCb hΓb
      exact ⟨.ctrR d'⟩

/-- Elimination of constraints and antecedent formulas whose labels are bounded below by $\varpi$
in repaired `GBI`. -/
theorem GBIDeriv.elim_bot [Infinite L] {C_bot C : Multiset (BILabel L × BILabel L)}
    {Γ_bot Γ Δ : Multiset (BIFormula P × BILabel L)}
    (d : GBIDeriv ⟨C_bot + C, Γ_bot + Γ, Δ⟩)
    (hCb : ∀ c ∈ C_bot, (.bot, c.2) ∈ C) (hΓb : ∀ f ∈ Γ_bot, (.bot, f.2) ∈ C) :
    Nonempty (GBIDeriv ⟨C, Γ, Δ⟩) :=
  elim_bot_aux d.height d rfl hCb hΓb

end BunchedWeakening

end Papers.arxiv_2312_03426
