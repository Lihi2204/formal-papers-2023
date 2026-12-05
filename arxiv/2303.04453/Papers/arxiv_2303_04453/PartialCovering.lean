module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, Viktor Zamaraev, "Graph
   parameters, implicit representations and factorial properties", arXiv:2303.04453 (v1),
   https://arxiv.org/abs/2303.04453v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2303_04453.Preliminaries

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Partial Covering Criteria for Implicit Representations

This module formalizes Theorems 3, 4, and 5 (`\label{thm:partial}`,
and `\label{thm:partial-bip}`) of Section 2 (*Preliminaries*) of Bogdan Alecu, Vladimir E.
Alekseev, Aistis Atminas, Vadim Lozin, and Viktor Zamaraev, *Graph parameters, implicit
representations and factorial properties* (`arXiv:2303.04453v1`), via recursive index-range
interval encodings. All proofs rely exclusively on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_04453.thm_partial_general`: Theorem 4,
  two-sided partial covering criterion splitting `V(G) \ A` into edge-independent parts `B₁, B₂`.
- `Papers.arxiv_2303_04453.thm_partial`: Theorem 3, one-sided partial
  covering criterion where each vertex of `A` has bounded degree or bounded non-degree outside `A`.
- `Papers.arxiv_2303_04453.thm_partial_bip_connected`,
  `Papers.arxiv_2303_04453.thm_partial_bip`: Theorem 5, bipartite
  two-sided partial covering criterion bounding neighbors or non-neighbors in the opposite color
  part of `B₁` and `B₂`.
- `Papers.arxiv_2303_04453.admitsImplicitRepresentation_of_bipartite_deg_or_biCodegree`:
  specialization of Theorem 5 to single-vertex bounded degree or bounded bi-codegree elimination.
-/

public section

namespace Papers.arxiv_2303_04453

open SimpleGraph

section PartialCovering

private structure PartialCode (n d : ℕ) (YPayload : Type) : Type where
  yCode : Option YPayload
  idx : Fin n
  color : Bool
  l₁ : Fin (n + 1)
  r₁ : Fin (n + 1)
  l₂ : Fin (n + 1)
  r₂ : Fin (n + 1)
  flag₁ : Bool
  list₁ : Fin d → Option (Fin n)
  flag₂ : Bool
  list₂ : Fin d → Option (Fin n)

private def PartialCode.equivTuple (n d : ℕ) (YPayload : Type) :
    PartialCode n d YPayload ≃
      Option YPayload × Fin n × Bool × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) ×
        Bool × (Fin d → Option (Fin n)) × Bool × (Fin d → Option (Fin n)) where
  toFun c :=
    (c.yCode, c.idx, c.color, c.l₁, c.r₁, c.l₂, c.r₂, c.flag₁, c.list₁, c.flag₂, c.list₂)
  invFun t :=
    ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _, _, _, _, _, _, _⟩; rfl

private instance instFinitePartialCode (n d : ℕ) (YPayload : Type) [Finite YPayload] :
    Finite (PartialCode n d YPayload) :=
  Finite.of_equiv _ (PartialCode.equivTuple n d YPayload).symm

private def PartialCode.dummy {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (YPayload : Type) :
    PartialCode n d YPayload where
  yCode := none
  idx := ⟨0, hn⟩
  color := false
  l₁ := 0
  r₁ := 0
  l₂ := ⟨1, by omega⟩
  r₂ := ⟨1, by omega⟩
  flag₁ := true
  list₁ := fun _ ↦ none
  flag₂ := true
  list₂ := fun _ ↦ none

private def listCheck {n d : ℕ} (flag : Bool) (lst : Fin d → Option (Fin n)) (j : Fin n) : Prop :=
  if flag then ∃ k : Fin d, lst k = some j else ∀ k : Fin d, lst k ≠ some j

private def partialDirDecode {n d : ℕ} {YPayload : Type} (respectColor : Bool)
    (cu cv : PartialCode n d YPayload) : Prop :=
  (respectColor = false ∨ cu.color ≠ cv.color) ∧
    (((cu.l₁.1 ≤ cv.idx.1 ∧ cv.idx.1 < cu.r₁.1) ∧ listCheck cu.flag₁ cu.list₁ cv.idx) ∨
     ((cu.l₂.1 ≤ cv.idx.1 ∧ cv.idx.1 < cu.r₂.1) ∧ listCheck cu.flag₂ cu.list₂ cv.idx))

private def partialDecode {n d : ℕ} {YPayload : Type}
    (yDec : YPayload → YPayload → Prop) (respectColor : Bool)
    (cu cv : PartialCode n d YPayload) : Prop :=
  ((cu.l₁ = cv.l₁ ∧ cu.r₁ = cv.r₁ ∧ cu.l₂ = cv.l₂ ∧ cu.r₂ = cv.r₂) ∧
    ∃ yu yv : YPayload, cu.yCode = some yu ∧ cv.yCode = some yv ∧ yDec yu yv ∧ yDec yv yu) ∨
  partialDirDecode respectColor cu cv ∨
  partialDirDecode respectColor cv cu

private lemma partialDecode_comm {n d : ℕ} {YPayload : Type}
    (yDec : YPayload → YPayload → Prop) (respectColor : Bool)
    (cu cv : PartialCode n d YPayload) :
    partialDecode yDec respectColor cu cv ↔ partialDecode yDec respectColor cv cu := by
  refine ⟨?_, ?_⟩ <;>
  · rintro (⟨⟨hl1, hr1, hl2, hr2⟩, yu, yv, hyu, hyv, h1, h2⟩ | hd1 | hd2)
    · exact Or.inl ⟨⟨hl1.symm, hr1.symm, hl2.symm, hr2.symm⟩, yv, yu, hyv, hyu, h2, h1⟩
    · exact Or.inr (Or.inr hd1)
    · exact Or.inr (Or.inl hd2)

private def ValidBounds {n d : ℕ} {YPayload : Type} (c₀ : Fin n → Bool)
    (idx : Fin n → Fin n) (lab : Fin n → PartialCode n d YPayload)
    (offset m : ℕ) (u : Fin n) : Prop :=
  offset ≤ (lab u).l₁.1 ∧ (lab u).l₁.1 ≤ (lab u).r₁.1 ∧
    (lab u).r₁.1 ≤ (idx u).1 ∧ (idx u).1 < (lab u).l₂.1 ∧
    (lab u).l₂.1 ≤ (lab u).r₂.1 ∧ (lab u).r₂.1 ≤ offset + m ∧
    (lab u).idx = idx u ∧ (lab u).color = c₀ u

private lemma ValidBounds.mono_outer {n d : ℕ} {YPayload : Type} {c₀ : Fin n → Bool}
    {idx : Fin n → Fin n} {lab : Fin n → PartialCode n d YPayload}
    {off₁ m₁ off₂ m₂ : ℕ} {u : Fin n}
    (h : ValidBounds c₀ idx lab off₁ m₁ u) (hoff : off₂ ≤ off₁) (htop : off₁ + m₁ ≤ off₂ + m₂) :
    ValidBounds c₀ idx lab off₂ m₂ u := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨by omega, h2, h3, h4, h5, by omega, h7, h8⟩

private lemma not_partialDecode_of_sep {n d : ℕ} {YPayload : Type}
    {yDec : YPayload → YPayload → Prop} {respectColor : Bool} {c₀ : Fin n → Bool}
    {idx : Fin n → Fin n} {lab : Fin n → PartialCode n d YPayload}
    {off₁ m₁ off₂ m₂ : ℕ} {u v : Fin n}
    (hu : ValidBounds c₀ idx lab off₁ m₁ u) (hv : ValidBounds c₀ idx lab off₂ m₂ v)
    (hsep : off₁ + m₁ ≤ off₂) :
    ¬ partialDecode yDec respectColor (lab u) (lab v) := by
  rcases hu with ⟨hu1, hu2, hu3, hu4, hu5, hu6, hui, _⟩
  rcases hv with ⟨hv1, hv2, hv3, hv4, hv5, hv6, hvi, _⟩
  rintro (⟨⟨hl1, _, _, _⟩, _⟩ | ⟨_, (⟨h, _⟩ | ⟨h, _⟩)⟩ | ⟨_, (⟨h, _⟩ | ⟨h, _⟩)⟩)
  · have := congrArg Fin.val hl1; omega
  · rw [hvi] at h; omega
  · rw [hvi] at h; omega
  · rw [hui] at h; omega
  · rw [hui] at h; omega

private lemma exists_option_list_of_ncard_le {n : ℕ} (d : ℕ) (idx : Fin n → Fin n)
    {B T : Set (Fin n)} (hTB : T ⊆ B) (hinj : Set.InjOn idx B) (hcard : T.ncard ≤ d) :
    ∃ lst : Fin d → Option (Fin n),
      ∀ w ∈ B, (∃ k : Fin d, lst k = some (idx w)) ↔ w ∈ T := by
  classical
  let eT : Fin T.ncard ≃ T :=
    (finCongr (Nat.card_coe_set_eq T).symm).trans (Finite.equivFin T).symm
  let lst : Fin d → Option (Fin n) := fun k ↦
    if hk : k.1 < T.ncard then some (idx (eT ⟨k.1, hk⟩).1) else none
  refine ⟨lst, fun w hwB ↦ ⟨?_, fun hwT ↦ ?_⟩⟩
  · rintro ⟨k, hk⟩
    dsimp only [lst] at hk
    split_ifs at hk with hlt
    have heq : idx (eT ⟨k.1, hlt⟩).1 = idx w := Option.some.inj hk
    have hw_eq : (eT ⟨k.1, hlt⟩).1 = w := hinj (hTB (eT ⟨k.1, hlt⟩).2) hwB heq
    exact hw_eq ▸ (eT ⟨k.1, hlt⟩).2
  · let i := eT.symm ⟨w, hwT⟩
    refine ⟨⟨i.1, lt_of_lt_of_le i.2 hcard⟩, ?_⟩
    simp only [lst, i.2, ↓reduceDIte]
    exact congrArg (fun x : T ↦ some (idx x.1)) (eT.apply_symm_apply ⟨w, hwT⟩)

private lemma exists_flag_list_of_bound {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n))
    (idx : Fin n → Fin n) {B Opp : Set (Fin n)} (hOppB : Opp ⊆ B) (hinj : Set.InjOn idx B)
    (v : Fin n)
    (hbnd : (G.neighborSet v ∩ Opp).ncard ≤ d ∨ (Opp \ G.neighborSet v).ncard ≤ d) :
    ∃ (flag : Bool) (lst : Fin d → Option (Fin n)),
      ∀ w ∈ Opp, G.Adj v w ↔ listCheck flag lst (idx w) := by
  rcases hbnd with hdeg | hcodeg
  · obtain ⟨lst, hlst⟩ := exists_option_list_of_ncard_le d idx
      (Set.inter_subset_right.trans hOppB) hinj hdeg
    refine ⟨true, lst, fun w hwOpp ↦ ?_⟩
    dsimp only [listCheck, ↓reduceIte]
    rw [hlst w (hOppB hwOpp)]
    exact ⟨fun hadj ↦ ⟨hadj, hwOpp⟩, fun h ↦ h.1⟩
  · obtain ⟨lst, hlst⟩ := exists_option_list_of_ncard_le d idx
      (Set.sdiff_subset.trans hOppB) hinj hcodeg
    refine ⟨false, lst, fun w hwOpp ↦ ?_⟩
    dsimp only [listCheck, Bool.false_eq_true, ↓reduceIte]
    have hiff := hlst w (hOppB hwOpp)
    constructor
    · intro hadj k hk
      exact (hiff.mp ⟨k, hk⟩).2 hadj
    · intro hall
      by_contra hnot
      obtain ⟨k, hk⟩ := hiff.mpr ⟨hwOpp, hnot⟩
      exact hall k hk

private lemma natCard_partialCode_le {n d C_Y : ℕ} (hn : 1 ≤ n)
    {YPayload : Type} [Finite YPayload] (hYP : Nat.card YPayload ≤ (2 * n) ^ (C_Y + 1)) :
    Nat.card (PartialCode n d YPayload) ≤ (2 * n) ^ (C_Y + 2 * d + 10) := by
  classical
  let _ : Fintype YPayload := Fintype.ofFinite YPayload
  have hn1 : n + 1 ≤ 2 * n := by omega
  have h2_le : 2 ≤ 2 * n := by omega
  have hn_le : n ≤ 2 * n := by omega
  have hOptY : Nat.card (Option YPayload) ≤ (2 * n) ^ (C_Y + 2) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
    have h1 : 1 ≤ (2 * n) ^ (C_Y + 1) := Nat.one_le_pow _ _ (by omega)
    calc Nat.card YPayload + 1 ≤ (2 * n) ^ (C_Y + 1) + (2 * n) ^ (C_Y + 1) := by omega
      _ = 2 * (2 * n) ^ (C_Y + 1) := (Nat.two_mul _).symm
      _ ≤ (2 * n) * (2 * n) ^ (C_Y + 1) := Nat.mul_le_mul_right _ h2_le
      _ = (2 * n) ^ (C_Y + 2) := by ring
  have hLst : Nat.card (Fin d → Option (Fin n)) ≤ (2 * n) ^ d := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
      Fintype.card_fin]
    exact Nat.pow_le_pow_left hn1 d
  rw [Nat.card_congr (PartialCode.equivTuple n d YPayload)]
  simp only [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  set M : ℕ := 2 * n
  calc Nat.card (Option YPayload) *
        (n * (2 * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) *
          (2 * (Nat.card (Fin d → Option (Fin n)) *
            (2 * Nat.card (Fin d → Option (Fin n)))))))))))
      ≤ M ^ (C_Y + 2) * (M * (M * (M * (M * (M * (M * (M * (M ^ d * (M * M ^ d))))))))) := by
        gcongr
    _ = M ^ (C_Y + 2) * M ^ d * M ^ d * M ^ 8 := by ring
    _ = M ^ (C_Y + 2 * d + 10) := by
        rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
        exact congrArg (M ^ ·) (by omega)

private lemma natCard_sigma_payload_le {n C_Y : ℕ} (hn : 1 ≤ n)
    (β : {m : ℕ // 1 ≤ m ∧ m ≤ n} → Type) [∀ m, Finite (β m)]
    (hβ : ∀ m : {m : ℕ // 1 ≤ m ∧ m ≤ n}, Nat.card (β m) ≤ (2 * m.1) ^ C_Y) :
    Nat.card (Σ m : {m : ℕ // 1 ≤ m ∧ m ≤ n}, β m) ≤ (2 * n) ^ (C_Y + 1) := by
  classical
  have : Finite {m : ℕ // 1 ≤ m ∧ m ≤ n} :=
    Finite.of_injective (fun m : {m : ℕ // 1 ≤ m ∧ m ≤ n} ↦ (⟨m.1 - 1, by omega⟩ : Fin n))
      fun m₁ m₂ h ↦ Subtype.ext (by
        have h' : m₁.1 - 1 = m₂.1 - 1 := congrArg Fin.val h
        have := m₁.2.1; have := m₂.2.1; omega)
  let _ : Fintype {m : ℕ // 1 ≤ m ∧ m ≤ n} := Fintype.ofFinite _
  let _ : ∀ m, Fintype (β m) := fun m ↦ Fintype.ofFinite (β m)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hterm : ∀ m : {m : ℕ // 1 ≤ m ∧ m ≤ n}, Fintype.card (β m) ≤ (2 * n) ^ C_Y := fun m ↦ by
    rw [← Nat.card_eq_fintype_card]
    exact (hβ m).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 m.2.2) C_Y)
  have hcard_idx : Fintype.card {m : ℕ // 1 ≤ m ∧ m ≤ n} ≤ 2 * n := by
    let emb : {m : ℕ // 1 ≤ m ∧ m ≤ n} ↪ Fin (n + 1) :=
      ⟨fun m ↦ ⟨m.1, Nat.lt_succ_of_le m.2.2⟩, fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩
    exact (Fintype.card_le_of_injective emb emb.injective).trans (by simp; omega)
  calc (∑ m : {m : ℕ // 1 ≤ m ∧ m ≤ n}, Fintype.card (β m))
      ≤ ∑ _m : {m : ℕ // 1 ≤ m ∧ m ≤ n}, (2 * n) ^ C_Y := Finset.sum_le_sum fun m _ ↦ hterm m
    _ = Fintype.card {m : ℕ // 1 ≤ m ∧ m ≤ n} * (2 * n) ^ C_Y := by simp
    _ ≤ (2 * n) * (2 * n) ^ C_Y := Nat.mul_le_mul_right _ hcard_idx
    _ = (2 * n) ^ (C_Y + 1) := by rw [Nat.pow_succ']

private lemma partial_covering_engine {X Y : GraphClass}
    (_hX : IsHereditaryGraphClass X) (hY : IsGraphClass Y)
    (hY_imp : AdmitsImplicitRepresentation Y) (d : ℕ) (respectColor : Bool)
    (hcolor : ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), X G →
      ∃ c₀ : Fin n → Bool, respectColor = true → ∀ x y : Fin n, G.Adj x y → c₀ x ≠ c₀ y)
    (hdecomp : ∀ n : ℕ, ∀ (G : SimpleGraph (Fin n)) (c₀ : Fin n → Bool),
      X G → (respectColor = true → ∀ x y : Fin n, G.Adj x y → c₀ x ≠ c₀ y) →
      ∀ S : Set (Fin n), S.Nonempty → (respectColor = true → (G.induce S).Connected) →
      ∃ A B₁ B₂ : Set (Fin n),
        A.Nonempty ∧ A ⊆ S ∧ B₁ ⊆ S ∧ B₂ ⊆ S ∧
        Disjoint A B₁ ∧ Disjoint A B₂ ∧ Disjoint B₁ B₂ ∧ A ∪ (B₁ ∪ B₂) = S ∧
        Y (G.induce A) ∧
        (∀ x ∈ B₁, ∀ y ∈ B₂, ¬ G.Adj x y) ∧
        (∀ v ∈ A,
          ((G.neighborSet v ∩ {w ∈ B₁ | respectColor = false ∨ c₀ v ≠ c₀ w}).ncard ≤ d ∨
            ({w ∈ B₁ | respectColor = false ∨ c₀ v ≠ c₀ w} \ G.neighborSet v).ncard ≤ d) ∧
          ((G.neighborSet v ∩ {w ∈ B₂ | respectColor = false ∨ c₀ v ≠ c₀ w}).ncard ≤ d ∨
            ({w ∈ B₂ | respectColor = false ∨ c₀ v ≠ c₀ w} \ G.neighborSet v).ncard ≤ d))) :
    AdmitsImplicitRepresentation X := by
  classical
  obtain ⟨C_Y, _, hY_code⟩ := (admitsImplicitRepresentation_iff_exists_finite_type_code.{0} Y).mp
    hY_imp
  refine admitsImplicitRepresentation_of_finite_type_code.{0} (C_Y + 2 * d + 10) fun n hn ↦ ?_
  let IdxM := {m : ℕ // 1 ≤ m ∧ m ≤ n}
  have : Finite IdxM :=
    Finite.of_injective (fun m : IdxM ↦ (⟨m.1 - 1, by omega⟩ : Fin n))
      fun m₁ m₂ h ↦ Subtype.ext (by
        have h' : m₁.1 - 1 = m₂.1 - 1 := congrArg Fin.val h
        have := m₁.2.1; have := m₂.2.1; omega)
  let β : IdxM → Type := fun m ↦ (hY_code m.1 m.2.1).choose
  have : ∀ m : IdxM, Finite (β m) := fun m ↦ (hY_code m.1 m.2.1).choose_spec.choose
  let decYm : ∀ m : IdxM, β m → β m → Prop :=
    fun m ↦ (hY_code m.1 m.2.1).choose_spec.choose_spec.choose
  have hβ_spec : ∀ m : IdxM, Nat.card (β m) ≤ (2 * m.1) ^ C_Y ∧
      ∀ K : SimpleGraph (Fin m.1), Y K →
        ∃ lab : Fin m.1 → β m, ∀ u v : Fin m.1, u ≠ v → (K.Adj u v ↔ decYm m (lab u) (lab v)) :=
    fun m ↦ (hY_code m.1 m.2.1).choose_spec.choose_spec.choose_spec
  let YPayload := Σ m : IdxM, β m
  let _ : Fintype IdxM := Fintype.ofFinite IdxM
  let _ : ∀ m, Fintype (β m) := fun m ↦ Fintype.ofFinite (β m)
  have : Finite YPayload := inferInstance
  let yDec : YPayload → YPayload → Prop :=
    fun p₁ p₂ ↦ ∃ h : p₁.1 = p₂.1, decYm p₂.1 (h ▸ p₁.2) p₂.2
  have hYP_card : Nat.card YPayload ≤ (2 * n) ^ (C_Y + 1) :=
    natCard_sigma_payload_le hn β fun m ↦ (hβ_spec m).1
  refine ⟨PartialCode n d YPayload, inferInstance, partialDecode yDec respectColor,
    natCard_partialCode_le hn hYP_card, fun G hXG ↦ ?_⟩
  obtain ⟨c₀, hc₀⟩ := hcolor n G hXG
  suffices rec_enc : ∀ m : ℕ, ∀ (S : Set (Fin n)) (offset : ℕ),
      S.ncard = m → offset + m ≤ n →
      ∃ (idx : Fin n → Fin n) (lab : Fin n → PartialCode n d YPayload),
        Set.InjOn idx S ∧
        (∀ u ∈ S, ValidBounds c₀ idx lab offset m u) ∧
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v →
          (G.Adj u v ↔ partialDecode yDec respectColor (lab u) (lab v))) by
    obtain ⟨idx, lab, _, _, hadj⟩ := rec_enc n Set.univ 0
      (by rw [Set.ncard_univ, Nat.card_fin]) (by omega)
    exact ⟨lab, fun u v huv ↦ hadj u (Set.mem_univ u) v (Set.mem_univ v) huv⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro S offset hm hoff
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hS0 : S = ∅ := (Set.ncard_eq_zero (s := S)).mp hm
      subst hS0
      exact ⟨id, fun _ ↦ PartialCode.dummy hn d YPayload, by simp, by simp, by simp⟩
    · have hSne : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      by_cases hdisc : respectColor = true ∧ ¬ (G.induce S).Connected
      · rcases hdisc with ⟨_, hnconn⟩
        obtain ⟨s₀, hs₀⟩ := hSne
        let K : Set (Fin n) :=
          {x : Fin n | ∃ hx : x ∈ S, (G.induce S).Reachable ⟨s₀, hs₀⟩ ⟨x, hx⟩}
        let L : Set (Fin n) := S \ K
        have hKS : K ⊆ S := fun _ ⟨hx, _⟩ ↦ hx
        have hs₀K : s₀ ∈ K := ⟨hs₀, Reachable.refl _⟩
        have hKL_disj : Disjoint K L := disjoint_sdiff_self_right
        have hKL_union : K ∪ L = S := by
          ext x; simp only [Set.mem_union, Set.mem_sdiff, L]
          exact ⟨fun h ↦ h.elim (fun hx ↦ hKS hx) And.left,
            fun hx ↦ if hxK : x ∈ K then Or.inl hxK else Or.inr ⟨hx, hxK⟩⟩
        have hLne : L.Nonempty := by
          by_contra hLempty
          rw [Set.not_nonempty_iff_eq_empty] at hLempty
          have hKS_eq : K = S := by rw [← hKL_union, hLempty, Set.union_empty]
          apply hnconn
          have : Nonempty S := ⟨⟨s₀, hs₀⟩⟩
          refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
          have hxK : x ∈ K := hKS_eq ▸ hx
          have hyK : y ∈ K := hKS_eq ▸ hy
          exact hxK.2.symm.trans hyK.2
        have hK_pos : 1 ≤ K.ncard := (Set.ncard_pos (Set.toFinite K)).mpr ⟨s₀, hs₀K⟩
        have hL_pos : 1 ≤ L.ncard := (Set.ncard_pos (Set.toFinite L)).mpr hLne
        have hKL_sum : K.ncard + L.ncard = m := by
          rw [← Set.ncard_union_eq hKL_disj (Set.toFinite K) (Set.toFinite L), hKL_union, hm]
        have hKL_no_adj : ∀ u ∈ K, ∀ v ∈ L, ¬ G.Adj u v := fun u ⟨huS, hr_u⟩ v ⟨hvS, hnK⟩ hadj ↦
          hnK ⟨hvS, hr_u.trans (Adj.reachable (G := G.induce S) hadj)⟩
        obtain ⟨idx₁, lab₁, hinj₁, hbnd₁, hadj₁⟩ :=
          ih K.ncard (by omega) K offset rfl (by omega)
        obtain ⟨idx₂, lab₂, hinj₂, hbnd₂, hadj₂⟩ :=
          ih L.ncard (by omega) L (offset + K.ncard) rfl (by omega)
        let idx : Fin n → Fin n := fun u ↦ if u ∈ K then idx₁ u else idx₂ u
        let lab : Fin n → PartialCode n d YPayload := fun u ↦ if u ∈ K then lab₁ u else lab₂ u
        have hbK : ∀ u ∈ K, ValidBounds c₀ idx lab offset K.ncard u := fun u hu ↦ by
          simpa only [ValidBounds, idx, lab, hu, ↓reduceIte] using hbnd₁ u hu
        have hbL : ∀ u ∈ L, ValidBounds c₀ idx lab (offset + K.ncard) L.ncard u := fun u hu ↦ by
          have huK : u ∉ K := hu.2
          simpa only [ValidBounds, idx, lab, huK, ↓reduceIte] using hbnd₂ u hu
        refine ⟨idx, lab, ?_, ?_, ?_⟩
        · intro u hu v hv heq
          rcases (hKL_union ▸ hu : u ∈ K ∪ L) with huK | huL <;>
            rcases (hKL_union ▸ hv : v ∈ K ∪ L) with hvK | hvL
          · simp only [idx, huK, hvK, ↓reduceIte] at heq; exact hinj₁ huK hvK heq
          · have hbu := hbK u huK; have hbv := hbL v hvL
            rcases hbu with ⟨_, _, _, hu4, hu5, hu6, _, _⟩
            rcases hbv with ⟨hv1, hv2, hv3, _, _, _, _, _⟩
            omega
          · have hbu := hbL u huL; have hbv := hbK v hvK
            rcases hbv with ⟨_, _, _, hv4, hv5, hv6, _, _⟩
            rcases hbu with ⟨hu1, hu2, hu3, _, _, _, _, _⟩
            omega
          · have huK : u ∉ K := huL.2; have hvK : v ∉ K := hvL.2
            simp only [idx, huK, hvK, ↓reduceIte] at heq; exact hinj₂ huL hvL heq
        · intro u hu
          rcases (hKL_union ▸ hu : u ∈ K ∪ L) with huK | huL
          · exact (hbK u huK).mono_outer le_rfl (by omega)
          · exact (hbL u huL).mono_outer (by omega) (by omega)
        · intro u hu v hv huv
          rcases (hKL_union ▸ hu : u ∈ K ∪ L) with huK | huL <;>
            rcases (hKL_union ▸ hv : v ∈ K ∪ L) with hvK | hvL
          · simp only [lab, huK, hvK, ↓reduceIte]; exact hadj₁ u huK v hvK huv
          · exact iff_of_false (hKL_no_adj u huK v hvL)
              (not_partialDecode_of_sep (hbK u huK) (hbL v hvL) le_rfl)
          · rw [G.adj_comm, partialDecode_comm]
            exact iff_of_false (hKL_no_adj v hvK u huL)
              (not_partialDecode_of_sep (hbK v hvK) (hbL u huL) le_rfl)
          · have huK : u ∉ K := huL.2; have hvK : v ∉ K := hvL.2
            simp only [lab, huK, hvK, ↓reduceIte]; exact hadj₂ u huL v hvL huv
      · have hconn_if : respectColor = true → (G.induce S).Connected := fun hrc ↦
          by_contra fun hnc ↦ hdisc ⟨hrc, hnc⟩
        obtain ⟨A, B₁, B₂, hAne, hAS, _, _, hdAB₁, hdAB₂, hdB₁B₂, hunion, hYA,
          hnoB₁B₂, hbndAB⟩ := hdecomp n G c₀ hXG hc₀ S hSne hconn_if
        have hA_pos : 1 ≤ A.ncard := (Set.ncard_pos (Set.toFinite A)).mpr hAne
        have hA_le_n : A.ncard ≤ n :=
          (Set.ncard_le_ncard hAS (Set.toFinite S)).trans (by omega)
        have hsum_m : A.ncard + (B₁.ncard + B₂.ncard) = m := by
          have hdB : Disjoint A (B₁ ∪ B₂) := Disjoint.union_right hdAB₁ hdAB₂
          rw [← Set.ncard_union_eq hdB₁B₂ (Set.toFinite B₁) (Set.toFinite B₂),
            ← Set.ncard_union_eq hdB (Set.toFinite A) (Set.toFinite (B₁ ∪ B₂)), hunion, hm]
        let offA : ℕ := offset + B₁.ncard
        let off₂ : ℕ := offset + B₁.ncard + A.ncard
        obtain ⟨idx₁, lab₁, hinj₁, hbnd₁, hadj₁⟩ :=
          ih B₁.ncard (by omega) B₁ offset rfl (by omega)
        obtain ⟨idx₂, lab₂, hinj₂, hbnd₂, hadj₂⟩ :=
          ih B₂.ncard (by omega) B₂ off₂ rfl (by dsimp [off₂]; omega)
        let mA : IdxM := ⟨A.ncard, hA_pos, hA_le_n⟩
        let eA : A ≃ Fin A.ncard :=
          Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
        let K_A : SimpleGraph (Fin mA.1) := (G.induce A).comap eA.symm
        have hY_KA : Y K_A := hY.of_iso (Iso.comap eA.symm (G.induce A)).symm hYA
        obtain ⟨labYA, hlabYA⟩ := (hβ_spec mA).2 K_A hY_KA
        let idx : Fin n → Fin n := fun u ↦
          if huA : u ∈ A then ⟨offA + (eA ⟨u, huA⟩).1, by dsimp [offA]; omega⟩
          else if u ∈ B₁ then idx₁ u
          else idx₂ u
        have hidx_B₁ : ∀ w ∈ B₁, idx w = idx₁ w := fun w hw ↦ by
          have hwA : w ∉ A := Set.disjoint_right.mp hdAB₁ hw
          simp [idx, hwA, hw]
        have hidx_B₂ : ∀ w ∈ B₂, idx w = idx₂ w := fun w hw ↦ by
          have hwA : w ∉ A := Set.disjoint_right.mp hdAB₂ hw
          have hwB₁ : w ∉ B₁ := Set.disjoint_right.mp hdB₁B₂ hw
          simp [idx, hwA, hwB₁]
        have hinj_idx_B₁ : Set.InjOn idx B₁ := fun x hx y hy hxy ↦ by
          rw [hidx_B₁ x hx, hidx_B₁ y hy] at hxy; exact hinj₁ hx hy hxy
        have hinj_idx_B₂ : Set.InjOn idx B₂ := fun x hx y hy hxy ↦ by
          rw [hidx_B₂ x hx, hidx_B₂ y hy] at hxy; exact hinj₂ hx hy hxy
        let Opp₁ : Fin n → Set (Fin n) := fun v ↦ {w ∈ B₁ | respectColor = false ∨ c₀ v ≠ c₀ w}
        let Opp₂ : Fin n → Set (Fin n) := fun v ↦ {w ∈ B₂ | respectColor = false ∨ c₀ v ≠ c₀ w}
        have hex₁ : ∀ v : A, ∃ (fl : Bool) (ls : Fin d → Option (Fin n)),
            ∀ w ∈ Opp₁ v.1, G.Adj v.1 w ↔ listCheck fl ls (idx w) := fun v ↦
          exists_flag_list_of_bound d G idx (Set.sep_subset _ _) hinj_idx_B₁ v.1
            (hbndAB v.1 v.2).1
        have hex₂ : ∀ v : A, ∃ (fl : Bool) (ls : Fin d → Option (Fin n)),
            ∀ w ∈ Opp₂ v.1, G.Adj v.1 w ↔ listCheck fl ls (idx w) := fun v ↦
          exists_flag_list_of_bound d G idx (Set.sep_subset _ _) hinj_idx_B₂ v.1
            (hbndAB v.1 v.2).2
        let labA : A → PartialCode n d YPayload := fun v ↦
          { yCode := some ⟨mA, labYA (eA v)⟩
            idx := idx v.1
            color := c₀ v.1
            l₁ := ⟨offset, by omega⟩
            r₁ := ⟨offA, by dsimp [offA]; omega⟩
            l₂ := ⟨off₂, by dsimp [off₂]; omega⟩
            r₂ := ⟨offset + m, by omega⟩
            flag₁ := (hex₁ v).choose
            list₁ := (hex₁ v).choose_spec.choose
            flag₂ := (hex₂ v).choose
            list₂ := (hex₂ v).choose_spec.choose }
        let lab : Fin n → PartialCode n d YPayload := fun u ↦
          if huA : u ∈ A then labA ⟨u, huA⟩
          else if u ∈ B₁ then lab₁ u
          else lab₂ u
        have hmem_part : ∀ u ∈ S, u ∈ A ∨ u ∈ B₁ ∨ u ∈ B₂ := fun u hu ↦ by
          rwa [← hunion] at hu
        have hbB₁ : ∀ w ∈ B₁, ValidBounds c₀ idx lab offset B₁.ncard w := fun w hw ↦ by
          have hwA : w ∉ A := Set.disjoint_right.mp hdAB₁ hw
          simpa only [ValidBounds, idx, lab, hwA, hw, ↓reduceDIte, ↓reduceIte] using hbnd₁ w hw
        have hbB₂ : ∀ w ∈ B₂, ValidBounds c₀ idx lab off₂ B₂.ncard w := fun w hw ↦ by
          have hwA : w ∉ A := Set.disjoint_right.mp hdAB₂ hw
          have hwB₁ : w ∉ B₁ := Set.disjoint_right.mp hdB₁B₂ hw
          simpa only [ValidBounds, idx, lab, hwA, hwB₁, ↓reduceDIte, ↓reduceIte] using hbnd₂ w hw
        have hbA : ∀ u (hu : u ∈ A), ValidBounds c₀ idx lab offset m u := fun u hu ↦ by
          have hlt := (eA ⟨u, hu⟩).2
          have hlu : lab u = labA ⟨u, hu⟩ := by simp [lab, hu]
          have hiu : (idx u).1 = offA + (eA ⟨u, hu⟩).1 := by simp [idx, hu]
          dsimp only [ValidBounds]
          rw [hlu]; dsimp only [labA, offA, off₂]
          exact ⟨le_rfl, by omega, by omega, by omega, by omega, le_rfl, rfl, rfl⟩
        have hcross_B₁ : ∀ (v : A) {w : Fin n}, w ∈ B₁ →
            (G.Adj v.1 w ↔ partialDecode yDec respectColor (lab v.1) (lab w)) := by
          intro v w hw
          have hbw := hbB₁ w hw
          rcases hbw with ⟨hw1, hw2, hw3, hw4, hw5, hw6, hwi, hwc⟩
          have hv_lt : (eA v).1 < A.ncard := (eA v).2
          have hidx_v : (idx v.1).1 = offA + (eA v).1 := by simp [idx, v.2]
          have hlab_v : lab v.1 = labA v := by simp [lab, v.2]
          have hnot_eq_rng :
              ¬ ((lab v.1).l₁ = (lab w).l₁ ∧ (lab v.1).r₁ = (lab w).r₁ ∧
                  (lab v.1).l₂ = (lab w).l₂ ∧ (lab v.1).r₂ = (lab w).r₂) := by
            rintro ⟨_, _, hl2, _⟩
            have hval := congrArg Fin.val hl2
            rw [hlab_v] at hval; dsimp [labA, offA, off₂] at hval; omega
          have hnot_rev : ¬ partialDirDecode respectColor (lab w) (lab v.1) := by
            rintro ⟨_, (⟨h, _⟩ | ⟨h, _⟩)⟩ <;>
              (rw [hlab_v] at h; dsimp [labA, offA] at h; omega)
          have h_in_l1 : (lab v.1).l₁.1 ≤ (lab w).idx.1 ∧ (lab w).idx.1 < (lab v.1).r₁.1 := by
            rw [hlab_v, hwi]; dsimp [labA, offA]; omega
          have h_not_l2 : ¬ ((lab v.1).l₂.1 ≤ (lab w).idx.1 ∧ (lab w).idx.1 < (lab v.1).r₂.1) := by
            rw [hlab_v, hwi]; dsimp [labA, offA, off₂]; omega
          have hdec_iff : partialDecode yDec respectColor (lab v.1) (lab w) ↔
              (respectColor = false ∨ c₀ v.1 ≠ c₀ w) ∧
                listCheck (hex₁ v).choose (hex₁ v).choose_spec.choose (idx w) := by
            have hcol_v : (lab v.1).color = c₀ v.1 := by rw [hlab_v]
            have hfl1_v : (lab v.1).flag₁ = (hex₁ v).choose := by rw [hlab_v]
            have hls1_v : (lab v.1).list₁ = (hex₁ v).choose_spec.choose := by rw [hlab_v]
            refine ⟨?_, fun ⟨hc_ok, hlc⟩ ↦
              Or.inr (Or.inl ⟨by rwa [hcol_v, hwc],
                Or.inl ⟨h_in_l1, by rwa [hfl1_v, hls1_v, hwi]⟩⟩)⟩
            rintro (⟨hrng, _⟩ | ⟨hc_ok, (⟨_, hlc⟩ | ⟨hin2, _⟩)⟩ | hrev)
            · exact (hnot_eq_rng hrng).elim
            · rw [hcol_v, hwc] at hc_ok; rw [hfl1_v, hls1_v, hwi] at hlc
              exact ⟨hc_ok, hlc⟩
            · exact (h_not_l2 hin2).elim
            · exact (hnot_rev hrev).elim
          rw [hdec_iff]
          by_cases hcol : respectColor = false ∨ c₀ v.1 ≠ c₀ w
          · simp only [hcol, true_and]
            exact (hex₁ v).choose_spec.choose_spec w ⟨hw, hcol⟩
          · simp only [hcol, false_and, iff_false]
            push Not at hcol
            have hrc : respectColor = true := Bool.eq_true_of_not_eq_false hcol.1
            exact fun hadj ↦ hc₀ hrc v.1 w hadj hcol.2
        have hcross_B₂ : ∀ (v : A) {w : Fin n}, w ∈ B₂ →
            (G.Adj v.1 w ↔ partialDecode yDec respectColor (lab v.1) (lab w)) := by
          intro v w hw
          have hbw := hbB₂ w hw
          rcases hbw with ⟨hw1, hw2, hw3, hw4, hw5, hw6, hwi, hwc⟩
          have hv_lt : (eA v).1 < A.ncard := (eA v).2
          have hidx_v : (idx v.1).1 = offA + (eA v).1 := by simp [idx, v.2]
          have hlab_v : lab v.1 = labA v := by simp [lab, v.2]
          have hnot_eq_rng :
              ¬ ((lab v.1).l₁ = (lab w).l₁ ∧ (lab v.1).r₁ = (lab w).r₁ ∧
                  (lab v.1).l₂ = (lab w).l₂ ∧ (lab v.1).r₂ = (lab w).r₂) := by
            rintro ⟨hl1, _, _, _⟩
            have hval := congrArg Fin.val hl1
            rw [hlab_v] at hval; dsimp [labA, offA, off₂] at hval; omega
          have hnot_rev : ¬ partialDirDecode respectColor (lab w) (lab v.1) := by
            rintro ⟨_, (⟨h, _⟩ | ⟨h, _⟩)⟩ <;>
              (rw [hlab_v] at h; dsimp [labA, offA, off₂] at h; omega)
          have h_not_l1 : ¬ ((lab v.1).l₁.1 ≤ (lab w).idx.1 ∧ (lab w).idx.1 < (lab v.1).r₁.1) := by
            rw [hlab_v, hwi]; dsimp [labA, offA, off₂]; omega
          have h_in_l2 : (lab v.1).l₂.1 ≤ (lab w).idx.1 ∧ (lab w).idx.1 < (lab v.1).r₂.1 := by
            rw [hlab_v, hwi]; dsimp [labA, offA, off₂]; omega
          have hdec_iff : partialDecode yDec respectColor (lab v.1) (lab w) ↔
              (respectColor = false ∨ c₀ v.1 ≠ c₀ w) ∧
                listCheck (hex₂ v).choose (hex₂ v).choose_spec.choose (idx w) := by
            have hcol_v : (lab v.1).color = c₀ v.1 := by rw [hlab_v]
            have hfl2_v : (lab v.1).flag₂ = (hex₂ v).choose := by rw [hlab_v]
            have hls2_v : (lab v.1).list₂ = (hex₂ v).choose_spec.choose := by rw [hlab_v]
            refine ⟨?_, fun ⟨hc_ok, hlc⟩ ↦
              Or.inr (Or.inl ⟨by rwa [hcol_v, hwc],
                Or.inr ⟨h_in_l2, by rwa [hfl2_v, hls2_v, hwi]⟩⟩)⟩
            rintro (⟨hrng, _⟩ | ⟨hc_ok, (⟨hin1, _⟩ | ⟨_, hlc⟩)⟩ | hrev)
            · exact (hnot_eq_rng hrng).elim
            · exact (h_not_l1 hin1).elim
            · rw [hcol_v, hwc] at hc_ok; rw [hfl2_v, hls2_v, hwi] at hlc
              exact ⟨hc_ok, hlc⟩
            · exact (hnot_rev hrev).elim
          rw [hdec_iff]
          by_cases hcol : respectColor = false ∨ c₀ v.1 ≠ c₀ w
          · simp only [hcol, true_and]
            exact (hex₂ v).choose_spec.choose_spec w ⟨hw, hcol⟩
          · simp only [hcol, false_and, iff_false]
            push Not at hcol
            have hrc : respectColor = true := Bool.eq_true_of_not_eq_false hcol.1
            exact fun hadj ↦ hc₀ hrc v.1 w hadj hcol.2
        refine ⟨idx, lab, ?_, ?_, ?_⟩
        · intro u hu v hv heq
          have hval := congrArg Fin.val heq
          rcases hmem_part u hu with huA | huB₁ | huB₂ <;>
            rcases hmem_part v hv with hvA | hvB₁ | hvB₂
          · have hiu : (idx u).1 = offA + (eA ⟨u, huA⟩).1 := by simp [idx, huA]
            have hiv : (idx v).1 = offA + (eA ⟨v, hvA⟩).1 := by simp [idx, hvA]
            have heqA : eA ⟨u, huA⟩ = eA ⟨v, hvA⟩ := Fin.ext (by omega)
            exact congrArg Subtype.val (eA.injective heqA)
          · rcases hbB₁ v hvB₁ with ⟨_, _, _, hv4, hv5, hv6, _, _⟩
            have hiu : (idx u).1 = offA + (eA ⟨u, huA⟩).1 := by simp [idx, huA]
            dsimp [offA] at hiu; omega
          · rcases hbB₂ v hvB₂ with ⟨hv1, hv2, hv3, _, _, _, _, _⟩
            have hu_lt := (eA ⟨u, huA⟩).2
            have hiu : (idx u).1 = offA + (eA ⟨u, huA⟩).1 := by simp [idx, huA]
            dsimp [offA, off₂] at hiu hv1; omega
          · rcases hbB₁ u huB₁ with ⟨_, _, _, hu4, hu5, hu6, _, _⟩
            have hiv : (idx v).1 = offA + (eA ⟨v, hvA⟩).1 := by simp [idx, hvA]
            dsimp [offA] at hiv; omega
          · exact hinj_idx_B₁ huB₁ hvB₁ heq
          · rcases hbB₁ u huB₁ with ⟨_, _, _, hu4, hu5, hu6, _, _⟩
            rcases hbB₂ v hvB₂ with ⟨hv1, hv2, hv3, _, _, _, _, _⟩
            dsimp [off₂] at hv1; omega
          · rcases hbB₂ u huB₂ with ⟨hu1, hu2, hu3, _, _, _, _, _⟩
            have hv_lt := (eA ⟨v, hvA⟩).2
            have hiv : (idx v).1 = offA + (eA ⟨v, hvA⟩).1 := by simp [idx, hvA]
            dsimp [offA, off₂] at hiv hu1; omega
          · rcases hbB₁ v hvB₁ with ⟨_, _, _, hv4, hv5, hv6, _, _⟩
            rcases hbB₂ u huB₂ with ⟨hu1, hu2, hu3, _, _, _, _, _⟩
            dsimp [off₂] at hu1; omega
          · exact hinj_idx_B₂ huB₂ hvB₂ heq
        · intro u hu
          rcases hmem_part u hu with huA | huB₁ | huB₂
          · exact hbA u huA
          · exact (hbB₁ u huB₁).mono_outer le_rfl (by omega)
          · exact (hbB₂ u huB₂).mono_outer (by dsimp [off₂]; omega) (by dsimp [off₂]; omega)
        · intro u hu v hv huv
          rcases hmem_part u hu with huA | huB₁ | huB₂ <;>
            rcases hmem_part v hv with hvA | hvB₁ | hvB₂
          · have hlu : lab u = labA ⟨u, huA⟩ := by simp [lab, huA]
            have hlv : lab v = labA ⟨v, hvA⟩ := by simp [lab, hvA]
            rw [hlu, hlv]
            have hnot_dir : ∀ x y : A,
                ¬ partialDirDecode respectColor (labA x) (labA y) := by
              intro x y
              have hy_lt := (eA y).2
              rintro ⟨_, (⟨h, _⟩ | ⟨h, _⟩)⟩ <;>
                (simp only [labA, idx, y.2, ↓reduceDIte] at h; dsimp [offA, off₂] at h; omega)
            have hne_eA : eA ⟨u, huA⟩ ≠ eA ⟨v, hvA⟩ :=
              fun h ↦ huv (congrArg Subtype.val (eA.injective h))
            have hKA_u : K_A.Adj (eA ⟨u, huA⟩) (eA ⟨v, hvA⟩) ↔ G.Adj u v := by simp [K_A]
            rw [← hKA_u]
            refine ⟨fun hadj ↦ Or.inl ⟨⟨rfl, rfl, rfl, rfl⟩,
                ⟨mA, labYA (eA ⟨u, huA⟩)⟩, ⟨mA, labYA (eA ⟨v, hvA⟩)⟩, rfl, rfl,
                ⟨rfl, (hlabYA _ _ hne_eA).mp hadj⟩,
                ⟨rfl, (hlabYA _ _ hne_eA.symm).mp hadj.symm⟩⟩, ?_⟩
            rintro (⟨_, yu, yv, hyu, hyv, ⟨hm_eq, hdec⟩, _⟩ | hd1 | hd2)
            · dsimp [labA] at hyu hyv
              cases Option.some.inj hyu; cases Option.some.inj hyv; cases hm_eq
              exact (hlabYA _ _ hne_eA).mpr hdec
            · exact (hnot_dir _ _ hd1).elim
            · exact (hnot_dir _ _ hd2).elim
          · exact hcross_B₁ ⟨u, huA⟩ hvB₁
          · exact hcross_B₂ ⟨u, huA⟩ hvB₂
          · rw [G.adj_comm, partialDecode_comm]
            exact hcross_B₁ ⟨v, hvA⟩ huB₁
          · have huA : u ∉ A := Set.disjoint_right.mp hdAB₁ huB₁
            have hvA : v ∉ A := Set.disjoint_right.mp hdAB₁ hvB₁
            simp only [lab, huA, hvA, huB₁, hvB₁, ↓reduceDIte, ↓reduceIte]
            exact hadj₁ u huB₁ v hvB₁ huv
          · exact iff_of_false (hnoB₁B₂ u huB₁ v hvB₂)
              (not_partialDecode_of_sep (hbB₁ u huB₁) (hbB₂ v hvB₂) (by dsimp [off₂]; omega))
          · rw [G.adj_comm, partialDecode_comm]
            exact hcross_B₂ ⟨v, hvA⟩ huB₂
          · rw [G.adj_comm, partialDecode_comm]
            exact iff_of_false (hnoB₁B₂ v hvB₁ u huB₂)
              (not_partialDecode_of_sep (hbB₁ v hvB₁) (hbB₂ u huB₂) (by dsimp [off₂]; omega))
          · have huA : u ∉ A := Set.disjoint_right.mp hdAB₂ huB₂
            have hvA : v ∉ A := Set.disjoint_right.mp hdAB₂ hvB₂
            have huB₁ : u ∉ B₁ := Set.disjoint_right.mp hdB₁B₂ huB₂
            have hvB₁ : v ∉ B₁ := Set.disjoint_right.mp hdB₁B₂ hvB₂
            simp only [lab, huA, hvA, huB₁, hvB₁, ↓reduceDIte, ↓reduceIte]
            exact hadj₂ u huB₂ v hvB₂ huv

private def induceInduceIso {V : Type*} (G : SimpleGraph V) {S : Set V} (A' : Set S) :
    (G.induce S).induce A' ≃g G.induce (Subtype.val '' A') where
  toFun x := ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨⟨y.1, y.2.choose_spec.2 ▸ y.2.choose.2⟩, by
    have heq : y.2.choose = ⟨y.1, y.2.choose_spec.2 ▸ y.2.choose.2⟩ :=
      Subtype.ext y.2.choose_spec.2
    exact heq ▸ y.2.choose_spec.1⟩
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl
  map_rel_iff' := Iff.rfl

private lemma connected_bool_eq_or_not {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {c₁ c₂ : V → Bool}
    (hc₁ : ∀ {x y : V}, G.Adj x y → c₁ x ≠ c₁ y)
    (hc₂ : ∀ {x y : V}, G.Adj x y → c₂ x ≠ c₂ y) :
    (∀ x : V, c₁ x = c₂ x) ∨ (∀ x : V, c₁ x = !c₂ x) := by
  have hconst : ∀ {x y : V} (w : G.Walk x y), (c₁ x != c₂ x) = (c₁ y != c₂ y) := by
    intro x y w; induction w with
    | nil => rfl
    | @cons u v z huv _ ih =>
      refine Eq.trans ?_ ih
      have h1 := hc₁ huv; have h2 := hc₂ huv
      cases h1u : c₁ u <;> cases h1v : c₁ v <;> cases h2u : c₂ u <;> cases h2v : c₂ v <;> simp_all
  obtain ⟨v₀⟩ := hconn.nonempty
  cases h0 : (c₁ v₀ != c₂ v₀)
  · refine Or.inl fun x ↦ ?_; obtain ⟨w⟩ := hconn v₀ x
    have hx := (hconst w).symm.trans h0
    cases h1x : c₁ x <;> cases h2x : c₂ x <;> simp_all
  · refine Or.inr fun x ↦ ?_; obtain ⟨w⟩ := hconn v₀ x
    have hx := (hconst w).symm.trans h0
    cases h1x : c₁ x <;> cases h2x : c₂ x <;> simp_all

/-- **Theorem 4**: Two-sided partial covering criterion for
implicit representations. Let `X` be a hereditary graph class, `Y` an isomorphism-closed graph
class admitting an implicit representation, and `d : ℕ`. If every finite nonempty graph `G` in `X`
admits a vertex partition `A ∪ (B₁ ∪ B₂) = Set.univ` with `A` nonempty, `Y (G.induce A)`, no edges
between `B₁` and `B₂`, and every `v ∈ A` having at most `d` neighbors or at most `d` non-neighbors
in `B₁` and at most `d` neighbors or at most `d` non-neighbors in `B₂`, then `X` admits an
implicit representation. -/
theorem thm_partial_general {X Y : GraphClass}
    (hX : IsHereditaryGraphClass X) (hY : IsGraphClass Y)
    (hY_imp : AdmitsImplicitRepresentation Y) (d : ℕ)
    (hpart : ∀ ⦃V : Type⦄ [Finite V] [Nonempty V] (G : SimpleGraph V), X G →
      ∃ A B₁ B₂ : Set V,
        A.Nonempty ∧ Disjoint A B₁ ∧ Disjoint A B₂ ∧ Disjoint B₁ B₂ ∧
        A ∪ (B₁ ∪ B₂) = Set.univ ∧ Y (G.induce A) ∧
        (∀ x ∈ B₁, ∀ y ∈ B₂, ¬ G.Adj x y) ∧
        (∀ v ∈ A,
          ((G.neighborSet v ∩ B₁).ncard ≤ d ∨ (B₁ \ G.neighborSet v).ncard ≤ d) ∧
          ((G.neighborSet v ∩ B₂).ncard ≤ d ∨ (B₂ \ G.neighborSet v).ncard ≤ d))) :
    AdmitsImplicitRepresentation X := by
  refine partial_covering_engine hX hY hY_imp d false
    (fun _ _ _ ↦ ⟨fun _ ↦ false, fun h ↦ Bool.noConfusion h⟩)
    fun n G c₀ hXG _ S hSne _ ↦ ?_
  have : Nonempty S := hSne.to_subtype
  obtain ⟨A', B₁', B₂', hAne, hdAB₁, hdAB₂, hdB₁B₂, huniv, hYA', hno, hbnd⟩ :=
    hpart (G.induce S) (hX.induce G S hXG)
  let A : Set (Fin n) := Subtype.val '' A'
  let B₁ : Set (Fin n) := Subtype.val '' B₁'
  let B₂ : Set (Fin n) := Subtype.val '' B₂'
  have hinj : Function.Injective (Subtype.val : S → Fin n) := Subtype.val_injective
  have hunion : A ∪ (B₁ ∪ B₂) = S := by
    dsimp only [A, B₁, B₂]
    rw [← Set.image_union, ← Set.image_union, huniv, Set.image_univ, Subtype.range_coe]
  refine ⟨A, B₁, B₂, hAne.image _, by rintro _ ⟨x, _, rfl⟩; exact x.2,
    by rintro _ ⟨x, _, rfl⟩; exact x.2, by rintro _ ⟨x, _, rfl⟩; exact x.2,
    Set.disjoint_image_of_injective hinj hdAB₁, Set.disjoint_image_of_injective hinj hdAB₂,
    Set.disjoint_image_of_injective hinj hdB₁B₂, hunion,
    hY.of_iso (induceInduceIso G A') hYA', ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hadj; exact hno x hx y hy hadj
  · rintro _ ⟨v, hv, rfl⟩
    have h1eq : {w ∈ B₁ | false = false ∨ c₀ v.1 ≠ c₀ w} = B₁ := by simp
    have h2eq : {w ∈ B₂ | false = false ∨ c₀ v.1 ≠ c₀ w} = B₂ := by simp
    rw [h1eq, h2eq]
    have hnb1 : Subtype.val '' ((G.induce S).neighborSet v ∩ B₁') = G.neighborSet v.1 ∩ B₁ := by
      ext w; simp only [Set.mem_image, Set.mem_inter_iff, mem_neighborSet, B₁]
      exact ⟨by rintro ⟨u, ⟨hadj, hu⟩, rfl⟩; exact ⟨hadj, u, hu, rfl⟩,
        by rintro ⟨hadj, u, hu, rfl⟩; exact ⟨u, ⟨hadj, hu⟩, rfl⟩⟩
    have hsd1 : Subtype.val '' (B₁' \ (G.induce S).neighborSet v) = B₁ \ G.neighborSet v.1 := by
      ext w; simp only [Set.mem_image, Set.mem_sdiff, mem_neighborSet, B₁]
      exact ⟨by rintro ⟨u, ⟨hu, hna⟩, rfl⟩; exact ⟨⟨u, hu, rfl⟩, hna⟩,
        by rintro ⟨⟨u, hu, rfl⟩, hna⟩; exact ⟨u, ⟨hu, hna⟩, rfl⟩⟩
    have hnb2 : Subtype.val '' ((G.induce S).neighborSet v ∩ B₂') = G.neighborSet v.1 ∩ B₂ := by
      ext w; simp only [Set.mem_image, Set.mem_inter_iff, mem_neighborSet, B₂]
      exact ⟨by rintro ⟨u, ⟨hadj, hu⟩, rfl⟩; exact ⟨hadj, u, hu, rfl⟩,
        by rintro ⟨hadj, u, hu, rfl⟩; exact ⟨u, ⟨hadj, hu⟩, rfl⟩⟩
    have hsd2 : Subtype.val '' (B₂' \ (G.induce S).neighborSet v) = B₂ \ G.neighborSet v.1 := by
      ext w; simp only [Set.mem_image, Set.mem_sdiff, mem_neighborSet, B₂]
      exact ⟨by rintro ⟨u, ⟨hu, hna⟩, rfl⟩; exact ⟨⟨u, hu, rfl⟩, hna⟩,
        by rintro ⟨⟨u, hu, rfl⟩, hna⟩; exact ⟨u, ⟨hu, hna⟩, rfl⟩⟩
    rw [← hnb1, ← hsd1, ← hnb2, ← hsd2,
      Set.ncard_image_of_injective _ hinj, Set.ncard_image_of_injective _ hinj,
      Set.ncard_image_of_injective _ hinj, Set.ncard_image_of_injective _ hinj]
    exact hbnd v hv

/-- **Theorem 3**: One-sided partial covering criterion for implicit
representations. If every finite nonempty graph `G` in a hereditary class `X` contains a nonempty
subset `A` inducing a graph in `Y` such that every vertex of `A` has at most `d` neighbors or at
most `d` non-neighbors in `V(G) \ A`, then `X` admits an implicit representation. -/
theorem thm_partial {X Y : GraphClass}
    (hX : IsHereditaryGraphClass X) (hY : IsGraphClass Y)
    (hY_imp : AdmitsImplicitRepresentation Y) (d : ℕ)
    (hpart : ∀ ⦃V : Type⦄ [Finite V] [Nonempty V] (G : SimpleGraph V), X G →
      ∃ A : Set V, A.Nonempty ∧ Y (G.induce A) ∧
        ∀ v ∈ A, (G.neighborSet v ∩ Aᶜ).ncard ≤ d ∨ (Aᶜ \ G.neighborSet v).ncard ≤ d) :
    AdmitsImplicitRepresentation X := by
  refine thm_partial_general hX hY hY_imp d fun V _ _ G hXG ↦ ?_
  obtain ⟨A, hAne, hYA, hbnd⟩ := hpart G hXG
  refine ⟨A, Aᶜ, ∅, hAne, disjoint_compl_right, Set.disjoint_empty A, Set.disjoint_empty Aᶜ,
    by simp, hYA, fun _ _ _ hy ↦ hy.elim, fun v hv ↦ ⟨hbnd v hv, Or.inl (by simp)⟩⟩

/-- **Theorem 5, connected form**: Bipartite two-sided partial
covering criterion on connected graphs. -/
theorem thm_partial_bip_connected {X Y : GraphClass}
    (hX : IsHereditaryGraphClass X)
    (hbipX : ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → G.IsBipartite)
    (hY : IsGraphClass Y) (hY_imp : AdmitsImplicitRepresentation Y) (d : ℕ)
    (hpart : ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → G.Connected →
      ∃ U W A B₁ B₂ : Set V,
        G.IsBipartiteWith U W ∧ U ∪ W = Set.univ ∧
        A.Nonempty ∧ Disjoint A B₁ ∧ Disjoint A B₂ ∧ Disjoint B₁ B₂ ∧
        A ∪ (B₁ ∪ B₂) = Set.univ ∧ Y (G.induce A) ∧
        (∀ x ∈ B₁, ∀ y ∈ B₂, ¬ G.Adj x y) ∧
        (∀ v ∈ A,
          let Opp₁ := @ite _ (v ∈ U) (Classical.propDecidable _) (B₁ ∩ W) (B₁ ∩ U)
          let Opp₂ := @ite _ (v ∈ U) (Classical.propDecidable _) (B₂ ∩ W) (B₂ ∩ U)
          ((G.neighborSet v ∩ Opp₁).ncard ≤ d ∨ (Opp₁ \ G.neighborSet v).ncard ≤ d) ∧
          ((G.neighborSet v ∩ Opp₂).ncard ≤ d ∨ (Opp₂ \ G.neighborSet v).ncard ≤ d))) :
    AdmitsImplicitRepresentation X := by
  refine partial_covering_engine hX hY hY_imp d true
    (fun n G hXG ↦ by
      obtain ⟨col⟩ := hbipX G hXG
      refine ⟨fun x ↦ decide (col x = 0), fun _ x y hadj heq ↦ ?_⟩
      have hne := col.valid hadj
      by_cases hx : col x = 0 <;> by_cases hy : col y = 0
      · exact hne (hx.trans hy.symm)
      · simp [hx, hy] at heq
      · simp [hx, hy] at heq
      · have hx1 : (col x).1 = 1 := by
          have := (col x).2; have : (col x).1 ≠ 0 := fun h ↦ hx (Fin.ext h); omega
        have hy1 : (col y).1 = 1 := by
          have := (col y).2; have : (col y).1 ≠ 0 := fun h ↦ hy (Fin.ext h); omega
        exact hne (Fin.ext (hx1.trans hy1.symm)))
    fun n G c₀ hXG hc₀ S _ hconn_if ↦ ?_
  classical
  have hconn : (G.induce S).Connected := hconn_if rfl
  obtain ⟨U', W', A', B₁', B₂', hbip, hunivUW, hAne, hdAB₁, hdAB₂, hdB₁B₂, huniv, hYA',
    hno, hbnd⟩ := hpart (G.induce S) (hX.induce G S hXG) hconn
  let cS : S → Bool := fun x ↦ c₀ x.1
  let cU : S → Bool := fun x ↦ decide (x ∈ U')
  have hcS_valid : ∀ {x y : S}, (G.induce S).Adj x y → cS x ≠ cS y :=
    fun hadj ↦ hc₀ rfl _ _ hadj
  have hcU_valid : ∀ {x y : S}, (G.induce S).Adj x y → cU x ≠ cU y := fun {x y} hadj ↦ by
    rcases hbip.mem_of_adj hadj with ⟨hxU, hyW⟩ | ⟨hxW, hyU⟩
    · have hy_notU : y ∉ U' := Set.disjoint_right.mp hbip.disjoint hyW
      simp [cU, hxU, hy_notU]
    · have hx_notU : x ∉ U' := Set.disjoint_right.mp hbip.disjoint hxW
      simp [cU, hx_notU, hyU]
  have hcol_rel := connected_bool_eq_or_not hconn hcS_valid hcU_valid
  have hopp_iff : ∀ v w : S,
      (c₀ v.1 ≠ c₀ w.1) ↔ (if v ∈ U' then w ∈ W' else w ∈ U') := fun v w ↦ by
    have hdiff : (cS v ≠ cS w) ↔ (cU v ≠ cU w) := by
      rcases hcol_rel with heq | hneg
      · rw [heq v, heq w]
      · rw [hneg v, hneg w]; cases cU v <;> cases cU w <;> decide
    have hw_notU_iff : w ∉ U' ↔ w ∈ W' :=
      ⟨fun hnU ↦ (Set.mem_union w U' W' |>.mp (hunivUW ▸ Set.mem_univ w)).resolve_left hnU,
       fun hwW ↦ Set.disjoint_right.mp hbip.disjoint hwW⟩
    change (cS v ≠ cS w) ↔ _
    rw [hdiff]
    by_cases hvU : v ∈ U' <;> by_cases hwU : w ∈ U'
    · simp [cU, hvU, hwU, Set.disjoint_left.mp hbip.disjoint hwU]
    · simp [cU, hvU, hwU, hw_notU_iff.mp hwU]
    · simp [cU, hvU, hwU]
    · simp [cU, hvU, hwU]
  let A : Set (Fin n) := Subtype.val '' A'
  let B₁ : Set (Fin n) := Subtype.val '' B₁'
  let B₂ : Set (Fin n) := Subtype.val '' B₂'
  have hinj : Function.Injective (Subtype.val : S → Fin n) := Subtype.val_injective
  have hunion : A ∪ (B₁ ∪ B₂) = S := by
    dsimp only [A, B₁, B₂]
    rw [← Set.image_union, ← Set.image_union, huniv, Set.image_univ, Subtype.range_coe]
  refine ⟨A, B₁, B₂, hAne.image _, by rintro _ ⟨x, _, rfl⟩; exact x.2,
    by rintro _ ⟨x, _, rfl⟩; exact x.2, by rintro _ ⟨x, _, rfl⟩; exact x.2,
    Set.disjoint_image_of_injective hinj hdAB₁, Set.disjoint_image_of_injective hinj hdAB₂,
    Set.disjoint_image_of_injective hinj hdB₁B₂, hunion,
    hY.of_iso (induceInduceIso G A') hYA', ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hadj; exact hno x hx y hy hadj
  · rintro _ ⟨v, hv, rfl⟩
    let O₁' : Set S := if v ∈ U' then B₁' ∩ W' else B₁' ∩ U'
    let O₂' : Set S := if v ∈ U' then B₂' ∩ W' else B₂' ∩ U'
    have hO₁ : Subtype.val '' O₁' = {w ∈ B₁ | true = false ∨ c₀ v.1 ≠ c₀ w} := by
      ext w; simp only [Set.mem_image, Bool.true_eq_false, false_or, B₁, O₁']
      constructor
      · rintro ⟨u, hu, rfl⟩
        by_cases hvU : v ∈ U' <;> simp only [hvU, ↓reduceIte, Set.mem_inter_iff] at hu
        · exact ⟨⟨u, hu.1, rfl⟩, (hopp_iff v u).mpr (by simp [hvU, hu.2])⟩
        · exact ⟨⟨u, hu.1, rfl⟩, (hopp_iff v u).mpr (by simp [hvU, hu.2])⟩
      · rintro ⟨⟨u, huB, rfl⟩, hne_c⟩
        have hopp := (hopp_iff v u).mp hne_c
        by_cases hvU : v ∈ U' <;> simp only [hvU, ↓reduceIte] at hopp ⊢
        exacts [⟨u, ⟨huB, hopp⟩, rfl⟩, ⟨u, ⟨huB, hopp⟩, rfl⟩]
    have hO₂ : Subtype.val '' O₂' = {w ∈ B₂ | true = false ∨ c₀ v.1 ≠ c₀ w} := by
      ext w; simp only [Set.mem_image, Bool.true_eq_false, false_or, B₂, O₂']
      constructor
      · rintro ⟨u, hu, rfl⟩
        by_cases hvU : v ∈ U' <;> simp only [hvU, ↓reduceIte, Set.mem_inter_iff] at hu
        · exact ⟨⟨u, hu.1, rfl⟩, (hopp_iff v u).mpr (by simp [hvU, hu.2])⟩
        · exact ⟨⟨u, hu.1, rfl⟩, (hopp_iff v u).mpr (by simp [hvU, hu.2])⟩
      · rintro ⟨⟨u, huB, rfl⟩, hne_c⟩
        have hopp := (hopp_iff v u).mp hne_c
        by_cases hvU : v ∈ U' <;> simp only [hvU, ↓reduceIte] at hopp ⊢
        exacts [⟨u, ⟨huB, hopp⟩, rfl⟩, ⟨u, ⟨huB, hopp⟩, rfl⟩]
    rw [← hO₁, ← hO₂]
    have hnb1 : Subtype.val '' ((G.induce S).neighborSet v ∩ O₁') =
        G.neighborSet v.1 ∩ Subtype.val '' O₁' := by
      ext w; simp only [Set.mem_image, Set.mem_inter_iff, mem_neighborSet]
      exact ⟨by rintro ⟨u, ⟨hadj, hu⟩, rfl⟩; exact ⟨hadj, u, hu, rfl⟩,
        by rintro ⟨hadj, u, hu, rfl⟩; exact ⟨u, ⟨hadj, hu⟩, rfl⟩⟩
    have hsd1 : Subtype.val '' (O₁' \ (G.induce S).neighborSet v) =
        (Subtype.val '' O₁') \ G.neighborSet v.1 := by
      ext w; simp only [Set.mem_image, Set.mem_sdiff, mem_neighborSet]
      exact ⟨by rintro ⟨u, ⟨hu, hna⟩, rfl⟩; exact ⟨⟨u, hu, rfl⟩, hna⟩,
        by rintro ⟨⟨u, hu, rfl⟩, hna⟩; exact ⟨u, ⟨hu, hna⟩, rfl⟩⟩
    have hnb2 : Subtype.val '' ((G.induce S).neighborSet v ∩ O₂') =
        G.neighborSet v.1 ∩ Subtype.val '' O₂' := by
      ext w; simp only [Set.mem_image, Set.mem_inter_iff, mem_neighborSet]
      exact ⟨by rintro ⟨u, ⟨hadj, hu⟩, rfl⟩; exact ⟨hadj, u, hu, rfl⟩,
        by rintro ⟨hadj, u, hu, rfl⟩; exact ⟨u, ⟨hadj, hu⟩, rfl⟩⟩
    have hsd2 : Subtype.val '' (O₂' \ (G.induce S).neighborSet v) =
        (Subtype.val '' O₂') \ G.neighborSet v.1 := by
      ext w; simp only [Set.mem_image, Set.mem_sdiff, mem_neighborSet]
      exact ⟨by rintro ⟨u, ⟨hu, hna⟩, rfl⟩; exact ⟨⟨u, hu, rfl⟩, hna⟩,
        by rintro ⟨⟨u, hu, rfl⟩, hna⟩; exact ⟨u, ⟨hu, hna⟩, rfl⟩⟩
    rw [← hnb1, ← hsd1, ← hnb2, ← hsd2,
      Set.ncard_image_of_injective _ hinj, Set.ncard_image_of_injective _ hinj,
      Set.ncard_image_of_injective _ hinj, Set.ncard_image_of_injective _ hinj]
    exact hbnd v hv

/-- **Theorem 5**: Bipartite two-sided partial covering criterion for
implicit representations. -/
theorem thm_partial_bip {X Y : GraphClass}
    (hX : IsHereditaryGraphClass X)
    (hbipX : ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → G.IsBipartite)
    (hY : IsGraphClass Y) (hY_imp : AdmitsImplicitRepresentation Y) (d : ℕ)
    (hpart : ∀ ⦃V : Type⦄ [Finite V] [Nonempty V] (G : SimpleGraph V), X G →
      ∃ U W A B₁ B₂ : Set V,
        G.IsBipartiteWith U W ∧ U ∪ W = Set.univ ∧
        A.Nonempty ∧ Disjoint A B₁ ∧ Disjoint A B₂ ∧ Disjoint B₁ B₂ ∧
        A ∪ (B₁ ∪ B₂) = Set.univ ∧ Y (G.induce A) ∧
        (∀ x ∈ B₁, ∀ y ∈ B₂, ¬ G.Adj x y) ∧
        (∀ v ∈ A,
          let Opp₁ := @ite _ (v ∈ U) (Classical.propDecidable _) (B₁ ∩ W) (B₁ ∩ U)
          let Opp₂ := @ite _ (v ∈ U) (Classical.propDecidable _) (B₂ ∩ W) (B₂ ∩ U)
          ((G.neighborSet v ∩ Opp₁).ncard ≤ d ∨ (Opp₁ \ G.neighborSet v).ncard ≤ d) ∧
          ((G.neighborSet v ∩ Opp₂).ncard ≤ d ∨ (Opp₂ \ G.neighborSet v).ncard ≤ d))) :
    AdmitsImplicitRepresentation X :=
  thm_partial_bip_connected hX hbipX hY hY_imp d fun V _ G hXG hconn ↦
    @hpart V _ hconn.nonempty G hXG

/-- Single-vertex specialization of Theorem 5: if every finite nonempty graph in a hereditary
bipartite class `X` admits a bipartition `(U, W)` and a vertex `v` of degree at most `d` or
opposite-part non-degree (bi-codegree) at most `d`, then `X` admits an implicit representation. -/
theorem admitsImplicitRepresentation_of_bipartite_deg_or_biCodegree {X : GraphClass}
    (hX : IsHereditaryGraphClass X)
    (hbipX : ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → G.IsBipartite) (d : ℕ)
    (hvert : ∀ ⦃V : Type⦄ [Finite V] [Nonempty V] (G : SimpleGraph V), X G →
      ∃ U W : Set V, G.IsBipartiteWith U W ∧ U ∪ W = Set.univ ∧
        ∃ v : V, (G.neighborSet v).ncard ≤ d ∨
          (@ite _ (v ∈ U) (Classical.propDecidable _) W U \ G.neighborSet v).ncard ≤ d) :
    AdmitsImplicitRepresentation X := by
  classical
  refine thm_partial_bip hX hbipX isHereditaryGraphClass_cliqueOrIndepClass.isGraphClass
    admitsImplicitRepresentation_cliqueOrIndepClass d fun V _ _ G hXG ↦ ?_
  obtain ⟨U, W, hbip, huniv, v, hv⟩ := hvert G hXG
  refine ⟨U, W, {v}, {v}ᶜ, ∅, hbip, huniv, Set.singleton_nonempty v, disjoint_compl_right,
    Set.disjoint_empty _, Set.disjoint_empty _, by simp,
    Or.inr (by
      ext x y; simp only [comap_adj, Function.Embedding.coe_subtype, bot_adj, iff_false]
      exact fun hadj ↦ G.ne_of_adj hadj (x.2.trans y.2.symm)),
    fun _ _ _ hy ↦ hy.elim, fun u hu ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hu]
  refine ⟨?_, Or.inl (by by_cases hvU : v ∈ U <;> simp [hvU])⟩
  rcases hv with hdeg | hcodeg
  · exact Or.inl <| (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)).trans hdeg
  · refine Or.inr <| (Set.ncard_le_ncard (fun x hx ↦ ?_) (Set.toFinite _)).trans hcodeg
    by_cases hvU : v ∈ U <;> simp only [hvU, ↓reduceIte, Set.mem_sdiff, Set.mem_inter_iff] at hx ⊢
    exacts [⟨hx.1.2, hx.2⟩, ⟨hx.1.2, hx.2⟩]

end PartialCovering

end Papers.arxiv_2303_04453

