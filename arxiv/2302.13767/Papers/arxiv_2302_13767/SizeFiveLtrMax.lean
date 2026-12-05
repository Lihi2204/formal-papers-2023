module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Du, Philip B. Zhang, "Enumerations of
   some pattern-avoiding Fishburn permutations", arXiv:2302.13767,
   https://arxiv.org/abs/2302.13767v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13767.InsertionHelpers

import Mathlib.Data.Fintype.Powerset

/-!
# Left-to-Right Maxima Bijection on `F_n(321, 3142)`

Formalization of the left-to-right maxima characterization and bijection for `F_n(321, 3142)`
from Subsection 4.1 of Yujie Du and Philip B. Zhang, *On enumeration of pattern-avoiding Fishburn
permutations* (`arXiv:2302.13767v1`, staged in `Fishburn.tex`),
under standard Lean axioms:

- Left-to-right maximum positions (`IsLeftToRightMax`) and value finsets (`leftToRightMaxima`) of
  a permutation `ω : Perm (Fin n)`.
- Block-decomposition behavior of `leftToRightMaxima` on `castPerm` and
  `directSum (headLastPerm k) τ`.
- Canonical equivalence `fishburn3142LeftToRightMaximaEquiv` between
  `F_{m+1}(321, 3142)` and subsets of `Fin (m + 1)` containing the maximum element `Fin.last m`,
  bijective proof of `|F_{m+1}(321, 3142)| = 2 ^ m`, and verification of the paper's length-`7`
  example `[3, 1, 2, 4, 7, 5, 6] ↦ {3, 4, 7}`.

## Main declarations

- `Papers.arxiv_2302_13767.IsLeftToRightMax`,
  `Papers.arxiv_2302_13767.leftToRightMaxima`: left-to-right maximum predicate and value
  finset.
- `Papers.arxiv_2302_13767.fishburn3142LeftToRightMaximaEquiv`: canonical bijection between
  `F_{m+1}(321, 3142)` and `{S : Finset (Fin (m + 1)) // Fin.last m ∈ S}`.
- `Papers.arxiv_2302_13767.card_fishburnAvoiding_perm321_perm3142_via_ltrMax`: bijective
  derivation of `|F_{m+1}(321, 3142)| = 2 ^ m`.
- `Papers.arxiv_2302_13767.ltr_max_paper_example_fin7`,
  `Papers.arxiv_2302_13767.ltr_max_witnesses`: concrete evaluation witnesses.

## Source correspondence

- `Fishburn.tex` (`arXiv:2302.13767v1`):
  - Subsection 4.1 (lines 874–875, left-to-right maxima bijection on `F_n(321, 3142)` and
    length-`7` example `3 1 2 4 7 5 6`): `IsLeftToRightMax`, `leftToRightMaxima`,
    `fishburn3142LeftToRightMaximaEquiv`, `ltr_max_paper_example_fin7`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13767

open Equiv
open Equiv.Perm hiding Disjoint

section LeftToRightMaximaDefs

/-- Position `i : Fin n` is a *left-to-right maximum* of `ω : Perm (Fin n)` when `ω j < ω i` for
every position `j < i` strictly to its left. -/
@[expose] def IsLeftToRightMax {n : ℕ} (ω : Perm (Fin n)) (i : Fin n) : Prop :=
  ∀ j : Fin n, j < i → ω j < ω i

/-- Definitional unfolding of `IsLeftToRightMax`. -/
theorem isLeftToRightMax_def {n : ℕ} (ω : Perm (Fin n)) (i : Fin n) :
    IsLeftToRightMax ω i ↔ ∀ j : Fin n, j < i → ω j < ω i := Iff.rfl

@[simp, grind =] theorem isLeftToRightMax_iff {n : ℕ} (ω : Perm (Fin n)) (i : Fin n) :
    IsLeftToRightMax ω i ↔ ∀ j : Fin n, j < i → ω j < ω i := Iff.rfl

/-- Computable `DecidablePred` instance for `IsLeftToRightMax`. -/
instance instDecidablePredIsLeftToRightMax {n : ℕ} (ω : Perm (Fin n)) :
    DecidablePred (IsLeftToRightMax ω) :=
  fun _ ↦ Fintype.decidableForallFintype

/-- The finset of left-to-right maximum values of `ω : Perm (Fin n)`. -/
@[expose] def leftToRightMaxima {n : ℕ} (ω : Perm (Fin n)) : Finset (Fin n) :=
  (Finset.univ.filter (IsLeftToRightMax ω)).image ω

/-- Definitional unfolding of `leftToRightMaxima`. -/
theorem leftToRightMaxima_def {n : ℕ} (ω : Perm (Fin n)) :
    leftToRightMaxima ω = (Finset.univ.filter (IsLeftToRightMax ω)).image ω := rfl

/-- Value `v` belongs to `leftToRightMaxima ω` iff `ω.symm v` is a left-to-right maximum
position of `ω`. -/
theorem mem_leftToRightMaxima {n : ℕ} {ω : Perm (Fin n)} {v : Fin n} :
    v ∈ leftToRightMaxima ω ↔ IsLeftToRightMax ω (ω.symm v) := by
  rw [leftToRightMaxima_def, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Equiv.symm_apply_apply]
    exact (Finset.mem_filter.mp hi).2
  · intro hv
    exact ⟨ω.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, ω.apply_symm_apply v⟩

@[simp, grind =] theorem mem_leftToRightMaxima_iff {n : ℕ} {ω : Perm (Fin n)} {v : Fin n} :
    v ∈ leftToRightMaxima ω ↔ ∀ j : Fin n, j < ω.symm v → ω j < v := by
  rw [mem_leftToRightMaxima, isLeftToRightMax_iff]
  simp only [Equiv.apply_symm_apply]

/-- Entry `ω i` belongs to `leftToRightMaxima ω` iff `i` is a left-to-right maximum position. -/
theorem apply_mem_leftToRightMaxima_iff {n : ℕ} {ω : Perm (Fin n)} (i : Fin n) :
    ω i ∈ leftToRightMaxima ω ↔ IsLeftToRightMax ω i := by
  rw [mem_leftToRightMaxima, Equiv.symm_apply_apply]

/-- The initial entry `ω 0` is always a left-to-right maximum of `ω : Perm (Fin (n + 1))`. -/
theorem zero_mem_leftToRightMaxima {n : ℕ} (ω : Perm (Fin (n + 1))) :
    ω 0 ∈ leftToRightMaxima ω := by
  rw [apply_mem_leftToRightMaxima_iff, isLeftToRightMax_iff]
  intro j hj
  exact absurd hj (Fin.not_lt_zero j)

/-- The global maximum value `Fin.last n` is always a left-to-right maximum of
`ω : Perm (Fin (n + 1))`. -/
theorem last_mem_leftToRightMaxima {n : ℕ} (ω : Perm (Fin (n + 1))) :
    Fin.last n ∈ leftToRightMaxima ω := by
  rw [mem_leftToRightMaxima_iff]
  intro j hj
  refine lt_of_le_of_ne (Fin.le_last (ω j)) fun heq ↦ hj.ne ?_
  exact (Equiv.eq_symm_apply ω).mpr heq

end LeftToRightMaximaDefs

section BlockDecompLeftToRightMaxima

private lemma mem_leftToRightMaxima_castPerm {a b : ℕ} (h : a = b) (σ : Perm (Fin a))
    (v : Fin b) :
    v ∈ leftToRightMaxima (castPerm h σ) ↔ v.cast h.symm ∈ leftToRightMaxima σ := by
  subst h
  rw [castPerm_refl]
  rfl

private lemma isLeftToRightMax_directSum_castAdd {a b : ℕ} (σ : Perm (Fin a)) (τ : Perm (Fin b))
    (i : Fin a) :
    IsLeftToRightMax (directSum σ τ) (Fin.castAdd b i) ↔ IsLeftToRightMax σ i := by
  rw [isLeftToRightMax_iff, isLeftToRightMax_iff]
  constructor
  · intro h j hj
    exact (directSum_castAdd_lt_castAdd_iff σ τ j i).mp
      (h (Fin.castAdd b j) (Fin.lt_def.mpr hj))
  · intro h y hy
    have hy_lt : y.val < a := lt_trans (Fin.lt_def.mp hy) i.isLt
    have hy_eq : Fin.castAdd b ⟨y.val, hy_lt⟩ = y := Fin.ext rfl
    rw [← hy_eq, directSum_castAdd_lt_castAdd_iff]
    exact h ⟨y.val, hy_lt⟩ (Fin.lt_def.mpr hy)

private lemma isLeftToRightMax_directSum_natAdd {a b : ℕ} (σ : Perm (Fin a)) (τ : Perm (Fin b))
    (j : Fin b) :
    IsLeftToRightMax (directSum σ τ) (Fin.natAdd a j) ↔ IsLeftToRightMax τ j := by
  rw [isLeftToRightMax_iff, isLeftToRightMax_iff]
  constructor
  · intro h u hu
    exact (directSum_natAdd_lt_natAdd_iff σ τ u j).mp
      (h (Fin.natAdd a u) (Fin.lt_def.mpr (Nat.add_lt_add_left hu a)))
  · intro h y hy
    by_cases hya : y.val < a
    · have hy_eq : Fin.castAdd b ⟨y.val, hya⟩ = y := Fin.ext rfl
      rw [← hy_eq]
      exact directSum_castAdd_lt_natAdd σ τ ⟨y.val, hya⟩ j
    · have hyb : y.val - a < b := by
        have hlt : y.val < a + j.val := hy
        have hjlt := j.isLt
        omega
      have hy_eq : Fin.natAdd a ⟨y.val - a, hyb⟩ = y := Fin.ext (by simp; omega)
      rw [← hy_eq, directSum_natAdd_lt_natAdd_iff]
      exact h ⟨y.val - a, hyb⟩
        (Fin.lt_def.mpr (by have hlt : y.val < a + j.val := hy; dsimp; omega))

private lemma isLeftToRightMax_headLastPerm_iff {k : ℕ} (i : Fin (k + 1)) :
    IsLeftToRightMax (headLastPerm k) i ↔ i = 0 := by
  rw [isLeftToRightMax_iff]
  constructor
  · intro h
    by_contra hi0
    have h0i : (0 : Fin (k + 1)) < i := Fin.pos_iff_ne_zero.mpr hi0
    exact not_lt_of_ge (Fin.le_last (headLastPerm k i)) (by simpa using h 0 h0i)
  · rintro rfl j hj
    exact absurd hj (Fin.not_lt_zero j)

private lemma leftToRightMaxima_headLastPerm (k : ℕ) :
    leftToRightMaxima (headLastPerm k) = {Fin.last k} := by
  ext v
  rw [Finset.mem_singleton, mem_leftToRightMaxima, isLeftToRightMax_headLastPerm_iff]
  constructor
  · intro h0
    exact ((Equiv.symm_apply_eq (headLastPerm k)).mp h0).trans (headLastPerm_zero k)
  · rintro rfl
    exact headLastPerm_symm_last k

private lemma mem_leftToRightMaxima_castPerm_directSum_headLastPerm {n k r : ℕ}
    (hkn : k + 1 + r = n) (τ : Perm (Fin r)) (v : Fin n) :
    v ∈ leftToRightMaxima (castPerm hkn (directSum (headLastPerm k) τ)) ↔
      v.val = k ∨ ∃ hgt : k < v.val,
        (⟨v.val - (k + 1), by have := v.isLt; omega⟩ : Fin r) ∈ leftToRightMaxima τ := by
  rw [mem_leftToRightMaxima_castPerm]
  by_cases hvk : v.val < k + 1
  · have hvc : Fin.castAdd r ⟨v.val, hvk⟩ = v.cast hkn.symm := Fin.ext rfl
    rw [← hvc, mem_leftToRightMaxima, directSum_symm_castAdd,
      isLeftToRightMax_directSum_castAdd, ← mem_leftToRightMaxima,
      leftToRightMaxima_headLastPerm, Finset.mem_singleton, Fin.ext_iff, Fin.val_last]
    dsimp only
    exact ⟨fun hk ↦ Or.inl hk, fun h ↦ h.elim id fun ⟨hgt, _⟩ ↦ by omega⟩
  · have hgt : k < v.val := by omega
    let u : Fin r := ⟨v.val - (k + 1), by have := v.isLt; omega⟩
    have hvc : Fin.natAdd (k + 1) u = v.cast hkn.symm := Fin.ext (by simp [u]; omega)
    rw [← hvc, mem_leftToRightMaxima, directSum_symm_natAdd,
      isLeftToRightMax_directSum_natAdd, ← mem_leftToRightMaxima]
    exact ⟨fun hu ↦ Or.inr ⟨hgt, hu⟩,
      fun h ↦ h.elim (fun hk ↦ absurd hk (by omega)) fun ⟨_, hu⟩ ↦ hu⟩

private lemma min_leftToRightMaxima_of_avoids {m : ℕ} {ω : Perm (Fin (m + 1))}
    (h231 : ω.AvoidsPattern PatternPerm.perm231) (h321 : ω.AvoidsPattern PatternPerm.perm321)
    {v : Fin (m + 1)} (hv : v ∈ leftToRightMaxima ω) :
    ω 0 ≤ v := by
  have heq := eq_castPerm_directSum_tailPermOfAvoids (Nat.succ_pos m) h231 h321
  have h0v : (ω ⟨0, Nat.succ_pos m⟩).val = (ω 0).val := rfl
  have hmem : v ∈ leftToRightMaxima
      (castPerm (by have := (ω ⟨0, Nat.succ_pos m⟩).isLt; omega)
        (directSum (headLastPerm (ω ⟨0, Nat.succ_pos m⟩).val)
          (tailPermOfAvoids (Nat.succ_pos m) ω h231 h321))) := by
    rwa [← heq]
  rw [mem_leftToRightMaxima_castPerm_directSum_headLastPerm] at hmem
  rcases hmem with hk | ⟨hgt, _⟩
  · rw [h0v] at hk; exact Fin.le_def.mpr (by omega)
  · rw [h0v] at hgt; exact Fin.le_def.mpr (by omega)

private lemma leftToRightMaxima_inj_of_avoids :
    ∀ m : ℕ, ∀ {ω₁ ω₂ : Perm (Fin (m + 1))},
      ω₁.AvoidsPattern PatternPerm.perm231 → ω₁.AvoidsPattern PatternPerm.perm321 →
      ω₂.AvoidsPattern PatternPerm.perm231 → ω₂.AvoidsPattern PatternPerm.perm321 →
      leftToRightMaxima ω₁ = leftToRightMaxima ω₂ → ω₁ = ω₂ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro ω₁ ω₂ h1_231 h1_321 h2_231 h2_321 hltr
    have hle12 : ω₁ 0 ≤ ω₂ 0 :=
      min_leftToRightMaxima_of_avoids h1_231 h1_321 (hltr ▸ zero_mem_leftToRightMaxima ω₂)
    have hle21 : ω₂ 0 ≤ ω₁ 0 :=
      min_leftToRightMaxima_of_avoids h2_231 h2_321 (hltr.symm ▸ zero_mem_leftToRightMaxima ω₁)
    have h0eq : ω₁ 0 = ω₂ 0 := le_antisymm hle12 hle21
    have hk_eq : (ω₁ ⟨0, Nat.succ_pos m⟩).val = (ω₂ ⟨0, Nat.succ_pos m⟩).val :=
      congrArg Fin.val h0eq
    let k := (ω₁ ⟨0, Nat.succ_pos m⟩).val
    let τ₁ := tailPermOfAvoids (Nat.succ_pos m) ω₁ h1_231 h1_321
    let τ₂ := tailPermOfAvoids (Nat.succ_pos m) ω₂ h2_231 h2_321
    have hd1 := eq_castPerm_directSum_tailPermOfAvoids (Nat.succ_pos m) h1_231 h1_321
    have hd2 := eq_castPerm_directSum_tailPermOfAvoids (Nat.succ_pos m) h2_231 h2_321
    have hmr : m + 1 - 1 - (ω₁ ⟨0, Nat.succ_pos m⟩).val =
        m + 1 - 1 - (ω₂ ⟨0, Nat.succ_pos m⟩).val := by rw [hk_eq]
    rw [hd1, hd2]
    refine eq_castPerm_of_castPerm_eq hk_eq hmr _ _ τ₁ τ₂ ?_
    by_cases hkm : k = m
    · have hz1 : m + 1 - 1 - (ω₁ ⟨0, Nat.succ_pos m⟩).val = 0 := by change m - k = 0; omega
      have hz2 : m + 1 - 1 - (ω₂ ⟨0, Nat.succ_pos m⟩).val = 0 := by rw [← hmr, hz1]
      ext x
      exact Fin.elim0 (x.cast hz2)
    · have hk_lt : k < m := by
        have hlt : k < m + 1 := (ω₁ ⟨0, Nat.succ_pos m⟩).isLt; omega
      let m' := m - 1 - k
      have hm'_lt : m' < m := by omega
      have heq1 : m + 1 - 1 - (ω₁ ⟨0, Nat.succ_pos m⟩).val = m' + 1 := by
        change m - k = m - 1 - k + 1; omega
      have heq2 : m + 1 - 1 - (ω₂ ⟨0, Nat.succ_pos m⟩).val = m' + 1 := hmr.symm.trans heq1
      let ρ₁ : Perm (Fin (m' + 1)) := castPerm heq1 τ₁
      let ρ₂ : Perm (Fin (m' + 1)) := castPerm heq2 τ₂
      have hρ1_av := tailPermOfAvoids_avoids (Nat.succ_pos m) h1_231 h1_321
      have hρ2_av := tailPermOfAvoids_avoids (Nat.succ_pos m) h2_231 h2_321
      have hρ_ltr : leftToRightMaxima ρ₁ = leftToRightMaxima ρ₂ := by
        ext u
        let v : Fin (m + 1) := ⟨k + 1 + u.val, by have := u.isLt; omega⟩
        have hv1 : v ∈ leftToRightMaxima ω₁ ↔ u ∈ leftToRightMaxima ρ₁ := by
          rw [hd1, mem_leftToRightMaxima_castPerm_directSum_headLastPerm]
          dsimp only [v]
          have hne : k + 1 + u.val ≠ (ω₁ ⟨0, Nat.succ_pos m⟩).val := by change _ ≠ k; omega
          have hgt : (ω₁ ⟨0, Nat.succ_pos m⟩).val < k + 1 + u.val := by change k < _; omega
          rw [mem_leftToRightMaxima_castPerm]
          refine ⟨fun h ↦ h.elim (fun hc ↦ absurd hc hne) fun ⟨_, hu⟩ ↦ ?_,
            fun hu ↦ Or.inr ⟨hgt, ?_⟩⟩
          · convert hu using 1; ext; simp only [Fin.val_cast]; change _ = k + 1 + u.val - (k + 1)
            omega
          · convert hu using 1; ext; simp only [Fin.val_cast]; change k + 1 + u.val - (k + 1) = _
            omega
        have hv2 : v ∈ leftToRightMaxima ω₂ ↔ u ∈ leftToRightMaxima ρ₂ := by
          rw [hd2, mem_leftToRightMaxima_castPerm_directSum_headLastPerm]
          dsimp only [v]
          have hne : k + 1 + u.val ≠ (ω₂ ⟨0, Nat.succ_pos m⟩).val := by rw [← hk_eq]; omega
          have hgt : (ω₂ ⟨0, Nat.succ_pos m⟩).val < k + 1 + u.val := by rw [← hk_eq]; omega
          rw [mem_leftToRightMaxima_castPerm]
          refine ⟨fun h ↦ h.elim (fun hc ↦ absurd hc hne) fun ⟨_, hu⟩ ↦ ?_,
            fun hu ↦ Or.inr ⟨hgt, ?_⟩⟩
          · convert hu using 1; ext; simp only [Fin.val_cast, ← hk_eq]
            change _ = k + 1 + u.val - (k + 1); omega
          · convert hu using 1; ext; simp only [Fin.val_cast, ← hk_eq]
            change k + 1 + u.val - (k + 1) = _; omega
        rw [← hv1, hltr, hv2]
      have hρ_eq : ρ₁ = ρ₂ := ih m' hm'_lt
        ((avoidsPattern_castPerm_iff heq1 τ₁ _).mpr hρ1_av.1)
        ((avoidsPattern_castPerm_iff heq1 τ₁ _).mpr hρ1_av.2)
        ((avoidsPattern_castPerm_iff heq2 τ₂ _).mpr hρ2_av.1)
        ((avoidsPattern_castPerm_iff heq2 τ₂ _).mpr hρ2_av.2) hρ_ltr
      have hcast := congrArg (castPerm heq2.symm) hρ_eq
      dsimp only [ρ₁, ρ₂] at hcast
      rwa [castPerm_castPerm, castPerm_castPerm, castPerm_refl] at hcast

private def avoids231And321LtrMaxBundle (m : ℕ)
    (S : {S : Finset (Fin (m + 1)) // Fin.last m ∈ S}) :
    {ω : Perm (Fin (m + 1)) //
      ω.AvoidsPattern PatternPerm.perm231 ∧
        ω.AvoidsPattern PatternPerm.perm321 ∧
        leftToRightMaxima ω = S.1} :=
  let k : Fin (m + 1) := S.1.min' ⟨Fin.last m, S.2⟩
  if hk : k.val = m then
    ⟨headLastPerm m, headLastPerm_avoidsPattern_perm231 m,
      headLastPerm_avoidsPattern_perm321 m, by
      rw [leftToRightMaxima_headLastPerm]
      ext v
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl; exact S.2
      · intro hv
        have hle : k.val ≤ v.val := S.1.min'_le v hv
        have hlt : v.val < m + 1 := v.isLt
        exact Fin.ext (by dsimp; omega)⟩
  else
    let m' : ℕ := m - 1 - k.val
    have hm'_lt : m' < m := by have := k.isLt; omega
    let S' : Finset (Fin (m' + 1)) :=
      Finset.univ.filter fun u : Fin (m' + 1) ↦
        (⟨k.val + 1 + u.val, by have := u.isLt; have := k.isLt; omega⟩ : Fin (m + 1)) ∈ S.1
    have hlast' : Fin.last m' ∈ S' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have heq : (⟨k.val + 1 + (Fin.last m').val,
          by have := (Fin.last m').isLt; have := k.isLt; omega⟩ : Fin (m + 1)) = Fin.last m :=
        Fin.ext (by have := k.isLt; simp [m']; omega)
      rw [heq]; exact S.2
    let tail := avoids231And321LtrMaxBundle m' ⟨S', hlast'⟩
    have hkn : k.val + 1 + (m' + 1) = m + 1 := by have := k.isLt; omega
    ⟨castPerm hkn (directSum (headLastPerm k.val) tail.1),
      (avoidsPattern_castPerm_iff hkn _ _).mpr
        ((avoidsPattern_directSum_perm231_iff _ _).mpr
          ⟨headLastPerm_avoidsPattern_perm231 k.val, tail.2.1⟩),
      (avoidsPattern_castPerm_iff hkn _ _).mpr
        ((avoidsPattern_directSum_perm321_iff _ _).mpr
          ⟨headLastPerm_avoidsPattern_perm321 k.val, tail.2.2.1⟩),
      by
        ext v
        rw [mem_leftToRightMaxima_castPerm_directSum_headLastPerm, tail.2.2.2]
        constructor
        · rintro (hvk | ⟨hgt, hu⟩)
          · have hveq : v = k := Fin.ext hvk
            rw [hveq]; exact S.1.min'_mem ⟨Fin.last m, S.2⟩
          · have hm' := (Finset.mem_filter.mp hu).2
            have hveq : (⟨k.val + 1 + (v.val - (k.val + 1)),
                by have := v.isLt; omega⟩ : Fin (m + 1)) = v :=
              Fin.ext (by dsimp; omega)
            rwa [hveq] at hm'
        · intro hv
          have hle : k.val ≤ v.val := S.1.min'_le v hv
          rcases eq_or_lt_of_le hle with hvk | hgt
          · exact Or.inl hvk.symm
          · refine Or.inr ⟨hgt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            have hveq : (⟨k.val + 1 + (v.val - (k.val + 1)),
                by have := v.isLt; omega⟩ : Fin (m + 1)) = v :=
              Fin.ext (by dsimp; omega)
            rwa [hveq]⟩
termination_by m

private lemma mem_fishburnAvoiding_perm321_perm3142_iff_avoids {n : ℕ} (ω : Perm (Fin n)) :
    ω ∈ fishburnAvoiding n [PatternPerm.perm321, PatternPerm.perm3142] ↔
      ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 := by
  have h := Finset.ext_iff.mp (filter_isFishburn_avoids_perm321_perm3142_eq n) ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  rw [mem_fishburnAvoiding_pair]
  exact h

/-- Canonical bijection sending each `ω ∈ F_{m+1}(321, 3142)` to its finset of left-to-right
maxima, a subset of `Fin (m + 1)` containing `Fin.last m`. -/
def fishburn3142LeftToRightMaximaEquiv (m : ℕ) :
    {ω : Perm (Fin (m + 1)) //
        ω ∈ fishburnAvoiding (m + 1) [PatternPerm.perm321, PatternPerm.perm3142]} ≃
      {S : Finset (Fin (m + 1)) // Fin.last m ∈ S} where
  toFun ω := ⟨leftToRightMaxima ω.1, last_mem_leftToRightMaxima ω.1⟩
  invFun S :=
    let b := avoids231And321LtrMaxBundle m S
    ⟨b.1, (mem_fishburnAvoiding_perm321_perm3142_iff_avoids b.1).mpr ⟨b.2.1, b.2.2.1⟩⟩
  left_inv ω := Subtype.ext <| by
    have hω := (mem_fishburnAvoiding_perm321_perm3142_iff_avoids ω.1).mp ω.2
    let b := avoids231And321LtrMaxBundle m ⟨leftToRightMaxima ω.1, last_mem_leftToRightMaxima ω.1⟩
    exact leftToRightMaxima_inj_of_avoids m b.2.1 b.2.2.1 hω.1 hω.2 b.2.2.2
  right_inv S := Subtype.ext (avoids231And321LtrMaxBundle m S).2.2.2

@[simp, grind =] theorem fishburn3142LeftToRightMaximaEquiv_apply (m : ℕ)
    (ω : {ω : Perm (Fin (m + 1)) //
      ω ∈ fishburnAvoiding (m + 1) [PatternPerm.perm321, PatternPerm.perm3142]}) :
    (fishburn3142LeftToRightMaximaEquiv m ω).1 = leftToRightMaxima ω.1 := by rfl

/-- Applying `leftToRightMaxima` to the inverse of `fishburn3142LeftToRightMaximaEquiv` recovers
the given subset `S`. -/
@[simp, grind =] theorem leftToRightMaxima_fishburn3142LeftToRightMaximaEquiv_symm (m : ℕ)
    (S : {S : Finset (Fin (m + 1)) // Fin.last m ∈ S}) :
    leftToRightMaxima ((fishburn3142LeftToRightMaximaEquiv m).symm S).1 = S.1 :=
  congrArg Subtype.val ((fishburn3142LeftToRightMaximaEquiv m).apply_symm_apply S)

private def finsetContainingLastEquiv (m : ℕ) :
    {S : Finset (Fin (m + 1)) // Fin.last m ∈ S} ≃ Finset (Fin m) where
  toFun S := Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ S.1
  invFun T := ⟨insert (Fin.last m) (T.image Fin.castSucc), Finset.mem_insert_self _ _⟩
  left_inv S := Subtype.ext <| by
    ext v
    refine Fin.lastCases ?_ (fun i ↦ ?_) v
    · simp [S.2]
    · simp only [Finset.mem_insert, Fin.castSucc_ne_last, false_or, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj, hij⟩ ↦ (Fin.castSucc_injective m hij) ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩
  right_inv T := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.castSucc_ne_last, false_or, Finset.mem_image]
    exact ⟨fun ⟨j, hj, hij⟩ ↦ (Fin.castSucc_injective m hij) ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩

/-- Bijective derivation of `|F_{m+1}(321, 3142)| = 2 ^ m` via `fishburn3142LeftToRightMaximaEquiv`
and subsets of `Fin (m + 1)` containing `Fin.last m`. -/
theorem card_fishburnAvoiding_perm321_perm3142_via_ltrMax (m : ℕ) :
    (fishburnAvoiding (m + 1) [PatternPerm.perm321, PatternPerm.perm3142]).card = 2 ^ m := by
  rw [← Fintype.card_coe]
  calc Fintype.card {ω : Perm (Fin (m + 1)) //
        ω ∈ fishburnAvoiding (m + 1) [PatternPerm.perm321, PatternPerm.perm3142]}
      = Fintype.card (Finset (Fin m)) :=
        Fintype.card_congr
          ((fishburn3142LeftToRightMaximaEquiv m).trans (finsetContainingLastEquiv m))
    _ = 2 ^ m := by rw [Fintype.card_finset, Fintype.card_fin]

end BlockDecompLeftToRightMaxima

section ExamplesAndWitnesses

/-- The 0-indexed length-`7` permutation `[2, 0, 1, 3, 6, 4, 5]` corresponding to the paper's
1-indexed example `π = 3 1 2 4 7 5 6` (`headLastPerm 2 ⊕ headLastPerm 0 ⊕ headLastPerm 2`). -/
def paperLtrMaxExamplePerm : Perm (Fin 7) :=
  castPerm (by decide : 3 + 4 = 7)
    (directSum (headLastPerm 2)
      (castPerm (by decide : 1 + 3 = 4)
        (directSum (headLastPerm 0) (headLastPerm 2))))

/-- Verification of the paper's concrete length-`7` example `π = 3 1 2 4 7 5 6`: its entries are
`[2, 0, 1, 3, 6, 4, 5]`, it belongs to `F_7(321, 3142)`, its left-to-right maxima are `{2, 3, 6}`
(`{3, 4, 7}` in 1-indexed notation), and `fishburn3142LeftToRightMaximaEquiv 6` reconstructs `π`
uniquely from `{2, 3, 6}`. -/
theorem ltr_max_paper_example_fin7 :
    List.ofFn paperLtrMaxExamplePerm = ([2, 0, 1, 3, 6, 4, 5] : List (Fin 7)) ∧
      paperLtrMaxExamplePerm.IsFishburn ∧
      paperLtrMaxExamplePerm.AvoidsPattern PatternPerm.perm321 ∧
      paperLtrMaxExamplePerm.AvoidsPattern PatternPerm.perm3142 ∧
      leftToRightMaxima paperLtrMaxExamplePerm = ({2, 3, 6} : Finset (Fin 7)) ∧
      ((fishburn3142LeftToRightMaximaEquiv 6).symm
        ⟨({2, 3, 6} : Finset (Fin 7)), by decide⟩).1 = paperLtrMaxExamplePerm := by
  have hfb : paperLtrMaxExamplePerm.IsFishburn := by decide
  have h321 : paperLtrMaxExamplePerm.AvoidsPattern PatternPerm.perm321 := by decide
  have h3142 : paperLtrMaxExamplePerm.AvoidsPattern PatternPerm.perm3142 := by decide
  have hltr : leftToRightMaxima paperLtrMaxExamplePerm = ({2, 3, 6} : Finset (Fin 7)) := by decide
  refine ⟨by decide, hfb, h321, h3142, hltr, ?_⟩
  have hmem : paperLtrMaxExamplePerm ∈
      fishburnAvoiding 7 [PatternPerm.perm321, PatternPerm.perm3142] :=
    mem_fishburnAvoiding_pair.mpr ⟨hfb, h321, h3142⟩
  have hsym : (fishburn3142LeftToRightMaximaEquiv 6).symm
      ⟨({2, 3, 6} : Finset (Fin 7)), by decide⟩ = ⟨paperLtrMaxExamplePerm, hmem⟩ :=
    (Equiv.symm_apply_eq (fishburn3142LeftToRightMaximaEquiv 6)).mpr <|
      Subtype.ext (hltr.symm.trans
        (fishburn3142LeftToRightMaximaEquiv_apply 6 ⟨paperLtrMaxExamplePerm, hmem⟩).symm)
  exact congrArg Subtype.val hsym

/-- Concrete `Fin 4` evaluation witnesses for `leftToRightMaxima` and
`fishburn3142LeftToRightMaximaEquiv`. -/
theorem ltr_max_witnesses :
    leftToRightMaxima (1 : Perm (Fin 4)) = ({0, 1, 2, 3} : Finset (Fin 4)) ∧
      leftToRightMaxima (headLastPerm 3 : Perm (Fin 4)) = ({3} : Finset (Fin 4)) ∧
      (fishburnAvoiding 4 [PatternPerm.perm321, PatternPerm.perm3142]).card = 8 := by
  decide

end ExamplesAndWitnesses

end Papers.arxiv_2302_13767
