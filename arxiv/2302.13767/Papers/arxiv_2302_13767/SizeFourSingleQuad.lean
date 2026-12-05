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

/-!
# Quadratic Enumerations of Fishburn Permutations Avoiding `321` and `1243` or `2134`

Formalization of Subsections 2.1 and 2.2 of Yujie Du and Philip B. Zhang, *Enumerations of some
pattern-avoiding Fishburn permutations* (`arXiv:2302.13767v1`, staged in
`Fishburn.tex`), proved under standard Lean axioms:

- **Subsection 2.1 (`F_n(321, 1243)`)**: Classifies `F_n^{(2)}(321, 1243)` by `π_1 = k` and `π_3`,
  proving `|F_n^{(2)}(321, 1243)| = n^2 - 4n + 5` (`prop_1243_2`, `prop_1243_2_nat`) and
  `|F_n(321, 1243)| = n^2 - 3n + 4` for `2 ≤ n` (`thm_1243`, `thm_1243_nat`).
- **Subsection 2.2 (`F_n(321, 2134)`)**: Shows `π_1 ≥ n - 2` on `F_n^{(2)}(321, 2134)` (`n ≥ 4`),
  proving `|F_n^{(2)}(321, 2134)| = 2n - 4` for `3 ≤ n` (`prop_2134_2`) and
  `|F_n(321, 2134)| = n^2 - 3n + 4` for `2 ≤ n` (`thm_2134`, `thm_2134_nat`).

## Main declarations

- `prop_1243_2`, `prop_1243_2_nat`, `thm_1243`, `thm_1243_nat`.
- `prop_2134_2`, `thm_2134`, `thm_2134_nat`, `sizeFour_single_quad_witnesses`.

## Source correspondence

- `Fishburn.tex` (`arXiv:2302.13767v1`):
  - Subsection 2.1:  (line 260) → `prop_1243_2`, `prop_1243_2_nat`;
     (line 241) → `thm_1243`, `thm_1243_nat`.
  - Subsection 2.2: Proposition (line 326) → `prop_2134_2`;
     (line 322) → `thm_2134`, `thm_2134_nat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13767

open Equiv
open Equiv.Perm hiding Disjoint

section SharedHelpers

private lemma not_lt_of_eq_lt_of_strictMono_compl {n : ℕ} {ω₁ ω₂ : Perm (Fin n)}
    (P : Fin n → Prop) (heq : ∀ x : Fin n, P x → ω₁ x = ω₂ x)
    (h2 : ∀ a b : Fin n, ¬ P a → ¬ P b → a < b → ω₂ a < ω₂ b)
    {i : Fin n} (hni : ¬ P i) (ih : ∀ j : Fin n, j < i → ω₁ j = ω₂ j) :
    ¬ ω₁ i < ω₂ i := by
  intro hlt
  let q : Fin n := ω₂.symm (ω₁ i)
  have hω₂q : ω₂ q = ω₁ i := ω₂.apply_symm_apply _
  have hnq : ¬ P q := fun hpq ↦ hni (ω₁.injective ((heq q hpq).trans hω₂q) ▸ hpq)
  rcases lt_trichotomy q i with hqi | hqi | hiq
  · exact hqi.ne (ω₁.injective ((ih q hqi).trans hω₂q))
  · rw [hqi] at hω₂q; exact hlt.ne hω₂q.symm
  · exact lt_asymm hlt (hω₂q ▸ h2 i q hni hnq hiq)

/-- Two permutations of `Fin n` that agree on `P` and are both strictly increasing on
`{x | ¬ P x}` are equal. -/
lemma eq_of_eq_on_of_strictMono_compl {n : ℕ} {ω₁ ω₂ : Perm (Fin n)}
    (P : Fin n → Prop) (heq : ∀ x : Fin n, P x → ω₁ x = ω₂ x)
    (h1 : ∀ a b : Fin n, ¬ P a → ¬ P b → a < b → ω₁ a < ω₁ b)
    (h2 : ∀ a b : Fin n, ¬ P a → ¬ P b → a < b → ω₂ a < ω₂ b) : ω₁ = ω₂ := by
  suffices h : ∀ k : ℕ, (hk : k < n) → ω₁ ⟨k, hk⟩ = ω₂ ⟨k, hk⟩ by
    ext i; exact congrArg Fin.val (h i.val i.isLt)
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; let i : Fin n := ⟨k, hk⟩
    by_cases hpi : P i
    · exact heq i hpi
    · have ih1 : ∀ j : Fin n, j < i → ω₁ j = ω₂ j := fun j hj ↦ ih j.val hj j.isLt
      exact le_antisymm
        (not_lt.mp (not_lt_of_eq_lt_of_strictMono_compl P (fun x hx ↦ (heq x hx).symm)
          h1 hpi fun j hj ↦ (ih1 j hj).symm))
        (not_lt.mp (not_lt_of_eq_lt_of_strictMono_compl P heq h2 hpi ih1))

/-- A permutation whose domain partitions into two subsets on each of which it is strictly
increasing avoids `321`. -/
lemma avoidsPattern_perm321_of_partition_strictMono {n : ℕ} (ω : Perm (Fin n)) (P : Fin n → Prop)
    (h1 : ∀ a b : Fin n, a < b → P a → P b → ω a < ω b)
    (h2 : ∀ a b : Fin n, a < b → ¬ P a → ¬ P b → ω a < ω b) :
    ω.AvoidsPattern PatternPerm.perm321 := by
  rw [avoidsPattern_perm321_iff]
  intro a b c hab hbc ⟨hcb, hba⟩
  by_cases ha : P a <;> by_cases hb : P b <;> by_cases hc : P c <;>
    first
    | exact lt_asymm hba (h1 a b hab ha hb)
    | exact lt_asymm hba (h2 a b hab ha hb)
    | exact lt_asymm hcb (h1 b c hbc hb hc)
    | exact lt_asymm hcb (h2 b c hbc hb hc)
    | exact lt_asymm (hcb.trans hba) (h1 a c (hab.trans hbc) ha hc)
    | exact lt_asymm (hcb.trans hba) (h2 a c (hab.trans hbc) ha hc)

/-- Sufficient condition for `ω.IsFishburn` via predecessor positions before ascents. -/
lemma isFishburn_of_pred_pos_lt {n : ℕ} (ω : Perm (Fin n))
    (hpred : ∀ i k : Fin n, k.val = i.val + 1 → ω i < ω k → 0 < (ω i).val →
      ∃ p : Fin n, p < k ∧ (ω p).val + 1 = (ω i).val) : ω.IsFishburn := by
  rw [isFishburn_iff_forall]
  intro i k j hik hkj _ hikv hval
  obtain ⟨p, hpk, _⟩ := hpred i k hik hikv (by omega)
  exact (hpk.trans hkj).ne (ω.injective (Fin.ext (by omega)))

/-- Any `321`-avoiding permutation of `Fin (m + 1)` sending `0` to `m` equals `headLastPerm m`. -/
lemma eq_headLastPerm_of_avoids_perm321 {m : ℕ} {ω : Perm (Fin (m + 1))}
    (h321 : ω.AvoidsPattern PatternPerm.perm321) (h0 : (ω 0).val = m) :
    ω = headLastPerm m := by
  refine eq_of_eq_on_of_strictMono_compl (fun i : Fin (m + 1) ↦ i.val = 0)
    (fun x hx ↦ by rw [show x = 0 from Fin.ext hx, headLastPerm_zero]; exact Fin.ext h0) ?_ ?_
  · intro a b ha _ hab
    rcases lt_or_gt_of_ne (fun h ↦ hab.ne (ω.injective h)) with hlt | hgt
    · exact hlt
    · have hne : (ω a).val ≠ m := fun h ↦ ha <| congrArg Fin.val <|
        ω.injective (Fin.ext (h.trans h0.symm))
      exact absurd ⟨hgt, Fin.lt_def.mpr (by have := (ω a).isLt; rw [h0]; omega)⟩
        ((avoidsPattern_perm321_iff ω).mp h321 0 a b
          (Fin.lt_def.mpr (Nat.pos_of_ne_zero ha)) hab)
  · intro a b ha hb hab
    rw [Fin.lt_def, val_headLastPerm_of_pos (Nat.pos_of_ne_zero ha),
      val_headLastPerm_of_pos (Nat.pos_of_ne_zero hb)]
    have : a.val < b.val := hab; omega

/-- Fiber cardinality at maximum head value `(ω 0).val = m + 1` in `fishburnAvoidingPos2`. -/
lemma card_filter_pos2_head_last {m : ℕ} {pats : List PatternPerm}
    (hpats : ∀ σ ∈ pats, (headLastPerm (m + 1)).AvoidsPattern σ) :
    ((fishburnAvoidingPos2 (m + 2) pats).filter fun ω ↦ (ω 0).val = m + 1).card = 1 := by
  suffices h : ((fishburnAvoidingPos2 (m + 2) pats).filter fun ω ↦ (ω 0).val = m + 1) =
      {headLastPerm (m + 1)} by rw [h, Finset.card_singleton]
  ext ω; simp only [Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun ⟨hω, h0⟩ ↦ eq_headLastPerm_of_avoids_perm321
    (mem_fishburnAvoidingPos2.mp hω).2.1 h0, ?_⟩
  rintro rfl; refine ⟨?_, by rw [headLastPerm_zero, Fin.val_last]⟩
  rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoiding]
  refine ⟨⟨headLastPerm_isFishburn (m + 1), fun σ hσ ↦ ?_⟩,
    Fin.ext (val_headLastPerm_of_pos (i := ⟨1, by omega⟩) Nat.zero_lt_one)⟩
  rcases List.mem_cons.mp hσ with rfl | hσ'
  · exact headLastPerm_avoidsPattern_perm321 (m + 1)
  · exact hpats σ hσ'

/-- Every `ω ∈ fishburnAvoidingPos2 (m + 2) pats` has head value `(ω 0).val ∈ [1, m + 1]`. -/
lemma head_val_mem_Icc_of_pos2 {m : ℕ} {pats : List PatternPerm}
    {ω : Perm (Fin (m + 2))} (hω : ω ∈ fishburnAvoidingPos2 (m + 2) pats) :
    (ω 0).val ∈ Finset.Icc 1 (m + 1) := by
  have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega) pats ω).mp hω
  refine Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, by have := (ω 0).isLt; omega⟩
  have hz : ω 0 = ⟨0, by omega⟩ := Fin.ext h0
  exact absurd (congrArg Fin.val (ω.injective (hz.trans h2.2.symm))) (by simp)

/-- In a `321`-avoiding permutation, entries strictly smaller than `ω 0` appear in increasing
order. -/
lemma low_pos_lt_of_avoids_perm321 {n : ℕ} (hn : 2 ≤ n) {ω : Perm (Fin n)}
    (h321 : ω.AvoidsPattern PatternPerm.perm321)
    {a b : Fin n} (hab : (ω a).val < (ω b).val) (hbk : (ω b).val < (ω ⟨0, by omega⟩).val) :
    a < b := by
  have hb_ne0 : b ≠ ⟨0, by omega⟩ := fun h ↦ by
    have : (ω b).val = (ω ⟨0, by omega⟩).val := congrArg (fun x ↦ (ω x).val) h; omega
  rcases lt_or_gt_of_ne (fun h ↦ hab.ne (congrArg (fun x ↦ (ω x).val) h)) with hlt | hgt
  · exact hlt
  · exact absurd ⟨Fin.lt_def.mpr hab, Fin.lt_def.mpr hbk⟩
      ((avoidsPattern_perm321_iff ω).mp h321 ⟨0, by omega⟩ b a
        (Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ hb_ne0 (Fin.ext h))) hgt)

/-- Any index `q` whose value differs from `ω 0` and `ω 1` satisfies `2 ≤ q.val`. -/
lemma pos2_index_ge_two {n : ℕ} (hn : 2 ≤ n) (ω : Perm (Fin n)) {q : Fin n}
    (hq0 : (ω q).val ≠ (ω ⟨0, by omega⟩).val) (hq1 : (ω q).val ≠ (ω ⟨1, by omega⟩).val) :
    2 ≤ q.val := by
  have hne0 : q.val ≠ 0 := fun h ↦ hq0 (congrArg (fun x ↦ (ω x).val)
    (show q = ⟨0, by omega⟩ from Fin.ext h))
  have hne1 : q.val ≠ 1 := fun h ↦ hq1 (congrArg (fun x ↦ (ω x).val)
    (show q = ⟨1, by omega⟩ from Fin.ext h))
  omega

private lemma index_ge_three {n : ℕ} (hn : 3 ≤ n) (ω : Perm (Fin n)) {p : Fin n}
    (h0 : (ω p).val ≠ (ω ⟨0, by omega⟩).val) (h1 : (ω p).val ≠ (ω ⟨1, by omega⟩).val)
    (h2 : (ω p).val ≠ (ω ⟨2, by omega⟩).val) : 3 ≤ p.val := by
  have hge2 := pos2_index_ge_two (by omega) ω h0 h1
  have hne2 : p.val ≠ 2 := fun h ↦ h2 (congrArg (fun x ↦ (ω x).val)
    (show p = ⟨2, by omega⟩ from Fin.ext h))
  omega

private lemma index_ge_four {n : ℕ} (hn : 4 ≤ n) (ω : Perm (Fin n)) {p : Fin n}
    (h0 : (ω p).val ≠ (ω ⟨0, by omega⟩).val) (h1 : (ω p).val ≠ (ω ⟨1, by omega⟩).val)
    (h2 : (ω p).val ≠ (ω ⟨2, by omega⟩).val) (h3 : (ω p).val ≠ (ω ⟨3, by omega⟩).val) :
    4 ≤ p.val := by
  have hge3 := index_ge_three (by omega) ω h0 h1 h2
  have hne3 : p.val ≠ 3 := fun h ↦ h3 (congrArg (fun x ↦ (ω x).val)
    (show p = ⟨3, by omega⟩ from Fin.ext h))
  omega

private def pos2Sub2Fun (m j x : ℕ) : ℕ :=
  if x = j + 2 then m + 3 else if x = 0 then m + 2 else if x < j + 2 then x - 1 else x - 2

private def pos2Sub2Inv (m j v : ℕ) : ℕ :=
  if v = m + 3 then j + 2 else if v = m + 2 then 0 else if v ≤ j then v + 1 else v + 2

private lemma pos2Sub2Fun_lt {m j x : ℕ} (hj : j < m + 2) (hx : x < m + 4) :
    pos2Sub2Fun m j x < m + 4 := by
  dsimp only [pos2Sub2Fun]; split_ifs <;> omega

private lemma pos2Sub2Inv_lt {m j v : ℕ} (hj : j < m + 2) (hv : v < m + 4) :
    pos2Sub2Inv m j v < m + 4 := by
  dsimp only [pos2Sub2Inv]; split_ifs <;> omega

private lemma pos2Sub2Inv_pos2Sub2Fun {m j x : ℕ} (hj : j < m + 2) (hx : x < m + 4) :
    pos2Sub2Inv m j (pos2Sub2Fun m j x) = x := by
  dsimp only [pos2Sub2Fun]; split_ifs <;> (dsimp only [pos2Sub2Inv]; split_ifs) <;> omega

private lemma pos2Sub2Fun_pos2Sub2Inv {m j v : ℕ} :
    pos2Sub2Fun m j (pos2Sub2Inv m j v) = v := by
  dsimp only [pos2Sub2Inv]
  split_ifs with h1 h2
  · dsimp only [pos2Sub2Fun]; simp [h1]
  · dsimp only [pos2Sub2Fun]; simp [h2]
  · dsimp only [pos2Sub2Fun]
    rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_left_iff.mpr (fun h ↦ by exfalso; omega)]
    omega
  · dsimp only [pos2Sub2Fun]
    rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega)]
    omega

/-- Permutation of `Fin (m + 4)` obtained by inserting maximum `m + 3` at position `j.val + 2`
into `headLastPerm (m + 2)`. -/
def pos2Sub2Perm (m : ℕ) (j : Fin (m + 2)) : Perm (Fin (m + 4)) where
  toFun x := ⟨pos2Sub2Fun m j.val x.val, pos2Sub2Fun_lt j.isLt x.isLt⟩
  invFun v := ⟨pos2Sub2Inv m j.val v.val, pos2Sub2Inv_lt j.isLt v.isLt⟩
  left_inv x := Fin.ext (pos2Sub2Inv_pos2Sub2Fun j.isLt x.isLt)
  right_inv _ := Fin.ext pos2Sub2Fun_pos2Sub2Inv

/-- Explicit entry formula for `pos2Sub2Perm`. -/
lemma pos2Sub2Perm_val (m : ℕ) (j : Fin (m + 2)) (x : Fin (m + 4)) :
    (pos2Sub2Perm m j x).val =
      if x.val = j.val + 2 then m + 3
      else if x.val = 0 then m + 2
      else if x.val < j.val + 2 then x.val - 1
      else x.val - 2 := by rfl

private lemma pos2Sub2Perm_symm_val (m : ℕ) (j : Fin (m + 2)) (v : Fin (m + 4)) :
    ((pos2Sub2Perm m j).symm v).val = pos2Sub2Inv m j.val v.val := rfl

/-- Fiber cardinality at second-largest head value `(ω 0).val = m + 2` in
`fishburnAvoidingPos2 (m + 4) [σ]`. -/
lemma card_filter_pos2_head_sub_two {m : ℕ} {σ : PatternPerm}
    (hσ : ∀ j : Fin (m + 2), (pos2Sub2Perm m j).AvoidsPattern σ) :
    ((fishburnAvoidingPos2 (m + 4) [σ]).filter fun ω ↦ (ω 0).val = m + 2).card = m + 2 := by
  have hf_inj : Function.Injective (pos2Sub2Perm m) := fun j₁ j₂ h ↦ by
    have hs := congrArg (fun ω ↦ (ω.symm ⟨m + 3, by omega⟩).val) h
    rw [pos2Sub2Perm_symm_val, pos2Sub2Perm_symm_val] at hs
    simp [pos2Sub2Inv] at hs; exact Fin.ext (by omega)
  suffices heq : ((fishburnAvoidingPos2 (m + 4) [σ]).filter fun ω ↦ (ω 0).val = m + 2) =
      Finset.univ.image (pos2Sub2Perm m) by
    rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  ext ω; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hω, h0⟩
    have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega) [σ] ω).mp hω
    have h321 := (mem_fishburnAvoiding_pair.mp h2.1).2.1
    have h1 : (ω ⟨1, by omega⟩).val = 0 := congrArg Fin.val h2.2
    let q := ω.symm ⟨m + 3, by omega⟩
    have hq_v : (ω q).val = m + 3 := congrArg Fin.val (ω.apply_symm_apply _)
    have hq_ge2 : 2 ≤ q.val := pos2_index_ge_two (by omega) ω
      (by change (ω q).val ≠ (ω 0).val; omega) (by omega)
    let j : Fin (m + 2) := ⟨q.val - 2, by have := q.isLt; omega⟩
    refine ⟨j, (eq_of_eq_on_of_strictMono_compl
      (fun x : Fin (m + 4) ↦ x.val = 0 ∨ x.val = q.val) ?_ ?_ ?_).symm⟩
    · intro x hx; ext; rw [pos2Sub2Perm_val]; dsimp [j]
      rcases hx with hx0 | hxq
      · rw [show x = 0 from Fin.ext hx0, h0]; simp
      · rw [show x = q from Fin.ext hxq, hq_v]; split_ifs <;> omega
    · intro a b ha _ hab; push Not at ha
      rcases lt_or_gt_of_ne (fun h ↦ hab.ne (ω.injective h)) with hlt | hgt
      · exact hlt
      · have hne_m3 : (ω a).val ≠ m + 3 := fun h ↦ ha.2 <|
          congrArg Fin.val (ω.injective (Fin.ext (h.trans hq_v.symm)))
        have hne_m2 : (ω a).val ≠ m + 2 := fun h ↦ ha.1 <|
          congrArg Fin.val (ω.injective (Fin.ext (h.trans h0.symm)))
        exact absurd ⟨hgt, Fin.lt_def.mpr (by have := (ω a).isLt; rw [h0]; omega)⟩
          ((avoidsPattern_perm321_iff ω).mp h321 0 a b
            (Fin.lt_def.mpr (Nat.pos_of_ne_zero ha.1)) hab)
    · intro a b ha hb hab; have hab' : a.val < b.val := hab; push Not at ha hb
      rw [Fin.lt_def, pos2Sub2Perm_val, pos2Sub2Perm_val]; dsimp [j]; split_ifs <;> omega
  · rintro ⟨j, rfl⟩
    let ω := pos2Sub2Perm m j; have hj_lt := j.isLt
    have hlo : ∀ a b : Fin (m + 4), a < b → (ω a).val < m + 2 → (ω b).val < m + 2 →
        ω a < ω b := fun a b hab ha hb ↦ by
      have hab' : a.val < b.val := hab
      rw [Fin.lt_def, pos2Sub2Perm_val, pos2Sub2Perm_val]
      rw [pos2Sub2Perm_val] at ha hb; split_ifs at ha hb ⊢ <;> omega
    have hhi : ∀ a b : Fin (m + 4), a < b → ¬ (ω a).val < m + 2 → ¬ (ω b).val < m + 2 →
        ω a < ω b := fun a b hab ha hb ↦ by
      have hab' : a.val < b.val := hab
      rw [Fin.lt_def, pos2Sub2Perm_val, pos2Sub2Perm_val]
      rw [pos2Sub2Perm_val] at ha hb; split_ifs at ha hb ⊢ <;> omega
    refine ⟨?_, by rw [pos2Sub2Perm_val]; simp⟩
    rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoiding_pair]
    refine ⟨⟨?_, avoidsPattern_perm321_of_partition_strictMono ω
        (fun i ↦ (ω i).val < m + 2) hlo hhi, hσ j⟩,
      Fin.ext (by rw [pos2Sub2Perm_val]; dsimp only; split_ifs <;> omega)⟩
    refine isFishburn_of_pred_pos_lt ω fun i r hir hirv hpos ↦ ?_
    have hi_lt := i.isLt; have hr_lt := r.isLt; have hirv' : (ω i).val < (ω r).val := hirv
    rw [pos2Sub2Perm_val] at hpos hirv'; rw [pos2Sub2Perm_val (x := r)] at hirv'
    have hi2 : 2 ≤ i.val ∧ i.val ≠ j.val + 2 := by split_ifs at hpos hirv' <;> omega
    let p_idx : ℕ := if i.val = j.val + 3 then i.val - 2 else i.val - 1
    refine ⟨⟨p_idx, by dsimp [p_idx]; split_ifs <;> omega⟩,
      Fin.lt_def.mpr (by dsimp [p_idx]; split_ifs <;> omega), ?_⟩
    change pos2Sub2Fun m j.val p_idx + 1 = pos2Sub2Fun m j.val i.val
    dsimp [p_idx]; split_ifs <;> (dsimp [pos2Sub2Fun]; split_ifs <;> omega)

end SharedHelpers

section Subsection2_1

private def pos1243BlockFun (k₀ s i : ℕ) : ℕ :=
  if i = 0 then k₀ else if i = 1 then 0 else if i < 2 + s then k₀ + i - 1
  else if i < 1 + s + k₀ then i - 1 - s else i

private def pos1243BlockInv (k₀ s v : ℕ) : ℕ :=
  if v = 0 then 1 else if v < k₀ then v + 1 + s else if v = k₀ then 0
  else if v < 1 + s + k₀ then v + 1 - k₀ else v

private lemma pos1243BlockFun_lt {n k₀ s i : ℕ} (hk : 2 ≤ k₀) (hkn : k₀ + 2 ≤ n)
    (hs : k₀ + s < n) (hi : i < n) : pos1243BlockFun k₀ s i < n := by
  dsimp only [pos1243BlockFun]; split_ifs <;> omega

private lemma pos1243BlockInv_lt {n k₀ s v : ℕ} (hk : 2 ≤ k₀) (hkn : k₀ + 2 ≤ n)
    (hs : k₀ + s < n) (hv : v < n) : pos1243BlockInv k₀ s v < n := by
  dsimp only [pos1243BlockInv]; split_ifs <;> omega

private lemma pos1243BlockInv_pos1243BlockFun {k₀ s i : ℕ} (hk : 2 ≤ k₀) :
    pos1243BlockInv k₀ s (pos1243BlockFun k₀ s i) = i := by
  dsimp only [pos1243BlockFun, pos1243BlockInv]; split_ifs <;> omega

private lemma pos1243BlockFun_pos1243BlockInv {k₀ s v : ℕ} (hk : 2 ≤ k₀) :
    pos1243BlockFun k₀ s (pos1243BlockInv k₀ s v) = v := by
  dsimp only [pos1243BlockInv]
  split_ifs with h1 h2 h3
  · dsimp only [pos1243BlockFun]; simp [h1]
  · dsimp only [pos1243BlockFun]; split_ifs <;> omega
  · dsimp only [pos1243BlockFun]; simp [h3]
  · dsimp only [pos1243BlockFun]; split_ifs <;> omega
  · dsimp only [pos1243BlockFun]; split_ifs <;> omega

private def pos1243BlockPerm (n k₀ s : ℕ) (hk : 2 ≤ k₀) (hkn : k₀ + 2 ≤ n)
    (hs : k₀ + s < n) : Perm (Fin n) where
  toFun i := ⟨pos1243BlockFun k₀ s i.val, pos1243BlockFun_lt hk hkn hs i.isLt⟩
  invFun v := ⟨pos1243BlockInv k₀ s v.val, pos1243BlockInv_lt hk hkn hs v.isLt⟩
  left_inv _ := Fin.ext (pos1243BlockInv_pos1243BlockFun hk)
  right_inv _ := Fin.ext (pos1243BlockFun_pos1243BlockInv hk)

private lemma pos1243BlockPerm_val (n k₀ s : ℕ) (hk : 2 ≤ k₀) (hkn : k₀ + 2 ≤ n)
    (hs : k₀ + s < n) (i : Fin n) :
    (pos1243BlockPerm n k₀ s hk hkn hs i).val =
      if i.val = 0 then k₀ else if i.val = 1 then 0 else if i.val < 2 + s then k₀ + i.val - 1
      else if i.val < 1 + s + k₀ then i.val - 1 - s else i.val := rfl

private lemma pos1243BlockPerm_symm_val (n k₀ s : ℕ) (hk : 2 ≤ k₀) (hkn : k₀ + 2 ≤ n)
    (hs : k₀ + s < n) (v : Fin n) :
    ((pos1243BlockPerm n k₀ s hk hkn hs).symm v).val = pos1243BlockInv k₀ s v.val := rfl

private lemma pos1243BlockPerm_lt_k0_iff {n k₀ s : ℕ} (hk : 2 ≤ k₀) (hkn : k₀ + 2 ≤ n)
    (hs : k₀ + s < n) (i : Fin n) :
    (pos1243BlockPerm n k₀ s hk hkn hs i).val < k₀ ↔
      i.val = 1 ∨ (2 + s ≤ i.val ∧ i.val < 1 + s + k₀) := by
  rw [pos1243BlockPerm_val]; split_ifs <;> omega

private lemma pos1243BlockPerm_mem_pos2 (n k₀ s : ℕ) (hk : 2 ≤ k₀) (hkn : k₀ + 2 ≤ n)
    (hs : k₀ + s < n) :
    pos1243BlockPerm n k₀ s hk hkn hs ∈ fishburnAvoidingPos2 n [PatternPerm.perm1243] := by
  let ω := pos1243BlockPerm n k₀ s hk hkn hs
  have hlo : ∀ a b : Fin n, a < b → (ω a).val < k₀ → (ω b).val < k₀ → ω a < ω b := by
    intro a b hab ha hb; have hab' : a.val < b.val := hab
    rw [Fin.lt_def, pos1243BlockPerm_val, pos1243BlockPerm_val]
    rw [pos1243BlockPerm_val] at ha hb; split_ifs at ha hb ⊢ <;> omega
  have hhi : ∀ a b : Fin n, a < b → ¬ (ω a).val < k₀ → ¬ (ω b).val < k₀ → ω a < ω b := by
    intro a b hab ha hb; have hab' : a.val < b.val := hab
    rw [Fin.lt_def, pos1243BlockPerm_val, pos1243BlockPerm_val]
    rw [pos1243BlockPerm_val] at ha hb; split_ifs at ha hb ⊢ <;> omega
  rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoiding_pair]
  refine ⟨⟨?_, avoidsPattern_perm321_of_partition_strictMono ω (fun i ↦ (ω i).val < k₀) hlo hhi,
      ?_⟩, Fin.ext (by rw [pos1243BlockPerm_val]; simp)⟩
  · refine isFishburn_of_pred_pos_lt ω fun i r hir hirv hpos ↦ ?_
    have hi_lt := i.isLt; have hr_lt := r.isLt; have hirv' : (ω i).val < (ω r).val := hirv
    rw [pos1243BlockPerm_val] at hpos hirv'; rw [pos1243BlockPerm_val (i := r)] at hirv'
    have hi2 : 2 ≤ i.val := by split_ifs at hpos hirv' <;> omega
    let p_idx : ℕ :=
      if i.val = 2 then (if s = 0 then 1 else 0)
      else if i.val = 2 + s then 1
      else if i.val = 1 + s + k₀ then (if s = 0 then 0 else 1 + s)
      else i.val - 1
    refine ⟨⟨p_idx, by dsimp [p_idx]; split_ifs <;> omega⟩,
      Fin.lt_def.mpr (by dsimp [p_idx]; split_ifs <;> omega), ?_⟩
    change pos1243BlockFun k₀ s p_idx + 1 = pos1243BlockFun k₀ s i.val
    dsimp [p_idx]; split_ifs <;> (dsimp [pos1243BlockFun]; split_ifs <;> omega)
  · rw [avoidsPattern_perm1243_iff]
    intro a b c d hab hbc hcd ⟨hab_v, hbd_v, hdc_v⟩
    have hc_ge : ¬ (ω c).val < k₀ := fun hck ↦
      lt_asymm hdc_v (hlo c d hcd hck (lt_trans (Fin.lt_def.mp hdc_v) hck))
    have hd_lt : (ω d).val < k₀ := by
      by_contra hdk; exact lt_asymm hdc_v (hhi c d hcd hc_ge hdk)
    have hb_lt : (ω b).val < k₀ := lt_trans (Fin.lt_def.mp hbd_v) hd_lt
    have hb_pos : 0 < (ω b).val := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hab_v)
    have hb_ne1 : b.val ≠ 1 := fun h ↦ by
      have hb' : b = ⟨1, by omega⟩ := Fin.ext h
      rw [hb', pos1243BlockPerm_val] at hb_pos; dsimp only at hb_pos
      split_ifs at hb_pos <;> omega
    have hab' : a.val < b.val := hab; have hbc' : b.val < c.val := hbc
    have hcd' : c.val < d.val := hcd
    have hb_rng := (pos1243BlockPerm_lt_k0_iff hk hkn hs b).mp hb_lt
    have hd_rng := (pos1243BlockPerm_lt_k0_iff hk hkn hs d).mp hd_lt
    have hc_not := (pos1243BlockPerm_lt_k0_iff hk hkn hs c).not.mp hc_ge
    omega

private def pos1243SpikeFun (k₀ m i : ℕ) : ℕ :=
  if i = 0 then k₀ else if i = 1 then 0 else if i = 2 then m
  else if i ≤ k₀ + 1 then i - 2 else if i ≤ m then i - 1 else i

private def pos1243SpikeInv (k₀ m v : ℕ) : ℕ :=
  if v = 0 then 1 else if v < k₀ then v + 2 else if v = k₀ then 0
  else if v < m then v + 1 else if v = m then 2 else v

private lemma pos1243SpikeFun_lt {n k₀ m i : ℕ} (hk : 2 ≤ k₀) (hm1 : k₀ + 2 ≤ m)
    (hm2 : m < n) (hi : i < n) : pos1243SpikeFun k₀ m i < n := by
  dsimp only [pos1243SpikeFun]; split_ifs <;> omega

private lemma pos1243SpikeInv_lt {n k₀ m v : ℕ} (hk : 2 ≤ k₀) (hm1 : k₀ + 2 ≤ m)
    (hm2 : m < n) (hv : v < n) : pos1243SpikeInv k₀ m v < n := by
  dsimp only [pos1243SpikeInv]; split_ifs <;> omega

private lemma pos1243SpikeInv_pos1243SpikeFun {k₀ m i : ℕ} (hk : 2 ≤ k₀) (hm1 : k₀ + 2 ≤ m) :
    pos1243SpikeInv k₀ m (pos1243SpikeFun k₀ m i) = i := by
  dsimp only [pos1243SpikeFun, pos1243SpikeInv]; split_ifs <;> omega

private lemma pos1243SpikeFun_pos1243SpikeInv {k₀ m v : ℕ} (hk : 2 ≤ k₀) (hm1 : k₀ + 2 ≤ m) :
    pos1243SpikeFun k₀ m (pos1243SpikeInv k₀ m v) = v := by
  dsimp only [pos1243SpikeInv]
  split_ifs with h1 h2 h3 h4 h5
  · dsimp only [pos1243SpikeFun]; simp [h1]
  · dsimp only [pos1243SpikeFun]
    rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_left_iff.mpr (fun h ↦ by exfalso; omega)]
    omega
  · dsimp only [pos1243SpikeFun]; simp [h3]
  · dsimp only [pos1243SpikeFun]
    rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_left_iff.mpr (fun h ↦ by exfalso; omega)]
    omega
  · dsimp only [pos1243SpikeFun]; simp [h5]
  · dsimp only [pos1243SpikeFun]; split_ifs <;> omega

private def pos1243SpikePerm (n k₀ m : ℕ) (hk : 2 ≤ k₀) (hm1 : k₀ + 2 ≤ m)
    (hm2 : m < n) : Perm (Fin n) where
  toFun i := ⟨pos1243SpikeFun k₀ m i.val, pos1243SpikeFun_lt hk hm1 hm2 i.isLt⟩
  invFun v := ⟨pos1243SpikeInv k₀ m v.val, pos1243SpikeInv_lt hk hm1 hm2 v.isLt⟩
  left_inv _ := Fin.ext (pos1243SpikeInv_pos1243SpikeFun hk hm1)
  right_inv _ := Fin.ext (pos1243SpikeFun_pos1243SpikeInv hk hm1)

private lemma pos1243SpikePerm_val (n k₀ m : ℕ) (hk : 2 ≤ k₀) (hm1 : k₀ + 2 ≤ m)
    (hm2 : m < n) (i : Fin n) :
    (pos1243SpikePerm n k₀ m hk hm1 hm2 i).val =
      if i.val = 0 then k₀ else if i.val = 1 then 0 else if i.val = 2 then m
      else if i.val ≤ k₀ + 1 then i.val - 2 else if i.val ≤ m then i.val - 1 else i.val := rfl

private lemma pos1243SpikePerm_strictMono_ge_three (n k₀ m : ℕ) (hk : 2 ≤ k₀)
    (hm1 : k₀ + 2 ≤ m) (hm2 : m < n) {a b : Fin n} (ha : 3 ≤ a.val) (hab : a < b) :
    pos1243SpikePerm n k₀ m hk hm1 hm2 a < pos1243SpikePerm n k₀ m hk hm1 hm2 b := by
  have hab' : a.val < b.val := hab
  rw [Fin.lt_def, pos1243SpikePerm_val, pos1243SpikePerm_val]; split_ifs <;> omega

private lemma pos1243SpikePerm_mem_pos2 (n k₀ m : ℕ) (hk : 2 ≤ k₀) (hm1 : k₀ + 2 ≤ m)
    (hm2 : m < n) :
    pos1243SpikePerm n k₀ m hk hm1 hm2 ∈ fishburnAvoidingPos2 n [PatternPerm.perm1243] := by
  let ω := pos1243SpikePerm n k₀ m hk hm1 hm2
  rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoiding_pair]
  refine ⟨⟨?_, avoidsPattern_perm321_of_partition_strictMono ω
      (fun i ↦ i.val = 0 ∨ i.val = 2) ?_ ?_, ?_⟩,
    Fin.ext (by rw [pos1243SpikePerm_val]; simp)⟩
  · refine isFishburn_of_pred_pos_lt ω fun i r hir hirv hpos ↦ ?_
    have hi_lt := i.isLt; have hr_lt := r.isLt; have hirv' : (ω i).val < (ω r).val := hirv
    rw [pos1243SpikePerm_val] at hpos hirv'; rw [pos1243SpikePerm_val (i := r)] at hirv'
    have hi3 : 3 ≤ i.val := by split_ifs at hpos hirv' <;> omega
    let p_idx : ℕ :=
      if i.val = 3 then 1 else if i.val = k₀ + 2 then 0 else if i.val = m + 1 then 2 else i.val - 1
    refine ⟨⟨p_idx, by dsimp [p_idx]; split_ifs <;> omega⟩,
      Fin.lt_def.mpr (by dsimp [p_idx]; split_ifs <;> omega), ?_⟩
    change pos1243SpikeFun k₀ m p_idx + 1 = pos1243SpikeFun k₀ m i.val
    dsimp [p_idx]; split_ifs <;> (dsimp [pos1243SpikeFun]; split_ifs <;> omega)
  · intro a b hab ha hb; have hab' : a.val < b.val := hab
    rw [Fin.lt_def, pos1243SpikePerm_val, pos1243SpikePerm_val]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> split_ifs <;> omega
  · intro a b hab ha hb; have hab' : a.val < b.val := hab; push Not at ha hb
    rw [Fin.lt_def, pos1243SpikePerm_val, pos1243SpikePerm_val]; split_ifs <;> omega
  · rw [avoidsPattern_perm1243_iff]
    intro a b c d hab hbc hcd ⟨hab_v, _, hdc_v⟩
    have hab' : a.val < b.val := hab; have hbc' : b.val < c.val := hbc
    by_cases hc3 : 3 ≤ c.val
    · exact lt_asymm hdc_v (pos1243SpikePerm_strictMono_ge_three n k₀ m hk hm1 hm2 hc3 hcd)
    · have hab_v' : (ω a).val < (ω b).val := hab_v
      rw [pos1243SpikePerm_val, pos1243SpikePerm_val] at hab_v'; split_ifs at hab_v' <;> omega

private lemma eq_pos1243SpikePerm_of_ge {n k₀ : ℕ} (hn : 5 ≤ n) (hk : 2 ≤ k₀)
    {ω : Perm (Fin n)} (hω : ω ∈ fishburnAvoidingPos2 n [PatternPerm.perm1243])
    (h0 : (ω ⟨0, by omega⟩).val = k₀) (hm1 : k₀ + 2 ≤ (ω ⟨2, by omega⟩).val) :
    ω = pos1243SpikePerm n k₀ (ω ⟨2, by omega⟩).val hk hm1 (ω ⟨2, by omega⟩).isLt := by
  have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega) [PatternPerm.perm1243] ω).mp hω
  rcases mem_fishburnAvoiding_pair.mp h2.1 with ⟨hf, h321, h1243⟩
  have h1 : (ω ⟨1, by omega⟩).val = 0 := congrArg Fin.val h2.2
  let m := (ω ⟨2, by omega⟩).val
  have hm_lt : m < n := (ω ⟨2, by omega⟩).isLt
  have hv3 : (ω ⟨3, by omega⟩).val = 1 := by
    let v₃ := (ω ⟨3, by omega⟩).val
    have hv3_ne : v₃ ≠ 0 ∧ v₃ ≠ k₀ ∧ v₃ ≠ m :=
      ⟨fun h ↦ by have := congrArg Fin.val (ω.injective (Fin.ext (h.trans h1.symm))); simp at this,
       fun h ↦ by have := congrArg Fin.val (ω.injective (Fin.ext (h.trans h0.symm))); simp at this,
       fun h ↦ by have := congrArg Fin.val (ω.injective (Fin.ext h)); simp at this⟩
    by_contra hne1
    by_cases hlt_m : v₃ < m
    · let p₁ : Fin n := ω.symm ⟨1, by omega⟩
      have hp₁_v : (ω p₁).val = 1 := congrArg Fin.val (ω.apply_symm_apply _)
      have hp₁_ge4 : 4 ≤ p₁.val :=
        index_ge_four (by omega) ω (by omega) (by omega) (by omega) (by omega)
      exact (avoidsPattern_perm321_iff ω).mp h321 ⟨2, by omega⟩ ⟨3, by omega⟩ p₁
        (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
        ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr hlt_m⟩
    · let q : Fin n := ω.symm ⟨m - 1, by omega⟩
      have hq_v : (ω q).val = m - 1 := congrArg Fin.val (ω.apply_symm_apply _)
      have hq_ge4 : 4 ≤ q.val :=
        index_ge_four (by omega) ω (by omega) (by omega) (by omega) (by omega)
      exact (isFishburn_iff_forall ω).mp hf ⟨2, by omega⟩ ⟨3, by omega⟩ q rfl
        (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by omega))
        (Fin.lt_def.mpr (by omega)) (by omega)
  refine eq_of_eq_on_of_strictMono_compl (fun i : Fin n ↦ i.val < 4) ?_ ?_
    (fun a b ha _ hab ↦ pos1243SpikePerm_strictMono_ge_three n k₀ m hk hm1 hm_lt (by omega) hab)
  · intro x hx; ext; rw [pos1243SpikePerm_val]
    rcases (show x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 by omega) with
      hx0 | hx1 | hx2 | hx3
    · rw [show x = ⟨0, by omega⟩ from Fin.ext hx0, h0]; simp
    · rw [show x = ⟨1, by omega⟩ from Fin.ext hx1, h1]; simp
    · rw [show x = ⟨2, by omega⟩ from Fin.ext hx2]; simp
    · rw [show x = ⟨3, by omega⟩ from Fin.ext hx3, hv3]; dsimp; split_ifs <;> omega
  · intro a b _ hb hab
    rcases lt_or_gt_of_ne (fun h ↦ hab.ne (ω.injective h)) with hlt | hgt
    · exact hlt
    · have hne0 : (ω b).val ≠ 0 := fun h ↦ hb <| by
        have := congrArg Fin.val (ω.injective (Fin.ext (h.trans h1.symm))); dsimp at this; omega
      have hne1 : (ω b).val ≠ 1 := fun h ↦ hb <| by
        have := congrArg Fin.val (ω.injective (Fin.ext (h.trans hv3.symm))); dsimp at this; omega
      exact absurd ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), hgt⟩
        ((avoidsPattern_perm1243_iff ω).mp h1243 ⟨1, by omega⟩ ⟨3, by omega⟩ a b
          (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)) hab)

private lemma eq_pos1243BlockPerm_of_lt {n k₀ : ℕ} (hn : 5 ≤ n) (hk : 2 ≤ k₀)
    (hkn : k₀ + 2 ≤ n) {ω : Perm (Fin n)}
    (hω : ω ∈ fishburnAvoidingPos2 n [PatternPerm.perm1243])
    (h0 : (ω ⟨0, by omega⟩).val = k₀) (hlt : (ω ⟨2, by omega⟩).val < k₀ + 2) :
    ∃ (s : ℕ) (hs : k₀ + s < n), ω = pos1243BlockPerm n k₀ s hk hkn hs := by
  have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega) [PatternPerm.perm1243] ω).mp hω
  rcases mem_fishburnAvoiding_pair.mp h2.1 with ⟨_, h321, h1243⟩
  have h1 : (ω ⟨1, by omega⟩).val = 0 := congrArg Fin.val h2.2
  have hv2_nek : (ω ⟨2, by omega⟩).val ≠ k₀ := fun h ↦ by
    have := congrArg Fin.val (ω.injective (Fin.ext (h.trans h0.symm))); simp at this
  have hv2_ne0 : (ω ⟨2, by omega⟩).val ≠ 0 := fun h ↦ by
    have := congrArg Fin.val (ω.injective (Fin.ext (h.trans h1.symm))); simp at this
  by_cases hv2_lt_k : (ω ⟨2, by omega⟩).val < k₀
  · have hv2_eq1 : (ω ⟨2, by omega⟩).val = 1 := by
      by_contra hne1
      let p₁ : Fin n := ω.symm ⟨1, by omega⟩
      have hp₁_v : (ω p₁).val = 1 := congrArg Fin.val (ω.apply_symm_apply _)
      have hp₁_ge3 : 3 ≤ p₁.val := index_ge_three (by omega) ω (by omega) (by omega) (by omega)
      exact (avoidsPattern_perm321_iff ω).mp h321 ⟨0, by omega⟩ ⟨2, by omega⟩ p₁
        (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
        ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
    refine ⟨0, by omega, eq_of_eq_on_of_strictMono_compl (fun i : Fin n ↦ i.val < 3) ?_ ?_ ?_⟩
    · intro x hx; ext; rw [pos1243BlockPerm_val]
      rcases (show x.val = 0 ∨ x.val = 1 ∨ x.val = 2 by omega) with hx0 | hx1 | hx2
      · rw [show x = ⟨0, by omega⟩ from Fin.ext hx0, h0]; simp
      · rw [show x = ⟨1, by omega⟩ from Fin.ext hx1, h1]; simp
      · rw [show x = ⟨2, by omega⟩ from Fin.ext hx2, hv2_eq1]; dsimp; split_ifs <;> omega
    · intro a b _ hb hab
      rcases lt_or_gt_of_ne (fun h ↦ hab.ne (ω.injective h)) with hlt' | hgt
      · exact hlt'
      · have hne0 : (ω b).val ≠ 0 := fun h ↦ hb <| by
          have := congrArg Fin.val (ω.injective (Fin.ext (h.trans h1.symm))); dsimp at this; omega
        have hne1 : (ω b).val ≠ 1 := fun h ↦ hb <| by
          have := congrArg Fin.val (ω.injective (Fin.ext (h.trans hv2_eq1.symm)))
          dsimp at this; omega
        exact absurd ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), hgt⟩
          ((avoidsPattern_perm1243_iff ω).mp h1243 ⟨1, by omega⟩ ⟨2, by omega⟩ a b
            (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)) hab)
    · intro a b _ _ hab; have hab' : a.val < b.val := hab
      rw [Fin.lt_def, pos1243BlockPerm_val, pos1243BlockPerm_val]; split_ifs <;> omega
  · have hv2_eq : (ω ⟨2, by omega⟩).val = k₀ + 1 := by omega
    let p₁ : Fin n := ω.symm ⟨1, by omega⟩
    have hp₁_v : (ω p₁).val = 1 := congrArg Fin.val (ω.apply_symm_apply _)
    have hp₁_ge3 : 3 ≤ p₁.val := index_ge_three (by omega) ω (by omega) (by omega) (by omega)
    have hnot_low_hi : ∀ u : Fin n, 2 < u.val → ¬ ((ω u).val = 0 ∨ k₀ ≤ (ω u).val ∧
        (ω u).val ≤ k₀ + 1) := fun u hu hbad ↦ by
      rcases hbad with hu0 | ⟨huk0, huk1⟩
      · have := congrArg Fin.val (ω.injective (Fin.ext (hu0.trans h1.symm))); dsimp at this; omega
      · by_cases heq : (ω u).val = k₀
        · have := congrArg Fin.val (ω.injective (Fin.ext (heq.trans h0.symm))); dsimp at this; omega
        · have heq1 : (ω u).val = k₀ + 1 := by omega
          have := congrArg Fin.val (ω.injective (Fin.ext (heq1.trans hv2_eq.symm)))
          dsimp at this; omega
    have hcontig : ∀ d : ℕ, d ≤ k₀ - 2 →
        ∃ hd_lt : p₁.val + d < n, (ω ⟨p₁.val + d, hd_lt⟩).val = 1 + d := by
      intro d; induction d using Nat.strong_induction_on with
      | ind d ih =>
        cases d with
        | zero => exact fun _ ↦ ⟨p₁.isLt, hp₁_v⟩
        | succ d =>
          intro hd1; obtain ⟨hd_lt, hd_v⟩ := ih d (Nat.lt_succ_self d) (by omega)
          let q : Fin n := ω.symm ⟨1 + (d + 1), by omega⟩
          have hq_v : (ω q).val = 1 + (d + 1) := congrArg Fin.val (ω.apply_symm_apply _)
          have hp_lt_q : (⟨p₁.val + d, hd_lt⟩ : Fin n) < q :=
            low_pos_lt_of_avoids_perm321 (by omega) h321 (by omega) (by omega)
          have hp_lt_q' : p₁.val + d < q.val := hp_lt_q
          have hd1_lt : p₁.val + (d + 1) < n := lt_of_le_of_lt (by omega) q.isLt
          refine ⟨hd1_lt, ?_⟩
          have hq_eq : q.val = p₁.val + (d + 1) := by
            by_contra hne
            let r : Fin n := ⟨p₁.val + (d + 1), hd1_lt⟩
            have hr_lt_q : r < q := Fin.lt_def.mpr (by dsimp [r]; omega)
            have hr_ge : k₀ + 2 ≤ (ω r).val := by
              by_contra hr_lt
              have hnb := hnot_low_hi r (by dsimp [r]; omega)
              by_cases hr_le_d : (ω r).val ≤ 1 + d
              · obtain ⟨hc_lt, hc_v⟩ := ih ((ω r).val - 1) (by omega) (by omega)
                have hωr_eq : ω r = ω ⟨p₁.val + ((ω r).val - 1), hc_lt⟩ :=
                  Fin.ext (by rw [hc_v]; omega)
                have hv : p₁.val + (d + 1) = p₁.val + ((ω r).val - 1) :=
                  congrArg Fin.val (ω.injective hωr_eq)
                omega
              · by_cases hr_eq_q : (ω r).val = 1 + (d + 1)
                · exact hr_lt_q.ne (ω.injective (Fin.ext (hr_eq_q.trans hq_v.symm)))
                · exact lt_asymm hr_lt_q (low_pos_lt_of_avoids_perm321 (by omega) h321
                    (show (ω q).val < (ω r).val by omega) (by omega))
            exact (avoidsPattern_perm1243_iff ω).mp h1243 ⟨1, by omega⟩ ⟨p₁.val + d, hd_lt⟩ r q
              (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp [r]; omega)) hr_lt_q
              ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
          rw [show (⟨p₁.val + (d + 1), hd1_lt⟩ : Fin n) = q from Fin.ext hq_eq.symm]; exact hq_v
    obtain ⟨hend_lt, _⟩ := hcontig (k₀ - 2) (le_refl _)
    let s := p₁.val - 2
    refine ⟨s, by omega, eq_of_eq_on_of_strictMono_compl
      (fun i : Fin n ↦ i.val ≤ 2 ∨ (2 + s ≤ i.val ∧ i.val < 1 + s + k₀)) ?_ ?_ ?_⟩
    · intro x hx; ext; rw [pos1243BlockPerm_val]
      rcases hx with hx2 | ⟨hxlo, hxhi⟩
      · rcases (show x.val = 0 ∨ x.val = 1 ∨ x.val = 2 by omega) with hx0 | hx1 | hx2'
        · rw [show x = ⟨0, by omega⟩ from Fin.ext hx0, h0]; simp
        · rw [show x = ⟨1, by omega⟩ from Fin.ext hx1, h1]; simp
        · rw [show x = ⟨2, by omega⟩ from Fin.ext hx2', hv2_eq]; dsimp; split_ifs <;> omega
      · obtain ⟨hd_lt, hd_v⟩ := hcontig (x.val - 2 - s) (by omega)
        have hxv : (ω x).val = 1 + (x.val - 2 - s) := by
          rw [← hd_v]; exact congrArg (fun y ↦ (ω y).val) (Fin.ext (by dsimp [s]; omega))
        rw [hxv]; split_ifs <;> omega
    · intro a b ha hb hab
      rcases lt_or_gt_of_ne (fun h ↦ hab.ne (ω.injective h)) with hlt' | hgt
      · exact hlt'
      · exfalso; push Not at ha hb
        have hb_ge : k₀ + 2 ≤ (ω b).val := by
          by_contra hb_lt
          have hnb := hnot_low_hi b (by omega)
          obtain ⟨hd_lt, hd_v⟩ := hcontig ((ω b).val - 1) (by omega)
          have hωb_eq : ω b = ω ⟨p₁.val + ((ω b).val - 1), hd_lt⟩ :=
            Fin.ext (by rw [hd_v]; omega)
          have hv := congrArg Fin.val (ω.injective hωb_eq)
          dsimp [s] at hb hv; omega
        exact (avoidsPattern_perm1243_iff ω).mp h1243 ⟨1, by omega⟩ ⟨2, by omega⟩ a b
          (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)) hab
          ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), hgt⟩
    · intro a b ha hb hab; have hab' : a.val < b.val := hab; push Not at ha hb
      rw [Fin.lt_def, pos1243BlockPerm_val, pos1243BlockPerm_val]; split_ifs <;> omega

private lemma card_filter_pos2_perm1243_mid {n k₀ : ℕ} (hn : 5 ≤ n) (hk : 2 ≤ k₀)
    (hkn : k₀ + 2 ≤ n) :
    ((fishburnAvoidingPos2 n [PatternPerm.perm1243]).filter
      fun ω ↦ (ω ⟨0, by omega⟩).val = k₀).card = 2 * (n - 1 - k₀) := by
  let f : Fin (n - k₀) ⊕ Fin (n - 2 - k₀) → Perm (Fin n) := fun x ↦
    match x with
    | Sum.inl s => pos1243BlockPerm n k₀ s.val hk hkn (by have := s.isLt; omega)
    | Sum.inr j => pos1243SpikePerm n k₀ (k₀ + 2 + j.val) hk (by omega) (by have := j.isLt; omega)
  have hf_inj : Function.Injective f := by
    rintro (s₁ | j₁) (s₂ | j₂) h
    · have hs := congrArg (fun ω : Perm (Fin n) ↦ (ω.symm ⟨1, by omega⟩).val) h
      dsimp only [f] at hs
      rw [pos1243BlockPerm_symm_val, pos1243BlockPerm_symm_val] at hs
      simp only [pos1243BlockInv, Nat.one_ne_zero, ↓reduceIte, show 1 < k₀ by omega] at hs
      exact congrArg Sum.inl (Fin.ext (by omega))
    · have hv := congrArg (fun ω : Perm (Fin n) ↦ (ω ⟨2, by omega⟩).val) h
      dsimp only [f] at hv; rw [pos1243BlockPerm_val, pos1243SpikePerm_val] at hv
      dsimp at hv; split_ifs at hv <;> omega
    · have hv := congrArg (fun ω : Perm (Fin n) ↦ (ω ⟨2, by omega⟩).val) h
      dsimp only [f] at hv; rw [pos1243SpikePerm_val, pos1243BlockPerm_val] at hv
      dsimp at hv; split_ifs at hv <;> omega
    · have hv := congrArg (fun ω : Perm (Fin n) ↦ (ω ⟨2, by omega⟩).val) h
      dsimp only [f] at hv; rw [pos1243SpikePerm_val, pos1243SpikePerm_val] at hv
      dsimp at hv; exact congrArg Sum.inr (Fin.ext (by omega))
  have heq : ((fishburnAvoidingPos2 n [PatternPerm.perm1243]).filter
      fun ω ↦ (ω ⟨0, by omega⟩).val = k₀) = Finset.univ.image f := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hω, h0⟩
      by_cases hge : k₀ + 2 ≤ (ω ⟨2, by omega⟩).val
      · refine ⟨Sum.inr ⟨(ω ⟨2, by omega⟩).val - (k₀ + 2),
          by have := (ω ⟨2, by omega⟩).isLt; omega⟩, ?_⟩
        dsimp only [f]
        have hm : k₀ + 2 + ((ω ⟨2, by omega⟩).val - (k₀ + 2)) = (ω ⟨2, by omega⟩).val := by omega
        have heq_sp := eq_pos1243SpikePerm_of_ge hn hk hω h0 hge
        ext i
        have hi := congrArg (fun σ : Perm (Fin n) ↦ (σ i).val) heq_sp
        rw [hi, pos1243SpikePerm_val, pos1243SpikePerm_val]; simp only [hm]
      · obtain ⟨s, hs, rfl⟩ := eq_pos1243BlockPerm_of_lt hn hk hkn hω h0 (by omega)
        exact ⟨Sum.inl ⟨s, by omega⟩, rfl⟩
    · rintro ⟨s | j, rfl⟩
      · exact ⟨pos1243BlockPerm_mem_pos2 _ _ _ _ _ _, by rw [pos1243BlockPerm_val]; simp⟩
      · exact ⟨pos1243SpikePerm_mem_pos2 _ _ _ _ _ _, by rw [pos1243SpikePerm_val]; simp⟩
  rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]
  omega

private lemma card_filter_pos2_perm1243_head_one {r : ℕ} (hr : 1 ≤ r) :
    ((fishburnAvoidingPos2 (r + 2) [PatternPerm.perm1243]).filter
      fun ω ↦ (ω 0).val = 1).card = r := by
  suffices heq : ((fishburnAvoidingPos2 (r + 2) [PatternPerm.perm1243]).filter
      fun ω ↦ (ω 0).val = 1) =
      (fishburnAvoiding r [PatternPerm.perm321, PatternPerm.perm132]).image prependTwoOne by
    rw [heq, Finset.card_image_of_injective _ prependTwoOne_injective, lem_321_132 hr]
  ext ω; simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hω, h0⟩
    have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega) [PatternPerm.perm1243] ω).mp hω
    rcases mem_fishburnAvoiding_pair.mp h2.1 with ⟨hf, h321, h1243⟩
    let τ := prependTwoOneEquiv r ⟨ω, Fin.ext h0, h2.2⟩
    have hpr : prependTwoOne τ = ω := prependTwoOne_prependTwoOneEquiv r ⟨ω, Fin.ext h0, h2.2⟩
    refine ⟨τ, mem_fishburnAvoiding_pair.mpr ⟨(isFishburn_prependTwoOne_iff τ).mp (hpr.symm ▸ hf),
      (avoidsPattern_prependTwoOne_perm321_iff τ).mp (hpr.symm ▸ h321), ?_⟩, hpr⟩
    exact (avoidsPattern_prependTwoOne_directSum_one_iff τ (by decide)).mp
      (perm1243_eq_directSum ▸ hpr.symm ▸ h1243)
  · rintro ⟨τ, hτ, rfl⟩
    rcases mem_fishburnAvoiding_pair.mp hτ with ⟨hf, h321, h132⟩
    refine ⟨?_, by rw [prependTwoOne_zero]; rfl⟩
    rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoiding_pair, perm1243_eq_directSum]
    exact ⟨⟨(isFishburn_prependTwoOne_iff τ).mpr hf,
      (avoidsPattern_prependTwoOne_perm321_iff τ).mpr h321,
      (avoidsPattern_prependTwoOne_directSum_one_iff τ (by decide)).mpr h132⟩,
      prependTwoOne_one τ⟩

private lemma sum_two_mul_sub_Icc (m : ℕ) :
    (∑ k₀ ∈ Finset.Icc 2 (m + 3), 2 * (m + 4 - k₀)) = (m + 2) * (m + 3) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hsplit : Finset.Icc 2 (m + 4) = insert (m + 4) (Finset.Icc 2 (m + 3)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hcard : (Finset.Icc 2 (m + 3)).card = m + 2 := by rw [Nat.card_Icc]; omega
    have hadd : (∑ k₀ ∈ Finset.Icc 2 (m + 3), 2 * (m + 5 - k₀)) =
        (∑ k₀ ∈ Finset.Icc 2 (m + 3), 2 * (m + 4 - k₀)) + 2 * (m + 2) := by
      calc (∑ k₀ ∈ Finset.Icc 2 (m + 3), 2 * (m + 5 - k₀))
          = ∑ k₀ ∈ Finset.Icc 2 (m + 3), (2 * (m + 4 - k₀) + 2) :=
            Finset.sum_congr rfl fun k₀ hk₀ ↦ by rw [Finset.mem_Icc] at hk₀; omega
        _ = (∑ k₀ ∈ Finset.Icc 2 (m + 3), 2 * (m + 4 - k₀)) + 2 * (m + 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, hcard, smul_eq_mul]; ring
    rw [hsplit, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), hadd, ih,
      show m + 5 - (m + 4) = 1 by omega]
    ring

/-- For `2 ≤ n`, `|F_n^{(2)}(321, 1243)| = n ^ 2 + 5 - 4 * n`. -/
theorem prop_1243_2_nat {n : ℕ} (hn : 2 ≤ n) :
    (fishburnAvoidingPos2 n [PatternPerm.perm1243]).card = n ^ 2 + 5 - 4 * n := by
  by_cases hn2 : n = 2
  · subst hn2; decide
  · by_cases hn3 : n = 3
    · subst hn3; decide
    · by_cases hn4 : n = 4
      · subst hn4; decide
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 5 ≤ n by omega)
        have hpart : Finset.Icc 1 (m + 4) =
            insert 1 (insert (m + 4) (Finset.Icc 2 (m + 3))) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have h1243_hl : (headLastPerm (m + 4)).AvoidsPattern PatternPerm.perm1243 := by
          rw [avoidsPattern_perm1243_iff]; intro i j k l hij hjk hkl ⟨_, _, hlk⟩
          have hk_pos : 0 < k.val := by
            have : i.val < j.val := hij; have : j.val < k.val := hjk; omega
          have hlk' : (headLastPerm (m + 4) l).val < (headLastPerm (m + 4) k).val := hlk
          rw [val_headLastPerm_of_pos hk_pos,
            val_headLastPerm_of_pos (by have : k.val < l.val := hkl; omega)] at hlk'
          have : k.val < l.val := hkl; omega
        rw [show m + 5 = (m + 3) + 2 from rfl,
          Finset.card_eq_sum_card_fiberwise
            (f := fun ω : Perm (Fin ((m + 3) + 2)) ↦ (ω 0).val) (t := Finset.Icc 1 (m + 4))
            (fun ω hω ↦ Finset.mem_coe.mpr (head_val_mem_Icc_of_pos2 hω)),
          hpart, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by rw [Finset.mem_Icc]; omega),
          card_filter_pos2_perm1243_head_one (by omega : 1 ≤ m + 3),
          card_filter_pos2_head_last (m := m + 3)
            (fun σ hσ ↦ (List.mem_singleton.mp hσ) ▸ h1243_hl)]
        have hmid : (∑ x ∈ Finset.Icc 2 (m + 3),
            ((fishburnAvoidingPos2 ((m + 3) + 2) [PatternPerm.perm1243]).filter
              fun ω ↦ (ω 0).val = x).card) =
            ∑ x ∈ Finset.Icc 2 (m + 3), 2 * (m + 4 - x) :=
          Finset.sum_congr rfl fun x hx ↦ card_filter_pos2_perm1243_mid
            (n := (m + 3) + 2) (k₀ := x) (by omega) (Finset.mem_Icc.mp hx).1
            (by have := (Finset.mem_Icc.mp hx).2; omega)
        rw [hmid, sum_two_mul_sub_Icc m]
        have hsq : ((m + 3) + 2) ^ 2 + 5 = m ^ 2 + 10 * m + 30 := by ring
        have hmul : (m + 2) * (m + 3) = m ^ 2 + 5 * m + 6 := by ring
        omega

/-- For `2 ≤ n`, `|F_n^{(2)}(321, 1243)| = n^2 - 4n + 5` in `ℤ`. -/
theorem prop_1243_2 {n : ℕ} (hn : 2 ≤ n) :
    ((fishburnAvoidingPos2 n [PatternPerm.perm1243]).card : ℤ) =
      (n : ℤ) ^ 2 - 4 * (n : ℤ) + 5 := by
  rw [prop_1243_2_nat hn, Nat.cast_sub (show 4 * n ≤ n ^ 2 + 5 by nlinarith)]; push_cast; ring

/-- For `2 ≤ n`, `|F_n(321, 1243)| = n ^ 2 + 4 - 3 * n`. -/
theorem thm_1243_nat {n : ℕ} (hn : 2 ≤ n) :
    (fishburnAvoiding n [PatternPerm.perm321, PatternPerm.perm1243]).card =
      n ^ 2 + 4 - 3 * n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [card_fishburnAvoiding_perm321_eq_add (by omega) [PatternPerm.perm1243],
    show m + 2 = (m + 1) + 1 from rfl, perm1243_eq_directSum,
    card_fishburnAvoidingPos1_succ_directSum_one (m + 1) PatternPerm.perm132,
    lem_321_132 (by omega : 1 ≤ m + 1), ← perm1243_eq_directSum,
    prop_1243_2_nat (by omega : 2 ≤ (m + 1) + 1)]
  have hsq : ((m + 1) + 1) ^ 2 = m ^ 2 + 4 * m + 4 := by ring
  omega

/-- For `2 ≤ n`, `|F_n(321, 1243)| = n^2 - 3n + 4` in `ℤ`. -/
theorem thm_1243 {n : ℕ} (hn : 2 ≤ n) :
    ((fishburnAvoiding n [PatternPerm.perm321, PatternPerm.perm1243]).card : ℤ) =
      (n : ℤ) ^ 2 - 3 * (n : ℤ) + 4 := by
  rw [thm_1243_nat hn, Nat.cast_sub (show 3 * n ≤ n ^ 2 + 4 by nlinarith)]; push_cast; ring

end Subsection2_1

section Subsection2_2

private lemma head_val_ge_sub_three_of_pos2_perm2134 {m : ℕ}
    {ω : Perm (Fin (m + 4))} (hω : ω ∈ fishburnAvoidingPos2 (m + 4) [perm2134]) :
    m + 1 ≤ (ω 0).val := by
  have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega) [perm2134] ω).mp hω
  rcases mem_fishburnAvoiding_pair.mp h2.1 with ⟨_, h321, h2134⟩
  have h1 : (ω ⟨1, by omega⟩).val = 0 := congrArg Fin.val h2.2
  let k₀ := (ω 0).val
  have hk_pos : 1 ≤ k₀ := (Finset.mem_Icc.mp (head_val_mem_Icc_of_pos2 (m := m + 2) hω)).1
  by_contra hlt
  let p₁ : Fin (m + 4) := ω.symm ⟨k₀ + 1, by omega⟩
  let p₂ : Fin (m + 4) := ω.symm ⟨k₀ + 2, by omega⟩
  let p₃ : Fin (m + 4) := ω.symm ⟨k₀ + 3, by omega⟩
  have hp₁_v : (ω p₁).val = k₀ + 1 := congrArg Fin.val (ω.apply_symm_apply _)
  have hp₂_v : (ω p₂).val = k₀ + 2 := congrArg Fin.val (ω.apply_symm_apply _)
  have hp₃_v : (ω p₃).val = k₀ + 3 := congrArg Fin.val (ω.apply_symm_apply _)
  have hdesc : ∀ a b : Fin (m + 4), k₀ < (ω a).val → (ω a).val < (ω b).val → b < a := by
    intro a b ha hab
    have ha2 : 2 ≤ a.val := pos2_index_ge_two (by omega) ω
      (by change (ω a).val ≠ k₀; omega) (by omega)
    rcases lt_or_gt_of_ne (fun h ↦ hab.ne (congrArg (fun x ↦ (ω x).val) h)) with hab_lt | hba_lt
    · exfalso
      exact (avoidsPattern_perm2134_iff ω).mp h2134 0 ⟨1, by omega⟩ a b
        (Fin.lt_def.mpr Nat.zero_lt_one)
        (Fin.lt_def.mpr (Nat.lt_of_lt_of_le Nat.one_lt_two ha2)) hab_lt
        ⟨Fin.lt_def.mpr (by rw [h1]; omega), Fin.lt_def.mpr ha, Fin.lt_def.mpr hab⟩
    · exact hba_lt
  exact (avoidsPattern_perm321_iff ω).mp h321 p₃ p₂ p₁
    (hdesc p₂ p₃ (by omega) (by omega)) (hdesc p₁ p₂ (by omega) (by omega))
    ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

private def pos2Sub3Fun (m j x : ℕ) : ℕ :=
  if x = j + 2 then m + 3 else if x = 0 then m + 1 else if x = m + 3 then m + 2
  else if x < j + 2 then x - 1 else x - 2

private def pos2Sub3Inv (m j v : ℕ) : ℕ :=
  if v = m + 3 then j + 2 else if v = m + 2 then m + 3 else if v = m + 1 then 0
  else if v ≤ j then v + 1 else v + 2

private lemma pos2Sub3Fun_lt {m j x : ℕ} (hj : j < m + 1) (hx : x < m + 4) :
    pos2Sub3Fun m j x < m + 4 := by
  dsimp only [pos2Sub3Fun]; split_ifs <;> omega

private lemma pos2Sub3Inv_lt {m j v : ℕ} (hj : j < m + 1) (hv : v < m + 4) :
    pos2Sub3Inv m j v < m + 4 := by
  dsimp only [pos2Sub3Inv]; split_ifs <;> omega

private lemma pos2Sub3Inv_pos2Sub3Fun {m j x : ℕ} (hj : j < m + 1) (hx : x < m + 4) :
    pos2Sub3Inv m j (pos2Sub3Fun m j x) = x := by
  dsimp only [pos2Sub3Fun]; split_ifs <;> (dsimp only [pos2Sub3Inv]; split_ifs) <;> omega

private lemma pos2Sub3Fun_pos2Sub3Inv {m j v : ℕ} (hj : j < m + 1) :
    pos2Sub3Fun m j (pos2Sub3Inv m j v) = v := by
  dsimp only [pos2Sub3Inv]
  split_ifs with h1 h2 h3 h4
  · dsimp only [pos2Sub3Fun]; simp [h1]
  · dsimp only [pos2Sub3Fun]; simp [h2]; omega
  · dsimp only [pos2Sub3Fun]; simp [h3]
  · dsimp only [pos2Sub3Fun]
    rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_left_iff.mpr (fun h ↦ by exfalso; omega)]
    omega
  · dsimp only [pos2Sub3Fun]
    rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega)]
    omega

private def pos2Perm2134Sub3Perm (m : ℕ) (j : Fin (m + 1)) : Perm (Fin (m + 4)) where
  toFun x := ⟨pos2Sub3Fun m j.val x.val, pos2Sub3Fun_lt j.isLt x.isLt⟩
  invFun v := ⟨pos2Sub3Inv m j.val v.val, pos2Sub3Inv_lt j.isLt v.isLt⟩
  left_inv x := Fin.ext (pos2Sub3Inv_pos2Sub3Fun j.isLt x.isLt)
  right_inv _ := Fin.ext (pos2Sub3Fun_pos2Sub3Inv j.isLt)

private lemma pos2Perm2134Sub3Perm_val (m : ℕ) (j : Fin (m + 1)) (x : Fin (m + 4)) :
    (pos2Perm2134Sub3Perm m j x).val =
      if x.val = j.val + 2 then m + 3 else if x.val = 0 then m + 1
      else if x.val = m + 3 then m + 2 else if x.val < j.val + 2 then x.val - 1
      else x.val - 2 := rfl

private lemma pos2Perm2134Sub3Perm_symm_val (m : ℕ) (j : Fin (m + 1)) (v : Fin (m + 4)) :
    ((pos2Perm2134Sub3Perm m j).symm v).val = pos2Sub3Inv m j.val v.val := rfl

private lemma card_filter_pos2_perm2134_sub3 (m : ℕ) :
    ((fishburnAvoidingPos2 (m + 4) [perm2134]).filter fun ω ↦ (ω 0).val = m + 1).card =
      m + 1 := by
  have hf_inj : Function.Injective (pos2Perm2134Sub3Perm m) := fun j₁ j₂ h ↦ by
    have hs := congrArg (fun ω ↦ (ω.symm ⟨m + 3, by omega⟩).val) h
    rw [pos2Perm2134Sub3Perm_symm_val, pos2Perm2134Sub3Perm_symm_val] at hs
    simp [pos2Sub3Inv] at hs; exact Fin.ext (by omega)
  suffices heq : ((fishburnAvoidingPos2 (m + 4) [perm2134]).filter fun ω ↦ (ω 0).val = m + 1) =
      Finset.univ.image (pos2Perm2134Sub3Perm m) by
    rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  ext ω; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hω, h0⟩
    have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega) [perm2134] ω).mp hω
    rcases mem_fishburnAvoiding_pair.mp h2.1 with ⟨_, h321, h2134⟩
    have h1 : (ω ⟨1, by omega⟩).val = 0 := congrArg Fin.val h2.2
    let q₁ := ω.symm ⟨m + 3, by omega⟩
    let q₂ := ω.symm ⟨m + 2, by omega⟩
    have hq₁_v : (ω q₁).val = m + 3 := congrArg Fin.val (ω.apply_symm_apply _)
    have hq₂_v : (ω q₂).val = m + 2 := congrArg Fin.val (ω.apply_symm_apply _)
    have hq₁_ge2 : 2 ≤ q₁.val := pos2_index_ge_two (by omega) ω
      (by change (ω q₁).val ≠ (ω 0).val; omega) (by omega)
    have hq₂_ge2 : 2 ≤ q₂.val := pos2_index_ge_two (by omega) ω
      (by change (ω q₂).val ≠ (ω 0).val; omega) (by omega)
    have hq₁_lt_q₂ : q₁ < q₂ := by
      rcases lt_or_gt_of_ne (fun h : q₁ = q₂ ↦ by
          have := congrArg (fun x ↦ (ω x).val) h; omega) with hlt | hgt
      · exact hlt
      · exfalso
        exact (avoidsPattern_perm2134_iff ω).mp h2134 0 ⟨1, by omega⟩ q₂ q₁
          (Fin.lt_def.mpr Nat.zero_lt_one)
          (Fin.lt_def.mpr (Nat.lt_of_lt_of_le Nat.one_lt_two hq₂_ge2)) hgt
          ⟨Fin.lt_def.mpr (by rw [h0, h1]; omega), Fin.lt_def.mpr (by rw [h0]; omega),
           Fin.lt_def.mpr (by omega)⟩
    have hq₂_eq : q₂.val = m + 3 := by
      by_contra hne
      have hq₂_lt : q₂ < Fin.last (m + 3) := Fin.lt_def.mpr (by have := q₂.isLt; simp; omega)
      have hne_m3 : (ω (Fin.last (m + 3))).val ≠ m + 3 := fun h ↦
        (hq₁_lt_q₂.trans hq₂_lt).ne' (ω.injective (Fin.ext (h.trans hq₁_v.symm)))
      have hne_m2 : (ω (Fin.last (m + 3))).val ≠ m + 2 := fun h ↦
        hq₂_lt.ne' (ω.injective (Fin.ext (h.trans hq₂_v.symm)))
      have hne_m1 : (ω (Fin.last (m + 3))).val ≠ m + 1 := fun h ↦ by
        have := congrArg Fin.val (ω.injective (Fin.ext (h.trans h0.symm))); simp at this
      exact (avoidsPattern_perm321_iff ω).mp h321 q₁ q₂ (Fin.last (m + 3)) hq₁_lt_q₂ hq₂_lt
        ⟨Fin.lt_def.mpr (by have := (ω (Fin.last (m + 3))).isLt; omega),
         Fin.lt_def.mpr (by omega)⟩
    let j : Fin (m + 1) := ⟨q₁.val - 2, by have : q₁.val < q₂.val := hq₁_lt_q₂; omega⟩
    refine ⟨j, (eq_of_eq_on_of_strictMono_compl
      (fun i : Fin (m + 4) ↦ i.val = 0 ∨ i.val = q₁.val ∨ i.val = m + 3) ?_ ?_ ?_).symm⟩
    · intro x hx; ext; rw [pos2Perm2134Sub3Perm_val]; dsimp [j]
      rcases hx with hx0 | hxq₁ | hxm3
      · rw [show x = 0 from Fin.ext hx0, h0]; simp
      · rw [show x = q₁ from Fin.ext hxq₁, hq₁_v]; split_ifs <;> omega
      · rw [show x = q₂ from Fin.ext (hxm3.trans hq₂_eq.symm), hq₂_v]; split_ifs <;> omega
    · intro a b ha _ hab; push Not at ha
      rcases lt_or_gt_of_ne (fun h ↦ hab.ne (ω.injective h)) with hlt | hgt
      · exact hlt
      · have hne_m3 : (ω a).val ≠ m + 3 := fun h ↦ ha.2.1 <|
          congrArg Fin.val (ω.injective (Fin.ext (h.trans hq₁_v.symm)))
        have hne_m2 : (ω a).val ≠ m + 2 := fun h ↦ ha.2.2 <| by
          have := congrArg Fin.val (ω.injective (Fin.ext (h.trans hq₂_v.symm))); omega
        have hne_m1 : (ω a).val ≠ m + 1 := fun h ↦ ha.1 <|
          congrArg Fin.val (ω.injective (Fin.ext (h.trans h0.symm)))
        exact absurd ⟨hgt, Fin.lt_def.mpr (by have := (ω a).isLt; rw [h0]; omega)⟩
          ((avoidsPattern_perm321_iff ω).mp h321 0 a b
            (Fin.lt_def.mpr (Nat.pos_of_ne_zero ha.1)) hab)
    · intro a b ha hb hab; have hab' : a.val < b.val := hab; push Not at ha hb
      rw [Fin.lt_def, pos2Perm2134Sub3Perm_val, pos2Perm2134Sub3Perm_val]
      dsimp [j]; split_ifs <;> omega
  · rintro ⟨j, rfl⟩
    let ω := pos2Perm2134Sub3Perm m j; have hj_lt := j.isLt
    have hlo : ∀ a b : Fin (m + 4), a < b → (ω a).val < m + 1 → (ω b).val < m + 1 →
        ω a < ω b := fun a b hab ha hb ↦ by
      have hab' : a.val < b.val := hab
      rw [Fin.lt_def, pos2Perm2134Sub3Perm_val, pos2Perm2134Sub3Perm_val]
      rw [pos2Perm2134Sub3Perm_val] at ha hb; split_ifs at ha hb ⊢ <;> omega
    refine ⟨?_, by rw [pos2Perm2134Sub3Perm_val]; simp⟩
    rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoiding_pair]
    refine ⟨⟨?_, ?_, ?_⟩,
      Fin.ext (by rw [pos2Perm2134Sub3Perm_val]; dsimp only; split_ifs <;> omega)⟩
    · refine isFishburn_of_pred_pos_lt ω fun i r hir hirv hpos ↦ ?_
      have hi_lt := i.isLt; have hr_lt := r.isLt; have hirv' : (ω i).val < (ω r).val := hirv
      rw [pos2Perm2134Sub3Perm_val] at hpos hirv'
      rw [pos2Perm2134Sub3Perm_val (x := r)] at hirv'
      have hi2 : 2 ≤ i.val ∧ i.val ≠ j.val + 2 := by split_ifs at hpos hirv' <;> omega
      let p_idx : ℕ :=
        if i.val = j.val + 3 then (if i.val = m + 3 then 0 else i.val - 2) else i.val - 1
      refine ⟨⟨p_idx, by dsimp [p_idx]; split_ifs <;> omega⟩,
        Fin.lt_def.mpr (by dsimp [p_idx]; split_ifs <;> omega), ?_⟩
      change pos2Sub3Fun m j.val p_idx + 1 = pos2Sub3Fun m j.val i.val
      dsimp [p_idx]; split_ifs <;> (dsimp [pos2Sub3Fun]; split_ifs <;> omega)
    · rw [avoidsPattern_perm321_iff]
      intro a b c hab hbc ⟨hcb, hba⟩
      have hb_ge : m + 1 ≤ (ω b).val := by
        by_contra hlt
        exact lt_asymm hcb (hlo b c hbc (not_le.mp hlt) (lt_trans (Fin.lt_def.mp hcb)
          (not_le.mp hlt)))
      have ha_ge : m + 1 ≤ (ω a).val := le_trans hb_ge (le_of_lt (Fin.lt_def.mp hba))
      have hab' : a.val < b.val := hab; have hbc' : b.val < c.val := hbc
      have hba' : (ω b).val < (ω a).val := hba; have := c.isLt
      rw [pos2Perm2134Sub3Perm_val] at ha_ge hb_ge hba'
      rw [pos2Perm2134Sub3Perm_val (x := a)] at hba'
      split_ifs at ha_ge hb_ge hba' <;> omega
    · rw [avoidsPattern_perm2134_iff]
      intro a b c d hab _ hcd ⟨hba, hac, hcd_v⟩
      have ha_ge : m + 1 ≤ (ω a).val := by
        by_contra hlt
        exact lt_asymm hba (hlo a b hab (not_le.mp hlt) (lt_trans (Fin.lt_def.mp hba)
          (not_le.mp hlt)))
      have hc_eq : (ω c).val = m + 2 := by
        have : (ω a).val < (ω c).val := hac; have : (ω c).val < (ω d).val := hcd_v
        have := (ω d).isLt; omega
      have hcd' : c.val < d.val := hcd; have := d.isLt
      rw [pos2Perm2134Sub3Perm_val] at hc_eq; split_ifs at hc_eq <;> omega

/-- For `3 ≤ n`, `|F_n^{(2)}(321, 2134)| = 2 * n - 4`. -/
theorem prop_2134_2 {n : ℕ} (hn : 3 ≤ n) :
    (fishburnAvoidingPos2 n [perm2134]).card = 2 * n - 4 := by
  by_cases hn3 : n = 3
  · subst hn3; decide
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ n by omega)
    have hpart : Finset.Icc (m + 1) (m + 3) = insert (m + 1) (insert (m + 2) {m + 3}) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    have h2134_sub2 : ∀ j : Fin (m + 2), (pos2Sub2Perm m j).AvoidsPattern perm2134 := fun j ↦ by
      rw [avoidsPattern_perm2134_iff]; intro a b c d hab _ _ ⟨hba, hac, hcd⟩
      have hba' : (pos2Sub2Perm m j b).val < (pos2Sub2Perm m j a).val := hba
      have hac' : (pos2Sub2Perm m j a).val < (pos2Sub2Perm m j c).val := hac
      have hcd' : (pos2Sub2Perm m j c).val < (pos2Sub2Perm m j d).val := hcd
      have hab' : a.val < b.val := hab; have := (pos2Sub2Perm m j d).isLt; have := j.isLt
      rw [pos2Sub2Perm_val, pos2Sub2Perm_val] at hba'
      rw [pos2Sub2Perm_val] at hac'; split_ifs at hba' hac' <;> omega
    have h2134_hl : (headLastPerm (m + 3)).AvoidsPattern perm2134 := by
      rw [avoidsPattern_perm2134_iff]; intro i j k _ hij _ _ ⟨hji, hik, _⟩
      by_cases hi0 : i.val = 0
      · rw [show i = 0 from Fin.ext hi0, headLastPerm_zero] at hik
        have := (headLastPerm (m + 3) k).isLt
        exact absurd (Fin.lt_def.mp hik) (by simp; omega)
      · have hji' : (headLastPerm (m + 3) j).val < (headLastPerm (m + 3) i).val := hji
        rw [val_headLastPerm_of_pos (Nat.pos_of_ne_zero hi0),
          val_headLastPerm_of_pos (by have : i.val < j.val := hij; omega)] at hji'
        have : i.val < j.val := hij; omega
    rw [Finset.card_eq_sum_card_fiberwise
        (f := fun ω : Perm (Fin (m + 4)) ↦ (ω 0).val) (t := Finset.Icc (m + 1) (m + 3))
        (fun ω hω ↦ Finset.mem_coe.mpr (Finset.mem_Icc.mpr
          ⟨head_val_ge_sub_three_of_pos2_perm2134 hω, by dsimp; have := (ω 0).isLt; omega⟩)),
      hpart,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert (by rw [Finset.mem_singleton]; omega),
      Finset.sum_singleton, card_filter_pos2_perm2134_sub3 m,
      card_filter_pos2_head_sub_two h2134_sub2,
      card_filter_pos2_head_last (m := m + 2)
        (fun σ hσ ↦ (List.mem_singleton.mp hσ) ▸ h2134_hl)]
    omega

/-- For `2 ≤ n`, `|F_n(321, 2134)| = n ^ 2 + 4 - 3 * n`. -/
theorem thm_2134_nat {n : ℕ} (hn : 2 ≤ n) :
    (fishburnAvoiding n [PatternPerm.perm321, perm2134]).card = n ^ 2 + 4 - 3 * n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega,
      card_fishburnAvoiding_perm321_eq_add (by omega) [perm2134],
      card_fishburnAvoidingPos1_succ_of_perm_zero_ne_zero (k + 2) [perm2134]
        (fun σ hσ ↦ by rw [List.mem_singleton.mp hσ]; decide),
      ih (by omega), prop_2134_2 (by omega : 3 ≤ (k + 2) + 1)]
    have hsq1 : ((k + 2) + 1) ^ 2 = k ^ 2 + 6 * k + 9 := by ring
    have hsq2 : (k + 2) ^ 2 = k ^ 2 + 4 * k + 4 := by ring
    omega

/-- For `2 ≤ n`, `|F_n(321, 2134)| = n^2 - 3n + 4` in `ℤ`. -/
theorem thm_2134 {n : ℕ} (hn : 2 ≤ n) :
    ((fishburnAvoiding n [PatternPerm.perm321, perm2134]).card : ℤ) =
      (n : ℤ) ^ 2 - 3 * (n : ℤ) + 4 := by
  rw [thm_2134_nat hn, Nat.cast_sub (show 3 * n ≤ n ^ 2 + 4 by nlinarith)]; push_cast; ring

end Subsection2_2

section ConcreteWitnesses

/-- Concrete evaluation witnesses on `Fin 4` and `Fin 5` for Subsections 2.1 and 2.2. -/
theorem sizeFour_single_quad_witnesses :
    (fishburnAvoidingPos2 4 [PatternPerm.perm1243]).card = 5 ∧
      (fishburnAvoiding 4 [PatternPerm.perm321, PatternPerm.perm1243]).card = 8 ∧
      (fishburnAvoiding 5 [PatternPerm.perm321, PatternPerm.perm1243]).card = 14 ∧
      (fishburnAvoidingPos2 4 [perm2134]).card = 4 ∧
      (fishburnAvoiding 4 [PatternPerm.perm321, perm2134]).card = 8 ∧
      (fishburnAvoiding 5 [PatternPerm.perm321, perm2134]).card = 14 := by
  decide

end ConcreteWitnesses

end Papers.arxiv_2302_13767
