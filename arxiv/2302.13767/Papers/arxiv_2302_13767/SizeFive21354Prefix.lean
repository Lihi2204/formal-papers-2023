module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Du, Philip B. Zhang, "Enumerations of
   some pattern-avoiding Fishburn permutations", arXiv:2302.13767,
   https://arxiv.org/abs/2302.13767v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13767.InsertionHelpers

import Mathlib.Data.Finset.Powerset

/-!
# Prefix Decomposition and Collapse Equivalence for `F_n(321, 21354)`

First module for Subsection 4.2 of Yujie Du and Philip B. Zhang, *On enumeration of
pattern-avoiding Fishburn permutations* (`arXiv:2302.13767v3`, staged in
`Fishburn.tex`), defining the prefix and barred-prefix classes of
`F_n(321, 21354)`, enumerating the full-prefix and top slices, proving the prefix-collapse
bijection to `F_{n - i + 2}^{<(k - i + 2) 1 \bar{2}>}`, and providing shared combinatorial helpers
for the `i = 2` case analysis.

## Main declarations

- `Papers.arxiv_2302_13767.fishburn21354Prefix`,
  `Papers.arxiv_2302_13767.fishburn21354NotPrefix`: prefix and barred-prefix classes.
- `Papers.arxiv_2302_13767.card_fishburn21354Prefix_full`,
  `Papers.arxiv_2302_13767.card_fishburn21354Prefix_top`: full-prefix and top-slice
  enumerations.
- `Papers.arxiv_2302_13767.card_fishburn21354NotPrefix_collapse`: inductive prefix-collapse
  reduction `|F_n^{<k 1 ... \bar{i}>}| = |F_{n - (i - 2)}^{<(k - (i - 2)) 1 \bar{2}>}|`.

## Source correspondence

- `Fishburn.tex` (`arXiv:2302.13767v3`), Subsection 4.2:
  prefix classes and reductions in the proof of Theorem  (lines 963–1048).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13767

open Equiv
open Equiv.Perm hiding Disjoint

section PrefixDefinitions

/-- The finset `F_n^{<k 1 2 ... l>}(321, 21354)` of `321`- and `21354`-avoiding Fishburn
permutations of `Fin n` beginning with `(k - 1, 0, 1, ..., l - 1)` when `1 ≤ l`, `l ≤ k - 1`,
and `k ≤ n`. -/
@[expose] def fishburn21354Prefix (n k l : ℕ) : Finset (Perm (Fin n)) :=
  if h : 1 ≤ l ∧ l ≤ k - 1 ∧ k ≤ n then
    (fishburnAvoiding n [PatternPerm.perm321, perm21354]).filter fun ω ↦
      (ω ⟨0, by omega⟩).val = k - 1 ∧
        ∀ j : Fin l, (ω ⟨j.val + 1, by have := j.isLt; omega⟩).val = j.val
  else ∅

/-- Definitional unfolding of `fishburn21354Prefix`. -/
theorem fishburn21354Prefix_def (n k l : ℕ) :
    fishburn21354Prefix n k l =
      if h : 1 ≤ l ∧ l ≤ k - 1 ∧ k ≤ n then
        (fishburnAvoiding n [PatternPerm.perm321, perm21354]).filter fun ω ↦
          (ω ⟨0, by omega⟩).val = k - 1 ∧
            ∀ j : Fin l, (ω ⟨j.val + 1, by have := j.isLt; omega⟩).val = j.val
      else ∅ := rfl

@[simp, grind =] theorem mem_fishburn21354Prefix {n k l : ℕ} {ω : Perm (Fin n)} :
    ω ∈ fishburn21354Prefix n k l ↔
      ∃ h : 1 ≤ l ∧ l ≤ k - 1 ∧ k ≤ n,
        ω ∈ fishburnAvoiding n [PatternPerm.perm321, perm21354] ∧
          (ω ⟨0, by omega⟩).val = k - 1 ∧
          ∀ j : Fin l, (ω ⟨j.val + 1, by have := j.isLt; omega⟩).val = j.val := by
  rw [fishburn21354Prefix_def]
  split_ifs with h
  · rw [Finset.mem_filter]; exact ⟨fun ⟨hm, h0⟩ ↦ ⟨h, hm, h0⟩, fun ⟨_, hm, h0⟩ ↦ ⟨hm, h0⟩⟩
  · exact ⟨fun hm ↦ absurd hm (Finset.notMem_empty _), fun ⟨h', _⟩ ↦ absurd h' h⟩

/-- Simplified membership criterion for `fishburn21354Prefix` under explicit bounds. -/
theorem mem_fishburn21354Prefix_of {n k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k - 1) (hkn : k ≤ n)
    (ω : Perm (Fin n)) :
    ω ∈ fishburn21354Prefix n k l ↔
      ω ∈ fishburnAvoiding n [PatternPerm.perm321, perm21354] ∧
        (ω ⟨0, by omega⟩).val = k - 1 ∧
        ∀ j : Fin l, (ω ⟨j.val + 1, by have := j.isLt; omega⟩).val = j.val := by
  rw [mem_fishburn21354Prefix]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨hl, hlk, hkn⟩, h⟩⟩

/-- The finset `F_n^{<k 1 2 ... \bar{l}>}(321, 21354)` of permutations in
`F_n^{<k 1 2 ... (l - 1)>}(321, 21354)` whose entry at position `l` is not `l - 1`, when
`2 ≤ l`, `l ≤ k - 1`, and `k ≤ n`. -/
@[expose] def fishburn21354NotPrefix (n k l : ℕ) : Finset (Perm (Fin n)) :=
  if h : 2 ≤ l ∧ l ≤ k - 1 ∧ k ≤ n then
    (fishburn21354Prefix n k (l - 1)).filter fun ω ↦ (ω ⟨l, by omega⟩).val ≠ l - 1
  else ∅

/-- Definitional unfolding of `fishburn21354NotPrefix`. -/
theorem fishburn21354NotPrefix_def (n k l : ℕ) :
    fishburn21354NotPrefix n k l =
      if h : 2 ≤ l ∧ l ≤ k - 1 ∧ k ≤ n then
        (fishburn21354Prefix n k (l - 1)).filter fun ω ↦ (ω ⟨l, by omega⟩).val ≠ l - 1
      else ∅ := rfl

@[simp, grind =] theorem mem_fishburn21354NotPrefix {n k l : ℕ} {ω : Perm (Fin n)} :
    ω ∈ fishburn21354NotPrefix n k l ↔
      ∃ h : 2 ≤ l ∧ l ≤ k - 1 ∧ k ≤ n,
        ω ∈ fishburn21354Prefix n k (l - 1) ∧ (ω ⟨l, by omega⟩).val ≠ l - 1 := by
  rw [fishburn21354NotPrefix_def]
  split_ifs with h
  · rw [Finset.mem_filter]; exact ⟨fun ⟨hm, h0⟩ ↦ ⟨h, hm, h0⟩, fun ⟨_, hm, h0⟩ ↦ ⟨hm, h0⟩⟩
  · exact ⟨fun hm ↦ absurd hm (Finset.notMem_empty _), fun ⟨h', _⟩ ↦ absurd h' h⟩

/-- Simplified membership criterion for `fishburn21354NotPrefix` under explicit bounds. -/
theorem mem_fishburn21354NotPrefix_of {n k l : ℕ} (hl : 2 ≤ l) (hlk : l ≤ k - 1) (hkn : k ≤ n)
    (ω : Perm (Fin n)) :
    ω ∈ fishburn21354NotPrefix n k l ↔
      ω ∈ fishburn21354Prefix n k (l - 1) ∧ (ω ⟨l, by omega⟩).val ≠ l - 1 := by
  rw [mem_fishburn21354NotPrefix]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨hl, hlk, hkn⟩, h⟩⟩

end PrefixDefinitions

section DirectSumAndFullPrefix

/-- `castPerm` preserves and reflects the Fishburn property. -/
theorem isFishburn_castPerm_21354_iff {a b : ℕ} (h : a = b) (σ : Perm (Fin a)) :
    (castPerm h σ).IsFishburn ↔ σ.IsFishburn := by subst h; rw [castPerm_refl]

private lemma isFishburn_of_pred_pos_lt_local {n : ℕ} (ω : Perm (Fin n))
    (hpred : ∀ i k : Fin n, k.val = i.val + 1 → ω i < ω k → 0 < (ω i).val →
      ∃ p : Fin n, p < k ∧ (ω p).val + 1 = (ω i).val) : ω.IsFishburn := by
  rw [isFishburn_iff_forall]; intro i k j hik hkj _ hikv hval
  obtain ⟨p, hpk, hpv⟩ := hpred i k hik hikv (by omega)
  exact (hpk.trans hkj).ne (ω.injective (Fin.ext (by omega)))

/-- If `ω a` has value `v` and `x.val ≠ a.val`, then `(ω x).val ≠ v`. -/
theorem val_ne_of_apply_eq_21354 {n : ℕ} {ω : Perm (Fin n)} {a : Fin n} {v : ℕ}
    (ha : (ω a).val = v) {x : Fin n} (hx : x.val ≠ a.val) : (ω x).val ≠ v :=
  fun h ↦ hx (congrArg Fin.val (ω.injective (Fin.ext (h.trans ha.symm))))

/-- If `ω a` has value `v` and `y.val ≠ v`, then `(ω.symm y).val ≠ a.val`. -/
theorem symm_val_ne_of_apply_eq_21354 {n : ℕ} {ω : Perm (Fin n)} {a : Fin n} {v : ℕ}
    (ha : (ω a).val = v) {y : Fin n} (hy : y.val ≠ v) : (ω.symm y).val ≠ a.val :=
  fun h ↦ hy (by
    have hs : y = ω a := (Equiv.symm_apply_eq ω).mp (Fin.ext h)
    rw [hs, ha])

/-- Every strictly monotone function `Fin L → Fin L` is the identity. -/
theorem strictMono_fin_eq_id_21354 {L : ℕ} (φ : Fin L → Fin L) (hφ : StrictMono φ)
    (u : Fin L) : (φ u).val = u.val := by
  have hge : ∀ k : ℕ, (hk : k < L) → k ≤ (φ ⟨k, hk⟩).val := fun k ↦ by
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk; have ih' := ih (by omega)
      have hlt : (φ ⟨k, by omega⟩).val < (φ ⟨k + 1, hk⟩).val :=
        hφ (Fin.lt_def.mpr (by dsimp only; omega))
      omega
  have hle : ∀ d (u : Fin L), L - 1 - u.val = d → (φ u).val ≤ u.val := fun d ↦ by
    induction d with
    | zero => intro u _; have := (φ u).isLt; omega
    | succ d ih =>
      intro u hu; have hu1 : u.val + 1 < L := by omega
      have ih' := ih ⟨u.val + 1, hu1⟩ (by dsimp only; omega)
      have hlt : (φ u).val < (φ ⟨u.val + 1, hu1⟩).val :=
        hφ (Fin.lt_def.mpr (by dsimp only; omega))
      dsimp only at ih'; omega
  exact le_antisymm (hle (L - 1 - u.val) u rfl) (by simpa using hge u.val u.isLt)

/-- In a `321`-avoiding permutation whose head entry is `k₀`, positions of values `< k₀` are
strictly increasing. -/
theorem strictMono_below_head_21354 {n k₀ : ℕ} (hk₀ : k₀ < n) {ω : Perm (Fin n)}
    (h321 : ω.AvoidsPattern PatternPerm.perm321) (h0 : (ω ⟨0, by omega⟩).val = k₀) :
    StrictMono (fun v : Fin k₀ ↦ (ω.symm ⟨v.val, lt_trans v.isLt hk₀⟩).val) := by
  intro u v huv
  let pu := ω.symm ⟨u.val, lt_trans u.isLt hk₀⟩
  let pv := ω.symm ⟨v.val, lt_trans v.isLt hk₀⟩
  have hpu : (ω pu).val = u.val := congrArg Fin.val (ω.apply_symm_apply _)
  have hpv : (ω pv).val = v.val := congrArg Fin.val (ω.apply_symm_apply _)
  rcases lt_or_gt_of_ne (show pu ≠ pv from fun h ↦ huv.ne (Fin.ext (by
      have := congrArg (fun z ↦ (ω z).val) h; rw [hpu, hpv] at this; exact this))) with hlt | hgt
  · exact Fin.lt_def.mp hlt
  · have hpv_pos : (⟨0, by omega⟩ : Fin n) < pv := Fin.lt_def.mpr <| Nat.pos_of_ne_zero fun hz ↦ by
      rw [(Fin.ext hz : pv = ⟨0, by omega⟩), h0] at hpv; have := v.isLt; omega
    exact absurd ⟨Fin.lt_def.mpr (by rw [hpu, hpv]; exact huv),
        Fin.lt_def.mpr (by rw [hpv, h0]; exact v.isLt)⟩
      ((avoidsPattern_perm321_iff ω).mp h321 ⟨0, by omega⟩ pv pu hpv_pos hgt)

private lemma perm21354_eq_directSum_213_21 :
    perm21354 = PatternPerm.perm213.directSum PatternPerm.perm21 := by decide

private lemma perm213_le_perm21354 : PatternPerm.perm213 ≤ perm21354 := by decide

private lemma eq_of_perm21354_eq_directSum {π₁ π₂ : PatternPerm}
    (h : perm21354 = π₁.directSum π₂) :
    (π₁ = PatternPerm.perm21 ∧ π₂ = PatternPerm.perm132) ∨
      (π₁ = PatternPerm.perm213 ∧ π₂ = PatternPerm.perm21) := by
  have h1 := π₁.size_pos; have h2 := π₂.size_pos
  have hsz : 5 = π₁.size + π₂.size := by
    simpa only [size_perm21354, PatternPerm.size_directSum] using congrArg PatternPerm.size h
  have hlt_val : ∀ j : ℕ, (hj : j < π₁.size) →
      (π₁.perm ⟨j, hj⟩).val = (perm21354.perm ⟨j, by rw [size_perm21354]; omega⟩).val := by
    intro j hj
    have hv := (PatternPerm.ext_iff.mp h).2 ⟨j, by rw [size_perm21354]; omega⟩
    rw [PatternPerm.val_perm_directSum,
      dite_eq_left_of_eq_true (eq_true (by simp only [Fin.val_cast]; omega))] at hv
    exact (congrArg (fun x : Fin π₁.size ↦ (π₁.perm x).val) (Fin.ext rfl)).trans hv.symm
  have eq_of_vals : ∀ {σ : PatternPerm} (hs : π₁.size = σ.size),
      (∀ j (hj : j < σ.size), (π₁.perm ⟨j, by omega⟩).val = (σ.perm ⟨j, hj⟩).val) → π₁ = σ :=
    fun {σ} hs hv ↦ PatternPerm.eq_of_size_eq hs fun i ↦ by
      have hi := i.isLt
      exact (hv i.val (by omega)).trans (congrArg (fun x ↦ (σ.perm x).val) (Fin.ext rfl))
  rcases Nat.lt_trichotomy π₁.size 2 with hr1 | hr2 | hr3
  · have h0 := hlt_val 0 h1; have := (π₁.perm ⟨0, h1⟩).isLt
    have hp0 : (perm21354.perm ⟨0, by decide⟩).val = 1 := by decide
    omega
  · left
    have h21 : (perm21354.perm ⟨0, by decide⟩).val = (PatternPerm.perm21.perm ⟨0, by decide⟩).val ∧
        (perm21354.perm ⟨1, by decide⟩).val = (PatternPerm.perm21.perm ⟨1, by decide⟩).val := by
      decide
    have hp1' : π₁ = PatternPerm.perm21 := eq_of_vals hr2 fun j hj ↦ by
      have hjs : j < 2 := hj
      rw [hlt_val j (by omega)]
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact h21.1
      · exact h21.2
    subst hp1'
    exact ⟨rfl, (directSum_cancel_left (perm21354_eq_directSum.symm.trans h)).symm⟩
  · rcases eq_or_lt_of_le (by omega : π₁.size ≤ 4) with hr4 | hr3'
    · have h3 := hlt_val 3 (by omega); have := (π₁.perm ⟨3, by omega⟩).isLt
      have hp3 : (perm21354.perm ⟨3, by decide⟩).val = 4 := by decide
      omega
    · right
      have hr3p : π₁.size = PatternPerm.perm213.size := by change π₁.size = 3; omega
      have h213 : (perm21354.perm ⟨0, by decide⟩).val =
            (PatternPerm.perm213.perm ⟨0, by decide⟩).val ∧
          (perm21354.perm ⟨1, by decide⟩).val =
            (PatternPerm.perm213.perm ⟨1, by decide⟩).val ∧
          (perm21354.perm ⟨2, by decide⟩).val =
            (PatternPerm.perm213.perm ⟨2, by decide⟩).val := by decide
      have hp1' : π₁ = PatternPerm.perm213 := eq_of_vals hr3p fun j hj ↦ by
        have hjs : j < 3 := hj
        rw [hlt_val j (by omega)]
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · exact h213.1
        · exact h213.2.1
        · exact h213.2.2
      subst hp1'
      exact ⟨rfl, (directSum_cancel_left (perm21354_eq_directSum_213_21.symm.trans h)).symm⟩

private lemma headLastPerm_containsPattern_perm21 {r : ℕ} (hr : 1 ≤ r) :
    (headLastPerm r).ContainsPattern PatternPerm.perm21 := by
  rw [containsPattern_iff_exists_orderEmbedding]
  have h0 : (headLastPerm r ⟨0, by omega⟩).val = r := by
    rw [show (⟨0, by omega⟩ : Fin (r + 1)) = 0 from rfl, headLastPerm_zero, Fin.val_last]
  have h1 : (headLastPerm r ⟨1, by omega⟩).val = 0 := val_headLastPerm_of_pos Nat.one_pos
  have hp0 : (PatternPerm.perm21.perm ⟨0, by decide⟩).val = 1 := by decide
  have hp1 : (PatternPerm.perm21.perm ⟨1, by decide⟩).val = 0 := by decide
  let f : Fin PatternPerm.perm21.size ↪o Fin (r + 1) :=
    OrderEmbedding.ofStrictMono
      (fun t ↦ ⟨t.val, by have := Nat.lt_of_lt_of_eq t.isLt PatternPerm.size_perm21; omega⟩)
      (fun _ _ hab ↦ hab)
  have hfx : ∀ x : Fin PatternPerm.perm21.size, (f x).val = x.val := fun _ ↦ rfl
  refine ⟨f, (isOrderIsomorphic_def _ _).mpr fun a b ↦ ?_⟩
  have hval : ∀ x : Fin PatternPerm.perm21.size,
      (headLastPerm r (f x)).val = (if x.val = 0 then r else 0) ∧
      (PatternPerm.perm21.perm x).val = (if x.val = 0 then 1 else 0) := fun x ↦ by
    have hx := Nat.lt_of_lt_of_eq x.isLt PatternPerm.size_perm21
    rcases (by omega : x.val = 0 ∨ x.val = 1) with hx0 | hx1
    · refine ⟨?_, ?_⟩
      · rw [ite_eq_left hx0, show f x = ⟨0, by omega⟩ from Fin.ext ((hfx x).trans hx0), h0]
      · rw [ite_eq_left hx0, show x = ⟨0, by decide⟩ from Fin.ext hx0, hp0]
    · refine ⟨?_, ?_⟩
      · rw [ite_eq_right (by omega),
          show f x = ⟨1, by omega⟩ from Fin.ext ((hfx x).trans hx1), h1]
      · rw [ite_eq_right (by omega), show x = ⟨1, by decide⟩ from Fin.ext hx1, hp1]
  have ha := hval a; have hb := hval b
  rw [Fin.lt_def, Fin.lt_def, ha.1, hb.1, ha.2, hb.2]
  split_ifs <;> constructor <;> intro <;> omega

private lemma avoidsPattern_directSum_headLastPerm_perm21354_iff {r b : ℕ} (hr : 1 ≤ r)
    (τ : Perm (Fin b)) :
    (directSum (headLastPerm r) τ).AvoidsPattern perm21354 ↔
      τ.AvoidsPattern PatternPerm.perm132 := by
  rw [avoidsPattern_iff, avoidsPattern_iff, containsPattern_directSum_iff]
  refine ⟨fun h hc ↦ h (Or.inr (Or.inr ⟨PatternPerm.perm21, PatternPerm.perm132,
    perm21354_eq_directSum, headLastPerm_containsPattern_perm21 hr, hc⟩)), ?_⟩
  rintro h (hc | hc | ⟨π₁, π₂, heq, hc1, hc2⟩)
  · exact (avoidsPattern_iff _ _).mp
      ((headLastPerm_avoidsPattern_perm213 r).mono_right perm213_le_perm21354) hc
  · exact h (hc.of_le perm132_le_perm21354)
  · rcases eq_of_perm21354_eq_directSum heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact h hc2
    · exact (avoidsPattern_iff _ _).mp (headLastPerm_avoidsPattern_perm213 r) hc1

private lemma mem_fishburnAvoiding_castPerm_headLastPerm_21354_iff {r b n : ℕ} (hr : 1 ≤ r)
    (h : (r + 1) + b = n) (τ : Perm (Fin b)) :
    castPerm h (directSum (headLastPerm r) τ) ∈
        fishburnAvoiding n [PatternPerm.perm321, perm21354] ↔
      τ ∈ fishburnAvoiding b [PatternPerm.perm321, PatternPerm.perm132] := by
  rw [mem_fishburnAvoiding_pair, mem_fishburnAvoiding_pair, isFishburn_castPerm_21354_iff,
    isFishburn_directSum_iff, avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff,
    avoidsPattern_directSum_perm321_iff, avoidsPattern_directSum_headLastPerm_perm21354_iff hr]
  exact ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨headLastPerm_isFishburn r, h1⟩,
      ⟨headLastPerm_avoidsPattern_perm321 r, h2⟩, h3⟩⟩

private lemma exists_directSum_headLastPerm_of_prefix {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {ω : Perm (Fin n)} (hpre : ω ∈ fishburn21354Prefix n k (k - 1)) :
    ∃ τ : Perm (Fin (n - k)),
      τ ∈ fishburnAvoiding (n - k) [PatternPerm.perm321, PatternPerm.perm132] ∧
        ω = castPerm (by omega : ((k - 1) + 1) + (n - k) = n)
          (directSum (headLastPerm (k - 1)) τ) := by
  rcases (mem_fishburn21354Prefix_of (by omega) le_rfl hkn ω).mp hpre with ⟨hmem, h0, hj⟩
  have hk_eq : ((k - 1) + 1) + (n - k) = n := by omega
  have hlt_k : ∀ v : Fin k, (ω.symm ⟨v.val, by have := v.isLt; omega⟩).val < k := fun v ↦ by
    by_cases hv : v.val = k - 1
    · rw [(Equiv.symm_apply_eq ω).mpr (Fin.ext (h0.trans hv.symm)).symm]; dsimp only; omega
    · rw [(Equiv.symm_apply_eq ω).mpr (Fin.ext (hj ⟨v.val, by have := v.isLt; omega⟩)).symm]
      dsimp only; have := v.isLt; omega
  have hge_k : ∀ j : Fin (n - k), k ≤ (ω ⟨k + j.val, by have := j.isLt; omega⟩).val :=
    fun j ↦ by
      by_contra hlt
      have hv := hlt_k ⟨(ω ⟨k + j.val, by have := j.isLt; omega⟩).val, not_le.mp hlt⟩
      have heq : (⟨(ω ⟨k + j.val, by have := j.isLt; omega⟩).val,
          by have := j.isLt; omega⟩ : Fin n) = ω ⟨k + j.val, by have := j.isLt; omega⟩ := rfl
      rw [heq, Equiv.symm_apply_apply] at hv; dsimp only at hv; omega
  have hsym_ge : ∀ u : Fin (n - k),
      k ≤ (ω.symm ⟨k + u.val, by have := u.isLt; omega⟩).val := fun u ↦ by
    by_contra hlt; let p := ω.symm ⟨k + u.val, by have := u.isLt; omega⟩
    have hp_val : (ω p).val = k + u.val := congrArg Fin.val (ω.apply_symm_apply _)
    by_cases hp0 : p.val = 0
    · rw [show p = ⟨0, by omega⟩ from Fin.ext hp0, h0] at hp_val; omega
    · have hj' := hj ⟨p.val - 1, by omega⟩
      rw [show (⟨(p.val - 1) + 1, by omega⟩ : Fin n) = p from Fin.ext (by dsimp only; omega)] at hj'
      omega
  let τ : Perm (Fin (n - k)) :=
    { toFun := fun j ↦ ⟨(ω ⟨k + j.val, by have := j.isLt; omega⟩).val - k,
        by have := hge_k j; have := (ω ⟨k + j.val, by have := j.isLt; omega⟩).isLt; omega⟩
      invFun := fun u ↦ ⟨(ω.symm ⟨k + u.val, by have := u.isLt; omega⟩).val - k,
        by have := hsym_ge u
           have := (ω.symm ⟨k + u.val, by have := u.isLt; omega⟩).isLt; omega⟩
      left_inv := fun j ↦ Fin.ext <| by
        have hg := hge_k j
        have hidx : (⟨k + ((ω ⟨k + j.val, by have := j.isLt; omega⟩).val - k),
            by have := j.isLt; omega⟩ : Fin n) = ω ⟨k + j.val, by have := j.isLt; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        dsimp only; rw [hidx, Equiv.symm_apply_apply]; dsimp only; omega
      right_inv := fun u ↦ Fin.ext <| by
        have hg := hsym_ge u
        have hidx : (⟨k + ((ω.symm ⟨k + u.val, by have := u.isLt; omega⟩).val - k),
            by have := u.isLt; omega⟩ : Fin n) = ω.symm ⟨k + u.val, by have := u.isLt; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        dsimp only; rw [hidx, Equiv.apply_symm_apply]; dsimp only; omega }
  have hω_eq : ω = castPerm hk_eq (directSum (headLastPerm (k - 1)) τ) := by
    ext x; rw [castPerm_apply, Fin.val_cast, val_directSum]; dsimp only [Fin.val_cast]
    split_ifs with hx
    · by_cases hx0 : x.val = 0
      · rw [show (⟨x.val, hx⟩ : Fin ((k - 1) + 1)) = 0 from Fin.ext hx0, headLastPerm_zero,
          Fin.val_last, show x = ⟨0, by omega⟩ from Fin.ext hx0, h0]
      · rw [val_headLastPerm_of_pos (Nat.pos_of_ne_zero hx0)]
        have hj' := hj ⟨x.val - 1, by omega⟩
        rw [show (⟨(x.val - 1) + 1, by omega⟩ : Fin n) = x from
          Fin.ext (by dsimp only; omega)] at hj'
        exact hj'
    · have hidx : (⟨k + (x.val - ((k - 1) + 1)), by have := x.isLt; omega⟩ : Fin n) = x :=
        Fin.ext (by dsimp only; omega)
      have hx_ge := hge_k ⟨x.val - ((k - 1) + 1), by have := x.isLt; omega⟩
      have hτx : (τ ⟨x.val - ((k - 1) + 1), by have := x.isLt; omega⟩).val = (ω x).val - k := by
        change (ω ⟨k + (x.val - ((k - 1) + 1)), by have := x.isLt; omega⟩).val - k = (ω x).val - k
        rw [hidx]
      rw [hidx] at hx_ge; rw [hτx]; omega
  exact ⟨τ, (mem_fishburnAvoiding_castPerm_headLastPerm_21354_iff (by omega) hk_eq τ).mp
    (hω_eq ▸ hmem), hω_eq⟩

/-- For `2 ≤ k ≤ n - 1`, `|F_n^{<k 1 2 ... (k - 1)>}(321, 21354)| = n - k`. -/
theorem card_fishburn21354Prefix_full {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 1) :
    (fishburn21354Prefix n k (k - 1)).card = n - k := by
  have hk_eq : ((k - 1) + 1) + (n - k) = n := by omega
  have himg : fishburn21354Prefix n k (k - 1) =
      (fishburnAvoiding (n - k) [PatternPerm.perm321, PatternPerm.perm132]).image
        (fun τ ↦ castPerm hk_eq (directSum (headLastPerm (k - 1)) τ)) := by
    ext ω; rw [Finset.mem_image, mem_fishburn21354Prefix_of (by omega) le_rfl (by omega)]
    refine ⟨fun hpre ↦ ?_, ?_⟩
    · rcases exists_directSum_headLastPerm_of_prefix hk2 (by omega)
        ((mem_fishburn21354Prefix_of (by omega) le_rfl (by omega) ω).mpr hpre) with ⟨τ, hτ, hω_eq⟩
      exact ⟨τ, hτ, hω_eq.symm⟩
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨(mem_fishburnAvoiding_castPerm_headLastPerm_21354_iff (by omega) hk_eq τ).mpr hτ,
        head_castPerm_directSum_headLastPerm (by omega) hk_eq τ, fun j ↦ ?_⟩
      rw [castPerm_apply, Fin.val_cast, val_directSum]; dsimp only [Fin.val_cast]
      rw [dite_eq_left_of_eq_true (eq_true (by have := j.isLt; omega : j.val + 1 < (k - 1) + 1)),
        val_headLastPerm_of_pos Nat.succ_pos']; rfl
  rw [himg, Finset.card_image_of_injective _
    (fun _ _ heq ↦ (directSum_inj.mp (castPerm_injective hk_eq heq)).2),
    lem_321_132 (by omega : 1 ≤ n - k)]

/-- For `2 ≤ n`, the top slice `F_n^{<n 1>}(321, 21354)` has cardinality `1`. -/
theorem card_fishburn21354Prefix_top {n : ℕ} (hn : 2 ≤ n) :
    (fishburn21354Prefix n n 1).card = 1 := by
  have hcast : (n - 1) + 1 = n := by omega
  have heq : fishburn21354Prefix n n 1 = {castPerm hcast (headLastPerm (n - 1))} := by
    ext ω; rw [Finset.mem_singleton, mem_fishburn21354Prefix_of le_rfl (by omega) le_rfl]
    refine ⟨fun ⟨hmem, h0, _⟩ ↦ ?_, ?_⟩
    · rcases mem_fishburnAvoiding_pair.mp hmem with ⟨_, h321, _⟩
      have hlt_n1 : ∀ x : Fin n, 1 ≤ x.val → (ω x).val < n - 1 := fun x hx ↦ by
        have := val_ne_of_apply_eq_21354 h0 (show x.val ≠ 0 by omega); have := (ω x).isLt; omega
      have hsm : ∀ a b : Fin n, 1 ≤ a.val → a < b → ω a < ω b := fun a b ha hab ↦ by
        rcases lt_or_gt_of_ne (fun h ↦ hab.ne (ω.injective h)) with hlt | hgt
        · exact hlt
        · exact absurd ⟨hgt, Fin.lt_def.mpr (by rw [h0]; exact hlt_n1 a ha)⟩
            ((avoidsPattern_perm321_iff ω).mp h321 ⟨0, by omega⟩ a b
              (Fin.lt_def.mpr (by dsimp only; omega)) hab)
      let φ : Fin (n - 1) → Fin (n - 1) := fun i ↦
        ⟨(ω ⟨i.val + 1, by have := i.isLt; omega⟩).val,
          hlt_n1 ⟨i.val + 1, by have := i.isLt; omega⟩ (by dsimp only; omega)⟩
      have hφ : StrictMono φ := fun _ _ hab ↦
        hsm _ _ (by dsimp only; omega) (Fin.lt_def.mpr (by dsimp only; omega))
      ext x; rw [castPerm_apply, Fin.val_cast]
      by_cases hx0 : x.val = 0
      · rw [show x.cast hcast.symm = 0 from Fin.ext hx0, headLastPerm_zero, Fin.val_last,
          show x = ⟨0, by omega⟩ from Fin.ext hx0, h0]
      · rw [val_headLastPerm_of_pos (Nat.pos_of_ne_zero hx0)]
        have hfix := strictMono_fin_eq_id_21354 φ hφ ⟨x.val - 1, by have := x.isLt; omega⟩
        dsimp only [φ] at hfix
        rw [show (⟨(x.val - 1) + 1, by have := x.isLt; omega⟩ : Fin n) = x from
          Fin.ext (by dsimp only; omega)] at hfix
        exact hfix
    · rintro rfl
      rw [mem_fishburnAvoiding_pair]
      refine ⟨⟨(isFishburn_castPerm_21354_iff hcast _).mpr (headLastPerm_isFishburn (n - 1)),
        (avoidsPattern_castPerm_iff hcast _ _).mpr (headLastPerm_avoidsPattern_perm321 (n - 1)),
        (avoidsPattern_castPerm_iff hcast _ _).mpr
          ((headLastPerm_avoidsPattern_perm213 (n - 1)).mono_right perm213_le_perm21354)⟩,
        ?_, fun j ↦ by fin_cases j; rw [castPerm_apply, Fin.val_cast,
          val_headLastPerm_of_pos Nat.one_pos]; rfl⟩
      change (headLastPerm (n - 1) ⟨0, by omega⟩).val = n - 1
      rw [show (⟨0, by omega⟩ : Fin (n - 1 + 1)) = 0 from rfl, headLastPerm_zero, Fin.val_last]
  rw [heq, Finset.card_singleton]

end DirectSumAndFullPrefix

section PrefixCollapseEquiv

private lemma val_succAbove_local {m : ℕ} (j : Fin (m + 1)) (x : Fin m) :
    (j.succAbove x).val = if x.val < j.val then x.val else x.val + 1 := by
  by_cases h : x.castSucc < j
  · have h' : x.val < j.val := h
    rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc,
      ite_eq_left_iff.mpr fun hc ↦ absurd h' hc]
  · have h' : ¬ x.val < j.val := by have : j.val ≤ x.val := not_lt.mp h; omega
    rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h), Fin.val_succ,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc h']

private lemma deleteAt_mem_notPrefix {m k i : ℕ} (hi : 3 ≤ i) (hik : i ≤ k - 1)
    (hkm : k ≤ m + 1) {ω : Perm (Fin (m + 1))} (hω : ω ∈ fishburn21354NotPrefix (m + 1) k i) :
    deleteAt ω ⟨2, by omega⟩ ∈ fishburn21354NotPrefix m (k - 1) (i - 1) := by
  have hm3 : 3 ≤ m := by omega
  let j₂ : Fin (m + 1) := ⟨2, by omega⟩; let v₁ : Fin (m + 1) := ⟨1, by omega⟩
  let τ := deleteAt ω j₂
  rcases (mem_fishburn21354NotPrefix_of (by omega) hik hkm ω).mp hω with ⟨hp, hne⟩
  rcases (mem_fishburn21354Prefix_of (by omega) (by omega) hkm ω).mp hp with ⟨hmem, h0, hj⟩
  rcases mem_fishburnAvoiding_pair.mp hmem with ⟨hfb, h321, h21354⟩
  have hω2 : ω j₂ = v₁ := Fin.ext (hj ⟨1, by omega⟩)
  have hsucc : ∀ x : Fin m, v₁.succAbove (τ x) = ω (j₂.succAbove x) := fun x ↦ by
    simpa [τ, hω2] using succAbove_deleteAt ω j₂ x
  have hsucc_val : ∀ x : Fin m, (v₁.succAbove (τ x)).val = (ω (j₂.succAbove x)).val :=
    fun x ↦ congrArg Fin.val (hsucc x)
  have hval_succ : ∀ x : Fin m, (v₁.succAbove (τ x)).val =
      if (τ x).val < 1 then (τ x).val else (τ x).val + 1 := fun x ↦ val_succAbove_local v₁ (τ x)
  have hj0 : j₂.succAbove ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    Fin.ext (by rw [val_succAbove_local]; rfl)
  have hj1 : j₂.succAbove ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
    Fin.ext (by rw [val_succAbove_local]; rfl)
  have hτ0 : (τ ⟨0, by omega⟩).val = k - 2 := by
    have h := hsucc_val ⟨0, by omega⟩; rw [hj0, h0, hval_succ] at h; split_ifs at h <;> omega
  have hτ1 : (τ ⟨1, by omega⟩).val = 0 := by
    have h := hsucc_val ⟨1, by omega⟩; rw [hj1, hj ⟨0, by omega⟩, hval_succ] at h
    split_ifs at h; omega
  have hfb' : τ.IsFishburn := by
    rw [isFishburn_iff_forall]; intro a b c hab hbc hca habv hsc
    have ha0 : a.val ≠ 0 := fun ha ↦ by
      have hb : b = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hb, Fin.lt_def, hτ1] at habv; omega
    have ha1 : a.val ≠ 1 := fun ha ↦ by
      rw [show a = ⟨1, by omega⟩ from Fin.ext ha, hτ1] at hsc; omega
    have hc_ne0 : (τ c).val ≠ 0 := fun hc0 ↦ by
      have hc1 : c = ⟨1, by omega⟩ := τ.injective (Fin.ext (hc0.trans hτ1.symm))
      have : b.val < c.val := hbc; rw [hc1] at this; dsimp only at this; omega
    have hb_succ : (j₂.succAbove b).val = (j₂.succAbove a).val + 1 := by
      rw [val_succAbove_local, val_succAbove_local]; dsimp only [j₂]; split_ifs <;> omega
    have ha_val := hval_succ a; have hc_val := hval_succ c
    rw [hsucc_val] at ha_val hc_val; split_ifs at ha_val hc_val <;> try omega
    have hca' : ω (j₂.succAbove c) < ω (j₂.succAbove a) := by
      simpa only [hsucc] using (Fin.strictMono_succAbove v₁).lt_iff_lt.mpr hca
    have hab' : ω (j₂.succAbove a) < ω (j₂.succAbove b) := by
      simpa only [hsucc] using (Fin.strictMono_succAbove v₁).lt_iff_lt.mpr habv
    exact (isFishburn_iff_forall ω).mp hfb (j₂.succAbove a) (j₂.succAbove b) (j₂.succAbove c)
      hb_succ ((Fin.strictMono_succAbove j₂) hbc) hca' hab' (by omega)
  rw [mem_fishburn21354NotPrefix_of (by omega) (by omega) (by omega),
    mem_fishburn21354Prefix_of (by omega) (by omega) (by omega), mem_fishburnAvoiding_pair]
  refine ⟨⟨⟨hfb', avoidsPattern_deleteAt h321 j₂, avoidsPattern_deleteAt h21354 j₂⟩,
    by change (τ ⟨0, by omega⟩).val = k - 1 - 1; omega, fun j ↦ ?_⟩, ?_⟩
  · by_cases hjz : j.val = 0
    · change (τ ⟨j.val + 1, by have := j.isLt; omega⟩).val = j.val
      rw [show (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin m) = ⟨1, by omega⟩ from
        Fin.ext (by dsimp only; omega)]; exact hτ1.trans hjz.symm
    · have h := hsucc_val ⟨j.val + 1, by have := j.isLt; omega⟩
      have hj_eq : j₂.succAbove ⟨j.val + 1, by have := j.isLt; omega⟩ =
          ⟨j.val + 2, by have := j.isLt; omega⟩ :=
        Fin.ext (by rw [val_succAbove_local]; dsimp only [j₂]; split_ifs <;> omega)
      have hj' := hj ⟨j.val + 1, by have := j.isLt; omega⟩
      dsimp only at hj'; rw [hj_eq, hj', hval_succ] at h
      change (τ ⟨j.val + 1, by have := j.isLt; omega⟩).val = j.val
      split_ifs at h <;> omega
  · have h := hsucc_val ⟨i - 1, by omega⟩
    have hi_eq : j₂.succAbove ⟨i - 1, by omega⟩ = ⟨i, by omega⟩ :=
      Fin.ext (by rw [val_succAbove_local]; dsimp only [j₂]; split_ifs <;> omega)
    rw [hi_eq, hval_succ] at h; change (τ ⟨i - 1, by omega⟩).val ≠ i - 1 - 1
    split_ifs at h with hz
    · have hωi0 : (ω ⟨i, by omega⟩).val = 0 := by omega
      have hω10 : (ω ⟨1, by omega⟩).val = 0 := hj ⟨0, by omega⟩
      have heq := congrArg Fin.val (ω.injective (Fin.ext (hωi0.trans hω10.symm)))
      dsimp only at heq; omega
    · omega

private lemma insertAt_mem_notPrefix {m k i : ℕ} (hi : 3 ≤ i) (hik : i ≤ k - 1)
    (hkm : k ≤ m + 1) {ω' : Perm (Fin m)}
    (hω' : ω' ∈ fishburn21354NotPrefix m (k - 1) (i - 1)) :
    insertAt ω' ⟨2, by omega⟩ ⟨1, by omega⟩ ∈ fishburn21354NotPrefix (m + 1) k i := by
  have hm3 : 3 ≤ m := by omega
  let j₂ : Fin (m + 1) := ⟨2, by omega⟩; let v₁ : Fin (m + 1) := ⟨1, by omega⟩
  let ω := insertAt ω' j₂ v₁
  rcases (mem_fishburn21354NotPrefix_of (by omega) (by omega) (by omega) ω').mp hω' with
    ⟨hp', hne'⟩
  rcases (mem_fishburn21354Prefix_of (by omega) (by omega) (by omega) ω').mp hp' with
    ⟨hmem', h0', hj'⟩
  rcases mem_fishburnAvoiding_pair.mp hmem' with ⟨hfb', h321', h21354'⟩
  have hω_succ : ∀ x : Fin m, ω (j₂.succAbove x) = v₁.succAbove (ω' x) :=
    fun x ↦ insertAt_apply_succAbove ω' j₂ v₁ x
  have hω_at : ∀ x : Fin m, (ω (j₂.succAbove x)).val =
      if (ω' x).val < 1 then (ω' x).val else (ω' x).val + 1 := fun x ↦ by
    rw [hω_succ, val_succAbove_local]
  have hlt_iff : ∀ x y : Fin m, ω (j₂.succAbove x) < ω (j₂.succAbove y) ↔ ω' x < ω' y :=
    fun x y ↦ by rw [hω_succ, hω_succ, (Fin.strictMono_succAbove v₁).lt_iff_lt]
  have hj0 : j₂.succAbove ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    Fin.ext (by rw [val_succAbove_local]; rfl)
  have hj1 : j₂.succAbove ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
    Fin.ext (by rw [val_succAbove_local]; rfl)
  have hω0 : (ω ⟨0, by omega⟩).val = k - 1 := by
    have h := hω_at ⟨0, by omega⟩; rw [hj0, h0'] at h; split_ifs at h <;> omega
  have hω1 : (ω ⟨1, by omega⟩).val = 0 := by
    have h := hω_at ⟨1, by omega⟩; rw [hj1, hj' ⟨0, by omega⟩] at h; exact h
  have hω2 : (ω j₂).val = 1 := by dsimp only [ω]; rw [insertAt_apply_self]
  have h1_lt : ∀ x : Fin (m + 1), (ω x).val < 1 → x = ⟨1, by omega⟩ := fun x hx ↦
    ω.injective (Fin.ext (by rw [hω1]; omega))
  have hfb : ω.IsFishburn := isFishburn_of_pred_pos_lt_local ω fun p q hpq hpqv hp_pos ↦ by
    by_cases hp0 : p.val = 0
    · rw [show p = ⟨0, by omega⟩ from Fin.ext hp0,
        show q = ⟨1, by omega⟩ from Fin.ext (by dsimp only; omega), Fin.lt_def, hω0, hω1] at hpqv
      omega
    · by_cases hp1 : p.val = 1
      · rw [show p = ⟨1, by omega⟩ from Fin.ext hp1, hω1] at hp_pos; omega
      · by_cases hp2 : p.val = 2
        · refine ⟨⟨1, by omega⟩, Fin.lt_def.mpr (by dsimp only; omega), ?_⟩
          rw [hω1, show p = j₂ from Fin.ext hp2, hω2]
        · let p' : Fin m := ⟨p.val - 1, by have := p.isLt; omega⟩
          let q' : Fin m := ⟨q.val - 1, by have := q.isLt; omega⟩
          have hp_eq : j₂.succAbove p' = p := Fin.ext (by
            rw [val_succAbove_local]; dsimp only [j₂, p']; split_ifs <;> omega)
          have hq_eq : j₂.succAbove q' = q := Fin.ext (by
            rw [val_succAbove_local]; dsimp only [j₂, q']; split_ifs <;> omega)
          have hne0 : (ω' p').val ≠ 0 := fun h ↦ by
            have h1 := hω_at p'; rw [hp_eq, h] at h1; split_ifs at h1 <;> omega
          by_cases hwp : (ω' p').val = 1
          · refine ⟨j₂, Fin.lt_def.mpr (by dsimp only [j₂]; omega), ?_⟩
            have h1 := hω_at p'; rw [hp_eq, hwp] at h1; rw [hω2]; split_ifs at h1 <;> omega
          · have hp_w : (ω p).val = (ω' p').val + 1 := by
              have := hω_at p'; rw [hp_eq] at this; split_ifs at this <;> omega
            have hpqv' : ω' p' < ω' q' := (hlt_iff p' q').mp (by rw [hp_eq, hq_eq]; exact hpqv)
            let y' := ω'.symm ⟨(ω' p').val - 1, by have := (ω' p').isLt; omega⟩
            have hyv : (ω' y').val = (ω' p').val - 1 := congrArg Fin.val (ω'.apply_symm_apply _)
            have hy_lt : y' < q' := by
              by_contra hnot
              rcases eq_or_lt_of_le (not_lt.mp hnot) with hqy | hqy
              · rw [← hqy] at hyv; exact hpqv'.not_gt (Fin.lt_def.mpr (by omega))
              · exact (isFishburn_iff_forall ω').mp hfb' p' q' y'
                  (by dsimp only [p', q']; omega) hqy (Fin.lt_def.mpr (by omega)) hpqv' (by omega)
            refine ⟨j₂.succAbove y', (hq_eq ▸ (Fin.strictMono_succAbove j₂) hy_lt), ?_⟩
            have hwy := hω_at y'; split_ifs at hwy <;> omega
  have h321 : ω.AvoidsPattern PatternPerm.perm321 := (avoidsPattern_perm321_iff ω).mpr
    fun a b c hab hbc ⟨hcb, hba⟩ ↦ by
      have hc_ne : c ≠ j₂ := fun hc ↦ by
        have h1 : a.val < b.val := hab; have h2 : b.val < c.val := hbc
        rw [hc] at h2; dsimp only [j₂] at h2
        have hb1 : b = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hb1, hc, Fin.lt_def, hω1, hω2] at hcb; omega
      have hb_ne : b ≠ j₂ := fun hb ↦ by
        have hc1 := h1_lt c (by rw [hb, Fin.lt_def, hω2] at hcb; exact hcb)
        have h1 : b.val < c.val := hbc; rw [hb, hc1] at h1; dsimp only [j₂] at h1; omega
      have ha_ne : a ≠ j₂ := fun ha ↦ by
        have : (ω c).val < (ω b).val := hcb; have : (ω b).val < (ω a).val := hba
        rw [ha, hω2] at this; omega
      obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq ha_ne
      obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hb_ne
      obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hc_ne
      exact (avoidsPattern_perm321_iff ω').mp h321' a' b' c'
        ((Fin.strictMono_succAbove j₂).lt_iff_lt.mp hab)
        ((Fin.strictMono_succAbove j₂).lt_iff_lt.mp hbc)
        ⟨(hlt_iff c' b').mp hcb, (hlt_iff b' a').mp hba⟩
  have h21354 : ω.AvoidsPattern perm21354 := (avoidsPattern_perm21354_iff ω).mpr
    fun a b c d e hab hbc hcd hde ⟨hba, hac, hce, hed⟩ ↦ by
      have ha_ne : a ≠ j₂ := fun ha ↦ by
        have hb1 := h1_lt b (by rw [ha, Fin.lt_def, hω2] at hba; exact hba)
        have h1 : a.val < b.val := hab; rw [ha, hb1] at h1; dsimp only [j₂] at h1; omega
      have hc_ne : c ≠ j₂ := fun hc ↦ by
        have ha1 := h1_lt a (by rw [hc, Fin.lt_def, hω2] at hac; exact hac)
        have h1 : a.val < b.val := hab; have h2 : b.val < c.val := hbc
        rw [hc] at h2; rw [ha1] at h1; dsimp only [j₂] at h2; dsimp only at h1 h2; omega
      have hd_ne : d ≠ j₂ := fun hd ↦ by
        have he1 := h1_lt e (by rw [hd, Fin.lt_def, hω2] at hed; exact hed)
        have h1 : d.val < e.val := hde; rw [hd, he1] at h1; dsimp only [j₂] at h1; omega
      have he_ne : e ≠ j₂ := fun he ↦ by
        have : (ω a).val < (ω c).val := hac; have : (ω c).val < (ω e).val := hce
        rw [he, hω2] at this; omega
      by_cases hb : b = j₂
      · have ha0 : a = j₂.succAbove ⟨0, by omega⟩ := by
          rw [hj0]; exact Fin.ext <| by
            have h1 : a.val < b.val := hab; rw [hb] at h1; dsimp only [j₂] at h1
            rcases (by omega : a.val = 0 ∨ a.val = 1) with h0 | h1'
            · exact h0
            · rw [show a = ⟨1, by omega⟩ from Fin.ext h1', Fin.lt_def, hω1, hb, hω2] at hba
              omega
        have hc1 : j₂.succAbove ⟨1, by omega⟩ < c := by
          rw [hj1]; exact Fin.lt_def.mpr <| by
            have h1 : b.val < c.val := hbc; rw [hb] at h1; dsimp only at h1 ⊢; omega
        obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hc_ne
        obtain ⟨d', rfl⟩ := Fin.exists_succAbove_eq hd_ne
        obtain ⟨e', rfl⟩ := Fin.exists_succAbove_eq he_ne
        exact (avoidsPattern_perm21354_iff ω').mp h21354' ⟨0, by omega⟩ ⟨1, by omega⟩ c' d' e'
          (Fin.lt_def.mpr Nat.zero_lt_one) ((Fin.strictMono_succAbove j₂).lt_iff_lt.mp hc1)
          ((Fin.strictMono_succAbove j₂).lt_iff_lt.mp hcd)
          ((Fin.strictMono_succAbove j₂).lt_iff_lt.mp hde)
          ⟨(hlt_iff ⟨1, by omega⟩ ⟨0, by omega⟩).mp
              (by rw [hj0, hj1, Fin.lt_def, hω1, hω0]; omega),
           (hlt_iff ⟨0, by omega⟩ c').mp (ha0 ▸ hac),
           (hlt_iff c' e').mp hce, (hlt_iff e' d').mp hed⟩
      · obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq ha_ne
        obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hb
        obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hc_ne
        obtain ⟨d', rfl⟩ := Fin.exists_succAbove_eq hd_ne
        obtain ⟨e', rfl⟩ := Fin.exists_succAbove_eq he_ne
        exact (avoidsPattern_perm21354_iff ω').mp h21354' a' b' c' d' e'
          ((Fin.strictMono_succAbove j₂).lt_iff_lt.mp hab)
          ((Fin.strictMono_succAbove j₂).lt_iff_lt.mp hbc)
          ((Fin.strictMono_succAbove j₂).lt_iff_lt.mp hcd)
          ((Fin.strictMono_succAbove j₂).lt_iff_lt.mp hde)
          ⟨(hlt_iff b' a').mp hba, (hlt_iff a' c').mp hac,
           (hlt_iff c' e').mp hce, (hlt_iff e' d').mp hed⟩
  rw [mem_fishburn21354NotPrefix_of (by omega) hik hkm,
    mem_fishburn21354Prefix_of (by omega) (by omega) hkm, mem_fishburnAvoiding_pair]
  refine ⟨⟨⟨hfb, h321, h21354⟩, hω0, fun j ↦ ?_⟩, ?_⟩
  · by_cases hjz : j.val = 0
    · rw [show (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin (m + 1)) = ⟨1, by omega⟩ from
        Fin.ext (by dsimp only; omega), hω1, hjz]
    · by_cases hj1' : j.val = 1
      · rw [show (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin (m + 1)) = j₂ from
          Fin.ext (by dsimp only [j₂]; omega), hω2, hj1']
      · have h := hω_at ⟨j.val, by have := j.isLt; omega⟩
        have hj_eq : j₂.succAbove ⟨j.val, by have := j.isLt; omega⟩ =
            ⟨j.val + 1, by have := j.isLt; omega⟩ :=
          Fin.ext (by rw [val_succAbove_local]; dsimp only [j₂]; split_ifs <;> omega)
        have hjp := hj' ⟨j.val - 1, by have := j.isLt; omega⟩
        rw [show (⟨(j.val - 1) + 1, by have := j.isLt; omega⟩ : Fin m) =
            ⟨j.val, by have := j.isLt; omega⟩ from Fin.ext (by dsimp only; omega)] at hjp
        dsimp only at hjp
        rw [hj_eq, hjp] at h; change (ω ⟨j.val + 1, by have := j.isLt; omega⟩).val = j.val
        split_ifs at h <;> omega
  · have h := hω_at ⟨i - 1, by omega⟩
    have hi_eq : j₂.succAbove ⟨i - 1, by omega⟩ = ⟨i, by omega⟩ :=
      Fin.ext (by rw [val_succAbove_local]; dsimp only [j₂]; split_ifs <;> omega)
    rw [hi_eq] at h; change (ω ⟨i, by omega⟩).val ≠ i - 1; split_ifs at h <;> omega

/-- For `3 ≤ i ≤ k - 1` and `k ≤ n`,
`|F_n^{<k 1 2 ... \bar{i}>}(321, 21354)| = |F_{n - (i - 2)}^{<(k - (i - 2)) 1 \bar{2}>}|`. -/
theorem card_fishburn21354NotPrefix_collapse {n k i : ℕ} (hi : 3 ≤ i) (hik : i ≤ k - 1)
    (hkn : k ≤ n) :
    (fishburn21354NotPrefix n k i).card =
      (fishburn21354NotPrefix (n - (i - 2)) (k - (i - 2)) 2).card := by
  obtain ⟨d, hd⟩ : ∃ d, i - 2 = d := ⟨i - 2, rfl⟩
  induction d generalizing n k i with
  | zero => omega
  | succ d ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    have hstep : (fishburn21354NotPrefix (m + 1) k i).card =
        (fishburn21354NotPrefix m (k - 1) (i - 1)).card := by
      let j₂ : Fin (m + 1) := ⟨2, by omega⟩; let v₁ : Fin (m + 1) := ⟨1, by omega⟩
      refine Finset.card_bij (fun ω _ ↦ deleteAt ω j₂)
        (fun ω hω ↦ deleteAt_mem_notPrefix hi hik hkn hω)
        (fun ω₁ h₁ ω₂ h₂ heq ↦ ?_) (fun ω' hω' ↦ ?_)
      · have h1 := ((mem_fishburn21354Prefix_of (by omega) (by omega) hkn ω₁).mp
          ((mem_fishburn21354NotPrefix_of (by omega) hik hkn ω₁).mp h₁).1).2.2 ⟨1, by omega⟩
        have h2 := ((mem_fishburn21354Prefix_of (by omega) (by omega) hkn ω₂).mp
          ((mem_fishburn21354NotPrefix_of (by omega) hik hkn ω₂).mp h₂).1).2.2 ⟨1, by omega⟩
        have hw1 : ω₁ j₂ = v₁ := Fin.ext (by dsimp only at h1; exact h1)
        have hw2 : ω₂ j₂ = v₁ := Fin.ext (by dsimp only at h2; exact h2)
        calc ω₁ = insertAt (deleteAt ω₁ j₂) j₂ (ω₁ j₂) := (insertAt_deleteAt ω₁ j₂).symm
          _ = insertAt (deleteAt ω₂ j₂) j₂ (ω₂ j₂) := by rw [hw1, hw2, heq]
          _ = ω₂ := insertAt_deleteAt ω₂ j₂
      · exact ⟨insertAt ω' j₂ v₁, insertAt_mem_notPrefix hi hik hkn hω', deleteAt_insertAt ω' j₂ v₁⟩
    rw [hstep]
    by_cases hd0 : d = 0
    · have hi3 : i = 3 := by omega
      subst hi3; rfl
    · rw [ih (by omega) (by omega) (by omega) (by omega)]
      rw [show m - (i - 1 - 2) = m + 1 - (i - 2) by omega,
        show k - 1 - (i - 1 - 2) = k - (i - 2) by omega]

end PrefixCollapseEquiv

section SharedNotTwoHelpers

/-- Cardinality of a sigma type over `I` of `r`-element subsets of `Fin (M m₀)`. -/
theorem sum_sigma_powersetCard_21354 (I : Finset ℕ) (M : ℕ → ℕ) (r : ℕ) :
    (I.sigma fun m₀ ↦ (Finset.univ : Finset (Fin (M m₀))).powersetCard r).card =
      ∑ m₀ ∈ I, (M m₀).choose r := by
  rw [Finset.card_sigma]
  refine Finset.sum_congr rfl fun m₀ _ ↦ ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The order embedding of `Finset.univ.image f` agrees with a strictly monotone `f`. -/
theorem orderEmbOfFin_image_eq_21354 {r M : ℕ} {f : Fin r → Fin M} (hf : StrictMono f)
    (hT : (Finset.univ.image f).card = r) (i : Fin r) :
    (Finset.univ.image f).orderEmbOfFin hT i = f i :=
  congrFun (Finset.orderEmbOfFin_unique hT
    (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)) hf).symm i

/-- The order embedding of `(Finset.univ.image f)ᶜ` agrees with a disjoint strictly monotone
complement `g`. -/
theorem orderEmbOfFin_compl_image_eq_21354 {r s M : ℕ} {f : Fin r → Fin M}
    {g : Fin s → Fin M} (hg : StrictMono g) (hdisj : ∀ i j, f i ≠ g j)
    (hTc : (Finset.univ.image f)ᶜ.card = s) (w : Fin s) :
    (Finset.univ.image f)ᶜ.orderEmbOfFin hTc w = g w := by
  have hsub : Finset.univ.image g ⊆ (Finset.univ.image f)ᶜ := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨w', _, rfl⟩
    rw [Finset.mem_compl, Finset.mem_image]; rintro ⟨i, _, hi⟩; exact hdisj i w' hi
  have heq : Finset.univ.image g = (Finset.univ.image f)ᶜ :=
    Finset.eq_of_subset_of_card_le hsub <| by
      rw [Finset.card_image_of_injective _ hg.injective, Finset.card_univ, Fintype.card_fin, hTc]
  exact congrFun (Finset.orderEmbOfFin_unique hTc
    (fun j ↦ heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)) hg).symm w

/-- In a `21354`-avoiding permutation starting `(k₀, 0, v₂)` with `k₀ < v₂ ≤ m₀`, entries larger
than `m₀` appear in strictly increasing order. -/
theorem notTwo_C_inc_21354 {n k₀ m₀ : ℕ} (hn : 3 ≤ n) (hk₀ : 2 ≤ k₀)
    {ω : Perm (Fin n)} (h21354 : ω.AvoidsPattern perm21354)
    (h0 : (ω ⟨0, by omega⟩).val = k₀) (h1 : (ω ⟨1, by omega⟩).val = 0)
    (h2l : k₀ < (ω ⟨2, by omega⟩).val) (h2u : (ω ⟨2, by omega⟩).val ≤ m₀)
    {a b : Fin n} (hab : a < b) (ha : m₀ < (ω a).val) (hb : m₀ < (ω b).val) : ω a < ω b := by
  rcases lt_or_gt_of_ne (fun h ↦ hab.ne (ω.injective h)) with hlt | hgt
  · exact hlt
  · have ha2 : (⟨2, by omega⟩ : Fin n) < a := Fin.lt_def.mpr <| by
      by_contra hle; have ha_le : a.val ≤ 2 := not_lt.mp hle
      rcases (by omega : a.val = 0 ∨ a.val = 1 ∨ a.val = 2) with h | h | h
      · rw [show a = ⟨0, by omega⟩ from Fin.ext h, h0] at ha; omega
      · rw [show a = ⟨1, by omega⟩ from Fin.ext h, h1] at ha; omega
      · rw [show a = ⟨2, by omega⟩ from Fin.ext h] at ha; omega
    exact absurd ⟨Fin.lt_def.mpr (by rw [h1, h0]; omega),
      Fin.lt_def.mpr (by rw [h0]; omega), Fin.lt_def.mpr (by omega), hgt⟩
      ((avoidsPattern_perm21354_iff ω).mp h21354 ⟨0, by omega⟩ ⟨1, by omega⟩
        ⟨2, by omega⟩ a b (Fin.lt_def.mpr Nat.zero_lt_one)
        (Fin.lt_def.mpr Nat.one_lt_two) ha2 hab)

/-- In `F_n^{<(k₀+1) 1 \bar{2}>}(321, 21354)`, the entry `1` sits at index `≥ 3`. -/
theorem notTwo_p1_ge_three_21354 {n k₀ : ℕ} (hk₀ : 2 ≤ k₀) (hk₂ : k₀ ≤ n - 2)
    {ω : Perm (Fin n)} (hω : ω ∈ fishburn21354NotPrefix n (k₀ + 1) 2) :
    3 ≤ (ω.symm ⟨1, by omega⟩).val := by
  rcases (mem_fishburn21354NotPrefix_of le_rfl (by omega) (by omega) ω).mp hω with ⟨hp, h2⟩
  rcases (mem_fishburn21354Prefix_of le_rfl (by omega) (by omega) ω).mp hp with ⟨_, h0, h1⟩
  have hn0 := symm_val_ne_of_apply_eq_21354 h0
    (show (⟨1, by omega⟩ : Fin n).val ≠ k₀ by dsimp only; omega)
  have hn1 := symm_val_ne_of_apply_eq_21354 (h1 ⟨0, Nat.zero_lt_one⟩)
    (show (⟨1, by omega⟩ : Fin n).val ≠ 0 by dsimp only; omega)
  have hn2 : (ω.symm ⟨1, by omega⟩).val ≠ 2 := fun h ↦ h2 <| by
    rw [← (Equiv.symm_apply_eq ω).mp (Fin.ext h : ω.symm ⟨1, by omega⟩ = ⟨2, by omega⟩)]
  dsimp only at hn0 hn1; omega

/-- In `F_n^{<(k₀+1) 1 \bar{2}>}(321, 21354)`, entries between index `2` and the position of `1`
exceed `k₀` and appear in strictly increasing order. -/
theorem notTwo_mid_ge_and_inc_21354 {n k₀ : ℕ} (hk₀ : 2 ≤ k₀) (hk₂ : k₀ ≤ n - 2)
    {ω : Perm (Fin n)} (hω : ω ∈ fishburn21354NotPrefix n (k₀ + 1) 2) :
    let p₁ := ω.symm ⟨1, by omega⟩
    (∀ x : Fin n, 2 ≤ x.val → x.val < p₁.val → k₀ + 1 ≤ (ω x).val) ∧
      (∀ x y : Fin n, 2 ≤ x.val → x < y → y.val < p₁.val → ω x < ω y) := by
  intro p₁
  rcases (mem_fishburn21354NotPrefix_of le_rfl (by omega) (by omega) ω).mp hω with ⟨hp, _⟩
  rcases (mem_fishburn21354Prefix_of le_rfl (by omega) (by omega) ω).mp hp with ⟨hmem, h0, h1⟩
  rcases mem_fishburnAvoiding_pair.mp hmem with ⟨_, h321, _⟩
  have h1' : (ω ⟨1, by omega⟩).val = 0 := h1 ⟨0, Nat.zero_lt_one⟩
  have hp₁ : (ω p₁).val = 1 := congrArg Fin.val (ω.apply_symm_apply _)
  refine ⟨fun x hx hxp ↦ ?_, fun x y hx hxy hyp ↦ ?_⟩
  · have hne0 := val_ne_of_apply_eq_21354 h1' (show x.val ≠ 1 by omega)
    have hne1 := val_ne_of_apply_eq_21354 hp₁ (show x.val ≠ p₁.val by omega)
    have hnek := val_ne_of_apply_eq_21354 h0 (show x.val ≠ 0 by omega)
    by_contra hlt
    exact (avoidsPattern_perm321_iff ω).mp h321 ⟨0, by omega⟩ x p₁
      (Fin.lt_def.mpr (by dsimp only; omega)) (Fin.lt_def.mpr hxp)
      ⟨Fin.lt_def.mpr (by rw [hp₁]; omega), Fin.lt_def.mpr (by rw [h0]; omega)⟩
  · rcases lt_or_gt_of_ne (fun h ↦ hxy.ne (ω.injective h)) with hlt | hgt
    · exact hlt
    · have hne0 := val_ne_of_apply_eq_21354 h1'
        (show y.val ≠ 1 by have : x.val < y.val := hxy; omega)
      have hne1 := val_ne_of_apply_eq_21354 hp₁ (show y.val ≠ p₁.val by omega)
      exact absurd ⟨Fin.lt_def.mpr (by rw [hp₁]; omega), hgt⟩
        ((avoidsPattern_perm321_iff ω).mp h321 x y p₁ hxy (Fin.lt_def.mpr hyp))

end SharedNotTwoHelpers

end Papers.arxiv_2302_13767
