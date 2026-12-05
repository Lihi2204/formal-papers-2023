module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, Mathieu Lehaut, "First order
   synthesis for data words revisited", arXiv:2307.04499, https://arxiv.org/abs/2307.04499.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Parametrised vector games and determinacy

Formalization of parametrised vector games from Section 3 of *First order synthesis for data words
revisited* (Julien Grange and Mathieu Lehaut, `arXiv:2307.04499`): locations, configurations,
pebble-movement reachability, acceptance conditions, positional strategies, alternating play,
the backward-induction winning predicates `winSEturn`/`winSSturn`, and determinacy.

## Main definitions

* `Loc`, `initLoc`, `locPot`, `locSucc`: locations `{0, ..., B}^d`, potential, and successors.
* `Conf`, `totalPebbles`, `initConf`, `confPot`, `hist`, `Reach`: pebble configurations and
  monotone reachability.
* `IndCond`, `AccCond`, `VectorGame`, `VecStratS`, `VecStratE`, `finalConf`: parametrised vector
  games and positional strategies.
* `winSEturn`, `winSSturn`, `eSafe`: exact backward-induction winning predicates.

## Main results

* `reach_iff_exists_pebble_le`, `Reach.trans`, `Reach.pot_lt_of_ne`: reachability API.
* `winSEturn_iff`, `winSSturn_iff`: one-step characterization of winning positions.
* `systemWins_iff_winSEturn`, `envWins_iff_not_winSEturn`, `vectorGame_determined`: determinacy.
-/

public section

namespace Papers.arxiv_2307_04499

/-! ### Locations, potential, and successors -/

/-- A location for a player with `d` actions and cap `B` is a vector in `{0, ..., B}^d`. -/
abbrev Loc (d B : ℕ) : Type := Fin d → Fin (B + 1)

/-- The initial location `(0, ..., 0)`. -/
def initLoc (d B : ℕ) : Loc d B := fun _ => ⟨0, Nat.zero_lt_succ B⟩

@[simp]
theorem initLoc_val (d B : ℕ) (i : Fin d) : (initLoc d B i).val = 0 := by rfl

/-- The potential `ρ(l) = ∑_i (B - ν_i)` of a location `l`. -/
def locPot {d B : ℕ} (l : Loc d B) : ℕ := ∑ i : Fin d, (B - (l i).val)

theorem initLoc_le {d B : ℕ} (l : Loc d B) : initLoc d B ≤ l := fun _ => Nat.zero_le _

theorem locPot_initLoc (d B : ℕ) : locPot (initLoc d B) = d * B := by
  simp [locPot, initLoc]

theorem card_loc_eq (d B : ℕ) : Fintype.card (Loc d B) = (B + 1) ^ d := by
  simp [Loc, Fintype.card_pi]

theorem locPot_le_of_le {d B : ℕ} {l₁ l₂ : Loc d B} (h : l₁ ≤ l₂) : locPot l₂ ≤ locPot l₁ := by
  unfold locPot
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : (l₁ i).val ≤ (l₂ i).val := h i
  omega

theorem locPot_lt_of_le_ne {d B : ℕ} {l₁ l₂ : Loc d B} (hle : l₁ ≤ l₂) (hne : l₁ ≠ l₂) :
    locPot l₂ < locPot l₁ := by
  have hex : ∃ i : Fin d, (l₁ i).val < (l₂ i).val := by
    by_contra hall
    push Not at hall
    apply hne
    funext i
    exact Fin.ext (le_antisymm (hle i) (hall i))
  obtain ⟨i₀, hi₀⟩ := hex
  unfold locPot
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
  · have hi : (l₁ i).val ≤ (l₂ i).val := hle i
    omega
  · have hlt := (l₂ i₀).isLt
    omega

/-- Increment coordinate `i` of location `l` by `1` when `(l i).val < B`. -/
def stepCoord {d B : ℕ} (l : Loc d B) (i : Fin d) (h : (l i).val < B) : Loc d B :=
  Function.update l i ⟨(l i).val + 1, Nat.succ_lt_succ h⟩

/-- The finite set of immediate successors `E^{+1}(l)` of a location `l`. -/
def locSucc {d B : ℕ} (l : Loc d B) : Finset (Loc d B) :=
  (Finset.univ.filter fun i : Fin d => (l i).val < B).attach.image fun ⟨i, hi⟩ =>
    stepCoord l i (Finset.mem_filter.mp hi).2

theorem card_locSucc_le {d B : ℕ} (l : Loc d B) : (locSucc l).card ≤ d := by
  calc
    (locSucc l).card ≤ (Finset.univ.filter fun i : Fin d => (l i).val < B).attach.card :=
      Finset.card_image_le
    _ = (Finset.univ.filter fun i : Fin d => (l i).val < B).card := Finset.card_attach
    _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
    _ = d := Fintype.card_fin d

theorem le_of_mem_locSucc {d B : ℕ} {l l' : Loc d B} (h : l' ∈ locSucc l) : l ≤ l' := by
  obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp h
  intro j
  by_cases hj : j = i
  · subst hj
    simp only [stepCoord, Function.update_self]
    exact Nat.le_succ _
  · simp [stepCoord, hj]

theorem locPot_of_mem_locSucc {d B : ℕ} {l l' : Loc d B} (h : l' ∈ locSucc l) :
    locPot l' + 1 = locPot l := by
  obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp h
  have hlt : (l i).val < B := (Finset.mem_filter.mp hi).2
  unfold locPot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest : ∑ x ∈ Finset.univ.erase i, (B - (stepCoord l i hlt x).val) =
      ∑ x ∈ Finset.univ.erase i, (B - (l x).val) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [stepCoord, hne]
  rw [hrest]
  simp only [stepCoord, Function.update_self]
  omega

theorem le_iff_eq_or_exists_locSucc_le {d B : ℕ} {l l' : Loc d B} :
    l ≤ l' ↔ l' = l ∨ ∃ l₁ ∈ locSucc l, l₁ ≤ l' := by
  constructor
  · intro hle
    by_cases heq : l' = l
    · exact Or.inl heq
    · right
      have hex : ∃ i : Fin d, (l i).val < (l' i).val := by
        by_contra hall
        push Not at hall
        apply heq
        funext i
        exact Fin.ext (le_antisymm (hall i) (hle i))
      obtain ⟨i, hi⟩ := hex
      have hlt : (l i).val < B := by have := (l' i).isLt; omega
      refine ⟨stepCoord l i hlt, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩⟩,
          Finset.mem_attach _ _, rfl⟩
      · intro j
        by_cases hj : j = i
        · subst hj
          simp only [stepCoord, Function.update_self]
          exact hi
        · simp only [stepCoord, Function.update_of_ne hj]
          exact hle j
  · rintro (rfl | ⟨l₁, h₁, h₂⟩)
    · exact le_rfl
    · exact (le_of_mem_locSucc h₁).trans h₂

/-! ### Configurations, pebble histograms, and reachability -/

/-- A player's configuration maps each location to the number of pebbles placed there. -/
abbrev Conf (d B : ℕ) : Type := Loc d B → ℕ

/-- Total number of pebbles in a configuration. -/
def totalPebbles {d B : ℕ} (C : Conf d B) : ℕ := ∑ l : Loc d B, C l

/-- Initial configuration placing all `n` pebbles on `initLoc d B`. -/
def initConf (d B n : ℕ) : Conf d B := fun l => if l = initLoc d B then n else 0

theorem totalPebbles_initConf (d B n : ℕ) : totalPebbles (initConf d B n) = n := by
  simp [totalPebbles, initConf]

/-- Sum expression for `totalPebbles`. -/
theorem sum_eq_totalPebbles {d B : ℕ} (C : Conf d B) : ∑ l : Loc d B, C l = totalPebbles C := by
  rfl

@[simp]
theorem initConf_self (d B n : ℕ) : initConf d B n (initLoc d B) = n := by
  simp [initConf]

@[simp]
theorem initConf_of_ne {d B n : ℕ} {l : Loc d B} (h : l ≠ initLoc d B) : initConf d B n l = 0 := by
  simp [initConf, h]

/-- Total potential `∑ l, C l * locPot l` of a configuration. -/
def confPot {d B : ℕ} (C : Conf d B) : ℕ := ∑ l : Loc d B, C l * locPot l

theorem confPot_initConf (d B n : ℕ) : confPot (initConf d B n) = n * (d * B) := by
  simp [confPot, initConf, locPot_initLoc]

/-- Add one pebble at location `l`. -/
def addPebble {d B : ℕ} (C : Conf d B) (l : Loc d B) : Conf d B :=
  fun l' => C l' + if l' = l then 1 else 0

theorem totalPebbles_addPebble {d B : ℕ} (C : Conf d B) (l : Loc d B) :
    totalPebbles (addPebble C l) = totalPebbles C + 1 := by
  simp [totalPebbles, addPebble, Finset.sum_add_distrib]

theorem addPebble_initConf (d B n : ℕ) :
    addPebble (initConf d B n) (initLoc d B) = initConf d B (n + 1) := by
  funext l
  by_cases h : l = initLoc d B <;> simp [addPebble, initConf, h]

theorem confPot_addPebble {d B : ℕ} (C : Conf d B) (l : Loc d B) :
    confPot (addPebble C l) = confPot C + locPot l := by
  unfold confPot addPebble
  simp_rw [Nat.add_mul]
  rw [Finset.sum_add_distrib]
  simp

/-- Histogram configuration induced by an assignment of `n` labelled pebbles to locations. -/
def hist {d B n : ℕ} (a : Fin n → Loc d B) : Conf d B :=
  fun l => (Finset.univ.filter fun k : Fin n => a k = l).card

theorem hist_apply {d B n : ℕ} (a : Fin n → Loc d B) (l : Loc d B) :
    hist a l = (Finset.univ.filter fun k : Fin n => a k = l).card := by rfl

theorem confPot_hist {d B n : ℕ} (a : Fin n → Loc d B) :
    confPot (hist a) = ∑ k : Fin n, locPot (a k) := by
  unfold confPot hist
  have h1 : ∑ l : Loc d B, (Finset.univ.filter fun k : Fin n => a k = l).card * locPot l =
      ∑ l : Loc d B, ∑ k ∈ Finset.univ.filter (fun k : Fin n => a k = l), locPot (a k) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_congr rfl (fun k hk => by rw [(Finset.mem_filter.mp hk).2]),
      Finset.sum_const, Nat.nsmul_eq_mul]
  rw [h1, ← Finset.sum_biUnion]
  · congr 1; ext k; simp
  · intro l₁ _ l₂ _ hne
    refine Finset.disjoint_left.mpr fun k hk₁ hk₂ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    exact hne (hk₁.symm.trans hk₂)

theorem totalPebbles_hist {d B n : ℕ} (a : Fin n → Loc d B) :
    totalPebbles (hist a) = n := by
  unfold totalPebbles hist
  rw [← Finset.card_biUnion]
  · have huniv : (Finset.univ.biUnion fun l : Loc d B =>
        Finset.univ.filter fun k : Fin n => a k = l) = Finset.univ := by
      ext k; simp
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  · intro l₁ _ l₂ _ hne
    refine Finset.disjoint_left.mpr fun k hk₁ hk₂ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    exact hne (hk₁.symm.trans hk₂)

theorem hist_comp_equiv {d B n m : ℕ} (a : Fin m → Loc d B) (e : Fin n ≃ Fin m) :
    hist (a ∘ e) = hist a := by
  funext l
  unfold hist
  refine Finset.card_bij (fun k _ => e k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply, true_and] at hk ⊢
    exact hk
  · intro k₁ _ k₂ _ h; exact e.injective h
  · intro k hk
    refine ⟨e.symm k, ?_, e.apply_symm_apply k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply, e.apply_symm_apply,
      true_and] at hk ⊢
    exact hk

/-- Two pebble assignments with the same histogram differ by a bijection of pebble indices. -/
theorem exists_equiv_of_hist_eq {d B n m : ℕ} {a : Fin n → Loc d B} {b : Fin m → Loc d B}
    (h : hist a = hist b) : ∃ e : Fin n ≃ Fin m, ∀ k, b (e k) = a k := by
  have hfiber : ∀ l : Loc d B, Nonempty ({k : Fin n // a k = l} ≃ {k : Fin m // b k = l}) := by
    intro l
    refine ⟨Fintype.equivOfCardEq ?_⟩
    have h1 : Fintype.card {k : Fin n // a k = l} = hist a l := by
      rw [Fintype.card_subtype]; rfl
    have h2 : Fintype.card {k : Fin m // b k = l} = hist b l := by
      rw [Fintype.card_subtype]; rfl
    rw [h1, h2, h]
  classical
  let f : ∀ l : Loc d B, {k : Fin n // a k = l} ≃ {k : Fin m // b k = l} :=
    fun l => (hfiber l).some
  let e : Fin n ≃ Fin m :=
    (Equiv.sigmaFiberEquiv a).symm.trans
      ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv b))
  refine ⟨e, fun k => ?_⟩
  change b (f (a k) ⟨k, rfl⟩).1 = a k
  exact (f (a k) ⟨k, rfl⟩).2

/-- Configuration `C'` is reachable from `C` if pebbles can be moved weakly upward in the
coordinatewise order on `Loc d B`. -/
def Reach {d B : ℕ} (C C' : Conf d B) : Prop :=
  ∃ f : Loc d B → Loc d B → ℕ,
    (∀ l l', 0 < f l l' → l ≤ l') ∧
    (∀ l, ∑ l', f l l' = C l) ∧
    (∀ l', ∑ l, f l l' = C' l')

/-- Flow characterization of `Reach`. -/
theorem reach_iff_exists_flow {d B : ℕ} {C C' : Conf d B} :
    Reach C C' ↔
      ∃ f : Loc d B → Loc d B → ℕ,
        (∀ l l', 0 < f l l' → l ≤ l') ∧
        (∀ l, ∑ l', f l l' = C l) ∧
        (∀ l', ∑ l, f l l' = C' l') := by
  rfl

theorem Reach.refl {d B : ℕ} (C : Conf d B) : Reach C C := by
  refine ⟨fun l l' => if l = l' then C l else 0, ?_, ?_, ?_⟩
  · intro l l' h
    by_cases heq : l = l'
    · subst heq; exact le_rfl
    · simp [heq] at h
  · intro l; simp
  · intro l'; simp

theorem Reach.totalPebbles_eq {d B : ℕ} {C C' : Conf d B} (h : Reach C C') :
    totalPebbles C = totalPebbles C' := by
  obtain ⟨f, _, hsrc, hdst⟩ := h
  unfold totalPebbles
  calc
    ∑ l, C l = ∑ l, ∑ l', f l l' := Finset.sum_congr rfl fun l _ => (hsrc l).symm
    _ = ∑ l', ∑ l, f l l' := Finset.sum_comm
    _ = ∑ l', C' l' := Finset.sum_congr rfl fun l' _ => hdst l'

theorem Reach.pot_le {d B : ℕ} {C C' : Conf d B} (h : Reach C C') :
    confPot C' ≤ confPot C := by
  obtain ⟨f, hsupp, hsrc, hdst⟩ := h
  unfold confPot
  calc
    ∑ l', C' l' * locPot l'
        = ∑ l', (∑ l, f l l') * locPot l' :=
          Finset.sum_congr rfl fun l' _ => by rw [hdst l']
    _ = ∑ l', ∑ l, f l l' * locPot l' :=
          Finset.sum_congr rfl fun l' _ => Finset.sum_mul ..
    _ = ∑ l, ∑ l', f l l' * locPot l' := Finset.sum_comm
    _ ≤ ∑ l, ∑ l', f l l' * locPot l := by
          refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun l' _ => ?_
          by_cases hf : f l l' = 0
          · simp [hf]
          · exact Nat.mul_le_mul_left _ (locPot_le_of_le (hsupp l l' (Nat.pos_of_ne_zero hf)))
    _ = ∑ l, (∑ l', f l l') * locPot l :=
          Finset.sum_congr rfl fun l _ => (Finset.sum_mul ..).symm
    _ = ∑ l, C l * locPot l :=
          Finset.sum_congr rfl fun l _ => by rw [hsrc l]

theorem Reach.pot_lt_of_ne {d B : ℕ} {C C' : Conf d B} (h : Reach C C') (hne : C ≠ C') :
    confPot C' < confPot C := by
  obtain ⟨f, hsupp, hsrc, hdst⟩ := h
  have hex : ∃ l l', l ≠ l' ∧ 0 < f l l' := by
    by_contra hall
    push Not at hall
    apply hne
    funext l
    have hs : C l = f l l := by
      rw [← hsrc l, Finset.sum_eq_single l]
      · intro l' _ hne'; exact Nat.eq_zero_of_le_zero (hall l l' hne'.symm)
      · intro h'; exact absurd (Finset.mem_univ l) h'
    have hd : C' l = f l l := by
      rw [← hdst l, Finset.sum_eq_single l]
      · intro l' _ hne'; exact Nat.eq_zero_of_le_zero (hall l' l hne')
      · intro h'; exact absurd (Finset.mem_univ l) h'
    rw [hs, hd]
  obtain ⟨l₀, l₁, hne01, hf01⟩ := hex
  unfold confPot
  have hlt1 : ∑ l', f l₀ l' * locPot l' < ∑ l', f l₀ l' * locPot l₀ := by
    refine Finset.sum_lt_sum (fun l' _ => ?_) ⟨l₁, Finset.mem_univ _, ?_⟩
    · by_cases hf : f l₀ l' = 0
      · simp [hf]
      · exact Nat.mul_le_mul_left _ (locPot_le_of_le (hsupp l₀ l' (Nat.pos_of_ne_zero hf)))
    · exact Nat.mul_lt_mul_of_pos_left (locPot_lt_of_le_ne (hsupp l₀ l₁ hf01) hne01) hf01
  calc
    ∑ l', C' l' * locPot l'
        = ∑ l, ∑ l', f l l' * locPot l' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l' _ => ?_
          rw [← hdst l', Finset.sum_mul]
    _ < ∑ l, ∑ l', f l l' * locPot l := by
          refine Finset.sum_lt_sum (fun l _ => Finset.sum_le_sum fun l' _ => ?_)
            ⟨l₀, Finset.mem_univ _, hlt1⟩
          by_cases hf : f l l' = 0
          · simp [hf]
          · exact Nat.mul_le_mul_left _ (locPot_le_of_le (hsupp l l' (Nat.pos_of_ne_zero hf)))
    _ = ∑ l, C l * locPot l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← hsrc l, Finset.sum_mul]

theorem Reach.antisymm {d B : ℕ} {C C' : Conf d B} (h₁ : Reach C C') (h₂ : Reach C' C) :
    C = C' := by
  by_contra hne
  have hlt := h₁.pot_lt_of_ne hne
  have hle := h₂.pot_le
  omega

/-- Reachability via a flow is equivalent to reachability via a monotone pairing of pebbles. -/
theorem reach_iff_exists_pebble_le {d B : ℕ} {C C' : Conf d B} :
    Reach C C' ↔
      ∃ (n : ℕ) (a b : Fin n → Loc d B), hist a = C ∧ hist b = C' ∧ ∀ k, a k ≤ b k := by
  constructor
  · rintro ⟨f, hsupp, hsrc, hdst⟩
    let pairs : List (Loc d B × Loc d B) :=
      (Finset.univ : Finset (Loc d B × Loc d B)).toList.flatMap fun p =>
        List.replicate (f p.1 p.2) p
    let n := pairs.length
    let a : Fin n → Loc d B := fun k => (pairs[k.val]).1
    let b : Fin n → Loc d B := fun k => (pairs[k.val]).2
    have hcount : ∀ (P : Loc d B × Loc d B → Bool),
        (Finset.univ.filter fun k : Fin n => P pairs[k.val] = true).card = pairs.countP P := by
      intro P
      have h1 : (Finset.univ.filter fun k : Fin n => P pairs[k.val] = true).card =
          ((List.finRange n).filter fun k => P pairs[k.val]).length := by
        rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange n))]
        congr 1; ext k; simp
      rw [h1]
      have h2 : (List.finRange n).map (fun k : Fin n => pairs[k.val]) = pairs := by
        rw [← List.ofFn_eq_map]
        exact List.ofFn_getElem
      have h3 : (List.filter P (List.map (fun k : Fin n => pairs[k.val]) (List.finRange n))) =
          List.map (fun k : Fin n => pairs[k.val])
            (List.filter (fun k : Fin n => P pairs[k.val]) (List.finRange n)) := List.filter_map
      rw [List.countP_eq_length_filter]
      calc
        (List.filter (fun k : Fin n => P pairs[k.val]) (List.finRange n)).length
            = (List.map (fun k : Fin n => pairs[k.val])
                (List.filter (fun k : Fin n => P pairs[k.val]) (List.finRange n))).length :=
              (List.length_map _).symm
        _ = (List.filter P (List.map (fun k : Fin n => pairs[k.val]) (List.finRange n))).length :=
              congrArg List.length h3.symm
        _ = (List.filter P pairs).length := congrArg (fun l => (List.filter P l).length) h2
    have hflat : ∀ (P : Loc d B × Loc d B → Bool),
        pairs.countP P = ∑ p : Loc d B × Loc d B, if P p = true then f p.1 p.2 else 0 := by
      intro P
      have hlist : pairs.countP P =
          ((Finset.univ : Finset (Loc d B × Loc d B)).toList.map
            fun p => if P p = true then f p.1 p.2 else 0).sum := by
        dsimp only [pairs]
        rw [List.countP_flatMap]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        change (List.replicate (f p.1 p.2) p).countP P = _
        rw [List.countP_replicate]
      rw [hlist, ← Finset.sum_map_toList]
    refine ⟨n, a, b, ?_, ?_, ?_⟩
    · funext l
      unfold hist
      have hc := hcount (fun p => decide (p.1 = l))
      simp only [decide_eq_true_eq] at hc
      rw [hc, hflat]
      simp only [decide_eq_true_eq]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single l]
      · simp [hsrc l]
      · intro l₁ _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ l) h
    · funext l'
      unfold hist
      have hc := hcount (fun p => decide (p.2 = l'))
      simp only [decide_eq_true_eq] at hc
      rw [hc, hflat]
      simp only [decide_eq_true_eq]
      rw [Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single l']
      · simp [hdst l']
      · intro l₁ _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ l') h
    · intro k
      have hmem : pairs[k.val] ∈ pairs := List.getElem_mem k.isLt
      simp only [pairs, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hmem
      obtain ⟨p, hp⟩ := hmem
      obtain ⟨hpos, heq⟩ := List.mem_replicate.mp hp
      dsimp only [a, b, pairs]
      rw [heq]
      exact hsupp p.1 p.2 (Nat.pos_of_ne_zero hpos)
  · rintro ⟨n, a, b, ha, hb, hle⟩
    refine ⟨fun l l' => (Finset.univ.filter fun k : Fin n => a k = l ∧ b k = l').card, ?_, ?_, ?_⟩
    · intro l l' hpos
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [← hk.1, ← hk.2]
      exact hle k
    · intro l
      rw [← ha, hist, ← Finset.card_biUnion]
      · congr 1; ext k; simp
      · intro l₁ _ l₂ _ hne
        refine Finset.disjoint_left.mpr fun k hk₁ hk₂ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        exact hne (hk₁.2.symm.trans hk₂.2)
    · intro l'
      rw [← hb, hist, ← Finset.card_biUnion]
      · congr 1; ext k; simp
      · intro l₁ _ l₂ _ hne
        refine Finset.disjoint_left.mpr fun k hk₁ hk₂ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        exact hne (hk₁.1.symm.trans hk₂.1)

theorem Reach.trans {d B : ℕ} {C₁ C₂ C₃ : Conf d B} (h₁ : Reach C₁ C₂) (h₂ : Reach C₂ C₃) :
    Reach C₁ C₃ := by
  obtain ⟨n, a, b, ha, hb, hab⟩ := reach_iff_exists_pebble_le.mp h₁
  obtain ⟨m, b', c, hb', hc, hbc⟩ := reach_iff_exists_pebble_le.mp h₂
  obtain ⟨e, he⟩ := exists_equiv_of_hist_eq (hb.trans hb'.symm)
  refine reach_iff_exists_pebble_le.mpr ⟨n, a, c ∘ e, ha, ?_, fun k => ?_⟩
  · rw [hist_comp_equiv, hc]
  · exact (hab k).trans ((he k) ▸ hbc (e k))

theorem Reach.addPebble_step {d B : ℕ} {C C' : Conf d B} (h : Reach C C')
    {l₀ l₁ : Loc d B} (hle : l₀ ≤ l₁) :
    Reach (addPebble C l₀) (addPebble C' l₁) := by
  obtain ⟨f, hsupp, hsrc, hdst⟩ := h
  refine ⟨fun l l' => f l l' + if l = l₀ ∧ l' = l₁ then 1 else 0, ?_, ?_, ?_⟩
  · intro l l' hpos
    by_cases hmatch : l = l₀ ∧ l' = l₁
    · rw [hmatch.1, hmatch.2]; exact hle
    · simp only [hmatch, ite_false, add_zero] at hpos
      exact hsupp l l' hpos
  · intro l
    rw [Finset.sum_add_distrib, hsrc l]
    unfold addPebble
    by_cases hl : l = l₀ <;> simp [hl]
  · intro l'
    rw [Finset.sum_add_distrib, hdst l']
    unfold addPebble
    by_cases hl' : l' = l₁ <;> simp [hl']

theorem Reach.initConf_le {d B n : ℕ} {C : Conf d B} (htot : totalPebbles C = n) :
    Reach (initConf d B n) C := by
  refine ⟨fun l l' => if l = initLoc d B then C l' else 0, ?_, ?_, ?_⟩
  · intro l l' hpos
    by_cases hl : l = initLoc d B
    · rw [hl]; exact initLoc_le l'
    · simp [hl] at hpos
  · intro l
    by_cases hl : l = initLoc d B
    · simp [hl, initConf, ← htot, totalPebbles]
    · simp [hl, initConf]
  · intro l'; simp

/-! ### Acceptance conditions and parametrised vector games -/

/-- An individual threshold condition `= n` or `≥ n` on pebble counts at a location. -/
inductive IndCond : Type
  /-- Exact count `= n`. -/
  | eq (n : ℕ) : IndCond
  /-- Lower-bound count `≥ n`. -/
  | ge (n : ℕ) : IndCond
  deriving DecidableEq

/-- Threshold value appearing in an `IndCond`. -/
def IndCond.bound : IndCond → ℕ
  | .eq n => n
  | .ge n => n

@[simp] theorem IndCond.bound_eq (n : ℕ) : (IndCond.eq n).bound = n := by rfl
@[simp] theorem IndCond.bound_ge (n : ℕ) : (IndCond.ge n).bound = n := by rfl

/-- Satisfaction of an individual count condition. -/
def IndCond.Holds : IndCond → ℕ → Prop
  | .eq n, m => m = n
  | .ge n, m => n ≤ m

@[simp] theorem IndCond.holds_eq (n m : ℕ) : (IndCond.eq n).Holds m ↔ m = n := by rfl
@[simp] theorem IndCond.holds_ge (n m : ℕ) : (IndCond.ge n).Holds m ↔ n ≤ m := by rfl

instance instDecidableIndCondHolds (c : IndCond) (m : ℕ) : Decidable (c.Holds m) := by
  cases c with
  | eq n => exact inferInstanceAs (Decidable (m = n))
  | ge n => exact inferInstanceAs (Decidable (n ≤ m))

theorem IndCond.holds_congr_of_gt {c : IndCond} {m₁ m₂ K : ℕ}
    (hb : c.bound ≤ K) (h1 : K < m₁) (h2 : K < m₂) :
    c.Holds m₁ ↔ c.Holds m₂ := by
  cases c with
  | eq n => simp only [IndCond.bound] at hb; simp only [IndCond.Holds]; omega
  | ge n => simp only [IndCond.bound] at hb; simp only [IndCond.Holds]; omega

/-- An acceptance condition assigns an `IndCond` to every S-location and every E-location. -/
structure AccCond (aS aE B : ℕ) : Type where
  /-- Condition on each S-location. -/
  condS : Loc aS B → IndCond
  /-- Condition on each E-location. -/
  condE : Loc aE B → IndCond

/-- Whether `(CS, CE)` satisfies acceptance condition `c`. -/
def AccCond.Holds {aS aE B : ℕ} (c : AccCond aS aE B) (CS : Conf aS B) (CE : Conf aE B) : Prop :=
  (∀ l : Loc aS B, (c.condS l).Holds (CS l)) ∧ (∀ l : Loc aE B, (c.condE l).Holds (CE l))

theorem AccCond.holds_iff {aS aE B : ℕ} (c : AccCond aS aE B) (CS : Conf aS B) (CE : Conf aE B) :
    c.Holds CS CE ↔
      (∀ l : Loc aS B, (c.condS l).Holds (CS l)) ∧ (∀ l : Loc aE B, (c.condE l).Holds (CE l)) := by
  rfl

instance instDecidableAccCondHolds {aS aE B : ℕ} (c : AccCond aS aE B)
    (CS : Conf aS B) (CE : Conf aE B) : Decidable (c.Holds CS CE) :=
  inferInstanceAs (Decidable ((∀ l, (c.condS l).Holds (CS l)) ∧ (∀ l, (c.condE l).Holds (CE l))))

/-- Maximum constant appearing in an acceptance condition. -/
def AccCond.maxConst {aS aE B : ℕ} (c : AccCond aS aE B) : ℕ :=
  max (Finset.univ.sup fun l => (c.condS l).bound) (Finset.univ.sup fun l => (c.condE l).bound)

theorem AccCond.maxConst_le_iff {aS aE B k : ℕ} (c : AccCond aS aE B) :
    c.maxConst ≤ k ↔
      (∀ l : Loc aS B, (c.condS l).bound ≤ k) ∧ (∀ l : Loc aE B, (c.condE l).bound ≤ k) := by
  unfold AccCond.maxConst
  simp only [max_le_iff, Finset.sup_le_iff, Finset.mem_univ, true_implies]

/-- A parametrised vector game on alphabet `(aS, aE)` with location cap `B` and finite winning
condition `winCond`. -/
structure VectorGame (aS aE B : ℕ) : Type where
  /-- Finite list of acceptance conditions whose disjunction defines System victory. -/
  winCond : List (AccCond aS aE B)

/-- Whether configuration `(CS, CE)` is winning for System in `G`. -/
def VectorGame.IsWinConf {aS aE B : ℕ} (G : VectorGame aS aE B)
    (CS : Conf aS B) (CE : Conf aE B) : Prop :=
  ∃ c ∈ G.winCond, c.Holds CS CE

theorem VectorGame.isWinConf_iff {aS aE B : ℕ} (G : VectorGame aS aE B)
    (CS : Conf aS B) (CE : Conf aE B) :
    G.IsWinConf CS CE ↔ ∃ c ∈ G.winCond, c.Holds CS CE := by rfl

instance instDecidableIsWinConf {aS aE B : ℕ} (G : VectorGame aS aE B)
    (CS : Conf aS B) (CE : Conf aE B) : Decidable (G.IsWinConf CS CE) :=
  inferInstanceAs (Decidable (∃ c ∈ G.winCond, c.Holds CS CE))

/-- Maximum constant appearing anywhere in `G.winCond`. -/
def VectorGame.maxConst {aS aE B : ℕ} (G : VectorGame aS aE B) : ℕ :=
  G.winCond.foldr (fun c m => max c.maxConst m) 0

theorem VectorGame.maxConst_eq {aS aE B : ℕ} (G : VectorGame aS aE B) :
    G.maxConst = G.winCond.foldr (fun c m => max c.maxConst m) 0 := by rfl

private lemma accCond_maxConst_le {aS aE B : ℕ} {G : VectorGame aS aE B} {c : AccCond aS aE B}
    (hc : c ∈ G.winCond) : c.maxConst ≤ G.maxConst := by
  rcases G with ⟨l⟩
  change c ∈ l at hc
  change c.maxConst ≤ l.foldr (fun c m => max c.maxConst m) 0
  induction l with
  | nil => cases hc
  | cons c' ls ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

theorem VectorGame.isWinConf_congr_E {aS aE B : ℕ} (G : VectorGame aS aE B)
    {CS : Conf aS B} {CE₁ CE₂ : Conf aE B}
    (h : ∀ l : Loc aE B, min (G.maxConst + 1) (CE₁ l) = min (G.maxConst + 1) (CE₂ l)) :
    G.IsWinConf CS CE₁ ↔ G.IsWinConf CS CE₂ := by
  refine exists_congr fun c => and_congr_right fun hc => ?_
  have hmc : c.maxConst ≤ G.maxConst := accCond_maxConst_le hc
  refine and_congr_right fun _ => forall_congr' fun l => ?_
  have hbl : (c.condE l).bound ≤ G.maxConst :=
    ((Finset.le_sup (f := fun l => (c.condE l).bound) (Finset.mem_univ l)).trans
      (le_max_right _ _)).trans hmc
  have hl := h l
  by_cases hlt : CE₁ l < G.maxConst + 1
  · have heq : CE₁ l = CE₂ l := by omega
    rw [heq]
  · exact IndCond.holds_congr_of_gt hbl (by omega) (by omega)

theorem VectorGame.isWinConf_congr_S {aS aE B : ℕ} (G : VectorGame aS aE B)
    {CS₁ CS₂ : Conf aS B} {CE : Conf aE B}
    (h : ∀ l : Loc aS B, min (G.maxConst + 1) (CS₁ l) = min (G.maxConst + 1) (CS₂ l)) :
    G.IsWinConf CS₁ CE ↔ G.IsWinConf CS₂ CE := by
  refine exists_congr fun c => and_congr_right fun hc => ?_
  have hmc : c.maxConst ≤ G.maxConst := accCond_maxConst_le hc
  refine and_congr_left fun _ => forall_congr' fun l => ?_
  have hbl : (c.condS l).bound ≤ G.maxConst :=
    ((Finset.le_sup (f := fun l => (c.condS l).bound) (Finset.mem_univ l)).trans
      (le_max_left _ _)).trans hmc
  have hl := h l
  by_cases hlt : CS₁ l < G.maxConst + 1
  · have heq : CS₁ l = CS₂ l := by omega
    rw [heq]
  · exact IndCond.holds_congr_of_gt hbl (by omega) (by omega)

theorem VectorGame.isWinConf_addPebble_E {aS aE B : ℕ} (G : VectorGame aS aE B)
    {CS : Conf aS B} {CE : Conf aE B} {l : Loc aE B} (hge : G.maxConst + 1 ≤ CE l) :
    G.IsWinConf CS (addPebble CE l) ↔ G.IsWinConf CS CE := by
  refine G.isWinConf_congr_E fun l' => ?_
  by_cases h : l' = l
  · subst h; simp only [addPebble, ite_true]; omega
  · simp only [addPebble, ite_eq_right h, add_zero]

/-! ### Positional strategies, alternating plays, and determinacy -/

/-- A positional strategy for System in a vector game. -/
structure VecStratS (aS aE B : ℕ) : Type where
  /-- Move function returning the next S-configuration. -/
  move : Conf aS B → Conf aE B → Conf aS B
  /-- Every move is reachable from the current S-configuration. -/
  reach : ∀ CS CE, Reach CS (move CS CE)

/-- A positional strategy for Environment in a vector game. -/
structure VecStratE (aS aE B : ℕ) : Type where
  /-- Move function returning the next E-configuration. -/
  move : Conf aS B → Conf aE B → Conf aE B
  /-- Every move is reachable from the current E-configuration. -/
  reach : ∀ CS CE, Reach CE (move CS CE)

/-- One full E-then-S round of alternating positional play starting from `(CS, CE)`. -/
def playRound {aS aE B : ℕ} (σS : VecStratS aS aE B) (σE : VecStratE aS aE B)
    (cfg : Conf aS B × Conf aE B) : Conf aS B × Conf aE B :=
  let CE' := σE.move cfg.1 cfg.2
  let CS' := σS.move cfg.1 CE'
  (CS', CE')

/-- Configuration reached after `k` alternating rounds starting from `(CS, CE)`. -/
def playIter {aS aE B : ℕ} (σS : VecStratS aS aE B) (σE : VecStratE aS aE B)
    (CS : Conf aS B) (CE : Conf aE B) : ℕ → Conf aS B × Conf aE B
  | 0 => (CS, CE)
  | k + 1 => playRound σS σE (playIter σS σE CS CE k)

theorem playRound_fixed_or_pot_lt {aS aE B : ℕ} (σS : VecStratS aS aE B) (σE : VecStratE aS aE B)
    (cfg : Conf aS B × Conf aE B) :
    playRound σS σE cfg = cfg ∨
      confPot (playRound σS σE cfg).1 + confPot (playRound σS σE cfg).2 <
        confPot cfg.1 + confPot cfg.2 := by
  dsimp only [playRound]
  have hE := σE.reach cfg.1 cfg.2
  have hS := σS.reach cfg.1 (σE.move cfg.1 cfg.2)
  by_cases heE : cfg.2 = σE.move cfg.1 cfg.2
  · by_cases heS : cfg.1 = σS.move cfg.1 (σE.move cfg.1 cfg.2)
    · left; exact Prod.ext heS.symm heE.symm
    · right
      have hltS := hS.pot_lt_of_ne heS
      have hleE := hE.pot_le
      omega
  · right
    have hltE := hE.pot_lt_of_ne heE
    have hleS := hS.pot_le
    omega

theorem playRound_pot_le {aS aE B : ℕ} (σS : VecStratS aS aE B) (σE : VecStratE aS aE B)
    (cfg : Conf aS B × Conf aE B) :
    confPot (playRound σS σE cfg).1 + confPot (playRound σS σE cfg).2 ≤
      confPot cfg.1 + confPot cfg.2 := by
  rcases playRound_fixed_or_pot_lt σS σE cfg with h | h
  · rw [h]
  · exact Nat.le_of_lt h

theorem playIter_stabilizes {aS aE B : ℕ} (σS : VecStratS aS aE B) (σE : VecStratE aS aE B)
    (CS : Conf aS B) (CE : Conf aE B) :
    ∀ k ≥ confPot CS + confPot CE,
      playIter σS σE CS CE k = playIter σS σE CS CE (confPot CS + confPot CE) := by
  suffices hfix : playRound σS σE (playIter σS σE CS CE (confPot CS + confPot CE)) =
      playIter σS σE CS CE (confPot CS + confPot CE) by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero => rfl
    | succ m ih =>
      change playRound σS σE (playIter σS σE CS CE (confPot CS + confPot CE + m)) = _
      rw [ih (by omega), hfix]
  have hdrop : ∀ j, (∀ i < j, playRound σS σE (playIter σS σE CS CE i) ≠ playIter σS σE CS CE i) →
      confPot (playIter σS σE CS CE j).1 + confPot (playIter σS σE CS CE j).2 + j ≤
        confPot CS + confPot CE := by
    intro j
    induction j with
    | zero => intro _; simp [playIter]
    | succ j ih =>
      intro hno
      have hprev := ih fun i hi => hno i (Nat.lt_succ_of_lt hi)
      have hstep := playRound_fixed_or_pot_lt σS σE (playIter σS σE CS CE j)
      have hne := hno j (Nat.lt_succ_self j)
      rcases hstep with heq | hlt
      · exact absurd heq hne
      · change confPot (playRound σS σE (playIter σS σE CS CE j)).1 +
          confPot (playRound σS σE (playIter σS σE CS CE j)).2 + (j + 1) ≤ _
        omega
  by_contra hne
  have hno : ∀ i ≤ confPot CS + confPot CE,
      playRound σS σE (playIter σS σE CS CE i) ≠ playIter σS σE CS CE i := by
    intro i hi heq
    have hconst : ∀ m, playIter σS σE CS CE (i + m) = playIter σS σE CS CE i := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        change playRound σS σE (playIter σS σE CS CE (i + m)) = _
        rw [ih, heq]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hi
    rw [hm, hconst m] at hne
    exact hne heq
  have hbd := hdrop (confPot CS + confPot CE + 1) (fun i hi => hno i (Nat.lt_succ_iff.mp hi))
  omega

/-- Final stabilized configuration of alternating positional play starting from `(CS, CE)`. -/
def finalConf {aS aE B : ℕ} (σS : VecStratS aS aE B) (σE : VecStratE aS aE B)
    (CS : Conf aS B) (CE : Conf aE B) : Conf aS B × Conf aE B :=
  playIter σS σE CS CE (confPot CS + confPot CE)

theorem finalConf_step {aS aE B : ℕ} (σS : VecStratS aS aE B) (σE : VecStratE aS aE B)
    (CS : Conf aS B) (CE : Conf aE B) :
    finalConf σS σE CS CE =
      finalConf σS σE (playRound σS σE (CS, CE)).1 (playRound σS σE (CS, CE)).2 := by
  unfold finalConf
  have hshift : ∀ k, playIter σS σE (playRound σS σE (CS, CE)).1 (playRound σS σE (CS, CE)).2 k =
      playIter σS σE CS CE (k + 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change playRound σS σE _ = playRound σS σE _
      rw [ih]
  rw [hshift]
  have h1 := playIter_stabilizes σS σE CS CE (confPot CS + confPot CE + 1) (by omega)
  have hle := playRound_pot_le σS σE (CS, CE)
  by_cases hlt : confPot (playRound σS σE (CS, CE)).1 +
      confPot (playRound σS σE (CS, CE)).2 + 1 ≥ confPot CS + confPot CE
  · exact (playIter_stabilizes σS σE CS CE _ hlt).symm
  · have h2 := playIter_stabilizes σS σE
      (playRound σS σE (CS, CE)).1 (playRound σS σE (CS, CE)).2
      (confPot CS + confPot CE) (by omega)
    rw [hshift, h1] at h2
    rw [← hshift, ← h2]

/-- System wins the vector game `G` with `(nS, nE)` pebbles. -/
def VectorGame.SystemWins {aS aE B : ℕ} (G : VectorGame aS aE B) (nS nE : ℕ) : Prop :=
  ∃ σS : VecStratS aS aE B, ∀ σE : VecStratE aS aE B,
    G.IsWinConf
      (finalConf σS σE (initConf aS B nS) (initConf aE B nE)).1
      (finalConf σS σE (initConf aS B nS) (initConf aE B nE)).2

/-- Environment wins the vector game `G` with `(nS, nE)` pebbles. -/
def VectorGame.EnvWins {aS aE B : ℕ} (G : VectorGame aS aE B) (nS nE : ℕ) : Prop :=
  ∃ σE : VecStratE aS aE B, ∀ σS : VecStratS aS aE B,
    ¬ G.IsWinConf
      (finalConf σS σE (initConf aS B nS) (initConf aE B nE)).1
      (finalConf σS σE (initConf aS B nS) (initConf aE B nE)).2

/-! ### Backward-induction winning predicates (`winSEturn`, `winSSturn`) -/

/-- Gas-indexed backward-induction pair `(WinS_Eturn, WinS_Sturn)` on `(CS, CE)`. -/
def winPairAt {aS aE B : ℕ} (G : VectorGame aS aE B) :
    ℕ → Conf aS B → Conf aE B → Prop × Prop
  | 0, CS, CE => (G.IsWinConf CS CE, G.IsWinConf CS CE)
  | k + 1, CS, CE =>
    let sStr := ∃ CS' : Conf aS B, Reach CS CS' ∧ CS' ≠ CS ∧ (winPairAt G k CS' CE).1
    let eSafe := ∀ CE' : Conf aE B, Reach CE CE' → CE' ≠ CE → (winPairAt G k CS CE').2
    (eSafe ∧ (sStr ∨ G.IsWinConf CS CE), sStr ∨ (eSafe ∧ G.IsWinConf CS CE))

theorem winPairAt_zero_fst {aS aE B : ℕ} (G : VectorGame aS aE B)
    (CS : Conf aS B) (CE : Conf aE B) :
    (winPairAt G 0 CS CE).1 ↔ G.IsWinConf CS CE := by rfl

theorem winPairAt_zero_snd {aS aE B : ℕ} (G : VectorGame aS aE B)
    (CS : Conf aS B) (CE : Conf aE B) :
    (winPairAt G 0 CS CE).2 ↔ G.IsWinConf CS CE := by rfl

theorem winPairAt_succ_fst {aS aE B : ℕ} (G : VectorGame aS aE B)
    (k : ℕ) (CS : Conf aS B) (CE : Conf aE B) :
    (winPairAt G (k + 1) CS CE).1 ↔
      (∀ CE' : Conf aE B, Reach CE CE' → CE' ≠ CE → (winPairAt G k CS CE').2) ∧
        ((∃ CS' : Conf aS B, Reach CS CS' ∧ CS' ≠ CS ∧ (winPairAt G k CS' CE).1) ∨
          G.IsWinConf CS CE) := by rfl

theorem winPairAt_succ_snd {aS aE B : ℕ} (G : VectorGame aS aE B)
    (k : ℕ) (CS : Conf aS B) (CE : Conf aE B) :
    (winPairAt G (k + 1) CS CE).2 ↔
      (∃ CS' : Conf aS B, Reach CS CS' ∧ CS' ≠ CS ∧ (winPairAt G k CS' CE).1) ∨
        ((∀ CE' : Conf aE B, Reach CE CE' → CE' ≠ CE → (winPairAt G k CS CE').2) ∧
          G.IsWinConf CS CE) := by rfl

/-- `winPairAt` stabilizes as soon as the gas `k` reaches `confPot CS + confPot CE`. -/
theorem winPairAt_stable {aS aE B : ℕ} (G : VectorGame aS aE B) :
    ∀ n (CS : Conf aS B) (CE : Conf aE B), confPot CS + confPot CE ≤ n →
      ∀ k, n ≤ k →
        ((winPairAt G k CS CE).1 ↔ (winPairAt G n CS CE).1) ∧
        ((winPairAt G k CS CE).2 ↔ (winPairAt G n CS CE).2) := by
  intro n
  induction n with
  | zero =>
    intro CS CE hpot k _
    have h0S : confPot CS = 0 := by omega
    have h0E : confPot CE = 0 := by omega
    cases k with
    | zero => exact ⟨Iff.rfl, Iff.rfl⟩
    | succ k =>
      have hnoS : ¬ ∃ CS', Reach CS CS' ∧ CS' ≠ CS ∧ (winPairAt G k CS' CE).1 := by
        rintro ⟨CS', hR, hne, _⟩
        have := hR.pot_lt_of_ne hne.symm
        omega
      have hallE : ∀ CE', Reach CE CE' → CE' ≠ CE → (winPairAt G k CS CE').2 := by
        intro CE' hR hne
        have := hR.pot_lt_of_ne hne.symm
        omega
      simp only [winPairAt, hnoS, false_or]
      exact ⟨and_iff_right hallE, and_iff_right hallE⟩
  | succ n ih =>
    intro CS CE hpot k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hsucc : n + 1 + m = (n + m) + 1 := by omega
    rw [hsucc]
    have hS : (∃ CS', Reach CS CS' ∧ CS' ≠ CS ∧ (winPairAt G (n + m) CS' CE).1) ↔
        (∃ CS', Reach CS CS' ∧ CS' ≠ CS ∧ (winPairAt G n CS' CE).1) := by
      refine exists_congr fun CS' => and_congr_right fun hR => and_congr_right fun hne => ?_
      have hlt : confPot CS' + confPot CE ≤ n := by
        have := hR.pot_lt_of_ne hne.symm; omega
      exact (ih CS' CE hlt (n + m) (by omega)).1
    have hE : (∀ CE', Reach CE CE' → CE' ≠ CE → (winPairAt G (n + m) CS CE').2) ↔
        (∀ CE', Reach CE CE' → CE' ≠ CE → (winPairAt G n CS CE').2) := by
      refine forall_congr' fun CE' => forall_congr' fun hR => forall_congr' fun hne => ?_
      have hlt : confPot CS + confPot CE' ≤ n := by
        have := hR.pot_lt_of_ne hne.symm; omega
      exact (ih CS CE' hlt (n + m) (by omega)).2
    exact ⟨by simp only [winPairAt, hS, hE], by simp only [winPairAt, hS, hE]⟩

/-- System wins from `(CS, CE)` with Environment to move. -/
def winSEturn {aS aE B : ℕ} (G : VectorGame aS aE B) (CS : Conf aS B) (CE : Conf aE B) : Prop :=
  (winPairAt G (confPot CS + confPot CE) CS CE).1

/-- System wins from `(CS, CE)` with System to move. -/
def winSSturn {aS aE B : ℕ} (G : VectorGame aS aE B) (CS : Conf aS B) (CE : Conf aE B) : Prop :=
  (winPairAt G (confPot CS + confPot CE) CS CE).2

/-- Configuration `(CS, CE)` is E-safe: every strict E-move leaves System winning at S's turn. -/
def eSafe {aS aE B : ℕ} (G : VectorGame aS aE B) (CS : Conf aS B) (CE : Conf aE B) : Prop :=
  ∀ CE' : Conf aE B, Reach CE CE' → CE' ≠ CE → winSSturn G CS CE'

/-- Characterization of `eSafe`. -/
theorem eSafe_iff {aS aE B : ℕ} (G : VectorGame aS aE B) (CS : Conf aS B) (CE : Conf aE B) :
    eSafe G CS CE ↔ ∀ CE' : Conf aE B, Reach CE CE' → CE' ≠ CE → winSSturn G CS CE' := by
  rfl

theorem winSEturn_eq_of_le {aS aE B : ℕ} (G : VectorGame aS aE B)
    {CS : Conf aS B} {CE : Conf aE B} {k : ℕ} (hk : confPot CS + confPot CE ≤ k) :
    (winPairAt G k CS CE).1 ↔ winSEturn G CS CE :=
  (winPairAt_stable G (confPot CS + confPot CE) CS CE le_rfl k hk).1

theorem winSSturn_eq_of_le {aS aE B : ℕ} (G : VectorGame aS aE B)
    {CS : Conf aS B} {CE : Conf aE B} {k : ℕ} (hk : confPot CS + confPot CE ≤ k) :
    (winPairAt G k CS CE).2 ↔ winSSturn G CS CE :=
  (winPairAt_stable G (confPot CS + confPot CE) CS CE le_rfl k hk).2

theorem winSEturn_unfold {aS aE B : ℕ} (G : VectorGame aS aE B) (CS : Conf aS B) (CE : Conf aE B) :
    winSEturn G CS CE ↔
      eSafe G CS CE ∧ ((∃ CS', Reach CS CS' ∧ CS' ≠ CS ∧ winSEturn G CS' CE) ∨
        G.IsWinConf CS CE) := by
  have h1 := (winSEturn_eq_of_le G (CS := CS) (CE := CE)
    (k := confPot CS + confPot CE + 1) (by omega)).symm
  rw [h1]
  simp only [winPairAt]
  refine and_congr ?_ (or_congr_left ?_)
  · refine forall_congr' fun CE' => forall_congr' fun hR => forall_congr' fun hne => ?_
    have hlt := hR.pot_lt_of_ne hne.symm
    exact winSSturn_eq_of_le G (by omega)
  · refine exists_congr fun CS' => and_congr_right fun hR => and_congr_right fun hne => ?_
    have hlt := hR.pot_lt_of_ne hne.symm
    exact winSEturn_eq_of_le G (by omega)

theorem winSSturn_unfold {aS aE B : ℕ} (G : VectorGame aS aE B) (CS : Conf aS B) (CE : Conf aE B) :
    winSSturn G CS CE ↔
      (∃ CS', Reach CS CS' ∧ CS' ≠ CS ∧ winSEturn G CS' CE) ∨
        (eSafe G CS CE ∧ G.IsWinConf CS CE) := by
  have h1 := (winSSturn_eq_of_le G (CS := CS) (CE := CE)
    (k := confPot CS + confPot CE + 1) (by omega)).symm
  rw [h1]
  simp only [winPairAt]
  refine or_congr ?_ (and_congr_left fun _ => ?_)
  · refine exists_congr fun CS' => and_congr_right fun hR => and_congr_right fun hne => ?_
    have hlt := hR.pot_lt_of_ne hne.symm
    exact winSEturn_eq_of_le G (by omega)
  · refine forall_congr' fun CE' => forall_congr' fun hR => forall_congr' fun hne => ?_
    have hlt := hR.pot_lt_of_ne hne.symm
    exact winSSturn_eq_of_le G (by omega)

/-- Exact one-step characterization of `winSEturn`: `CS` is E-safe at `CE`, and can reach an
E-safe winning S-configuration at `CE`. -/
theorem winSEturn_iff {aS aE B : ℕ} (G : VectorGame aS aE B) (CS : Conf aS B) (CE : Conf aE B) :
    winSEturn G CS CE ↔
      eSafe G CS CE ∧ ∃ CS', Reach CS CS' ∧ eSafe G CS' CE ∧ G.IsWinConf CS' CE := by
  induction hp : confPot CS using Nat.strong_induction_on generalizing CS with
  | _ n ih =>
    rw [winSEturn_unfold]
    refine and_congr_right fun hsafe => ⟨?_, ?_⟩
    · rintro (⟨CS₁, hR, hne, hW⟩ | hwin)
      · have hlt : confPot CS₁ < n := hp ▸ hR.pot_lt_of_ne hne.symm
        obtain ⟨_, CS', hR', hsafe', hwin'⟩ := (ih (confPot CS₁) hlt CS₁ rfl).mp hW
        exact ⟨CS', hR.trans hR', hsafe', hwin'⟩
      · exact ⟨CS, Reach.refl CS, hsafe, hwin⟩
    · rintro ⟨CS', hR, hsafe', hwin'⟩
      by_cases heq : CS' = CS
      · subst heq; exact Or.inr hwin'
      · left
        refine ⟨CS', hR, heq, ?_⟩
        rw [winSEturn_unfold]
        exact ⟨hsafe', Or.inr hwin'⟩

/-- Exact one-step characterization of `winSSturn`: `CS` can reach an E-safe winning
S-configuration at `CE`. -/
theorem winSSturn_iff {aS aE B : ℕ} (G : VectorGame aS aE B) (CS : Conf aS B) (CE : Conf aE B) :
    winSSturn G CS CE ↔ ∃ CS', Reach CS CS' ∧ eSafe G CS' CE ∧ G.IsWinConf CS' CE := by
  rw [winSSturn_unfold]
  constructor
  · rintro (⟨CS₁, hR, _, hW⟩ | ⟨hsafe, hwin⟩)
    · obtain ⟨_, CS', hR', hsafe', hwin'⟩ := (winSEturn_iff G CS₁ CE).mp hW
      exact ⟨CS', hR.trans hR', hsafe', hwin'⟩
    · exact ⟨CS, Reach.refl CS, hsafe, hwin⟩
  · rintro ⟨CS', hR, hsafe', hwin'⟩
    by_cases heq : CS' = CS
    · subst heq; exact Or.inr ⟨hsafe', hwin'⟩
    · left
      refine ⟨CS', hR, heq,
        (winSEturn_iff G CS' CE).mpr ⟨hsafe', CS', Reach.refl _, hsafe', hwin'⟩⟩

theorem winSSturn_of_reach_left {aS aE B : ℕ} (G : VectorGame aS aE B)
    {CS₁ CS₂ : Conf aS B} {CE : Conf aE B} (hR : Reach CS₁ CS₂) (hW : winSSturn G CS₂ CE) :
    winSSturn G CS₁ CE := by
  obtain ⟨CS', hR', hsafe', hwin'⟩ := (winSSturn_iff G CS₂ CE).mp hW
  exact (winSSturn_iff G CS₁ CE).mpr ⟨CS', hR.trans hR', hsafe', hwin'⟩

theorem winSSturn_of_winSEturn {aS aE B : ℕ} (G : VectorGame aS aE B)
    {CS : Conf aS B} {CE : Conf aE B} (hW : winSEturn G CS CE) :
    winSSturn G CS CE :=
  (winSSturn_iff G CS CE).mpr ((winSEturn_iff G CS CE).mp hW).2

/-- Optimal positional System strategy extracted from `winSSturn`. -/
private noncomputable def optStratS {aS aE B : ℕ} (G : VectorGame aS aE B) : VecStratS aS aE B := by
  classical
  refine ⟨fun CS CE =>
    if h : eSafe G CS CE ∧ G.IsWinConf CS CE then CS
    else if h' : ∃ CS', Reach CS CS' ∧ eSafe G CS' CE ∧ G.IsWinConf CS' CE then h'.choose
    else CS, ?_⟩
  intro CS CE
  split_ifs with h h'
  · exact Reach.refl CS
  · exact h'.choose_spec.1
  · exact Reach.refl CS

/-- Optimal positional Environment strategy extracted from `¬ winSEturn`. -/
private noncomputable def optStratE {aS aE B : ℕ} (G : VectorGame aS aE B) : VecStratE aS aE B := by
  classical
  refine ⟨fun CS CE =>
    if h : ∃ CE', Reach CE CE' ∧ CE' ≠ CE ∧ ¬ winSSturn G CS CE' then h.choose else CE, ?_⟩
  intro CS CE
  split_ifs with h
  · exact h.choose_spec.1
  · exact Reach.refl CE

private theorem optStratS_wins {aS aE B : ℕ} (G : VectorGame aS aE B)
    (σE : VecStratE aS aE B) :
    ∀ k (CS : Conf aS B) (CE : Conf aE B), confPot CS + confPot CE ≤ k →
      winSEturn G CS CE →
      G.IsWinConf (finalConf (optStratS G) σE CS CE).1 (finalConf (optStratS G) σE CS CE).2 := by
  intro k
  induction k with
  | zero =>
    intro CS CE hpot hW
    have h0S : confPot CS = 0 := by omega
    have h0E : confPot CE = 0 := by omega
    have hcfg : finalConf (optStratS G) σE CS CE = (CS, CE) := by
      simp [finalConf, h0S, h0E, playIter]
    rw [hcfg]
    obtain ⟨_, CS', hR', _, hwin'⟩ := (winSEturn_iff G CS CE).mp hW
    have heq : CS' = CS := by
      by_contra hne
      have := hR'.pot_lt_of_ne (Ne.symm hne)
      omega
    rwa [← heq]
  | succ k ih =>
    intro CS CE hpot hW
    have hstep := finalConf_step (optStratS G) σE CS CE
    let CE' := σE.move CS CE
    let CS' := (optStratS G).move CS CE'
    have hRE : Reach CE CE' := σE.reach CS CE
    have hW_S : winSSturn G CS CE' := by
      by_cases hEqE : CE' = CE
      · rw [hEqE]; exact winSSturn_of_winSEturn G hW
      · exact ((winSEturn_iff G CS CE).mp hW).1 CE' hRE hEqE
    have hCS'_spec : eSafe G CS' CE' ∧ G.IsWinConf CS' CE' := by
      classical
      have hex : ∃ C, Reach CS C ∧ eSafe G C CE' ∧ G.IsWinConf C CE' :=
        (winSSturn_iff G CS CE').mp hW_S
      by_cases h1 : eSafe G CS CE' ∧ G.IsWinConf CS CE'
      · have hmv : CS' = CS := by dsimp only [CS', optStratS]; exact dite_eq_left h1
        rwa [hmv]
      · have hmv : CS' = hex.choose := by
          dsimp only [CS', optStratS]
          rw [dite_eq_right h1, dite_eq_left hex]
        rw [hmv]; exact hex.choose_spec.2
    have hW' : winSEturn G CS' CE' :=
      (winSEturn_iff G CS' CE').mpr ⟨hCS'_spec.1, CS', Reach.refl _, hCS'_spec.1, hCS'_spec.2⟩
    rcases playRound_fixed_or_pot_lt (optStratS G) σE (CS, CE) with hfix | hlt
    · have hfixed : finalConf (optStratS G) σE CS CE = (CS, CE) := by
        unfold finalConf
        suffices ∀ m, playIter (optStratS G) σE CS CE m = (CS, CE) from this _
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          change playRound (optStratS G) σE (playIter (optStratS G) σE CS CE m) = (CS, CE)
          rw [ihm, hfix]
      rw [hfixed]
      have hCEeq : CE' = CE := congrArg Prod.snd hfix
      have hCSeq : CS' = CS := congrArg Prod.fst hfix
      rw [← hCSeq, ← hCEeq]
      exact hCS'_spec.2
    · rw [hstep]
      have hlt' : confPot CS' + confPot CE' < confPot CS + confPot CE := hlt
      exact ih CS' CE' (by omega) hW'

private theorem optStratE_wins {aS aE B : ℕ} (G : VectorGame aS aE B)
    (σS : VecStratS aS aE B) :
    ∀ k (CS : Conf aS B) (CE : Conf aE B), confPot CS + confPot CE ≤ k →
      ¬ winSEturn G CS CE →
      ¬ G.IsWinConf (finalConf σS (optStratE G) CS CE).1
          (finalConf σS (optStratE G) CS CE).2 := by
  intro k
  induction k with
  | zero =>
    intro CS CE hpot hL
    have h0S : confPot CS = 0 := by omega
    have h0E : confPot CE = 0 := by omega
    have hcfg : finalConf σS (optStratE G) CS CE = (CS, CE) := by
      simp [finalConf, h0S, h0E, playIter]
    rw [hcfg]
    intro hwin
    apply hL
    have hsafe : eSafe G CS CE := by
      intro CE' hR hne
      have := hR.pot_lt_of_ne (Ne.symm hne)
      omega
    exact (winSEturn_iff G CS CE).mpr ⟨hsafe, CS, Reach.refl _, hsafe, hwin⟩
  | succ k ih =>
    intro CS CE hpot hL
    have hstep := finalConf_step σS (optStratE G) CS CE
    let CE' := (optStratE G).move CS CE
    let CS' := σS.move CS CE'
    have hRS : Reach CS CS' := σS.reach CS CE'
    have hnotS : ¬ winSSturn G CS CE' := by
      classical
      dsimp only [CE', optStratE]
      split_ifs with h
      · exact h.choose_spec.2.2
      · intro hW
        apply hL
        have hsafe : eSafe G CS CE := by
          intro CE₁ hR₁ hne₁
          by_contra hnot
          exact h ⟨CE₁, hR₁, hne₁, hnot⟩
        exact (winSEturn_iff G CS CE).mpr ⟨hsafe, (winSSturn_iff G CS CE).mp hW⟩
    have hnotS' : ¬ winSSturn G CS' CE' := fun hW =>
      hnotS (winSSturn_of_reach_left G hRS hW)
    have hL' : ¬ winSEturn G CS' CE' := fun hW =>
      hnotS' (winSSturn_of_winSEturn G hW)
    rcases playRound_fixed_or_pot_lt σS (optStratE G) (CS, CE) with hfix | hlt
    · have hfixed : finalConf σS (optStratE G) CS CE = (CS, CE) := by
        unfold finalConf
        suffices ∀ m, playIter σS (optStratE G) CS CE m = (CS, CE) from this _
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          change playRound σS (optStratE G) (playIter σS (optStratE G) CS CE m) = (CS, CE)
          rw [ihm, hfix]
      rw [hfixed]
      have hCEeq : CE' = CE := congrArg Prod.snd hfix
      intro hwin
      apply hnotS
      rw [hCEeq]
      have hsafe : eSafe G CS CE := by
        classical
        intro CE₁ hR₁ hne₁
        by_contra hnot
        have hex : ∃ C, Reach CE C ∧ C ≠ CE ∧ ¬ winSSturn G CS C := ⟨CE₁, hR₁, hne₁, hnot⟩
        have hmove : CE' = hex.choose := by
          dsimp only [CE', optStratE]
          exact dite_eq_left hex
        exact hex.choose_spec.2.1 (hmove.symm.trans hCEeq)
      exact (winSSturn_iff G CS CE).mpr ⟨CS, Reach.refl _, hsafe, hwin⟩
    · rw [hstep]
      have hlt' : confPot CS' + confPot CE' < confPot CS + confPot CE := hlt
      exact ih CS' CE' (by omega) hL'

/-- System wins `G` with `(nS, nE)` pebbles iff `winSEturn` holds at the initial configuration. -/
theorem systemWins_iff_winSEturn {aS aE B : ℕ} (G : VectorGame aS aE B) (nS nE : ℕ) :
    G.SystemWins nS nE ↔ winSEturn G (initConf aS B nS) (initConf aE B nE) := by
  constructor
  · rintro ⟨σS, hS⟩
    by_contra hL
    exact optStratE_wins G σS _ _ _ le_rfl hL (hS (optStratE G))
  · intro hW
    exact ⟨optStratS G, fun σE => optStratS_wins G σE _ _ _ le_rfl hW⟩

/-- Environment wins `G` with `(nS, nE)` pebbles iff `¬ winSEturn` at the initial configuration. -/
theorem envWins_iff_not_winSEturn {aS aE B : ℕ} (G : VectorGame aS aE B) (nS nE : ℕ) :
    G.EnvWins nS nE ↔ ¬ winSEturn G (initConf aS B nS) (initConf aE B nE) := by
  constructor
  · rintro ⟨σE, hE⟩ hW
    exact hE (optStratS G) (optStratS_wins G σE _ _ _ le_rfl hW)
  · intro hL
    exact ⟨optStratE G, fun σS => optStratE_wins G σS _ _ _ le_rfl hL⟩

/-- Parametrised vector games are determined. -/
theorem vectorGame_determined {aS aE B : ℕ} (G : VectorGame aS aE B) (nS nE : ℕ) :
    G.SystemWins nS nE ∨ G.EnvWins nS nE := by
  rw [systemWins_iff_winSEturn, envWins_iff_not_winSEturn]
  exact Classical.em _

end Papers.arxiv_2307_04499
