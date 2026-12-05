module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Boigelot, Pascal Fontaine, Baptiste
   Vergain, "First-Order Quantification over Automata", arXiv:2306.04210,
   https://arxiv.org/abs/2306.04210. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.EpsilonNA.Basic
public import Cslib.Computability.Automata.EpsilonNA.ThompsonConstruction
public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Computability.Languages.OmegaLanguage
public import Cslib.Computability.Languages.OmegaRegularLanguage
import Cslib.Computability.Languages.RegularLanguage
import Cslib.Foundations.Data.Nat.Segment
import Cslib.Foundations.Data.OmegaSequence.Flatten
import Cslib.Foundations.Data.OmegaSequence.InfOcc
import Cslib.Foundations.Semantics.LTS.Execution
import Mathlib.Data.Nat.Nth

/-!
# Büchi Automata with ε-Transitions, Ultimately Periodic Words, and Widgets

This module formalizes the infinite-word Büchi automata with `ε`-transitions from Section 2.2
(`main.tex:210-262`) of Boigelot, Fontaine, and Vergain (`arXiv:2306.04210`), built directly on
`Cslib.Automata.εNA`, `Cslib.Automata.NA.Buchi`, `Cslib.ωSequence`, and `Cslib.ωLanguage`.

## Main definitions

* `Papers.arxiv_2306_04210.omegaRepeat`: infinite repetition `v^ω` of a nonempty finite word `v`.
* `Papers.arxiv_2306_04210.IsUltimatelyPeriodic`: ultimately periodic `ω`-words `u · v^ω`.
* `Papers.arxiv_2306_04210.ReadsWord`: relation capturing when a sequence of `Option Symbol`
  transition labels (where `none` is `ε`) reads an infinite word `w : ωSequence Symbol`.
* `Papers.arxiv_2306_04210.εBuchi`: nondeterministic Büchi automaton with `ε`-transitions,
  extending `Cslib.Automata.εNA`.
* `Papers.arxiv_2306_04210.widgetOfFinAcc`: the Step 5 widget construction (`main.tex:774-788`)
  turning a finite-word `ε`-automaton into a Büchi `ε`-automaton accepting its `ω`-power.

## Main results

* `Papers.arxiv_2306_04210.εBuchi.language_isRegular`: every finite-state `εBuchi` recognizes an
  `ω`-regular language (`Cslib.ωLanguage.IsRegular`).
* `Papers.arxiv_2306_04210.eq_of_ultimatelyPeriodic_iff`: two `ω`-regular languages are equal iff
  they share the same ultimately periodic words (`main.tex:683-686, 912-914`).
* `Papers.arxiv_2306_04210.widgetOfFinAcc_language_eq`: the widget of a finite-word `ε`-automaton
  not accepting the empty word recognizes the `ω`-power of its language.
-/

public section

namespace Papers.arxiv_2306_04210

open Cslib Cslib.Automata Cslib.ωSequence Filter Set
open scoped Cslib.LTS Computability

private lemma length_reduceOption_le {α : Type*} (l : List (Option α)) :
    l.reduceOption.length ≤ l.length := by
  simpa [List.reduceOption] using List.length_filterMap_le id l

section PeriodicWords

variable {Symbol Symbol' : Type*}

/-- The periodic infinite word `v^ω` formed by repeating a nonempty finite word `v`. -/
def omegaRepeat (v : List Symbol) (hv : v ≠ []) : ωSequence Symbol :=
  fun n ↦ v[n % v.length]'(Nat.mod_lt n (List.length_pos_iff.mpr hv))

@[simp]
theorem omegaRepeat_get (v : List Symbol) (hv : v ≠ []) (n : ℕ) :
    omegaRepeat v hv n = v[n % v.length]'(Nat.mod_lt n (List.length_pos_iff.mpr hv)) := by
  simp [omegaRepeat]

/-- Shifting `omegaRepeat v hv` by `v.length` leaves it unchanged. -/
@[simp]
theorem drop_length_omegaRepeat (v : List Symbol) (hv : v ≠ []) :
    (omegaRepeat v hv).drop v.length = omegaRepeat v hv := by
  ext n
  simp [omegaRepeat, Nat.add_mod_left]

/-- Unrolling one copy of `v` from `omegaRepeat v hv`. -/
theorem omegaRepeat_eq_append (v : List Symbol) (hv : v ≠ []) :
    v ++ω omegaRepeat v hv = omegaRepeat v hv := by
  ext n
  by_cases hn : n < v.length
  · rw [get_append_left _ _ _ hn, omegaRepeat_get]
    congr 1
    exact (Nat.mod_eq_of_lt hn).symm
  · push Not at hn
    rw [get_append_right' hn, omegaRepeat_get, omegaRepeat_get]
    congr 1
    have hsub : n - v.length + v.length = n := Nat.sub_add_cancel hn
    conv_rhs => rw [← hsub, Nat.add_mod_right]

/-- Mapping a function over `omegaRepeat v hv` repeats `v.map f`. -/
theorem map_omegaRepeat (f : Symbol → Symbol') (v : List Symbol) (hv : v ≠ []) :
    (omegaRepeat v hv).map f = omegaRepeat (v.map f) (by simpa using hv) := by
  ext n
  simp [omegaRepeat]

/-- Repeating `v` is the same as flattening the constant sequence `const v`. -/
theorem omegaRepeat_eq_const_flatten [Inhabited Symbol] (v : List Symbol) (hv : v ≠ []) :
    omegaRepeat v hv = (ωSequence.const v).flatten := by
  have hpos : ∀ k : ℕ, 0 < ((ωSequence.const v) k).length := fun _ ↦
    List.length_pos_iff.mpr hv
  have hcum : ∀ k : ℕ, (ωSequence.const v).cumLen k = k * v.length := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp [cumLen_succ, ih, Nat.succ_mul]
  ext n
  have hlv : 0 < v.length := List.length_pos_iff.mpr hv
  have hdiv : n = (n / v.length) * v.length + n % v.length := (Nat.div_add_mod' n v.length).symm
  have hmod : n % v.length < ((ωSequence.const v) (n / v.length)).length := Nat.mod_lt n hlv
  conv_rhs => rw [hdiv, ← hcum (n / v.length)]
  rw [flatten_get_add _ hmod hpos]
  simp [omegaRepeat]

/-- An infinite word `w` is ultimately periodic if `w = u · v^ω` for some `u` and nonempty `v`. -/
def IsUltimatelyPeriodic (w : ωSequence Symbol) : Prop :=
  ∃ (u v : List Symbol) (hv : v ≠ []), w = u ++ω omegaRepeat v hv

/-- Unfolding characterization of `IsUltimatelyPeriodic`. -/
theorem isUltimatelyPeriodic_iff {w : ωSequence Symbol} :
    IsUltimatelyPeriodic w ↔ ∃ (u v : List Symbol) (hv : v ≠ []), w = u ++ω omegaRepeat v hv := by
  rfl

/-- Concatenating adjacent `extract` segments of an `ωSequence`. -/
theorem extract_append_extract (w : ωSequence Symbol) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    w.extract a b ++ w.extract b c = w.extract a c := by
  apply List.ext_getElem
  · simp only [List.length_append, length_extract]
    omega
  · intro j hj1 hj2
    rw [get_extract (by simp only [length_extract] at hj2; exact hj2)]
    by_cases hjb : j < (w.extract a b).length
    · rw [List.getElem_append_left hjb,
        get_extract (by simp only [length_extract] at hjb; exact hjb)]
    · push Not at hjb
      rw [List.getElem_append_right hjb]
      have hlen_ab : (w.extract a b).length = b - a := length_extract
      have hj' : j - (w.extract a b).length < c - b := by
        simp only [List.length_append, length_extract] at hj1
        omega
      rw [get_extract hj']
      congr 1
      omega

/-- Characterization of ultimate periodicity via an eventual period `p > 0`. -/
theorem isUltimatelyPeriodic_iff_exists_shift {w : ωSequence Symbol} :
    IsUltimatelyPeriodic w ↔ ∃ m p, 0 < p ∧ ∀ k ≥ m, w (k + p) = w k := by
  constructor
  · rintro ⟨u, v, hv, rfl⟩
    refine ⟨u.length, v.length, List.length_pos_iff.mpr hv, fun k hk ↦ ?_⟩
    have hk' : u.length ≤ k + v.length := Nat.le_trans hk (Nat.le_add_right k v.length)
    rw [get_append_right' hk', get_append_right' hk, omegaRepeat_get, omegaRepeat_get]
    congr 1
    have hsub : k + v.length - u.length = (k - u.length) + v.length := by omega
    rw [hsub, Nat.add_mod_right]
  · rintro ⟨m, p, hp, hper⟩
    have hv : w.extract m (m + p) ≠ [] := by
      rw [ne_eq, extract_eq_nil_iff]
      omega
    refine ⟨w.take m, w.extract m (m + p), hv, ?_⟩
    ext n
    by_cases hn : n < m
    · rw [get_append_left _ _ _ (by simpa using hn)]
      simp [take_get]
    · push Not at hn
      have hlen : (w.take m).length = m := length_take m w
      rw [get_append_right' (by omega), omegaRepeat_get]
      have hlen_ext : (w.extract m (m + p)).length = p := by simp
      have hmod_lt : (n - m) % p < p := Nat.mod_lt _ hp
      simp only [hlen, hlen_ext]
      rw [get_extract (by omega)]
      have hstep : ∀ q : ℕ, w (m + ((n - m) % p) + q * p) = w (m + (n - m) % p) := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          have hmul : (q + 1) * p = q * p + p := Nat.succ_mul q p
          calc
            w (m + (n - m) % p + (q + 1) * p)
              = w (m + (n - m) % p + q * p + p) := by congr 1; omega
            _ = w (m + (n - m) % p + q * p) := hper _ (by omega)
            _ = w (m + (n - m) % p) := ih
      have hdecomp : n = m + (n - m) % p + ((n - m) / p) * p := by
        have := Nat.div_add_mod' (n - m) p
        omega
      conv_lhs => rw [hdecomp]
      exact hstep ((n - m) / p)

/-- Image of an ultimately periodic word under a letter map is ultimately periodic. -/
theorem IsUltimatelyPeriodic.map {w : ωSequence Symbol} (h : IsUltimatelyPeriodic w)
    (f : Symbol → Symbol') : IsUltimatelyPeriodic (w.map f) := by
  rcases h with ⟨u, v, hv, rfl⟩
  exact ⟨u.map f, v.map f, by simpa using hv, by rw [map_append_ωSequence, map_omegaRepeat]⟩

/-- The `p`-fold repetition of a nonempty word `v` has the same `ω`-power as `v`. -/
theorem omegaRepeat_replicate_flatten (v : List Symbol) (hv : v ≠ []) {p : ℕ} (hp : 0 < p) :
    omegaRepeat (List.replicate p v).flatten (by
      intro h
      have hlen := congrArg List.length h
      simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
        List.length_nil] at hlen
      have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
      exact Nat.ne_of_gt (Nat.mul_pos hp hvpos) hlen) = omegaRepeat v hv := by
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  have hget : ∀ q k (hk : k < (List.replicate q v).flatten.length),
      (List.replicate q v).flatten[k] = v[k % v.length]'(Nat.mod_lt k hvpos) := by
    intro q
    induction q with
    | zero => intro k hk; simp at hk
    | succ q ih =>
      intro k hk
      simp only [List.replicate_succ, List.flatten_cons] at hk ⊢
      by_cases hkv : k < v.length
      · rw [List.getElem_append_left hkv]
        congr 1
        exact (Nat.mod_eq_of_lt hkv).symm
      · push Not at hkv
        rw [List.getElem_append_right hkv]
        have hk' : k - v.length < (List.replicate q v).flatten.length := by
          simp only [List.length_append] at hk
          omega
        rw [ih (k - v.length) hk']
        congr 1
        have hsub : k - v.length + v.length = k := Nat.sub_add_cancel hkv
        conv_rhs => rw [← hsub, Nat.add_mod_right]
  have hrep_len : (List.replicate p v).flatten.length = p * v.length := by
    simp [List.length_flatten, List.map_replicate, List.sum_replicate]
  ext n
  rw [omegaRepeat_get, omegaRepeat_get, hget]
  congr 1
  rw [hrep_len]
  exact Nat.mod_mul_left_mod n p v.length

end PeriodicWords

section ReadsWord

variable {Symbol Symbol' : Type*}

/-- `ReadsWord μs w` holds when the non-`none` (`some`) entries of `μs` occur infinitely often
and form the infinite word `w` in order. -/
@[expose] def ReadsWord (μs : ωSequence (Option Symbol)) (w : ωSequence Symbol) : Prop :=
  ∃ idx : ℕ → ℕ, StrictMono idx ∧ (∀ n, μs (idx n) = some (w n)) ∧
    (∀ m, (μs m).isSome → m ∈ Set.range idx)

/-- An `ε`-free transition label stream `w.map some` reads `w`. -/
theorem readsWord_map_some (w : ωSequence Symbol) : ReadsWord (w.map some) w :=
  ⟨id, strictMono_id, fun _ ↦ rfl, fun m _ ↦ ⟨m, rfl⟩⟩

/-- Two strictly monotone enumerations of the same set of indices coincide. -/
theorem strictMono_range_eq {f g : ℕ → ℕ} (hf : StrictMono f) (hg : StrictMono g)
    (hr : Set.range f = Set.range g) : f = g := by
  have hle : ∀ {a b : ℕ → ℕ}, StrictMono a → StrictMono b →
      (∀ n, a n ∈ Set.range b) → ∀ n, b n ≤ a n := by
    intro a b ha hb hsub n
    induction n with
    | zero =>
      obtain ⟨k, hk⟩ := hsub 0
      rw [← hk]
      exact hb.monotone (Nat.zero_le k)
    | succ n ih =>
      obtain ⟨k, hk⟩ := hsub (n + 1)
      have hlt : b n < b k := by
        rw [hk]
        exact lt_of_le_of_lt ih (ha (Nat.lt_succ_self n))
      have hnk : n < k := hb.lt_iff_lt.mp hlt
      rw [← hk]
      exact hb.monotone hnk
  funext n
  exact le_antisymm
    (hle hg hf (fun k ↦ by rw [hr]; exact ⟨k, rfl⟩) n)
    (hle hf hg (fun k ↦ by rw [← hr]; exact ⟨k, rfl⟩) n)

/-- The index sequence witnessing `ReadsWord μs w` is unique. -/
theorem readsWord_idx_unique {μs : ωSequence (Option Symbol)} {w₁ w₂ : ωSequence Symbol}
    {idx₁ idx₂ : ℕ → ℕ}
    (h₁ : StrictMono idx₁ ∧ (∀ n, μs (idx₁ n) = some (w₁ n)) ∧
      (∀ m, (μs m).isSome → m ∈ Set.range idx₁))
    (h₂ : StrictMono idx₂ ∧ (∀ n, μs (idx₂ n) = some (w₂ n)) ∧
      (∀ m, (μs m).isSome → m ∈ Set.range idx₂)) : idx₁ = idx₂ := by
  apply strictMono_range_eq h₁.1 h₂.1
  ext m
  constructor
  · rintro ⟨n, rfl⟩
    exact h₂.2.2 _ (by rw [h₁.2.1 n]; rfl)
  · rintro ⟨n, rfl⟩
    exact h₁.2.2 _ (by rw [h₂.2.1 n]; rfl)

/-- A label stream reads at most one infinite word. -/
theorem readsWord_unique {μs : ωSequence (Option Symbol)} {w₁ w₂ : ωSequence Symbol}
    (h₁ : ReadsWord μs w₁) (h₂ : ReadsWord μs w₂) : w₁ = w₂ := by
  rcases h₁ with ⟨idx₁, hm₁, hv₁, hr₁⟩
  rcases h₂ with ⟨idx₂, hm₂, hv₂, hr₂⟩
  have hidx : idx₁ = idx₂ := readsWord_idx_unique ⟨hm₁, hv₁, hr₁⟩ ⟨hm₂, hv₂, hr₂⟩
  subst hidx
  ext n
  have h := (hv₁ n).symm.trans (hv₂ n)
  exact Option.some.inj h

/-- Applying `Option.map f` to a label stream maps `f` across the read word. -/
theorem ReadsWord.map {μs : ωSequence (Option Symbol)} {w : ωSequence Symbol}
    (h : ReadsWord μs w) (f : Symbol → Symbol') :
    ReadsWord (μs.map (Option.map f)) (w.map f) := by
  rcases h with ⟨idx, hm, hv, hr⟩
  refine ⟨idx, hm, fun n ↦ by simp [hv n], fun m hsome ↦ ?_⟩
  apply hr m
  simpa using hsome

/-- Helper: every list `νs : List (Option Symbol)` has a strictly monotone index enumeration of its
`some` positions matching `νs.reduceOption`. -/
private lemma exists_idx_list (νs : List (Option Symbol)) :
    ∃ f : Fin νs.reduceOption.length → ℕ,
      (∀ i j, i < j → f i < f j) ∧
      (∀ i, f i < νs.length) ∧
      (∀ i, νs[f i]? = some (some (νs.reduceOption[i.1]))) ∧
      (∀ m, m < νs.length → (νs[m]?.bind id).isSome → ∃ i, f i = m) := by
  induction νs with
  | nil =>
    refine ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun m hm _ ↦ by simp at hm⟩
  | cons μ νs ih =>
    rcases ih with ⟨f, hfmono, hflt, hfval, hfmem⟩
    cases μ with
    | none =>
      have hred : (none :: νs).reduceOption = νs.reduceOption := rfl
      refine ⟨fun i ↦ f i + 1,
        fun i j hij ↦ Nat.add_lt_add_right (hfmono i j hij) 1,
        fun i ↦ Nat.add_lt_add_right (hflt i) 1,
        fun i ↦ hfval i, ?_⟩
      intro m hm hsome
      cases m with
      | zero => simp at hsome
      | succ m =>
        obtain ⟨i, hi⟩ := hfmem m (by simpa using hm) (by simpa using hsome)
        exact ⟨i, by dsimp; omega⟩
    | some a =>
      have hred : (some a :: νs).reduceOption = a :: νs.reduceOption := rfl
      have hlen : (some a :: νs).reduceOption.length = νs.reduceOption.length + 1 := by
        simp [hred]
      let g : Fin (some a :: νs).reduceOption.length → ℕ := fun i ↦
        if hi : i.1 = 0 then 0 else f ⟨i.1 - 1, by omega⟩ + 1
      refine ⟨g, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        dsimp [g]
        split_ifs with hi hj hj
        · omega
        · omega
        · omega
        · exact Nat.add_lt_add_right (hfmono ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ (by
            simp [Fin.lt_def]; omega)) 1
      · intro i
        dsimp [g]
        split_ifs with hi
        · simp
        · exact Nat.add_lt_add_right (hflt ⟨i.1 - 1, by omega⟩) 1
      · intro i
        dsimp [g]
        split_ifs with hi
        · rcases i with ⟨ival, hilt⟩
          simp only at hi
          subst hi
          rfl
        · rcases i with ⟨ival, hilt⟩
          simp only at hi
          rcases Nat.exists_eq_succ_of_ne_zero hi with ⟨k, rfl⟩
          exact hfval ⟨k, by omega⟩
      · intro m hm hsome
        cases m with
        | zero =>
          exact ⟨⟨0, by omega⟩, by simp [g]⟩
        | succ m =>
          obtain ⟨i, hi⟩ := hfmem m (by simpa using hm) (by simpa using hsome)
          refine ⟨⟨i.1 + 1, by omega⟩, ?_⟩
          simp [g, hi]

/-- Prepending a finite list of `Option Symbol` labels to a stream reading `w` reads
`νs.reduceOption ++ω w`. -/
theorem ReadsWord.append {νs : List (Option Symbol)} {μs : ωSequence (Option Symbol)}
    {w : ωSequence Symbol} (h : ReadsWord μs w) :
    ReadsWord (νs ++ω μs) (νs.reduceOption ++ω w) := by
  rcases exists_idx_list νs with ⟨f, hfmono, hflt, hfval, hfmem⟩
  rcases h with ⟨idx, hmono, hval, hrange⟩
  let g : ℕ → ℕ := fun n ↦
    if hn : n < νs.reduceOption.length then f ⟨n, hn⟩
    else νs.length + idx (n - νs.reduceOption.length)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro n₁ n₂ hlt
    dsimp [g]
    split_ifs with h₁ h₂ h₂
    · exact hfmono ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ hlt
    · exact lt_of_lt_of_le (hflt ⟨n₁, h₁⟩) (Nat.le_add_right _ _)
    · omega
    · exact Nat.add_lt_add_left (hmono (by omega)) _
  · intro n
    dsimp [g]
    split_ifs with hn
    · have hfl := hflt ⟨n, hn⟩
      rw [get_append_left _ _ _ hfl, get_append_left _ _ _ hn]
      have hv := hfval ⟨n, hn⟩
      rw [List.getElem?_eq_getElem hfl] at hv
      exact Option.some.inj hv
    · push Not at hn
      rw [get_append_right, get_append_right' hn]
      exact hval _
  · intro m hsome
    by_cases hm : m < νs.length
    · rw [get_append_left _ _ _ hm] at hsome
      have hbind : (νs[m]?.bind id).isSome := by
        rw [List.getElem?_eq_getElem hm]
        simpa using hsome
      obtain ⟨i, hi⟩ := hfmem m hm hbind
      exact ⟨i.1, by simp [g, i.2, hi]⟩
    · push Not at hm
      rw [get_append_right' hm] at hsome
      obtain ⟨k, hk⟩ := hrange (m - νs.length) hsome
      refine ⟨νs.reduceOption.length + k, ?_⟩
      simp [g, hk]
      omega

/-- Dropping the first `k` steps of a label stream reading `w` reads
`w.drop (μs.take k).reduceOption.length`. -/
theorem ReadsWord.drop_at {μs : ωSequence (Option Symbol)} {w : ωSequence Symbol}
    (h : ReadsWord μs w) (k : ℕ) :
    ReadsWord (μs.drop k) (w.drop (μs.take k).reduceOption.length) ∧
      (μs.take k).reduceOption = w.take (μs.take k).reduceOption.length := by
  rcases h with ⟨idx, hmono, hval, hrange⟩
  have hex : ∃ r, k ≤ idx r := ⟨k, hmono.id_le k⟩
  classical
  let r := Nat.find hex
  have hr_ge : k ≤ idx r := Nat.find_spec hex
  have hr_lt : ∀ n < r, idx n < k := fun n hn ↦ Nat.lt_of_not_ge (Nat.find_min hex hn)
  have h1 : ReadsWord (μs.drop k) (w.drop r) := by
    refine ⟨fun n ↦ idx (r + n) - k, ?_, ?_, ?_⟩
    · intro a b hab
      dsimp only
      have hlt : idx (r + a) < idx (r + b) := hmono (Nat.add_lt_add_left hab r)
      have hge : k ≤ idx (r + a) := le_trans hr_ge (hmono.monotone (Nat.le_add_right r a))
      omega
    · intro n
      dsimp only
      have hge : k ≤ idx (r + n) := le_trans hr_ge (hmono.monotone (Nat.le_add_right r n))
      rw [get_drop, Nat.add_sub_cancel' hge, hval (r + n), get_drop]
    · intro m hsome
      rw [get_drop] at hsome
      obtain ⟨n, hn⟩ := hrange (k + m) hsome
      have hnr : r ≤ n := by
        by_contra hlt
        push Not at hlt
        have := hr_lt n hlt
        omega
      refine ⟨n - r, ?_⟩
      dsimp only
      rw [Nat.add_sub_cancel' hnr, hn]
      omega
  have htake_eq : (μs.take k).reduceOption = w.take r := by
    have h2 : ReadsWord ((μs.take k) ++ω (μs.drop k)) ((μs.take k).reduceOption ++ω w.drop r) :=
      h1.append
    rw [append_take_drop] at h2
    have hw_eq : (μs.take k).reduceOption ++ω w.drop r = w :=
      readsWord_unique h2 ⟨idx, hmono, hval, hrange⟩
    have hlen_r : (μs.take k).reduceOption.length = r := by
      rcases exists_idx_list (μs.take k) with ⟨f, hfmono, hflt, hfval, hfmem⟩
      have hsub1 : ∀ i : Fin (μs.take k).reduceOption.length, ∃ n < r, idx n = f i := by
        intro i
        have hfl := hflt i
        rw [length_take] at hfl
        have hfi : μs (f i) = some ((μs.take k).reduceOption[i]) := by
          have hv := hfval i
          rw [List.getElem?_eq_getElem (by rw [length_take]; exact hfl), take_get] at hv
          exact Option.some.inj hv
        obtain ⟨n, hn⟩ := hrange (f i) (by rw [hfi]; rfl)
        refine ⟨n, ?_, hn⟩
        by_contra hge
        push Not at hge
        have : k ≤ idx n := le_trans hr_ge (hmono.monotone hge)
        omega
      have hsub2 : ∀ n < r, ∃ i : Fin (μs.take k).reduceOption.length, f i = idx n := by
        intro n hn
        have hlt := hr_lt n hn
        apply hfmem (idx n) (by rw [length_take]; exact hlt)
        rw [List.getElem?_eq_getElem (by rw [length_take]; exact hlt), take_get]
        simp [hval n]
      have hle1 : (μs.take k).reduceOption.length ≤ r := by
        by_contra hgt
        push Not at hgt
        let inj : Fin (μs.take k).reduceOption.length → Fin r := fun i ↦
          ⟨(hsub1 i).choose, (hsub1 i).choose_spec.1⟩
        have hinj : Function.Injective inj := by
          intro i j hij
          have h1' := (hsub1 i).choose_spec.2
          have h2' := (hsub1 j).choose_spec.2
          have hvaleq : (hsub1 i).choose = (hsub1 j).choose := congrArg Fin.val hij
          have hfeq : f i = f j := by rw [← h1', ← h2', hvaleq]
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · exact absurd hfeq (ne_of_lt (hfmono i j hlt))
          · exact absurd hfeq (ne_of_gt (hfmono j i hlt))
        have hcard := Fintype.card_le_of_injective inj hinj
        simp at hcard
        omega
      have hle2 : r ≤ (μs.take k).reduceOption.length := by
        by_contra hgt
        push Not at hgt
        let inj : Fin r → Fin (μs.take k).reduceOption.length := fun n ↦
          (hsub2 n.1 n.2).choose
        have hinj : Function.Injective inj := by
          intro a b hab
          have h1' := (hsub2 a.1 a.2).choose_spec
          have h2' := (hsub2 b.1 b.2).choose_spec
          have hchoose : (hsub2 a.1 a.2).choose = (hsub2 b.1 b.2).choose := hab
          have hidx_eq : idx a.1 = idx b.1 := by rw [← h1', ← h2', hchoose]
          exact Fin.ext (hmono.injective hidx_eq)
        have hcard := Fintype.card_le_of_injective inj hinj
        simp at hcard
        omega
      exact le_antisymm hle1 hle2
    have htake_w := congrArg (ωSequence.take r) hw_eq
    rw [← hlen_r] at htake_w ⊢
    simpa [take_append_of_le_length] using htake_w
  have hlen : (μs.take k).reduceOption.length = r := by
    rw [htake_eq, length_take]
  rw [hlen]
  exact ⟨h1, htake_eq⟩

/-- Extracting a segment from `μs` reads the corresponding segment of `w`. -/
theorem ReadsWord.extract_reduceOption {μs : ωSequence (Option Symbol)} {w : ωSequence Symbol}
    (h : ReadsWord μs w) {m n : ℕ} (hmn : m ≤ n) :
    (μs.extract m n).reduceOption =
      w.extract (μs.take m).reduceOption.length (μs.take n).reduceOption.length := by
  have hm := h.drop_at m
  have hn := h.drop_at n
  have htake_split : μs.take n = μs.take m ++ μs.extract m n := by
    have hadd : n = m + (n - m) := by omega
    conv_lhs => rw [hadd, take_add]
    rfl
  have hred_split : (μs.take n).reduceOption =
      (μs.take m).reduceOption ++ (μs.extract m n).reduceOption := by
    rw [htake_split, List.reduceOption_append]
  have hle : (μs.take m).reduceOption.length ≤ (μs.take n).reduceOption.length := by
    rw [hred_split, List.length_append]
    exact Nat.le_add_right _ _
  have hw_split : w.take (μs.take n).reduceOption.length =
      w.take (μs.take m).reduceOption.length ++
        w.extract (μs.take m).reduceOption.length (μs.take n).reduceOption.length := by
    have hadd : (μs.take n).reduceOption.length =
        (μs.take m).reduceOption.length +
          ((μs.take n).reduceOption.length - (μs.take m).reduceOption.length) := by omega
    conv_lhs => rw [hadd, take_add]
    rfl
  rw [hm.2, hn.2] at hred_split
  rw [hw_split] at hred_split
  exact (List.append_right_inj _).mp hred_split.symm

/-- Flattening an `ω`-sequence of `Option Symbol` blocks whose reduced words are nonempty reads the
flattening of the reduced words. -/
theorem readsWord_flatten [Inhabited Symbol] {νs : ωSequence (List (Option Symbol))}
    {us : ωSequence (List Symbol)} (hred : ∀ k, (νs k).reduceOption = us k)
    (hne : ∀ k, us k ≠ []) : ReadsWord νs.flatten us.flatten := by
  have hupos : ∀ k, 0 < (us k).length := fun k ↦ List.length_pos_iff.mpr (hne k)
  have hνpos : ∀ k, 0 < (νs k).length := fun k ↦ by
    have h1 : 0 < (νs k).reduceOption.length := by rw [hred k]; exact hupos k
    have h2 : (νs k).reduceOption.length ≤ (νs k).length := length_reduceOption_le (νs k)
    omega
  choose f hfmono hflt hfval hfmem using fun k ↦ exists_idx_list (νs k)
  let seg (n : ℕ) := Nat.segment us.cumLen n
  have hseg_lo (n : ℕ) : us.cumLen (seg n) ≤ n :=
    Nat.segment_lower_bound (cumLen_strictMono hupos) cumLen_zero n
  have hseg_hi (n : ℕ) : n < us.cumLen (seg n + 1) :=
    Nat.segment_upper_bound (cumLen_strictMono hupos) cumLen_zero n
  have hlocal (n : ℕ) : n - us.cumLen (seg n) < (νs (seg n)).reduceOption.length := by
    rw [hred]
    have hlo := hseg_lo n
    have hhi := hseg_hi n
    rw [cumLen_succ] at hhi
    omega
  -- Totalized wrapper `fVal k j` to avoid dependent rewrites in `seg n`
  let fVal (k j : ℕ) : ℕ :=
    if hj : j < (νs k).reduceOption.length then f k ⟨j, hj⟩ else 0
  have hfVal_eq : ∀ k j (hj : j < (νs k).reduceOption.length), fVal k j = f k ⟨j, hj⟩ := by
    intro k j hj; simp [fVal, hj]
  let idx : ℕ → ℕ := fun n ↦ νs.cumLen (seg n) + fVal (seg n) (n - us.cumLen (seg n))
  refine ⟨idx, ?_, ?_, ?_⟩
  · intro n₁ n₂ hlt
    dsimp [idx]
    by_cases hse : seg n₁ = seg n₂
    · have hlo₁ := hseg_lo n₁
      have h1 : n₁ - us.cumLen (seg n₁) < n₂ - us.cumLen (seg n₁) := by omega
      rw [← hse, hfVal_eq _ _ (hlocal n₁), hfVal_eq _ _ (hse ▸ hlocal n₂)]
      exact Nat.add_lt_add_left (hfmono (seg n₁) _ _ h1) _
    · have hseg_lt : seg n₁ < seg n₂ := by
        have hle : seg n₁ ≤ seg n₂ := by
          by_contra hgt
          push Not at hgt
          have h1 := hseg_hi n₂
          have h2 : us.cumLen (seg n₂ + 1) ≤ us.cumLen (seg n₁) :=
            (cumLen_strictMono hupos).monotone (Nat.succ_le_of_lt hgt)
          have h3 := hseg_lo n₁
          omega
        omega
      rw [hfVal_eq _ _ (hlocal n₁)]
      have h1 : f (seg n₁) ⟨n₁ - us.cumLen (seg n₁), hlocal n₁⟩ < (νs (seg n₁)).length :=
        hflt (seg n₁) _
      have h2 : νs.cumLen (seg n₁ + 1) ≤ νs.cumLen (seg n₂) :=
        (cumLen_strictMono hνpos).monotone (Nat.succ_le_of_lt hseg_lt)
      rw [cumLen_succ] at h2
      omega
  · intro n
    dsimp [idx]
    rw [hfVal_eq _ _ (hlocal n)]
    have hfl := hflt (seg n) ⟨n - us.cumLen (seg n), hlocal n⟩
    rw [flatten_get_add _ hfl hνpos]
    have hv := hfval (seg n) ⟨n - us.cumLen (seg n), hlocal n⟩
    rw [List.getElem?_eq_getElem hfl] at hv
    have hopt := Option.some.inj hv
    rw [hopt]
    congr 1
    have hlo := hseg_lo n
    have hhi := hseg_hi n
    rw [cumLen_succ] at hhi
    have hsub : us.cumLen (seg n) + (n - us.cumLen (seg n)) = n := Nat.add_sub_cancel' hlo
    have hget_u : us.flatten n = (us (seg n))[n - us.cumLen (seg n)]'(by omega) := by
      conv_lhs => rw [← hsub]
      exact flatten_get_add _ (by omega) hupos
    rw [hget_u]
    have hred_k := hred (seg n)
    grind
  · intro m hsome
    let k := Nat.segment νs.cumLen m
    have hk_lo : νs.cumLen k ≤ m :=
      Nat.segment_lower_bound (cumLen_strictMono hνpos) cumLen_zero m
    have hk_hi : m < νs.cumLen (k + 1) :=
      Nat.segment_upper_bound (cumLen_strictMono hνpos) cumLen_zero m
    rw [cumLen_succ] at hk_hi
    have hsub_lt : m - νs.cumLen k < (νs k).length := by omega
    have hsub : νs.cumLen k + (m - νs.cumLen k) = m := Nat.add_sub_cancel' hk_lo
    have hflat_m : νs.flatten m = (νs k)[m - νs.cumLen k]'hsub_lt := by
      conv_lhs => rw [← hsub]
      exact flatten_get_add _ hsub_lt hνpos
    rw [hflat_m] at hsome
    have hbind : ((νs k)[m - νs.cumLen k]?.bind id).isSome := by
      rw [List.getElem?_eq_getElem hsub_lt]
      simpa using hsome
    obtain ⟨i, hi⟩ := hfmem k (m - νs.cumLen k) hsub_lt hbind
    let n := us.cumLen k + i.1
    have hseg_n : seg n = k := by
      apply Nat.segment_range_val (cumLen_strictMono hupos)
      · exact Nat.le_add_right _ _
      · rw [cumLen_succ]
        have hi2 : i.1 < (us k).length := by rw [← hred k]; exact i.2
        omega
    refine ⟨n, ?_⟩
    dsimp [idx]
    rw [hseg_n]
    have hdiff : n - us.cumLen k = i.1 := Nat.add_sub_cancel_left _ _
    rw [hdiff, hfVal_eq k i.1 i.2, hi]
    exact hsub

/-- Exact reduced length of `μs.take (idx m)` for a `ReadsWord` enumeration `idx`. -/
theorem reduceOption_take_idx_length {μs : ωSequence (Option Symbol)} {w : ωSequence Symbol}
    {idx : ℕ → ℕ} (hmono : StrictMono idx) (hval : ∀ n, μs (idx n) = some (w n))
    (hrange : ∀ m, (μs m).isSome → m ∈ Set.range idx) (m : ℕ) :
    (μs.take (idx m)).reduceOption.length = m := by
  have hcount : ∀ l : List (Option Symbol),
      l.reduceOption.length = (Finset.univ.filter fun j : Fin l.length ↦ (l[j]).isSome).card := by
    intro l
    induction l with
    | nil => simp [List.reduceOption]
    | cons μ l ih =>
      cases μ with
      | none =>
        rw [show (none :: l).reduceOption = l.reduceOption from rfl, ih]
        refine Finset.card_bij (fun j _ ↦ ⟨j.1 + 1, by simp⟩) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          simpa using hj
        · intro j₁ _ j₂ _ h
          exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          cases jv : j.1 with
          | zero => simp [jv] at hj
          | succ r =>
            refine ⟨⟨r, by have := j.2; simp at this; omega⟩, ?_, Fin.ext (by simp [jv])⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simpa [jv] using hj
      | some a =>
        rw [show (some a :: l).reduceOption = a :: l.reduceOption from rfl,
          List.length_cons, ih]
        have h0mem : (⟨0, by simp⟩ : Fin (some a :: l).length) ∈
            Finset.univ.filter (fun j : Fin (some a :: l).length ↦
              ((some a :: l)[j]).isSome) := by simp
        rw [← Finset.card_erase_add_one h0mem]
        congr 1
        refine Finset.card_bij (fun j _ ↦ ⟨j.1 + 1, by simp⟩) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hj ⊢
          refine ⟨by intro h; have := congrArg Fin.val h; simp at this, by simpa using hj⟩
        · intro j₁ _ j₂ _ h
          exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
        · intro j hj
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          cases jv : j.1 with
          | zero => exact absurd (Fin.ext jv) hj.1
          | succ r =>
            refine ⟨⟨r, by have := j.2; simp at this; omega⟩, ?_, Fin.ext (by simp [jv])⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simpa [jv] using hj.2
  rw [hcount (μs.take (idx m))]
  have hbij : (Finset.univ : Finset (Fin m)).card =
      (Finset.univ.filter fun j : Fin (μs.take (idx m)).length ↦
        ((μs.take (idx m))[j]).isSome).card := by
    refine Finset.card_bij (fun j _ ↦ ⟨idx j.1, by rw [length_take]; exact hmono j.2⟩) ?_ ?_ ?_
    · intro j _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hget : (μs.take (idx m))[idx j.1]'(by rw [length_take]; exact hmono j.2) =
          μs (idx j.1) := take_get _ _ _ _
      rw [Fin.getElem_fin, hget, hval j.1]
      rfl
    · intro j₁ _ j₂ _ h
      exact Fin.ext (hmono.injective (congrArg Fin.val h))
    · intro j hj
      rw [Finset.mem_filter] at hj
      have hlt_k : j.1 < idx m := Nat.lt_of_lt_of_eq j.2 (length_take (idx m) μs)
      have hget : (μs.take (idx m))[j.1]'j.2 = μs j.1 := take_get _ _ _ _
      have hsome : (μs j.1).isSome := by
        have := hj.2
        rwa [Fin.getElem_fin, hget] at this
      obtain ⟨r, hr⟩ := hrange j.1 hsome
      have hr_lt : r < m := hmono.lt_iff_lt.mp (by rw [hr]; exact hlt_k)
      exact ⟨⟨r, hr_lt⟩, Finset.mem_univ _, Fin.ext hr⟩
  rw [← hbij, Finset.card_fin]

end ReadsWord

section EpsilonBuchi

variable {State State' Symbol : Type*}

/-- A nondeterministic Büchi automaton with `ε`-transitions (`Section 2.2`, `main.tex:213-248`),
extending `Cslib.Automata.εNA State Symbol` with an accepting state set `accept`. -/
structure εBuchi (State Symbol : Type*) extends εNA State Symbol where
  /-- The set of Büchi accepting states. -/
  accept : Set State

namespace εBuchi

/-- An infinite run of `a` starting at state `q₀` and reading the infinite word `w`. -/
structure RunFrom (a : εBuchi State Symbol) (q₀ : State) (w : ωSequence Symbol)
    (ss : ωSequence State) (μs : ωSequence (Option Symbol)) : Prop where
  /-- The run starts at `q₀`. -/
  start_eq : ss 0 = q₀
  /-- Every step follows a transition of `a`. -/
  trans : a.OmegaExecution ss μs
  /-- Dropping `ε`-transitions yields the infinite word `w`. -/
  reads : ReadsWord μs w

/-- An accepting run of `a` from state `q₀` reading `w`. -/
@[expose] def AcceptingRunFrom (a : εBuchi State Symbol) (q₀ : State) (w : ωSequence Symbol)
    (ss : ωSequence State) (μs : ωSequence (Option Symbol)) : Prop :=
  a.RunFrom q₀ w ss μs ∧ ∃ᶠ k in atTop, ss k ∈ a.accept

/-- An accepting run of `a` from some initial state reading `w`. -/
@[expose] def AcceptingRun (a : εBuchi State Symbol) (w : ωSequence Symbol)
    (ss : ωSequence State) (μs : ωSequence (Option Symbol)) : Prop :=
  ss 0 ∈ a.start ∧ a.AcceptingRunFrom (ss 0) w ss μs

/-- The `ω`-language `L(A, q)` accepted by `a` from state `q` (`main.tex:252`). -/
def languageFrom (a : εBuchi State Symbol) (q : State) : ωLanguage Symbol :=
  { w | ∃ ss μs, a.AcceptingRunFrom q w ss μs }

/-- The `ω`-language `L(A)` accepted by `a` (`main.tex:252`). -/
def language (a : εBuchi State Symbol) : ωLanguage Symbol :=
  { w | ∃ ss μs, a.AcceptingRun w ss μs }

/-- Membership in `a.language` via an explicit accepting run. -/
theorem mem_language_iff (a : εBuchi State Symbol) (w : ωSequence Symbol) :
    w ∈ a.language ↔ ∃ ss μs, a.AcceptingRun w ss μs := by
  rfl

/-- Membership in `a.languageFrom q` via an explicit accepting run from `q`. -/
theorem mem_languageFrom_iff (a : εBuchi State Symbol) (q : State) (w : ωSequence Symbol) :
    w ∈ a.languageFrom q ↔ ∃ ss μs, a.AcceptingRunFrom q w ss μs := by
  rfl

/-- `w ∈ a.language` iff there is an initial state `q ∈ a.start` with `w ∈ a.languageFrom q`. -/
theorem mem_language_iff_exists_start (a : εBuchi State Symbol) (w : ωSequence Symbol) :
    w ∈ a.language ↔ ∃ q ∈ a.start, w ∈ a.languageFrom q := by
  constructor
  · rintro ⟨ss, μs, h0, hrun⟩
    exact ⟨ss 0, h0, ss, μs, hrun⟩
  · rintro ⟨q, hq, ss, μs, hrun⟩
    exact ⟨ss, μs, hrun.1.start_eq.symm ▸ hq, hrun.1.start_eq.symm ▸ hrun⟩

/-- The finite-word automaton accepting `L(A, q₁, q₂)` (`main.tex:255-259`). -/
def pairFinAcc (a : εBuchi State Symbol) (q₁ q₂ : State) : εNA.FinAcc State Symbol where
  toLTS := a.toLTS
  start := {q₁}
  accept := {q₂}

/-- The finite-word language `L(A, q₁, q₂)` of words read by paths from `q₁` to `q₂`. -/
def pairLang (a : εBuchi State Symbol) (q₁ q₂ : State) : Language Symbol :=
  Acceptor.language (a.pairFinAcc q₁ q₂)

/-- `a.pairLang q₁ q₂` equals `Acceptor.language (a.pairFinAcc q₁ q₂)`. -/
theorem pairLang_eq_language_pairFinAcc (a : εBuchi State Symbol) (q₁ q₂ : State) :
    a.pairLang q₁ q₂ = Acceptor.language (a.pairFinAcc q₁ q₂) := by
  rfl

/-- Membership in `a.pairLang q₁ q₂` via an explicit `Option Symbol` multistep transition. -/
theorem mem_pairLang_iff (a : εBuchi State Symbol) (q₁ q₂ : State) (u : List Symbol) :
    u ∈ a.pairLang q₁ q₂ ↔ ∃ νs : List (Option Symbol), νs.reduceOption = u ∧ a.MTr q₁ νs q₂ := by
  rw [pairLang, εNA.FinAcc.mem_language_iff]
  simp [pairFinAcc]

/-- `a.pairLang q₁ q₂` is regular when `State` is finite. -/
theorem pairLang_isRegular [Finite State] (a : εBuchi State Symbol) (q₁ q₂ : State) :
    (a.pairLang q₁ q₂).IsRegular := by
  rw [Cslib.Language.IsRegular.iff_epsilon_nfa]
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin State
  refine ⟨Fin m, inferInstance,
    { Tr := fun s μ t ↦ a.Tr (e.symm s) μ (e.symm t)
      start := {e q₁}
      accept := {e q₂} }, ?_⟩
  ext u
  rw [εNA.FinAcc.mem_language_iff, mem_pairLang_iff]
  constructor
  · rintro ⟨s, hs, t, ht, νs, rfl, hmtr⟩
    obtain rfl : s = e q₁ := hs
    obtain rfl : t = e q₂ := ht
    refine ⟨νs, rfl, ?_⟩
    have hsim : ∀ {x y : Fin m} {ms : List (Option Symbol)},
        LTS.MTr ⟨fun p μ q ↦ a.Tr (e.symm p) μ (e.symm q)⟩ x ms y →
        a.MTr (e.symm x) ms (e.symm y) := by
      intro x y ms h
      induction h with
      | refl => exact .refl
      | stepL htr _ ih => exact .stepL htr ih
    simpa using hsim hmtr
  · rintro ⟨νs, rfl, hmtr⟩
    refine ⟨e q₁, rfl, e q₂, rfl, νs, rfl, ?_⟩
    have hsim : ∀ {x y : State} {ms : List (Option Symbol)},
        a.MTr x ms y →
        LTS.MTr ⟨fun p μ q ↦ a.Tr (e.symm p) μ (e.symm q)⟩ (e x) ms (e y) := by
      intro x y ms h
      induction h with
      | refl => exact .refl
      | stepL htr _ ih =>
        exact .stepL (by simpa using htr) ih
    exact hsim hmtr

/-- Prepending a finite path `q₁ → q₂` reading `u` to an accepting run from `q₂` reading `w`. -/
theorem AcceptingRunFrom.prepend {a : εBuchi State Symbol} {q₁ q₂ : State}
    {u : List Symbol} {w : ωSequence Symbol} {ss : ωSequence State}
    {μs : ωSequence (Option Symbol)}
    (hpath : u ∈ a.pairLang q₁ q₂) (hrun : a.AcceptingRunFrom q₂ w ss μs) :
    ∃ ss' μs', a.AcceptingRunFrom q₁ (u ++ω w) ss' μs' := by
  obtain ⟨νs, rfl, hmtr⟩ := (a.mem_pairLang_iff q₁ q₂ u).mp hpath
  obtain ⟨ss', hω, h0, _, hdrop⟩ := LTS.OmegaExecution.append hmtr hrun.1.trans hrun.1.start_eq
  refine ⟨ss', νs ++ω μs, ⟨h0, hω, hrun.1.reads.append⟩, ?_⟩
  rw [← drop_frequently_iff_frequently νs.length, hdrop]
  exact hrun.2

/-- Embed an `ε`-free `Cslib.Automata.NA.Buchi` into `εBuchi`. -/
def ofNABuchi (na : NA.Buchi State Symbol) : εBuchi State Symbol where
  Tr s μ t := match μ with
    | none => False
    | some c => na.Tr s c t
  start := na.start
  accept := na.accept

/-- `ofNABuchi` preserves the recognized `ω`-language. -/
theorem language_ofNABuchi (na : NA.Buchi State Symbol) :
    (ofNABuchi na).language = ωAcceptor.language na := by
  apply ωLanguage.mem_ext
  intro w
  simp only [ωAcceptor.mem_language]
  constructor
  · rintro ⟨ss, μs, h0, ⟨_, htrans, hreads⟩, hacc⟩
    have hμs : μs = w.map some := by
      have hall : ∀ m, (μs m).isSome := fun m ↦ by
        have hstep := htrans m
        cases hm : μs m with
        | none => simp [ofNABuchi, hm] at hstep
        | some c => simp
      rcases hreads with ⟨idx, hmono, hval, hrange⟩
      have hidx_id : idx = id := by
        apply strictMono_range_eq hmono strictMono_id
        ext m
        simp [hrange m (hall m)]
      subst hidx_id
      apply ωSequence.ext
      intro m
      exact hval m
    subst hμs
    exact ⟨ss, ⟨h0, fun m ↦ htrans m⟩, hacc⟩
  · rintro ⟨ss, ⟨h0, htrans⟩, hacc⟩
    exact ⟨ss, w.map some, h0, ⟨rfl, fun m ↦ htrans m, readsWord_map_some w⟩, hacc⟩

/-- Characterization of `a.language` as a finite union of `L(A, q₀, q_F) · L(A, q_F, q_F)^ω`
for finite-state `εBuchi` automata. -/
theorem language_eq_iSup_hmul_omegaPow [Finite State] [Inhabited Symbol]
    (a : εBuchi State Symbol) :
    a.language = ⨆ s ∈ a.start, ⨆ t ∈ a.accept, a.pairLang s t * (a.pairLang t t)^ω := by
  apply ωLanguage.mem_ext
  intro w
  simp only [ωLanguage.mem_iSup, ωLanguage.mem_hmul]
  constructor
  · rintro ⟨ss, μs, h0, ⟨_, htrans, hreads⟩, hacc⟩
    obtain ⟨t, ht_acc, ht_freq⟩ := frequently_in_finite_type.mp hacc
    have hstep : ∀ m : ℕ, ∃ k > m, ss k = t ∧ (μs.extract m k).reduceOption ≠ [] := by
      intro m
      rcases hreads with ⟨idx, hmono, hval, _⟩
      have hsome_ge : ∃ j ≥ m, (μs j).isSome := ⟨idx m, hmono.id_le m, by rw [hval m]; rfl⟩
      obtain ⟨j, hjm, hjsome⟩ := hsome_ge
      obtain ⟨k, hkgt, hkt⟩ := frequently_atTop.mp ht_freq (j + 1)
      refine ⟨k, by omega, hkt, ?_⟩
      intro hemp
      have hmem : μs j ∈ μs.extract m k := by
        have hlt : j - m < k - m := by omega
        have hget := get_extract (xs := μs) (m := m) (n := k) hlt
        rw [Nat.add_sub_cancel' hjm] at hget
        rw [← hget]
        exact List.getElem_mem _
      cases hjv : μs j with
      | none => simp [hjv] at hjsome
      | some c =>
        rw [hjv] at hmem
        have hc : c ∈ (μs.extract m k).reduceOption :=
          List.mem_filterMap.mpr ⟨some c, hmem, rfl⟩
        rw [hemp] at hc
        simp at hc
    obtain ⟨t₀, ht₀⟩ := Frequently.exists ht_freq
    let f : ℕ → ℕ := Nat.rec t₀ (fun _ prev ↦ (hstep prev).choose)
    have hf_step : ∀ n, f n < f (n + 1) ∧ ss (f (n + 1)) = t ∧
        (μs.extract (f n) (f (n + 1))).reduceOption ≠ [] :=
      fun n ↦ (hstep (f n)).choose_spec
    have hf_t : ∀ n, ss (f n) = t := by
      intro n
      cases n with
      | zero => exact ht₀
      | succ n => exact (hf_step n).2.1
    refine ⟨ss 0, h0, t, ht_acc, (μs.take (f 0)).reduceOption, ?_,
      w.drop (μs.take (f 0)).reduceOption.length, ?_, ?_⟩
    · rw [mem_pairLang_iff]
      refine ⟨μs.take (f 0), rfl, ?_⟩
      have hmtr := htrans.extract_mTr (Nat.zero_le (f 0))
      rw [extract_eq_take, hf_t 0] at hmtr
      exact hmtr
    · rw [ωLanguage.omegaPow_seq_prop]
      let g : ℕ → ℕ := fun n ↦
        (μs.take (f n)).reduceOption.length - (μs.take (f 0)).reduceOption.length
      have hlen_mono : StrictMono (fun n ↦ (μs.take (f n)).reduceOption.length) := by
        apply strictMono_nat_of_lt_succ
        intro n
        have hle : f n ≤ f (n + 1) := le_of_lt (hf_step n).1
        have hsplit : μs.take (f (n + 1)) = μs.take (f n) ++ μs.extract (f n) (f (n + 1)) := by
          have hadd : f (n + 1) = f n + (f (n + 1) - f n) := by omega
          conv_lhs => rw [hadd, take_add]
          rfl
        rw [hsplit, List.reduceOption_append, List.length_append]
        have hpos := List.length_pos_iff.mpr (hf_step n).2.2
        omega
      refine ⟨g, ?_, by simp [g], ?_⟩
      · apply strictMono_nat_of_lt_succ
        intro n
        have h0le : (μs.take (f 0)).reduceOption.length ≤ (μs.take (f n)).reduceOption.length :=
          hlen_mono.monotone (Nat.zero_le n)
        have hlt : (μs.take (f n)).reduceOption.length <
            (μs.take (f (n + 1))).reduceOption.length := hlen_mono (Nat.lt_succ_self n)
        dsimp [g]
        omega
      · intro n
        have h0le_n : (μs.take (f 0)).reduceOption.length ≤ (μs.take (f n)).reduceOption.length :=
          hlen_mono.monotone (Nat.zero_le n)
        have h0le_s : (μs.take (f 0)).reduceOption.length ≤
            (μs.take (f (n + 1))).reduceOption.length := hlen_mono.monotone (Nat.zero_le (n + 1))
        rw [extract_drop]
        have hadd1 : (μs.take (f 0)).reduceOption.length + g n =
            (μs.take (f n)).reduceOption.length := Nat.add_sub_cancel' h0le_n
        have hadd2 : (μs.take (f 0)).reduceOption.length + g (n + 1) =
            (μs.take (f (n + 1))).reduceOption.length := Nat.add_sub_cancel' h0le_s
        rw [hadd1, hadd2, ← hreads.extract_reduceOption (le_of_lt (hf_step n).1)]
        rw [mem_pairLang_iff]
        refine ⟨μs.extract (f n) (f (n + 1)), rfl, ?_⟩
        have hmtr := htrans.extract_mTr (le_of_lt (hf_step n).1)
        rwa [hf_t n, hf_t (n + 1)] at hmtr
    · rw [(hreads.drop_at (f 0)).2, length_take, append_take_drop]
  · rintro ⟨s, hs, t, ht, u, hu, v, hv, rfl⟩
    obtain ⟨ν₀, hν₀_red, hν₀_mtr⟩ := (a.mem_pairLang_iff s t u).mp hu
    obtain ⟨us, rfl, hus⟩ := ωLanguage.mem_omegaPow.mp hv
    have hus_mem : ∀ k, us k ∈ a.pairLang t t := fun k ↦ (hus k).1
    have hus_ne : ∀ k, us k ≠ [] := fun k ↦ (hus k).2
    choose νs hνs_red hνs_mtr using fun k ↦ (a.mem_pairLang_iff t t (us k)).mp (hus_mem k)
    let νsSeq : ωSequence (List (Option Symbol)) := ωSequence.mk νs
    have hνs_pos : ∀ k, 0 < (νsSeq k).length := fun k ↦ by
      have h1 : 0 < (νsSeq k).reduceOption.length := by
        change 0 < (νs k).reduceOption.length
        rw [hνs_red k]
        exact List.length_pos_iff.mpr (hus_ne k)
      have h2 := length_reduceOption_le (νsSeq k)
      omega
    obtain ⟨ss_tail, hω_tail, hcum_t⟩ :=
      LTS.OmegaExecution.flatten_mTr (ts := ωSequence.const t) (μls := νsSeq) hνs_mtr hνs_pos
    have h0_tail : ss_tail 0 = t := by
      have := hcum_t 0
      simpa using this
    obtain ⟨ss, hω, hss0, _, hdrop⟩ := LTS.OmegaExecution.append hν₀_mtr hω_tail h0_tail
    refine ⟨ss, ν₀ ++ω νsSeq.flatten, hss0 ▸ hs, ⟨rfl, hω, ?_⟩, ?_⟩
    · rw [← hν₀_red]
      exact (readsWord_flatten (νs := νsSeq) hνs_red hus_ne).append
    · rw [← drop_frequently_iff_frequently ν₀.length, hdrop]
      rw [frequently_iff_strictMono]
      exact ⟨νsSeq.cumLen, cumLen_strictMono hνs_pos, fun k ↦ by rw [hcum_t k]; exact ht⟩

/-- Every finite-state `εBuchi` automaton recognizes an `ω`-regular language. -/
theorem language_isRegular [Finite State] [Inhabited Symbol] (a : εBuchi State Symbol) :
    a.language.IsRegular := by
  rw [a.language_eq_iSup_hmul_omegaPow]
  apply ωLanguage.IsRegular.iSup
  intro s _
  apply ωLanguage.IsRegular.iSup
  intro t _
  exact ωLanguage.IsRegular.hmul (a.pairLang_isRegular s t)
    (ωLanguage.IsRegular.omegaPow (a.pairLang_isRegular t t))

/-- Reindexing an `εBuchi` along a state equivalence preserves its language. -/
def reindex (a : εBuchi State Symbol) (e : State ≃ State') : εBuchi State' Symbol where
  Tr s μ t := a.Tr (e.symm s) μ (e.symm t)
  start := e '' a.start
  accept := e '' a.accept

/-- `reindex` preserves the recognized language. -/
theorem language_reindex (a : εBuchi State Symbol) (e : State ≃ State') :
    (a.reindex e).language = a.language := by
  apply ωLanguage.mem_ext
  intro w
  constructor
  · rintro ⟨ss, μs, h0, ⟨_, htrans, hreads⟩, hacc⟩
    refine ⟨ss.map e.symm, μs, ?_, ⟨rfl, fun n ↦ htrans n, hreads⟩, ?_⟩
    · rcases h0 with ⟨q, hq, hqe⟩
      simpa [← hqe] using hq
    · refine hacc.mono fun k hk ↦ ?_
      rcases hk with ⟨q, hq, hqe⟩
      simpa [← hqe] using hq
  · rintro ⟨ss, μs, h0, ⟨_, htrans, hreads⟩, hacc⟩
    refine ⟨ss.map e, μs, ⟨ss 0, h0, rfl⟩, ⟨rfl, fun n ↦ by simpa [reindex] using htrans n,
      hreads⟩, hacc.mono fun k hk ↦ ⟨ss k, hk, rfl⟩⟩

end εBuchi

end EpsilonBuchi

section McNaughtonUltimatelyPeriodic

/-- Every nonempty `ω`-regular language contains an ultimately periodic word. -/
theorem exists_ultimatelyPeriodic_of_isRegular_nonempty {Symbol : Type*}
    {p : ωLanguage Symbol} (hreg : p.IsRegular) (hne : p.toSet.Nonempty) :
    ∃ w ∈ p, IsUltimatelyPeriodic w := by
  obtain ⟨State, hfin, na, rfl⟩ := hreg
  obtain ⟨w, hw⟩ := hne
  obtain ⟨ss, hrun, hacc⟩ := hw
  obtain ⟨t, ht_acc, ht_freq⟩ := frequently_in_finite_type.mp hacc
  obtain ⟨i, hsi⟩ := Frequently.exists ht_freq
  obtain ⟨j, hjgt, hsj⟩ := frequently_atTop.mp ht_freq (i + 1)
  have hij : i < j := by omega
  let u := w.take i
  let v := w.extract i j
  have hv : v ≠ [] := by
    rw [ne_eq, extract_eq_nil_iff]
    omega
  refine ⟨u ++ω omegaRepeat v hv, ?_, u, v, hv, rfl⟩
  let ss_u := ss.take i
  let ss_v := ss.extract i j
  have hss_v_ne : ss_v ≠ [] := by
    rw [ne_eq, extract_eq_nil_iff]
    omega
  let ss' : ωSequence State := ss_u ++ω omegaRepeat ss_v hss_v_ne
  refine ⟨ss', ⟨?_, ?_⟩, ?_⟩
  · by_cases hi : i = 0
    · subst hi
      simp only [ss', ss_u, take_zero, nil_append_ωSequence, omegaRepeat_get, Nat.zero_mod]
      have h0 : 0 < j - 0 := by omega
      rw [get_extract h0, Nat.add_zero]
      exact hrun.start
    · have h0 : 0 < ss_u.length := by simp [ss_u]; omega
      rw [get_append_left _ _ _ h0]
      simpa [ss_u] using hrun.start
  · intro n
    have hlen_su : ss_u.length = i := length_take i ss
    have hlen_u : u.length = i := length_take i w
    by_cases hn : n + 1 < i
    · have hn0 : n < i := by omega
      simp only [ss']
      rw [get_append_left _ _ _ (by omega), get_append_left _ _ _ (by omega),
        get_append_left _ _ _ (by omega)]
      simpa [ss_u, u] using hrun.trans n
    · by_cases hni : n + 1 = i
      · have hn0 : n < i := by omega
        simp only [ss']
        rw [get_append_left _ _ _ (by omega), get_append_left _ _ _ (by omega),
          get_append_right' (by omega)]
        have hsub0 : n + 1 - ss_u.length = 0 := by omega
        rw [hsub0]
        simp only [omegaRepeat_get, Nat.zero_mod, ss_u, u, ss_v, take_get]
        rw [get_extract (by omega : 0 < j - i), Nat.add_zero, ← hni]
        exact hrun.trans n
      · push Not at hn
        have hi_le : i ≤ n := by omega
        have hlen_sv : ss_v.length = j - i := length_extract
        have hlen_v : v.length = j - i := length_extract
        have hp : 0 < j - i := by omega
        simp only [ss']
        rw [get_append_right' (by omega), get_append_right' (by omega),
          get_append_right' (by omega), omegaRepeat_get, omegaRepeat_get, omegaRepeat_get]
        simp only [hlen_su, hlen_u, hlen_sv, hlen_v]
        rw [get_extract (Nat.mod_lt _ hp), get_extract (Nat.mod_lt _ hp),
          get_extract (Nat.mod_lt _ hp)]
        set r := (n - i) % (j - i) with hr_def
        have hr_lt : r < j - i := Nat.mod_lt _ hp
        have hnext_sub : n + 1 - i = (n - i) + 1 := by omega
        rw [hnext_sub]
        by_cases hlast : r + 1 < j - i
        · have hmod_next : ((n - i) + 1) % (j - i) = r + 1 := by
            have h1lt : 1 < j - i := by omega
            rw [Nat.add_mod, ← hr_def, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt hlast]
          rw [hmod_next, ← Nat.add_assoc]
          exact hrun.trans (i + r)
        · have hreq : r + 1 = j - i := by omega
          have hmod_next : ((n - i) + 1) % (j - i) = 0 := by
            have hdiv : (n - i) = ((n - i) / (j - i)) * (j - i) + r := (Nat.div_add_mod' _ _).symm
            have hmul : (n - i) + 1 = ((n - i) / (j - i) + 1) * (j - i) := by
              calc
                (n - i) + 1 = ((n - i) / (j - i)) * (j - i) + (r + 1) := by omega
                _ = ((n - i) / (j - i)) * (j - i) + (j - i) := by rw [hreq]
                _ = ((n - i) / (j - i) + 1) * (j - i) := by rw [Nat.succ_mul]
            rw [hmul, Nat.mul_mod_left]
          rw [hmod_next, Nat.add_zero, hsi, ← hsj]
          have hj_eq : i + r + 1 = j := by omega
          rw [← hj_eq]
          exact hrun.trans (i + r)
  · rw [frequently_iff_strictMono]
    refine ⟨fun k ↦ i + k * (j - i), ?_, ?_⟩
    · apply strictMono_nat_of_lt_succ
      intro k
      have : 0 < j - i := by omega
      have hmul : (k + 1) * (j - i) = k * (j - i) + (j - i) := Nat.succ_mul k (j - i)
      omega
    · intro k
      have hlen_su : ss_u.length = i := length_take i ss
      have hlen_sv : ss_v.length = j - i := length_extract
      simp only [ss']
      rw [get_append_right' (by omega), omegaRepeat_get]
      simp only [hlen_su, hlen_sv, Nat.add_sub_cancel_left, Nat.mul_mod_left]
      rw [get_extract (by omega), Nat.add_zero, hsi]
      exact ht_acc

/-- Two `ω`-regular languages over an inhabited alphabet are equal iff they contain the same
ultimately periodic words (`McNaughton66`, cited at `main.tex:683-686, 912-914`). -/
theorem eq_of_ultimatelyPeriodic_iff {Symbol : Type} [Inhabited Symbol]
    {p q : ωLanguage Symbol} (hp : p.IsRegular) (hq : q.IsRegular)
    (hup : ∀ w, IsUltimatelyPeriodic w → (w ∈ p ↔ w ∈ q)) : p = q := by
  by_contra hne
  have hdiff : (p ⊓ qᶜ).toSet.Nonempty ∨ (q ⊓ pᶜ).toSet.Nonempty := by
    by_contra hboth
    push Not at hboth
    apply hne
    apply ωLanguage.mem_ext
    intro w
    constructor
    · intro hwp
      by_contra hwq
      have hmem : w ∈ (p ⊓ qᶜ).toSet := ⟨hwp, hwq⟩
      rw [hboth.1] at hmem
      exact hmem
    · intro hwq
      by_contra hwp
      have hmem : w ∈ (q ⊓ pᶜ).toSet := ⟨hwq, hwp⟩
      rw [hboth.2] at hmem
      exact hmem
  rcases hdiff with h1 | h2
  · obtain ⟨w, hw, hupw⟩ := exists_ultimatelyPeriodic_of_isRegular_nonempty (hp.inf hq.compl) h1
    exact hw.2 ((hup w hupw).mp hw.1)
  · obtain ⟨w, hw, hupw⟩ := exists_ultimatelyPeriodic_of_isRegular_nonempty (hq.inf hp.compl) h2
    exact hw.2 ((hup w hupw).mpr hw.1)

end McNaughtonUltimatelyPeriodic

section WidgetConstruction

variable {S Symbol : Type*}

/-- Step 5 widget construction (`main.tex:774-788`): turns a finite-word `ε`-automaton `M` into a
Büchi `ε`-automaton whose unique initial and accepting state is `q_repeat = Sum.inl ()`, with
`ε`-transitions to `M.start` and from `M.accept`. -/
def widgetOfFinAcc (M : εNA.FinAcc S Symbol) : εBuchi (Unit ⊕ S) Symbol where
  Tr := εNA.FinAcc.StarTr M
  start := {Sum.inl ()}
  accept := {Sum.inl ()}

@[simp]
theorem widgetOfFinAcc_tr (M : εNA.FinAcc S Symbol) (s : Unit ⊕ S) (μ : Option Symbol)
    (t : Unit ⊕ S) :
    (widgetOfFinAcc M).Tr s μ t ↔ εNA.FinAcc.StarTr M s μ t := by
  rfl

@[simp]
theorem widgetOfFinAcc_start (M : εNA.FinAcc S Symbol) :
    (widgetOfFinAcc M).start = {Sum.inl ()} := by
  rfl

@[simp]
theorem widgetOfFinAcc_accept (M : εNA.FinAcc S Symbol) :
    (widgetOfFinAcc M).accept = {Sum.inl ()} := by
  rfl

/-- The underlying finite-word automaton of `widgetOfFinAcc M` is `εNA.FinAcc.star M`. -/
theorem widgetOfFinAcc_toLTS (M : εNA.FinAcc S Symbol) :
    (widgetOfFinAcc M).toLTS = (εNA.FinAcc.star M).toLTS := by
  rfl

/-- Every non-empty loop from `q_repeat` back to `q_repeat` in `widgetOfFinAcc M` reads a word in
`(language M)∗` and, if `[] ∉ language M`, reads a nonempty word. -/
theorem widgetOfFinAcc_loop_mem_kstar (M : εNA.FinAcc S Symbol) {νs : List (Option Symbol)}
    (hmtr : (widgetOfFinAcc M).MTr (.inl ()) νs (.inl ())) :
    νs.reduceOption ∈ (Acceptor.language M)∗ :=
  εNA.FinAcc.reduceOption_mem_kstar_of_star_mTr hmtr

/-- If `[] ∉ Acceptor.language M`, then any nonempty transition sequence in `widgetOfFinAcc M` from
`q_repeat` back to `q_repeat` reads a nonempty word over `Symbol`. -/
theorem widgetOfFinAcc_loop_reduceOption_ne_nil (M : εNA.FinAcc S Symbol)
    (h_nil : [] ∉ Acceptor.language M) {νs : List (Option Symbol)} (hνs : νs ≠ [])
    (hmtr : (widgetOfFinAcc M).MTr (.inl ()) νs (.inl ())) :
    νs.reduceOption ≠ [] := by
  cases νs with
  | nil => exact absurd rfl hνs
  | cons μ νs' =>
    obtain ⟨y, htr, hrest⟩ := LTS.MTr.cons_iff.mp hmtr
    cases htr with
    | enter hs =>
      obtain ⟨t, ht, μs₁, μs₂, h₁, _, rfl⟩ := εNA.FinAcc.star_mTr_inr hrest
      intro hemp
      have hred : (none :: (μs₁ ++ none :: μs₂)).reduceOption =
          μs₁.reduceOption ++ μs₂.reduceOption := by
        simp [List.reduceOption, List.filterMap_append]
      rw [hred, List.append_eq_nil_iff] at hemp
      have hmem : [] ∈ Acceptor.language M := by
        rw [εNA.FinAcc.mem_language_iff]
        exact ⟨_, hs, t, ht, μs₁, hemp.1, h₁⟩
      exact h_nil hmem

/-- Step 5 correctness (`main.tex:774-788`): when `[] ∉ Acceptor.language M`, the widget
`widgetOfFinAcc M` accepts `(Acceptor.language M)^ω`. -/
theorem widgetOfFinAcc_language_eq [Inhabited Symbol] (M : εNA.FinAcc S Symbol)
    (h_nil : [] ∉ Acceptor.language M) :
    (widgetOfFinAcc M).language = (Acceptor.language M)^ω := by
  apply ωLanguage.mem_ext
  intro w
  constructor
  · rintro ⟨ss, μs, h0, ⟨_, htrans, hreads⟩, hacc⟩
    have hss0 : ss 0 = .inl () := h0
    obtain ⟨f, hfmono, hft⟩ := frequently_iff_strictMono.mp hacc
    let g : ℕ → ℕ := fun n ↦ match n with
      | 0 => 0
      | n + 1 => f (n + 1)
    have hg0 : g 0 = 0 := rfl
    have hg_mono : StrictMono g := by
      apply strictMono_nat_of_lt_succ
      intro n
      cases n with
      | zero => exact lt_of_le_of_lt (Nat.zero_le (f 0)) (hfmono (Nat.lt_succ_self 0))
      | succ n => exact hfmono (Nat.lt_succ_self (n + 1))
    have hg_inl : ∀ n, ss (g n) = .inl () := by
      intro n
      cases n with
      | zero => exact hss0
      | succ n => exact hft (n + 1)
    have hseg_kstar : ∀ n, (μs.extract (g n) (g (n + 1))).reduceOption ∈
        (Acceptor.language M)∗ := fun n ↦ by
      have hmtr := htrans.extract_mTr (le_of_lt (hg_mono (Nat.lt_succ_self n)))
      rw [hg_inl n, hg_inl (n + 1)] at hmtr
      exact widgetOfFinAcc_loop_mem_kstar M hmtr
    have hseg_ne : ∀ n, (μs.extract (g n) (g (n + 1))).reduceOption ≠ [] := fun n ↦ by
      have hmtr := htrans.extract_mTr (le_of_lt (hg_mono (Nat.lt_succ_self n)))
      rw [hg_inl n, hg_inl (n + 1)] at hmtr
      have hne : μs.extract (g n) (g (n + 1)) ≠ [] := by
        rw [ne_eq, extract_eq_nil_iff]
        have := hg_mono (show n < n + 1 by omega)
        omega
      exact widgetOfFinAcc_loop_reduceOption_ne_nil M h_nil hne hmtr
    rw [← ωLanguage.kstar_omegaPow_eq_omegaPow, ωLanguage.omegaPow_seq_prop]
    let pos : ℕ → ℕ := fun n ↦ (μs.take (g n)).reduceOption.length
    have hpos0 : pos 0 = 0 := by simp [pos, g]
    have hpos_mono : StrictMono pos := by
      apply strictMono_nat_of_lt_succ
      intro n
      have hlt_g : g n < g (n + 1) := hg_mono (show n < n + 1 by omega)
      have hsplit : μs.take (g (n + 1)) = μs.take (g n) ++ μs.extract (g n) (g (n + 1)) := by
        have hadd : g (n + 1) = g n + (g (n + 1) - g n) := by omega
        conv_lhs => rw [hadd, take_add]
        rfl
      change (μs.take (g n)).reduceOption.length < (μs.take (g (n + 1))).reduceOption.length
      rw [hsplit, List.reduceOption_append, List.length_append]
      have hlt := List.length_pos_iff.mpr (hseg_ne n)
      omega
    refine ⟨pos, hpos_mono, hpos0, fun n ↦ ?_⟩
    dsimp [pos]
    rw [← hreads.extract_reduceOption (le_of_lt (hg_mono (Nat.lt_succ_self n)))]
    exact hseg_kstar n
  · intro hw
    obtain ⟨us, rfl, hus⟩ := ωLanguage.mem_omegaPow.mp hw
    have hus_kstar : ∀ k, us k ∈ (Acceptor.language M)∗ := fun k ↦
      Language.mem_kstar.mpr ⟨[us k], by simp, fun x hx ↦ by
        simp only [List.mem_singleton] at hx; subst hx; exact (hus k).1⟩
    have hus_ne : ∀ k, us k ≠ [] := fun k ↦ (hus k).2
    choose νs hνs_red hνs_mtr using fun k ↦
      εNA.FinAcc.exists_star_mTr_of_mem_kstar (hus_kstar k)
    let νsSeq : ωSequence (List (Option Symbol)) := ωSequence.mk νs
    have hνs_pos : ∀ k, 0 < (νsSeq k).length := fun k ↦ by
      have h1 : 0 < (νsSeq k).reduceOption.length := by
        change 0 < (νs k).reduceOption.length
        rw [hνs_red k]
        exact List.length_pos_iff.mpr (hus_ne k)
      have h2 := length_reduceOption_le (νsSeq k)
      omega
    obtain ⟨ss, hω, hcum⟩ :=
      LTS.OmegaExecution.flatten_mTr (lts := (widgetOfFinAcc M).toLTS)
        (ts := ωSequence.const (.inl ())) (μls := νsSeq) hνs_mtr hνs_pos
    refine ⟨ss, νsSeq.flatten, ?_, ⟨rfl, hω, readsWord_flatten (νs := νsSeq) hνs_red hus_ne⟩, ?_⟩
    · have := hcum 0
      simpa [widgetOfFinAcc] using this
    · rw [frequently_iff_strictMono]
      exact ⟨νsSeq.cumLen, cumLen_strictMono hνs_pos, fun k ↦ hcum k⟩

end WidgetConstruction

end Papers.arxiv_2306_04210
