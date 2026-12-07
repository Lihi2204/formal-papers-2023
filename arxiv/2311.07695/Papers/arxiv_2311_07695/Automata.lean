module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Murali, Ashutosh Trivedi, Majid
   Zamani, "Co-Buchi Barrier Certificates for Discrete-time Dynamical Systems",
   arXiv:2311.07695v1, https://arxiv.org/abs/2311.07695. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Computability.Automata.Acceptors.OmegaAcceptor
public import Cslib.Computability.Languages.OmegaLanguage
public import Cslib.Foundations.Data.OmegaSequence.InfOcc
public import Mathlib.Data.Set.Card

import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Automata over Infinite Words: NBA, UCA, and $k$-UCA

This module formalizes the automata-theoretic preliminaries of Section 2.1 of
Murali, Trivedi, and Zamani, *Co-Büchi Barrier Certificates for Discrete-time Dynamical Systems*
(`arXiv:2311.07695v1`, `main.tex:179-199`), building directly on `Cslib.Automata.NA`,
`Cslib.Automata.NA.Buchi`, `Cslib.Automata.ωAcceptor`, `Cslib.ωSequence`, and `Cslib.ωLanguage`.

## Main definitions

- `Papers.arxiv_2311_07695.VisitsAtMost`: predicate stating that an infinite sequence visits a
  subset `B` at most `k` times (`Set.encard {t : ℕ | s t ∈ B} ≤ k`).
- `Papers.arxiv_2311_07695.UCA`: universal co-Büchi automaton (`\Aa_c`) extending
  `Cslib.Automata.NA` with an `ωAcceptor` instance requiring `Inf(ρ) ∩ Q_Acc = ∅` on every run.
- `Papers.arxiv_2311_07695.BoundedUCA`: $k$-universal co-Büchi automaton (`\Aa_{c,k}`) extending
  `Cslib.Automata.NA` with an `ωAcceptor` instance requiring at most `k` visits to `Q_Acc` on
  every run.
- `Papers.arxiv_2311_07695.toUCA`, `Papers.arxiv_2311_07695.toBoundedUCA`: structural views of
  a `Cslib.Automata.NA.Buchi` as a UCA and $k$-UCA over the same states, initial states,
  transitions, and accepting set.

## Main results

- `Papers.arxiv_2311_07695.visitsAtMost_iff_exists_finset`: equivalence between `VisitsAtMost`
  and existence of a finite index set of size `≤ k` covering all visits.
- `Papers.arxiv_2311_07695.buchi_accepts_iff_infOcc`: for finite state spaces, `Cslib` NBA
  acceptance coincides with `∃ ρ, Run ∧ (Inf(ρ) ∩ Q_Acc).Nonempty`.
- `Papers.arxiv_2311_07695.language_buchi_eq_compl_uca`: NBA/UCA duality
  $L(\Aa_b) = \overline{L(\Aa_c)}$ (`main.tex:196`).
- `Papers.arxiv_2311_07695.language_boundedUCA_mono`: monotonicity $L(\Aa_{c,k_1}) \subseteq
  L(\Aa_{c,k_2})$ for $k_1 \le k_2$ (`main.tex:197`).
- `Papers.arxiv_2311_07695.language_boundedUCA_le_uca`: containment
  $L(\Aa_{c,k}) \subseteq L(\Aa_c)$ (`main.tex:198`).
-/

public section

open Filter Set
open Cslib Cslib.Automata Cslib.Automata.NA Cslib.Automata.ωAcceptor

namespace Papers.arxiv_2311_07695

section Visits

variable {α : Type*}

/-- An infinite sequence `s : ωSequence α` visits a subset `B ⊆ α` at most `k` times if the set of
visit indices `{t : ℕ | s t ∈ B}` has extended cardinality at most `k` (`main.tex:180-181`). -/
def VisitsAtMost (s : ωSequence α) (B : Set α) (k : ℕ) : Prop :=
  Set.encard { t : ℕ | s t ∈ B } ≤ k

/-- `VisitsAtMost s B k` holds if and only if there is a finite set `I : Finset ℕ` of cardinality
at most `k` containing every index `t` with `s t ∈ B`. -/
theorem visitsAtMost_iff_exists_finset {s : ωSequence α} {B : Set α} {k : ℕ} :
    VisitsAtMost s B k ↔ ∃ I : Finset ℕ, I.card ≤ k ∧ ∀ t : ℕ, s t ∈ B → t ∈ I := by
  unfold VisitsAtMost
  constructor
  · intro h
    have hfin : { t : ℕ | s t ∈ B }.Finite :=
      Set.finite_of_encard_le_coe h
    refine ⟨hfin.toFinset, ?_, fun t ht ↦ hfin.mem_toFinset.mpr ht⟩
    have hcard : ({ t : ℕ | s t ∈ B }.encard) = (hfin.toFinset.card : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    rw [hcard] at h
    exact_mod_cast h
  · rintro ⟨I, hcard, hsub⟩
    have hle : { t : ℕ | s t ∈ B }.encard ≤ (I : Set ℕ).encard :=
      Set.encard_le_encard (fun t ht ↦ hsub t ht)
    rw [Set.encard_coe_eq_coe_finsetCard] at hle
    exact hle.trans (by exact_mod_cast hcard)

/-- `VisitsAtMost` is monotone in the visit bound `k`. -/
@[gcongr]
theorem VisitsAtMost.mono {s : ωSequence α} {B : Set α} {k₁ k₂ : ℕ}
    (h : VisitsAtMost s B k₁) (hle : k₁ ≤ k₂) : VisitsAtMost s B k₂ :=
  h.trans (by exact_mod_cast hle)

/-- `VisitsAtMost` depends only on the set of time indices where the sequence hits the target. -/
theorem visitsAtMost_congr {β : Type*} {s₁ : ωSequence α} {s₂ : ωSequence β}
    {B₁ : Set α} {B₂ : Set β} {k : ℕ} (h : ∀ t : ℕ, s₁ t ∈ B₁ ↔ s₂ t ∈ B₂) :
    VisitsAtMost s₁ B₁ k ↔ VisitsAtMost s₂ B₂ k := by
  have heq : { t : ℕ | s₁ t ∈ B₁ } = { t : ℕ | s₂ t ∈ B₂ } := Set.ext h
  unfold VisitsAtMost
  rw [heq]

/-- `VisitsAtMost` is antitone in the target subset `B`. -/
theorem VisitsAtMost.anti {s : ωSequence α} {B₁ B₂ : Set α} {k : ℕ}
    (h : VisitsAtMost s B₂ k) (hsub : B₁ ⊆ B₂) : VisitsAtMost s B₁ k :=
  (Set.encard_le_encard (s := { t : ℕ | s t ∈ B₁ }) (t := { t : ℕ | s t ∈ B₂ })
    (fun _ ht ↦ hsub ht)).trans h

/-- Visiting `B` at most `0` times means never visiting `B`. -/
theorem visitsAtMost_zero_iff {s : ωSequence α} {B : Set α} :
    VisitsAtMost s B 0 ↔ ∀ t : ℕ, s t ∉ B := by
  rw [visitsAtMost_iff_exists_finset]
  constructor
  · rintro ⟨I, hcard, hsub⟩ t ht
    have hI : I = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact Finset.notMem_empty t (hI ▸ hsub t ht)
  · intro h
    exact ⟨∅, le_rfl, fun t ht ↦ absurd ht (h t)⟩

/-- If `s` visits `B` at most `k` times, then the set of visit indices is finite. -/
theorem VisitsAtMost.finite_visits {s : ωSequence α} {B : Set α} {k : ℕ}
    (h : VisitsAtMost s B k) : { t : ℕ | s t ∈ B }.Finite :=
  Set.finite_of_encard_le_coe h

/-- If `s` visits `B` at most `k` times, then `s` does not visit `B` infinitely often. -/
theorem VisitsAtMost.not_frequently {s : ωSequence α} {B : Set α} {k : ℕ}
    (h : VisitsAtMost s B k) : ¬ ∃ᶠ t in atTop, s t ∈ B := by
  rw [Nat.frequently_atTop_iff_infinite]
  exact h.finite_visits.not_infinite

/-- If `s` visits `B` at most `k` times, then `Inf(s) ∩ B = ∅`. -/
theorem VisitsAtMost.infOcc_inter_eq_empty {s : ωSequence α} {B : Set α} {k : ℕ}
    (h : VisitsAtMost s B k) : s.infOcc ∩ B = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hxB
  have hfreq : ∃ᶠ t in atTop, s t ∈ B := hx.mono (fun t ht ↦ ht ▸ hxB)
  exact h.not_frequently hfreq

/-- Visiting `B` finitely often is equivalent to visiting `B` at most `k` times for some `k`. -/
theorem finite_visits_iff_exists_visitsAtMost {s : ωSequence α} {B : Set α} :
    { t : ℕ | s t ∈ B }.Finite ↔ ∃ k : ℕ, VisitsAtMost s B k := by
  constructor
  · intro hfin
    refine ⟨hfin.toFinset.card, ?_⟩
    rw [visitsAtMost_iff_exists_finset]
    exact ⟨hfin.toFinset, le_rfl, fun t ht ↦ hfin.mem_toFinset.mpr ht⟩
  · rintro ⟨_, hk⟩
    exact hk.finite_visits

end Visits

section Automata

variable {State Symbol : Type*}

/-- For a finite state space, a `Cslib.Automata.NA.Buchi` automaton accepts `w` if and only if
there exists a run `ρ` on `w` with `Inf(ρ) ∩ Q_Acc ≠ ∅` (`main.tex:189`). -/
theorem buchi_accepts_iff_infOcc [Finite State] (A : NA.Buchi State Symbol)
    (w : ωSequence Symbol) :
    Accepts A w ↔ ∃ ρ : ωSequence State, A.Run w ρ ∧ (ρ.infOcc ∩ A.accept).Nonempty := by
  constructor
  · rintro ⟨ρ, hrun, hfreq⟩
    obtain ⟨q, hqAcc, hqInf⟩ := ωSequence.frequently_in_finite_type.mp hfreq
    exact ⟨ρ, hrun, ⟨q, hqInf, hqAcc⟩⟩
  · rintro ⟨ρ, hrun, ⟨q, hqInf, hqAcc⟩⟩
    exact ⟨ρ, hrun, ωSequence.frequently_in_finite_type.mpr ⟨q, hqAcc, hqInf⟩⟩

/-- A Universal Co-Büchi Automaton (UCA) `A_c = (Σ, Q, Q_0, δ, Q_Acc)` (`main.tex:190`), extending
`Cslib.Automata.NA` with accepting states `accept`. -/
structure UCA (State Symbol : Type*) extends NA State Symbol where
  /-- The set of co-Büchi accepting (to-be-visited-finitely-often) states `Q_Acc`. -/
  accept : Set State

/-- A UCA accepts an infinite word `w` if every run `ρ` on `w` satisfies `Inf(ρ) ∩ Q_Acc = ∅`
(`main.tex:190`). -/
instance instOmegaAcceptorUCA : ωAcceptor (UCA State Symbol) Symbol where
  Accepts (A : UCA State Symbol) (w : ωSequence Symbol) :=
    ∀ ρ : ωSequence State, A.Run w ρ → ρ.infOcc ∩ A.accept = ∅

/-- Characterization of UCA acceptance (`main.tex:190`). -/
theorem uca_accepts_iff (A : UCA State Symbol) (w : ωSequence Symbol) :
    Accepts A w ↔ ∀ ρ : ωSequence State, A.Run w ρ → ρ.infOcc ∩ A.accept = ∅ :=
  by rfl

/-- For a finite state space, UCA acceptance is equivalent to every run visiting `accept` only
finitely often. -/
theorem uca_accepts_iff_not_frequently [Finite State] (A : UCA State Symbol)
    (w : ωSequence Symbol) :
    Accepts A w ↔ ∀ ρ : ωSequence State, A.Run w ρ → ¬ ∃ᶠ t in atTop, ρ t ∈ A.accept := by
  rw [uca_accepts_iff]
  constructor
  · intro h ρ hrun hfreq
    obtain ⟨q, hqAcc, hqInf⟩ := ωSequence.frequently_in_finite_type.mp hfreq
    have hmem : q ∈ ρ.infOcc ∩ A.accept := ⟨hqInf, hqAcc⟩
    rw [h ρ hrun] at hmem
    exact hmem
  · intro h ρ hrun
    ext q
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hqInf hqAcc
    exact h ρ hrun (ωSequence.frequently_in_finite_type.mpr ⟨q, hqAcc, hqInf⟩)

/-- A $k$-Universal Co-Büchi Automaton ($k$-UCA) `A_{c,k} = (Σ, Q, Q_0, δ, Q_Acc)`
(`main.tex:192`), accepting a word `w` iff every run on `w` visits `accept` at most `k` times. -/
structure BoundedUCA (State Symbol : Type*) extends NA State Symbol where
  /-- The set of co-Büchi states `Q_Acc`. -/
  accept : Set State
  /-- Upper bound `k` on the number of visits to `accept`. -/
  bound : ℕ

/-- A $k$-UCA accepts `w` if every run `ρ` on `w` visits `accept` at most `bound` times
(`main.tex:192`). -/
instance instOmegaAcceptorBoundedUCA : ωAcceptor (BoundedUCA State Symbol) Symbol where
  Accepts (A : BoundedUCA State Symbol) (w : ωSequence Symbol) :=
    ∀ ρ : ωSequence State, A.Run w ρ → VisitsAtMost ρ A.accept A.bound

/-- Characterization of $k$-UCA acceptance (`main.tex:192`). -/
theorem boundedUCA_accepts_iff (A : BoundedUCA State Symbol) (w : ωSequence Symbol) :
    Accepts A w ↔ ∀ ρ : ωSequence State, A.Run w ρ → VisitsAtMost ρ A.accept A.bound :=
  by rfl

/-- View a `Cslib.Automata.NA.Buchi` automaton as a UCA with the same underlying states, initial
states, transition relation, and accepting set (`main.tex:196`). -/
def toUCA (A : NA.Buchi State Symbol) : UCA State Symbol where
  toNA := A.toNA
  accept := A.accept

/-- Underlying `NA` projection of `toUCA`. -/
@[simp]
theorem toUCA_toNA (A : NA.Buchi State Symbol) : (toUCA A).toNA = A.toNA := by rfl

/-- Accepting set of `toUCA`. -/
@[simp]
theorem toUCA_accept (A : NA.Buchi State Symbol) : (toUCA A).accept = A.accept := by rfl

/-- View a `Cslib.Automata.NA.Buchi` automaton as a $k$-UCA with bound `k` and the same underlying
structure (`main.tex:197-198`). -/
def toBoundedUCA (A : NA.Buchi State Symbol) (k : ℕ) : BoundedUCA State Symbol where
  toNA := A.toNA
  accept := A.accept
  bound := k

/-- Underlying `NA` projection of `toBoundedUCA`. -/
@[simp]
theorem toBoundedUCA_toNA (A : NA.Buchi State Symbol) (k : ℕ) :
    (toBoundedUCA A k).toNA = A.toNA := by rfl

/-- Accepting set of `toBoundedUCA`. -/
@[simp]
theorem toBoundedUCA_accept (A : NA.Buchi State Symbol) (k : ℕ) :
    (toBoundedUCA A k).accept = A.accept := by rfl

/-- Visit bound of `toBoundedUCA`. -/
@[simp]
theorem toBoundedUCA_bound (A : NA.Buchi State Symbol) (k : ℕ) :
    (toBoundedUCA A k).bound = k := by rfl

/-- A run of `A` is literally a run of `toUCA A`. -/
theorem run_toUCA_iff (A : NA.Buchi State Symbol) (w : ωSequence Symbol) (ρ : ωSequence State) :
    (toUCA A).Run w ρ ↔ A.Run w ρ :=
  ⟨fun h ↦ ⟨h.start, h.trans⟩, fun h ↦ ⟨h.start, h.trans⟩⟩

/-- A run of `A` is literally a run of `toBoundedUCA A k`. -/
theorem run_toBoundedUCA_iff (A : NA.Buchi State Symbol) (k : ℕ) (w : ωSequence Symbol)
    (ρ : ωSequence State) :
    (toBoundedUCA A k).Run w ρ ↔ A.Run w ρ :=
  ⟨fun h ↦ ⟨h.start, h.trans⟩, fun h ↦ ⟨h.start, h.trans⟩⟩

/-- Duality between an NBA `A_b` and the UCA `A_c` with the same structure:
$L(\Aa_b) = \overline{L(\Aa_c)}$ (`main.tex:196`). -/
theorem language_buchi_eq_compl_uca [Finite State] (A : NA.Buchi State Symbol) :
    language A = (language (toUCA A))ᶜ := by
  apply ωLanguage.mem_ext
  intro w
  change w ∈ language A ↔ w ∉ language (toUCA A)
  rw [mem_language, mem_language, buchi_accepts_iff_infOcc, uca_accepts_iff]
  constructor
  · rintro ⟨ρ, hrun, hne⟩ huca
    have hempty := huca ρ ((run_toUCA_iff A w ρ).mpr hrun)
    exact hne.ne_empty hempty
  · intro hnot
    classical
    by_contra hnb
    apply hnot
    intro ρ hrun
    by_contra hne
    apply hnb
    exact ⟨ρ, (run_toUCA_iff A w ρ).mp hrun, Set.nonempty_iff_ne_empty.mpr hne⟩

/-- Dual form of NBA/UCA duality: $L(\Aa_c) = \overline{L(\Aa_b)}$ (`main.tex:242`). -/
theorem language_uca_eq_compl_buchi [Finite State] (A : NA.Buchi State Symbol) :
    language (toUCA A) = (language A)ᶜ := by
  rw [language_buchi_eq_compl_uca, compl_compl]

/-- Monotonicity of $k$-UCA languages: if `k₁ ≤ k₂`, then
$L(\Aa_{c,k_1}) \subseteq L(\Aa_{c,k_2})$ (`main.tex:197`). -/
theorem language_boundedUCA_mono (A : NA.Buchi State Symbol) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    language (toBoundedUCA A k₁) ≤ language (toBoundedUCA A k₂) := by
  intro w hw
  change w ∈ language (toBoundedUCA A k₁) at hw
  change w ∈ language (toBoundedUCA A k₂)
  rw [mem_language, boundedUCA_accepts_iff] at hw ⊢
  intro ρ hrun
  exact (hw ρ ((run_toBoundedUCA_iff A k₁ w ρ).mpr ((run_toBoundedUCA_iff A k₂ w ρ).mp hrun))).mono
    hle

/-- Every $k$-UCA language is contained in the corresponding UCA language:
$L(\Aa_{c,k}) \subseteq L(\Aa_c)$ (`main.tex:198`). -/
theorem language_boundedUCA_le_uca (A : NA.Buchi State Symbol) (k : ℕ) :
    language (toBoundedUCA A k) ≤ language (toUCA A) := by
  intro w hw
  change w ∈ language (toBoundedUCA A k) at hw
  change w ∈ language (toUCA A)
  rw [mem_language, boundedUCA_accepts_iff] at hw
  rw [mem_language, uca_accepts_iff]
  intro ρ hrun
  have hrun' := (run_toBoundedUCA_iff A k w ρ).mpr ((run_toUCA_iff A w ρ).mp hrun)
  exact (hw ρ hrun').infOcc_inter_eq_empty

/-- Unconditional disjointness between a $k$-UCA language and the corresponding NBA language
(requiring no finiteness hypothesis). -/
theorem disjoint_language_boundedUCA_buchi (A : NA.Buchi State Symbol) (k : ℕ) :
    Disjoint (language (toBoundedUCA A k)) (language A) := by
  rw [disjoint_iff]
  apply ωLanguage.mem_ext
  intro w
  change (w ∈ language (toBoundedUCA A k) ∧ w ∈ language A) ↔ False
  simp only [iff_false, not_and]
  intro huca hbuchi
  rw [mem_language, boundedUCA_accepts_iff] at huca
  obtain ⟨ρ, hrun, hfreq⟩ := (mem_language A w).mp hbuchi
  exact (huca ρ ((run_toBoundedUCA_iff A k w ρ).mpr hrun)).not_frequently hfreq

end Automata

end Papers.arxiv_2311_07695
