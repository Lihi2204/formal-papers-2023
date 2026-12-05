module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rystsov, Marek Szykuła, "Primitive
   Automata that are Synchronizing", arXiv:2307.01302, https://arxiv.org/abs/2307.01302.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Nat.Prime.Basic
public import Papers.arxiv_2307_01302.Defs

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Known Cases of Primitive Synchronizing Automata

Formalization of Section 3.1 ("Known Cases") and conjecture structural lemmas from
*Primitive Automata that are Synchronizing* by Igor Rystsov and Marek Szykuła
(`arXiv:2307.01302`, lines 227–257 and 112, 333–341).

All cited literature results are proved unconditionally under standard Lean axioms.

## Main results

- `primitiveMonoid_transitive_or_zeroTransitive` &
  `primitive_stronglyConnected_or_zeroTransitive` (`prop:PrimitiveStronglyConnected`,
  lines 235–237): for `n ≥ 3`, a primitive automaton is either strongly connected or
  `0`-transitive.
- `IsZeroTransitiveAutomaton.isSynchronizing` (line 238): every `0`-transitive automaton
  is synchronizing.
- `isAperiodicMonoid_tfae`: equivalence of semigroup-subgroup aperiodicity, absence of
  non-trivial cycles, and the finite-monoid identity `∃ k, f ^ (k + 1) = f ^ k`.
- `aperiodic_isSynchronizing_iff` (Proposition, lines 243–245, Trahtman 2007): an
  aperiodic automaton is synchronizing iff some state is reachable from every state.
- `primitive_aperiodic_isSynchronizing` (line 242): for `n ≥ 3`, a primitive aperiodic
  automaton is synchronizing.
- `corollary_prime_fullCycle` (Corollary, lines 250–256, Pin 1978): an automaton with
  prime state count containing a full cyclic permutation in its transition monoid is
  primitive, and is synchronizing iff it has a non-permutational letter.
- `strongConjecture_imp_weakConjecture` & `IsSemiconstant.satisfiesStrongCond3`:
  relations between the Weak/Strong Conjectures and semiconstant transformations.
-/

public section

namespace Papers.arxiv_2307_01302

open Cslib Polynomial

universe u v

/-! ### Proposition 1: Primitive Automata Are Strongly Connected or 0-Transitive
(`prop:PrimitiveStronglyConnected`, lines 235–238) -/

section PrimitiveDichotomy

variable {Q : Type u} {α : Type v}

/-- The Rees congruence `△_Q ∪ (S × S)` associated to an `M`-invariant subset `S ⊆ Q`. -/
private def reesRel (S : Set Q) : Q → Q → Prop :=
  fun x y ↦ x = y ∨ (x ∈ S ∧ y ∈ S)

private lemma reesRel_isCongruence {M : Submonoid (Function.End Q)} {S : Set Q}
    (hS : ∀ f ∈ M, ∀ x ∈ S, f x ∈ S) : IsCongruence M (reesRel S) := by
  rw [isCongruence_iff]
  refine ⟨⟨fun _ ↦ Or.inl rfl, ?_, ?_⟩, ?_⟩
  · intro x y hxy
    rcases hxy with rfl | ⟨hx, hy⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hy, hx⟩
  · intro x y z hxy hyz
    rcases hxy with rfl | ⟨hx, hy⟩
    · exact hyz
    · rcases hyz with rfl | ⟨_, hz⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hz⟩
  · rw [isInvariant_iff]
    intro f hf x y hxy
    rcases hxy with rfl | ⟨hx, hy⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hS f hf x hx, hS f hf y hy⟩

/-- Proposition (`prop:PrimitiveStronglyConnected`, lines 235–237):
For `|Q| ≥ 3`, a primitive transformation monoid `(Q, M)` is either transitive
(strongly connected) or `0`-transitive. -/
theorem primitiveMonoid_transitive_or_zeroTransitive [Fintype Q]
    (hcard : 3 ≤ Fintype.card Q) {M : Submonoid (Function.End Q)}
    (hprim : IsPrimitiveMonoid M) :
    IsTransitive M ∨ IsZeroTransitive M := by
  have hInvDich : ∀ S : Set Q, (∀ f ∈ M, ∀ x ∈ S, f x ∈ S) →
      S.Subsingleton ∨ S = Set.univ := by
    intro S hS
    have htriv := (isPrimitiveMonoid_iff M).mp hprim (reesRel S) (reesRel_isCongruence hS)
    rw [isTrivialRel_iff] at htriv
    rcases htriv with hEq | hTop
    · left
      intro x hx y hy
      have hxy : reesRel S x y := Or.inr ⟨hx, hy⟩
      rw [hEq] at hxy
      exact hxy
    · right
      have hnt : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      ext x
      simp only [Set.mem_univ, iff_true]
      obtain ⟨y, hy⟩ := exists_ne x
      have hxy : reesRel S x y := by rw [hTop]; trivial
      rcases hxy with h | ⟨hx, _⟩
      · exact absurd h hy.symm
      · exact hx
  have hReachDich : ∀ q : Q, IsSink M q ∨ ∀ t : Q, ∃ f ∈ M, f q = t := by
    intro q
    let R : Set Q := {t | ∃ f ∈ M, f q = t}
    have hRinv : ∀ g ∈ M, ∀ x ∈ R, g x ∈ R := by
      rintro g hg x ⟨f, hf, rfl⟩
      exact ⟨g * f, M.mul_mem hg hf, rfl⟩
    rcases hInvDich R hRinv with hsub | huniv
    · left
      rw [isSink_iff]
      intro f hf
      exact hsub ⟨f, hf, rfl⟩ ⟨1, M.one_mem, rfl⟩
    · right
      intro t
      have ht : t ∈ R := by rw [huniv]; trivial
      exact ht
  have hSinkUniq : ∀ q₁ q₂ : Q, IsSink M q₁ → IsSink M q₂ → q₁ = q₂ := by
    intro q₁ q₂ h₁ h₂
    by_contra hne
    let S : Set Q := {q₁, q₂}
    have hSinv : ∀ f ∈ M, ∀ x ∈ S, f x ∈ S := by
      intro f hf x hx
      rcases hx with hq1 | hq2
      · rw [hq1]
        exact Or.inl ((isSink_iff M q₁).mp h₁ f hf)
      · rw [hq2]
        exact Or.inr ((isSink_iff M q₂).mp h₂ f hf)
    rcases hInvDich S hSinv with hsub | huniv
    · exact hne (hsub (Set.mem_insert q₁ {q₂}) (Set.mem_insert_of_mem q₁ rfl))
    · have hle : Fintype.card Q ≤ 2 := by
        rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, ← huniv]
        exact (Set.ncard_insert_le q₁ {q₂}).trans (by simp)
      omega
  by_cases hsink : ∃ q₀ : Q, IsSink M q₀
  · right
    rcases hsink with ⟨q₀, hq₀⟩
    rw [isZeroTransitive_iff]
    refine ⟨q₀, hq₀, fun q hq ↦ hSinkUniq q q₀ hq hq₀, fun q hqne ↦ ?_⟩
    exact (hReachDich q).resolve_left fun hq ↦ hqne (hSinkUniq q q₀ hq hq₀)
  · left
    rw [isTransitive_iff]
    intro s t
    exact (hReachDich s).resolve_left (fun hs ↦ hsink ⟨s, hs⟩) t

/-- Proposition (`prop:PrimitiveStronglyConnected`, lines 235–237):
For `|Q| ≥ 3`, a primitive automaton `(Q, α, δ)` is either strongly connected or
`0`-transitive. -/
theorem primitive_stronglyConnected_or_zeroTransitive [Fintype Q]
    (hcard : 3 ≤ Fintype.card Q) {A : FLTS Q α} (hprim : IsPrimitive A) :
    IsStronglyConnected A ∨ IsZeroTransitiveAutomaton A :=
  (primitiveMonoid_transitive_or_zeroTransitive hcard ((isPrimitive_iff A).mp hprim)).imp
    (isStronglyConnected_iff A).mpr (isZeroTransitiveAutomaton_iff A).mpr

/-- Every `0`-transitive transformation monoid is synchronizing (Section 3.1, line 238). -/
theorem IsZeroTransitive.isSynchronizingMonoid [Finite Q] {M : Submonoid (Function.End Q)}
    (h0 : IsZeroTransitive M) : IsSynchronizingMonoid M := by
  rcases (isZeroTransitive_iff M).mp h0 with ⟨q₀, hsink, _, hreach⟩
  have : Nonempty Q := ⟨q₀⟩
  rw [isSynchronizingMonoid_iff_forall_compressible]
  intro s t
  rw [isCompressible_iff]
  have toSink : ∀ x : Q, ∃ f ∈ M, f x = q₀ := by
    intro x
    by_cases hx : x = q₀
    · exact ⟨1, M.one_mem, hx⟩
    · exact hreach x hx q₀
  obtain ⟨f, hfM, hfs⟩ := toSink s
  obtain ⟨g, hgM, hgt⟩ := toSink (f t)
  refine ⟨g * f, M.mul_mem hgM hfM, ?_⟩
  change g (f s) = g (f t)
  rw [hfs, (isSink_iff M q₀).mp hsink g hgM, hgt]

/-- Every `0`-transitive automaton is synchronizing (Section 3.1, line 238). -/
theorem IsZeroTransitiveAutomaton.isSynchronizing [Finite Q] {A : FLTS Q α}
    (h0 : IsZeroTransitiveAutomaton A) : IsSynchronizing A :=
  (isSynchronizing_iff A).mpr
    (IsZeroTransitive.isSynchronizingMonoid ((isZeroTransitiveAutomaton_iff A).mp h0))

end PrimitiveDichotomy

/-! ### Proposition 2: Trahtman's Characterization of Aperiodic Synchronizing Automata
(Section 3.1, lines 240–245) -/

section Aperiodic

variable {Q : Type u} {α : Type v}

private lemma end_pow_apply (f : Function.End Q) (n : ℕ) (q : Q) :
    (f ^ n) q = (fun x ↦ f x)^[n] q := by
  let ff : Q → Q := f
  change (f ^ n) q = ff^[n] q
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change ff ((f ^ n) q) = ff^[n + 1] q
    rw [Function.iterate_succ_apply', ih]

/-- Three equivalent characterizations of an aperiodic finite transformation monoid
(Section 3.1, line 240):
1. `IsAperiodicMonoid M` (no non-trivial semigroup subgroups),
2. no transformation in `M` has a cycle of length `≥ 2`,
3. every `f ∈ M` satisfies `f ^ (k + 1) = f ^ k` for some `k : ℕ`. -/
theorem isAperiodicMonoid_tfae [Finite Q] (M : Submonoid (Function.End Q)) :
    List.TFAE [
      IsAperiodicMonoid M,
      ∀ f ∈ M, ∀ q : Q, ∀ d : ℕ, 0 < d → (fun x ↦ f x)^[d] q = q → f q = q,
      ∀ f ∈ M, ∃ k : ℕ, f ^ (k + 1) = f ^ k
    ] := by
  tfae_have 1 → 2 := by
    intro hap f hfM q d hd hfd
    let ff : Q → Q := f
    have hinf : ¬ Function.Injective (fun n : ℕ ↦ (fun x : Q ↦ (f ^ (n + 1)) x)) := by
      intro hinj
      exact not_finite_iff_infinite.mpr (Infinite.of_injective _ hinj) inferInstance
    rw [Function.Injective] at hinf
    push Not at hinf
    obtain ⟨a, b, hab_fun, hne⟩ := hinf
    have hab : f ^ (a + 1) = f ^ (b + 1) := hab_fun
    clear hab_fun
    wlog hlt : a < b generalizing a b
    · exact this b a hne.symm hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    set r := a + 1
    set p := b - a
    have hr_pos : 0 < r := Nat.succ_pos a
    have hp_pos : 0 < p := Nat.sub_pos_of_lt hlt
    have hper : ∀ m : ℕ, r ≤ m → f ^ (m + p) = f ^ m := by
      intro m hm
      have hrb : r + p = b + 1 := by omega
      have h1 : f ^ (r + p) = f ^ r := hrb ▸ hab.symm
      calc f ^ (m + p) = f ^ (m - r + (r + p)) := by congr 1; omega
        _ = f ^ (m - r) * f ^ (r + p) := pow_add f _ _
        _ = f ^ (m - r) * f ^ r := by rw [h1]
        _ = f ^ m := by rw [← pow_add]; congr 1; omega
    have hper_mul : ∀ m c : ℕ, r ≤ m → f ^ (m + c * p) = f ^ m := by
      intro m c hm
      induction c with
      | zero => simp
      | succ c ih =>
        calc f ^ (m + (c + 1) * p) = f ^ ((m + c * p) + p) := by congr 1; ring
          _ = f ^ (m + c * p) := hper _ (by omega)
          _ = f ^ m := ih
    let H : Set (Function.End Q) := {g | ∃ m : ℕ, r ≤ m ∧ g = f ^ m}
    have hH : IsSubgroupOf M H := by
      rw [isSubgroupOf_iff]
      refine ⟨?_, ?_, ?_⟩
      · rintro g ⟨m, _, rfl⟩
        exact M.pow_mem hfM m
      · rintro g₁ ⟨m₁, hm₁, rfl⟩ g₂ ⟨m₂, hm₂, rfl⟩
        exact ⟨m₁ + m₂, by omega, (pow_add f m₁ m₂).symm⟩
      · refine ⟨f ^ (r * p), ⟨r * p, Nat.le_mul_of_pos_right r hp_pos, rfl⟩, ?_, ?_⟩
        · rintro g ⟨m, hm, rfl⟩
          have hmul1 : f ^ (r * p) * f ^ m = f ^ m := by
            rw [← pow_add, add_comm]
            exact hper_mul m r hm
          have hmul2 : f ^ m * f ^ (r * p) = f ^ m := by
            rw [← pow_add]
            exact hper_mul m r hm
          exact ⟨hmul1, hmul2⟩
        · rintro g ⟨m, hm, rfl⟩
          set c := m + r
          have hge : r ≤ c * p - m := by
            have : m + r ≤ c * p := Nat.le_mul_of_pos_right (m + r) hp_pos
            omega
          refine ⟨f ^ (c * p - m), ⟨c * p - m, hge, rfl⟩, ?_, ?_⟩
          · rw [← pow_add, show m + (c * p - m) = r * p + m * p by
              have : m ≤ c * p := le_trans (Nat.le_add_right m r) (Nat.le_mul_of_pos_right _ hp_pos)
              have : c * p = m * p + r * p := Nat.add_mul m r p
              omega]
            exact hper_mul (r * p) m (Nat.le_mul_of_pos_right r hp_pos)
          · rw [← pow_add, show c * p - m + m = r * p + m * p by
              have : m ≤ c * p := le_trans (Nat.le_add_right m r) (Nat.le_mul_of_pos_right _ hp_pos)
              have : c * p = m * p + r * p := Nat.add_mul m r p
              omega]
            exact hper_mul (r * p) m (Nat.le_mul_of_pos_right r hp_pos)
    have hsub : H.Subsingleton := (isAperiodicMonoid_iff M).mp hap H hH
    have heq : f ^ (r + 1) = f ^ r :=
      hsub ⟨r + 1, by omega, rfl⟩ ⟨r, le_rfl, rfl⟩
    have hstep : ∀ n : ℕ, r ≤ n → f ^ (n + 1) = f ^ n := by
      intro n hn
      calc f ^ (n + 1) = f ^ (n - r) * f ^ (r + 1) := by rw [← pow_add]; congr 1; omega
        _ = f ^ (n - r) * f ^ r := by rw [heq]
        _ = f ^ n := by rw [← pow_add]; congr 1; omega
    set N := r * d
    have hNr : r ≤ N := Nat.le_mul_of_pos_right r hd
    have hNfix : ff^[N] q = q := by
      have : ∀ c : ℕ, ff^[c * d] q = q := by
        intro c
        induction c with
        | zero => simp
        | succ c ih =>
          rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih]
          exact hfd
      exact this r
    have hN1 := congrFun (hstep N hNr) q
    rw [end_pow_apply, end_pow_apply] at hN1
    change ff^[N + 1] q = ff^[N] q at hN1
    rw [Function.iterate_succ_apply', hNfix] at hN1
    exact hN1
  tfae_have 2 → 3 := by
    intro hnocyc f hfM
    have : Fintype Q := Fintype.ofFinite Q
    let ff : Q → Q := f
    refine ⟨Fintype.card Q, ?_⟩
    funext q
    rw [end_pow_apply, end_pow_apply]
    change ff^[Fintype.card Q + 1] q = ff^[Fintype.card Q] q
    obtain ⟨i, j, hij, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (Fintype.card Q + 1) ↦ ff^[k.val] q) (by simp)
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hij.symm hEq.symm
        (lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hij (Fin.ext h).symm))
    have hper : ff^[j.val - i.val] (ff^[i.val] q) = ff^[i.val] q := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), hEq]
    have hfix : ff (ff^[i.val] q) = ff^[i.val] q :=
      hnocyc f hfM (ff^[i.val] q) (j.val - i.val) (Nat.sub_pos_of_lt hlt) hper
    have hconst : ∀ m : ℕ, i.val ≤ m → ff^[m] q = ff^[i.val] q := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m _ ih => rw [Function.iterate_succ_apply', ih, hfix]
    have hi : i.val ≤ Fintype.card Q := Nat.le_of_lt_succ i.isLt
    rw [hconst (Fintype.card Q + 1) (by omega), hconst (Fintype.card Q) hi]
  tfae_have 3 → 1 := by
    intro hpow
    rw [isAperiodicMonoid_iff]
    intro H hH
    rcases (isSubgroupOf_iff M H).mp hH with ⟨hHM, hmul, e, heH, hid, hinv⟩
    intro g₁ hg₁ g₂ hg₂
    have hEq_e : ∀ g ∈ H, g = e := by
      intro g hgH
      obtain ⟨k, hk⟩ := hpow g (hHM hgH)
      obtain ⟨g', hg'H, hgg', _⟩ := hinv g hgH
      have hkp : ∀ n : ℕ, n ≥ 1 → g ^ n ∈ H := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simpa only [pow_one] using hgH
        | succ n _ ih => rw [pow_succ]; exact hmul _ ih _ hgH
      have hcancel : ∀ n : ℕ, n ≥ 1 → (g ^ n) * (g' ^ n) = e := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simpa only [pow_one] using hgg'
        | succ n hn' ih =>
          calc g ^ (n + 1) * g' ^ (n + 1)
              = (g ^ n * g) * (g' * g' ^ n) := by rw [pow_succ, pow_succ']
            _ = g ^ n * (g * g') * g' ^ n := by simp only [mul_assoc]
            _ = g ^ n * e * g' ^ n := by rw [hgg']
            _ = g ^ n * g' ^ n := by rw [(hid _ (hkp n hn')).2]
            _ = e := ih
      have hk2 : g ^ (k + 2) = g ^ (k + 1) := by
        calc g ^ (k + 2) = g ^ (k + 1) * g := pow_succ g (k + 1)
          _ = g ^ k * g := by rw [hk]
          _ = g ^ (k + 1) := (pow_succ g k).symm
      have hstep : g * e = e := by
        calc g * e = g * (g ^ (k + 1) * g' ^ (k + 1)) := by rw [hcancel (k + 1) (Nat.succ_pos k)]
          _ = (g * g ^ (k + 1)) * g' ^ (k + 1) := by rw [mul_assoc]
          _ = g ^ (k + 2) * g' ^ (k + 1) := by rw [← pow_succ']
          _ = g ^ (k + 1) * g' ^ (k + 1) := by rw [hk2]
          _ = e := hcancel (k + 1) (Nat.succ_pos k)
      rw [← (hid g hgH).2, hstep]
    rw [hEq_e g₁ hg₁, hEq_e g₂ hg₂]
  tfae_finish

/-- Proposition (Trahtman 2007, Lemma 6; Section 3.1, lines 243–245):
A finite aperiodic transformation monoid is synchronizing if and only if there is a state
`q ∈ Q` reachable from every state `p ∈ Q`. -/
theorem aperiodicMonoid_isSynchronizing_iff [Finite Q] {M : Submonoid (Function.End Q)}
    (hap : IsAperiodicMonoid M) :
    IsSynchronizingMonoid M ↔ ∃ q : Q, ∀ p : Q, ∃ f ∈ M, f p = q := by
  constructor
  · intro hsync
    rcases (isSynchronizingMonoid_iff M).mp hsync with ⟨f, hfM, hrank⟩
    rcases (rank_eq_one_iff f).mp hrank with ⟨q, hq⟩
    exact ⟨q, fun p ↦ ⟨f, hfM, hq p⟩⟩
  · rintro ⟨q, hq⟩
    classical
    have : Nonempty Q := ⟨q⟩
    have : Fintype Q := Fintype.ofFinite Q
    have hpow := ((isAperiodicMonoid_tfae M).out 1 3).mp hap
    have hne : ∃ r : ℕ, ∃ f ∈ M, rank f = r :=
      ⟨rank (1 : Function.End Q), 1, M.one_mem, rfl⟩
    set r := Nat.find hne
    obtain ⟨f, hfM, hfr⟩ := Nat.find_spec hne
    let ff : Q → Q := f
    have hfix : ∀ x ∈ M, ∀ s ∈ Set.range ff, f (x s) = s := by
      intro x hxM s hs
      let h : Function.End Q := f * x
      let hf_fun : Q → Q := h
      have hhM : h ∈ M := M.mul_mem hfM hxM
      have hmaps : Set.MapsTo hf_fun (Set.range ff) (Set.range ff) := by
        rintro _ _
        exact ⟨x _, rfl⟩
      have hcard_ge : (Set.range ff).ncard ≤ (hf_fun '' Set.range ff).ncard := by
        have hcomp : hf_fun '' Set.range ff = Set.range (fun y : Q ↦ (h * f) y) :=
          (Set.range_comp hf_fun ff).symm
        rw [hcomp, ← rank_eq_ncard_range ff, ← rank_eq_ncard_range (fun y : Q ↦ (h * f) y)]
        have hmin : r ≤ rank (h * f) := Nat.find_min' hne ⟨h * f, M.mul_mem hhM hfM, rfl⟩
        exact hfr.symm ▸ hmin
      have hsub : hf_fun '' Set.range ff ⊆ Set.range ff := hmaps.image_subset
      have heq_img : hf_fun '' Set.range ff = Set.range ff :=
        Set.eq_of_subset_of_ncard_le hsub hcard_ge (Set.toFinite _)
      have hinj : Set.InjOn hf_fun (Set.range ff) := by
        have hfin : ((Set.range ff).toFinset.image hf_fun).card =
            (Set.range ff).toFinset.card := by
          rw [← Set.toFinset_image, ← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card',
            heq_img]
        have := Finset.injOn_of_card_image_eq hfin
        intro a ha b hb hab
        exact this (Set.mem_toFinset.mpr ha) (Set.mem_toFinset.mpr hb) hab
      obtain ⟨k, hk⟩ := hpow h hhM
      have hiter_mem : ∀ n : ℕ, ∀ y ∈ Set.range ff, hf_fun^[n] y ∈ Set.range ff := by
        intro n
        induction n with
        | zero => intro y hy; exact hy
        | succ n ih =>
          intro y hy
          rw [Function.iterate_succ_apply']
          exact hmaps (ih y hy)
      have hiter_inj : ∀ n : ℕ, Set.InjOn hf_fun^[n] (Set.range ff) := by
        intro n
        induction n with
        | zero => intro a _ b _ hab; exact hab
        | succ n ih =>
          intro a ha b hb hab
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hab
          exact ih ha hb (hinj (hiter_mem n a ha) (hiter_mem n b hb) hab)
      have hk_app := congrFun hk s
      rw [end_pow_apply, end_pow_apply] at hk_app
      change hf_fun^[k + 1] s = hf_fun^[k] s at hk_app
      rw [Function.iterate_succ_apply] at hk_app
      exact hiter_inj k (hmaps hs) hs hk_app
    have hsub : (Set.range ff).Subsingleton := by
      intro s₁ hs₁ s₂ hs₂
      obtain ⟨x₁, hx₁M, hx₁⟩ := hq s₁
      obtain ⟨x₂, hx₂M, hx₂⟩ := hq s₂
      have h1 : f q = s₁ := by rw [← hx₁]; exact hfix x₁ hx₁M s₁ hs₁
      have h2 : f q = s₂ := by rw [← hx₂]; exact hfix x₂ hx₂M s₂ hs₂
      exact h1.symm.trans h2
    have hrank1 : rank ff = 1 := by
      rw [rank_eq_one_iff]
      rcases Set.range_nonempty ff with ⟨y, hy⟩
      exact ⟨y, fun x ↦ hsub ⟨x, rfl⟩ hy⟩
    exact (isSynchronizingMonoid_iff M).mpr ⟨f, hfM, hrank1⟩

/-- Proposition (Trahtman 2007, Lemma 6; Section 3.1, lines 243–245):
An aperiodic automaton `(Q, α, δ)` is synchronizing if and only if it has a state `q ∈ Q`
reachable from all states. -/
theorem aperiodic_isSynchronizing_iff [Finite Q] {A : FLTS Q α} (hap : IsAperiodic A) :
    IsSynchronizing A ↔ ∃ q : Q, ∀ p : Q, ∃ f ∈ transitionMonoid A, f p = q := by
  rw [isSynchronizing_iff]
  exact aperiodicMonoid_isSynchronizing_iff ((isAperiodic_iff A).mp hap)

/-- Consequence of Propositions 1 and 2 (Section 3.1, line 242):
For `|Q| ≥ 3`, every primitive aperiodic automaton is synchronizing. -/
theorem primitive_aperiodic_isSynchronizing [Fintype Q] (hcard : 3 ≤ Fintype.card Q)
    {A : FLTS Q α} (hprim : IsPrimitive A) (hap : IsAperiodic A) :
    IsSynchronizing A := by
  rcases primitive_stronglyConnected_or_zeroTransitive hcard hprim with hsc | h0
  · rw [aperiodic_isSynchronizing_iff hap]
    have hne : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨q₀⟩ := hne
    exact ⟨q₀, fun p ↦ (isTransitive_iff _).mp ((isStronglyConnected_iff A).mp hsc) p q₀⟩
  · exact h0.isSynchronizing

end Aperiodic

/-! ### Corollary 1: Prime-State Automata with a Full Cyclic Permutation
(Pin 1978; Section 3.1, lines 247–256) -/

section PinPrimeCycle

variable {Q : Type u} {α : Type v}

/-- Given a full cycle `c` on a finite type `Q` of cardinality `p`, build an equivalence
`ZMod p ≃ Q` intertwining `+ 1` with `c`. -/
private noncomputable def fullCycleEquiv [Fintype Q] {p : ℕ} [NeZero p]
    (hcard : Fintype.card Q = p) {c : Equiv.Perm Q}
    (htrans : ∀ x y : Q, ∃ k : ℕ, (c ^ k) x = y) :
    { e : ZMod p ≃ Q // ∀ i : ZMod p, c (e i) = e (i + 1) } := by
  classical
  have hp_pos : 0 < p := NeZero.pos p
  have : Nonempty Q := Fintype.card_pos_iff.mp (hcard ▸ hp_pos)
  let q₀ : Q := Classical.arbitrary Q
  have hex : ∃ k : ℕ, 0 < k ∧ (c ^ k) q₀ = q₀ := by
    obtain ⟨i, j, hij, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (Fintype.card Q + 1) ↦ (c ^ k.val) q₀) (by simp)
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hij.symm hEq.symm
        (lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hij (Fin.ext h).symm))
    refine ⟨j.val - i.val, Nat.sub_pos_of_lt hlt, ?_⟩
    have h1 : (c ^ i.val) ((c ^ (j.val - i.val)) q₀) = (c ^ i.val) q₀ := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), hEq]
    exact (c ^ i.val).injective h1
  set m := Nat.find hex
  have hm_pos : 0 < m := (Nat.find_spec hex).1
  have hm_fix : (c ^ m) q₀ = q₀ := (Nat.find_spec hex).2
  have hpow_mod : ∀ k : ℕ, (c ^ k) q₀ = (c ^ (k % m)) q₀ := by
    intro k
    have hmul : ∀ t : ℕ, (c ^ (t * m)) q₀ = q₀ := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.succ_mul, add_comm, pow_add, Equiv.Perm.mul_apply, ih, hm_fix]
    have hdiv : k = k % m + (k / m) * m := by
      rw [mul_comm, Nat.mod_add_div]
    conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hmul]
  have hbij : Function.Bijective (fun i : Fin m ↦ (c ^ i.val) q₀) := by
    constructor
    · intro i j hEq
      dsimp only at hEq
      by_contra hne
      have hne_val : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
      have hcontra : ∀ x y : Fin m, x.val < y.val → (c ^ x.val) q₀ = (c ^ y.val) q₀ → False := by
        intro x y hlt hxy
        have hfix' : (c ^ (y.val - x.val)) q₀ = q₀ := by
          apply (c ^ x.val).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), hxy]
        exact Nat.find_min hex (by omega : y.val - x.val < m) ⟨Nat.sub_pos_of_lt hlt, hfix'⟩
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · exact hcontra i j hlt hEq
      · exact hcontra j i hgt hEq.symm
    · intro y
      obtain ⟨k, hk⟩ := htrans q₀ y
      refine ⟨⟨k % m, Nat.mod_lt k hm_pos⟩, ?_⟩
      dsimp only
      rw [← hpow_mod k, hk]
  have hmp : m = p := by
    have := Fintype.card_of_bijective hbij
    rw [Fintype.card_fin] at this
    exact this.trans hcard
  have hpow_mod_p : ∀ k : ℕ, (c ^ k) q₀ = (c ^ (k % p)) q₀ := hmp ▸ hpow_mod
  have hbij_zmod : Function.Bijective (fun i : ZMod p ↦ (c ^ i.val) q₀) := by
    have hcomp : (fun i : ZMod p ↦ (c ^ i.val) q₀) =
        (fun i : Fin m ↦ (c ^ i.val) q₀) ∘ (fun i : ZMod p ↦ ⟨i.val, hmp ▸ i.val_lt⟩) := rfl
    rw [hcomp]
    refine hbij.comp ?_
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro x y hxy
      have hval : x.val = y.val := congrArg Fin.val hxy
      exact ZMod.val_injective p hval
    · rw [ZMod.card, Fintype.card_fin, hmp]
  refine ⟨Equiv.ofBijective (fun i : ZMod p ↦ (c ^ i.val) q₀) hbij_zmod, fun i ↦ ?_⟩
  change c ((c ^ i.val) q₀) = (c ^ (i + 1).val) q₀
  have hsucc : c ((c ^ i.val) q₀) = (c ^ (i.val + 1)) q₀ := by
    rw [pow_succ', Equiv.Perm.mul_apply]
  rw [hsucc, hpow_mod_p (i.val + 1)]
  congr 2
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]

private lemma coeff_sum_range_monomial {R : Type*} [Semiring R] (p : ℕ) (f : ℕ → R) (n : ℕ) :
    (∑ i ∈ Finset.range p, monomial i (f i)).coeff n = if n < p then f n else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_monomial_apply]
  by_cases hn : n < p
  · simp only [hn, ↓reduceIte]
    rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn; simp [hbn]
    · intro hn'; exact absurd (Finset.mem_range.mpr hn) hn'
  · simp only [hn, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro b hb
    have hlt : b < p := Finset.mem_range.mp hb
    have hne : b ≠ n := by omega
    simp [hne]

/-- Characteristic-`p` orthogonality lemma for Pin's theorem: on `ZMod p` (prime `p`),
if `T` is a nonempty proper subset and `v : ZMod p → ZMod p` satisfies
`∑ j ∈ T, v (j - k) = 0` for all `k : ZMod p`, then `v = 0`.
Proof via Freshman's dream `X^p - 1 = (X - 1)^p` in `(ZMod p)[X]`. -/
private lemma pin_zmod_orthogonality {p : ℕ} (hp : p.Prime)
    (T : Finset (ZMod p)) (hTpos : 0 < T.card) (hTlt : T.card < p)
    (v : ZMod p → ZMod p)
    (horth : ∀ k : ZMod p, ∑ j ∈ T, v (j - k) = 0) :
    ∀ y : ZMod p, v y = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let P : (ZMod p)[X] :=
    ∑ j ∈ Finset.range p, monomial j (if (j : ZMod p) ∈ T then (1 : ZMod p) else 0)
  let U : (ZMod p)[X] :=
    ∑ i ∈ Finset.range p, monomial i (v (-(i : ZMod p)))
  have hPcoeff : ∀ j : ℕ, P.coeff j =
      if j < p then (if (j : ZMod p) ∈ T then (1 : ZMod p) else 0) else 0 :=
    coeff_sum_range_monomial p _
  have hUcoeff : ∀ i : ℕ, U.coeff i = if i < p then v (-(i : ZMod p)) else 0 :=
    coeff_sum_range_monomial p _
  have hPU_zero_ge : ∀ n : ℕ, 2 * p ≤ n → (P * U).coeff n = 0 := by
    intro n hn
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha : a < p
    · have hb : ¬ b < p := by omega
      simp [hUcoeff b, hb]
    · simp [hPcoeff a, ha]
  have hPU_sum_zero : ∀ k : ℕ, k < p → (P * U).coeff k + (P * U).coeff (k + p) = 0 := by
    intro k hk
    have hcoeff_at : ∀ m : ℕ, (P * U).coeff m =
        ∑ j ∈ Finset.range p, if j ≤ m ∧ m - j < p then
          (if (j : ZMod p) ∈ T then (1 : ZMod p) else 0) * v (-((m - j : ℕ) : ZMod p))
        else 0 := by
      intro m
      rw [coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ P.coeff a * U.coeff b)]
      trans ∑ j ∈ Finset.range (max (m + 1) p),
          if j ≤ m then P.coeff j * U.coeff (m - j) else 0
      · symm
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      · trans ∑ j ∈ Finset.range p, if j ≤ m then P.coeff j * U.coeff (m - j) else 0
        · rw [← Finset.sum_subset (Finset.range_mono (le_max_right (m + 1) p))]
          intro j _ hj
          simp only [Finset.mem_range] at hj
          split_ifs with hjm
          · simp [hPcoeff j, hj]
          · rfl
        · apply Finset.sum_congr rfl
          intro j hj
          have hjp : j < p := Finset.mem_range.mp hj
          rw [hPcoeff j, hUcoeff (m - j)]
          simp only [hjp, ↓reduceIte]
          by_cases hjm : j ≤ m
          · by_cases hsub : m - j < p
            · simp [hjm, hsub]
            · simp [hjm, hsub]
          · simp [hjm]
    rw [hcoeff_at k, hcoeff_at (k + p), ← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ Finset.range p,
        (if j ≤ k ∧ k - j < p then
          (if (j : ZMod p) ∈ T then (1 : ZMod p) else 0) * v (-((k - j : ℕ) : ZMod p)) else 0) +
        (if j ≤ k + p ∧ k + p - j < p then
          (if (j : ZMod p) ∈ T then (1 : ZMod p) else 0) * v (-((k + p - j : ℕ) : ZMod p))
        else 0) =
        if (j : ZMod p) ∈ T then v ((j : ZMod p) - (k : ZMod p)) else 0 := by
      intro j hj
      have hjp : j < p := Finset.mem_range.mp hj
      by_cases hjk : j ≤ k
      · have h1 : j ≤ k ∧ k - j < p := ⟨hjk, by omega⟩
        have h2 : ¬ (j ≤ k + p ∧ k + p - j < p) := by omega
        simp only [h1, h2, ↓reduceIte, add_zero]
        have hcast : -((k - j : ℕ) : ZMod p) = (j : ZMod p) - (k : ZMod p) := by
          rw [Nat.cast_sub hjk, neg_sub]
        rw [hcast]
        by_cases hmem : (j : ZMod p) ∈ T <;> simp [hmem]
      · have h1 : ¬ (j ≤ k ∧ k - j < p) := by omega
        have h2 : j ≤ k + p ∧ k + p - j < p := ⟨by omega, by omega⟩
        simp only [h1, h2, ↓reduceIte, zero_add]
        have hcast : -((k + p - j : ℕ) : ZMod p) = (j : ZMod p) - (k : ZMod p) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero, neg_sub]
        rw [hcast]
        by_cases hmem : (j : ZMod p) ∈ T <;> simp [hmem]
    rw [Finset.sum_congr rfl hterm]
    have hbi : ∑ j ∈ Finset.range p,
        (if (j : ZMod p) ∈ T then v ((j : ZMod p) - (k : ZMod p)) else 0) =
        ∑ y : ZMod p, if y ∈ T then v (y - (k : ZMod p)) else 0 := by
      refine Finset.sum_nbij (fun j : ℕ ↦ (j : ZMod p)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        have hval := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
      · intro y _
        exact ⟨y.val, Finset.mem_coe.mpr (Finset.mem_range.mpr y.val_lt), ZMod.natCast_zmod_val y⟩
      · intro _ _; rfl
    rw [hbi, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun y : ZMod p ↦ y ∈ T) = T := by
      ext y; simp
    rw [hfilt]
    exact horth (k : ZMod p)
  have hdvd : (X ^ p - 1 : (ZMod p)[X]) ∣ P * U := by
    let Qp : (ZMod p)[X] := ∑ k ∈ Finset.range p, monomial k ((P * U).coeff (k + p))
    refine ⟨Qp, ?_⟩
    ext n
    have hQp_coeff : ∀ m : ℕ, Qp.coeff m = if m < p then (P * U).coeff (m + p) else 0 :=
      coeff_sum_range_monomial p _
    rw [sub_mul, one_mul, coeff_sub, mul_comm (X ^ p : (ZMod p)[X]) Qp, coeff_mul_X_pow']
    by_cases hn1 : n < p
    · have hge : ¬ p ≤ n := by omega
      simp only [hge, hn1, ↓reduceIte, hQp_coeff n, zero_sub]
      exact eq_neg_of_add_eq_zero_left (hPU_sum_zero n hn1)
    · by_cases hn2 : n < 2 * p
      · have hge : p ≤ n := by omega
        have hsub_lt : n - p < p := by omega
        simp only [hge, hn1, hsub_lt, ↓reduceIte, hQp_coeff (n - p), hQp_coeff n, sub_zero,
          Nat.sub_add_cancel hge]
      · have hge : p ≤ n := by omega
        have hsub_ge : ¬ n - p < p := by omega
        simp only [hPU_zero_ge n (by omega), hge, hn1, hsub_ge, ↓reduceIte, hQp_coeff (n - p),
          hQp_coeff n, sub_self]
  have hfrob : (X ^ p - 1 : (ZMod p)[X]) = (X - C 1) ^ p := by
    rw [map_one, sub_pow_char, one_pow]
  rw [hfrob] at hdvd
  have hP_eval1 : P.eval 1 = (T.card : ZMod p) := by
    have heval : P.eval 1 = ∑ j ∈ Finset.range p,
        if (j : ZMod p) ∈ T then (1 : ZMod p) else 0 := by
      change evalRingHom (1 : ZMod p) P = _
      simp only [P, map_sum, coe_evalRingHom, eval_monomial, one_pow, mul_one]
    rw [heval]
    have hbi : ∑ j ∈ Finset.range p, (if (j : ZMod p) ∈ T then (1 : ZMod p) else 0) =
        ∑ y : ZMod p, if y ∈ T then (1 : ZMod p) else 0 := by
      refine Finset.sum_nbij (fun j : ℕ ↦ (j : ZMod p)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        have hval := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
      · intro y _
        exact ⟨y.val, Finset.mem_coe.mpr (Finset.mem_range.mpr y.val_lt), ZMod.natCast_zmod_val y⟩
      · intro _ _; rfl
    rw [hbi, Finset.sum_boole]
    have hfilt : Finset.univ.filter (fun y : ZMod p ↦ y ∈ T) = T := by ext y; simp
    rw [hfilt]
  have hP_eval1_ne : P.eval 1 ≠ 0 := by
    rw [hP_eval1]
    intro h0
    have hdvd_p : p ∣ T.card := (ZMod.natCast_eq_zero_iff T.card p).mp h0
    exact Nat.not_dvd_of_pos_of_lt hTpos hTlt hdvd_p
  have hXsub1_ne : (X - C 1 : (ZMod p)[X]) ≠ 0 := X_sub_C_ne_zero (1 : ZMod p)
  have hdvd_pow : ∀ k : ℕ, ∀ f : (ZMod p)[X],
      (X - C 1 : (ZMod p)[X]) ^ k ∣ P * f → (X - C 1 : (ZMod p)[X]) ^ k ∣ f := by
    intro k
    induction k with
    | zero => intro _ _; exact one_dvd _
    | succ k ih =>
      intro f h
      have h1 : (X - C 1 : (ZMod p)[X]) ∣ P * f :=
        dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) h
      have hroot : (P * f).eval 1 = 0 := dvd_iff_isRoot.mp h1
      rw [eval_mul] at hroot
      have hfroot : f.eval 1 = 0 := (mul_eq_zero.mp hroot).resolve_left hP_eval1_ne
      rcases dvd_iff_isRoot.mpr hfroot with ⟨W, rfl⟩
      have hmul : (X - C 1) * (X - C 1) ^ k ∣ (X - C 1) * (P * W) := by
        rw [← pow_succ']
        have hrhs : (X - C 1) * (P * W) = P * ((X - C 1) * W) := by ring
        rwa [hrhs]
      have hW : (X - C 1 : (ZMod p)[X]) ^ k ∣ P * W :=
        (mul_dvd_mul_iff_left hXsub1_ne).mp hmul
      rcases ih W hW with ⟨V, hV⟩
      refine ⟨V, ?_⟩
      rw [hV, pow_succ']
      ring
  have hdvd_U : (X - C 1 : (ZMod p)[X]) ^ p ∣ U := hdvd_pow p U hdvd
  have hU_zero : U = 0 := by
    by_contra hUne
    have hUdeg : U.natDegree < p := by
      have hle : U.natDegree ≤ p - 1 := by
        refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
        have hnot : ¬ m < p := by omega
        simp [hUcoeff m, hnot]
      have := hp.pos
      omega
    have hdeg_pow : ((X - C 1 : (ZMod p)[X]) ^ p).natDegree = p := by
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    have hle := natDegree_le_of_dvd hdvd_U hUne
    omega
  intro y
  have hc := congrArg (fun f : (ZMod p)[X] ↦ f.coeff (-y).val) hU_zero
  simp only [hUcoeff (-y).val, (-y).val_lt, ↓reduceIte, ZMod.natCast_zmod_val, neg_neg,
    coeff_zero] at hc
  exact hc

/-- Integer orthogonality lemma for Pin's theorem: derived from `pin_zmod_orthogonality`
by factoring out powers of `p`. -/
private lemma pin_int_orthogonality {p : ℕ} (hp : p.Prime)
    (T : Finset (ZMod p)) (hTpos : 0 < T.card) (hTlt : T.card < p)
    (u : ZMod p → ℤ)
    (horth : ∀ k : ZMod p, ∑ j ∈ T, u (j - k) = 0) :
    ∀ y : ZMod p, u y = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have haux : ∀ N : ℕ, ∀ u : ZMod p → ℤ,
      (∑ y : ZMod p, (u y).natAbs) ≤ N →
      (∀ k : ZMod p, ∑ j ∈ T, u (j - k) = 0) →
      ∀ y : ZMod p, u y = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro u hle horth'
      by_cases hall0 : ∀ y : ZMod p, u y = 0
      · exact hall0
      · have hmod0 : ∀ y : ZMod p, (u y : ZMod p) = 0 := by
          apply pin_zmod_orthogonality hp T hTpos hTlt (fun y ↦ (u y : ZMod p))
          intro k
          have hk := congrArg (Int.cast (R := ZMod p)) (horth' k)
          simpa only [Int.cast_sum, Int.cast_zero] using hk
        have hdvd_u : ∀ y : ZMod p, (p : ℤ) ∣ u y :=
          fun y ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd (u y) p).mp (hmod0 y)
        let u' : ZMod p → ℤ := fun y ↦ u y / (p : ℤ)
        have hu_eq : ∀ y : ZMod p, u y = (p : ℤ) * u' y :=
          fun y ↦ (Int.mul_ediv_cancel' (hdvd_u y)).symm
        have horth_u' : ∀ k : ZMod p, ∑ j ∈ T, u' (j - k) = 0 := by
          intro k
          have h1 : (p : ℤ) * ∑ j ∈ T, u' (j - k) = 0 := by
            rw [Finset.mul_sum]
            calc ∑ j ∈ T, (p : ℤ) * u' (j - k) = ∑ j ∈ T, u (j - k) :=
                  Finset.sum_congr rfl fun j _ ↦ (hu_eq (j - k)).symm
              _ = 0 := horth' k
          exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)
        have hlt_sum : ∑ y : ZMod p, (u' y).natAbs < ∑ y : ZMod p, (u y).natAbs := by
          push Not at hall0
          obtain ⟨y₀, hy₀⟩ := hall0
          refine Finset.sum_lt_sum (fun y _ ↦ ?_) ⟨y₀, Finset.mem_univ y₀, ?_⟩
          · rw [hu_eq y, Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.le_mul_of_pos_left _ hp.pos
          · rw [hu_eq y₀, Int.natAbs_mul, Int.natAbs_natCast]
            have hu'0 : 0 < (u' y₀).natAbs := by
              rw [Int.natAbs_pos]
              intro h0
              have : u y₀ = 0 := by rw [hu_eq y₀, h0, mul_zero]
              exact hy₀ this
            have hp2 : 2 ≤ p := hp.two_le
            nlinarith
        have hu'_zero := ih (∑ y : ZMod p, (u' y).natAbs) (lt_of_lt_of_le hlt_sum hle)
          u' le_rfl horth_u'
        intro y
        rw [hu_eq y, hu'_zero y, mul_zero]
  exact haux (∑ y : ZMod p, (u y).natAbs) u le_rfl horth

private lemma perm_pow_mem_transitionMonoid {A : FLTS Q α} {c : Equiv.Perm Q}
    (hcM : ((c : Q → Q) : Function.End Q) ∈ transitionMonoid A) (k : ℕ) :
    (((c ^ k : Equiv.Perm Q) : Q → Q) : Function.End Q) ∈ transitionMonoid A := by
  let cEnd : Function.End Q := fun q ↦ c q
  have hcM' : cEnd ∈ transitionMonoid A := hcM
  have hpow : ∀ n : ℕ, (((c ^ n : Equiv.Perm Q) : Q → Q) : Function.End Q) = cEnd ^ n := by
    intro n
    induction n with
    | zero => funext q; rfl
    | succ n ih =>
      funext q
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ']
      exact congrArg c (congrFun ih q)
  rw [hpow k]
  exact (transitionMonoid A).pow_mem hcM' k

/-- Corollary 1, part 1 (Section 3.1, lines 250–255):
An automaton with a prime number of states containing a full cyclic permutation in its
transition monoid is primitive. -/
theorem prime_fullCycle_isPrimitive [Fintype Q] (hp : (Fintype.card Q).Prime)
    {A : FLTS Q α} (hcyc : ∃ f ∈ transitionMonoid A, IsFullCycle f) :
    IsPrimitive A := by
  set p := Fintype.card Q
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rcases hcyc with ⟨f, hfM, hfc⟩
  rcases (isFullCycle_iff f).mp hfc with ⟨c, hcf, htrans⟩
  obtain ⟨e, he⟩ := fullCycleEquiv (p := p) rfl htrans
  have hcM : ((c : Q → Q) : Function.End Q) ∈ transitionMonoid A := hcf.symm ▸ hfM
  have hcpowM := perm_pow_mem_transitionMonoid hcM
  have he_pow : ∀ k : ℕ, ∀ i : ZMod p, (c ^ k) (e i) = e (i + k) := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply, ih, he, Nat.cast_add, Nat.cast_one, add_assoc]
  rw [isPrimitive_iff, isPrimitiveMonoid_iff]
  intro ρ hρ
  rcases (isCongruence_iff _ ρ).mp hρ with ⟨heqv, hinv⟩
  rw [isTrivialRel_iff]
  by_cases hEq : ρ = Eq
  · exact Or.inl hEq
  · right
    have hex_ne : ∃ s t : Q, s ≠ t ∧ ρ s t := by
      by_contra hall
      push Not at hall
      apply hEq
      funext s t
      apply propext
      constructor
      · intro hst
        by_contra hne
        exact hall s t hne hst
      · rintro rfl
        exact heqv.refl s
    obtain ⟨s, t, hne, hst⟩ := hex_ne
    set i := e.symm s
    set j := e.symm t
    set d : ZMod p := j - i
    have hd_ne : d ≠ 0 := by
      intro hd0
      have hij : i = j := (sub_eq_zero.mp hd0).symm
      exact hne (e.symm.injective hij)
    have hstep : ∀ m : ℕ, ρ (e i) (e (i + (m : ZMod p) * d)) := by
      intro m
      induction m with
      | zero => simpa using heqv.refl (e i)
      | succ m ih =>
        have hstep1 : ρ (e (i + ((m : ZMod p) * d).val)) (e (j + ((m : ZMod p) * d).val)) := by
          have h1 : ρ ((c ^ ((m : ZMod p) * d).val) s) ((c ^ ((m : ZMod p) * d).val) t) :=
            hinv.apply (hcpowM ((m : ZMod p) * d).val) hst
          have hs : s = e i := (e.apply_symm_apply s).symm
          have ht : t = e j := (e.apply_symm_apply t).symm
          rw [hs, ht, he_pow, he_pow] at h1
          exact h1
        rw [ZMod.natCast_zmod_val] at hstep1
        have hj_eq : j + (m : ZMod p) * d = i + ((m + 1 : ℕ) : ZMod p) * d := by
          push_cast
          simp only [d]
          ring
        rw [hj_eq] at hstep1
        exact heqv.trans ih hstep1
    have hall_from_i : ∀ y : Q, ρ (e i) y := by
      intro y
      set x := e.symm y - i
      set m : ℕ := (x * d⁻¹).val
      have hm : (m : ZMod p) * d = x := by
        simp only [m, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hd_ne, mul_one]
      have hrel := hstep m
      rw [hm, show i + x = e.symm y by simp only [x]; ring] at hrel
      rwa [e.apply_symm_apply y] at hrel
    funext x y
    apply propext
    exact ⟨fun _ ↦ trivial, fun _ ↦ heqv.trans (heqv.symm (hall_from_i x)) (hall_from_i y)⟩

/-- Corollary 1, part 2 (Pin 1978; Section 3.1, lines 250–256):
An automaton with a prime number of states containing a full cyclic permutation in its
transition monoid is synchronizing if and only if it has a non-permutational letter. -/
theorem prime_fullCycle_isSynchronizing_iff_exists_nonPermutational [Fintype Q]
    (hp : (Fintype.card Q).Prime) {A : FLTS Q α}
    (hcyc : ∃ f ∈ transitionMonoid A, IsFullCycle f) :
    IsSynchronizing A ↔ ∃ a : α, ¬ IsPermutational (letterMap A a) := by
  classical
  set p := Fintype.card Q
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro hsync
    by_contra hall
    push Not at hall
    have hWordBij : ∀ w : List α, Function.Bijective (fun q : Q ↦ wordMap A w q) := by
      intro w
      induction w with
      | nil =>
        rw [wordMap_nil]
        exact Function.bijective_id
      | cons a w ih =>
        have hcomp : (fun q : Q ↦ wordMap A (a :: w) q) =
            (fun q : Q ↦ wordMap A w q) ∘ (fun q : Q ↦ letterMap A a q) := by
          funext q
          rw [wordMap_cons]
          rfl
        rw [hcomp]
        exact ih.comp ((isPermutational_iff _).mp (hall a))
    rcases (isSynchronizingMonoid_iff _).mp ((isSynchronizing_iff A).mp hsync) with ⟨f, hfM, hrank⟩
    rcases (mem_transitionMonoid_iff A).mp hfM with ⟨w, rfl⟩
    have hcard : rank (fun q : Q ↦ wordMap A w q) = p :=
      (rank_eq_card_iff_bijective (fun q : Q ↦ wordMap A w q)).mpr (hWordBij w)
    have hrank' : rank (fun q : Q ↦ wordMap A w q) = 1 := hrank
    have h2 : 2 ≤ p := hp.two_le
    omega
  · rintro ⟨a₀, hnp⟩
    rcases hcyc with ⟨f, hfM, hfc⟩
    rcases (isFullCycle_iff f).mp hfc with ⟨c, hcf, htrans⟩
    obtain ⟨e, he⟩ := fullCycleEquiv (p := p) rfl htrans
    have hcM : ((c : Q → Q) : Function.End Q) ∈ transitionMonoid A := hcf.symm ▸ hfM
    have hcpowM := perm_pow_mem_transitionMonoid hcM
    have he_pow : ∀ k : ℕ, ∀ i : ZMod p, (c ^ k) (e i) = e (i + k) := by
      intro k
      induction k with
      | zero => intro i; simp
      | succ k ih =>
        intro i
        rw [pow_succ', Equiv.Perm.mul_apply, ih, he, Nat.cast_add, Nat.cast_one, add_assoc]
    let a' : ZMod p → ZMod p := fun i ↦ e.symm (letterMap A a₀ (e i))
    have ha'_not_bij : ¬ Function.Bijective a' := by
      intro hbij
      apply hnp
      refine (isPermutational_iff (fun q : Q ↦ letterMap A a₀ q)).mpr ?_
      have hcomp : (fun q : Q ↦ letterMap A a₀ q) = e ∘ a' ∘ e.symm := by
        funext q
        simp [a']
      rw [hcomp]
      exact e.bijective.comp (hbij.comp e.symm.bijective)
    have ha'_not_surj : ¬ Function.Surjective a' := fun hsurj ↦
      ha'_not_bij ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    let u : ZMod p → ℤ := fun y ↦ ((Finset.univ.filter fun x ↦ a' x = y).card : ℤ) - 1
    have hu_ne : ∃ y₀ : ZMod p, u y₀ ≠ 0 := by
      rw [Function.Surjective] at ha'_not_surj
      push Not at ha'_not_surj
      obtain ⟨y₀, hy₀⟩ := ha'_not_surj
      refine ⟨y₀, ?_⟩
      have hfilt : Finset.univ.filter (fun x : ZMod p ↦ a' x = y₀) = ∅ := by
        ext x; simp [hy₀ x]
      simp [u, hfilt]
    have hu_sum : ∑ y : ZMod p, u y = 0 := by
      simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one]
      have hpart : ∑ y : ZMod p, (Finset.univ.filter fun x ↦ a' x = y).card = p := by
        rw [← Finset.card_biUnion]
        · have huniv : Finset.univ.biUnion (fun y : ZMod p ↦
              Finset.univ.filter fun x ↦ a' x = y) = Finset.univ := by
            ext x; simp
          rw [huniv, Finset.card_univ, ZMod.card]
        · intro y₁ _ y₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          simp only [Finset.mem_filter] at hx₁ hx₂
          exact hne (hx₁.2.symm.trans hx₂.2)
      rw [← Nat.cast_sum, hpart, sub_self]
    have hex_expand : ∀ T : Finset (ZMod p), 0 < T.card → T.card < p →
        ∃ k : ZMod p, T.card < (Finset.univ.filter fun x ↦ a' x + k ∈ T).card := by
      intro T hTpos hTlt
      have hsum_k : ∀ k : ZMod p,
          ∑ j ∈ T, u (j - k) =
            ((Finset.univ.filter fun x ↦ a' x + k ∈ T).card : ℤ) - (T.card : ℤ) := by
        intro k
        simp only [u, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        rw [← Nat.cast_sum]
        congr 1
        rw [← Finset.card_biUnion]
        · congr 1
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, hjT, hj⟩
            have : a' x + k = j := by rw [hj, sub_add_cancel]
            rwa [this]
          · intro hx
            exact ⟨a' x + k, hx, by ring⟩
        · intro j₁ _ j₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          simp only [Finset.mem_filter] at hx₁ hx₂
          exact hne (sub_left_inj.mp (hx₁.2.symm.trans hx₂.2))
      have hnotall0 : ∃ k : ZMod p, ∑ j ∈ T, u (j - k) ≠ 0 := by
        by_contra hall0
        push Not at hall0
        obtain ⟨y₀, hy₀⟩ := hu_ne
        exact hy₀ (pin_int_orthogonality hp T hTpos hTlt u hall0 y₀)
      have hsum_all : ∑ k : ZMod p, ∑ j ∈ T, u (j - k) = 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro j _
        have hbi : ∑ k : ZMod p, u (j - k) = ∑ y : ZMod p, u y := by
          refine Finset.sum_nbij (fun k ↦ j - k) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
          · intro a _ b _ hab; exact sub_right_inj.mp hab
          · intro y _; exact ⟨j - y, Finset.mem_univ _, by ring⟩
        rw [hbi, hu_sum]
      have hpos_ex : ∃ k : ZMod p, (0 : ℤ) < ∑ j ∈ T, u (j - k) := by
        by_contra hle
        push Not at hle
        obtain ⟨k₀, hk₀⟩ := hnotall0
        have hk₀_lt : ∑ j ∈ T, u (j - k₀) < 0 := lt_of_le_of_ne (hle k₀) hk₀
        have hlt_sum : ∑ k : ZMod p, ∑ j ∈ T, u (j - k) < ∑ _k : ZMod p, (0 : ℤ) :=
          Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨k₀, Finset.mem_univ k₀, hk₀_lt⟩
        rw [Finset.sum_const_zero] at hlt_sum
        linarith
      obtain ⟨k, hk⟩ := hpos_ex
      rw [hsum_k k] at hk
      exact ⟨k, by omega⟩
    have hreach_size : ∀ s : ℕ, 1 ≤ s → s ≤ p →
        ∃ g ∈ transitionMonoid A,
          s ≤ (Finset.univ.filter fun i : ZMod p ↦ g (e i) = e 0).card := by
      intro s hs1 hsp
      induction s, hs1 using Nat.le_induction with
      | base =>
        refine ⟨1, (transitionMonoid A).one_mem, ?_⟩
        exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩⟩
      | succ s hs1 ih =>
        obtain ⟨g, hgM, hgcard⟩ := ih (by omega)
        set T : Finset (ZMod p) := Finset.univ.filter fun i : ZMod p ↦ g (e i) = e 0
        by_cases hbig : s + 1 ≤ T.card
        · exact ⟨g, hgM, hbig⟩
        · have hTpos : 0 < T.card := by omega
          have hTlt : T.card < p := by omega
          obtain ⟨k, hk⟩ := hex_expand T hTpos hTlt
          let ckEnd : Function.End Q := ((c ^ k.val : Equiv.Perm Q) : Q → Q)
          let g' : Function.End Q := g * ckEnd * letterMap A a₀
          have hg'M : g' ∈ transitionMonoid A :=
            (transitionMonoid A).mul_mem
              ((transitionMonoid A).mul_mem hgM (hcpowM k.val))
              (letterMap_mem_transitionMonoid A a₀)
          refine ⟨g', hg'M, ?_⟩
          have hEqFilt : (Finset.univ.filter fun i : ZMod p ↦ g' (e i) = e 0) =
              Finset.univ.filter fun i : ZMod p ↦ a' i + k ∈ T := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, T]
            have hstep : g' (e i) = g ((c ^ k.val) (letterMap A a₀ (e i))) := rfl
            rw [hstep]
            have h1 : letterMap A a₀ (e i) = e (a' i) := (e.apply_symm_apply _).symm
            rw [h1, he_pow, ZMod.natCast_zmod_val]
          rw [hEqFilt]
          omega
    obtain ⟨g, hgM, hgcard⟩ := hreach_size p hp.one_le le_rfl
    have huniv : Finset.univ.filter (fun i : ZMod p ↦ g (e i) = e 0) = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by rwa [ZMod.card]))
    rw [isSynchronizing_iff, isSynchronizingMonoid_iff]
    refine ⟨g, hgM, (rank_eq_one_iff g).mpr ⟨e 0, fun q ↦ ?_⟩⟩
    have hmem : e.symm q ∈ Finset.univ.filter (fun i : ZMod p ↦ g (e i) = e 0) :=
      huniv.symm ▸ Finset.mem_univ (e.symm q)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hmem
    exact hmem

/-- Corollary (By Pin 1978; Section 3.1, lines 250–256):
An automaton with a prime number of states containing a full cyclic permutation in its
transition monoid is primitive and is synchronizing if and only if it has any
non-permutational letter. -/
theorem corollary_prime_fullCycle [Fintype Q] (hp : (Fintype.card Q).Prime)
    {A : FLTS Q α} (hcyc : ∃ f ∈ transitionMonoid A, IsFullCycle f) :
    IsPrimitive A ∧ (IsSynchronizing A ↔ ∃ a : α, ¬ IsPermutational (letterMap A a)) :=
  ⟨prime_fullCycle_isPrimitive hp hcyc,
    prime_fullCycle_isSynchronizing_iff_exists_nonPermutational hp hcyc⟩

end PinPrimeCycle

/-! ### Conjecture Relations and Semiconstant Inclusion (Lines 112, 171, 333) -/

section ConjectureRelations

variable {Q : Type u}

/-- The Strong Conjecture implies the Weak Conjecture. -/
theorem strongConjecture_imp_weakConjecture :
    StrongConjecture.{u, v} → WeakConjecture.{u, v} := by
  intro hstrong
  rw [weakConjecture_iff]
  intro Q _ α _ _ A hprim hletters hnonperm
  exact (strongConjecture_iff.mp hstrong) Q α A hprim
    (fun a ↦ (hletters a).imp id Or.inl) hnonperm

/-- Every semiconstant transformation satisfies condition (3) of the Strong Conjecture
(Section 1.1, line 112; Section 3.2, line 338). -/
theorem IsSemiconstant.satisfiesStrongCond3 {f : Q → Q} (h : IsSemiconstant f) :
    SatisfiesStrongCond3 f := by
  rcases (isSemiconstant_iff_exists_target f).mp h with ⟨r, hr⟩
  rw [satisfiesStrongCond3_iff]
  let setoid := Relation.EqvGen.setoid (funcRel f)
  refine ⟨Quotient.mk setoid r, ?_, ?_⟩
  · have hsub : {q : Q | Quotient.mk setoid q = Quotient.mk setoid r ∧
        q ∈ Function.periodicPts f} ⊆ {r} := by
      rintro q ⟨hcomp, hper⟩
      simp only [Set.mem_singleton_iff]
      rcases hr q with hqr | hqq
      · rcases Function.mem_periodicPts.mp hper with ⟨n, hn, hfn⟩
        have hiter : ∀ m : ℕ, 0 < m → f^[m] q = r := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => simpa only [Function.iterate_one] using hqr
          | succ m _ ih =>
            rw [Function.iterate_succ_apply', ih]
            rcases hr r with hrr | hrr <;> exact hrr
        exact hfn.symm.trans (hiter n hn)
      · have heqv : Relation.EqvGen (funcRel f) q r := Quotient.exact hcomp
        have hiso : ∀ x y : Q, Relation.EqvGen (funcRel f) x y →
            (x ≠ r ∧ f x = x ↔ y ≠ r ∧ f y = y) := by
          intro x y hxy
          induction hxy with
          | rel a b hab =>
            have hfab : f a = b := (funcRel_iff f a b).mp hab
            constructor
            · rintro ⟨har, hfa⟩
              rw [← hfab, hfa]
              exact ⟨har, hfa⟩
            · rintro ⟨hbr, hfb⟩
              rcases hr a with har' | hfa
              · exact absurd (hfab.symm.trans har') hbr
              · rw [← hfab, hfa] at hbr
                exact ⟨hbr, hfa⟩
          | refl _ => exact Iff.rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
        by_contra hqr_ne
        have hr_iso := (hiso q r heqv).mp ⟨hqr_ne, hqq⟩
        exact hr_iso.1 rfl
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton r)).trans (by simp)
  · intro q hqne
    have hqq : f q = q := by
      rcases hr q with hqr | hqq
      · exfalso
        apply hqne
        exact Quotient.sound (Relation.EqvGen.rel q r ((funcRel_iff f q r).mpr hqr))
      · exact hqq
    exact Function.mk_mem_periodicPts Nat.one_pos
      (by simp only [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_one, hqq])

end ConjectureRelations

end Papers.arxiv_2307_01302
