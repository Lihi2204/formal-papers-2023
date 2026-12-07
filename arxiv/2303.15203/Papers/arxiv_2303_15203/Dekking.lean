module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, Anatoly Zavyalov,
   "Transduction of Automatic Sequences and Applications", arXiv:2303.15203 (v2),
   https://arxiv.org/abs/2303.15203v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.Transducer
public import PaperLib.Computability.AutomaticSequence.UniformMorphism
public import PaperLib.Computability.AutomaticSequence.Basic
public import PaperLib.Computability.Automata.Substitution
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Digits.Lemmas
import TauCeti.Computability.AutomaticSequence.ReadingDirection

/-!
# Dekking's Theorem, Implementation, and Complexity

This module formalizes Sections 3 and 4 of Shallit and Zavyalov (`arXiv:2303.15203v2`):

- **Section 3 (Dekking's construction and closure of `k`-automatic sequences under `1`-uniform
  transductions)**: the word action `wordEndomap`, the orbit map `dekkingPhi`, ultimate
  periodicity of iterated word actions (`lem_ultimatelyPeriodic`), Dekking's signature
  `dekkingSignature`, the morphism `dekkingMorphism`, coding `dekkingCoding`, the fixed-point
  identity (`dekkingFixedPoint_eq`), the reachable DFAO `dekkingReachableDFAO`, and closure of
  `TauCeti.IsAutomatic k` for all `k` with `[NeZero k]` (`thm_automaticTransduce`).
- **Section 4 (Algorithms 1--2 and complexity bounds)**: computable period/preperiod discovery
  (`findPeriodPreperiod`), breadth-first reachable state generation (`reachableStatesBFS`)
  with its resulting finite DFAO (`bfsDFAO`), and all worst-case state-count and BFS-work
  bounds.

## Source correspondence

-  (`arxiv2.tex`): `lem_ultimatelyPeriodic`.
-  (`arxiv2.tex`): `dekkingMorphism`.
-  (`arxiv2.tex`): `dekkingCoding`.
-  (`arxiv2.tex`): `dekkingFixedPoint_eq`.
-  (`arxiv2.tex`): `thm_automaticTransduce`.
-  (`arxiv2.tex`): `findPeriodPreperiod`, `findPeriodPreperiod_spec`.
-  (`arxiv2.tex`): `reachableStatesBFS`,
  `coe_reachableStatesBFS_eq_reachable`, `bfsDFAO`.
- Complexity analysis (L431, `arxiv2.tex`): `findPeriodPreperiod_bounds`, `card_dekkingState`,
  `card_reachable_le_dekkingState`, `card_reachable_le_worstCase`, `bfsWork_le_worstCase`.
-/

@[expose] public section

namespace Papers.arxiv_2303_15203

open PaperLib TauCeti Computability

/-! ### Section 3: Word actions, orbit map, and ultimate periodicity -/

section OrbitPeriodicity

variable {k : ℕ} {Q V Δ Γ : Type*}

/-- State endomorphism `f_{λ(w)} : V → V` induced by applying `lam : Q → Δ` to `w : List Q` and
evaluating `T : UniformTransducer V Δ Γ`. -/
def wordEndomap (T : UniformTransducer V Δ Γ) (lam : Q → Δ) (w : List Q) : V → V :=
  T.wordAction (w.map lam)

/-- Definitional unfolding of `wordEndomap`. -/
theorem wordEndomap_def (T : UniformTransducer V Δ Γ) (lam : Q → Δ) (w : List Q) :
    wordEndomap T lam w = T.wordAction (w.map lam) := rfl

/-- Pointwise evaluation of `wordEndomap`. -/
@[simp, grind =]
theorem wordEndomap_apply (T : UniformTransducer V Δ Γ) (lam : Q → Δ) (w : List Q) (v : V) :
    wordEndomap T lam w v = T.evalFrom v (w.map lam) := rfl

/-- The empty word induces the identity endomorphism on `V`. -/
@[simp, grind =]
theorem wordEndomap_nil (T : UniformTransducer V Δ Γ) (lam : Q → Δ) :
    wordEndomap T lam [] = id := rfl

/-- A singleton word `[q]` acts via one transition step on `lam q`. -/
theorem wordEndomap_singleton (T : UniformTransducer V Δ Γ) (lam : Q → Δ) (q : Q) :
    wordEndomap T lam [q] = fun v ↦ T.step v (lam q) := rfl

/-- Word endomorphisms reverse concatenation: `f_{λ(u ++ v)} = f_{λ(v)} ∘ f_{λ(u)}`. -/
@[simp, grind =]
theorem wordEndomap_append (T : UniformTransducer V Δ Γ) (lam : Q → Δ) (u v : List Q) :
    wordEndomap T lam (u ++ v) = wordEndomap T lam v ∘ wordEndomap T lam u := by
  simp [wordEndomap_def]

/-- Word endomorphisms decompose over `cons`. -/
theorem wordEndomap_cons (T : UniformTransducer V Δ Γ) (lam : Q → Δ) (q : Q) (w : List Q) :
    wordEndomap T lam (q :: w) = wordEndomap T lam w ∘ wordEndomap T lam [q] := by
  rw [← List.singleton_append, wordEndomap_append]

private theorem iterate_expandWord_nil (h : UniformMorphism k Q) (n : ℕ) :
    h.expandWord^[n] [] = [] :=
  Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, h.expandWord_nil]) n

private theorem iterate_expandWord_append (h : UniformMorphism k Q) (n : ℕ) (u v : List Q) :
    h.expandWord^[n] (u ++ v) = h.expandWord^[n] u ++ h.expandWord^[n] v :=
  Nat.rec rfl
    (fun _ ih ↦ by simp only [Function.iterate_succ_apply', ih, h.expandWord_append]) n

private theorem iterate_expandWord_eq_flatMap (h : UniformMorphism k Q) (n : ℕ) (w : List Q) :
    h.expandWord^[n] w = w.flatMap (fun r ↦ h.expandWord^[n] [r]) := by
  induction w with
  | nil => simp [iterate_expandWord_nil]
  | cons a u ih =>
    rw [List.flatMap_cons, ← ih, ← iterate_expandWord_append, List.singleton_append]

/-- Orbit map `Φ : (Q → (V → V)) → (Q → (V → V))` replacing each letter `r` in `h.wordBlock q`
with `g r` and composing left-to-right. -/
def dekkingPhi (h : UniformMorphism k Q) (g : Q → (V → V)) (q : Q) : V → V :=
  (h.wordBlock q).foldl (fun acc r ↦ g r ∘ acc) id

/-- Definitional unfolding of `dekkingPhi`. -/
theorem dekkingPhi_def (h : UniformMorphism k Q) (g : Q → (V → V)) (q : Q) :
    dekkingPhi h g q = (h.wordBlock q).foldl (fun acc r ↦ g r ∘ acc) id := rfl

private theorem foldl_comp_acc (l : List Q) (g : Q → (V → V)) (acc : V → V) :
    l.foldl (fun f r ↦ g r ∘ f) acc = (l.foldl (fun f r ↦ g r ∘ f) id) ∘ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, List.foldl_cons, ih (g a ∘ acc), ih (g a ∘ id)]; rfl

private theorem foldl_comp_wordEndomap (T : UniformTransducer V Δ Γ) (lam : Q → Δ)
    (l : List Q) (ψ : Q → List Q) :
    l.foldl (fun f r ↦ wordEndomap T lam (ψ r) ∘ f) id = wordEndomap T lam (l.flatMap ψ) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, foldl_comp_acc, ih, List.flatMap_cons, wordEndomap_append]; rfl

/-- Iterating `dekkingPhi` `n` times from `fun q ↦ wordEndomap T lam [q]` evaluates to
`wordEndomap T lam (h.expandWord^[n] [q])` for all `n` and `q`. -/
theorem iterate_dekkingPhi_eq_wordEndomap (h : UniformMorphism k Q) (lam : Q → Δ)
    (T : UniformTransducer V Δ Γ) (n : ℕ) (q : Q) :
    (dekkingPhi h)^[n] (fun r ↦ wordEndomap T lam [r]) q =
      wordEndomap T lam (h.expandWord^[n] [q]) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', dekkingPhi_def, funext ih, foldl_comp_wordEndomap,
      ← iterate_expandWord_eq_flatMap, ← h.expandWord_singleton, ← Function.iterate_succ_apply]

/-- Ultimate periodicity specification for `(p, r)` relative to `h`, `lam`, and `T`. -/
def IsPeriodPreperiod (h : UniformMorphism k Q) (lam : Q → Δ)
    (T : UniformTransducer V Δ Γ) (p r : ℕ) : Prop :=
  1 ≤ p ∧ ∀ (w : List Q) (i : ℕ), r ≤ i →
    wordEndomap T lam (h.expandWord^[i] w) = wordEndomap T lam (h.expandWord^[p + i] w)

/-- Definitional unfolding of `IsPeriodPreperiod`. -/
theorem isPeriodPreperiod_def (h : UniformMorphism k Q) (lam : Q → Δ)
    (T : UniformTransducer V Δ Γ) (p r : ℕ) :
    IsPeriodPreperiod h lam T p r = (1 ≤ p ∧ ∀ (w : List Q) (i : ℕ), r ≤ i →
      wordEndomap T lam (h.expandWord^[i] w) = wordEndomap T lam (h.expandWord^[p + i] w)) := rfl

/-- Characterization of `IsPeriodPreperiod`. -/
@[simp, grind =]
theorem isPeriodPreperiod_iff {h : UniformMorphism k Q} {lam : Q → Δ}
    {T : UniformTransducer V Δ Γ} {p r : ℕ} :
    IsPeriodPreperiod h lam T p r ↔ 1 ≤ p ∧ ∀ (w : List Q) (i : ℕ), r ≤ i →
      wordEndomap T lam (h.expandWord^[i] w) = wordEndomap T lam (h.expandWord^[p + i] w) :=
  Iff.rfl

/-- An orbit collision `(dekkingPhi h)^[p + r] g₀ = (dekkingPhi h)^[r] g₀` with
`1 ≤ p` yields universal ultimate periodicity on all words `w : List Q`. -/
theorem isPeriodPreperiod_of_iterate_eq {h : UniformMorphism k Q} {lam : Q → Δ}
    {T : UniformTransducer V Δ Γ} {p r : ℕ} (hp : 1 ≤ p)
    (hcoll : (dekkingPhi h)^[p + r] (fun q ↦ wordEndomap T lam [q]) =
      (dekkingPhi h)^[r] (fun q ↦ wordEndomap T lam [q])) :
    IsPeriodPreperiod h lam T p r := by
  refine ⟨hp, fun w i hi ↦ ?_⟩
  have hsingle (q : Q) (j : ℕ) (hj : r ≤ j) :
      wordEndomap T lam (h.expandWord^[j] [q]) =
        wordEndomap T lam (h.expandWord^[p + j] [q]) := by
    have hstep :
        (dekkingPhi h)^[p + j] (fun r₀ ↦ wordEndomap T lam [r₀]) =
          (dekkingPhi h)^[j] (fun r₀ ↦ wordEndomap T lam [r₀]) := by
      have h1 : j = (j - r) + r := (Nat.sub_add_cancel hj).symm
      have h2 : p + j = (j - r) + (p + r) := by omega
      rw [h2, Function.iterate_add_apply, hcoll, ← Function.iterate_add_apply, ← h1]
    rw [← iterate_dekkingPhi_eq_wordEndomap, ← iterate_dekkingPhi_eq_wordEndomap, hstep]
  induction w with
  | nil => simp [iterate_expandWord_nil]
  | cons q w ih =>
    rw [← List.singleton_append, iterate_expandWord_append, iterate_expandWord_append,
      wordEndomap_append, wordEndomap_append, hsingle q i hi, ih]

/-- **Lemma (`lem:ultimatelyperiodic`)**: When `Q` and `V` are finite, there exist `p ≥ 1` and
`r ≥ 0` such that `wordEndomap T lam (h.expandWord^[i] w) = wordEndomap T lam
(h.expandWord^[p + i] w)` for every word `w : List Q` and every `i ≥ r`. -/
theorem lem_ultimatelyPeriodic [Finite Q] [Finite V] (h : UniformMorphism k Q)
    (lam : Q → Δ) (T : UniformTransducer V Δ Γ) :
    ∃ p r : ℕ, 1 ≤ p ∧ ∀ (w : List Q) (i : ℕ), r ≤ i →
      wordEndomap T lam (h.expandWord^[i] w) = wordEndomap T lam (h.expandWord^[p + i] w) := by
  obtain ⟨a, b, hab_ne, hab_eq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ ↦ (dekkingPhi h)^[n] (fun q ↦ wordEndomap T lam [q]))
  rcases lt_or_gt_of_ne hab_ne with hlt | hgt
  · refine ⟨b - a, a, by omega, (isPeriodPreperiod_of_iterate_eq (by omega) ?_).2⟩
    rw [Nat.sub_add_cancel hlt.le]; exact hab_eq.symm
  · refine ⟨a - b, b, by omega, (isPeriodPreperiod_of_iterate_eq (by omega) ?_).2⟩
    rw [Nat.sub_add_cancel hgt.le]; exact hab_eq

end OrbitPeriodicity

/-! ### Section 3: Dekking's morphism, signature stability, and fixed-point identity -/

section DekkingConstruction

variable {k : ℕ} {Q V Δ Γ : Type*}

/-- Signature tuple `I(w) = (f_{λ(w)}, f_{λ(h(w))}, ..., f_{λ(h^{p+r-1}(w))})` of length `p + r`.
-/
def dekkingSignature (h : UniformMorphism k Q) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    (p r : ℕ) (w : List Q) : Fin (p + r) → (V → V) :=
  fun i ↦ wordEndomap T lam (h.expandWord^[i.1] w)

/-- Definitional unfolding of `dekkingSignature`. -/
theorem dekkingSignature_def (h : UniformMorphism k Q) (lam : Q → Δ)
    (T : UniformTransducer V Δ Γ) (p r : ℕ) (w : List Q) :
    dekkingSignature h lam T p r w = fun i ↦ wordEndomap T lam (h.expandWord^[i.1] w) := rfl

/-- Pointwise evaluation of `dekkingSignature`. -/
@[simp, grind =]
theorem dekkingSignature_apply (h : UniformMorphism k Q) (lam : Q → Δ)
    (T : UniformTransducer V Δ Γ) (p r : ℕ) (w : List Q) (i : Fin (p + r)) :
    dekkingSignature h lam T p r w i = wordEndomap T lam (h.expandWord^[i.1] w) := rfl

/-- The empty word has constant-identity signature. -/
@[simp, grind =]
theorem dekkingSignature_nil (h : UniformMorphism k Q) (lam : Q → Δ)
    (T : UniformTransducer V Δ Γ) (p r : ℕ) :
    dekkingSignature h lam T p r [] = fun _ ↦ id := by
  funext i; simp [iterate_expandWord_nil]

/-- Ambient state type `Q × (Fin (p + r) → (V → V))` containing Dekking's `Q̃` and reachable set
`Ω`. -/
abbrev DekkingState (Q : Type*) (V : Type*) (p r : ℕ) : Type _ :=
  Q × (Fin (p + r) → (V → V))

/-- Shifting a signature tuple `s : Fin (p + r) → (V → V)` by one step of `h`, wrapping
index `p + r - 1` back to `r`. -/
def shiftSignature (p r : ℕ) (hp : 1 ≤ p) (s : Fin (p + r) → (V → V)) :
    Fin (p + r) → (V → V) :=
  fun i ↦ if hi : i.1 + 1 < p + r then s ⟨i.1 + 1, hi⟩ else s ⟨r, by omega⟩

/-- Definitional unfolding of `shiftSignature`. -/
theorem shiftSignature_def (p r : ℕ) (hp : 1 ≤ p) (s : Fin (p + r) → (V → V)) :
    shiftSignature p r hp s =
      fun i ↦ if hi : i.1 + 1 < p + r then s ⟨i.1 + 1, hi⟩ else s ⟨r, by omega⟩ := rfl

/-- Updating a signature `s` along `h.expandWord` followed by appending `z : List Q`. -/
def stepSignature (h : UniformMorphism k Q) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    (p r : ℕ) (hp : 1 ≤ p) (s : Fin (p + r) → (V → V)) (z : List Q) :
    Fin (p + r) → (V → V) :=
  fun i ↦ dekkingSignature h lam T p r z i ∘ shiftSignature p r hp s i

/-- Definitional unfolding of `stepSignature`. -/
theorem stepSignature_def (h : UniformMorphism k Q) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    (p r : ℕ) (hp : 1 ≤ p) (s : Fin (p + r) → (V → V)) (z : List Q) :
    stepSignature h lam T p r hp s z =
      fun i ↦ dekkingSignature h lam T p r z i ∘ shiftSignature p r hp s i := rfl

/-- Under `IsPeriodPreperiod`, `shiftSignature` computes `dekkingSignature` on `h.expandWord w`.
-/
theorem shiftSignature_dekkingSignature {h : UniformMorphism k Q} {lam : Q → Δ}
    {T : UniformTransducer V Δ Γ} {p r : ℕ} {hp : 1 ≤ p}
    (hper : IsPeriodPreperiod h lam T p r) (w : List Q) :
    shiftSignature p r hp (dekkingSignature h lam T p r w) =
      dekkingSignature h lam T p r (h.expandWord w) := by
  funext i; simp only [shiftSignature_def, dekkingSignature_apply]
  by_cases hi : i.1 + 1 < p + r
  · simp [hi, Function.iterate_succ_apply]
  · have hir : (i.1).succ = p + r := by omega
    simp only [hi, ↓reduceDIte]
    rw [← Function.iterate_succ_apply h.expandWord i.1 w, hir]
    exact hper.2 w r le_rfl

/-- Under `IsPeriodPreperiod`, `stepSignature` advances `I(w)` by `z` to `I(h(w) ++ z)`. -/
theorem stepSignature_dekkingSignature {h : UniformMorphism k Q} {lam : Q → Δ}
    {T : UniformTransducer V Δ Γ} {p r : ℕ} {hp : 1 ≤ p}
    (hper : IsPeriodPreperiod h lam T p r) (w z : List Q) :
    stepSignature h lam T p r hp (dekkingSignature h lam T p r w) z =
      dekkingSignature h lam T p r (h.expandWord w ++ z) := by
  funext i; rw [stepSignature_def]
  change (dekkingSignature h lam T p r z i ∘
    shiftSignature p r hp (dekkingSignature h lam T p r w) i) = _
  rw [shiftSignature_dekkingSignature hper w]
  simp [dekkingSignature_apply, iterate_expandWord_append]

/-- Signature congruence: equal signatures `I(u) = I(v)` remain equal after applying `h` and
appending `z`. -/
theorem dekkingSignature_expandWord_append_congr {h : UniformMorphism k Q} {lam : Q → Δ}
    {T : UniformTransducer V Δ Γ} {p r : ℕ} (hp : 1 ≤ p)
    (hper : IsPeriodPreperiod h lam T p r) {u v : List Q}
    (huv : dekkingSignature h lam T p r u = dekkingSignature h lam T p r v) (z : List Q) :
    dekkingSignature h lam T p r (h.expandWord u ++ z) =
      dekkingSignature h lam T p r (h.expandWord v ++ z) := by
  rw [← stepSignature_dekkingSignature (hp := hp) hper u z, huv,
    stepSignature_dekkingSignature (hp := hp) hper v z]

/-- Dekking's `k`-uniform morphism `h̃` on `DekkingState Q V p r` (`eq:morphism`). -/
def dekkingMorphism (h : UniformMorphism k Q) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    (p r : ℕ) (hp : 1 ≤ p) : UniformMorphism k (DekkingState Q V p r) where
  block q d := (h.block q.1 d, stepSignature h lam T p r hp q.2 ((h.wordBlock q.1).take d.1))

/-- Definitional unfolding of `dekkingMorphism`. -/
theorem dekkingMorphism_def (h : UniformMorphism k Q) (lam : Q → Δ)
    (T : UniformTransducer V Δ Γ) (p r : ℕ) (hp : 1 ≤ p) :
    dekkingMorphism h lam T p r hp = ⟨fun q d ↦
      (h.block q.1 d, stepSignature h lam T p r hp q.2 ((h.wordBlock q.1).take d.1))⟩ := rfl

/-- Block action of `dekkingMorphism`. -/
@[simp, grind =]
theorem dekkingMorphism_block (h : UniformMorphism k Q) (lam : Q → Δ)
    (T : UniformTransducer V Δ Γ) (p r : ℕ) (hp : 1 ≤ p)
    (q : DekkingState Q V p r) (d : Fin k) :
    (dekkingMorphism h lam T p r hp).block q d =
      (h.block q.1 d, stepSignature h lam T p r hp q.2 ((h.wordBlock q.1).take d.1)) := rfl

/-- Initial state `q̃₀ = (q₀, I(ε))` of Dekking's morphism and reachable DFAO. -/
def dekkingInitState (h : UniformMorphism k Q) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    (p r : ℕ) (q₀ : Q) : DekkingState Q V p r :=
  (q₀, dekkingSignature h lam T p r [])

/-- Definitional unfolding of `dekkingInitState`. -/
theorem dekkingInitState_def (h : UniformMorphism k Q) (lam : Q → Δ)
    (T : UniformTransducer V Δ Γ) (p r : ℕ) (q₀ : Q) :
    dekkingInitState h lam T p r q₀ = (q₀, dekkingSignature h lam T p r []) := rfl

/-- Prolongability of `h` at `q₀` implies prolongability of `dekkingMorphism` at `q̃₀`. -/
theorem isProlongable_dekkingMorphism [NeZero k] {h : UniformMorphism k Q} {q₀ : Q}
    (hh : h.IsProlongable q₀) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    (p r : ℕ) (hp : 1 ≤ p) :
    (dekkingMorphism h lam T p r hp).IsProlongable (dekkingInitState h lam T p r q₀) := by
  rw [UniformMorphism.isProlongable_iff, dekkingMorphism_block, dekkingInitState_def]
  ext
  · exact hh.block_zero
  · simp [stepSignature_def, shiftSignature_def]

/-- Dekking's coding `λ̃(a, s) = σ(s_0(v₀), λ(a))` (`def:tildeLambda`). -/
def dekkingCoding (lam : Q → Δ) (T : UniformTransducer V Δ Γ) (p r : ℕ) (hp : 1 ≤ p)
    (q : DekkingState Q V p r) : Γ :=
  T.output (q.2 ⟨0, by omega⟩ T.start) (lam q.1)

/-- Definitional unfolding of `dekkingCoding`. -/
theorem dekkingCoding_def (lam : Q → Δ) (T : UniformTransducer V Δ Γ) (p r : ℕ) (hp : 1 ≤ p)
    (q : DekkingState Q V p r) :
    dekkingCoding lam T p r hp q = T.output (q.2 ⟨0, by omega⟩ T.start) (lam q.1) := rfl

/-- Evaluating `dekkingCoding` on `(a, dekkingSignature h lam T p r w)` produces
`T.output (T.eval (w.map lam)) (lam a)`. -/
@[simp]
theorem dekkingCoding_pair_dekkingSignature (h : UniformMorphism k Q) (lam : Q → Δ)
    (T : UniformTransducer V Δ Γ) (p r : ℕ) (hp : 1 ≤ p) (a : Q) (w : List Q) :
    dekkingCoding lam T p r hp (a, dekkingSignature h lam T p r w) =
      T.output (T.eval (w.map lam)) (lam a) := rfl

/-- Prefix decomposition `q_0 ... q_{k*n+d-1} = h(q_0 ... q_{n-1}) h(q_n)_0 ... h(q_n)_{d-1}`
(`eq:subSequence`). -/
theorem map_range_mul_add_fixedPoint [NeZero k] (hk : 2 ≤ k) {h : UniformMorphism k Q}
    {q₀ : Q} (hh : h.IsProlongable q₀) (n : ℕ) (d : Fin k) :
    (List.range (k * n + d)).map (h.fixedPoint q₀) =
      h.expandWord ((List.range n).map (h.fixedPoint q₀)) ++
        (h.wordBlock (h.fixedPoint q₀ n)).take d.1 := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  have hik : i < k * n + d.1 := by simpa using hi₁
  have hlen : (h.expandWord ((List.range n).map (h.fixedPoint q₀))).length = k * n := by simp
  by_cases hi : i < k * n
  · have hiE : i < (h.expandWord ((List.range n).map (h.fixedPoint q₀))).length :=
      hlen.symm ▸ hi
    rw [List.getElem_append_left hiE, h.getElem_expandWord _ i hiE]
    simpa using hh.fixedPoint_div_mod hk i
  · have hkn : k * n ≤ i := Nat.le_of_not_lt hi
    rw [List.getElem_append_right (hlen.symm ▸ hkn)]
    simp only [List.getElem_map, List.getElem_range, hlen, List.getElem_take, h.getElem_wordBlock]
    rw [← hh.fixedPoint_mul_add hk ⟨i - k * n, by omega⟩ n]
    simp [Nat.add_sub_cancel' hkn]

/-- **Element equality (`eq:elementEquality`)**: for all `n : ℕ`, the `n`-th symbol of the
fixed point of `dekkingMorphism` from `q̃₀` equals `(q_n, I(q_0 ... q_{n-1}))`. -/
theorem dekkingFixedPoint_eq [NeZero k] (hk : 2 ≤ k) {h : UniformMorphism k Q} {q₀ : Q}
    (hh : h.IsProlongable q₀) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    {p r : ℕ} (hp : 1 ≤ p) (hper : IsPeriodPreperiod h lam T p r) (n : ℕ) :
    (dekkingMorphism h lam T p r hp).fixedPoint (dekkingInitState h lam T p r q₀) n =
      (h.fixedPoint q₀ n,
        dekkingSignature h lam T p r ((List.range n).map (h.fixedPoint q₀))) := by
  let x : ℕ → DekkingState Q V p r := fun m ↦
    (h.fixedPoint q₀ m, dekkingSignature h lam T p r ((List.range m).map (h.fixedPoint q₀)))
  have hx : x =
      (dekkingMorphism h lam T p r hp).fixedPoint (dekkingInitState h lam T p r q₀) := by
    refine ((isProlongable_dekkingMorphism hh lam T p r hp).eq_fixedPoint_iff hk).mpr
      ⟨by simp [x, dekkingInitState_def], fun m d ↦ ?_⟩
    dsimp [x]; ext1
    · exact hh.fixedPoint_mul_add hk d m
    · rw [map_range_mul_add_fixedPoint hk hh m d, stepSignature_dekkingSignature hper]
  exact congrFun hx.symm n

/-- Level-`m` `iterWord` correspondence matching the prefix invariance on `0 ≤ n < k^m`. -/
theorem dekkingIterWord_getElem_eq [NeZero k] (hk : 2 ≤ k) {h : UniformMorphism k Q} {q₀ : Q}
    (hh : h.IsProlongable q₀) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    {p r : ℕ} (hp : 1 ≤ p) (hper : IsPeriodPreperiod h lam T p r) (m n : ℕ)
    (hn : n < ((dekkingMorphism h lam T p r hp).iterWord
      (dekkingInitState h lam T p r q₀) m).length) :
    ((dekkingMorphism h lam T p r hp).iterWord (dekkingInitState h lam T p r q₀) m)[n] =
      (h.fixedPoint q₀ n, dekkingSignature h lam T p r ((h.iterWord q₀ m).take n)) := by
  have hnk : n < k ^ m := by simpa using hn
  rw [(isProlongable_dekkingMorphism hh lam T p r hp).getElem_iterWord hk m hn,
    dekkingFixedPoint_eq hk hh lam T hp hper n, hh.iterWord_eq_map_range hk m, ← List.map_take,
    List.take_range, Nat.min_eq_left hnk.le]

/-- **Main fixed-point transduction identity**: `λ̃(q̃_n) = T(λ(h^ω(q₀)))_n` for all `n : ℕ`. -/
theorem dekkingCoding_dekkingFixedPoint_eq [NeZero k] (hk : 2 ≤ k) {h : UniformMorphism k Q}
    {q₀ : Q} (hh : h.IsProlongable q₀) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    {p r : ℕ} (hp : 1 ≤ p) (hper : IsPeriodPreperiod h lam T p r) (n : ℕ) :
    dekkingCoding lam T p r hp
        ((dekkingMorphism h lam T p r hp).fixedPoint (dekkingInitState h lam T p r q₀) n) =
      T.transduce (lam ∘ h.fixedPoint q₀) n := by
  rw [dekkingFixedPoint_eq hk hh lam T hp hper n, dekkingCoding_pair_dekkingSignature,
    T.transduce_eq_output_eval, List.map_map]; rfl

end DekkingConstruction

/-! ### Section 3: Reachable DFAO `M'` and `thm:automaticTransduce` -/

section MainTheorem

variable {k : ℕ} {Q V Δ Γ : Type*}

/-- Ambient DFAO on `DekkingState Q V p r` obtained from `dekkingMorphism`, `dekkingInitState`,
and `dekkingCoding`. -/
def dekkingDFAO (h : UniformMorphism k Q) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    (p r : ℕ) (hp : 1 ≤ p) (q₀ : Q) : DFAO (Fin k) (DekkingState Q V p r) Γ :=
  (dekkingMorphism h lam T p r hp).toDFAO (dekkingInitState h lam T p r q₀)
    (dekkingCoding lam T p r hp)

/-- Definitional unfolding of `dekkingDFAO`. -/
theorem dekkingDFAO_def (h : UniformMorphism k Q) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    (p r : ℕ) (hp : 1 ≤ p) (q₀ : Q) :
    dekkingDFAO h lam T p r hp q₀ =
      (dekkingMorphism h lam T p r hp).toDFAO (dekkingInitState h lam T p r q₀)
        (dekkingCoding lam T p r hp) := rfl

/-- Explicit reachable DFAO `M' = ⟨Ω, Fin k, δ̃, q̃₀, Γ, λ̃⟩` restricting `dekkingDFAO` to its
reachable state set `Ω`. -/
def dekkingReachableDFAO (h : UniformMorphism k Q) (lam : Q → Δ)
    (T : UniformTransducer V Δ Γ) (p r : ℕ) (hp : 1 ≤ p) (q₀ : Q) :
    DFAO (Fin k) (dekkingDFAO h lam T p r hp q₀).reachable Γ :=
  (dekkingDFAO h lam T p r hp q₀).restrictReachable

/-- Definitional unfolding of `dekkingReachableDFAO`. -/
theorem dekkingReachableDFAO_def (h : UniformMorphism k Q) (lam : Q → Δ)
    (T : UniformTransducer V Δ Γ) (p r : ℕ) (hp : 1 ≤ p) (q₀ : Q) :
    dekkingReachableDFAO h lam T p r hp q₀ =
      (dekkingDFAO h lam T p r hp q₀).restrictReachable := rfl

/-- Every reachable state of `dekkingDFAO` belongs to Dekking's subset
`Q̃ = {(a, I(w)) | a ∈ Q, w ∈ Q*}`. -/
theorem mem_dekkingReachable_exists_word {h : UniformMorphism k Q} {lam : Q → Δ}
    {T : UniformTransducer V Δ Γ} {p r : ℕ} {hp : 1 ≤ p}
    (hper : IsPeriodPreperiod h lam T p r) (q₀ : Q)
    {s : DekkingState Q V p r} (hs : s ∈ (dekkingDFAO h lam T p r hp q₀).reachable) :
    ∃ (a : Q) (w : List Q), s = (a, dekkingSignature h lam T p r w) := by
  obtain ⟨u, rfl⟩ := (dekkingDFAO h lam T p r hp q₀).mem_reachable_iff.mp hs
  suffices ∀ (a : Q) (w : List Q) (v : List (Fin k)), ∃ (a' : Q) (w' : List Q),
      (dekkingDFAO h lam T p r hp q₀).evalFrom (a, dekkingSignature h lam T p r w) v =
        (a', dekkingSignature h lam T p r w') by
    rw [DFAO.eval_eq_evalFrom, dekkingDFAO_def, UniformMorphism.toDFAO_start]; exact this q₀ [] u
  intro a w v
  induction v generalizing a w with
  | nil => exact ⟨a, w, DFAO.evalFrom_nil _ _⟩
  | cons d v ih =>
    rw [DFAO.evalFrom_cons]
    have hstep : (dekkingDFAO h lam T p r hp q₀).step (a, dekkingSignature h lam T p r w) d =
        (h.block a d,
          dekkingSignature h lam T p r (h.expandWord w ++ (h.wordBlock a).take d.1)) := by
      simp [dekkingDFAO_def, stepSignature_dekkingSignature hper]
    rw [hstep]; exact ih _ _

/-- Feeding reversed canonical base-`k` digits into `dekkingReachableDFAO` outputs
`T.transduce (lam ∘ h.fixedPoint q₀) n`. -/
theorem dekkingReachableDFAO_output_eval_digits_reverse [NeZero k] (hk : 2 ≤ k)
    {h : UniformMorphism k Q} {q₀ : Q} (hh : h.IsProlongable q₀) (lam : Q → Δ)
    (T : UniformTransducer V Δ Γ) {p r : ℕ} (hp : 1 ≤ p)
    (hper : IsPeriodPreperiod h lam T p r) (n : ℕ) :
    (dekkingReachableDFAO h lam T p r hp q₀).output
        ((dekkingReachableDFAO h lam T p r hp q₀).eval
          (((Nat.digits k n).map (Fin.ofNat k)).reverse)) =
      T.transduce (lam ∘ h.fixedPoint q₀) n := by
  rw [dekkingReachableDFAO_def, DFAO.output_eval_restrictReachable, dekkingDFAO_def,
    UniformMorphism.toDFAO_output, UniformMorphism.eval_toDFAO_digits_reverse,
    dekkingCoding_dekkingFixedPoint_eq hk hh lam T hp hper n]

/-- Every `1`-automatic sequence is eventually periodic. -/
theorem isEventuallyPeriodicSeq_of_isAutomatic_one {x : ℕ → Δ} (hx : TauCeti.IsAutomatic 1 x) :
    Function.IsEventuallyPeriodicSeq x := by
  obtain ⟨σ, _, M, hM⟩ := TauCeti.isAutomatic_iff.mp hx
  have hEq : x = fun n ↦ M.compute (List.replicate n (Fin.ofNat 1 1)) :=
    funext fun n ↦ by simp [hM n, Nat.digits_one, List.map_replicate, DFAO.compute_def]
  rw [hEq]; exact M.isEventuallyPeriodicSeq_compute_replicate (Fin.ofNat 1 1)

/-- **Theorem (`thm:automaticTransduce`)**: For every nonzero base `k` (`[NeZero k]`),
finite-state `1`-uniform transducer `T`, and `k`-automatic sequence `x : ℕ → Δ`, the transduced
sequence `T.transduce x` is `k`-automatic. -/
theorem thm_automaticTransduce {k : ℕ} [NeZero k] [Finite V]
    (T : UniformTransducer V Δ Γ) {x : ℕ → Δ} (hx : TauCeti.IsAutomatic k x) :
    TauCeti.IsAutomatic k (T.transduce x) := by
  obtain rfl | hk : k = 1 ∨ 2 ≤ k := by have := NeZero.ne k; omega
  · exact T.isAutomatic_transduce_of_eventuallyPeriodic
      (isEventuallyPeriodicSeq_of_isAutomatic_one hx)
  · obtain ⟨Q, _, h, q₀, lam, hh, hx_eq⟩ := TauCeti.IsAutomatic.exists_uniformMorphism hk hx
    obtain ⟨p, r, hp, hper_fn⟩ := lem_ultimatelyPeriodic h lam T
    have hper : IsPeriodPreperiod h lam T p r := ⟨hp, hper_fn⟩
    rw [show x = lam ∘ h.fixedPoint q₀ from funext hx_eq]
    rw [show T.transduce (lam ∘ h.fixedPoint q₀) = fun n ↦ dekkingCoding lam T p r hp
        ((dekkingMorphism h lam T p r hp).fixedPoint (dekkingInitState h lam T p r q₀) n) from
      funext fun n ↦ (dekkingCoding_dekkingFixedPoint_eq hk hh lam T hp hper n).symm]
    exact (dekkingMorphism h lam T p r hp).isAutomatic_map_fixedPoint
      (dekkingInitState h lam T p r q₀) (dekkingCoding lam T p r hp)

/-- Explicit reachable-DFAO realization for `2 ≤ k`: `dekkingReachableDFAO` witnesses
`TauCeti.IsAutomatic k (T.transduce (lam ∘ h.fixedPoint q₀))`. -/
theorem isAutomatic_transduce_via_dekkingReachableDFAO [NeZero k] (hk : 2 ≤ k)
    [Finite Q] [Finite V] {h : UniformMorphism k Q} {q₀ : Q} (hh : h.IsProlongable q₀)
    (lam : Q → Δ) (T : UniformTransducer V Δ Γ) {p r : ℕ} (hp : 1 ≤ p)
    (hper : IsPeriodPreperiod h lam T p r) :
    TauCeti.IsAutomatic k (T.transduce (lam ∘ h.fixedPoint q₀)) := by
  have : Finite (dekkingDFAO h lam T p r hp q₀).reachable := Subtype.finite
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (dekkingDFAO h lam T p r hp q₀).reachable
  refine TauCeti.isAutomatic_iff_exists_dfao_reverse.mpr
    ⟨Fin m, inferInstance, DFAO.reindex e (dekkingReachableDFAO h lam T p r hp q₀), fun n ↦ ?_⟩
  rw [DFAO.output_eval_reindex,
    dekkingReachableDFAO_output_eval_digits_reverse hk hh lam T hp hper]

end MainTheorem

/-! ### Section 4: Algorithms 1 and 2 (`alg:findpr`, `alg:genauto`) -/

section Implementation

variable {k : ℕ} {Q V Δ Γ : Type*}

/-- Bounded cycle-detection helper scanning `Φ^[n] g₀` for `n = 1, 2, ...` (`alg:findpr`). -/
def findPeriodPreperiodAux [Fintype Q] [DecidableEq Q] [Fintype V] [DecidableEq V]
    (Φ : (Q → (V → V)) → (Q → (V → V))) :
    ℕ → ℕ → (Q → (V → V)) → List ((Q → (V → V)) × ℕ) → ℕ × ℕ
  | 0, n, _, _ => (1, n)
  | fuel + 1, n, cur, seen =>
    match seen.find? (fun p ↦ decide (p.1 = cur)) with
    | some (_, l) => (n - l, l)
    | none => findPeriodPreperiodAux Φ fuel (n + 1) (Φ cur) ((cur, n) :: seen)

/-- **Algorithm 1 (`alg:findpr`)**: Deterministically computes period `p` and preperiod `r` by
scanning the orbit of `fun q ↦ wordEndomap T lam [q]` under `dekkingPhi h` until a collision
is found. -/
def findPeriodPreperiod [Fintype Q] [DecidableEq Q] [Fintype V] [DecidableEq V]
    (h : UniformMorphism k Q) (lam : Q → Δ) (T : UniformTransducer V Δ Γ) : ℕ × ℕ :=
  let Φ := dekkingPhi h
  let g₀ : Q → (V → V) := fun q ↦ wordEndomap T lam [q]
  findPeriodPreperiodAux Φ (Fintype.card (Q → (V → V)) + 1) 1 (Φ g₀) []

private theorem length_le_card_of_nodup {α : Type*} [Fintype α]
    {l : List α} (hl : l.Nodup) : l.length ≤ Fintype.card α := by
  classical
  simpa [List.toFinset_card_of_nodup hl] using Finset.card_le_univ l.toFinset

private theorem findPeriodPreperiodAux_spec [Fintype Q] [DecidableEq Q] [Fintype V]
    [DecidableEq V] (Φ : (Q → (V → V)) → (Q → (V → V))) (g₀ : Q → (V → V)) :
    ∀ (fuel n : ℕ) (cur : Q → (V → V)) (seen : List ((Q → (V → V)) × ℕ)),
      cur = Φ^[n] g₀ → 1 ≤ n → n = seen.length + 1 →
      (∀ e ∈ seen, 1 ≤ e.2 ∧ e.2 < n ∧ e.1 = Φ^[e.2] g₀) →
      (seen.map Prod.fst).Nodup → seen.length + fuel = Fintype.card (Q → (V → V)) + 1 →
      let res := findPeriodPreperiodAux Φ fuel n cur seen
      1 ≤ res.1 ∧ 1 ≤ res.2 ∧ res.1 ≤ Fintype.card (Q → (V → V)) ∧
        res.2 ≤ Fintype.card (Q → (V → V)) ∧ Φ^[res.1 + res.2] g₀ = Φ^[res.2] g₀ := by
  intro fuel
  induction fuel with
  | zero =>
    intro n cur seen _ _ _ _ hnd hsum
    have hle := length_le_card_of_nodup hnd
    simp only [List.length_map, Nat.add_zero] at hle hsum; omega
  | succ fuel ih =>
    intro n cur seen hcur hn1 hlen hseen hnd hsum
    rw [findPeriodPreperiodAux]
    cases hfind : seen.find? (fun p ↦ decide (p.1 = cur)) with
    | some entry =>
      obtain ⟨g, l⟩ := entry; dsimp only
      have hmem := List.mem_of_find?_eq_some hfind
      have hgc : g = cur := of_decide_eq_true (by simpa using List.find?_some hfind)
      obtain ⟨hl1, hln, hgl⟩ := hseen (g, l) hmem; dsimp only at hl1 hln hgl
      have hle : seen.length ≤ Fintype.card (Q → (V → V)) := by
        simpa [List.length_map] using length_le_card_of_nodup hnd
      exact ⟨by omega, hl1, by omega, by omega,
        by rw [Nat.sub_add_cancel hln.le, ← hcur, ← hgc, hgl]⟩
    | none =>
      have hnotmem : cur ∉ seen.map Prod.fst := by
        rintro hmem; obtain ⟨⟨g, l⟩, hgm, hgf⟩ := List.mem_map.mp hmem
        exact (List.find?_eq_none.mp hfind (g, l) hgm) (decide_eq_true hgf)
      refine ih (n + 1) (Φ cur) ((cur, n) :: seen) ?_ (by omega) (by simp [hlen]) ?_ ?_ ?_
      · rw [Function.iterate_succ_apply', hcur]
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨hn1, Nat.lt_succ_self n, hcur⟩
        · obtain ⟨h1, h2, h3⟩ := hseen e he; exact ⟨h1, Nat.lt_trans h2 (by omega), h3⟩
      · rw [List.map_cons, List.nodup_cons]; exact ⟨hnotmem, hnd⟩
      · simp only [List.length_cons]; omega

/-- **Algorithm 1 correctness (`alg:findpr`)**: `(p, r) := findPeriodPreperiod h lam T` satisfies
`1 ≤ p`, `1 ≤ r`, `p, r ≤ Fintype.card (Q → (V → V))`, and `IsPeriodPreperiod h lam T p r`. -/
theorem findPeriodPreperiod_spec [Fintype Q] [DecidableEq Q] [Fintype V] [DecidableEq V]
    (h : UniformMorphism k Q) (lam : Q → Δ) (T : UniformTransducer V Δ Γ) :
    let res := findPeriodPreperiod h lam T
    1 ≤ res.1 ∧ 1 ≤ res.2 ∧ res.1 ≤ Fintype.card (Q → (V → V)) ∧
      res.2 ≤ Fintype.card (Q → (V → V)) ∧ IsPeriodPreperiod h lam T res.1 res.2 := by
  let Φ : (Q → (V → V)) → (Q → (V → V)) := dekkingPhi h
  let g₀ : Q → (V → V) := fun q ↦ wordEndomap T lam [q]
  have haux := findPeriodPreperiodAux_spec Φ g₀
    (Fintype.card (Q → (V → V)) + 1) 1 (Φ g₀) [] rfl le_rfl rfl
    (fun _ hmem ↦ False.elim (List.not_mem_nil hmem)) List.nodup_nil (by simp)
  dsimp only at haux; rcases haux with ⟨hp1, hr1, hpc, hrc, hcoll⟩
  exact ⟨hp1, hr1, hpc, hrc, isPeriodPreperiod_of_iterate_eq hp1 hcoll⟩

/-- **Complexity bound for Algorithm 1 (L431)**: `p` and `r` returned by `findPeriodPreperiod`
satisfy `p, r ≤ |V| ^ (|Q| * |V|)`. -/
theorem findPeriodPreperiod_bounds [Fintype Q] [DecidableEq Q] [Fintype V] [DecidableEq V]
    (h : UniformMorphism k Q) (lam : Q → Δ) (T : UniformTransducer V Δ Γ) :
    let res := findPeriodPreperiod h lam T
    1 ≤ res.1 ∧ 1 ≤ res.2 ∧ res.1 ≤ (Fintype.card V) ^ (Fintype.card Q * Fintype.card V) ∧
      res.2 ≤ (Fintype.card V) ^ (Fintype.card Q * Fintype.card V) := by
  have hcard : Fintype.card (Q → (V → V)) =
      (Fintype.card V) ^ (Fintype.card Q * Fintype.card V) := by
    rw [Fintype.card_fun, Fintype.card_fun, ← pow_mul, mul_comm (Fintype.card V)]
  obtain ⟨hp1, hr1, hpc, hrc, -⟩ := findPeriodPreperiod_spec h lam T
  exact ⟨hp1, hr1, hcard ▸ hpc, hcard ▸ hrc⟩

/-- Single-vertex expansion along a list of digits `ds : List (Fin k)` in BFS (`alg:genauto`). -/
def expandNeighborsList {S : Type*} [DecidableEq S] {k : ℕ}
    (step : S → Fin k → S) (curr : S) (ds : List (Fin k))
    (acc : Finset S × List S) : Finset S × List S :=
  ds.foldl (fun st d ↦
    let nxt := step curr d; if nxt ∈ st.1 then st else (insert nxt st.1, st.2 ++ [nxt])) acc

/-- Full `0, ..., k - 1` neighbor expansion in Algorithm 2. -/
def expandNeighbors {S : Type*} [DecidableEq S] {k : ℕ}
    (step : S → Fin k → S) (curr : S) (visited : Finset S) (queue : List S) :
    Finset S × List S :=
  expandNeighborsList step curr (List.finRange k) (visited, queue)

/-- Fuel-bounded BFS loop collecting all reachable states (`alg:genauto`). -/
def reachableStatesBFSLoop {S : Type*} [DecidableEq S] {k : ℕ}
    (step : S → Fin k → S) : ℕ → Finset S → List S → Finset S
  | 0, visited, _ => visited
  | _ + 1, visited, [] => visited
  | fuel + 1, visited, curr :: rest =>
    let nextPair := expandNeighbors step curr visited rest
    reachableStatesBFSLoop step fuel nextPair.1 nextPair.2

/-- Exact number of state-pop and `k`-transition inspections executed by
`reachableStatesBFSLoop`. -/
def bfsVisitAndTransitionCount {S : Type*} [DecidableEq S] {k : ℕ}
    (step : S → Fin k → S) : ℕ → Finset S → List S → ℕ
  | 0, _, _ => 0
  | _ + 1, _, [] => 0
  | fuel + 1, visited, curr :: rest =>
    let nextPair := expandNeighbors step curr visited rest
    (1 + k) + bfsVisitAndTransitionCount step fuel nextPair.1 nextPair.2

/-- **Algorithm 2 (`alg:genauto`)**: Computes the reachable state set `Ω ⊆ DekkingState Q V p r`
from `q̃₀` by breadth-first search. -/
def reachableStatesBFS [Fintype Q] [Fintype V] [DecidableEq Q] [DecidableEq V]
    (h : UniformMorphism k Q) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    (p r : ℕ) (hp : 1 ≤ p) (q₀ : Q) : Finset (DekkingState Q V p r) :=
  let M := dekkingDFAO h lam T p r hp q₀
  reachableStatesBFSLoop M.step (Fintype.card (DekkingState Q V p r) + 1) {M.start} [M.start]

private theorem expandNeighborsList_cons {S : Type*} [DecidableEq S] {k : ℕ}
    (step : S → Fin k → S) (curr : S) (d : Fin k) (ds : List (Fin k))
    (V₀ : Finset S) (Q₀ : List S) :
    expandNeighborsList step curr (d :: ds) (V₀, Q₀) =
      expandNeighborsList step curr ds
        (if step curr d ∈ V₀ then (V₀, Q₀) else (insert (step curr d) V₀, Q₀ ++ [step curr d])) :=
  rfl

private theorem subset_expandNeighborsList {S : Type*} [DecidableEq S] {k : ℕ}
    (step : S → Fin k → S) (curr : S) (ds : List (Fin k)) (V₀ : Finset S) (Q₀ : List S) :
    V₀ ⊆ (expandNeighborsList step curr ds (V₀, Q₀)).1 := by
  induction ds generalizing V₀ Q₀ with
  | nil => exact Finset.Subset.rfl
  | cons d ds ih =>
    rw [expandNeighborsList_cons]; by_cases hd : step curr d ∈ V₀
    · simp only [hd, ↓reduceIte]; exact ih V₀ Q₀
    · simp only [hd, ↓reduceIte]; exact (Finset.subset_insert _ _).trans (ih _ _)

private theorem subset_reachableStatesBFSLoop {S : Type*} [DecidableEq S] {k : ℕ}
    (step : S → Fin k → S) (fuel : ℕ) (V₀ : Finset S) (Q₀ : List S) :
    V₀ ⊆ reachableStatesBFSLoop step fuel V₀ Q₀ := by
  induction fuel generalizing V₀ Q₀ with
  | zero => exact Finset.Subset.rfl
  | succ fuel ih =>
    cases Q₀ with
    | nil => exact Finset.Subset.rfl
    | cons curr rest =>
      rw [reachableStatesBFSLoop]
      exact (subset_expandNeighborsList step curr (List.finRange k) V₀ rest).trans (ih _ _)

private theorem expandNeighborsList_spec {S : Type*} [DecidableEq S] {k : ℕ}
    (step : S → Fin k → S) (curr : S) (ds : List (Fin k)) (V₀ : Finset S) (Q₀ : List S)
    (hQ₀_sub : ∀ x ∈ Q₀, x ∈ V₀) (hQ₀_nodup : Q₀.Nodup) :
    let res := expandNeighborsList step curr ds (V₀, Q₀)
    V₀ ⊆ res.1 ∧ (∀ d ∈ ds, step curr d ∈ res.1) ∧
      (∀ x ∈ res.1, x ∈ V₀ ∨ ∃ d ∈ ds, x = step curr d) ∧
      (∀ x, x ∈ res.2 ↔ x ∈ Q₀ ∨ (x ∈ res.1 ∧ x ∉ V₀)) ∧ res.2.Nodup := by
  induction ds generalizing V₀ Q₀ with
  | nil =>
    exact ⟨Finset.Subset.rfl, fun _ h ↦ False.elim (List.not_mem_nil h), fun _ hx ↦ Or.inl hx,
      fun _ ↦ ⟨Or.inl, fun h ↦ h.elim _root_.id fun ⟨a, b⟩ ↦ absurd a b⟩, hQ₀_nodup⟩
  | cons d ds ih =>
    rw [expandNeighborsList_cons]
    by_cases hd : step curr d ∈ V₀
    · simp only [hd, ↓reduceIte]
      rcases ih V₀ Q₀ hQ₀_sub hQ₀_nodup with ⟨hV, hds, hmem, hq, hnd⟩
      exact ⟨hV, fun d' hd' ↦ (List.mem_cons.mp hd').elim (fun h ↦ h ▸ hV hd) (hds d'),
        fun x hx ↦ (hmem x hx).imp_right fun ⟨d', hd', h⟩ ↦ ⟨d', List.mem_cons_of_mem d hd', h⟩,
        hq, hnd⟩
    · simp only [hd, ↓reduceIte]
      have hQ₁_sub : ∀ x ∈ Q₀ ++ [step curr d], x ∈ insert (step curr d) V₀ := fun x hx ↦
        (List.mem_append.mp hx).elim (fun h ↦ Finset.mem_insert_of_mem (hQ₀_sub x h))
          (fun h ↦ List.mem_singleton.mp h ▸ Finset.mem_insert_self _ _)
      have hQ₁_nodup : (Q₀ ++ [step curr d]).Nodup := List.nodup_append.mpr
        ⟨hQ₀_nodup, List.nodup_singleton _, fun x hxQ y hy1 heq ↦
          hd ((List.mem_singleton.mp hy1 ▸ heq) ▸ hQ₀_sub _ hxQ)⟩
      rcases ih _ _ hQ₁_sub hQ₁_nodup with ⟨hV, hds, hmem, hq, hnd⟩
      refine ⟨(Finset.subset_insert _ _).trans hV, fun d' hd' ↦ (List.mem_cons.mp hd').elim
        (fun h ↦ h ▸ hV (Finset.mem_insert_self _ _)) (hds d'), fun x hx ↦ ?_, fun x ↦ ?_, hnd⟩
      · rcases hmem x hx with hxins | ⟨d', hd', rfl⟩
        · exact (Finset.mem_insert.mp hxins).elim
            (fun h ↦ Or.inr ⟨d, List.mem_cons_self, h⟩) Or.inl
        · exact Or.inr ⟨d', List.mem_cons_of_mem d hd', rfl⟩
      · rw [hq x, List.mem_append, List.mem_singleton]; constructor
        · rintro ((hxQ | rfl) | ⟨hx1, hx2⟩)
          · exact Or.inl hxQ
          · exact Or.inr ⟨hV (Finset.mem_insert_self _ _), hd⟩
          · exact Or.inr ⟨hx1, fun hxV ↦ hx2 (Finset.mem_insert_of_mem hxV)⟩
        · rintro (hxQ | ⟨hx1, hx2⟩)
          · exact Or.inl (Or.inl hxQ)
          · by_cases hxd : x = step curr d
            · exact Or.inl (Or.inr hxd)
            · exact Or.inr ⟨hx1, by simp [Finset.mem_insert, hxd, hx2]⟩

private theorem expandNeighbors_step_invariant {S : Type*} [DecidableEq S] {k : ℕ}
    (step : S → Fin k → S) (curr : S) (visited : Finset S) (rest : List S)
    (hcurr_vis : curr ∈ visited) (hrest_sub : ∀ x ∈ rest, x ∈ visited)
    (hcurr_not_rest : curr ∉ rest) (hrest_nd : rest.Nodup) :
    let res := expandNeighbors step curr visited rest
    visited ⊆ res.1 ∧ (∀ d : Fin k, step curr d ∈ res.1) ∧
      (∀ x ∈ res.1, x ∈ visited ∨ ∃ d : Fin k, x = step curr d) ∧
      (∀ x ∈ res.2, x ∈ res.1) ∧ res.2.Nodup ∧
      (∀ x, x ∈ res.2 ↔ x ∈ rest ∨ (x ∈ res.1 ∧ x ∉ visited)) ∧
      (res.1.filter (· ∉ res.2)).card = (visited.filter (· ∉ curr :: rest)).card + 1 := by
  rcases expandNeighborsList_spec step curr (List.finRange k) visited rest hrest_sub hrest_nd with
    ⟨hV, hds, hmem, hq', hnd'⟩
  let res := expandNeighbors step curr visited rest
  have hq_sub' : ∀ x ∈ res.2, x ∈ res.1 := fun x hx ↦
    Or.elim ((hq' x).mp hx) (fun hr ↦ hV (hrest_sub x hr)) And.left
  have hcurr_not_q' : curr ∉ res.2 := fun hmemq ↦
    Or.elim ((hq' curr).mp hmemq) hcurr_not_rest fun ⟨_, hnv⟩ ↦ hnv hcurr_vis
  have heq_done : res.1.filter (· ∉ res.2) = insert curr (visited.filter (· ∉ curr :: rest)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, List.mem_cons, not_or]; constructor
    · rintro ⟨hxres, hnq'⟩
      have hxV : x ∈ visited := (hmem x hxres).elim _root_.id fun ⟨_, _, heq⟩ ↦
        by_contra fun hnv ↦ hnq' ((hq' _).mpr (Or.inr ⟨heq ▸ hxres, hnv⟩))
      by_cases hxc : x = curr
      · exact Or.inl hxc
      · exact Or.inr ⟨hxV, hxc, fun hxr ↦ hnq' ((hq' x).mpr (Or.inl hxr))⟩
    · rintro (rfl | ⟨hxV, _, hxr⟩)
      · exact ⟨hV hcurr_vis, hcurr_not_q'⟩
      · exact ⟨hV hxV, fun hm ↦ Or.elim ((hq' x).mp hm) hxr fun ⟨_, hnv⟩ ↦ hnv hxV⟩
  exact ⟨hV, fun d ↦ hds d (List.mem_finRange d),
    fun x hx ↦ (hmem x hx).imp_right fun ⟨d, _, hd⟩ ↦ ⟨d, hd⟩,
    hq_sub', hnd', hq', by rw [heq_done, Finset.card_insert_of_notMem (by simp)]⟩

private theorem evalFrom_mem_of_closed {α S : Type*} (M : DFAO α S Γ) (V : Finset S)
    (hclosed : ∀ s ∈ V, ∀ a : α, M.step s a ∈ V) {s : S} (hs : s ∈ V) (w : List α) :
    M.evalFrom s w ∈ V := by
  induction w generalizing s with
  | nil => rw [DFAO.evalFrom_nil]; exact hs
  | cons a w ih => rw [DFAO.evalFrom_cons]; exact ih (hclosed s hs a)

private theorem reachable_eq_of_closed {S : Type*} (M : DFAO (Fin k) S Γ) (V : Finset S)
    (hstart : M.start ∈ V) (hsound : ∀ s ∈ V, s ∈ M.reachable)
    (hclosed : ∀ s ∈ V, ∀ d : Fin k, M.step s d ∈ V) : (V : Set S) = M.reachable := by
  ext s; refine ⟨fun hs ↦ hsound s hs, fun hs ↦ ?_⟩
  obtain ⟨w, rfl⟩ := M.mem_reachable_iff.mp hs; rw [DFAO.eval_eq_evalFrom]
  exact evalFrom_mem_of_closed M V hclosed hstart w

private theorem reachableStatesBFSLoop_spec {S : Type*} [Fintype S] [DecidableEq S]
    (M : DFAO (Fin k) S Γ) :
    ∀ (fuel : ℕ) (visited : Finset S) (queue : List S),
      M.start ∈ visited → (∀ x ∈ queue, x ∈ visited) → queue.Nodup →
      (∀ s ∈ visited, s ∈ M.reachable) →
      (∀ s ∈ visited, s ∉ queue → ∀ d : Fin k, M.step s d ∈ visited) →
      (visited.filter (· ∉ queue)).card + fuel ≥ Fintype.card S + 1 →
      (reachableStatesBFSLoop M.step fuel visited queue : Set S) = M.reachable ∧
        bfsVisitAndTransitionCount M.step fuel visited queue =
          (1 + k) * ((reachableStatesBFSLoop M.step fuel visited queue).card -
            (visited.filter (· ∉ queue)).card) := by
  intro fuel
  induction fuel with
  | zero =>
    intro visited queue hstart _ _ hsound hclosed hprog
    cases queue with
    | nil =>
      exact ⟨reachable_eq_of_closed M visited hstart hsound
          (fun t ht d ↦ hclosed t ht (by simp) d),
        by simp [bfsVisitAndTransitionCount, reachableStatesBFSLoop]⟩
    | cons curr rest =>
      have : (visited.filter (· ∉ curr :: rest)).card ≤ Fintype.card S := Finset.card_le_univ _
      omega
  | succ fuel ih =>
    intro visited queue hstart hq hnodup hsound hclosed hprog
    cases queue with
    | nil =>
      refine ⟨?_, by simp [bfsVisitAndTransitionCount, reachableStatesBFSLoop]⟩
      rw [reachableStatesBFSLoop]
      exact reachable_eq_of_closed M visited hstart hsound (fun t ht d ↦ hclosed t ht (by simp) d)
    | cons curr rest =>
      rw [reachableStatesBFSLoop, bfsVisitAndTransitionCount]
      have hcurr_vis : curr ∈ visited := hq curr List.mem_cons_self
      rcases expandNeighbors_step_invariant M.step curr visited rest hcurr_vis
          (fun x hx ↦ hq x (List.mem_cons_of_mem curr hx))
          (List.nodup_cons.mp hnodup).1 (List.nodup_cons.mp hnodup).2 with
        ⟨hV, hds, hmem, hq_sub', hnd', hq', hcard_done⟩
      have hsound' : ∀ s ∈ (expandNeighbors M.step curr visited rest).1, s ∈ M.reachable :=
        fun s hs ↦ (hmem s hs).elim (hsound s) fun ⟨d, hd⟩ ↦
          hd ▸ M.step_mem_reachable (hsound curr hcurr_vis) d
      have hclosed' : ∀ s ∈ (expandNeighbors M.step curr visited rest).1,
          s ∉ (expandNeighbors M.step curr visited rest).2 →
            ∀ d : Fin k, M.step s d ∈ (expandNeighbors M.step curr visited rest).1 := by
        intro s hs hn d
        have hsV : s ∈ visited := (hmem s hs).elim _root_.id fun _ ↦
          by_contra fun hnv ↦ hn ((hq' s).mpr (Or.inr ⟨hs, hnv⟩))
        by_cases hsc : s = curr
        · subst hsc; exact hds d
        · exact hV (hclosed s hsV (fun hmq ↦ (List.mem_cons.mp hmq).elim hsc
            fun hsrest ↦ hn ((hq' s).mpr (Or.inl hsrest))) d)
      obtain ⟨ih_set, ih_cnt⟩ := ih _ _ (hV hstart) hq_sub' hnd' hsound' hclosed' (by omega)
      have hle_fin : ((expandNeighbors M.step curr visited rest).1.filter
            (· ∉ (expandNeighbors M.step curr visited rest).2)).card ≤
          (reachableStatesBFSLoop M.step fuel (expandNeighbors M.step curr visited rest).1
            (expandNeighbors M.step curr visited rest).2).card :=
        Finset.card_le_card
          ((Finset.filter_subset _ _).trans (subset_reachableStatesBFSLoop M.step fuel _ _))
      have h1 : (reachableStatesBFSLoop M.step fuel (expandNeighbors M.step curr visited rest).1
              (expandNeighbors M.step curr visited rest).2).card -
            (visited.filter (· ∉ curr :: rest)).card =
          1 + ((reachableStatesBFSLoop M.step fuel (expandNeighbors M.step curr visited rest).1
              (expandNeighbors M.step curr visited rest).2).card -
            ((visited.filter (· ∉ curr :: rest)).card + 1)) := by omega
      exact ⟨ih_set, by rw [ih_cnt, hcard_done, h1, Nat.mul_add, Nat.mul_one]⟩

private theorem dekkingBFS_loop_spec [Fintype Q] [Fintype V] [DecidableEq Q] [DecidableEq V]
    (h : UniformMorphism k Q) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    (p r : ℕ) (hp : 1 ≤ p) (q₀ : Q) :
    let M := dekkingDFAO h lam T p r hp q₀
    (reachableStatesBFSLoop M.step (Fintype.card (DekkingState Q V p r) + 1) {M.start}
        [M.start] : Set (DekkingState Q V p r)) = M.reachable ∧
      bfsVisitAndTransitionCount M.step (Fintype.card (DekkingState Q V p r) + 1) {M.start}
          [M.start] =
        (1 + k) * ((reachableStatesBFSLoop M.step (Fintype.card (DekkingState Q V p r) + 1)
            {M.start} [M.start]).card -
          (({M.start} : Finset (DekkingState Q V p r)).filter (· ∉ [M.start])).card) := by
  let M := dekkingDFAO h lam T p r hp q₀
  refine reachableStatesBFSLoop_spec M (Fintype.card (DekkingState Q V p r) + 1) {M.start}
    [M.start] (Finset.mem_singleton_self _) (fun x hx ↦ by simpa using hx)
    (List.nodup_singleton _) (fun s hs ↦ ?_) (fun s hs hns ↦ ?_) (by simp)
  · obtain rfl : s = M.start := Finset.mem_singleton.mp hs; exact M.start_mem_reachable
  · obtain rfl : s = M.start := Finset.mem_singleton.mp hs; exact absurd List.mem_cons_self hns

/-- Algorithm 2 (`reachableStatesBFS`) computes `(dekkingDFAO h lam T p r hp q₀).reachable`. -/
theorem coe_reachableStatesBFS_eq_reachable [Fintype Q] [Fintype V] [DecidableEq Q]
    [DecidableEq V] (h : UniformMorphism k Q) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    (p r : ℕ) (hp : 1 ≤ p) (q₀ : Q) :
    (reachableStatesBFS h lam T p r hp q₀ : Set (DekkingState Q V p r)) =
      (dekkingDFAO h lam T p r hp q₀).reachable :=
  (dekkingBFS_loop_spec h lam T p r hp q₀).1

/-- Every evaluated word lands inside `reachableStatesBFS`. -/
theorem eval_mem_reachableStatesBFS [Fintype Q] [Fintype V] [DecidableEq Q] [DecidableEq V]
    (h : UniformMorphism k Q) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    (p r : ℕ) (hp : 1 ≤ p) (q₀ : Q) (w : List (Fin k)) :
    (dekkingDFAO h lam T p r hp q₀).eval w ∈ reachableStatesBFS h lam T p r hp q₀ := by
  rw [← Finset.mem_coe, coe_reachableStatesBFS_eq_reachable, DFAO.mem_reachable_iff]
  exact ⟨w, rfl⟩

/-- The initial state `q̃₀` belongs to `reachableStatesBFS`. -/
theorem start_mem_reachableStatesBFS [Fintype Q] [Fintype V] [DecidableEq Q] [DecidableEq V]
    (h : UniformMorphism k Q) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    (p r : ℕ) (hp : 1 ≤ p) (q₀ : Q) :
    (dekkingDFAO h lam T p r hp q₀).start ∈ reachableStatesBFS h lam T p r hp q₀ := by
  rw [← (dekkingDFAO h lam T p r hp q₀).eval_nil]
  exact eval_mem_reachableStatesBFS h lam T p r hp q₀ []

/-- `reachableStatesBFS` is closed under single-digit transitions. -/
theorem step_mem_reachableStatesBFS [Fintype Q] [Fintype V] [DecidableEq Q] [DecidableEq V]
    (h : UniformMorphism k Q) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    (p r : ℕ) (hp : 1 ≤ p) (q₀ : Q) {s : DekkingState Q V p r}
    (hs : s ∈ reachableStatesBFS h lam T p r hp q₀) (d : Fin k) :
    (dekkingDFAO h lam T p r hp q₀).step s d ∈ reachableStatesBFS h lam T p r hp q₀ := by
  rw [← Finset.mem_coe, coe_reachableStatesBFS_eq_reachable] at hs ⊢
  exact (dekkingDFAO h lam T p r hp q₀).step_mem_reachable hs d

/-- Computable finite reachable DFAO constructed by Algorithm 2 (`alg:genauto`). -/
def bfsDFAO [Fintype Q] [Fintype V] [DecidableEq Q] [DecidableEq V]
    (h : UniformMorphism k Q) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    (p r : ℕ) (hp : 1 ≤ p) (q₀ : Q) :
    DFAO (Fin k) {s // s ∈ reachableStatesBFS h lam T p r hp q₀} Γ where
  step s d :=
    ⟨(dekkingDFAO h lam T p r hp q₀).step s.1 d,
      step_mem_reachableStatesBFS h lam T p r hp q₀ s.2 d⟩
  start :=
    ⟨(dekkingDFAO h lam T p r hp q₀).start, start_mem_reachableStatesBFS h lam T p r hp q₀⟩
  output s := dekkingCoding lam T p r hp s.1

/-- Equivalence between `bfsDFAO`'s state space and `dekkingReachableDFAO`'s state space. -/
def bfsStateEquivReachable [Fintype Q] [Fintype V] [DecidableEq Q] [DecidableEq V]
    (h : UniformMorphism k Q) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    (p r : ℕ) (hp : 1 ≤ p) (q₀ : Q) :
    {s // s ∈ reachableStatesBFS h lam T p r hp q₀} ≃
      (dekkingDFAO h lam T p r hp q₀).reachable where
  toFun s :=
    ⟨s.1, (coe_reachableStatesBFS_eq_reachable h lam T p r hp q₀) ▸ Finset.mem_coe.mpr s.2⟩
  invFun s :=
    ⟨s.1, Finset.mem_coe.mp ((coe_reachableStatesBFS_eq_reachable h lam T p r hp q₀).symm ▸ s.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem coe_evalFrom_bfsDFAO [Fintype Q] [Fintype V] [DecidableEq Q] [DecidableEq V]
    (h : UniformMorphism k Q) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    (p r : ℕ) (hp : 1 ≤ p) (q₀ : Q)
    (s : {s // s ∈ reachableStatesBFS h lam T p r hp q₀}) (w : List (Fin k)) :
    ((bfsDFAO h lam T p r hp q₀).evalFrom s w : DekkingState Q V p r) =
      (dekkingDFAO h lam T p r hp q₀).evalFrom s.1 w := by
  induction w generalizing s with
  | nil => simp [DFAO.evalFrom_nil]
  | cons d w ih => rw [DFAO.evalFrom_cons, DFAO.evalFrom_cons, ih]; rfl

/-- `bfsDFAO` computes `T.transduce (lam ∘ h.fixedPoint q₀)` on reversed base-`k` digits. -/
theorem bfsDFAO_output_eval_digits_reverse [NeZero k] (hk : 2 ≤ k)
    [Fintype Q] [Fintype V] [DecidableEq Q] [DecidableEq V]
    {h : UniformMorphism k Q} {q₀ : Q} (hh : h.IsProlongable q₀) (lam : Q → Δ)
    (T : UniformTransducer V Δ Γ) {p r : ℕ} (hp : 1 ≤ p)
    (hper : IsPeriodPreperiod h lam T p r) (n : ℕ) :
    (bfsDFAO h lam T p r hp q₀).output
        ((bfsDFAO h lam T p r hp q₀).eval (((Nat.digits k n).map (Fin.ofNat k)).reverse)) =
      T.transduce (lam ∘ h.fixedPoint q₀) n := by
  have hev :
      ((bfsDFAO h lam T p r hp q₀).eval (((Nat.digits k n).map (Fin.ofNat k)).reverse) :
          DekkingState Q V p r) =
        (dekkingDFAO h lam T p r hp q₀).eval (((Nat.digits k n).map (Fin.ofNat k)).reverse) := by
    rw [DFAO.eval_eq_evalFrom, DFAO.eval_eq_evalFrom]
    exact coe_evalFrom_bfsDFAO h lam T p r hp q₀ _ _
  change dekkingCoding lam T p r hp
    ((bfsDFAO h lam T p r hp q₀).eval (((Nat.digits k n).map (Fin.ofNat k)).reverse) :
      DekkingState Q V p r) = _
  rw [hev, dekkingDFAO_def, UniformMorphism.eval_toDFAO_digits_reverse,
    dekkingCoding_dekkingFixedPoint_eq hk hh lam T hp hper n]

end Implementation

/-! ### Section 4: Worst-case complexity bounds (L431) -/

section Complexity

variable {k : ℕ} {Q V Δ Γ : Type*}

/-- Exact cardinality of the ambient Dekking state space `DekkingState Q V p r`:
`|Q| * |V| ^ ((p + r) * |V|)`. -/
theorem card_dekkingState [Fintype Q] [Fintype V] [DecidableEq V] (p r : ℕ) :
    Fintype.card (DekkingState Q V p r) =
      Fintype.card Q * (Fintype.card V) ^ ((p + r) * Fintype.card V) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul,
    mul_comm (Fintype.card V)]

/-- Cardinality of the reachable state set `Ω` is bounded by `|Q| * |V| ^ ((p + r) * |V|)`. -/
theorem card_reachable_le_dekkingState [Fintype Q] [Fintype V]
    (h : UniformMorphism k Q) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    (p r : ℕ) (hp : 1 ≤ p) (q₀ : Q)
    [Fintype (dekkingDFAO h lam T p r hp q₀).reachable] :
    Fintype.card (dekkingDFAO h lam T p r hp q₀).reachable ≤
      Fintype.card Q * (Fintype.card V) ^ ((p + r) * Fintype.card V) := by
  classical
  have hle := Fintype.card_le_of_injective
    (Subtype.val : (dekkingDFAO h lam T p r hp q₀).reachable → DekkingState Q V p r)
    Subtype.val_injective
  rwa [card_dekkingState] at hle

private theorem pow_sum_mul_le_pow_two_pow (q v p r : ℕ)
    (hp : p ≤ v ^ (q * v)) (hr : r ≤ v ^ (q * v)) :
    v ^ ((p + r) * v) ≤ v ^ (2 * v ^ (q * v + 1)) := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp
  · refine Nat.pow_le_pow_right hv ?_
    calc
      (p + r) * v ≤ (v ^ (q * v) + v ^ (q * v)) * v :=
        Nat.mul_le_mul_right v (Nat.add_le_add hp hr)
      _ = 2 * (v ^ (q * v) * v) := by ring
      _ = 2 * v ^ (q * v + 1) := by rw [← Nat.pow_succ]

/-- Worst-case state-space cardinality bound (L431):
`|Ω| ≤ |Q| * |V| ^ ((p + r) * |V|) ≤ |Q| * |V| ^ (2 * |V| ^ (|Q| * |V| + 1))`. -/
theorem card_reachable_le_worstCase [Fintype Q] [Fintype V]
    (h : UniformMorphism k Q) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    {p r : ℕ} (hp : 1 ≤ p) (q₀ : Q)
    (hp_le : p ≤ (Fintype.card V) ^ (Fintype.card Q * Fintype.card V))
    (hr_le : r ≤ (Fintype.card V) ^ (Fintype.card Q * Fintype.card V))
    [Fintype (dekkingDFAO h lam T p r hp q₀).reachable] :
    Fintype.card (dekkingDFAO h lam T p r hp q₀).reachable ≤
        Fintype.card Q * (Fintype.card V) ^ ((p + r) * Fintype.card V) ∧
      Fintype.card Q * (Fintype.card V) ^ ((p + r) * Fintype.card V) ≤
        Fintype.card Q *
          (Fintype.card V) ^ (2 * (Fintype.card V) ^ (Fintype.card Q * Fintype.card V + 1)) :=
  ⟨card_reachable_le_dekkingState h lam T p r hp q₀, Nat.mul_le_mul_left (Fintype.card Q)
    (pow_sum_mul_le_pow_two_pow (Fintype.card Q) (Fintype.card V) p r hp_le hr_le)⟩

private theorem finset_card_eq_card_set {α : Type*} (s : Finset α) (t : Set α)
    [Fintype t] (h : (s : Set α) = t) : s.card = Fintype.card t :=
  (Fintype.card_coe s).symm.trans (Fintype.card_congr
    ⟨fun x ↦ ⟨x.1, h ▸ Finset.mem_coe.mpr x.2⟩,
      fun x ↦ ⟨x.1, Finset.mem_coe.mp (h.symm ▸ x.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩)

/-- Total number of state-pop and transition inspections executed by `reachableStatesBFS` equals
`(k + 1) * Fintype.card Ω`. -/
theorem bfsVisitAndTransitionCount_eq [Fintype Q] [Fintype V] [DecidableEq Q] [DecidableEq V]
    (h : UniformMorphism k Q) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    (p r : ℕ) (hp : 1 ≤ p) (q₀ : Q)
    [Fintype (dekkingDFAO h lam T p r hp q₀).reachable] :
    let M := dekkingDFAO h lam T p r hp q₀
    bfsVisitAndTransitionCount M.step (Fintype.card (DekkingState Q V p r) + 1) {M.start}
        [M.start] =
      (k + 1) * Fintype.card (dekkingDFAO h lam T p r hp q₀).reachable := by
  let M := dekkingDFAO h lam T p r hp q₀
  have hspec := (dekkingBFS_loop_spec h lam T p r hp q₀).2
  have hzero : ({M.start} : Finset (DekkingState Q V p r)).filter (· ∉ [M.start]) = ∅ := by
    ext x; simp
  have hcard : (reachableStatesBFSLoop M.step (Fintype.card (DekkingState Q V p r) + 1)
      {M.start} [M.start]).card = Fintype.card (dekkingDFAO h lam T p r hp q₀).reachable :=
    finset_card_eq_card_set _ _ (coe_reachableStatesBFS_eq_reachable h lam T p r hp q₀)
  dsimp only at hspec ⊢; rw [hzero, Finset.card_empty, Nat.sub_zero] at hspec
  rw [hspec, hcard, Nat.add_comm 1 k]

/-- Complexity bound for Algorithm 2 (L431):
`(k + 1) * |Ω| ≤ (k + 1) * |Q| * |V| ^ ((p + r) * |V|) ≤ (k + 1) * |Q| * |V| ^ (2 * |V| ^
(|Q| * |V| + 1))`. -/
theorem bfsWork_le_worstCase [Fintype Q] [Fintype V]
    (h : UniformMorphism k Q) (lam : Q → Δ) (T : UniformTransducer V Δ Γ)
    {p r : ℕ} (hp : 1 ≤ p) (q₀ : Q)
    (hp_le : p ≤ (Fintype.card V) ^ (Fintype.card Q * Fintype.card V))
    (hr_le : r ≤ (Fintype.card V) ^ (Fintype.card Q * Fintype.card V))
    [Fintype (dekkingDFAO h lam T p r hp q₀).reachable] :
    (k + 1) * Fintype.card (dekkingDFAO h lam T p r hp q₀).reachable ≤
        (k + 1) * Fintype.card Q * (Fintype.card V) ^ ((p + r) * Fintype.card V) ∧
      (k + 1) * Fintype.card Q * (Fintype.card V) ^ ((p + r) * Fintype.card V) ≤
        (k + 1) * Fintype.card Q *
          (Fintype.card V) ^ (2 * (Fintype.card V) ^ (Fintype.card Q * Fintype.card V + 1)) := by
  obtain ⟨h1, h2⟩ := card_reachable_le_worstCase h lam T hp q₀ hp_le hr_le
  exact ⟨by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (k + 1) h1,
    by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (k + 1) h2⟩

/-- End-to-end algorithmic correctness and worst-case complexity combining Algorithms 1 and 2. -/
theorem alg_findpr_genauto_correct_and_bounded [NeZero k] (hk : 2 ≤ k)
    [Fintype Q] [Fintype V] [DecidableEq Q] [DecidableEq V]
    {h : UniformMorphism k Q} {q₀ : Q} (hh : h.IsProlongable q₀)
    (lam : Q → Δ) (T : UniformTransducer V Δ Γ) :
    let pr := findPeriodPreperiod h lam T
    ∃ (hp : 1 ≤ pr.1),
      (∀ n, (bfsDFAO h lam T pr.1 pr.2 hp q₀).output
          ((bfsDFAO h lam T pr.1 pr.2 hp q₀).eval
            (((Nat.digits k n).map (Fin.ofNat k)).reverse)) =
        T.transduce (lam ∘ h.fixedPoint q₀) n) ∧
      (k + 1) * (reachableStatesBFS h lam T pr.1 pr.2 hp q₀).card ≤
        (k + 1) * Fintype.card Q *
          (Fintype.card V) ^ (2 * (Fintype.card V) ^ (Fintype.card Q * Fintype.card V + 1)) := by
  obtain ⟨hp1, _, _, _, hper⟩ := findPeriodPreperiod_spec h lam T
  obtain ⟨_, _, hp_le, hr_le⟩ := findPeriodPreperiod_bounds h lam T
  set pr := findPeriodPreperiod h lam T
  refine ⟨hp1, fun n ↦ bfsDFAO_output_eval_digits_reverse hk hh lam T hp1 hper n, ?_⟩
  classical
  have hcard : (reachableStatesBFS h lam T pr.1 pr.2 hp1 q₀).card =
      Fintype.card (dekkingDFAO h lam T pr.1 pr.2 hp1 q₀).reachable :=
    finset_card_eq_card_set _ _ (coe_reachableStatesBFS_eq_reachable h lam T pr.1 pr.2 hp1 q₀)
  rw [hcard]
  exact (bfsWork_le_worstCase h lam T hp1 q₀ hp_le hr_le).1.trans
    (bfsWork_le_worstCase h lam T hp1 q₀ hp_le hr_le).2

end Complexity

end Papers.arxiv_2303_15203
