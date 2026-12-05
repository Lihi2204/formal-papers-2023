module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Brinke, Erich Grädel, Lovro
   Mrkonjić, "Ehrenfeucht-Fra\"iss\'e Games in Semiring Semantics", arXiv:2308.04910 (v1),
   https://arxiv.org/abs/2308.04910v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04910.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Ehrenfeucht–Fraïssé, Bijection, and Counting Games in Semiring Semantics

Games `G_m`, `G`, `m`-back-and-forth systems, `BG_m`, and `CG_m^n`, soundness/completeness
predicates, Section 3 counterexamples, and Section 3.1 soundness theorems (`thm-soundIdem`,
`thm-soundBGm`, `thm-soundCGm`) of Brinke, Grädel, and Mrkonjić (`arXiv:2308.04910v1`), proved
under standard Lean axioms (`BrinkeGraedelMrkonjic.tex` L314–385, L633–885).
-/

public section
namespace Papers.arxiv_2308_04910
open FirstOrder
universe u v w w' s s'

section Games
variable {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}

/-! ### Local isomorphism helpers and game definitions (`G_m`, `G`, `BG_m`, `CG_m^n`) -/

theorem Interp.LocalIso.symm {k : ℕ} {πA : Interp L A S} {a : Fin k → A} {πB : Interp L B S}
    {b : Fin k → B} (h : Interp.LocalIso πA a πB b) : Interp.LocalIso πB b πA a :=
  let ⟨heq, hlit⟩ := Interp.localIso_iff.mp h
  Interp.localIso_iff.mpr ⟨fun i j ↦ (heq i j).symm, fun l ↦ (hlit l).symm⟩
theorem Interp.LocalIso.of_snoc {k : ℕ} {πA : Interp L A S} {a : Fin k → A} {x : A}
    {πB : Interp L B S} {b : Fin k → B} {y : B}
    (h : Interp.LocalIso πA (Fin.snoc a x) πB (Fin.snoc b y)) : Interp.LocalIso πA a πB b := by
  obtain ⟨heq, hlit⟩ := Interp.localIso_iff.mp h
  refine Interp.localIso_iff.mpr ⟨fun i j ↦ by simpa using heq i.castSucc j.castSucc, fun l ↦ ?_⟩
  have hl := hlit (l.map Fin.castSucc); rwa [InstLiteral.map_comp, InstLiteral.map_comp,
    show Fin.snoc a x ∘ Fin.castSucc = a from funext fun i ↦ by simp,
    show Fin.snoc b y ∘ Fin.castSucc = b from funext fun i ↦ by simp] at hl

/-- Duplicator winning strategy predicate for the `m`-turn Ehrenfeucht–Fraïssé game `G_m`. -/
def EFWin : ℕ → {k : ℕ} → Interp L A S → (Fin k → A) → Interp L B S → (Fin k → B) → Prop
  | 0, _, πA, a, πB, b => Interp.LocalIso πA a πB b
  | m + 1, _, πA, a, πB, b => Interp.LocalIso πA a πB b ∧
      (∀ x : A, ∃ y : B, EFWin m πA (Fin.snoc a x) πB (Fin.snoc b y)) ∧
      (∀ y : B, ∃ x : A, EFWin m πA (Fin.snoc a x) πB (Fin.snoc b y))
@[simp] theorem efWin_zero {k : ℕ} (πA : Interp L A S) (a : Fin k → A) (πB : Interp L B S)
    (b : Fin k → B) : EFWin 0 πA a πB b ↔ Interp.LocalIso πA a πB b := by rfl
@[simp] theorem efWin_succ (m : ℕ) {k : ℕ} (πA : Interp L A S) (a : Fin k → A)
    (πB : Interp L B S) (b : Fin k → B) : EFWin (m + 1) πA a πB b ↔ Interp.LocalIso πA a πB b ∧
      (∀ x : A, ∃ y : B, EFWin m πA (Fin.snoc a x) πB (Fin.snoc b y)) ∧
      (∀ y : B, ∃ x : A, EFWin m πA (Fin.snoc a x) πB (Fin.snoc b y)) := by rfl
theorem EFWin.localIso {m k : ℕ} {πA : Interp L A S} {a : Fin k → A} {πB : Interp L B S}
    {b : Fin k → B} (h : EFWin m πA a πB b) : Interp.LocalIso πA a πB b := by
  cases m with | zero => exact h | succ _ => exact h.1
theorem efWin_succ_of_nonempty [Nonempty A] (m : ℕ) {k : ℕ} (πA : Interp L A S) (a : Fin k → A)
    (πB : Interp L B S) (b : Fin k → B) : EFWin (m + 1) πA a πB b ↔
      (∀ x : A, ∃ y : B, EFWin m πA (Fin.snoc a x) πB (Fin.snoc b y)) ∧
      (∀ y : B, ∃ x : A, EFWin m πA (Fin.snoc a x) πB (Fin.snoc b y)) :=
  ⟨fun h ↦ h.2, fun ⟨hf, hb⟩ ↦
    let ⟨x₀⟩ := ‹Nonempty A›; let ⟨_, hy₀⟩ := hf x₀; ⟨hy₀.localIso.of_snoc, hf, hb⟩⟩
theorem EFWin.symm {m k : ℕ} {πA : Interp L A S} {a : Fin k → A} {πB : Interp L B S}
    {b : Fin k → B} (h : EFWin m πA a πB b) : EFWin m πB b πA a := by
  induction m generalizing k with
  | zero => exact Interp.LocalIso.symm h
  | succ _ ih => exact ⟨Interp.LocalIso.symm h.1,
      fun y ↦ let ⟨x, hx⟩ := h.2.2 y; ⟨x, ih hx⟩, fun x ↦ let ⟨y, hy⟩ := h.2.1 x; ⟨y, ih hy⟩⟩
private lemma EFWin.of_succ {m k : ℕ} {πA : Interp L A S} {a : Fin k → A} {πB : Interp L B S}
    {b : Fin k → B} (h : EFWin (m + 1) πA a πB b) : EFWin m πA a πB b := by
  induction m generalizing k with
  | zero => exact h.1
  | succ _ ih => exact ⟨h.1, fun x ↦ let ⟨y, hy⟩ := h.2.1 x; ⟨y, ih hy⟩,
      fun y ↦ let ⟨x, hx⟩ := h.2.2 y; ⟨x, ih hx⟩⟩
theorem EFWin.mono {m₁ m₂ k : ℕ} (hle : m₁ ≤ m₂) {πA : Interp L A S} {a : Fin k → A}
    {πB : Interp L B S} {b : Fin k → B} (h : EFWin m₂ πA a πB b) : EFWin m₁ πA a πB b := by
  induction hle with | refl => exact h | step _ ih => exact ih h.of_succ
/-- Duplicator winning strategy predicate for the unrestricted Ehrenfeucht–Fraïssé game `G`. -/
def EFUnrestrictedWin {k : ℕ} (πA : Interp L A S) (a : Fin k → A)
    (πB : Interp L B S) (b : Fin k → B) : Prop := ∀ m : ℕ, EFWin m πA a πB b
@[simp] theorem efUnrestrictedWin_iff {k : ℕ} {πA : Interp L A S} {a : Fin k → A}
    {πB : Interp L B S} {b : Fin k → B} :
    EFUnrestrictedWin πA a πB b ↔ ∀ m : ℕ, EFWin m πA a πB b := by rfl
private lemma efWin_forth_tuple {πA : Interp L A S} {πB : Interp L B S} :
    ∀ (j r : ℕ) (a : Fin j → A),
      EFWin (j + r) πA Fin.elim0 πB Fin.elim0 → ∃ b : Fin j → B, EFWin r πA a πB b
  | 0, _, a, h => ⟨Fin.elim0, Subsingleton.elim Fin.elim0 a ▸ by simpa using h⟩
  | j + 1, r, a, h => by
      obtain ⟨b₀, hb₀⟩ := efWin_forth_tuple j (r + 1) (Fin.init a)
        (by simpa [Nat.add_right_comm, Nat.add_assoc] using h)
      obtain ⟨y, hy⟩ := hb₀.2.1 (a (Fin.last j))
      exact ⟨Fin.snoc b₀ y, by simpa [Fin.snoc_init_self] using hy⟩
theorem EFUnrestrictedWin.isomorphic_of_finite [Finite A] {πA : Interp L A S} {πB : Interp L B S}
    (hwin : EFUnrestrictedWin πA Fin.elim0 πB Fin.elim0) : Interp.Isomorphic πA πB := by
  classical let _ := Fintype.ofFinite A; let k := Fintype.card A
  let eA : Fin k ≃ A := (Fintype.equivFin A).symm
  obtain ⟨b, hb⟩ := efWin_forth_tuple k 1 eA (hwin (k + 1))
  obtain ⟨heq, hlit⟩ := Interp.localIso_iff.mp hb.1
  have hinj : Function.Injective b := fun i j hij ↦ eA.injective ((heq i j).mpr hij)
  have hsurj : Function.Surjective b := fun y ↦ by
    obtain ⟨x, hx⟩ := hb.2.2 y; let i : Fin k := eA.symm x
    have hA : Fin.snoc (α := fun _ ↦ A) eA x i.castSucc =
        Fin.snoc (α := fun _ ↦ A) eA x (Fin.last k) := by simp [i]
    exact ⟨i, by simpa using ((Interp.localIso_iff.mp hx).1 i.castSucc (Fin.last k)).mp hA⟩
  refine Interp.isomorphic_iff.mpr ⟨⟨eA.symm.trans (Equiv.ofBijective b ⟨hinj, hsurj⟩), fun l ↦ ?_⟩⟩
  have hl := hlit (l.map eA.symm)
  rwa [InstLiteral.map_comp, show (eA ∘ eA.symm : A → A) = id from funext eA.apply_symm_apply,
    InstLiteral.map_id, InstLiteral.map_comp] at hl
/-- An `m`-back-and-forth system `(I_j)_{j ≤ m}` between `π_A` and `π_B`. -/
structure BackAndForthSystem (m : ℕ) (πA : Interp L A S) (πB : Interp L B S) where
  /-- Partial-isomorphism relations `I_j ⊆ A^j × B^j` for `j ≤ m`. -/
  rel : ∀ j : ℕ, j ≤ m → Set ((Fin j → A) × (Fin j → B))
  /-- Nonemptiness at stage `0`. -/
  nonempty_zero : (rel 0 (Nat.zero_le m)).Nonempty
  /-- Every pair in `I_j` is a local isomorphism. -/
  localIso : ∀ {j : ℕ} (hj : j ≤ m) {a : Fin j → A} {b : Fin j → B},
    (a, b) ∈ rel j hj → Interp.LocalIso πA a πB b
  /-- Forth extension property from `I_j` to `I_{j + 1}`. -/
  forth : ∀ {j : ℕ} (hj : j + 1 ≤ m) {a : Fin j → A} {b : Fin j → B},
    (a, b) ∈ rel j (Nat.le_of_succ_le hj) →
      ∀ x : A, ∃ y : B, (Fin.snoc a x, Fin.snoc b y) ∈ rel (j + 1) hj
  /-- Back extension property from `I_j` to `I_{j + 1}`. -/
  back : ∀ {j : ℕ} (hj : j + 1 ≤ m) {a : Fin j → A} {b : Fin j → B},
    (a, b) ∈ rel j (Nat.le_of_succ_le hj) →
      ∀ y : B, ∃ x : A, (Fin.snoc a x, Fin.snoc b y) ∈ rel (j + 1) hj
private lemma BackAndForthSystem.efWin_of_mem {m : ℕ} {πA : Interp L A S} {πB : Interp L B S}
    (sys : BackAndForthSystem m πA πB) : ∀ (k j : ℕ) (hjk : j + k ≤ m) {a : Fin j → A}
      {b : Fin j → B}, (a, b) ∈ sys.rel j (Nat.le_of_add_right_le hjk) → EFWin k πA a πB b
  | 0, j, hjk, _, _, hab => sys.localIso (Nat.le_of_add_right_le hjk) hab
  | k + 1, j, hjk, _, _, hab => ⟨sys.localIso (Nat.le_of_add_right_le hjk) hab,
      fun x ↦ let ⟨y, hy⟩ := sys.forth (by omega) hab x
        ⟨y, sys.efWin_of_mem k (j + 1) (by omega) hy⟩,
      fun y ↦ let ⟨x, hx⟩ := sys.back (by omega) hab y
        ⟨x, sys.efWin_of_mem k (j + 1) (by omega) hx⟩⟩
theorem efWin_elim0_iff_nonempty_backAndForthSystem (m : ℕ) (πA : Interp L A S)
    (πB : Interp L B S) :
    EFWin m πA Fin.elim0 πB Fin.elim0 ↔ Nonempty (BackAndForthSystem m πA πB) := by
  refine ⟨fun hwin ↦ ⟨{ rel := fun j _ ↦ {p | EFWin (m - j) πA p.1 πB p.2}
                        nonempty_zero := ⟨(Fin.elim0, Fin.elim0), by simpa using hwin⟩
                        localIso := fun {_} _ {_} {_} hp ↦ EFWin.localIso hp
                        forth := fun {j} hj {_} {_} hp x ↦
                          ((show m - j = (m - (j + 1)) + 1 by omega) ▸ hp).2.1 x
                        back := fun {j} hj {_} {_} hp y ↦
                          ((show m - j = (m - (j + 1)) + 1 by omega) ▸ hp).2.2 y }⟩, fun ⟨s⟩ ↦ ?_⟩
  obtain ⟨⟨a₀, b₀⟩, h₀⟩ := s.nonempty_zero
  rw [Subsingleton.elim Fin.elim0 a₀, Subsingleton.elim Fin.elim0 b₀]
  exact s.efWin_of_mem m 0 (by omega) h₀
/-- Duplicator winning strategy predicate for the `m`-turn bijection game `BG_m`. -/
def BGWin : ℕ → {k : ℕ} → Interp L A S → (Fin k → A) → Interp L B S → (Fin k → B) → Prop
  | 0, _, πA, a, πB, b => Interp.LocalIso πA a πB b
  | m + 1, _, πA, a, πB, b => Interp.LocalIso πA a πB b ∧
      ∃ h : A ≃ B, ∀ x : A, BGWin m πA (Fin.snoc a x) πB (Fin.snoc b (h x))
@[simp] theorem bgWin_zero {k : ℕ} (πA : Interp L A S) (a : Fin k → A) (πB : Interp L B S)
    (b : Fin k → B) : BGWin 0 πA a πB b ↔ Interp.LocalIso πA a πB b := by rfl
@[simp] theorem bgWin_succ (m : ℕ) {k : ℕ} (πA : Interp L A S) (a : Fin k → A)
    (πB : Interp L B S) (b : Fin k → B) : BGWin (m + 1) πA a πB b ↔ Interp.LocalIso πA a πB b ∧
      ∃ h : A ≃ B, ∀ x : A, BGWin m πA (Fin.snoc a x) πB (Fin.snoc b (h x)) := by rfl
theorem BGWin.localIso {m k : ℕ} {πA : Interp L A S} {a : Fin k → A} {πB : Interp L B S}
    {b : Fin k → B} (h : BGWin m πA a πB b) : Interp.LocalIso πA a πB b := by
  cases m with | zero => exact h | succ _ => exact h.1
theorem BGWin.symm {m k : ℕ} {πA : Interp L A S} {a : Fin k → A} {πB : Interp L B S}
    {b : Fin k → B} (h : BGWin m πA a πB b) : BGWin m πB b πA a := by
  induction m generalizing k with
  | zero => exact Interp.LocalIso.symm h
  | succ _ ih => obtain ⟨hloc, e, he⟩ := h
                 exact ⟨hloc.symm, e.symm, fun y ↦ by simpa using ih (he (e.symm y))⟩
/-- Duplicator winning strategy predicate for the `m`-turn `n`-counting game `CG_m^n`. -/
def CGWin (n : ℕ) : ℕ → {k : ℕ} → Interp L A S → (Fin k → A) → Interp L B S → (Fin k → B) → Prop
  | 0, _, πA, a, πB, b => Interp.LocalIso πA a πB b
  | m + 1, _, πA, a, πB, b => Interp.LocalIso πA a πB b ∧
      (∀ X : Set A, ENat.card X ≤ n → ∃ Y : Set B, Nonempty (X ≃ Y) ∧
        ∀ y ∈ Y, ∃ x ∈ X, CGWin n m πA (Fin.snoc a x) πB (Fin.snoc b y)) ∧
      (∀ Y : Set B, ENat.card Y ≤ n → ∃ X : Set A, Nonempty (X ≃ Y) ∧
        ∀ x ∈ X, ∃ y ∈ Y, CGWin n m πA (Fin.snoc a x) πB (Fin.snoc b y))
@[simp] theorem cgWin_zero (n : ℕ) {k : ℕ} (πA : Interp L A S) (a : Fin k → A)
    (πB : Interp L B S) (b : Fin k → B) : CGWin n 0 πA a πB b ↔ Interp.LocalIso πA a πB b := by rfl
@[simp] theorem cgWin_succ (n m : ℕ) {k : ℕ} (πA : Interp L A S) (a : Fin k → A)
    (πB : Interp L B S) (b : Fin k → B) : CGWin n (m + 1) πA a πB b ↔ Interp.LocalIso πA a πB b ∧
      (∀ X : Set A, ENat.card X ≤ n → ∃ Y : Set B, Nonempty (X ≃ Y) ∧
        ∀ y ∈ Y, ∃ x ∈ X, CGWin n m πA (Fin.snoc a x) πB (Fin.snoc b y)) ∧
      (∀ Y : Set B, ENat.card Y ≤ n → ∃ X : Set A, Nonempty (X ≃ Y) ∧
        ∀ x ∈ X, ∃ y ∈ Y, CGWin n m πA (Fin.snoc a x) πB (Fin.snoc b y)) := by rfl
theorem CGWin.localIso {n m k : ℕ} {πA : Interp L A S} {a : Fin k → A} {πB : Interp L B S}
    {b : Fin k → B} (h : CGWin n m πA a πB b) : Interp.LocalIso πA a πB b := by
  cases m with | zero => exact h | succ _ => exact h.1
theorem CGWin.symm {n m k : ℕ} {πA : Interp L A S} {a : Fin k → A} {πB : Interp L B S}
    {b : Fin k → B} (h : CGWin n m πA a πB b) : CGWin n m πB b πA a := by
  induction m generalizing k with
  | zero => exact Interp.LocalIso.symm h
  | succ _ ih => exact ⟨Interp.LocalIso.symm h.1,
      fun Y hY ↦ let ⟨X, ⟨e⟩, hXY⟩ := h.2.2 Y hY
        ⟨X, ⟨e.symm⟩, fun x hx ↦ let ⟨y, hy, hw⟩ := hXY x hx; ⟨y, hy, ih hw⟩⟩,
      fun X hX ↦ let ⟨Y, ⟨e⟩, hYX⟩ := h.2.1 X hX
        ⟨Y, ⟨e.symm⟩, fun y hy ↦ let ⟨x, hx, hw⟩ := hYX y hy; ⟨x, hx, ih hw⟩⟩⟩
theorem BGWin.cgWin {m k : ℕ} (n : ℕ) {πA : Interp L A S} {a : Fin k → A}
    {πB : Interp L B S} {b : Fin k → B} (h : BGWin m πA a πB b) : CGWin n m πA a πB b := by
  induction m generalizing k with
  | zero => exact h
  | succ _ ih =>
    obtain ⟨hloc, e, he⟩ := h
    refine ⟨hloc, fun X _ ↦ ⟨e '' X, ⟨Equiv.Set.image e X e.injective⟩, ?_⟩,
      fun Y _ ↦ ⟨e.symm '' Y, ⟨(Equiv.Set.image e.symm Y e.symm.injective).symm⟩, ?_⟩⟩
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, ih (he x)⟩
    · rintro _ ⟨y, hy, rfl⟩; exact ⟨y, hy, by simpa using ih (he (e.symm y))⟩
theorem CGWin.of_le_left {n₁ n₂ m k : ℕ} (hn : n₁ ≤ n₂) {πA : Interp L A S} {a : Fin k → A}
    {πB : Interp L B S} {b : Fin k → B} (h : CGWin n₂ m πA a πB b) : CGWin n₁ m πA a πB b := by
  induction m generalizing k with
  | zero => exact h
  | succ _ ih =>
    have hn' : (n₁ : ℕ∞) ≤ (n₂ : ℕ∞) := Nat.cast_le.mpr hn
    exact ⟨h.1, fun X hX ↦ let ⟨Y, he, hYX⟩ := h.2.1 X (hX.trans hn')
      ⟨Y, he, fun y hy ↦ let ⟨x, hx, hw⟩ := hYX y hy; ⟨x, hx, ih hw⟩⟩,
      fun Y hY ↦ let ⟨X, he, hXY⟩ := h.2.2 Y (hY.trans hn')
      ⟨X, he, fun x hx ↦ let ⟨y, hy, hw⟩ := hXY x hx; ⟨y, hy, ih hw⟩⟩⟩
private lemma cgOne_forth_iff {α : Type w} {β : Type w'} (R : α → β → Prop) :
    (∀ X : Set α, ENat.card X ≤ 1 →
      ∃ Y : Set β, Nonempty (X ≃ Y) ∧ ∀ y ∈ Y, ∃ x ∈ X, R x y) ↔ ∀ x : α, ∃ y : β, R x y := by
  refine ⟨fun h x ↦ ?_, fun h X hX ↦ ?_⟩
  · obtain ⟨Y, ⟨e⟩, hY⟩ := h {x} (by simp); obtain ⟨x', hx', hr⟩ := hY (e ⟨x, rfl⟩).1 (e ⟨x, rfl⟩).2
    exact ⟨(e ⟨x, rfl⟩).1, Set.mem_singleton_iff.mp hx' ▸ hr⟩
  · rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨∅, ⟨Equiv.equivOfIsEmpty _ _⟩, fun _ hy ↦ False.elim hy⟩
    · have hsub : Subsingleton X := (ENat.card_le_one_iff_subsingleton X).mp hX
      obtain ⟨y₀, hy₀⟩ := h x₀
      exact ⟨{y₀}, ⟨⟨fun _ ↦ ⟨y₀, rfl⟩, fun _ ↦ ⟨x₀, hx₀⟩, fun _ ↦ hsub.elim _ _,
        fun ⟨_, hy⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hy).symm⟩⟩,
        fun _ hy ↦ ⟨x₀, hx₀, Set.mem_singleton_iff.mp hy ▸ hy₀⟩⟩
theorem cgWin_one_iff_efWin {m k : ℕ} {πA : Interp L A S} {a : Fin k → A}
    {πB : Interp L B S} {b : Fin k → B} : CGWin 1 m πA a πB b ↔ EFWin m πA a πB b := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    simp only [cgWin_succ, efWin_succ, ih]
    refine and_congr_right fun _ ↦ and_congr (cgOne_forth_iff _) (Iff.trans ?_
      (cgOne_forth_iff fun y x ↦ EFWin m πA (Fin.snoc a x) πB (Fin.snoc b y)))
    exact forall₂_congr fun _ _ ↦ exists_congr fun _ ↦
      and_congr ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩ Iff.rfl
theorem CGWin.efWin {n m k : ℕ} (hn : 1 ≤ n) {πA : Interp L A S} {a : Fin k → A}
    {πB : Interp L B S} {b : Fin k → B} (h : CGWin n m πA a πB b) : EFWin m πA a πB b :=
  cgWin_one_iff_efWin.mp (h.of_le_left hn)
theorem BGWin.efWin {m k : ℕ} {πA : Interp L A S} {a : Fin k → A}
    {πB : Interp L B S} {b : Fin k → B} (h : BGWin m πA a πB b) : EFWin m πA a πB b :=
  cgWin_one_iff_efWin.mp (h.cgWin 1)
private lemma rankEquivFin_apply [Fintype A] [Fintype B] [CommSemiring S] {m n : ℕ}
    {πA : Interp L A S} {a : Fin n → A} {πB : Interp L B S} {b : Fin n → B}
    (h : Interp.RankEquivFin m πA a πB b) (φ : NNFFormula L n) (hqr : φ.qr ≤ m) :
    πA.evalFin φ a = πB.evalFin φ b := (Interp.rankEquivFin_def m πA a πB b ▸ h) φ hqr
private lemma rankEquiv_apply [InfinitarySemiring S] {m n : ℕ} {πA : Interp L A S} {a : Fin n → A}
    {πB : Interp L B S} {b : Fin n → B} (h : Interp.RankEquiv m πA a πB b)
    (φ : NNFFormula L n) (hqr : φ.qr ≤ m) :
    πA.eval φ a = πB.eval φ b := (Interp.rankEquiv_def m πA a πB b ▸ h) φ hqr

/-! ### Tuple-level soundness of `BG_m`, `CG_m^n`, and `G_m` -/

private lemma rankEquivFin_of_step [Fintype A] [Fintype B] [CommSemiring S]
    {πA : Interp L A S} {πB : Interp L B S} (R : ℕ → ∀ {k : ℕ}, (Fin k → A) → (Fin k → B) → Prop)
    (h0 : ∀ {m k : ℕ} {a : Fin k → A} {b : Fin k → B}, R m a b → Interp.LocalIso πA a πB b)
    (h1 : ∀ {m k : ℕ} {a : Fin k → A} {b : Fin k → B} (f : A → S) (g : B → S), R (m + 1) a b →
      (∀ {x y}, R m (Fin.snoc a x) (Fin.snoc b y) → f x = g y) →
      (∑ x, f x = ∑ y, g y) ∧ (∏ x, f x = ∏ y, g y))
    {m k : ℕ} {a : Fin k → A} {b : Fin k → B} (hr : R m a b) : Interp.RankEquivFin m πA a πB b := by
  rw [Interp.rankEquivFin_def]; intro φ hqr; induction φ generalizing m with
  | verum | falsum => simp
  | eq i j | ne i j => classical simp [(Interp.localIso_iff.mp (h0 hr)).1 i j]
  | lit l => simpa using (Interp.localIso_iff.mp (h0 hr)).2 l
  | disj φ ψ ihφ ihψ | conj φ ψ ihφ ihψ => simp at hqr; simp [ihφ hr hqr.1, ihψ hr hqr.2]
  | ex ψ ih => cases m with | zero => simp at hqr | succ _ =>
    simpa using (h1 _ _ hr fun hw ↦ ih hw (by simpa using hqr)).1
  | all ψ ih => cases m with | zero => simp at hqr | succ _ =>
    simpa using (h1 _ _ hr fun hw ↦ ih hw (by simpa using hqr)).2
private lemma rankEquiv_of_step [InfinitarySemiring S] {πA : Interp L A S} {πB : Interp L B S}
    (R : ℕ → ∀ {k : ℕ}, (Fin k → A) → (Fin k → B) → Prop)
    (h0 : ∀ {m k : ℕ} {a : Fin k → A} {b : Fin k → B}, R m a b → Interp.LocalIso πA a πB b)
    (h1 : ∀ {m k : ℕ} {a : Fin k → A} {b : Fin k → B} (f : A → S) (g : B → S), R (m + 1) a b →
      (∀ {x y}, R m (Fin.snoc a x) (Fin.snoc b y) → f x = g y) →
      isum f = isum g ∧ iprod f = iprod g)
    {m k : ℕ} {a : Fin k → A} {b : Fin k → B} (hr : R m a b) : Interp.RankEquiv m πA a πB b := by
  rw [Interp.rankEquiv_def]; intro φ hqr; induction φ generalizing m with
  | verum | falsum => simp
  | eq i j | ne i j => classical simp [(Interp.localIso_iff.mp (h0 hr)).1 i j]
  | lit l => simpa using (Interp.localIso_iff.mp (h0 hr)).2 l
  | disj φ ψ ihφ ihψ | conj φ ψ ihφ ihψ => simp at hqr; simp [ihφ hr hqr.1, ihψ hr hqr.2]
  | ex ψ ih => cases m with | zero => simp at hqr | succ _ =>
    simpa using (h1 _ _ hr fun hw ↦ ih hw (by simpa using hqr)).1
  | all ψ ih => cases m with | zero => simp at hqr | succ _ =>
    simpa using (h1 _ _ hr fun hw ↦ ih hw (by simpa using hqr)).2
theorem BGWin.rankEquivFin [Fintype A] [Fintype B] [CommSemiring S] {m k : ℕ}
    {πA : Interp L A S} {a : Fin k → A} {πB : Interp L B S} {b : Fin k → B}
    (hwin : BGWin m πA a πB b) : Interp.RankEquivFin m πA a πB b :=
  rankEquivFin_of_step (fun m _ a b ↦ BGWin m πA a πB b) (fun h ↦ h.localIso)
    (fun _ _ ⟨_, e, he⟩ ih ↦ ⟨by
        rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun x _ ↦ ih (he x),
      by rw [← Equiv.prod_comp e]; exact Finset.prod_congr rfl fun x _ ↦ ih (he x)⟩) hwin
theorem BGWin.rankEquiv [InfinitarySemiring S] {m k : ℕ} {πA : Interp L A S} {a : Fin k → A}
    {πB : Interp L B S} {b : Fin k → B} (hwin : BGWin m πA a πB b) :
    Interp.RankEquiv m πA a πB b :=
  rankEquiv_of_step (fun m _ a b ↦ BGWin m πA a πB b) (fun h ↦ h.localIso)
    (fun _ _ ⟨_, e, he⟩ ih ↦ ⟨by rw [← isum_comp_equiv e]; congr 1; ext x; exact ih (he x),
      by rw [← iprod_comp_equiv e]; congr 1; ext x; exact ih (he x)⟩) hwin
private noncomputable def finEmbeddingOfCardLE {α : Type w} {c : ℕ}
    (hc : (c : ℕ∞) ≤ ENat.card α) : Fin c ↪ α := by classical
  by_cases hfin : Finite α
  · let _ := Fintype.ofFinite α
    exact (Fin.castLEOrderEmb (by simpa [ENat.card_eq_coe_fintype_card] using hc)).toEmbedding.trans
      (Fintype.equivFin α).symm.toEmbedding
  · have _ : Infinite α := not_finite_iff_infinite.mp hfin
    exact Fin.valEmbedding.trans (Infinite.natEmbedding α)
private lemma min_fiberMult_le_of_forth {n : ℕ} {f : A → S} {g : B → S}
    (hforth : ∀ X : Set A, ENat.card X ≤ n →
      ∃ Y : Set B, Nonempty (X ≃ Y) ∧ ∀ y ∈ Y, ∃ x ∈ X, f x = g y) (v : S) :
    min (fiberMult f v) (n : ℕ∞) ≤ min (fiberMult g v) (n : ℕ∞) := by
  cases hm : min (fiberMult f v) (n : ℕ∞) with
  | top => exact absurd (hm ▸ min_le_right _ _) (not_le_of_gt (ENat.natCast_lt_top n))
  | coe c =>
    have hcn : (c : ℕ∞) ≤ (n : ℕ∞) := hm ▸ min_le_right _ _
    have hcf : (c : ℕ∞) ≤ ENat.card {x : A // f x = v} :=
      fiberMult_def f v ▸ (hm ▸ min_le_left _ _)
    let emb := (finEmbeddingOfCardLE hcf).trans (Function.Embedding.subtype fun x : A ↦ f x = v)
    have hcardX : ENat.card (Set.range emb) = (c : ℕ∞) := by
      simpa using (ENat.card_congr (Equiv.ofInjective emb emb.injective)).symm
    obtain ⟨Y, ⟨eXY⟩, hY⟩ := hforth (Set.range emb) (hcardX ▸ hcn)
    let toFibB : Y → {y : B // g y = v} := fun ⟨y, hy⟩ ↦
      ⟨y, let ⟨_, ⟨i, rfl⟩, hxy⟩ := hY y hy; hxy.symm.trans (finEmbeddingOfCardLE hcf i).2⟩
    exact le_min (by rw [fiberMult_def, ← (ENat.card_congr eXY.symm).trans hcardX]
                     exact ENat.card_le_card_of_injective (f := toFibB) fun _ _ h ↦
                       Subtype.ext (congrArg (fun z : {y : B // g y = v} ↦ z.1) h)) hcn
private lemma min_fiberMult_of_cgWin_succ {n m k : ℕ} {πA : Interp L A S} {a : Fin k → A}
    {πB : Interp L B S} {b : Fin k → B} {f : A → S} {g : B → S} (hwin : CGWin n (m + 1) πA a πB b)
    (ih : ∀ {x y}, CGWin n m πA (Fin.snoc a x) πB (Fin.snoc b y) → f x = g y) (v : S) :
    min (fiberMult f v) (n : ℕ∞) = min (fiberMult g v) (n : ℕ∞) :=
  le_antisymm
    (min_fiberMult_le_of_forth (fun X hX ↦ let ⟨Y, he, hY⟩ := hwin.2.1 X hX
      ⟨Y, he, fun y hy ↦ let ⟨x, hx, hw⟩ := hY y hy; ⟨x, hx, ih hw⟩⟩) v)
    (min_fiberMult_le_of_forth (fun Y hY ↦ let ⟨X, ⟨e⟩, hX⟩ := hwin.2.2 Y hY
      ⟨X, ⟨e.symm⟩, fun x hx ↦ let ⟨y, hy, hw⟩ := hX x hx; ⟨y, hy, (ih hw).symm⟩⟩) v)
private lemma fiberMult_eq_card_filter [Fintype A] [DecidableEq S] (f : A → S) (v : S) :
    fiberMult f v = ((Finset.univ.filter fun x : A ↦ f x = v).card : ℕ∞) := by
  have e : {x : A // f x = v} ≃ {x : A // x ∈ Finset.univ.filter fun x ↦ f x = v} :=
    ⟨fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [fiberMult_def, ENat.card_congr e, ENat.card_eq_coe_fintype_card, Fintype.card_coe]
private lemma fin_sum_prod_eq_of_min_fiberMult_eq [Fintype A] [Fintype B] [CommSemiring S] {n : ℕ}
    (hn : IsFinNIdempotent S n) (f : A → S) (g : B → S)
    (hmin : ∀ v : S, min (fiberMult f v) (n : ℕ∞) = min (fiberMult g v) (n : ℕ∞)) :
    (∑ x : A, f x = ∑ y : B, g y) ∧ (∏ x : A, f x = ∏ y : B, g y) := by classical
  let V : Finset S := Finset.univ.image f ∪ Finset.univ.image g
  have hrel (v : S) : let cA := (Finset.univ.filter fun x : A ↦ f x = v).card
      let cB := (Finset.univ.filter fun y : B ↦ g y = v).card
      cA • v = cB • v ∧ v ^ cA = v ^ cB := by
    intro cA cB; have hm' := hmin v; rw [fiberMult_eq_card_filter, fiberMult_eq_card_filter] at hm'
    by_cases hcA : n ≤ cA
    · have h1 : ((n : ℕ) : ℕ∞) = min (cB : ℕ∞) (n : ℕ∞) :=
        (min_eq_right (Nat.cast_le.mpr hcA)).symm.trans hm'
      exact (isFinNIdempotent_iff.mp hn) v hcA (Nat.cast_le.mp (h1 ▸ min_le_left _ _))
    · have hcB' : min (cB : ℕ∞) (n : ℕ∞) = cA :=
        hm'.symm.trans (min_eq_left (Nat.cast_le.mpr (by omega)))
      rcases le_total (cB : ℕ∞) n with hle | hge
      · rw [min_eq_left hle] at hcB'; rw [Nat.cast_inj.mp hcB'.symm]; exact ⟨rfl, rfl⟩
      · rw [min_eq_right hge] at hcB'; exact absurd (Nat.cast_inj.mp hcB') (by omega)
  have hmA : ∀ x ∈ (Finset.univ : Finset A), f x ∈ V := fun x _ ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ x))
  have hmB : ∀ y ∈ (Finset.univ : Finset B), g y ∈ V := fun y _ ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem g (Finset.mem_univ y))
  refine ⟨by rw [← Finset.sum_fiberwise_of_maps_to hmA, ← Finset.sum_fiberwise_of_maps_to hmB]
             exact Finset.sum_congr rfl fun v _ ↦ by
               rw [Finset.sum_congr rfl fun _ hx ↦ (Finset.mem_filter.mp hx).2, Finset.sum_const,
                 Finset.sum_congr rfl fun _ hy ↦ (Finset.mem_filter.mp hy).2, Finset.sum_const]
               exact (hrel v).1,
    by rw [← Finset.prod_fiberwise_of_maps_to hmA, ← Finset.prod_fiberwise_of_maps_to hmB]
       exact Finset.prod_congr rfl fun v _ ↦ by
         rw [Finset.prod_congr rfl fun _ hx ↦ (Finset.mem_filter.mp hx).2, Finset.prod_const,
           Finset.prod_congr rfl fun _ hy ↦ (Finset.mem_filter.mp hy).2, Finset.prod_const]
         exact (hrel v).2⟩
theorem CGWin.rankEquivFin [Fintype A] [Fintype B] [CommSemiring S] {n m k : ℕ}
    (hn : IsFinNIdempotent S n) {πA : Interp L A S} {a : Fin k → A} {πB : Interp L B S}
    {b : Fin k → B} (hwin : CGWin n m πA a πB b) : Interp.RankEquivFin m πA a πB b :=
  rankEquivFin_of_step (fun m _ a b ↦ CGWin n m πA a πB b) (fun h ↦ h.localIso)
    (fun f g hw ih ↦ fin_sum_prod_eq_of_min_fiberMult_eq hn f g (min_fiberMult_of_cgWin_succ hw ih))
    hwin
theorem CGWin.rankEquiv [InfinitarySemiring S] {n m k : ℕ} (hn : IsInfNIdempotent S n)
    {πA : Interp L A S} {a : Fin k → A} {πB : Interp L B S} {b : Fin k → B}
    (hwin : CGWin n m πA a πB b) : Interp.RankEquiv m πA a πB b :=
  rankEquiv_of_step (fun m _ a b ↦ CGWin n m πA a πB b) (fun h ↦ h.localIso)
    (fun f g hw ih ↦ ⟨hn.isum_eq_of_min_fiberMult_eq f g (min_fiberMult_of_cgWin_succ hw ih),
      hn.iprod_eq_of_min_fiberMult_eq f g (min_fiberMult_of_cgWin_succ hw ih)⟩) hwin
theorem EFWin.rankEquivFin [Fintype A] [Fintype B] [CommSemiring S] (hidem : IsFullyIdempotent S)
    {m k : ℕ} {πA : Interp L A S} {a : Fin k → A} {πB : Interp L B S} {b : Fin k → B}
    (hwin : EFWin m πA a πB b) : Interp.RankEquivFin m πA a πB b :=
  (cgWin_one_iff_efWin.mpr hwin).rankEquivFin (isFinNIdempotent_one_iff_isFullyIdempotent.mpr hidem)
theorem EFWin.rankEquiv [InfinitarySemiring S] (hidem : IsInfNIdempotent S 1) {m k : ℕ}
    {πA : Interp L A S} {a : Fin k → A} {πB : Interp L B S} {b : Fin k → B}
    (hwin : EFWin m πA a πB b) : Interp.RankEquiv m πA a πB b :=
  (cgWin_one_iff_efWin.mpr hwin).rankEquiv hidem
end Games

/-! ### Game soundness and completeness predicates (Section 1) -/

/-- Universal implication across finite nonempty model-defining `S`-interpretations. -/
abbrev FinInterpImplies (S : Type s) [Zero S]
    (P Q : ∀ {L : Language.{0, 0}} {A B : Type s} [Fintype A] [Fintype B],
      Interp L A S → Interp L B S → Prop) : Prop :=
  ∀ ⦃L : Language.{0, 0}⦄ [L.IsRelational] [Finite (Σ k, L.Relations k)]
    ⦃A B : Type s⦄ [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (πA : Interp L A S) (πB : Interp L B S),
    πA.IsModelDefining → πB.IsModelDefining → P πA πB → Q πA πB
/-- Universal implication across arbitrary nonempty model-defining `S`-interpretations. -/
abbrev InfInterpImplies (S : Type s) [Zero S]
    (P Q : ∀ {L : Language.{0, 0}} {A B : Type s}, Interp L A S → Interp L B S → Prop) : Prop :=
  ∀ ⦃L : Language.{0, 0}⦄ [L.IsRelational] [Finite (Σ k, L.Relations k)]
    ⦃A B : Type s⦄ [Nonempty A] [Nonempty B] (πA : Interp L A S) (πB : Interp L B S),
    πA.IsModelDefining → πB.IsModelDefining → P πA πB → Q πA πB
/-- Finitary soundness of `G_m` for `≡_m` on `S`. -/
abbrev GmSoundFin (S : Type s) [CommSemiring S] (m : ℕ) : Prop := FinInterpImplies S
  (EFWin m · Fin.elim0 · Fin.elim0) (Interp.RankEquivFin m · Fin.elim0 · Fin.elim0)
/-- Finitary completeness of `G_m` for `≡_m` on `S`. -/
abbrev GmCompleteFin (S : Type s) [CommSemiring S] (m : ℕ) : Prop := FinInterpImplies S
  (Interp.RankEquivFin m · Fin.elim0 · Fin.elim0) (EFWin m · Fin.elim0 · Fin.elim0)
/-- Finitary soundness of `G` for `≡` on `S`. -/
abbrev GSoundFin (S : Type s) [CommSemiring S] : Prop := FinInterpImplies S
  (EFUnrestrictedWin · Fin.elim0 · Fin.elim0) (Interp.ElemEquivFin · Fin.elim0 · Fin.elim0)
/-- Finitary completeness of `G` for `≡` on `S`. -/
abbrev GCompleteFin (S : Type s) [CommSemiring S] : Prop := FinInterpImplies S
  (Interp.ElemEquivFin · Fin.elim0 · Fin.elim0) (EFUnrestrictedWin · Fin.elim0 · Fin.elim0)
/-- Finitary soundness of `BG_m` for `≡_m` on `S`. -/
abbrev BGmSoundFin (S : Type s) [CommSemiring S] (m : ℕ) : Prop := FinInterpImplies S
  (BGWin m · Fin.elim0 · Fin.elim0) (Interp.RankEquivFin m · Fin.elim0 · Fin.elim0)
/-- Finitary completeness of `BG_m` for `≡_m` on `S`. -/
abbrev BGmCompleteFin (S : Type s) [CommSemiring S] (m : ℕ) : Prop := FinInterpImplies S
  (Interp.RankEquivFin m · Fin.elim0 · Fin.elim0) (BGWin m · Fin.elim0 · Fin.elim0)
/-- Finitary soundness of `CG_m^n` for `≡_m` on `S`. -/
abbrev CGmSoundFin (S : Type s) [CommSemiring S] (n m : ℕ) : Prop := FinInterpImplies S
  (CGWin n m · Fin.elim0 · Fin.elim0) (Interp.RankEquivFin m · Fin.elim0 · Fin.elim0)
/-- Finitary completeness of `CG_m^n` for `≡_m` on `S`. -/
abbrev CGmCompleteFin (S : Type s) [CommSemiring S] (n m : ℕ) : Prop := FinInterpImplies S
  (Interp.RankEquivFin m · Fin.elim0 · Fin.elim0) (CGWin n m · Fin.elim0 · Fin.elim0)
/-- Infinitary soundness of `G_m` for `≡_m` on `S`. -/
abbrev GmSound (S : Type s) [InfinitarySemiring S] (m : ℕ) : Prop := InfInterpImplies S
  (EFWin m · Fin.elim0 · Fin.elim0) (Interp.RankEquiv m · Fin.elim0 · Fin.elim0)
/-- Infinitary completeness of `G_m` for `≡_m` on `S`. -/
abbrev GmComplete (S : Type s) [InfinitarySemiring S] (m : ℕ) : Prop := InfInterpImplies S
  (Interp.RankEquiv m · Fin.elim0 · Fin.elim0) (EFWin m · Fin.elim0 · Fin.elim0)
/-- Infinitary soundness of `G` for `≡` on `S`. -/
abbrev GSound (S : Type s) [InfinitarySemiring S] : Prop := InfInterpImplies S
  (EFUnrestrictedWin · Fin.elim0 · Fin.elim0) (Interp.ElemEquiv · Fin.elim0 · Fin.elim0)
/-- Infinitary completeness of `G` for `≡` on `S`. -/
abbrev GComplete (S : Type s) [InfinitarySemiring S] : Prop := InfInterpImplies S
  (Interp.ElemEquiv · Fin.elim0 · Fin.elim0) (EFUnrestrictedWin · Fin.elim0 · Fin.elim0)
/-- Infinitary soundness of `BG_m` for `≡_m` on `S`. -/
abbrev BGmSound (S : Type s) [InfinitarySemiring S] (m : ℕ) : Prop := InfInterpImplies S
  (BGWin m · Fin.elim0 · Fin.elim0) (Interp.RankEquiv m · Fin.elim0 · Fin.elim0)
/-- Infinitary completeness of `BG_m` for `≡_m` on `S`. -/
abbrev BGmComplete (S : Type s) [InfinitarySemiring S] (m : ℕ) : Prop := InfInterpImplies S
  (Interp.RankEquiv m · Fin.elim0 · Fin.elim0) (BGWin m · Fin.elim0 · Fin.elim0)
/-- Infinitary soundness of `CG_m^n` for `≡_m` on `S`. -/
abbrev CGmSound (S : Type s) [InfinitarySemiring S] (n m : ℕ) : Prop := InfInterpImplies S
  (CGWin n m · Fin.elim0 · Fin.elim0) (Interp.RankEquiv m · Fin.elim0 · Fin.elim0)
/-- Infinitary completeness of `CG_m^n` for `≡_m` on `S`. -/
abbrev CGmComplete (S : Type s) [InfinitarySemiring S] (n m : ℕ) : Prop := InfInterpImplies S
  (Interp.RankEquiv m · Fin.elim0 · Fin.elim0) (CGWin n m · Fin.elim0 · Fin.elim0)
theorem gSound_of_forall_gmSound {S : Type s} [InfinitarySemiring S]
    (h : ∀ m : ℕ, GmSound S m) : GSound S := fun _ _ _ _ _ _ _ πA πB hA hB hw ↦
  Interp.elemEquiv_iff_forall_rankEquiv.mpr fun m ↦ h m πA πB hA hB (hw m)
theorem gSoundFin_of_forall_gmSoundFin {S : Type s} [CommSemiring S]
    (h : ∀ m : ℕ, GmSoundFin S m) : GSoundFin S := by
  intro L _ _ A B _ _ _ _ πA πB hA hB hw; rw [Interp.elemEquivFin_def]
  exact fun φ ↦ rankEquivFin_apply (h φ.qr πA πB hA hB (hw φ.qr)) φ le_rfl
theorem gSoundFin (S : Type s) [CommSemiring S] : GSoundFin S :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ hwin ↦ hwin.isomorphic_of_finite.elemEquivFin
theorem bgmSoundFin (S : Type s) [CommSemiring S] (m : ℕ) : BGmSoundFin S m :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ hwin ↦ hwin.rankEquivFin
theorem bgmSound (S : Type s) [InfinitarySemiring S] (m : ℕ) : BGmSound S m :=
  fun _ _ _ _ _ _ _ _ _ _ _ hwin ↦ hwin.rankEquiv

/-! ### Monadic vocabulary helpers and Section 3.1 soundness characterizations -/

/-- Exposed monadic relational vocabulary `{R}` with a single unary relation symbol. -/
@[expose] def monadicLang : Language.{0, 0} where
  Functions _ := Empty; Relations | 1 => Unit | _ => Empty
instance instIsRelationalMonadicLang : monadicLang.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)
instance instFiniteRelationsMonadicLang : Finite (Σ k, monadicLang.Relations k) :=
  Finite.of_equiv Unit
    ⟨fun _ ↦ ⟨1, ()⟩, fun _ ↦ (), fun _ ↦ rfl, fun ⟨k, r⟩ ↦ match k, r with | 1, () => rfl⟩
/-- Monadic `{R}`-interpretation assigning `rVal a` to `R a` and `0` to `¬ R a`. -/
noncomputable def unaryPosInterp {A : Type w} {S : Type s} [Zero S]
    (rVal : A → S) : Interp monadicLang A S where
  val l := match l.arity, l.rel, l.args with | 1, (), args => if l.pos then rVal (args 0) else 0
/-- Positive unary literal formula `R x₀` over `monadicLang`. -/
def unaryPosLitFormula : NNFFormula monadicLang 1 := .lit ⟨1, (), true, fun _ ↦ Fin.last 0⟩
@[simp] theorem qr_unaryPosLitFormula : unaryPosLitFormula.qr = 0 := by simp [unaryPosLitFormula]
theorem unaryPosInterp_isModelDefining {A : Type w} {S : Type s} [Zero S] {rVal : A → S}
    (h : ∀ x : A, rVal x ≠ 0) : (unaryPosInterp rVal).IsModelDefining := by
  refine Interp.isModelDefining_iff.mpr fun ⟨arity, rel, pos, args⟩ ↦ ?_
  match arity, rel with
  | 1, () =>
    have hneg : (⟨1, (), pos, args⟩ : InstLiteral monadicLang A).neg = ⟨1, (), !pos, args⟩ := rfl
    rw [hneg]; cases pos <;> simp [unaryPosInterp, h (args 0)]
private lemma mapVal_unaryPosInterp {A : Type w} {S : Type s} {T : Type s'} [Zero S] [Zero T]
    (f : S → T) (hf0 : f 0 = 0) (rVal : A → S) :
    (unaryPosInterp rVal).mapVal f = unaryPosInterp (f ∘ rVal) :=
  DFunLike.ext _ _ fun ⟨arity, rel, pos, _⟩ ↦ match arity, rel with
    | 1, () => by cases pos <;> simp [unaryPosInterp, hf0]
@[simp] private lemma evalFin_unaryPosLitFormula_snoc {A : Type w} [Fintype A] {S : Type s}
    [CommSemiring S] (rVal : A → S) (x : A) :
    (unaryPosInterp rVal).evalFin unaryPosLitFormula (Fin.snoc Fin.elim0 x) = rVal x := by
  rw [unaryPosLitFormula, Interp.evalFin_lit]
  change rVal (Fin.snoc (α := fun _ ↦ A) Fin.elim0 x (Fin.last 0)) = rVal x; rw [Fin.snoc_last]
@[simp] private lemma eval_unaryPosLitFormula_snoc {A : Type w} {S : Type s}
    [InfinitarySemiring S] (rVal : A → S) (x : A) :
    (unaryPosInterp rVal).eval unaryPosLitFormula (Fin.snoc Fin.elim0 x) = rVal x := by
  rw [unaryPosLitFormula, Interp.eval_lit]
  change rVal (Fin.snoc (α := fun _ ↦ A) Fin.elim0 x (Fin.last 0)) = rVal x; rw [Fin.snoc_last]
private lemma localIso_elim0_monadicLang {A : Type w} {B : Type w'} {S : Type s}
    (πA : Interp monadicLang A S) (πB : Interp monadicLang B S) :
    Interp.LocalIso πA Fin.elim0 πB Fin.elim0 :=
  Interp.localIso_iff.mpr ⟨fun i ↦ i.elim0, fun ⟨arity, rel, _, args⟩ ↦
    match arity, rel with | 1, () => (args 0).elim0⟩
private lemma localIso_snoc_elim0_unaryPosInterp {A : Type w} {B : Type w'} {S : Type s} [Zero S]
    {rA : A → S} {rB : B → S} {x : A} {y : B} (hxy : rA x = rB y) :
    Interp.LocalIso (unaryPosInterp rA) (Fin.snoc Fin.elim0 x)
      (unaryPosInterp rB) (Fin.snoc Fin.elim0 y) := by
  refine Interp.localIso_iff.mpr ⟨fun i j ↦ by simp [Fin.eq_zero i, Fin.eq_zero j],
    fun ⟨arity, rel, pos, args⟩ ↦ ?_⟩
  match arity, rel with
  | 1, () =>
    have h0 : args 0 = Fin.last 0 := Fin.eq_zero _
    change (if pos then rA (Fin.snoc (α := fun _ ↦ A) Fin.elim0 x (args 0)) else 0) =
      if pos then rB (Fin.snoc (α := fun _ ↦ B) Fin.elim0 y (args 0)) else 0
    rw [h0, Fin.snoc_last, Fin.snoc_last, hxy]
private lemma efWin_one_uuv_uvv {S : Type s} [Zero S] (u v : S) :
    EFWin 1 (unaryPosInterp ![u, u, v]) Fin.elim0 (unaryPosInterp ![u, v, v]) Fin.elim0 :=
  ⟨localIso_elim0_monadicLang _ _,
    fun x ↦ ⟨if x = 2 then 1 else 0, by
      fin_cases x <;> exact localIso_snoc_elim0_unaryPosInterp rfl⟩,
    fun y ↦ ⟨if y = 0 then 0 else 2, by
      fin_cases y <;> exact localIso_snoc_elim0_unaryPosInterp rfl⟩⟩
private lemma cgWin_const_subset {A B : Type s} {n : ℕ} (hB : (n : ℕ∞) ≤ ENat.card B)
    (X : Set A) (hX : ENat.card X ≤ n) :
    ∃ Y : Set B, Nonempty (X ≃ Y) ∧ (Y.Nonempty → X.Nonempty) := by
  cases hc : ENat.card X with
  | top => exact absurd (hc ▸ hX) (not_le_of_gt (ENat.natCast_lt_top n))
  | coe c =>
    have _ : Finite X := ENat.card_lt_top.mp (hc ▸ ENat.natCast_lt_top c)
    let _ := Fintype.ofFinite X; let eX : X ≃ Fin c := (Fintype.equivFin X).trans
      (finCongr (by simpa [ENat.card_eq_coe_fintype_card] using hc))
    let f : X ↪ B := eX.toEmbedding.trans (finEmbeddingOfCardLE ((hc ▸ hX).trans hB))
    exact ⟨Set.range f, ⟨Equiv.ofInjective f f.injective⟩, fun ⟨_, ⟨x, _⟩⟩ ↦ ⟨x.1, x.2⟩⟩
private lemma cgWin_one_const_unaryPosInterp {A B : Type s} {S : Type s} [Zero S] (n : ℕ)
    (v : S) (hA : (n : ℕ∞) ≤ ENat.card A) (hB : (n : ℕ∞) ≤ ENat.card B) :
    CGWin n 1 (unaryPosInterp fun _ : A ↦ v) Fin.elim0
      (unaryPosInterp fun _ : B ↦ v) Fin.elim0 :=
  ⟨localIso_elim0_monadicLang _ _,
    fun X hX ↦ let ⟨Y, he, hne⟩ := cgWin_const_subset hB X hX
      ⟨Y, he, fun y hy ↦ let ⟨x, hx⟩ := hne ⟨y, hy⟩
        ⟨x, hx, localIso_snoc_elim0_unaryPosInterp rfl⟩⟩,
    fun Y hY ↦ let ⟨X, ⟨e⟩, hne⟩ := cgWin_const_subset hA Y hY
      ⟨X, ⟨e.symm⟩, fun x hx ↦ let ⟨y, hy⟩ := hne ⟨x, hx⟩
        ⟨y, hy, localIso_snoc_elim0_unaryPosInterp rfl⟩⟩⟩
private lemma not_cgmSoundFin_zero {S : Type s} [CommSemiring S] [Nontrivial S] :
    ¬ CGmSoundFin S 0 1 := by
  intro hsound; let πA : Interp monadicLang PUnit.{s + 1} S := unaryPosInterp fun _ ↦ 1
  have hA : πA.IsModelDefining := unaryPosInterp_isModelDefining fun _ ↦ one_ne_zero
  let πB : Interp monadicLang PUnit.{s + 1} S := ⟨fun l ↦ πA l.neg⟩
  have hB : πB.IsModelDefining := Interp.isModelDefining_iff.mpr fun l ↦
    by simpa [πB] using (Interp.isModelDefining_iff.mp hA) l.neg
  have emp (X : Set PUnit.{s + 1}) (hX : ENat.card X ≤ (0 : ℕ)) : IsEmpty X :=
    (ENat.card_eq_zero_iff_empty X).mp (nonpos_iff_eq_zero.mp hX)
  have hwin : CGWin 0 1 πA Fin.elim0 πB Fin.elim0 := ⟨localIso_elim0_monadicLang _ _,
    fun X hX ↦ ⟨∅, ⟨@Equiv.equivOfIsEmpty _ _ (emp X hX) _⟩, fun _ hy ↦ False.elim hy⟩,
    fun Y hY ↦ ⟨∅, ⟨@Equiv.equivOfIsEmpty _ _ _ (emp Y hY)⟩, fun _ hx ↦ False.elim hx⟩⟩
  have heq := rankEquivFin_apply (hsound πA πB hA hB hwin) (.ex unaryPosLitFormula) (by simp)
  have hB0 : πB.evalFin (.ex unaryPosLitFormula) Fin.elim0 = 0 := by
    rw [Interp.evalFin_ex, unaryPosLitFormula]
    exact Finset.sum_eq_zero fun _ _ ↦ by rw [Interp.evalFin_lit]; rfl
  simp [πA, hB0] at heq
theorem cgmSoundFin_one_iff_isFinNIdempotent {S : Type s} [CommSemiring S] {n : ℕ} :
    CGmSoundFin S n 1 ↔ IsFinNIdempotent S n := by
  rcases subsingleton_or_nontrivial S with _ | _
  · refine ⟨fun _ ↦ isFinNIdempotent_iff.mpr fun _ _ _ _ _ ↦
        ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ _ _ _ _ _ _ _ _ πA πB _ _ _ ↦ ?_⟩
    dsimp only; rw [Interp.rankEquivFin_def]; exact fun _ _ ↦ Subsingleton.elim _ _
  · refine ⟨fun hsound ↦ ?_, fun hn _ _ _ _ _ _ _ _ _ _ _ _ _ hw ↦ hw.rankEquivFin hn⟩
    cases n with
    | zero => exact False.elim (not_cgmSoundFin_zero hsound)
    | succ n =>
      refine isFinNIdempotent_iff.mpr fun v k l hk hl ↦ ?_; by_cases hv : v = 0
      · subst hv; simp [zero_pow (by omega : k ≠ 0), zero_pow (by omega : l ≠ 0)]
      · let A := ULift.{s} (Fin k); let B := ULift.{s} (Fin l)
        have _ : Nonempty A := ⟨⟨⟨0, by omega⟩⟩⟩; have _ : Nonempty B := ⟨⟨⟨0, by omega⟩⟩⟩
        have hc {m : ℕ} (hm : n + 1 ≤ m) : ((n + 1 : ℕ) : ℕ∞) ≤ ENat.card (ULift.{s} (Fin m)) := by
          simpa [ENat.card_eq_coe_fintype_card] using (Nat.cast_le.mpr hm : ((n + 1 : ℕ) : ℕ∞) ≤ m)
        have hreq := hsound (unaryPosInterp fun _ : A ↦ v) (unaryPosInterp fun _ : B ↦ v)
          (unaryPosInterp_isModelDefining fun _ ↦ hv) (unaryPosInterp_isModelDefining fun _ ↦ hv)
          (cgWin_one_const_unaryPosInterp (n + 1) v (hc hk) (hc hl))
        simpa [A, B] using And.intro (rankEquivFin_apply hreq (.ex unaryPosLitFormula) (by simp))
          (rankEquivFin_apply hreq (.all unaryPosLitFormula) (by simp))
theorem forall_cgmSoundFin_iff_isFinNIdempotent {S : Type s} [CommSemiring S] {n : ℕ} :
    (∀ m : ℕ, CGmSoundFin S n m) ↔ IsFinNIdempotent S n :=
  ⟨fun h ↦ cgmSoundFin_one_iff_isFinNIdempotent.mp (h 1),
    fun hn _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw ↦ hw.rankEquivFin hn⟩
theorem cgmSound_one_iff_isInfNIdempotent {S : Type s} [InfinitarySemiring S] {n : ℕ} :
    CGmSound S n 1 ↔ IsInfNIdempotent S n := by
  refine ⟨fun hsound ↦ ?_, fun hn _ _ _ _ _ _ _ _ _ _ _ hw ↦ hw.rankEquiv hn⟩
  have hfin : CGmSoundFin S n 1 := fun _ _ _ _ _ _ _ _ _ πA πB hA hB hwin ↦
    (Interp.rankEquiv_eq_rankEquivFin 1 πA Fin.elim0 πB Fin.elim0).mp (hsound πA πB hA hB hwin)
  cases n with
  | zero => exact False.elim (not_cgmSoundFin_zero hfin)
  | succ n =>
    rw [isInfNIdempotent_def]; intro v k l hk hl; by_cases hv : v = 0
    · subst hv
      have zp {m : ℕ∞} (hm : ((n + 1 : ℕ) : ℕ∞) ≤ m) :
          InfinitarySemiring.mprod (constMult (0 : S) m) = 0 :=
        InfinitarySemiring.mprod_of_zero_pos (constMult 0 m)
          (by rw [constMult_def]; simp [show m ≠ 0 from fun h0 ↦ absurd (h0 ▸ hm) (by simp)])
      simp [InfinitarySemiring.msum_const_zero, zp hk, zp hl]
    · let A := MultCarrier (constMult v k); let B := MultCarrier (constMult v l)
      have hc (m : ℕ∞) : ENat.card (MultCarrier (constMult v m)) = m := by
        have hfst : (fun _ : MultCarrier (constMult v m) ↦ v) = Sigma.fst := by
          ext ⟨x, _, hx⟩; symm; by_contra hxv; rw [constMult_def] at hx; simp [hxv] at hx
        have hμ := congrFun ((fiberMult_const _ v).symm.trans
          (hfst ▸ fiberMult_multCarrier_fst (constMult v m))) v
        rw [constMult_def, constMult_def] at hμ; simpa using hμ
      have ne {m : ℕ∞} (hm : ((n + 1 : ℕ) : ℕ∞) ≤ m) : Nonempty (MultCarrier (constMult v m)) :=
        ⟨⟨v, ⟨0, by rw [constMult_def]; simpa using lt_of_lt_of_le (by simp) hm⟩⟩⟩
      let _ := ne hk; let _ := ne hl
      have hreq := hsound (unaryPosInterp fun _ : A ↦ v) (unaryPosInterp fun _ : B ↦ v)
        (unaryPosInterp_isModelDefining fun _ ↦ hv) (unaryPosInterp_isModelDefining fun _ ↦ hv)
        (cgWin_one_const_unaryPosInterp (n + 1) v (hc k ▸ hk) (hc l ▸ hl))
      have hex := rankEquiv_apply hreq (.ex unaryPosLitFormula) (by simp)
      have hall := rankEquiv_apply hreq (.all unaryPosLitFormula) (by simp)
      simp only [Interp.eval_ex, Interp.eval_all, eval_unaryPosLitFormula_snoc, isum_def, iprod_def,
        fiberMult_const, A, B, hc] at hex hall; exact ⟨hex, hall⟩
theorem forall_cgmSound_iff_isInfNIdempotent {S : Type s} [InfinitarySemiring S] {n : ℕ} :
    (∀ m : ℕ, CGmSound S n m) ↔ IsInfNIdempotent S n :=
  ⟨fun h ↦ cgmSound_one_iff_isInfNIdempotent.mp (h 1),
    fun hn _ _ _ _ _ _ _ _ _ _ _ _ hw ↦ hw.rankEquiv hn⟩
theorem gmSoundFin_one_iff_isFullyIdempotent {S : Type s} [CommSemiring S] :
    GmSoundFin S 1 ↔ IsFullyIdempotent S := by
  rw [← isFinNIdempotent_one_iff_isFullyIdempotent, ← cgmSoundFin_one_iff_isFinNIdempotent]
  exact ⟨fun h _ _ _ _ _ _ _ _ _ πA πB hA hB hw ↦ h πA πB hA hB (cgWin_one_iff_efWin.mp hw),
    fun h _ _ _ _ _ _ _ _ _ πA πB hA hB hw ↦ h πA πB hA hB (cgWin_one_iff_efWin.mpr hw)⟩
theorem forall_gmSoundFin_iff_isFullyIdempotent {S : Type s} [CommSemiring S] :
    (∀ m : ℕ, GmSoundFin S m) ↔ IsFullyIdempotent S :=
  ⟨fun h ↦ gmSoundFin_one_iff_isFullyIdempotent.mp (h 1),
    fun hidem _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw ↦ hw.rankEquivFin hidem⟩
theorem gmSound_one_iff_isInfNIdempotent_one {S : Type s} [InfinitarySemiring S] :
    GmSound S 1 ↔ IsInfNIdempotent S 1 := by
  rw [← cgmSound_one_iff_isInfNIdempotent]
  exact ⟨fun h _ _ _ _ _ _ _ πA πB hA hB hw ↦ h πA πB hA hB (cgWin_one_iff_efWin.mp hw),
    fun h _ _ _ _ _ _ _ πA πB hA hB hw ↦ h πA πB hA hB (cgWin_one_iff_efWin.mpr hw)⟩
theorem forall_gmSound_iff_isInfNIdempotent_one {S : Type s} [InfinitarySemiring S] :
    (∀ m : ℕ, GmSound S m) ↔ IsInfNIdempotent S 1 :=
  ⟨fun h ↦ gmSound_one_iff_isInfNIdempotent_one.mp (h 1),
    fun hidem _ _ _ _ _ _ _ _ _ _ _ _ hw ↦ hw.rankEquiv hidem⟩

/-! ### Section 3 motivating counterexamples -/

/-- First motivating `ℕ`-interpretation on `Fin 3` (`R`-values `(1, 1, 2)`). -/
noncomputable def natUnsoundInterpA : Interp monadicLang (Fin 3) ℕ := unaryPosInterp ![1, 1, 2]
/-- Second motivating `ℕ`-interpretation on `Fin 3` (`R`-values `(1, 2, 2)`). -/
noncomputable def natUnsoundInterpB : Interp monadicLang (Fin 3) ℕ := unaryPosInterp ![1, 2, 2]
theorem natUnsoundInterp_counterexample :
    natUnsoundInterpA.IsModelDefining ∧ natUnsoundInterpB.IsModelDefining ∧
    EFWin 1 natUnsoundInterpA Fin.elim0 natUnsoundInterpB Fin.elim0 ∧
    natUnsoundInterpA.evalFin (.ex unaryPosLitFormula) Fin.elim0 = 4 ∧
    natUnsoundInterpB.evalFin (.ex unaryPosLitFormula) Fin.elim0 = 5 :=
  ⟨unaryPosInterp_isModelDefining (by decide), unaryPosInterp_isModelDefining (by decide),
    efWin_one_uuv_uvv 1 2, by simp [natUnsoundInterpA, Fin.sum_univ_three],
    by simp [natUnsoundInterpB, Fin.sum_univ_three]⟩
theorem not_gmSoundFin_nat_one : ¬ GmSoundFin ℕ 1 := by
  intro hsound; obtain ⟨hA, hB, hwin, _, _⟩ := natUnsoundInterp_counterexample
  have heq := rankEquivFin_apply (hsound natUnsoundInterpA natUnsoundInterpB hA hB hwin)
    (.ex unaryPosLitFormula) (by simp); omega

/-- Five-element min-max semiring `({0, 1, 2, 3, 4}, max, min, 0, 4)`. -/
@[ext] structure Fin5MinMax where
  /-- Underlying level in `Fin 5 = {0, 1, 2, 3, 4}`. -/
  val : Fin 5
  deriving DecidableEq
instance instFintypeFin5MinMax : Fintype Fin5MinMax :=
  Fintype.ofEquiv (Fin 5) ⟨Fin5MinMax.mk, Fin5MinMax.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instCommSemiringFin5MinMax : CommSemiring Fin5MinMax where
  zero := ⟨0⟩; one := ⟨4⟩; add a b := ⟨max a.val b.val⟩; mul a b := ⟨min a.val b.val⟩
  add_assoc _ _ _ := Fin5MinMax.ext (max_assoc _ _ _)
  add_comm _ _ := Fin5MinMax.ext (max_comm _ _)
  zero_add a := Fin5MinMax.ext (max_eq_right (Fin.zero_le a.val))
  add_zero a := Fin5MinMax.ext (max_eq_left (Fin.zero_le a.val))
  nsmul n a := if n = 0 then ⟨0⟩ else a; nsmul_zero _ := rfl
  nsmul_succ n a := Fin5MinMax.ext (by cases n <;>
    [exact (max_eq_right (Fin.zero_le _)).symm; exact (max_self _).symm])
  mul_assoc _ _ _ := Fin5MinMax.ext (min_assoc _ _ _)
  mul_comm _ _ := Fin5MinMax.ext (min_comm _ _)
  one_mul a := Fin5MinMax.ext (min_eq_right (Fin.le_last a.val))
  mul_one a := Fin5MinMax.ext (min_eq_left (Fin.le_last a.val))
  left_distrib _ _ _ := Fin5MinMax.ext (min_max_distrib_left _ _ _)
  right_distrib _ _ _ := Fin5MinMax.ext (min_max_distrib_right _ _ _)
  zero_mul a := Fin5MinMax.ext (min_eq_left (Fin.zero_le a.val))
  mul_zero a := Fin5MinMax.ext (min_eq_right (Fin.zero_le a.val))
  npow n a := if n = 0 then ⟨4⟩ else a; npow_zero _ := rfl
  npow_succ n a := Fin5MinMax.ext (by cases n <;>
    [exact (min_eq_right (Fin.le_last _)).symm; exact (min_self _).symm])
@[simp] private lemma Fin5MinMax.zero_val : (0 : Fin5MinMax).val = 0 := rfl
@[simp] private lemma Fin5MinMax.one_val : (1 : Fin5MinMax).val = 4 := rfl
@[simp] private lemma Fin5MinMax.add_val (a b : Fin5MinMax) : (a + b).val = max a.val b.val := rfl
@[simp] private lemma Fin5MinMax.mul_val (a b : Fin5MinMax) : (a * b).val = min a.val b.val := rfl
private lemma isFullyIdempotent_fin5MinMax : IsFullyIdempotent Fin5MinMax :=
  isFullyIdempotent_iff.mpr ⟨isAddIdempotent_iff.mpr fun a ↦ Fin5MinMax.ext (max_self a.val),
    isMulIdempotent_iff.mpr fun a ↦ Fin5MinMax.ext (min_self a.val)⟩
private def fin5ThreshHom (t : Fin 5) (ht : 1 ≤ t) : Fin5MinMax →+* Fin5MinMax where
  toFun x := if t ≤ x.val then ⟨4⟩ else ⟨0⟩
  map_one' := ite_eq_left_iff.mpr fun h ↦ absurd (Fin.le_last t : t ≤ (1 : Fin5MinMax).val) h
  map_mul' _ _ := by ext; split_ifs <;> simp_all [le_min_iff]
  map_zero' := ite_eq_right_iff.mpr fun h ↦ absurd (ht.trans h) (by decide)
  map_add' _ _ := by ext; split_ifs <;> simp_all [le_max_iff]
private lemma fin5MinMax_eq_of_thresh {x y : Fin5MinMax}
    (h : ∀ t : Fin 5, (ht : 1 ≤ t) → fin5ThreshHom t ht x = fin5ThreshHom t ht y) : x = y := by
  by_contra hne; rcases lt_or_gt_of_ne (fun hv ↦ hne (Fin5MinMax.ext hv)) with hlt | hgt
  · have hxy := congrArg Fin5MinMax.val (h y.val (Fin.le_iff_val_le_val.mpr (by omega)))
    simp [fin5ThreshHom, not_le_of_gt hlt] at hxy
  · have hxy := congrArg Fin5MinMax.val (h x.val (Fin.le_iff_val_le_val.mpr (by omega)))
    simp [fin5ThreshHom, not_le_of_gt hgt] at hxy
/-- First motivating `Fin5MinMax`-interpretation on `Fin 3` (`R`-values `(1, 2, 4)`). -/
noncomputable def fin5IncomplInterpA : Interp monadicLang (Fin 3) Fin5MinMax :=
  unaryPosInterp ![⟨1⟩, ⟨2⟩, ⟨4⟩]
/-- Second motivating `Fin5MinMax`-interpretation on `Fin 3` (`R`-values `(1, 3, 4)`). -/
noncomputable def fin5IncomplInterpB : Interp monadicLang (Fin 3) Fin5MinMax :=
  unaryPosInterp ![⟨1⟩, ⟨3⟩, ⟨4⟩]
theorem fin5IncomplInterp_counterexample :
    fin5IncomplInterpA.IsModelDefining ∧ fin5IncomplInterpB.IsModelDefining ∧
    Interp.RankEquivFin 1 fin5IncomplInterpA Fin.elim0 fin5IncomplInterpB Fin.elim0 ∧
    fin5IncomplInterpA.evalFin (.ex unaryPosLitFormula) Fin.elim0 = ⟨4⟩ ∧
    fin5IncomplInterpB.evalFin (.ex unaryPosLitFormula) Fin.elim0 = ⟨4⟩ ∧
    fin5IncomplInterpA.evalFin (.all unaryPosLitFormula) Fin.elim0 = ⟨1⟩ ∧
    fin5IncomplInterpB.evalFin (.all unaryPosLitFormula) Fin.elim0 = ⟨1⟩ ∧
    ¬ EFWin 1 fin5IncomplInterpA Fin.elim0 fin5IncomplInterpB Fin.elim0 := by
  refine ⟨unaryPosInterp_isModelDefining fun i h ↦ by
      have hv := congrArg Fin5MinMax.val h; fin_cases i <;> simp at hv,
    unaryPosInterp_isModelDefining fun i h ↦ by
      have hv := congrArg Fin5MinMax.val h; fin_cases i <;> simp at hv, ?_,
    by ext; simp [fin5IncomplInterpA, Fin.sum_univ_three],
    by ext; simp [fin5IncomplInterpB, Fin.sum_univ_three],
    by ext; simp [fin5IncomplInterpA, Fin.prod_univ_three],
    by ext; simp [fin5IncomplInterpB, Fin.prod_univ_three], ?_⟩
  · rw [Interp.rankEquivFin_def]; intro φ hqr; refine fin5MinMax_eq_of_thresh fun t ht ↦ ?_
    rw [Interp.evalFin_comp, Interp.evalFin_comp, fin5IncomplInterpA, fin5IncomplInterpB,
      mapVal_unaryPosInterp (fin5ThreshHom t ht) (map_zero _),
      mapVal_unaryPosInterp (fin5ThreshHom t ht) (map_zero _)]
    by_cases ht3 : t = 3
    · subst ht3
      rw [show fin5ThreshHom 3 ht ∘ ![⟨1⟩, ⟨2⟩, ⟨4⟩] = ![⟨0⟩, ⟨0⟩, ⟨4⟩] by
          ext i; fin_cases i <;> rfl,
        show fin5ThreshHom 3 ht ∘ ![⟨1⟩, ⟨3⟩, ⟨4⟩] = ![⟨0⟩, ⟨4⟩, ⟨4⟩] by
          ext i; fin_cases i <;> rfl]
      exact rankEquivFin_apply ((efWin_one_uuv_uvv ⟨0⟩ ⟨4⟩).rankEquivFin
        isFullyIdempotent_fin5MinMax) φ hqr
    · congr 2; ext i; fin_cases t <;> [simp at ht; (fin_cases i <;> rfl);
        (fin_cases i <;> rfl); exact absurd rfl ht3; (fin_cases i <;> rfl)]
  · intro hwin; obtain ⟨y, hy⟩ := hwin.2.1 1
    have hv := congrArg Fin5MinMax.val (rankEquivFin_apply
      (hy.rankEquivFin isFullyIdempotent_fin5MinMax) unaryPosLitFormula (by simp))
    fin_cases y <;> simp [fin5IncomplInterpA, fin5IncomplInterpB] at hv
theorem not_gmCompleteFin_fin5MinMax_one : ¬ GmCompleteFin Fin5MinMax 1 := by
  intro hcompl; obtain ⟨hA, hB, heq, _, _, _, _, hnowin⟩ := fin5IncomplInterp_counterexample
  exact hnowin (hcompl fin5IncomplInterpA fin5IncomplInterpB hA hB heq)

end Papers.arxiv_2308_04910
