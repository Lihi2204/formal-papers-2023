module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toniann Pitassi, Morgan Shirley, and Adi
   Shraibman, "The Strength of Equality Oracles in Communication", lipics-itcs-2023-89, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.89. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Randomized
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Probability.Minimax
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Fintype.EquivFin

/-!
# Blocky Matrices and Equality-Oracle Communication Models

This module formalizes Definitions 1, 6, 7, 8, 9, 10, 11, 12, 13, and 14 of
Pitassi–Shirley–Shraibman (ITCS 2023): blocky matrices and their characterizations, blocky
partition/cover numbers (`χ₁ᴮ`, `C₁ᴮ`), unambiguous communication (`UPᶜᶜ`), Equality-based
communication (`EQᶜᶜ`, `P^EQcc`, `NP^EQcc`, `UP^EQcc`), and many-one reductions to Equality
(`∃·EQᶜᶜ`, `U·EQᶜᶜ`).
-/

public section

namespace Papers.lipics_itcs_2023_89

open Cslib Cslib.Communication

section BlockyMatrix

universe u v
variable {X : Type u} {Y : Type v}

/-- **Definition 1 / Definition 9 (`IsBlocky`)**: A Boolean matrix `B : X → Y → Bool` is *blocky*
(equivalently, computable by a single `EQᶜᶜ` protocol) if there exist functions
`fX : X → Option (X ⊕ Y)` and `fY : Y → Option (X ⊕ Y)` such that
`B x y = true ↔ fX x = fY y`. -/
@[expose] def IsBlocky (B : X → Y → Bool) : Prop :=
  ∃ (fX : X → Option (X ⊕ Y)) (fY : Y → Option (X ⊕ Y)),
    ∀ x y, B x y = true ↔ fX x = fY y

/-- If `B x y = true ↔ fX x = fY y` for maps into any type `α : Type*`, then `B` is blocky. -/
theorem isBlocky_of_exists_eq {α : Type*} {B : X → Y → Bool}
    (gX : X → α) (gY : Y → α) (h : ∀ x y, B x y = true ↔ gX x = gY y) :
    IsBlocky B := by
  classical
  let rep : X → X := fun x => Classical.choose (⟨x, rfl⟩ : ∃ x₀, gX x₀ = gX x)
  have hrep_eq {x₁ x₂ : X} (heq : gX x₁ = gX x₂) : rep x₁ = rep x₂ := by
    simp only [rep]
    congr 1
    ext x₀
    rw [heq]
  have hrep_self (x : X) : gX (rep x) = gX x :=
    Classical.choose_spec (⟨x, rfl⟩ : ∃ x₀, gX x₀ = gX x)
  let fX : X → Option (X ⊕ Y) := fun x => some (Sum.inl (rep x))
  let fY : Y → Option (X ⊕ Y) := fun y =>
    if hy : ∃ x, gX x = gY y then some (Sum.inl (rep hy.choose)) else some (Sum.inr y)
  refine ⟨fX, fY, fun x y => ?_⟩
  rw [h]
  constructor
  · intro hxy
    have hy : ∃ x', gX x' = gY y := ⟨x, hxy⟩
    simp only [fX, fY, hy, ↓reduceDIte]
    congr 2
    exact hrep_eq (hxy.trans hy.choose_spec.symm)
  · intro heq
    by_cases hy : ∃ x', gX x' = gY y
    · simp only [fX, fY, hy, ↓reduceDIte, Option.some.injEq, Sum.inl.injEq] at heq
      have hx := congrArg gX heq
      rw [hrep_self x, hrep_self hy.choose] at hx
      exact hx.trans hy.choose_spec
    · simp [fX, fY, hy] at heq

/-- A Boolean matrix is blocky iff it is `fX x = fY y` for maps into *some* type
`α : Type (max u v)`. -/
theorem isBlocky_iff_exists_eq {B : X → Y → Bool} :
    IsBlocky B ↔
      ∃ (α : Type (max u v)) (fX : X → α) (fY : Y → α),
        ∀ x y, B x y = true ↔ fX x = fY y :=
  ⟨fun ⟨fX, fY, h⟩ => ⟨Option (X ⊕ Y), fX, fY, h⟩,
    fun ⟨_, gX, gY, h⟩ => isBlocky_of_exists_eq gX gY h⟩

/-- **Difunctional characterization of blocky matrices**: a Boolean matrix is blocky iff whenever
`(x, y)`, `(x, y')`, `(x', y')` are `true`, the fourth corner `(x', y)` is also `true`. -/
theorem isBlocky_iff_difunctional {B : X → Y → Bool} :
    IsBlocky B ↔
      ∀ x x' y y', B x y = true → B x y' = true → B x' y' = true → B x' y = true := by
  classical
  constructor
  · rintro ⟨fX, fY, h⟩ x x' y y' h1 h2 h3
    rw [h] at h1 h2 h3 ⊢
    exact h3.trans (h2.symm.trans h1)
  · intro hdif
    let rep : X → X := fun x =>
      if hx : ∃ y, B x y = true then
        Classical.choose (⟨x, hx.choose, hx.choose_spec, hx.choose_spec⟩ :
          ∃ x₀, ∃ y, B x₀ y = true ∧ B x y = true)
      else x
    let fX : X → Option (X ⊕ Y) := fun x =>
      if ∃ y, B x y = true then some (Sum.inl (rep x)) else none
    let fY : Y → Option (X ⊕ Y) := fun y =>
      if _hy : ∃ x, B x y = true then some (Sum.inl (rep _hy.choose)) else some (Sum.inr y)
    have hrep_equiv {x₁ x₂ : X} (y : Y) (h1 : B x₁ y = true) (h2 : B x₂ y = true) :
        rep x₁ = rep x₂ := by
      have hx1 : ∃ y', B x₁ y' = true := ⟨y, h1⟩
      have hx2 : ∃ y', B x₂ y' = true := ⟨y, h2⟩
      simp only [rep, hx1, hx2, ↓reduceDIte]
      congr 1
      ext x₀
      constructor
      · rintro ⟨y', hy'0, hy'1⟩
        exact ⟨y', hy'0, hdif x₁ x₂ y' y hy'1 h1 h2⟩
      · rintro ⟨y', hy'0, hy'2⟩
        exact ⟨y', hy'0, hdif x₂ x₁ y' y hy'2 h2 h1⟩
    have hrep_has {x : X} (hx : ∃ y, B x y = true) :
        ∃ y, B (rep x) y = true ∧ B x y = true := by
      simp only [rep, hx, ↓reduceDIte]
      exact Classical.choose_spec (⟨x, hx.choose, hx.choose_spec, hx.choose_spec⟩ :
        ∃ x₀, ∃ y, B x₀ y = true ∧ B x y = true)
    refine ⟨fX, fY, fun x y => ?_⟩
    constructor
    · intro hxy
      have hx : ∃ y', B x y' = true := ⟨y, hxy⟩
      have hy : ∃ x', B x' y = true := ⟨x, hxy⟩
      simp only [fX, fY, hx, hy, ↓reduceDIte]
      exact congrArg (some ∘ Sum.inl) (hrep_equiv y hxy hy.choose_spec)
    · intro heq
      by_cases hx : ∃ y', B x y' = true <;> by_cases hy : ∃ x', B x' y = true
      · have hfx : fX x = some (Sum.inl (rep x)) := by simp [fX, hx]
        have hfy : fY y = some (Sum.inl (rep hy.choose)) := by simp [fY, hy]
        rw [hfx, hfy] at heq
        have heq' : rep x = rep hy.choose := Sum.inl.inj (Option.some.inj heq)
        obtain ⟨y₀, hr0, hx0⟩ := hrep_has hx
        obtain ⟨y₁, hr1, hy1⟩ := hrep_has (⟨y, hy.choose_spec⟩ : ∃ y', B hy.choose y' = true)
        rw [← heq'] at hr1
        -- We have `B x y₀`, `B (rep x) y₀`, `B (rep x) y₁` -> `B x y₁` by `(x' = x, x_orig = rep
        -- x)`
        -- Specifically `hdif (rep x) x y₁ y₀ hr1 hr0 hx0` gives `B x y₁ = true`.
        have hxy1 : B x y₁ = true := hdif (rep x) x y₁ y₀ hr1 hr0 hx0
        -- Now `B x y₁`, `B hy.choose y₁`, `B hy.choose y` -> `B x y`:
        exact hdif hy.choose x y y₁ hy.choose_spec hy1 hxy1
      · simp [fX, fY, hx, hy] at heq
      · simp [fX, fY, hx, hy] at heq
      · simp [fX, fY, hx, hy] at heq

private theorem isBlocky_of_disjoint_family {ι : Type*} {B : X → Y → Bool}
    (S : ι → Set X) (T : ι → Set Y)
    (hdisj : Pairwise (fun i j => Disjoint (S i) (S j) ∧ Disjoint (T i) (T j)))
    (h : ∀ x y, B x y = true ↔ ∃ i, x ∈ S i ∧ y ∈ T i) : IsBlocky B := by
  rw [isBlocky_iff_difunctional]
  intro x x' y y' h1 h2 h3
  rw [h] at h1 h2 h3 ⊢
  obtain ⟨i₁, hx1, hy1⟩ := h1
  obtain ⟨i₂, hx2, hy'2⟩ := h2
  obtain ⟨i₃, hx'3, hy'3⟩ := h3
  have h12 : i₁ = i₂ := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne).1 hx1 hx2
  have h23 : i₂ = i₃ := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne).2 hy'2 hy'3
  exact ⟨i₁, h12 ▸ h23 ▸ hx'3, hy1⟩

/-- **Disjoint-rectangle characterization of blocky matrices** (Definition 1). -/
theorem isBlocky_iff_disjoint_rectangles {B : X → Y → Bool} :
    IsBlocky B ↔
      ∃ (S : Option (X ⊕ Y) → Set X) (T : Option (X ⊕ Y) → Set Y),
        Pairwise (fun i j => Disjoint (S i) (S j) ∧ Disjoint (T i) (T j)) ∧
          ∀ x y, B x y = true ↔ ∃ i, x ∈ S i ∧ y ∈ T i := by
  constructor
  · rintro ⟨fX, fY, h⟩
    refine ⟨fun i => {x | fX x = i}, fun i => {y | fY y = i}, ?_, ?_⟩
    · intro i j hij
      refine ⟨Set.disjoint_left.mpr fun x h1 h2 => hij (h1.symm.trans h2),
        Set.disjoint_left.mpr fun y h1 h2 => hij (h1.symm.trans h2)⟩
    · intro x y
      rw [h]
      exact ⟨fun hxy => ⟨fX x, rfl, hxy.symm⟩, fun ⟨i, hx, hy⟩ => hx.trans hy.symm⟩
  · rintro ⟨S, T, hdisj, h⟩
    exact isBlocky_of_disjoint_family S T hdisj h

/-- **Identity-blowup characterization of blocky matrices** on finite domains (Definition 1). -/
theorem isBlocky_iff_identity_pullback [Finite X] [Finite Y] {B : X → Y → Bool} :
    IsBlocky B ↔
      ∃ (k : ℕ) (p : X → Option (Fin k)) (q : Y → Option (Fin k)),
        ∀ x y, B x y = true ↔ ∃ i, p x = some i ∧ q y = some i := by
  classical
  constructor
  · rintro ⟨fX, fY, h⟩
    let _ := Fintype.ofFinite X
    let _ := Fintype.ofFinite Y
    let e := Fintype.equivFin (Option (X ⊕ Y))
    refine ⟨Fintype.card (Option (X ⊕ Y)), fun x => some (e (fX x)), fun y => some (e (fY y)),
      fun x y => ?_⟩
    rw [h]
    constructor
    · intro hxy; exact ⟨e (fX x), rfl, congrArg (some ∘ e) hxy.symm⟩
    · rintro ⟨i, hx, hy⟩
      simp only [Option.some.injEq] at hx hy
      exact e.injective (hx.trans hy.symm)
  · rintro ⟨k, p, q, h⟩
    refine isBlocky_of_disjoint_family (fun i : Fin k => {x | p x = some i})
      (fun i : Fin k => {y | q y = some i}) (fun i j hij => ?_) h
    exact ⟨Set.disjoint_left.mpr fun _ h1 h2 => hij (Option.some.inj (h1.symm.trans h2)),
      Set.disjoint_left.mpr fun _ h1 h2 => hij (Option.some.inj (h1.symm.trans h2))⟩

/-- The all-`false` Boolean matrix is blocky. -/
theorem isBlocky_false (X Y : Type*) : IsBlocky (fun (_ : X) (_ : Y) => false) :=
  ⟨fun _ => none, fun y => some (Sum.inr y), fun x y => by simp⟩

/-- The all-`true` Boolean matrix is blocky. -/
theorem isBlocky_true (X Y : Type*) : IsBlocky (fun (_ : X) (_ : Y) => true) :=
  ⟨fun _ => none, fun _ => none, fun x y => by simp⟩

/-- The equality identity matrix on `X` is blocky. -/
theorem isBlocky_eq (X : Type*) [DecidableEq X] :
    IsBlocky (fun x y : X => decide (x = y)) :=
  ⟨fun x => some (Sum.inl x), fun y => some (Sum.inl y), fun x y => by simp⟩

/-- Pullback of a blocky matrix along row and column maps is blocky. -/
theorem IsBlocky.comap {X' Y' : Type*} {B : X → Y → Bool} (hB : IsBlocky B)
    (a : X' → X) (b : Y' → Y) : IsBlocky (fun x' y' => B (a x') (b y')) := by
  rw [isBlocky_iff_difunctional] at hB ⊢
  intro x x' y y' h1 h2 h3
  exact hB (a x) (a x') (b y) (b y') h1 h2 h3

/-- Transpose of a blocky matrix is blocky. -/
theorem IsBlocky.transpose {B : X → Y → Bool} (hB : IsBlocky B) :
    IsBlocky (fun y x => B x y) := by
  rw [isBlocky_iff_difunctional] at hB ⊢
  intro y y' x x' h1 h2 h3
  exact hB x' x y' y h3 h2 h1

/-- Entrywise AND of two blocky matrices is blocky. -/
theorem IsBlocky.and {B₁ B₂ : X → Y → Bool} (h₁ : IsBlocky B₁) (h₂ : IsBlocky B₂) :
    IsBlocky (fun x y => B₁ x y && B₂ x y) := by
  rw [isBlocky_iff_difunctional] at h₁ h₂ ⊢
  intro x x' y y' h1 h2 h3
  simp only [Bool.and_eq_true] at h1 h2 h3 ⊢
  exact ⟨h₁ x x' y y' h1.1 h2.1 h3.1, h₂ x x' y y' h1.2 h2.2 h3.2⟩

/-- Finite-domain characterization of blockiness via a finite family of disjoint rectangles. -/
theorem isBlocky_iff_fin_disjoint_rectangles [Finite X] [Finite Y] {B : X → Y → Bool} :
    IsBlocky B ↔
      ∃ (k : ℕ) (S : Fin k → Set X) (T : Fin k → Set Y),
        Pairwise (fun i j => Disjoint (S i) (S j) ∧ Disjoint (T i) (T j)) ∧
          ∀ x y, B x y = true ↔ ∃ i, x ∈ S i ∧ y ∈ T i := by
  classical
  constructor
  · intro hB
    rw [isBlocky_iff_identity_pullback] at hB
    obtain ⟨k, p, q, h⟩ := hB
    refine ⟨k, fun i => {x | p x = some i}, fun i => {y | q y = some i}, ?_, h⟩
    intro i j hij
    refine ⟨Set.disjoint_left.mpr fun x h1 h2 => ?_, Set.disjoint_left.mpr fun y h1 h2 => ?_⟩
    · simp only [Set.mem_ofPred_eq] at h1 h2
      exact hij (Option.some.inj (h1.symm.trans h2))
    · simp only [Set.mem_ofPred_eq] at h1 h2
      exact hij (Option.some.inj (h1.symm.trans h2))
  · rintro ⟨k, S, T, hdisj, h⟩
    exact isBlocky_of_disjoint_family S T hdisj h

/-- Every single combinatorial rectangle is blocky. -/
theorem isBlocky_of_rectangle (S : Set X) (T : Set Y) [DecidablePred (· ∈ S)]
    [DecidablePred (· ∈ T)] : IsBlocky (fun x y => decide (x ∈ S ∧ y ∈ T)) := by
  rw [isBlocky_iff_difunctional]
  intro x x' y y' h1 h2 h3
  simp only [decide_eq_true_eq] at h1 h2 h3 ⊢
  exact ⟨h3.1, h1.2⟩

end BlockyMatrix

section BlockyCoversAndPartitions

variable {X Y : Type*}

/-- **Definition 6**: A family `B : Fin r → X → Y → Bool` is a *blocky 1-partition* of
`A : X → Y → Bool` if each `B i` is blocky and for every `(x, y)` the sum `∑ i, (B i x y).toNat`
equals `(A x y).toNat` (i.e., the ones of `A` are partitioned disjointly across the `B i`). -/
@[expose] def IsBlockyPartition (A : X → Y → Bool) {r : ℕ} (B : Fin r → X → Y → Bool) : Prop :=
  (∀ i, IsBlocky (B i)) ∧ ∀ x y, (∑ i : Fin r, (B i x y).toNat) = (A x y).toNat

/-- **Definition 7**: A family `B : Fin r → X → Y → Bool` is a *blocky 1-cover* of
`A : X → Y → Bool` if each `B i` is blocky and `A x y = true ↔ ∃ i, B i x y = true` (i.e., `A` is
the entrywise OR of the `B i`). -/
@[expose] def IsBlockyCover (A : X → Y → Bool) {r : ℕ} (B : Fin r → X → Y → Bool) : Prop :=
  (∀ i, IsBlocky (B i)) ∧ ∀ x y, A x y = true ↔ ∃ i, B i x y = true

/-- Every blocky 1-partition is a blocky 1-cover. -/
theorem IsBlockyPartition.isBlockyCover {A : X → Y → Bool} {r : ℕ} {B : Fin r → X → Y → Bool}
    (h : IsBlockyPartition A B) : IsBlockyCover A B := by
  refine ⟨h.1, fun x y => ?_⟩
  have hsum := h.2 x y
  constructor
  · intro hA
    rw [hA, Bool.toNat_true] at hsum
    by_contra hnone
    push Not at hnone
    have hzero : ∀ i : Fin r, (B i x y).toNat = 0 := fun i => by
      have : B i x y = false := Bool.eq_false_iff.mpr (hnone i)
      simp [this]
    simp [hzero] at hsum
  · rintro ⟨i, hi⟩
    by_contra hA
    have hAf : A x y = false := Bool.eq_false_iff.mpr hA
    rw [hAf, Bool.toNat_false] at hsum
    have hle := Finset.single_le_sum (fun j _ => Nat.zero_le (B j x y).toNat) (Finset.mem_univ i)
    rw [hi, Bool.toNat_true, hsum] at hle
    omega

/-- Equivalence between blocky 1-partition and `Fin r`-indexed sum/disjoint-rectangles form. -/
theorem isBlockyPartition_iff {A : X → Y → Bool} {r : ℕ} {B : Fin r → X → Y → Bool} :
    IsBlockyPartition A B ↔
      (∀ i, IsBlocky (B i)) ∧
        (∀ x y, A x y = true → ∃! i, B i x y = true) ∧
        (∀ x y i, A x y = false → B i x y = false) := by
  constructor
  · intro ⟨hB, hsum⟩
    refine ⟨hB, fun x y hA => ?_, fun x y i hAf => ?_⟩
    · have hs : (∑ i : Fin r, (B i x y).toNat) = 1 := by simpa [hA] using hsum x y
      have hex : ∃ i, B i x y = true := by
        by_contra hn
        push Not at hn
        have h0 : ∀ i, (B i x y).toNat = 0 := fun i => by
          rw [Bool.eq_false_iff.mpr (hn i)]; rfl
        simp [h0] at hs
      obtain ⟨i₀, hi₀⟩ := hex
      refine ⟨i₀, hi₀, fun j hj => ?_⟩
      by_contra hne
      have hsub := Finset.add_sum_erase (Finset.univ : Finset (Fin r))
        (fun i => (B i x y).toNat) (Finset.mem_univ i₀)
      have hmem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩
      have hle2 := Finset.single_le_sum (f := fun i => (B i x y).toNat)
        (fun _ _ => Nat.zero_le _) hmem
      have hi₀_val : (B i₀ x y).toNat = 1 := by simp [hi₀]
      have hj_val : (B j x y).toNat = 1 := by simp [hj]
      omega
    · have hs : (∑ j : Fin r, (B j x y).toNat) = 0 := by simpa [hAf] using hsum x y
      have hle := Finset.single_le_sum (fun j _ => Nat.zero_le (B j x y).toNat)
        (Finset.mem_univ i)
      rw [hs] at hle
      cases hBi : B i x y <;> simp_all
  · rintro ⟨hB, huniq, hfalse⟩
    refine ⟨hB, fun x y => ?_⟩
    cases hA : A x y
    · simp only [Bool.toNat_false]
      exact Finset.sum_eq_zero fun i _ => by rw [hfalse x y i hA]; rfl
    · simp only [Bool.toNat_true]
      obtain ⟨i₀, hi₀, hui⟩ := huniq x y hA
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro j _ hne
        have hjf : B j x y = false := Bool.eq_false_iff.mpr fun hjt => hne (hui j hjt)
        simp [hjf]
      · exact fun h => absurd (Finset.mem_univ i₀) h

/-- **Definition 6 (`χ₁ᴮ`)**: The blocky partition number of `A : X → Y → Bool`, defined as the
minimal `r` such that `A` admits a blocky 1-partition into `r` blocky matrices (or `⊤` if none). -/
noncomputable def blockyPartitionNum (A : X → Y → Bool) : ℕ∞ :=
  ⨅ r : {r : ℕ // ∃ B : Fin r → X → Y → Bool, IsBlockyPartition A B}, (r.1 : ℕ∞)

/-- **Definition 7 (`C₁ᴮ`)**: The blocky cover number of `A : X → Y → Bool`, defined as the
minimal `r` such that `A` admits a blocky 1-cover into `r` blocky matrices (or `⊤` if none). -/
noncomputable def blockyCoverNum (A : X → Y → Bool) : ℕ∞ :=
  ⨅ r : {r : ℕ // ∃ B : Fin r → X → Y → Bool, IsBlockyCover A B}, (r.1 : ℕ∞)

/-- **Definition 7 (`χ₀ᴮ`)**: Blocky 0-partition number of `A`. -/
noncomputable def blockyZeroPartitionNum (A : X → Y → Bool) : ℕ∞ :=
  blockyPartitionNum (fun x y => !A x y)

/-- **Definition 7 (`C₀ᴮ`)**: Blocky 0-cover number of `A`. -/
noncomputable def blockyZeroCoverNum (A : X → Y → Bool) : ℕ∞ :=
  blockyCoverNum (fun x y => !A x y)

/-- Every blocky cover number is at most the blocky partition number. -/
theorem blockyCoverNum_le_blockyPartitionNum (A : X → Y → Bool) :
    blockyCoverNum A ≤ blockyPartitionNum A :=
  ENat.iInf_subtype_natCast_mono (d := id) fun _ ⟨B, hB⟩ => ⟨B, hB.isBlockyCover⟩

private theorem sum_castLE_ite {r s : ℕ} (hsr : s ≤ r) (g : Fin s → ℕ) :
    (∑ i : Fin r, if hi : (i : ℕ) < s then g ⟨i, hi⟩ else 0) = ∑ i : Fin s, g i := by
  symm
  rw [Finset.sum_dite]
  simp only [Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij
    (fun (i : Fin s) _ => ⟨⟨i.1, i.isLt.trans_le hsr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun (i : Fin s) _ (j : Fin s) _ h => Fin.ext (by
      have hv := congrArg (fun x => (x.1 : Fin r).1) h
      simpa using hv))
    (fun (j : {x : Fin r // x ∈ Finset.univ.filter (fun i : Fin r => (i : ℕ) < s)}) _ =>
      ⟨⟨j.1.1, (Finset.mem_filter.mp j.2).2⟩, Finset.mem_univ _,
        Subtype.ext (Fin.ext rfl)⟩)
    (fun _ _ => rfl)

/-- Finite characterization of `blockyPartitionNum A ≤ r`. -/
theorem blockyPartitionNum_le_iff {A : X → Y → Bool} {r : ℕ} :
    blockyPartitionNum A ≤ r ↔
      ∃ B : Fin r → X → Y → Bool, IsBlockyPartition A B := by
  classical
  refine (ENat.iInf_subtype_natCast_le_natCast_iff (d := id)).trans ?_
  constructor
  · rintro ⟨s, ⟨B, hB⟩, hsr⟩
    refine ⟨fun i => if hi : (i : ℕ) < s then B ⟨i, hi⟩ else (fun _ _ => false), ?_, ?_⟩
    · intro i
      by_cases hi : (i : ℕ) < s
      · simp [hi, hB.1]
      · simp [hi, isBlocky_false]
    · intro x y
      rw [← hB.2 x y]
      have hite (i : Fin r) :
          ((if hi : (i : ℕ) < s then B ⟨i, hi⟩ else fun _ _ => false) x y).toNat =
            if hi : (i : ℕ) < s then (B ⟨i, hi⟩ x y).toNat else 0 := by
        split_ifs <;> rfl
      simp_rw [hite]
      exact sum_castLE_ite hsr (fun i => (B i x y).toNat)
  · rintro ⟨B, hB⟩
    exact ⟨r, ⟨B, hB⟩, le_rfl⟩

/-- Finite characterization of `blockyCoverNum A ≤ r`. -/
theorem blockyCoverNum_le_iff {A : X → Y → Bool} {r : ℕ} :
    blockyCoverNum A ≤ r ↔
      ∃ B : Fin r → X → Y → Bool, IsBlockyCover A B := by
  classical
  refine (ENat.iInf_subtype_natCast_le_natCast_iff (d := id)).trans ?_
  constructor
  · rintro ⟨s, ⟨B, hB⟩, hsr⟩
    refine ⟨fun i => if hi : (i : ℕ) < s then B ⟨i, hi⟩ else (fun _ _ => false), ?_, ?_⟩
    · intro i
      by_cases hi : (i : ℕ) < s
      · simp [hi, hB.1]
      · simp [hi, isBlocky_false]
    · intro x y
      rw [hB.2 x y]
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨Fin.castLE hsr j, by simp [j.isLt, hj]⟩
      · rintro ⟨i, hi⟩
        by_cases hi' : (i : ℕ) < s
        · exact ⟨⟨i, hi'⟩, by simpa [hi'] using hi⟩
        · simp [hi'] at hi
  · rintro ⟨B, hB⟩
    exact ⟨r, ⟨B, hB⟩, le_rfl⟩

/-- Lower-bound characterization for `blockyPartitionNum`. -/
theorem le_blockyPartitionNum_iff {A : X → Y → Bool} {c : ℕ∞} :
    c ≤ blockyPartitionNum A ↔
      ∀ r (B : Fin r → X → Y → Bool), IsBlockyPartition A B → c ≤ r :=
  (ENat.le_iInf_subtype_natCast_iff (d := id)).trans
    ⟨fun h r B hB => h r ⟨B, hB⟩, fun h r ⟨B, hB⟩ => h r B hB⟩

/-- Lower-bound characterization for `blockyCoverNum`. -/
theorem le_blockyCoverNum_iff {A : X → Y → Bool} {c : ℕ∞} :
    c ≤ blockyCoverNum A ↔
      ∀ r (B : Fin r → X → Y → Bool), IsBlockyCover A B → c ≤ r :=
  (ENat.le_iInf_subtype_natCast_iff (d := id)).trans
    ⟨fun h r B hB => h r ⟨B, hB⟩, fun h r ⟨B, hB⟩ => h r B hB⟩

/-- Any Boolean matrix on a finite domain has a finite blocky partition (by singleton rectangles),
and hence a finite blocky cover. -/
theorem blockyPartitionNum_lt_top [Finite X] [Finite Y] (A : X → Y → Bool) :
    blockyPartitionNum A < ⊤ := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let e := Fintype.equivFin (X × Y)
  let r := Fintype.card (X × Y)
  let B : Fin r → X → Y → Bool := fun i x y =>
    if A x y then decide (x = (e.symm i).1 ∧ y = (e.symm i).2) else false
  have hpart : IsBlockyPartition A B := by
    refine ⟨fun i => ?_, fun x y => ?_⟩
    · rw [isBlocky_iff_difunctional]
      intro x x' y y' h1 h2 h3
      have h1' : A x y = true ∧ x = (e.symm i).1 ∧ y = (e.symm i).2 := by
        by_cases hA : A x y = true
        · simpa [B, hA] using h1
        · simp [B, hA] at h1
      have h2' : A x y' = true ∧ x = (e.symm i).1 ∧ y' = (e.symm i).2 := by
        by_cases hA : A x y' = true
        · simpa [B, hA] using h2
        · simp [B, hA] at h2
      have h3' : A x' y' = true ∧ x' = (e.symm i).1 ∧ y' = (e.symm i).2 := by
        by_cases hA : A x' y' = true
        · simpa [B, hA] using h3
        · simp [B, hA] at h3
      have hxx : x = x' := h1'.2.1.trans h3'.2.1.symm
      have hyy : y = y' := h1'.2.2.trans h2'.2.2.symm
      subst hxx hyy
      simp only [B, h1'.1, ↓reduceIte, decide_eq_true_eq]
      exact h1'.2
    · cases hA : A x y
      · simp [B, hA]
      · simp only [B, hA, ↓reduceIte, Bool.toNat_true]
        rw [Finset.sum_eq_single (e (x, y))]
        · simp
        · intro j _ hj
          have hne : e.symm j ≠ (x, y) := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
          have : ¬(x = (e.symm j).1 ∧ y = (e.symm j).2) := fun ⟨h1, h2⟩ =>
            hne (Prod.ext h1.symm h2.symm)
          simp [this]
        · exact fun h => absurd (Finset.mem_univ _) h
  exact (ENat.iInf_subtype_natCast_le (d := id)
    (w := r) (P := fun n => ∃ B' : Fin n → X → Y → Bool, IsBlockyPartition A B')
    ⟨B, hpart⟩).trans_lt (ENat.natCast_lt_top r)

/-- Any Boolean matrix on a finite domain has a finite blocky cover number. -/
theorem blockyCoverNum_lt_top [Finite X] [Finite Y] (A : X → Y → Bool) :
    blockyCoverNum A < ⊤ :=
  (blockyCoverNum_le_blockyPartitionNum A).trans_lt (blockyPartitionNum_lt_top A)

/-- Existence of an optimal finite blocky 1-partition. -/
theorem exists_blockyPartitionNum [Finite X] [Finite Y] (A : X → Y → Bool) :
    ∃ (r : ℕ) (B : Fin r → X → Y → Bool),
      IsBlockyPartition A B ∧ (r : ℕ∞) = blockyPartitionNum A := by
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (blockyPartitionNum_lt_top A).ne
  have hle : blockyPartitionNum A ≤ r := hr.symm.le
  obtain ⟨B, hB⟩ := blockyPartitionNum_le_iff.mp hle
  exact ⟨r, B, hB, hr⟩

/-- Existence of an optimal finite blocky 1-cover. -/
theorem exists_blockyCoverNum [Finite X] [Finite Y] (A : X → Y → Bool) :
    ∃ (r : ℕ) (B : Fin r → X → Y → Bool),
      IsBlockyCover A B ∧ (r : ℕ∞) = blockyCoverNum A := by
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (blockyCoverNum_lt_top A).ne
  have hle : blockyCoverNum A ≤ r := hr.symm.le
  obtain ⟨B, hB⟩ := blockyCoverNum_le_iff.mp hle
  exact ⟨r, B, hB, hr⟩

/-- Monotonicity of blocky partition number under input pullbacks (Lemma 16 spirit). -/
theorem blockyPartitionNum_comap_le {X' Y' : Type*} (A : X → Y → Bool)
    (a : X' → X) (b : Y' → Y) :
    blockyPartitionNum (fun x' y' => A (a x') (b y')) ≤ blockyPartitionNum A := by
  refine le_iInf fun r => ?_
  obtain ⟨B, hB⟩ := r.2
  refine ENat.iInf_subtype_natCast_le (d := id)
    (w := r.1) (P := fun n => ∃ B' : Fin n → X' → Y' → Bool,
      IsBlockyPartition (fun x' y' => A (a x') (b y')) B') ?_
  exact ⟨fun i x' y' => B i (a x') (b y'),
    ⟨fun i => (hB.1 i).comap a b, fun x' y' => hB.2 (a x') (b y')⟩⟩

/-- Monotonicity of blocky cover number under input pullbacks (Lemma 16 spirit). -/
theorem blockyCoverNum_comap_le {X' Y' : Type*} (A : X → Y → Bool)
    (a : X' → X) (b : Y' → Y) :
    blockyCoverNum (fun x' y' => A (a x') (b y')) ≤ blockyCoverNum A := by
  refine le_iInf fun r => ?_
  obtain ⟨B, hB⟩ := r.2
  refine ENat.iInf_subtype_natCast_le (d := id)
    (w := r.1) (P := fun n => ∃ B' : Fin n → X' → Y' → Bool,
      IsBlockyCover (fun x' y' => A (a x') (b y')) B') ?_
  exact ⟨fun i x' y' => B i (a x') (b y'),
    ⟨fun i => (hB.1 i).comap a b, fun x' y' => hB.2 (a x') (b y')⟩⟩

end BlockyCoversAndPartitions

section EqualityProtocols

variable {X Y Z : Type*}

/-- **Definition 11 (`P^{EQcc}` protocol)**: a decision tree where each internal node queries the
Equality oracle on Alice's locally computed value `fX x` and Bob's locally computed value
`fY y` in `Option (X ⊕ Y)`, branching to `ifFalse` (when unequal) or `ifTrue` (when equal). -/
inductive EqProtocol (X Y Z : Type*) where
  | output (z : Z)
  | query (fX : X → Option (X ⊕ Y)) (fY : Y → Option (X ⊕ Y))
      (ifFalse ifTrue : EqProtocol X Y Z)

namespace EqProtocol

/-- Classical Boolean outcome of an equality query `fX x = fY y`. -/
@[expose] noncomputable def eqBit (fX : X → Option (X ⊕ Y)) (fY : Y → Option (X ⊕ Y))
    (x : X) (y : Y) : Bool :=
  by classical exact decide (fX x = fY y)

@[simp] theorem eqBit_eq_true_iff (fX : X → Option (X ⊕ Y)) (fY : Y → Option (X ⊕ Y))
    (x : X) (y : Y) : eqBit fX fY x y = true ↔ fX x = fY y := by
  classical simp [eqBit]

@[simp] theorem eqBit_eq_false_iff (fX : X → Option (X ⊕ Y)) (fY : Y → Option (X ⊕ Y))
    (x : X) (y : Y) : eqBit fX fY x y = false ↔ fX x ≠ fY y := by
  rw [Bool.eq_false_iff, ne_eq, eqBit_eq_true_iff]

/-- Execute a `P^{EQcc}` decision tree on `(x, y)`. -/
@[expose] noncomputable def run : EqProtocol X Y Z → X → Y → Z
  | output z, _, _ => z
  | query fX fY p₀ p₁, x, y => cond (eqBit fX fY x y) (p₁.run x y) (p₀.run x y)

/-- Depth (cost) of a `P^{EQcc}` protocol tree (Definition 11). -/
@[expose] def depth : EqProtocol X Y Z → ℕ
  | output _ => 0
  | query _ _ p₀ p₁ => max p₀.depth p₁.depth + 1

/-- Number of leaves of an `EqProtocol`. -/
@[expose] def leafCount : EqProtocol X Y Z → ℕ
  | output _ => 1
  | query _ _ p₀ p₁ => p₀.leafCount + p₁.leafCount

@[simp] theorem run_output (z : Z) (x : X) (y : Y) :
    (output z : EqProtocol X Y Z).run x y = z := rfl

@[simp] theorem run_query (fX : X → Option (X ⊕ Y)) (fY : Y → Option (X ⊕ Y))
    (p₀ p₁ : EqProtocol X Y Z) (x : X) (y : Y) :
    (query fX fY p₀ p₁).run x y = cond (eqBit fX fY x y) (p₁.run x y) (p₀.run x y) := rfl

@[simp] theorem depth_output (z : Z) : (output z : EqProtocol X Y Z).depth = 0 := rfl

@[simp] theorem depth_query (fX : X → Option (X ⊕ Y)) (fY : Y → Option (X ⊕ Y))
    (p₀ p₁ : EqProtocol X Y Z) :
    (query fX fY p₀ p₁).depth = max p₀.depth p₁.depth + 1 := rfl

@[simp] theorem leafCount_output (z : Z) : (output z : EqProtocol X Y Z).leafCount = 1 := rfl

@[simp] theorem leafCount_query (fX : X → Option (X ⊕ Y)) (fY : Y → Option (X ⊕ Y))
    (p₀ p₁ : EqProtocol X Y Z) :
    (query fX fY p₀ p₁).leafCount = p₀.leafCount + p₁.leafCount := rfl

/-- An `EqProtocol` of depth `d` has at most `2 ^ d` leaves. -/
theorem leafCount_le_two_pow_depth (p : EqProtocol X Y Z) : p.leafCount ≤ 2 ^ p.depth := by
  induction p with
  | output _ => simp
  | query _ _ p₀ p₁ ih₀ ih₁ => exact Nat.add_le_two_pow_max_succ ih₀ ih₁

/-- Map a depth-1 equality query returning its output (Definition 9 & Definition 14). -/
@[expose] def singleQuery (fX : X → Option (X ⊕ Y)) (fY : Y → Option (X ⊕ Y)) :
    EqProtocol X Y Bool :=
  query fX fY (output false) (output true)

@[simp] theorem run_singleQuery (fX : X → Option (X ⊕ Y)) (fY : Y → Option (X ⊕ Y))
    (x : X) (y : Y) :
    (singleQuery fX fY).run x y = eqBit fX fY x y := by
  dsimp only [singleQuery]
  rw [run_query, run_output, run_output]
  cases eqBit fX fY x y <;> rfl

@[simp] theorem depth_singleQuery (fX : X → Option (X ⊕ Y)) (fY : Y → Option (X ⊕ Y)) :
    (singleQuery fX fY).depth = 1 := rfl

/-- Any ordinary deterministic `Protocol` can be simulated with the same depth by an `EqProtocol`:
Alice or Bob tests their next message bit against `none` using `some (Sum.inl x)` or
`some (Sum.inr y)`. -/
@[expose] def ofProtocol : Protocol X Y Z → EqProtocol X Y Z
  | .output z => output z
  | .alice send p₀ p₁ =>
      query (fun x => if send x then none else some (Sum.inl x))
        (fun _ => none) (ofProtocol p₀) (ofProtocol p₁)
  | .bob send p₀ p₁ =>
      query (fun _ => none)
        (fun y => if send y then none else some (Sum.inr y))
        (ofProtocol p₀) (ofProtocol p₁)

@[simp] theorem run_ofProtocol (p : Protocol X Y Z) (x : X) (y : Y) :
    (ofProtocol p).run x y = p.run x y := by
  induction p with
  | output z => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
      cases hs : send x <;> simp [ofProtocol, hs, ih₀, ih₁]
  | bob send p₀ p₁ ih₀ ih₁ =>
      cases hs : send y <;> simp [ofProtocol, hs, ih₀, ih₁]

@[simp] theorem depth_ofProtocol (p : Protocol X Y Z) : (ofProtocol p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ p₀ p₁ ih₀ ih₁ | bob _ p₀ p₁ ih₀ ih₁ => simp [ofProtocol, ih₀, ih₁]

/-- Numbering of leaves of an `EqProtocol`, left-to-right. -/
@[expose] noncomputable def leaf : (p : EqProtocol X Y Z) → X → Y → Fin p.leafCount
  | output _, _, _ => ⟨0, Nat.zero_lt_one⟩
  | query fX fY p₀ p₁, x, y =>
      cond (eqBit fX fY x y)
        (Fin.natAdd p₀.leafCount (p₁.leaf x y))
        (Fin.castAdd p₁.leafCount (p₀.leaf x y))

@[simp] theorem leaf_output (z : Z) (x : X) (y : Y) :
    (output z : EqProtocol X Y Z).leaf x y = ⟨0, Nat.zero_lt_one⟩ := rfl

@[simp] theorem leaf_query (fX : X → Option (X ⊕ Y)) (fY : Y → Option (X ⊕ Y))
    (p₀ p₁ : EqProtocol X Y Z) (x : X) (y : Y) :
    (query fX fY p₀ p₁).leaf x y =
      cond (eqBit fX fY x y)
        (Fin.natAdd p₀.leafCount (p₁.leaf x y))
        (Fin.castAdd p₁.leafCount (p₀.leaf x y)) := rfl

/-- Output label of each leaf of an `EqProtocol`. -/
@[expose] def leafOutput : (p : EqProtocol X Y Z) → Fin p.leafCount → Z
  | output z => fun _ => z
  | query _ _ p₀ p₁ => Fin.append p₀.leafOutput p₁.leafOutput

/-- Boolean reachability indicator for leaf `i` of `p`: `leafReach p i x y = true` iff
`p.leaf x y = i`. -/
@[expose] noncomputable def leafReach : (p : EqProtocol X Y Z) → Fin p.leafCount → X → Y → Bool
  | output _ => fun _ _ _ => true
  | query fX fY p₀ p₁ =>
      Fin.append
        (fun i x y => !eqBit fX fY x y && p₀.leafReach i x y)
        (fun i x y => eqBit fX fY x y && p₁.leafReach i x y)

@[simp] theorem leafReach_output (z : Z) (i : Fin (output z : EqProtocol X Y Z).leafCount)
    (x : X) (y : Y) : (output z : EqProtocol X Y Z).leafReach i x y = true := rfl

@[simp] theorem leafReach_query_castAdd (fX : X → Option (X ⊕ Y)) (fY : Y → Option (X ⊕ Y))
    (p₀ p₁ : EqProtocol X Y Z) (i : Fin p₀.leafCount) (x : X) (y : Y) :
    (query fX fY p₀ p₁).leafReach (Fin.castAdd p₁.leafCount i) x y =
      (!eqBit fX fY x y && p₀.leafReach i x y) := by
  exact congrFun (congrFun (Fin.append_left
    (fun j x y => !eqBit fX fY x y && p₀.leafReach j x y)
    (fun j x y => eqBit fX fY x y && p₁.leafReach j x y) i) x) y

@[simp] theorem leafReach_query_natAdd (fX : X → Option (X ⊕ Y)) (fY : Y → Option (X ⊕ Y))
    (p₀ p₁ : EqProtocol X Y Z) (i : Fin p₁.leafCount) (x : X) (y : Y) :
    (query fX fY p₀ p₁).leafReach (Fin.natAdd p₀.leafCount i) x y =
      (eqBit fX fY x y && p₁.leafReach i x y) := by
  exact congrFun (congrFun (Fin.append_right
    (fun j x y => !eqBit fX fY x y && p₀.leafReach j x y)
    (fun j x y => eqBit fX fY x y && p₁.leafReach j x y) i) x) y

/-- Leaf reachability agrees with leaf indexing. -/
theorem leafReach_eq_true_iff (p : EqProtocol X Y Z) (i : Fin p.leafCount) (x : X) (y : Y) :
    p.leafReach i x y = true ↔ p.leaf x y = i := by
  induction p with
  | output z =>
      have hss : Subsingleton (Fin (output z : EqProtocol X Y Z).leafCount) :=
        ⟨fun a b => Fin.ext (by
          have ha := a.isLt
          have hb := b.isLt
          simp only [leafCount_output] at ha hb
          omega)⟩
      simp only [leafReach_output, true_iff]
      exact Subsingleton.elim _ _
  | query fX fY p₀ p₁ ih₀ ih₁ =>
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [leafReach_query_castAdd, leaf_query]
        cases eqBit fX fY x y
        · simp [ih₀, Fin.castAdd_inj]
        · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, Bool.cond_true, false_iff]
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          have hi := i.isLt
          omega
      · rw [leafReach_query_natAdd, leaf_query]
        cases eqBit fX fY x y
        · simp only [Bool.false_and, Bool.false_eq_true, Bool.cond_false, false_iff]
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
          have h0 := (p₀.leaf x y).isLt
          omega
        · simp [ih₁, Fin.natAdd_inj]

/-- `p.run x y` equals the output label at leaf `p.leaf x y`. -/
theorem run_eq_leafOutput_leaf (p : EqProtocol X Y Z) (x : X) (y : Y) :
    p.run x y = p.leafOutput (p.leaf x y) := by
  induction p with
  | output z => rfl
  | query fX fY p₀ p₁ ih₀ ih₁ =>
      rw [run_query, leaf_query]
      cases hq : eqBit fX fY x y
      · simp [leafOutput, ih₀]
      · simp [leafOutput, ih₁]

/-- Express a leaf reachability matrix `leafReach p i` as an entrywise conjunction of `l ≤ p.depth`
matrices that are blocky or complements of blocky matrices. -/
theorem exists_leafReach_eq_prod_blocky (p : EqProtocol X Y Z) (i : Fin p.leafCount) :
    ∃ (l : ℕ) (B : Fin l → X → Y → Bool) (pos : Fin l → Bool),
      l ≤ p.depth ∧ (∀ k, IsBlocky (B k)) ∧
        ∀ x y, p.leafReach i x y = true ↔
          ∀ k, B k x y = pos k := by
  induction p with
  | output z =>
      exact ⟨0, Fin.elim0, Fin.elim0, le_rfl, fun k => k.elim0, fun _ _ => by simp⟩
  | query fX fY p₀ p₁ ih₀ ih₁ =>
      have hB_root : IsBlocky (fun x y => eqBit fX fY x y) :=
        ⟨fX, fY, fun x y => eqBit_eq_true_iff fX fY x y⟩
      refine Fin.addCases (fun i₀ => ?_) (fun i₁ => ?_) i
      · obtain ⟨l, B, pos, hl, hB, hiff⟩ := ih₀ i₀
        refine ⟨l + 1, Fin.cons (fun x y => eqBit fX fY x y) B, Fin.cons false pos,
          by simp; omega, Fin.cases hB_root hB, fun x y => ?_⟩
        rw [leafReach_query_castAdd]
        simp only [Bool.and_eq_true, Bool.not_eq_true',
          Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
        rw [hiff]
      · obtain ⟨l, B, pos, hl, hB, hiff⟩ := ih₁ i₁
        refine ⟨l + 1, Fin.cons (fun x y => eqBit fX fY x y) B, Fin.cons true pos,
          by simp; omega, Fin.cases hB_root hB, fun x y => ?_⟩
        rw [leafReach_query_natAdd]
        simp only [Bool.and_eq_true, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
        rw [hiff]

end EqProtocol

/-- Deterministic communication complexity with an Equality oracle `P^{EQcc}(F)` (Definition 11). -/
@[expose] noncomputable def pEqComplexity {X Y Z : Type*} (F : X → Y → Z) : ℕ∞ :=
  ⨅ p : {p : EqProtocol X Y Z // p.run = F}, (p.1.depth : ℕ∞)

/-- Any `EqProtocol` computing `F` upper-bounds `pEqComplexity F`. -/
theorem pEqComplexity_le_depth {X Y Z : Type*} {F : X → Y → Z} {p : EqProtocol X Y Z}
    (hp : p.run = F) : pEqComplexity F ≤ p.depth :=
  iInf_le (fun p : {p : EqProtocol X Y Z // p.run = F} => (p.1.depth : ℕ∞)) ⟨p, hp⟩

/-- Finite characterization of `pEqComplexity F ≤ d`. -/
theorem pEqComplexity_le_iff {X Y Z : Type*} {F : X → Y → Z} {d : ℕ} :
    pEqComplexity F ≤ d ↔ ∃ p : EqProtocol X Y Z, p.run = F ∧ p.depth ≤ d :=
  ENat.iInf_subtype_natCast_le_natCast_iff (d := EqProtocol.depth)

/-- Deterministic communication complexity with an Equality oracle is at most ordinary deterministic
communication complexity. -/
theorem pEqComplexity_le_ecomplexityFun {X Y Z : Type*} (F : X → Y → Z) :
    pEqComplexity F ≤ Protocol.ecomplexityFun F := by
  refine Protocol.le_ecomplexityFun_iff.mpr fun p hp => ?_
  have hrun : (EqProtocol.ofProtocol p).run = F := by
    ext x y
    rw [EqProtocol.run_ofProtocol, hp]
  exact (pEqComplexity_le_depth hrun).trans_eq (congrArg Nat.cast (EqProtocol.depth_ofProtocol p))

/-- **Definitions 12 and 13**: An `NP^{EQcc}` protocol of cost `m + d` is a collection of `2^m`
`EqProtocol`s of depth at most `d` computing `F(x,y) = ∃ w, (tree w).run x y = true`. -/
structure NondetEqProtocol (X Y : Type*) where
  /-- Number of nondeterministic witness bits `m`. -/
  witnessBits : ℕ
  /-- Depth bound `d` for each constituent Equality-oracle decision tree. -/
  depthBound : ℕ
  /-- Family of `2 ^ witnessBits` Equality-oracle decision trees. -/
  trees : BitString witnessBits → EqProtocol X Y Bool
  /-- Depth bound certificate for every witness `w`. -/
  depth_le : ∀ w, (trees w).depth ≤ depthBound

namespace NondetEqProtocol

variable {X Y : Type*}

/-- Output of a `NondetEqProtocol` (OR of the constituent `EqProtocol`s). -/
noncomputable def run (π : NondetEqProtocol X Y) (x : X) (y : Y) : Bool :=
  by classical exact decide (∃ w, (π.trees w).run x y = true)

/-- Acceptance condition for a `NondetEqProtocol`. -/
theorem run_eq_true_iff (π : NondetEqProtocol X Y) (x : X) (y : Y) :
    π.run x y = true ↔ ∃ w, (π.trees w).run x y = true := by
  classical
  simp [run]

/-- Total communication cost `m + d` (Definitions 12 and 13). -/
@[expose] def cost (π : NondetEqProtocol X Y) : ℕ :=
  π.witnessBits + π.depthBound

/-- Unambiguity condition (Definition 13): supports of constituent trees are pairwise disjoint. -/
@[expose] def IsUnambiguous (π : NondetEqProtocol X Y) : Prop :=
  ∀ w₁ w₂ x y, (π.trees w₁).run x y = true → (π.trees w₂).run x y = true → w₁ = w₂

end NondetEqProtocol

/-- **Definition 12**: `NP^{EQcc}(F)`, minimum cost `m + d` of a `NondetEqProtocol`
computing `F`. -/
@[expose] noncomputable def npEqComplexity {X Y : Type*} (F : X → Y → Bool) : ℕ∞ :=
  ⨅ π : {π : NondetEqProtocol X Y // π.run = F}, (π.1.cost : ℕ∞)

/-- **Definition 13**: `UP^{EQcc}(F)`, the minimum cost `m + d` of an unambiguous
`NondetEqProtocol` computing `F`. -/
@[expose] noncomputable def upEqComplexity {X Y : Type*} (F : X → Y → Bool) : ℕ∞ :=
  ⨅ π : {π : NondetEqProtocol X Y // π.IsUnambiguous ∧ π.run = F}, (π.1.cost : ℕ∞)

/-- **Definition 14**: Many-one Equality-oracle protocol (`∃·EQ^{cc}` or `U·EQ^{cc}`): a collection
of `2^m` single-query Equality protocols of depth `1` (total cost `m + 1`). -/
structure ManyOneEqProtocol (X Y : Type*) where
  /-- Number of witness bits `m`. -/
  witnessBits : ℕ
  /-- Alice's map from witness and input to `Option (X ⊕ Y)`. -/
  fX : BitString witnessBits → X → Option (X ⊕ Y)
  /-- Bob's map from witness and input to `Option (X ⊕ Y)`. -/
  fY : BitString witnessBits → Y → Option (X ⊕ Y)

namespace ManyOneEqProtocol

variable {X Y : Type*}

/-- Embed into a `NondetEqProtocol` with `depthBound = 1` and single-query constituent trees. -/
@[expose] def toNondetEqProtocol (π : ManyOneEqProtocol X Y) : NondetEqProtocol X Y where
  witnessBits := π.witnessBits
  depthBound := 1
  trees w := EqProtocol.singleQuery (π.fX w) (π.fY w)
  depth_le _ := (EqProtocol.depth_singleQuery _ _).le

/-- Output of a `ManyOneEqProtocol` (OR of the single-query Equality checks). -/
@[expose] noncomputable def run (π : ManyOneEqProtocol X Y) (x : X) (y : Y) : Bool :=
  π.toNondetEqProtocol.run x y

/-- Acceptance condition for a `ManyOneEqProtocol`. -/
theorem run_eq_true_iff (π : ManyOneEqProtocol X Y) (x : X) (y : Y) :
    π.run x y = true ↔ ∃ w, π.fX w x = π.fY w y := by
  simp only [run, NondetEqProtocol.run_eq_true_iff, toNondetEqProtocol, EqProtocol.run_singleQuery,
    EqProtocol.eqBit_eq_true_iff]

/-- Cost `m + 1` of a `ManyOneEqProtocol` under Definitions 12–14. -/
@[expose] def cost (π : ManyOneEqProtocol X Y) : ℕ :=
  π.witnessBits + 1

/-- Equation lemma for `ManyOneEqProtocol.cost`. -/
theorem cost_eq (π : ManyOneEqProtocol X Y) : π.cost = π.witnessBits + 1 := rfl

/-- `toNondetEqProtocol` preserves cost. -/
@[simp] theorem toNondetEqProtocol_cost (π : ManyOneEqProtocol X Y) :
    π.toNondetEqProtocol.cost = π.cost := rfl

/-- Unambiguity for a `ManyOneEqProtocol`: at most one witness satisfies the Equality query. -/
@[expose] def IsUnambiguous (π : ManyOneEqProtocol X Y) : Prop :=
  ∀ w₁ w₂ x y, π.fX w₁ x = π.fY w₁ y → π.fX w₂ x = π.fY w₂ y → w₁ = w₂

/-- Unambiguity of `π` agrees with unambiguity of `π.toNondetEqProtocol`. -/
theorem isUnambiguous_iff_toNondetEqProtocol (π : ManyOneEqProtocol X Y) :
    π.IsUnambiguous ↔ π.toNondetEqProtocol.IsUnambiguous := by
  simp only [IsUnambiguous, NondetEqProtocol.IsUnambiguous, toNondetEqProtocol,
    EqProtocol.run_singleQuery, EqProtocol.eqBit_eq_true_iff]

end ManyOneEqProtocol

/-- **Definition 14 (`∃·EQ^{cc}(F)`)**: minimum cost `m + 1` of a `ManyOneEqProtocol` for `F`. -/
@[expose] noncomputable def existsEqComplexity {X Y : Type*} (F : X → Y → Bool) : ℕ∞ :=
  ⨅ π : {π : ManyOneEqProtocol X Y // π.run = F}, (π.1.cost : ℕ∞)

/-- **Definition 14 (`U·EQ^{cc}(F)`)**: minimum cost `m + 1` of an unambiguous `ManyOneEqProtocol`
computing `F`. -/
@[expose] noncomputable def uEqComplexity {X Y : Type*} (F : X → Y → Bool) : ℕ∞ :=
  ⨅ π : {π : ManyOneEqProtocol X Y // π.IsUnambiguous ∧ π.run = F}, (π.1.cost : ℕ∞)

/-- Inclusion inequality `UP^{EQcc}(F) ≤ U·EQ^{cc}(F)`. -/
theorem upEqComplexity_le_uEqComplexity {X Y : Type*} (F : X → Y → Bool) :
    upEqComplexity F ≤ uEqComplexity F := by
  refine le_iInf fun π => ?_
  have hpi : π.1.toNondetEqProtocol.IsUnambiguous ∧ π.1.toNondetEqProtocol.run = F :=
    ⟨(ManyOneEqProtocol.isUnambiguous_iff_toNondetEqProtocol π.1).mp π.2.1, π.2.2⟩
  exact iInf_le (fun π' : {π' : NondetEqProtocol X Y // π'.IsUnambiguous ∧ π'.run = F} =>
    (π'.1.cost : ℕ∞)) ⟨π.1.toNondetEqProtocol, hpi⟩

/-- Inclusion inequality `NP^{EQcc}(F) ≤ ∃·EQ^{cc}(F)`. -/
theorem npEqComplexity_le_existsEqComplexity {X Y : Type*} (F : X → Y → Bool) :
    npEqComplexity F ≤ existsEqComplexity F := by
  refine le_iInf fun π => ?_
  exact iInf_le (fun π' : {π' : NondetEqProtocol X Y // π'.run = F} =>
    (π'.1.cost : ℕ∞)) ⟨π.1.toNondetEqProtocol, π.2⟩

/-- Inclusion inequality `NP^{EQcc}(F) ≤ UP^{EQcc}(F)`. -/
theorem npEqComplexity_le_upEqComplexity {X Y : Type*} (F : X → Y → Bool) :
    npEqComplexity F ≤ upEqComplexity F :=
  ENat.iInf_subtype_natCast_mono (d := NondetEqProtocol.cost) fun _ h => h.2

/-- Inclusion inequality `∃·EQ^{cc}(F) ≤ U·EQ^{cc}(F)`. -/
theorem existsEqComplexity_le_uEqComplexity {X Y : Type*} (F : X → Y → Bool) :
    existsEqComplexity F ≤ uEqComplexity F :=
  ENat.iInf_subtype_natCast_mono (d := ManyOneEqProtocol.cost) fun _ h => h.2

/-- **Definition 8 (`UP^{cc}`)**: An unambiguous nondeterministic deterministic-verifier protocol
of cost `m + d`: `2^m` ordinary deterministic protocols `trees w : Protocol X Y Bool` of depth at
most `d` whose `true`-supports are pairwise disjoint. -/
structure UpProtocol (X Y : Type*) where
  /-- Number of witness bits `m`. -/
  witnessBits : ℕ
  /-- Depth bound `d` for each deterministic verifier tree. -/
  depthBound : ℕ
  /-- Family of `2 ^ witnessBits` deterministic verifier protocols. -/
  trees : BitString witnessBits → Protocol X Y Bool
  /-- Depth bound certificate for every witness `w`. -/
  depth_le : ∀ w, (trees w).depth ≤ depthBound
  /-- Unambiguity: at most one witness accepts on each input `(x, y)`. -/
  unambiguous : ∀ w₁ w₂ x y, (trees w₁).run x y = true → (trees w₂).run x y = true → w₁ = w₂

namespace UpProtocol

/-- Total cost `m + d` of a `UpProtocol`. -/
@[expose] def cost {X Y : Type*} (π : UpProtocol X Y) : ℕ :=
  π.witnessBits + π.depthBound

/-- Output of a `UpProtocol`. -/
noncomputable def run {X Y : Type*} (π : UpProtocol X Y) (x : X) (y : Y) : Bool :=
  by classical exact decide (∃ w, (π.trees w).run x y = true)

/-- Acceptance condition for a `UpProtocol`. -/
theorem run_eq_true_iff {X Y : Type*} (π : UpProtocol X Y) (x : X) (y : Y) :
    π.run x y = true ↔ ∃ w, (π.trees w).run x y = true := by
  classical
  simp [run]

end UpProtocol

/-- **Definition 8 (`UP^{cc}(F)`)**: minimum cost `m + d` of an unambiguous `UpProtocol` for `F`. -/
noncomputable def upComplexity {X Y : Type*} (F : X → Y → Bool) : ℕ∞ :=
  ⨅ π : {π : UpProtocol X Y // π.run = F}, (π.1.cost : ℕ∞)

/-- Also `MA^{cc}` (Merlin–Arthur communication): prover sends a `k`-bit witness, and players run a
public-coin verifier of depth at most `r` with error ≤ `1/3` (`∃ w` accepts with prob ≥ 2/3 when
`F x y = true`, and `∀ w` accepts with prob ≤ 1/3 when `F x y = false`). -/
structure MaProtocol (X Y : Type*) where
  /-- Number of Merlin witness bits `k`. -/
  witnessBits : ℕ
  /-- Depth bound `r` for the public-coin Arthur verifier. -/
  verifierDepth : ℕ
  /-- Public-coin verifier indexed by witness `w`. -/
  verifiers : BitString witnessBits → PublicCoin X Y Bool
  /-- Depth bound certificate for each verifier. -/
  depth_le : ∀ w, (verifiers w).depth ≤ verifierDepth

namespace MaProtocol

/-- Total cost `k + r` of a `MaProtocol`. -/
@[expose] def cost {X Y : Type*} (π : MaProtocol X Y) : ℕ :=
  π.witnessBits + π.verifierDepth

/-- Equation lemma for `MaProtocol.cost`. -/
theorem cost_eq {X Y : Type*} (π : MaProtocol X Y) :
    π.cost = π.witnessBits + π.verifierDepth := rfl

/-- Acceptance probability of witness `w` on input `(x, y)`. -/
@[expose] noncomputable def acceptProb {X Y : Type*} (π : MaProtocol X Y)
    (w : BitString π.witnessBits) (x : X) (y : Y) : ℝ :=
  1 - (π.verifiers w).errorProb (fun _ _ b => b = true) x y

/-- Equation lemma for `MaProtocol.acceptProb`. -/
theorem acceptProb_eq {X Y : Type*} (π : MaProtocol X Y) (w : BitString π.witnessBits)
    (x : X) (y : Y) :
    π.acceptProb w x y = 1 - (π.verifiers w).errorProb (fun _ _ b => b = true) x y := rfl

/-- Correctness with standard 1/3 bounded error (completeness ≥ 2/3, soundness ≤ 1/3). -/
@[expose] def Computes {X Y : Type*} (π : MaProtocol X Y) (F : X → Y → Bool) : Prop :=
  ∀ x y, (F x y = true → ∃ w, (2 : ℝ) / 3 ≤ π.acceptProb w x y) ∧
    (F x y = false → ∀ w, π.acceptProb w x y ≤ (1 : ℝ) / 3)

end MaProtocol

/-- **Section 2.1 (`MA^{cc}(F)`)**: Merlin–Arthur communication complexity of `F`. -/
noncomputable def maComplexity {X Y : Type*} (F : X → Y → Bool) : ℕ∞ :=
  ⨅ π : {π : MaProtocol X Y // π.Computes F}, (π.1.cost : ℕ∞)

/-- **Section 2.1 (`coMA^{cc}(F)`)**: `MA^{cc}(¬F)`. -/
@[expose] noncomputable def coMaComplexity {X Y : Type*} (F : X → Y → Bool) : ℕ∞ :=
  maComplexity (fun x y => !F x y)

/-- **Section 2.1 (`coRP^{cc}(F)`)**: minimum cost of a public-coin protocol for `F` with
perfect completeness on `true` (`errorProb = 0` when `F x y = true`) and one-sided error ≤ `1/2`
when `F x y = false`. -/
noncomputable def coRpComplexity {X Y : Type*} (F : X → Y → Bool) : ℕ∞ :=
  ⨅ μ : {μ : PublicCoin X Y Bool //
    ∀ x y, (F x y = true → μ.errorProb (fun _ _ b => b = true) x y = 0) ∧
      (F x y = false → μ.errorProb (fun _ _ b => b = false) x y ≤ 1 / 2)}, μ.1.depth

/-- **Section 2.1 (`BPP^{cc}(F)`)**: public-coin communication complexity with error `1/3`. -/
noncomputable def bppComplexity {X Y : Type*} (F : X → Y → Bool) : ℕ∞ :=
  PublicCoin.ecomplexityFun (1 / 3) F

/-- Upper bound criterion for `maComplexity F ≤ c`. -/
theorem maComplexity_le_iff {X Y : Type*} {F : X → Y → Bool} {c : ℕ} :
    maComplexity F ≤ c ↔ ∃ π : MaProtocol X Y, π.Computes F ∧ π.cost ≤ c :=
  ENat.iInf_subtype_natCast_le_natCast_iff (d := MaProtocol.cost)

/-- Upper bound criterion for `coMaComplexity F ≤ c`. -/
theorem coMaComplexity_le_iff {X Y : Type*} {F : X → Y → Bool} {c : ℕ} :
    coMaComplexity F ≤ c ↔ ∃ π : MaProtocol X Y, π.Computes (fun x y => !F x y) ∧ π.cost ≤ c :=
  maComplexity_le_iff

/-- Any `MaProtocol` computing `F` upper-bounds `maComplexity F`. -/
theorem maComplexity_le_cost {X Y : Type*} {F : X → Y → Bool} {π : MaProtocol X Y}
    (h : π.Computes F) : maComplexity F ≤ π.cost :=
  maComplexity_le_iff.mpr ⟨π, h, le_rfl⟩

/-- Pullback monotonicity of `maComplexity`. -/
theorem maComplexity_comap_le {X Y X' Y' : Type*} (F : X → Y → Bool) (a : X' → X) (b : Y' → Y) :
    maComplexity (fun x' y' => F (a x') (b y')) ≤ maComplexity F := by
  refine le_iInf fun π => ?_
  let π' : MaProtocol X' Y' :=
    { witnessBits := π.1.witnessBits
      verifierDepth := π.1.verifierDepth
      verifiers := fun w => (π.1.verifiers w).map (Protocol.comap a b)
      depth_le := fun w => by
        rw [PublicCoin.depth_le_iff]
        intro q hq
        obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
        rw [Protocol.depth_comap]
        exact (PublicCoin.depth_le_depth hp).trans (π.1.depth_le w) }
  have hcomp : π'.Computes (fun x' y' => F (a x') (b y')) := by
    intro x' y'
    have hacc (w : BitString π.1.witnessBits) :
        π'.acceptProb w x' y' = π.1.acceptProb w (a x') (b y') := by
      dsimp only [MaProtocol.acceptProb, π']
      congr 1
      change (((π.1.verifiers w).map (Protocol.comap a b)).toOuterMeasure
        {p | p.run x' y' ≠ true}).toReal =
        ((π.1.verifiers w).toOuterMeasure {p | p.run (a x') (b y') ≠ true}).toReal
      rw [PMF.toOuterMeasure_map_apply]
      congr 2; ext p; simp [Protocol.run_comap]
    simpa only [hacc] using π.2 (a x') (b y')
  exact (maComplexity_le_cost hcomp).trans_eq rfl

/-- Pullback monotonicity of `coMaComplexity`. -/
theorem coMaComplexity_comap_le {X Y X' Y' : Type*} (F : X → Y → Bool) (a : X' → X) (b : Y' → Y) :
    coMaComplexity (fun x' y' => F (a x') (b y')) ≤ coMaComplexity F :=
  maComplexity_comap_le (fun x y => !F x y) a b

/-- Any valid one-sided `PublicCoin` protocol upper-bounds `coRpComplexity F`. -/
theorem coRpComplexity_le_depth {X Y : Type*} {F : X → Y → Bool} {μ : PublicCoin X Y Bool}
    (hμ : ∀ x y, (F x y = true → μ.errorProb (fun _ _ b => b = true) x y = 0) ∧
      (F x y = false → μ.errorProb (fun _ _ b => b = false) x y ≤ 1 / 2)) :
    coRpComplexity F ≤ μ.depth :=
  iInf_le (fun ν : {ν : PublicCoin X Y Bool //
    ∀ x y, (F x y = true → ν.errorProb (fun _ _ b => b = true) x y = 0) ∧
      (F x y = false → ν.errorProb (fun _ _ b => b = false) x y ≤ 1 / 2)} => ν.1.depth) ⟨μ, hμ⟩

/-- Pullback monotonicity of `coRpComplexity`. -/
theorem coRpComplexity_comap_le {X Y X' Y' : Type*} (F : X → Y → Bool) (a : X' → X) (b : Y' → Y) :
    coRpComplexity (fun x' y' => F (a x') (b y')) ≤ coRpComplexity F := by
  refine le_iInf fun μ => ?_
  let μ' : PublicCoin X' Y' Bool := μ.1.map (Protocol.comap a b)
  have hspec' : ∀ x' y',
      (F (a x') (b y') = true → μ'.errorProb (fun _ _ out => out = true) x' y' = 0) ∧
      (F (a x') (b y') = false → μ'.errorProb (fun _ _ out => out = false) x' y' ≤ 1 / 2) := by
    intro x' y'
    have herr (z : Bool) :
        μ'.errorProb (fun _ _ out => out = z) x' y' =
          μ.1.errorProb (fun _ _ out => out = z) (a x') (b y') := by
      change (μ'.toOuterMeasure {p | p.run x' y' ≠ z}).toReal =
        (μ.1.toOuterMeasure {p | p.run (a x') (b y') ≠ z}).toReal
      rw [PMF.toOuterMeasure_map_apply]
      congr 2; ext p; simp [Protocol.run_comap]
    rw [herr true, herr false]
    exact μ.2 (a x') (b y')
  have hdepth : μ'.depth ≤ μ.1.depth := by
    rw [PublicCoin.depth_le_iff]
    intro q hq
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    rw [Protocol.depth_comap]
    exact PublicCoin.depth_le_depth hp
  exact (coRpComplexity_le_depth hspec').trans hdepth

/-- Any `1/3`-error `PublicCoin` protocol upper-bounds `bppComplexity F`. -/
theorem bppComplexity_le_depth {X Y : Type*} {F : X → Y → Bool} {μ : PublicCoin X Y Bool}
    (hμ : μ.Solves (1 / 3) (fun x y b => F x y = b) Set.univ Set.univ) :
    bppComplexity F ≤ μ.depth :=
  PublicCoin.ecomplexity_le_depth hμ

/-- Negating the output does not increase `bppComplexity`. -/
theorem bppComplexity_not_le {X Y : Type*} (F : X → Y → Bool) :
    bppComplexity (fun x y => !F x y) ≤ bppComplexity F := by
  refine PublicCoin.le_ecomplexity_iff.mpr fun μ hμ => ?_
  let μ' : PublicCoin X Y Bool := μ.map (Protocol.map (!·))
  have hsol : μ'.Solves (1 / 3) (fun x y b => (!F x y) = b) Set.univ Set.univ := by
    intro x _ y _
    have heq : μ'.errorProb (fun x y b => (!F x y) = b) x y =
        μ.errorProb (fun x y b => F x y = b) x y := by
      change (μ'.toOuterMeasure {p | ¬((!F x y) = p.run x y)}).toReal =
        (μ.toOuterMeasure {p | ¬(F x y = p.run x y)}).toReal
      rw [PMF.toOuterMeasure_map_apply]
      congr 2; ext p
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Protocol.run_map]
      cases F x y <;> cases p.run x y <;> decide
    rw [heq]
    exact hμ x trivial y trivial
  have hdepth : μ'.depth ≤ μ.depth := by
    rw [PublicCoin.depth_le_iff]
    intro q hq
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    rw [Protocol.depth_map]
    exact PublicCoin.depth_le_depth hp
  exact (bppComplexity_le_depth hsol).trans hdepth

/-- A `BPP^{cc}` protocol yields a 0-witness `MA^{cc}` protocol of the same cost. -/
theorem maComplexity_le_bppComplexity {X Y : Type*} (F : X → Y → Bool) :
    maComplexity F ≤ bppComplexity F := by
  refine PublicCoin.le_ecomplexity_iff.mpr fun μ hμ => ?_
  by_cases htop : μ.depth = ⊤
  · simp [htop]
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp htop
  let π : MaProtocol X Y :=
    { witnessBits := 0
      verifierDepth := d
      verifiers := fun _ => μ
      depth_le := fun _ => hd.symm.le }
  have hcomp : π.Computes F := by
    intro x y
    have herr := hμ x trivial y trivial
    constructor
    · intro hT
      refine ⟨fun _ => false, ?_⟩
      have heq : μ.errorProb (fun _ _ b => b = true) x y =
          μ.errorProb (fun x y b => F x y = b) x y := by
        simp [PublicCoin.errorProb, Cslib.Probability.PMF.errorProb, hT]
      dsimp only [MaProtocol.acceptProb, π]
      rw [heq]
      linarith
    · intro hF w
      have hcomp_sum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
        {p : Protocol X Y Bool | ¬ (p.run x y = true)}
      have hcompl : ({p : Protocol X Y Bool | ¬ (p.run x y = true)})ᶜ =
          {p : Protocol X Y Bool | ¬ (F x y = p.run x y)} := by
        ext p
        simp [hF]
      rw [hcompl] at hcomp_sum
      have he1 : μ.errorProb (fun _ _ b => b = true) x y =
          (μ.toOuterMeasure {p : Protocol X Y Bool | ¬ (p.run x y = true)}).toReal := rfl
      have he2 : μ.errorProb (fun x y b => F x y = b) x y =
          (μ.toOuterMeasure {p : Protocol X Y Bool | ¬ (F x y = p.run x y)}).toReal := rfl
      dsimp only [MaProtocol.acceptProb, π]
      linarith
  have hle : maComplexity F ≤ (π.cost : ℕ∞) :=
    iInf_le (fun π' : {π' : MaProtocol X Y // π'.Computes F} => (π'.1.cost : ℕ∞)) ⟨π, hcomp⟩
  simpa [MaProtocol.cost, π, hd] using hle

/-- Two independent runs combined by AND amplify `coRP^{cc}` error `≤ 1/2` to `≤ 1/4 ≤ 1/3`,
giving `BPP^{cc}(F) ≤ 2 * coRP^{cc}(F)`. -/
theorem bppComplexity_le_two_mul_coRpComplexity {X Y : Type*} (F : X → Y → Bool) :
    bppComplexity F ≤ 2 * coRpComplexity F := by
  by_cases htop : coRpComplexity F = ⊤
  · simp [htop]
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp htop
  obtain ⟨μ, hμ, hμr⟩ : ∃ (μ : PublicCoin X Y Bool),
      (∀ x y, (F x y = true → μ.errorProb (fun _ _ b => b = true) x y = 0) ∧
        (F x y = false → μ.errorProb (fun _ _ b => b = false) x y ≤ 1 / 2)) ∧
      μ.depth = coRpComplexity F := by
    let P : PublicCoin X Y Bool → Prop := fun μ =>
      ∀ x y, (F x y = true → μ.errorProb (fun _ _ b => b = true) x y = 0) ∧
        (F x y = false → μ.errorProb (fun _ _ b => b = false) x y ≤ 1 / 2)
    have hne : Nonempty {μ : PublicCoin X Y Bool // P μ} := by
      have hne_top : (⨅ μ : {μ : PublicCoin X Y Bool // P μ}, μ.1.depth) ≠ ⊤ := by
        simpa [coRpComplexity, P] using htop
      by_contra hempty
      have hsub : IsEmpty {μ : PublicCoin X Y Bool // P μ} := not_nonempty_iff.mp hempty
      have : (⨅ μ : {μ : PublicCoin X Y Bool // P μ}, μ.1.depth) = ⊤ := iInf_of_empty _
      exact hne_top this
    obtain ⟨⟨μ, hμ⟩, hmin⟩ :=
      ENat.exists_eq_iInf (fun μ : {μ : PublicCoin X Y Bool // P μ} => μ.1.depth)
    exact ⟨μ, hμ, hmin⟩
  have hμtop : μ.depth ≠ ⊤ := by rw [hμr]; exact htop
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hμtop
  let combine : Protocol X Y Bool → Protocol X Y Bool → Protocol X Y Bool :=
    fun p₁ p₂ => p₁.bind fun b₁ => if b₁ then p₂ else Protocol.output false
  let μ2 : PublicCoin X Y Bool := μ.bind fun p₁ => μ.map fun p₂ => combine p₁ p₂
  have hdepth : μ2.depth ≤ ((2 * d : ℕ) : ℕ∞) := by
    rw [PublicCoin.depth_le_iff]
    intro q hq
    rw [PMF.mem_support_bind_iff] at hq
    obtain ⟨p₁, hp₁, hq2⟩ := hq
    rw [PMF.mem_support_map_iff] at hq2
    obtain ⟨p₂, hp₂, rfl⟩ := hq2
    have hd1 : p₁.depth ≤ d := by
      have := PublicCoin.depth_le_depth hp₁
      rw [← hd] at this
      exact_mod_cast this
    have hd2 : p₂.depth ≤ d := by
      have := PublicCoin.depth_le_depth hp₂
      rw [← hd] at this
      exact_mod_cast this
    have hdc : (combine p₁ p₂).depth ≤ d + d := by
      refine (Protocol.depth_bind_le (p := p₁) (q := fun b₁ =>
        if b₁ then p₂ else Protocol.output false) (d := d) fun b₁ => ?_).trans (by omega)
      cases b₁ <;> simp [hd2]
    exact_mod_cast hdc.trans (by omega)
  have hsol : μ2.Solves (1 / 3) (fun x y b => F x y = b) Set.univ Set.univ := by
    intro x _ y _
    have hxspec := hμ x y
    change (μ2.toOuterMeasure {p | ¬ (F x y = p.run x y)}).toReal ≤ 1 / 3
    have hrun (p₁ p₂ : Protocol X Y Bool) :
        (combine p₁ p₂).run x y = (p₁.run x y && p₂.run x y) := by
      rw [show combine p₁ p₂ = p₁.bind fun b₁ => if b₁ then p₂ else Protocol.output false from rfl]
      rw [Protocol.run_bind]
      cases h1 : p₁.run x y <;> simp
    by_cases hF : F x y = true
    · have h0 := hxspec.1 hF
      have h0' : (μ.toOuterMeasure {p | p.run x y ≠ true}).toReal = 0 := h0
      have hm0 : μ.toOuterMeasure {p | p.run x y ≠ true} = 0 := by
        rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _), h0',
          ENNReal.ofReal_zero]
      have hzero : μ2.toOuterMeasure {p | ¬ (F x y = p.run x y)} = 0 := by
        rw [PMF.toOuterMeasure_bind_apply]
        refine tsum_eq_zero_iff.mpr fun p₁ => ?_
        by_cases hp1 : p₁.run x y = true
        · rw [PMF.toOuterMeasure_map_apply]
          have hpre : (combine p₁) ⁻¹' {p | ¬(F x y = p.run x y)} =
              {p₂ | p₂.run x y ≠ true} := by
            ext p₂
            simp [hrun, hp1, hF]
          rw [hpre, hm0, mul_zero]
        · have hsupp : μ p₁ = 0 := by
            by_contra hne
            have hmem : p₁ ∈ {p : Protocol X Y Bool | p.run x y ≠ true} := hp1
            have hp_le : μ p₁ ≤ μ.toOuterMeasure {p | p.run x y ≠ true} := by
              rw [← PMF.toOuterMeasure_apply_singleton]
              exact MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr hmem)
            rw [hm0, nonpos_iff_eq_zero] at hp_le
            exact hne hp_le
          rw [hsupp, zero_mul]
      rw [hzero, ENNReal.toReal_zero]
      norm_num
    · have hFf : F x y = false := Bool.eq_false_iff.mpr hF
      have hhalf := hxspec.2 hFf
      have hhalf' : (μ.toOuterMeasure {p | p.run x y ≠ false}).toReal ≤ 1 / 2 := hhalf
      have hev_le : μ2.toOuterMeasure {p | ¬ (F x y = p.run x y)} =
          μ.toOuterMeasure {p | p.run x y = true} *
            μ.toOuterMeasure {p | p.run x y = true} := by
        rw [PMF.toOuterMeasure_bind_apply]
        have hterm (p₁ : Protocol X Y Bool) :
            μ p₁ * (μ.map (combine p₁)).toOuterMeasure {p | ¬(F x y = p.run x y)} =
              (if p₁.run x y = true then μ p₁ else 0) *
                μ.toOuterMeasure {p | p.run x y = true} := by
          rw [PMF.toOuterMeasure_map_apply]
          by_cases hp1 : p₁.run x y = true
          · have hpre : (combine p₁) ⁻¹' {p | ¬(F x y = p.run x y)} =
                {p₂ | p₂.run x y = true} := by
              ext p₂
              simp [hrun, hp1, hFf]
            rw [hpre, ite_eq_left_iff.mpr (fun h => absurd hp1 h)]
          · have hp1f : p₁.run x y = false := Bool.eq_false_iff.mpr hp1
            have hpre : (combine p₁) ⁻¹' {p | ¬(F x y = p.run x y)} = ∅ := by
              ext p₂
              simp [hrun, hp1f, hFf]
            rw [hpre, MeasureTheory.measure_empty, mul_zero,
              ite_eq_right_iff.mpr (fun h => absurd h hp1), zero_mul]
        simp_rw [hterm, ENNReal.tsum_mul_right]
        congr 1
        rw [PMF.toOuterMeasure_apply]
        refine tsum_congr fun p₁ => ?_
        by_cases hp1 : p₁.run x y = true <;> simp [hp1]
      rw [hev_le, ENNReal.toReal_mul]
      have heqset : {p : Protocol X Y Bool | p.run x y = true} =
          {p : Protocol X Y Bool | p.run x y ≠ false} := by
        ext p; simp
      rw [heqset]
      have hnn : 0 ≤ (μ.toOuterMeasure {p | p.run x y ≠ false}).toReal := ENNReal.toReal_nonneg
      nlinarith
  have hle : bppComplexity F ≤ ((2 * d : ℕ) : ℕ∞) :=
    (PublicCoin.ecomplexity_le_depth hsol).trans hdepth
  have hcast : ((2 * d : ℕ) : ℕ∞) = 2 * coRpComplexity F := by
    rw [← hμr, ← hd]
    push_cast
    rfl
  exact hle.trans_eq hcast

end EqualityProtocols

section ComplexityClasses

/-- A family of two-party Boolean functions `F n : BitString n → BitString n → Bool`.
Matches Section 2.1's `polylog(n)` definition of communication complexity classes
(Babai–Frankl–Simon). -/
abbrev CommProblemFamily : Type := (n : ℕ) → BitString n → BitString n → Bool

/-- A family `F` has `polylog(n)` complexity under measure `M` when there exists `C, k` such that
`M (F n) ≤ C * (Nat.clog 2 (n + 2)) ^ k` for all `n`. -/
@[expose] def InPolylogClass (M : ∀ {n : ℕ}, (BitString n → BitString n → Bool) → ℕ∞) :
    Set CommProblemFamily :=
  {F | ∃ C k : ℕ, ∀ n : ℕ, M (F n) ≤ ((C * (Nat.clog 2 (n + 2)) ^ k : ℕ) : ℕ∞)}

/-- Characterization of membership in `InPolylogClass`. -/
theorem mem_inPolylogClass_iff {M : ∀ {n : ℕ}, (BitString n → BitString n → Bool) → ℕ∞}
    {F : CommProblemFamily} :
    F ∈ InPolylogClass M ↔
      ∃ C k : ℕ, ∀ n : ℕ, M (F n) ≤ ((C * (Nat.clog 2 (n + 2)) ^ k : ℕ) : ℕ∞) := Iff.rfl

/-- `P^{cc}`: deterministic polylogarithmic communication complexity. -/
@[expose] noncomputable def ClassPcc : Set CommProblemFamily :=
  InPolylogClass (fun f => Protocol.ecomplexityFun f)

/-- `coRP^{cc}`: one-sided error polylogarithmic randomized communication complexity. -/
@[expose] noncomputable def ClasscoRPcc : Set CommProblemFamily :=
  InPolylogClass (fun f => coRpComplexity f)

/-- `BPP^{cc}`: bounded-error polylogarithmic randomized communication complexity. -/
@[expose] noncomputable def ClassBPPcc : Set CommProblemFamily :=
  InPolylogClass (fun f => bppComplexity f)

/-- `MA^{cc}`: Merlin–Arthur polylogarithmic communication complexity. -/
@[expose] noncomputable def ClassMAcc : Set CommProblemFamily :=
  InPolylogClass (fun f => maComplexity f)

/-- `coMA^{cc}`: co-Merlin–Arthur polylogarithmic communication complexity. -/
@[expose] noncomputable def ClasscoMAcc : Set CommProblemFamily :=
  InPolylogClass (fun f => coMaComplexity f)

/-- `P^{EQcc}`: deterministic polylogarithmic communication with an Equality oracle. -/
@[expose] noncomputable def ClassPEQcc : Set CommProblemFamily :=
  InPolylogClass (fun f => pEqComplexity f)

/-- `UP^{EQcc}`: unambiguous nondeterministic polylogarithmic Equality-oracle communication. -/
@[expose] noncomputable def ClassUPEQcc : Set CommProblemFamily :=
  InPolylogClass (fun f => upEqComplexity f)

/-- `coUP^{EQcc}`: complements of `UP^{EQcc}` problems. -/
@[expose] noncomputable def ClasscoUPEQcc : Set CommProblemFamily :=
  {F | (fun n x y => !F n x y) ∈ ClassUPEQcc}

/-- `NP^{EQcc}`: nondeterministic polylogarithmic Equality-oracle communication. -/
@[expose] noncomputable def ClassNPEQcc : Set CommProblemFamily :=
  InPolylogClass (fun f => npEqComplexity f)

/-- `U·EQ^{cc}`: many-one unambiguous polylogarithmic reductions to Equality. -/
@[expose] noncomputable def ClassUEQcc : Set CommProblemFamily :=
  InPolylogClass (fun f => uEqComplexity f)

/-- `∃·EQ^{cc}`: many-one nondeterministic polylogarithmic reductions to Equality. -/
@[expose] noncomputable def ClassExistsEQcc : Set CommProblemFamily :=
  InPolylogClass (fun f => existsEqComplexity f)

/-- Every problem in `BPP^{cc}` lies in `MA^{cc}`. -/
theorem classBPPcc_subset_classMAcc : ClassBPPcc ⊆ ClassMAcc := by
  intro F ⟨C, k, hF⟩
  exact ⟨C, k, fun n => (maComplexity_le_bppComplexity (F n)).trans (hF n)⟩

/-- `BPP^{cc}` is closed under complement and hence contained in `coMA^{cc}`. -/
theorem classBPPcc_subset_classcoMAcc : ClassBPPcc ⊆ ClasscoMAcc := by
  intro F ⟨C, k, hF⟩
  refine ⟨C, k, fun n => ?_⟩
  exact (maComplexity_le_bppComplexity (fun x y => !F n x y)).trans
    ((bppComplexity_not_le (F n)).trans (hF n))

/-- Every problem in `coRP^{cc}` lies in `BPP^{cc}`. -/
theorem classcoRPcc_subset_classBPPcc : ClasscoRPcc ⊆ ClassBPPcc := by
  intro F ⟨C, k, hF⟩
  refine ⟨2 * C, k, fun n => ?_⟩
  have h1 := bppComplexity_le_two_mul_coRpComplexity (F n)
  have h2 : 2 * coRpComplexity (F n) ≤
      2 * ((C * (Nat.clog 2 (n + 2)) ^ k : ℕ) : ℕ∞) := mul_le_mul_right (hF n) 2
  refine h1.trans (h2.trans_eq ?_)
  push_cast
  ring

/-- Every problem in `UP^{EQcc}` lies in `NP^{EQcc}`. -/
theorem classUPEQcc_subset_classNPEQcc : ClassUPEQcc ⊆ ClassNPEQcc := by
  intro F ⟨C, k, hF⟩
  exact ⟨C, k, fun n => (npEqComplexity_le_upEqComplexity (F n)).trans (hF n)⟩

/-- Every problem in `P^{EQcc}` lies in `UP^{EQcc}`. -/
theorem classPEQcc_subset_classUPEQcc : ClassPEQcc ⊆ ClassUPEQcc := by
  intro F ⟨C, k, hF⟩
  refine ⟨C, k, fun n => ?_⟩
  have hle : upEqComplexity (F n) ≤ pEqComplexity (F n) := by
    refine le_iInf fun p => ?_
    let π : NondetEqProtocol (BitString n) (BitString n) :=
      { witnessBits := 0
        depthBound := p.1.depth
        trees := fun _ => p.1
        depth_le := fun _ => le_rfl }
    have hπ : π.IsUnambiguous ∧ π.run = F n := by
      refine ⟨fun w₁ w₂ _ _ _ _ => Subsingleton.elim w₁ w₂, ?_⟩
      ext x y
      simp only [NondetEqProtocol.run, π]
      have hp : p.1.run x y = F n x y := congrFun (congrFun p.2 x) y
      cases hFxy : F n x y
      · simp [hp, hFxy]
      · simp [hp, hFxy]
    exact (iInf_le (fun π' : {π' : NondetEqProtocol (BitString n) (BitString n) //
        π'.IsUnambiguous ∧ π'.run = F n} => (π'.1.cost : ℕ∞)) ⟨π, hπ⟩).trans_eq
      (by simp [π, NondetEqProtocol.cost])
  exact hle.trans (hF n)

end ComplexityClasses

end Papers.lipics_itcs_2023_89
