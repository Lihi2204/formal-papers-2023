module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Criel Merino, Iain Moffatt, Steven Noble,
   "The critical group of a combinatorial map", arXiv:2308.13342,
   https://arxiv.org/abs/2308.13342, DOI: https://doi.org/10.5070/c65365550. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Perm.FirstReturn.Basic
public import Papers.arxiv_2308_13342.MapGraph
public import Papers.arxiv_2308_13342.SkewPivot

import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic
import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Interlace Matrices, Dart Intervals, Submaps, and Partial-Dual Symmetries

Formalization of the interlace matrix `A(G, T)` of a directed combinatorial map (`\label{sadbh}`),
its signed dart-interval characterization, induced submap principal submatrix identity
(`\label{prop:submap}`), partial-dual compatibility (`\label{lem:dualtree}`), and edge-direction
and surface-orientation reversal symmetries from Criel Merino, Iain Moffatt, and Steven Noble,
*The critical group of a combinatorial map* (`arXiv:2308.13342v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.13342».interlaceEntry`,
  `Papers.«arxiv-2308.13342».interlaceMatrix`,
  `Papers.«arxiv-2308.13342».bouquetInterlaceMatrix`,
  `Papers.«arxiv-2308.13342».AreInterlacedIn`,
  `Papers.«arxiv-2308.13342».AreInterlacedEdges`,
  `Papers.«arxiv-2308.13342».dartInterval`: interlace matrix, interlacing predicate, and
  cyclic dart-interval characterization (`interlaceEntry_eq_dartInterval_diff`).
* `Papers.«arxiv-2308.13342».bouquetInterlaceMatrix_submap_eq`,
  `Papers.«arxiv-2308.13342».bouquetInterlaceMatrix_partialDual`,
  `Papers.«arxiv-2308.13342».interlaceMatrix_reverseEdges`,
  `Papers.«arxiv-2308.13342».bouquetInterlaceMatrix_mirrorMap`,
  `Papers.«arxiv-2308.13342».interlaceMatrix_mirrorMap`: submap, partial-dual, direction
  reversal, and surface-orientation reversal formulas.

## Source correspondence

* `AAM_arxiv.tex`:
  * `\label{sadbh}` -> `interlaceEntry`, `interlaceMatrix`, `bouquetInterlaceMatrix`
  * `\label{prop:submap}` -> `bouquetInterlaceMatrix_submap_eq`
  * `\label{lem:dualtree}` -> `bouquetInterlaceMatrix_partialDual`
-/

public section

open scoped Matrix

namespace Papers.arxiv_2308_13342

open Equiv

universe u

/-! ### 1. Interlace entry, interlacing predicate, and dart-interval characterization -/

private lemma permFirstReturn_congr_dec {D : Type*} [Finite D] (τ : Equiv.Perm D)
    (p : D → Prop) (i₁ i₂ : DecidablePred p) :
    @Equiv.Perm.firstReturn D _ τ p i₁ = @Equiv.Perm.firstReturn D _ τ p i₂ := by
  ext x
  simp only [Equiv.Perm.coe_firstReturn_apply]
  have ht : @Equiv.Perm.firstReturnTime D _ τ p i₁ x =
      @Equiv.Perm.firstReturnTime D _ τ p i₂ x := by
    rw [@Equiv.Perm.firstReturnTime_eq_iff D _ τ p i₁]
    exact (@Equiv.Perm.firstReturnTime_eq_iff D _ τ p i₂ x _).mp rfl
  rw [ht]

private lemma firstReturn_compl_singleton {D : Type*} [Finite D] (τ : Equiv.Perm D) (z : D) :
    firstReturn τ {d : D | d ≠ z} =
      @Equiv.Perm.firstReturn D _ τ (fun d ↦ d ≠ z) (Classical.decPred _) := by
  classical
  let S : Set D := {d : D | d ≠ z}
  let iS : DecidablePred (fun d : D ↦ d ≠ z) := Classical.decPred _
  let π₁ : Equiv.Perm {d : D // d ∈ S} := firstReturn τ S
  let π₂ : Equiv.Perm {d : D // d ≠ z} := @Equiv.Perm.firstReturn D _ τ (fun d ↦ d ≠ z) iS
  have hag : ∀ x : {d : D // d ∈ S}, τ x.1 ≠ z → π₁ x = π₂ x := fun x hx ↦ by
    apply Subtype.ext
    have h1 : (π₁ x).1 = τ x.1 := congrArg Subtype.val (firstReturn_apply_of_mem (S := S) hx)
    have h2 : (π₂ x).1 = τ x.1 :=
      congrArg Subtype.val (@Equiv.Perm.firstReturn_apply_of_apply D _ τ (fun d ↦ d ≠ z) iS x hx)
    exact h1.trans h2.symm
  by_cases hz : τ z = z
  · ext x
    exact congrArg Subtype.val (hag x fun h ↦ x.2 (τ.injective (h.trans hz.symm)))
  · let x₀ : {d : D // d ∈ S} :=
      ⟨τ⁻¹ z, fun h ↦ hz ((congrArg τ h).symm.trans (Equiv.apply_symm_apply τ z))⟩
    have hag_ne : ∀ x : {d : D // d ∈ S}, x ≠ x₀ → π₁ x = π₂ x := fun x hx ↦
      hag x fun h ↦ hx (Subtype.ext ((τ.symm_apply_apply x.1).symm.trans (congrArg τ.symm h)))
    ext x
    by_cases hx : x = x₀
    · subst hx
      have heq : π₁ x₀ = π₂ x₀ := by
        by_contra hdiff
        let y : {d : D // d ∈ S} := π₂⁻¹ (π₁ x₀)
        have hyx : y ≠ x₀ := fun hy ↦ hdiff (by simpa [y] using congrArg π₂ hy)
        exact hyx (π₁.injective ((hag_ne y hyx).trans (by simp [y])))
      exact congrArg Subtype.val heq
    · exact congrArg Subtype.val (hag_ne x hx)

private lemma firstReturn_eq_perm_aux {D : Type*} [Fintype D] (τ : Equiv.Perm D) (n : ℕ) :
    ∀ (S : Set D) [DecidablePred (· ∉ S)],
      (Finset.univ.filter (fun d ↦ d ∉ S)).card = n →
      firstReturn τ S = @Equiv.Perm.firstReturn D _ τ (· ∈ S) (Classical.decPred _) := by
  induction n with
  | zero =>
    intro S _ h0
    have hall : ∀ d : D, d ∈ S := fun d ↦ by
      by_contra hd
      have hpos : 0 < (Finset.univ.filter (fun d ↦ d ∉ S)).card :=
        Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩⟩
      omega
    ext x
    have h1 := congrArg Subtype.val (firstReturn_apply_of_mem (S := S) (τ := τ) (x := x) (hall _))
    have h2 := congrArg Subtype.val (@Equiv.Perm.firstReturn_apply_of_apply D _ τ (· ∈ S)
      (Classical.decPred _) x (hall _))
    exact h1.trans h2.symm
  | succ n ih =>
    intro S iNot hsn
    have hpos : 0 < (Finset.univ.filter (fun d ↦ d ∉ S)).card := by omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    have hz_not : z ∉ S := (Finset.mem_filter.mp hz).2
    let S₁ : Set D := insert z S
    let iNot₁ : DecidablePred (· ∉ S₁) := Classical.decPred _
    have hcard₁ : (@Finset.filter D (· ∉ S₁) iNot₁ Finset.univ).card = n := by
      let _ : DecidableEq D := Classical.decEq D
      have heq : @Finset.filter D (· ∉ S₁) iNot₁ Finset.univ =
          (@Finset.filter D (· ∉ S) iNot Finset.univ).erase z := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S₁,
          Set.mem_insert_iff, not_or]
      rw [heq, Finset.card_erase_of_mem hz, hsn]
      simp
    have hih := @ih S₁ iNot₁ hcard₁
    let τ₁ := firstReturn τ S₁
    let z₁ : {d : D // d ∈ S₁} := ⟨z, Or.inl rfl⟩
    have hpred : (fun x : {d : D // d ∈ S₁} ↦ x.1 ∈ S) = (fun x ↦ x ≠ z₁) := by
      funext x; apply propext
      exact ⟨fun hx h ↦ hz_not ((show x.1 = z from congrArg Subtype.val h) ▸ hx),
        fun hx ↦ x.2.resolve_left fun h ↦ hx (Subtype.ext h)⟩
    have hcompl_aux : ∀ (p : {d : D // d ∈ S₁} → Prop), p = (fun x ↦ x ≠ z₁) →
        firstReturn τ₁ {x | p x} = @Equiv.Perm.firstReturn _ _ τ₁ p (Classical.decPred _) := by
      rintro p rfl
      exact (firstReturn_compl_singleton τ₁ z₁).trans
        (permFirstReturn_congr_dec τ₁ (fun x ↦ x ≠ z₁) _ _)
    have hcompl : firstReturn τ₁ {x : {d : D // d ∈ S₁} | x.1 ∈ S} =
        @Equiv.Perm.firstReturn _ _ τ₁ (fun x ↦ x.1 ∈ S) (Classical.decPred _) :=
      hcompl_aux (fun x ↦ x.1 ∈ S) hpred
    let e := Equiv.subtypeSubtypeEquivSubtype (p := (· ∈ S₁)) (q := (· ∈ S))
      (fun {_} hx ↦ Or.inr hx)
    have hnest := firstReturn_nested τ (S₁ := S₁) (S₂ := S) (fun _ hx ↦ Or.inr hx)
    have hperm := @Equiv.Perm.permCongr_firstReturn_firstReturn_of_le D _ τ (· ∈ S₁) (· ∈ S)
      (Classical.decPred _) (Classical.decPred _) (fun _ hx ↦ Or.inr hx)
    have hcong : firstReturn τ S =
        e.permCongr (@Equiv.Perm.firstReturn _ _ τ₁ (fun x ↦ x.1 ∈ S) (Classical.decPred _)) :=
      hnest.symm.trans (congrArg e.permCongr hcompl)
    rw [hcong]
    exact (congrArg (fun ρ : Equiv.Perm {d : D // d ∈ S₁} ↦
      e.permCongr (@Equiv.Perm.firstReturn _ _ ρ (fun x ↦ x.1 ∈ S) (Classical.decPred _)))
      hih).trans hperm

/-- Expresses `firstReturn τ S` as Mathlib's `@Equiv.Perm.firstReturn` for any `DecidablePred`. -/
theorem firstReturn_eq_perm {D : Type*} [Finite D] (τ : Equiv.Perm D) (S : Set D)
    (iS : DecidablePred (· ∈ S)) :
    firstReturn τ S = @Equiv.Perm.firstReturn D _ τ (· ∈ S) iS := by
  let _ := Fintype.ofFinite D
  classical
  exact (@firstReturn_eq_perm_aux D _ τ _ S (Classical.decPred _) rfl).trans
    (permFirstReturn_congr_dec τ (· ∈ S) _ iS)

/-- Conjugating a permutation by `φ` commutes with `firstReturn`. -/
theorem firstReturn_permCongr {D₁ D₂ : Type*} [Finite D₁] [Finite D₂] (φ : D₁ ≃ D₂)
    (τ : Equiv.Perm D₁) (S₁ : Set D₁) (S₂ : Set D₂) (h : ∀ d, d ∈ S₁ ↔ φ d ∈ S₂) :
    (φ.subtypeEquiv h).permCongr (firstReturn τ S₁) = firstReturn (φ.permCongr τ) S₂ := by
  classical
  let i₁ : DecidablePred (· ∈ S₁) := Classical.decPred _
  let i₂ : DecidablePred (· ∈ S₂) := Classical.decPred _
  rw [firstReturn_eq_perm τ S₁ i₁, firstReturn_eq_perm (φ.permCongr τ) S₂ i₂]
  exact @Equiv.Perm.permCongr_firstReturn D₁ _ D₂ _ φ τ (· ∈ S₁) i₁ (· ∈ S₂) i₂ h

/-- Value form of `firstReturn_permCongr`. -/
theorem firstReturn_permCongr_apply_val {D₁ D₂ : Type*} [Finite D₁] [Finite D₂] (φ : D₁ ≃ D₂)
    (τ : Equiv.Perm D₁) (S₁ : Set D₁) (S₂ : Set D₂) (h : ∀ d, d ∈ S₁ ↔ φ d ∈ S₂)
    {x : D₁} (hx₁ : x ∈ S₁) (hx₂ : φ x ∈ S₂) :
    (firstReturn (φ.permCongr τ) S₂ ⟨φ x, hx₂⟩).1 = φ (firstReturn τ S₁ ⟨x, hx₁⟩).1 := by
  have hc := Equiv.congr_fun (firstReturn_permCongr φ τ S₁ S₂ h).symm ⟨φ x, hx₂⟩
  simpa [Equiv.permCongr_apply] using congrArg Subtype.val hc

/-- Rewrites `(firstReturn τ S₂ ⟨x, hx₂⟩).1` across set equality `S₁ = S₂`. -/
theorem firstReturn_apply_eq_of_eq {D : Type*} [Finite D] (τ : Equiv.Perm D)
    {S₁ S₂ : Set D} (hS : S₁ = S₂) {x : D} (hx₁ : x ∈ S₁) (hx₂ : x ∈ S₂) :
    (firstReturn τ S₂ ⟨x, hx₂⟩).1 = (firstReturn τ S₁ ⟨x, hx₁⟩).1 := by
  have h := firstReturn_permCongr_apply_val (Equiv.refl D) τ S₁ S₂
    (fun d ↦ by rw [hS]; rfl) hx₁ hx₂
  rwa [show (Equiv.refl D).permCongr τ = τ by ext; rfl] at h

/-- Signed interlacing indicator on a 4-dart tuple `(a, a', b, b')` under cyclic permutation `τ`.
Returns `1` for cyclic order `(a b a' b')`, `-1` for `(a b' a' b)`, and `0` otherwise. -/
noncomputable def quadSign {D : Type*} [Finite D] (τ : Equiv.Perm D)
    (a a' b b' : D) : ℤ :=
  let S : Set D := {a, a', b, b'}
  let ρ := firstReturn τ S
  let pa : {d : D // d ∈ S} := ⟨a, Or.inl rfl⟩
  let pa' : {d : D // d ∈ S} := ⟨a', Or.inr (Or.inl rfl)⟩
  let pb : {d : D // d ∈ S} := ⟨b, Or.inr (Or.inr (Or.inl rfl))⟩
  let pb' : {d : D // d ∈ S} := ⟨b', Or.inr (Or.inr (Or.inr rfl))⟩
  @ite ℤ (ρ pa = pb ∧ ρ pb = pa' ∧ ρ pa' = pb' ∧ ρ pb' = pa) (Classical.propDecidable _) 1
    (@ite ℤ (ρ pb = pa ∧ ρ pa = pb' ∧ ρ pb' = pa' ∧ ρ pa' = pb) (Classical.propDecidable _) (-1) 0)

/-- Value-level expansion of `quadSign`. -/
theorem quadSign_eq_val {D : Type*} [Finite D] (τ : Equiv.Perm D) (a a' b b' : D) :
    quadSign τ a a' b b' =
      let S : Set D := {a, a', b, b'}
      let ρ := firstReturn τ S
      @ite ℤ ((ρ ⟨a, Or.inl rfl⟩).1 = b ∧ (ρ ⟨b, Or.inr (Or.inr (Or.inl rfl))⟩).1 = a' ∧
          (ρ ⟨a', Or.inr (Or.inl rfl)⟩).1 = b' ∧
          (ρ ⟨b', Or.inr (Or.inr (Or.inr rfl))⟩).1 = a) (Classical.propDecidable _) 1
        (@ite ℤ ((ρ ⟨b, Or.inr (Or.inr (Or.inl rfl))⟩).1 = a ∧ (ρ ⟨a, Or.inl rfl⟩).1 = b' ∧
            (ρ ⟨b', Or.inr (Or.inr (Or.inr rfl))⟩).1 = a' ∧
            (ρ ⟨a', Or.inr (Or.inl rfl)⟩).1 = b) (Classical.propDecidable _) (-1) 0) := by
  dsimp only [quadSign]
  congr 1
  · exact propext (by simp only [Subtype.ext_iff])
  · congr 1
    exact propext (by simp only [Subtype.ext_iff])

/-- Every value of `quadSign` lies in `{1, -1, 0}`. -/
theorem quadSign_mem_range {D : Type*} [Finite D] (τ : Equiv.Perm D) (a a' b b' : D) :
    quadSign τ a a' b b' = 1 ∨ quadSign τ a a' b b' = -1 ∨ quadSign τ a a' b b' = 0 := by
  dsimp only [quadSign]; split_ifs <;> simp

/-- Swapping `(a, a')` with `(b, b')` negates `quadSign` on four distinct darts. -/
theorem quadSign_swap_pair {D : Type*} [Finite D] (τ : Equiv.Perm D) {a a' b b' : D}
    (hne : a ≠ a' ∧ a ≠ b ∧ a ≠ b' ∧ a' ≠ b ∧ a' ≠ b' ∧ b ≠ b') :
    quadSign τ b b' a a' = -quadSign τ a a' b b' := by
  classical
  have hS : ({b, b', a, a'} : Set D) = {a, a', b, b'} := by
    ext d; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [quadSign_eq_val, quadSign_eq_val]
  dsimp only
  have h1 (x : D) (hx₁ : x ∈ ({b, b', a, a'} : Set D)) (hx₂ : x ∈ ({a, a', b, b'} : Set D)) :=
    firstReturn_apply_eq_of_eq τ hS.symm hx₂ hx₁
  rw [h1 b (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))),
    h1 b' (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))),
    h1 a (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl),
    h1 a' (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl))]
  set ρ := firstReturn τ ({a, a', b, b'} : Set D)
  split_ifs with h1 h2 h3 <;> try norm_num
  exact absurd (h1.1.symm.trans h2.2.1) hne.1

/-- Swapping `a` and `a'` negates `quadSign` on four distinct darts. -/
theorem quadSign_swap_fst {D : Type*} [Finite D] (τ : Equiv.Perm D) {a a' b b' : D}
    (hne : a ≠ a' ∧ a ≠ b ∧ a ≠ b' ∧ a' ≠ b ∧ a' ≠ b' ∧ b ≠ b') :
    quadSign τ a' a b b' = -quadSign τ a a' b b' := by
  classical
  have hS : ({a', a, b, b'} : Set D) = {a, a', b, b'} := by
    ext d; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [quadSign_eq_val, quadSign_eq_val]
  dsimp only
  have h1 (x : D) (hx₁ : x ∈ ({a', a, b, b'} : Set D)) (hx₂ : x ∈ ({a, a', b, b'} : Set D)) :=
    firstReturn_apply_eq_of_eq τ hS.symm hx₂ hx₁
  rw [h1 a' (Or.inl rfl) (Or.inr (Or.inl rfl)),
    h1 a (Or.inr (Or.inl rfl)) (Or.inl rfl),
    h1 b (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl))),
    h1 b' (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inr rfl)))]
  set ρ := firstReturn τ ({a, a', b, b'} : Set D)
  have ha : a ∈ ({a, a', b, b'} : Set D) := Or.inl rfl
  have ha' : a' ∈ ({a, a', b, b'} : Set D) := Or.inr (Or.inl rfl)
  have hb : b ∈ ({a, a', b, b'} : Set D) := Or.inr (Or.inr (Or.inl rfl))
  have hb' : b' ∈ ({a, a', b, b'} : Set D) := Or.inr (Or.inr (Or.inr rfl))
  by_cases hp : (ρ ⟨a', ha'⟩).1 = b ∧ (ρ ⟨b, hb⟩).1 = a ∧
      (ρ ⟨a, ha⟩).1 = b' ∧ (ρ ⟨b', hb'⟩).1 = a'
  · have hp' : (ρ ⟨b, hb⟩).1 = a ∧ (ρ ⟨a, ha⟩).1 = b' ∧
        (ρ ⟨b', hb'⟩).1 = a' ∧ (ρ ⟨a', ha'⟩).1 = b :=
      ⟨hp.2.1, hp.2.2.1, hp.2.2.2, hp.1⟩
    have hq_not : ¬((ρ ⟨a, ha⟩).1 = b ∧ (ρ ⟨b, hb⟩).1 = a' ∧
        (ρ ⟨a', ha'⟩).1 = b' ∧ (ρ ⟨b', hb'⟩).1 = a) :=
      fun h ↦ hne.2.2.2.2.2 (h.1.symm.trans hp.2.2.1)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hp),
      ite_eq_right_of_eq_false _ _ (eq_false hq_not),
      ite_eq_left_of_eq_true _ _ (eq_true hp')]
    norm_num
  · by_cases hq : (ρ ⟨a, ha⟩).1 = b ∧ (ρ ⟨b, hb⟩).1 = a' ∧
        (ρ ⟨a', ha'⟩).1 = b' ∧ (ρ ⟨b', hb'⟩).1 = a
    · have hq' : (ρ ⟨b, hb⟩).1 = a' ∧ (ρ ⟨a', ha'⟩).1 = b' ∧
          (ρ ⟨b', hb'⟩).1 = a ∧ (ρ ⟨a, ha⟩).1 = b :=
        ⟨hq.2.1, hq.2.2.1, hq.2.2.2, hq.1⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hp),
        ite_eq_left_of_eq_true _ _ (eq_true hq'),
        ite_eq_left_of_eq_true _ _ (eq_true hq)]
    · have hq'_not : ¬((ρ ⟨b, hb⟩).1 = a' ∧ (ρ ⟨a', ha'⟩).1 = b' ∧
          (ρ ⟨b', hb'⟩).1 = a ∧ (ρ ⟨a, ha⟩).1 = b) :=
        fun h ↦ hq ⟨h.2.2.2, h.1, h.2.1, h.2.2.1⟩
      have hp'_not : ¬((ρ ⟨b, hb⟩).1 = a ∧ (ρ ⟨a, ha⟩).1 = b' ∧
          (ρ ⟨b', hb'⟩).1 = a' ∧ (ρ ⟨a', ha'⟩).1 = b) :=
        fun h ↦ hp ⟨h.2.2.2, h.1, h.2.1, h.2.2.1⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hp),
        ite_eq_right_of_eq_false _ _ (eq_false hq'_not),
        ite_eq_right_of_eq_false _ _ (eq_false hq),
        ite_eq_right_of_eq_false _ _ (eq_false hp'_not)]
      norm_num

/-- Swapping `b` and `b'` negates `quadSign` on four distinct darts. -/
theorem quadSign_swap_snd {D : Type*} [Finite D] (τ : Equiv.Perm D) {a a' b b' : D}
    (hne : a ≠ a' ∧ a ≠ b ∧ a ≠ b' ∧ a' ≠ b ∧ a' ≠ b' ∧ b ≠ b') :
    quadSign τ a a' b' b = -quadSign τ a a' b b' := by
  have h1 : b ≠ b' ∧ b ≠ a ∧ b ≠ a' ∧ b' ≠ a ∧ b' ≠ a' ∧ a ≠ a' :=
    ⟨hne.2.2.2.2.2, hne.2.1.symm, hne.2.2.2.1.symm, hne.2.2.1.symm, hne.2.2.2.2.1.symm, hne.1⟩
  have h2 : a ≠ a' ∧ a ≠ b' ∧ a ≠ b ∧ a' ≠ b' ∧ a' ≠ b ∧ b' ≠ b :=
    ⟨hne.1, hne.2.2.1, hne.2.1, hne.2.2.2.2.1, hne.2.2.2.1, hne.2.2.2.2.2.symm⟩
  rw [← neg_neg (quadSign τ a a' b' b), ← quadSign_swap_pair τ h2,
    quadSign_swap_fst τ h1, neg_neg, quadSign_swap_pair τ hne]

/-- Inverting `τ` negates `quadSign` on four distinct darts. -/
theorem quadSign_inv {D : Type*} [Finite D] (τ : Equiv.Perm D) {a a' b b' : D}
    (hne : a ≠ a' ∧ a ≠ b ∧ a ≠ b' ∧ a' ≠ b ∧ a' ≠ b' ∧ b ≠ b') :
    quadSign τ⁻¹ a a' b b' = -quadSign τ a a' b b' := by
  classical
  let S : Set D := {a, a', b, b'}
  let ρ := firstReturn τ S
  have hinv : firstReturn τ⁻¹ S = ρ⁻¹ := (firstReturn_inv τ S).symm
  have h1 : ∀ x y z w : {d : D // d ∈ S},
      (ρ⁻¹ x = y ∧ ρ⁻¹ y = z ∧ ρ⁻¹ z = w ∧ ρ⁻¹ w = x) ↔
      (ρ y = x ∧ ρ x = w ∧ ρ w = z ∧ ρ z = y) := fun x y z w ↦ by
    simp only [Equiv.Perm.inv_eq_iff_eq]; tauto
  dsimp only [quadSign]
  change @ite ℤ ((firstReturn τ⁻¹ S) ⟨a, _⟩ = _ ∧ _) (Classical.propDecidable _) 1
    (@ite ℤ _ (Classical.propDecidable _) (-1) 0) = -_
  rw [hinv, h1, h1]
  set pa : {d : D // d ∈ S} := ⟨a, Or.inl rfl⟩
  set pa' : {d : D // d ∈ S} := ⟨a', Or.inr (Or.inl rfl)⟩
  set pb : {d : D // d ∈ S} := ⟨b, Or.inr (Or.inr (Or.inl rfl))⟩
  set pb' : {d : D // d ∈ S} := ⟨b', Or.inr (Or.inr (Or.inr rfl))⟩
  by_cases hp : ρ pa = pb ∧ ρ pb = pa' ∧ ρ pa' = pb' ∧ ρ pb' = pa
  · have hnot : ¬(ρ pb = pa ∧ ρ pa = pb' ∧ ρ pb' = pa' ∧ ρ pa' = pb) := fun h ↦
      hne.2.2.2.2.2 (congrArg Subtype.val (hp.1.symm.trans h.2.1))
    split_ifs; norm_num
  · by_cases hq : ρ pb = pa ∧ ρ pa = pb' ∧ ρ pb' = pa' ∧ ρ pa' = pb
    · split_ifs; norm_num
    · split_ifs; norm_num

/-- Conjugating `τ` by an equivalence `φ` preserves `quadSign`. -/
theorem quadSign_permCongr {D₁ D₂ : Type*} [Finite D₁] [Finite D₂] (φ : D₁ ≃ D₂)
    (τ : Equiv.Perm D₁) (a a' b b' : D₁) :
    quadSign (φ.permCongr τ) (φ a) (φ a') (φ b) (φ b') = quadSign τ a a' b b' := by
  let S₁ : Set D₁ := {a, a', b, b'}
  let S₂ : Set D₂ := {φ a, φ a', φ b, φ b'}
  have hS : ∀ d : D₁, d ∈ S₁ ↔ φ d ∈ S₂ := fun d ↦ by
    simp only [S₁, S₂, Set.mem_insert_iff, Set.mem_singleton_iff, φ.apply_eq_iff_eq]
  have hstep (x : D₁) (hx₁ : x ∈ S₁) (hx₂ : φ x ∈ S₂) (y : D₁) :
      (firstReturn (φ.permCongr τ) S₂ ⟨φ x, hx₂⟩).1 = φ y ↔
        (firstReturn τ S₁ ⟨x, hx₁⟩).1 = y := by
    rw [firstReturn_permCongr_apply_val φ τ S₁ S₂ hS hx₁ hx₂, φ.apply_eq_iff_eq]
  rw [quadSign_eq_val, quadSign_eq_val]
  dsimp only
  rw [hstep a (Or.inl rfl) (Or.inl rfl) b,
    hstep b (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl))) a',
    hstep a' (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) b',
    hstep b' (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inr rfl))) a,
    hstep b (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl))) a,
    hstep a (Or.inl rfl) (Or.inl rfl) b',
    hstep b' (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inr rfl))) a',
    hstep a' (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) b]

/-- Evaluating `quadSign` on `firstReturn τ U` agrees with `quadSign τ` when all four darts lie
in `U`. -/
theorem quadSign_firstReturn_subset {D : Type*} [Finite D] (τ : Equiv.Perm D) {U : Set D}
    {a a' b b' : D} (ha : a ∈ U) (ha' : a' ∈ U) (hb : b ∈ U) (hb' : b' ∈ U) :
    quadSign (firstReturn τ U) ⟨a, ha⟩ ⟨a', ha'⟩ ⟨b, hb⟩ ⟨b', hb'⟩ = quadSign τ a a' b b' := by
  let S : Set D := {a, a', b, b'}
  have hle : S ⊆ U := by rintro d (rfl | rfl | rfl | rfl) <;> assumption
  have hnest := firstReturn_nested τ hle
  let S' : Set {d : D // d ∈ U} := {⟨a, ha⟩, ⟨a', ha'⟩, ⟨b, hb⟩, ⟨b', hb'⟩}
  have hmap : ∀ x : {d : D // d ∈ U}, x ∈ S' ↔ x.1 ∈ S := fun x ↦ by
    simp only [S', S, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  have hcong := firstReturn_permCongr (Equiv.refl {d : D // d ∈ U})
    (firstReturn τ U) S' {x : {d : D // d ∈ U} | x.1 ∈ S} hmap
  rw [show (Equiv.refl {d : D // d ∈ U}).permCongr (firstReturn τ U) = firstReturn τ U by
    ext; rfl] at hcong
  have hstep (x : {d : D // d ∈ U}) (hx : x ∈ S') (hx' : x.1 ∈ S) (y : {d : D // d ∈ U}) :
      (firstReturn (firstReturn τ U) S' ⟨x, hx⟩).1 = y ↔ (firstReturn τ S ⟨x.1, hx'⟩).1 = y.1 := by
    have h1 := congrArg (fun ρ : Equiv.Perm {d : D // d ∈ S} ↦ (ρ ⟨x.1, hx'⟩).1) hnest
    have h2 := Equiv.congr_fun hcong ⟨x, hx'⟩
    have hv1 : (firstReturn τ S ⟨x.1, hx'⟩).1 =
        ((firstReturn (firstReturn τ U) {d : {d : D // d ∈ U} | d.1 ∈ S} ⟨x, hx'⟩).1).1 := by
      rw [← h1]
      change ((Equiv.subtypeSubtypeEquivSubtype _).permCongr _ ⟨x.1, hx'⟩).1 = _
      rw [Equiv.permCongr_apply]
      rfl
    have hv2 : ((firstReturn (firstReturn τ U) {d : {d : D // d ∈ U} | d.1 ∈ S} ⟨x, hx'⟩).1).1 =
        ((firstReturn (firstReturn τ U) S' ⟨x, hx⟩).1).1 := by
      have h2v := congrArg (fun z : {d : {d : D // d ∈ U} // d.1 ∈ S} ↦ z.1.1) h2
      rw [Equiv.permCongr_apply] at h2v
      exact h2v.symm
    have heq : ((firstReturn (firstReturn τ U) S' ⟨x, hx⟩).1).1 =
        (firstReturn τ S ⟨x.1, hx'⟩).1 := (hv1.trans hv2).symm
    exact Subtype.ext_iff.trans (by rw [heq])
  rw [quadSign_eq_val, quadSign_eq_val]
  dsimp only
  dsimp only [S'] at hstep
  rw [hstep ⟨a, ha⟩ (Or.inl rfl) (Or.inl rfl) ⟨b, hb⟩,
    hstep ⟨b, hb⟩ (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl))) ⟨a', ha'⟩,
    hstep ⟨a', ha'⟩ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) ⟨b', hb'⟩,
    hstep ⟨b', hb'⟩ (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inr rfl))) ⟨a, ha⟩,
    hstep ⟨b, hb⟩ (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl))) ⟨a, ha⟩,
    hstep ⟨a, ha⟩ (Or.inl rfl) (Or.inl rfl) ⟨b', hb'⟩,
    hstep ⟨b', hb'⟩ (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inr rfl))) ⟨a', ha'⟩,
    hstep ⟨a', ha'⟩ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) ⟨b, hb⟩]

private def fourDartSet (M : PaperLib.RibbonGraph.{u}) (ω : MapOrientation M)
    (e f : M.Edge) : Set M.D :=
  {ω.head e, ω.tail e, ω.head f, ω.tail f}

/-- Pairwise distinctness of the four darts of two distinct edges `e ≠ f`. -/
theorem fourDart_pairwise_ne {M : PaperLib.RibbonGraph.{u}} (ω : MapOrientation M)
    {e f : M.Edge} (hef : e ≠ f) :
    ω.head e ≠ ω.tail e ∧ ω.head e ≠ ω.head f ∧ ω.head e ≠ ω.tail f ∧
      ω.tail e ≠ ω.head f ∧ ω.tail e ≠ ω.tail f ∧ ω.head f ≠ ω.tail f := by
  refine ⟨ω.head_ne_tail e, ?_, ?_, ?_, ?_, ω.head_ne_tail f⟩
  · intro h; exact hef (by simpa using congrArg M.edgeOf h)
  · intro h; exact hef (by simpa using congrArg M.edgeOf h)
  · intro h; exact hef (by simpa using congrArg M.edgeOf h)
  · intro h; exact hef (by simpa using congrArg M.edgeOf h)

/-- Entry `(e, f)` of the interlace matrix of `M` with orientation `ω` and dart permutation `τ`,
computed from `firstReturn τ {e⁺, e⁻, f⁺, f⁻}`. -/
noncomputable def interlaceEntry (M : PaperLib.RibbonGraph.{u}) (ω : MapOrientation M)
    (τ : Equiv.Perm M.D) (e f : M.Edge) : ℤ :=
  if e = f then 0 else quadSign τ (ω.head e) (ω.tail e) (ω.head f) (ω.tail f)

/-- Diagonal entries of `interlaceEntry` vanish. -/
@[simp]
theorem interlaceEntry_self (M : PaperLib.RibbonGraph.{u}) (ω : MapOrientation M)
    (τ : Equiv.Perm M.D) (e : M.Edge) : interlaceEntry M ω τ e e = 0 := by
  simp [interlaceEntry]

/-- Every entry of `interlaceEntry` lies in `{-1, 0, 1}`. -/
theorem interlaceEntry_mem_range (M : PaperLib.RibbonGraph.{u}) (ω : MapOrientation M)
    (τ : Equiv.Perm M.D) (e f : M.Edge) :
    interlaceEntry M ω τ e f = 1 ∨
      interlaceEntry M ω τ e f = -1 ∨ interlaceEntry M ω τ e f = 0 := by
  dsimp only [interlaceEntry]
  by_cases hef : e = f
  · simp [hef]
  · simp [hef, quadSign_mem_range]

/-- Off-diagonal `interlaceEntry` reduces to `quadSign`. -/
theorem interlaceEntry_eq_quadSign {M : PaperLib.RibbonGraph.{u}} (ω : MapOrientation M)
    (τ : Equiv.Perm M.D) {e f : M.Edge} (hef : e ≠ f) :
    interlaceEntry M ω τ e f = quadSign τ (ω.head e) (ω.tail e) (ω.head f) (ω.tail f) := by
  simp [interlaceEntry, hef]

private lemma interlaceEntry_congr_head {M : PaperLib.RibbonGraph.{u}}
    {ω₁ ω₂ : MapOrientation M} (h : ∀ x, ω₁.head x = ω₂.head x)
    (τ : Equiv.Perm M.D) (e f : M.Edge) :
    interlaceEntry M ω₁ τ e f = interlaceEntry M ω₂ τ e f := by
  have heq : ω₁ = ω₂ := MapOrientation.ext h; subst heq; rfl

/-- `interlaceEntry` is skew-symmetric in `(e, f)`. -/
theorem interlaceEntry_symm_neg (M : PaperLib.RibbonGraph.{u}) (ω : MapOrientation M)
    (τ : Equiv.Perm M.D) (e f : M.Edge) :
    interlaceEntry M ω τ f e = -interlaceEntry M ω τ e f := by
  by_cases hef : e = f
  · subst hef; simp
  · rw [interlaceEntry_eq_quadSign ω τ (Ne.symm hef), interlaceEntry_eq_quadSign ω τ hef]
    exact quadSign_swap_pair τ (fourDart_pairwise_ne ω hef)

/-- The interlace matrix `A(M, T)` of a directed combinatorial map `(M, ω)` with respect to edge
set `T`. -/
noncomputable def interlaceMatrix (M : PaperLib.RibbonGraph.{u}) (ω : MapOrientation M)
    (T : Finset M.Edge) : Matrix M.Edge M.Edge ℤ :=
  Matrix.of (interlaceEntry M ω (partialDual M T).rot)

/-- Definitional expansion of `interlaceMatrix`. -/
theorem interlaceMatrix_def (M : PaperLib.RibbonGraph.{u}) (ω : MapOrientation M)
    (T : Finset M.Edge) :
    interlaceMatrix M ω T = Matrix.of (interlaceEntry M ω (partialDual M T).rot) := by rfl

/-- Entrywise evaluation of `interlaceMatrix`. -/
@[simp]
theorem interlaceMatrix_apply (M : PaperLib.RibbonGraph.{u}) (ω : MapOrientation M)
    (T : Finset M.Edge) (e f : M.Edge) :
    interlaceMatrix M ω T e f = interlaceEntry M ω (partialDual M T).rot e f := by rfl

/-- The bouquet interlace matrix `A(B) = A(B, ∅)` of a directed bouquet `B`. -/
noncomputable def bouquetInterlaceMatrix (B : PaperLib.RibbonGraph.{u}) (ω : MapOrientation B) :
    Matrix B.Edge B.Edge ℤ :=
  interlaceMatrix B ω ∅

/-- Definitional expansion of `bouquetInterlaceMatrix`. -/
theorem bouquetInterlaceMatrix_def (B : PaperLib.RibbonGraph.{u}) (ω : MapOrientation B) :
    bouquetInterlaceMatrix B ω = interlaceMatrix B ω ∅ := by rfl

/-- Entrywise evaluation of `bouquetInterlaceMatrix`. -/
@[simp]
theorem bouquetInterlaceMatrix_apply (B : PaperLib.RibbonGraph.{u}) (ω : MapOrientation B)
    (e f : B.Edge) : bouquetInterlaceMatrix B ω e f = interlaceEntry B ω B.rot e f := by
  simp only [bouquetInterlaceMatrix_def, interlaceMatrix_apply, rot_partialDual,
    edgeRevRestrict_empty, one_mul]

/-- `interlaceMatrix M ω T` is skew-symmetric. -/
theorem interlaceMatrix_transpose (M : PaperLib.RibbonGraph.{u}) (ω : MapOrientation M)
    (T : Finset M.Edge) : (interlaceMatrix M ω T)ᵀ = -interlaceMatrix M ω T := by
  ext e f; exact interlaceEntry_symm_neg M ω (partialDual M T).rot e f

/-- Diagonal entries of `interlaceMatrix M ω T` vanish. -/
theorem interlaceMatrix_diag (M : PaperLib.RibbonGraph.{u}) (ω : MapOrientation M)
    (T : Finset M.Edge) (e : M.Edge) : interlaceMatrix M ω T e e = 0 :=
  interlaceEntry_self M ω (partialDual M T).rot e

/-- `bouquetInterlaceMatrix B ω` is skew-symmetric. -/
theorem bouquetInterlaceMatrix_transpose (B : PaperLib.RibbonGraph.{u}) (ω : MapOrientation B) :
    (bouquetInterlaceMatrix B ω)ᵀ = -bouquetInterlaceMatrix B ω :=
  interlaceMatrix_transpose B ω ∅

/-- Diagonal entries of `bouquetInterlaceMatrix B ω` vanish. -/
theorem bouquetInterlaceMatrix_diag (B : PaperLib.RibbonGraph.{u}) (ω : MapOrientation B)
    (e : B.Edge) : bouquetInterlaceMatrix B ω e e = 0 :=
  interlaceMatrix_diag B ω ∅ e

/-- Two edges `e` and `f` are interlaced in a dart permutation `τ` if `e ≠ f` and the restriction
of `τ` to the four darts of `e` and `f` alternates between darts of `e` and darts of `f`. -/
def AreInterlacedIn (M : PaperLib.RibbonGraph.{u}) (τ : Equiv.Perm M.D) (e f : M.Edge) : Prop :=
  e ≠ f ∧ ∃ d₁ d₂ : M.D, M.edgeOf d₁ = e ∧ M.edgeOf d₂ = f ∧
    let S : Set M.D := {d₁, M.edgeRev d₁, d₂, M.edgeRev d₂}
    let ρ := firstReturn τ S
    let a : {d : M.D // d ∈ S} := ⟨d₁, Or.inl rfl⟩
    let a' : {d : M.D // d ∈ S} := ⟨M.edgeRev d₁, Or.inr (Or.inl rfl)⟩
    let b : {d : M.D // d ∈ S} := ⟨d₂, Or.inr (Or.inr (Or.inl rfl))⟩
    let b' : {d : M.D // d ∈ S} := ⟨M.edgeRev d₂, Or.inr (Or.inr (Or.inr rfl))⟩
    ρ a = b ∧ ρ b = a' ∧ ρ a' = b' ∧ ρ b' = a

/-- Definitional expansion of `AreInterlacedIn`. -/
theorem areInterlacedIn_def (M : PaperLib.RibbonGraph.{u}) (τ : Equiv.Perm M.D) (e f : M.Edge) :
    AreInterlacedIn M τ e f ↔
      e ≠ f ∧ ∃ d₁ d₂ : M.D, M.edgeOf d₁ = e ∧ M.edgeOf d₂ = f ∧
        let S : Set M.D := {d₁, M.edgeRev d₁, d₂, M.edgeRev d₂}
        let ρ := firstReturn τ S
        let a : {d : M.D // d ∈ S} := ⟨d₁, Or.inl rfl⟩
        let a' : {d : M.D // d ∈ S} := ⟨M.edgeRev d₁, Or.inr (Or.inl rfl)⟩
        let b : {d : M.D // d ∈ S} := ⟨d₂, Or.inr (Or.inr (Or.inl rfl))⟩
        let b' : {d : M.D // d ∈ S} := ⟨M.edgeRev d₂, Or.inr (Or.inr (Or.inr rfl))⟩
        ρ a = b ∧ ρ b = a' ∧ ρ a' = b' ∧ ρ b' = a :=
  Iff.rfl

/-- Two edges of a bouquet `B` are interlaced if they are interlaced in `B.rot`. -/
def AreInterlacedEdges (B : PaperLib.RibbonGraph.{u}) (e f : B.Edge) : Prop :=
  AreInterlacedIn B B.rot e f

/-- Definitional expansion of `AreInterlacedEdges`. -/
theorem areInterlacedEdges_def (B : PaperLib.RibbonGraph.{u}) (e f : B.Edge) :
    AreInterlacedEdges B e f = AreInterlacedIn B B.rot e f := by rfl

/-- `AreInterlacedIn` is symmetric in `e` and `f`. -/
theorem AreInterlacedIn.symm {M : PaperLib.RibbonGraph.{u}} {τ : Equiv.Perm M.D} {e f : M.Edge}
    (h : AreInterlacedIn M τ e f) : AreInterlacedIn M τ f e := by
  rcases h with ⟨hef, d₁, d₂, h₁, h₂, p1, p2, p3, p4⟩
  refine ⟨hef.symm, d₂, M.edgeRev d₁, h₂, (M.edgeOf_edgeRev d₁).trans h₁, ?_⟩
  let S₁ : Set M.D := {d₁, M.edgeRev d₁, d₂, M.edgeRev d₂}
  let S₂ : Set M.D := {d₂, M.edgeRev d₂, M.edgeRev d₁, M.edgeRev (M.edgeRev d₁)}
  have hS : S₁ = S₂ := by
    ext x
    simp only [S₁, S₂, Set.mem_insert_iff, Set.mem_singleton_iff, M.edgeRev_apply_apply]
    tauto
  have hfn (x : M.D) (hx₁ : x ∈ S₁) (hx₂ : x ∈ S₂) :
      (firstReturn τ S₂ ⟨x, hx₂⟩).1 = (firstReturn τ S₁ ⟨x, hx₁⟩).1 :=
    firstReturn_apply_eq_of_eq τ hS hx₁ hx₂
  simp only [Subtype.ext_iff] at p1 p2 p3 p4 ⊢
  refine ⟨(hfn d₂ (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl)).trans p2,
    (hfn (M.edgeRev d₁) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))).trans p3,
    (hfn (M.edgeRev d₂) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl))).trans
      (p4.trans (M.edgeRev_apply_apply d₁).symm),
    ?_⟩
  have hsub :
      (⟨M.edgeRev (M.edgeRev d₁), Or.inr (Or.inr (Or.inr rfl))⟩ : {d : M.D // d ∈ S₂}) =
        ⟨d₁, by simp [S₂, M.edgeRev_apply_apply]⟩ :=
    Subtype.ext (M.edgeRev_apply_apply d₁)
  rw [hsub]
  exact (hfn d₁ (Or.inl rfl) (by simp [S₂, M.edgeRev_apply_apply])).trans p1

private lemma quadSign_ne_zero_iff {D : Type*} [Finite D] (τ : Equiv.Perm D) {a a' b b' : D}
    (_hne : a ≠ a' ∧ a ≠ b ∧ a ≠ b' ∧ a' ≠ b ∧ a' ≠ b' ∧ b ≠ b') :
    quadSign τ a a' b b' ≠ 0 ↔
      let S : Set D := {a, a', b, b'}
      let ρ := firstReturn τ S
      ((ρ ⟨a, Or.inl rfl⟩).1 = b ∧ (ρ ⟨b, Or.inr (Or.inr (Or.inl rfl))⟩).1 = a' ∧
        (ρ ⟨a', Or.inr (Or.inl rfl)⟩).1 = b' ∧
        (ρ ⟨b', Or.inr (Or.inr (Or.inr rfl))⟩).1 = a) ∨
      ((ρ ⟨a, Or.inl rfl⟩).1 = b' ∧ (ρ ⟨b', Or.inr (Or.inr (Or.inr rfl))⟩).1 = a' ∧
        (ρ ⟨a', Or.inr (Or.inl rfl)⟩).1 = b ∧
        (ρ ⟨b, Or.inr (Or.inr (Or.inl rfl))⟩).1 = a) := by
  classical
  rw [quadSign_eq_val]
  dsimp only
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ one_ne_zero⟩
  · exact ⟨fun _ ↦ Or.inr ⟨h2.2.1, h2.2.2.1, h2.2.2.2, h2.1⟩, fun _ ↦ by decide⟩
  · refine ⟨fun h0 ↦ absurd rfl h0, fun hor ↦ ?_⟩
    rcases hor with hp | hq
    · exact absurd hp h1
    · exact absurd ⟨hq.2.2.2, hq.1, hq.2.1, hq.2.2.1⟩ h2

/-- `AreInterlacedIn M τ e f` holds iff `interlaceEntry M ω τ e f ≠ 0`. -/
theorem areInterlacedIn_iff_interlaceEntry_ne_zero {M : PaperLib.RibbonGraph.{u}}
    (ω : MapOrientation M) {τ : Equiv.Perm M.D} {e f : M.Edge} :
    AreInterlacedIn M τ e f ↔ interlaceEntry M ω τ e f ≠ 0 := by
  classical
  constructor
  · rintro ⟨hef, d₁, d₂, hd₁, hd₂, p1, p2, p3, p4⟩
    rw [interlaceEntry_eq_quadSign ω τ hef]
    have h1 : quadSign τ d₁ (M.edgeRev d₁) d₂ (M.edgeRev d₂) ≠ 0 := by
      rw [quadSign_eq_val]
      simp only [Subtype.ext_iff] at p1 p2 p3 p4
      dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨p1, p2, p3, p4⟩)]
      decide
    have hne := fourDart_pairwise_ne ω hef
    rcases M.edgeOf_eq_edgeOf_iff.mp (hd₁.trans (ω.edgeOf_head e).symm) with rfl | rfl <;>
      rcases M.edgeOf_eq_edgeOf_iff.mp (hd₂.trans (ω.edgeOf_head f).symm) with rfl | rfl
    · simp only [MapOrientation.edgeRev_head] at h1; exact h1
    · simp only [MapOrientation.edgeRev_head, MapOrientation.edgeRev_tail] at h1
      rwa [quadSign_swap_snd τ hne, neg_ne_zero] at h1
    · simp only [MapOrientation.edgeRev_head, MapOrientation.edgeRev_tail] at h1
      rwa [quadSign_swap_fst τ hne, neg_ne_zero] at h1
    · simp only [M.edgeRev_apply_apply] at h1
      have hne' : ω.head e ≠ M.edgeRev (ω.head e) ∧ ω.head e ≠ M.edgeRev (ω.head f) ∧
          ω.head e ≠ ω.head f ∧ M.edgeRev (ω.head e) ≠ M.edgeRev (ω.head f) ∧
          M.edgeRev (ω.head e) ≠ ω.head f ∧ M.edgeRev (ω.head f) ≠ ω.head f := by
        simpa only [MapOrientation.edgeRev_head] using
          ⟨hne.1, hne.2.2.1, hne.2.1, hne.2.2.2.2.1, hne.2.2.2.1, hne.2.2.2.2.2.symm⟩
      rw [quadSign_swap_fst τ hne', neg_ne_zero] at h1
      simp only [MapOrientation.edgeRev_head] at h1
      rwa [quadSign_swap_snd τ hne, neg_ne_zero] at h1
  · intro hne
    by_cases hef : e = f
    · subst hef; simp at hne
    · rw [interlaceEntry_eq_quadSign ω τ hef, quadSign_ne_zero_iff τ (fourDart_pairwise_ne ω hef)]
        at hne
      let S₀ : Set M.D := {ω.head e, ω.tail e, ω.head f, ω.tail f}
      rcases hne with h1 | h2
      · let S₁ : Set M.D := {ω.head e, M.edgeRev (ω.head e), ω.head f, M.edgeRev (ω.head f)}
        have hS : S₀ = S₁ := by simp only [S₀, S₁, MapOrientation.edgeRev_head]
        have hfn (x : M.D) (hx₀ : x ∈ S₀) (hx₁ : x ∈ S₁) :=
          firstReturn_apply_eq_of_eq τ hS hx₀ hx₁
        have p1 : (firstReturn τ S₁ ⟨ω.head e, Or.inl rfl⟩).1 = ω.head f :=
          (hfn (ω.head e) (Or.inl rfl) (Or.inl rfl)).trans h1.1
        have p2 : (firstReturn τ S₁ ⟨ω.head f, Or.inr (Or.inr (Or.inl rfl))⟩).1 =
            M.edgeRev (ω.head e) :=
          (hfn (ω.head f) (Or.inr (Or.inr (Or.inl rfl)))
            (Or.inr (Or.inr (Or.inl rfl)))).trans
            (h1.2.1.trans (MapOrientation.edgeRev_head ω e).symm)
        have p3 : (firstReturn τ S₁ ⟨M.edgeRev (ω.head e), Or.inr (Or.inl rfl)⟩).1 =
            M.edgeRev (ω.head f) := by
          have hsub : (⟨M.edgeRev (ω.head e), Or.inr (Or.inl rfl)⟩ : {d // d ∈ S₁}) =
              ⟨ω.tail e, by simp [S₁, MapOrientation.edgeRev_head]⟩ :=
            Subtype.ext (MapOrientation.edgeRev_head ω e)
          rw [hsub]
          exact (hfn (ω.tail e) (Or.inr (Or.inl rfl)) _).trans
            (h1.2.2.1.trans (MapOrientation.edgeRev_head ω f).symm)
        have p4 : (firstReturn τ S₁ ⟨M.edgeRev (ω.head f), Or.inr (Or.inr (Or.inr rfl))⟩).1 =
            ω.head e := by
          have hsub : (⟨M.edgeRev (ω.head f), Or.inr (Or.inr (Or.inr rfl))⟩ : {d // d ∈ S₁}) =
              ⟨ω.tail f, by simp [S₁, MapOrientation.edgeRev_head]⟩ :=
            Subtype.ext (MapOrientation.edgeRev_head ω f)
          rw [hsub]
          exact (hfn (ω.tail f) (Or.inr (Or.inr (Or.inr rfl))) _).trans h1.2.2.2
        exact ⟨hef, ω.head e, ω.head f, ω.edgeOf_head e, ω.edgeOf_head f,
          Subtype.ext p1, Subtype.ext p2, Subtype.ext p3, Subtype.ext p4⟩
      · let S₂ : Set M.D := {ω.head e, M.edgeRev (ω.head e), ω.tail f, M.edgeRev (ω.tail f)}
        have hS : S₀ = S₂ := by
          ext x
          simp only [S₀, S₂, Set.mem_insert_iff, Set.mem_singleton_iff,
            MapOrientation.edgeRev_head, MapOrientation.edgeRev_tail]
          tauto
        have hfn (x : M.D) (hx₀ : x ∈ S₀) (hx₂ : x ∈ S₂) :=
          firstReturn_apply_eq_of_eq τ hS hx₀ hx₂
        have p1 : (firstReturn τ S₂ ⟨ω.head e, Or.inl rfl⟩).1 = ω.tail f :=
          (hfn (ω.head e) (Or.inl rfl) (Or.inl rfl)).trans h2.1
        have p2 : (firstReturn τ S₂ ⟨ω.tail f, Or.inr (Or.inr (Or.inl rfl))⟩).1 =
            M.edgeRev (ω.head e) :=
          (hfn (ω.tail f) (Or.inr (Or.inr (Or.inr rfl)))
            (Or.inr (Or.inr (Or.inl rfl)))).trans
            (h2.2.1.trans (MapOrientation.edgeRev_head ω e).symm)
        have p3 : (firstReturn τ S₂ ⟨M.edgeRev (ω.head e), Or.inr (Or.inl rfl)⟩).1 =
            M.edgeRev (ω.tail f) := by
          have hsub : (⟨M.edgeRev (ω.head e), Or.inr (Or.inl rfl)⟩ : {d // d ∈ S₂}) =
              ⟨ω.tail e, by simp [S₂, MapOrientation.edgeRev_head]⟩ :=
            Subtype.ext (MapOrientation.edgeRev_head ω e)
          rw [hsub]
          exact (hfn (ω.tail e) (Or.inr (Or.inl rfl)) _).trans
            (h2.2.2.1.trans (MapOrientation.edgeRev_tail ω f).symm)
        have p4 : (firstReturn τ S₂ ⟨M.edgeRev (ω.tail f), Or.inr (Or.inr (Or.inr rfl))⟩).1 =
            ω.head e := by
          have hsub : (⟨M.edgeRev (ω.tail f), Or.inr (Or.inr (Or.inr rfl))⟩ : {d // d ∈ S₂}) =
              ⟨ω.head f, by simp [S₂, MapOrientation.edgeRev_tail]⟩ :=
            Subtype.ext (MapOrientation.edgeRev_tail ω f)
          rw [hsub]
          exact (hfn (ω.head f) (Or.inr (Or.inr (Or.inl rfl))) _).trans h2.2.2.2
        exact ⟨hef, ω.head e, ω.tail f, ω.edgeOf_head e, ω.edgeOf_tail f,
          Subtype.ext p1, Subtype.ext p2, Subtype.ext p3, Subtype.ext p4⟩

/-- `AreInterlacedIn M (partialDual M T).rot e f` holds iff `interlaceMatrix M ω T e f ≠ 0`. -/
theorem areInterlacedIn_partialDual_iff {M : PaperLib.RibbonGraph.{u}} (ω : MapOrientation M)
    (T : Finset M.Edge) (e f : M.Edge) :
    AreInterlacedIn M (partialDual M T).rot e f ↔ interlaceMatrix M ω T e f ≠ 0 :=
  areInterlacedIn_iff_interlaceEntry_ne_zero ω

/-- `AreInterlacedEdges B e f` holds iff `bouquetInterlaceMatrix B ω e f ≠ 0`. -/
theorem areInterlacedEdges_iff {B : PaperLib.RibbonGraph.{u}} (ω : MapOrientation B)
    (e f : B.Edge) : AreInterlacedEdges B e f ↔ bouquetInterlaceMatrix B ω e f ≠ 0 := by
  rw [areInterlacedEdges_def, bouquetInterlaceMatrix_apply]
  exact areInterlacedIn_iff_interlaceEntry_ne_zero ω

/-- For a cyclic permutation `τ` on `M.D` and an edge `e`, the minimal positive step `s ≥ 1` with
`(τ ^ s) (ω.head e) = ω.tail e`. -/
noncomputable def headToTailSteps (M : PaperLib.RibbonGraph.{u}) (ω : MapOrientation M)
    (τ : Equiv.Perm M.D) (e : M.Edge) : ℕ :=
  @Equiv.Perm.firstReturnTime M.D _ τ (fun d ↦ d = ω.head e ∨ d = ω.tail e) (Classical.decPred _)
    ⟨ω.head e, Or.inl rfl⟩

/-- The strict dart interval `dartInterval M ω τ e` of darts strictly between `ω.head e` and
`ω.tail e` along `τ`. -/
noncomputable def dartInterval (M : PaperLib.RibbonGraph.{u}) (ω : MapOrientation M)
    (τ : Equiv.Perm M.D) (e : M.Edge) : Finset M.D :=
  (Finset.Ico 1 (headToTailSteps M ω τ e)).image fun k ↦ (τ ^ k) (ω.head e)

/-- For a cyclic permutation on a finite type `D`, the minimal period of every element equals
`Fintype.card D`. -/
theorem minimalPeriod_eq_card_of_isCyclicPerm {D : Type*} [Fintype D] {τ : Equiv.Perm D}
    (hτ : IsCyclicPerm τ) (x : D) : Function.minimalPeriod τ x = Fintype.card D := by
  rw [Equiv.Perm.minimalPeriod_eq_natCard_of_forall_sameCycle τ (isCyclicPerm_iff.mp hτ x) x,
    Nat.card_eq_fintype_card]

/-- Specification of `headToTailSteps M ω τ e` under a cyclic dart permutation `τ`. -/
theorem headToTailSteps_spec (M : PaperLib.RibbonGraph.{u})
    (ω : MapOrientation M) (τ : Equiv.Perm M.D) (hτ : IsCyclicPerm τ) (e : M.Edge) :
    let s := headToTailSteps M ω τ e
    0 < s ∧ s < Fintype.card M.D ∧ (τ ^ s) (ω.head e) = ω.tail e ∧
      ∀ k : ℕ, 0 < k → k < s →
        (τ ^ k) (ω.head e) ≠ ω.head e ∧ (τ ^ k) (ω.head e) ≠ ω.tail e := by
  classical
  let p : M.D → Prop := fun d ↦ d = ω.head e ∨ d = ω.tail e
  let iP : DecidablePred p := Classical.decPred _
  let x : {d : M.D // p d} := ⟨ω.head e, Or.inl rfl⟩
  let s := headToTailSteps M ω τ e
  have hs_pos : 0 < s := @Equiv.Perm.firstReturnTime_pos M.D _ τ p iP x
  have hs_mem : p ((τ ^ s) x.1) := @Equiv.Perm.pow_firstReturnTime_apply_prop M.D _ τ p iP x
  have hs_lt : ∀ k, 0 < k → k < s → ¬ p ((τ ^ k) x.1) := fun k hk0 hks ↦
    @Equiv.Perm.not_prop_pow_apply_of_lt_firstReturnTime M.D _ τ p iP x k hk0 hks
  have hper : Function.minimalPeriod τ (ω.head e) = Fintype.card M.D :=
    minimalPeriod_eq_card_of_isCyclicPerm hτ (ω.head e)
  obtain ⟨m, hm_pos, hm_eq⟩ :=
    (isCyclicPerm_iff.mp hτ (ω.head e) (ω.tail e)).exists_pos_pow_eq_of_mem_periodicPts
      (τ.injective.mem_periodicPts (ω.head e))
  have hm_lt : ∃ m' : ℕ, 0 < m' ∧ m' < Fintype.card M.D ∧ (τ ^ m') (ω.head e) = ω.tail e := by
    refine ⟨m % Fintype.card M.D, ?_, Nat.mod_lt _ (Fintype.card_pos_iff.mpr ⟨ω.head e⟩), ?_⟩
    · rw [Nat.pos_iff_ne_zero]; intro h0
      have hdvd : Function.minimalPeriod τ (ω.head e) ∣ m := hper ▸ Nat.dvd_of_mod_eq_zero h0
      have hpow : (τ ^ m) (ω.head e) = ω.head e := by
        simpa [Equiv.Perm.coe_pow] using
          ((Function.isPeriodicPt_iff_minimalPeriod_dvd).mpr hdvd).eq
      exact ω.head_ne_tail e (hpow.symm.trans hm_eq)
    · rw [Equiv.Perm.coe_pow, ← hper]
      simpa [Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq] using hm_eq
  obtain ⟨m', hm'_pos, hm'_lt, hm'_eq⟩ := hm_lt
  have hs_le_m' : s ≤ m' :=
    @Equiv.Perm.firstReturnTime_le_of_pow_apply_prop M.D _ τ p iP x m' hm'_pos (Or.inr hm'_eq)
  have hs_tail : (τ ^ s) (ω.head e) = ω.tail e := by
    rcases hs_mem with hhead | htail
    · have hdvd : Fintype.card M.D ∣ s := by
        rw [← hper]
        refine Function.isPeriodicPt_iff_minimalPeriod_dvd.mp ?_
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
        exact hhead
      have hle : Fintype.card M.D ≤ s := Nat.le_of_dvd hs_pos hdvd
      omega
    · exact htail
  refine ⟨hs_pos, Nat.lt_of_le_of_lt hs_le_m' hm'_lt, hs_tail, fun k hk0 hks ↦ ?_⟩
  have hn := hs_lt k hk0 hks
  exact ⟨fun h ↦ hn (Or.inl h), fun h ↦ hn (Or.inr h)⟩

private lemma zpow_mod_card_eq_of_isCyclicPerm {D : Type*} [Fintype D] {τ : Equiv.Perm D}
    (hτ : IsCyclicPerm τ) (x : D) (k : ℤ) :
    (τ ^ k) x = (τ ^ (k % (Fintype.card D : ℤ)).toNat) x := by
  have : Nonempty D := ⟨x⟩
  have hper := minimalPeriod_eq_card_of_isCyclicPerm hτ x
  have hn : 0 < (Fintype.card D : ℤ) := Int.natCast_pos.mpr Fintype.card_pos
  have hnonneg : 0 ≤ k % (Fintype.card D : ℤ) := Int.emod_nonneg k hn.ne'
  rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, Equiv.Perm.zpow_eq_zpow_iff_minimalPeriod_dvd,
    hper]
  have hdiv := Int.mul_ediv_add_emod k (Fintype.card D : ℤ)
  exact ⟨k / (Fintype.card D : ℤ), by linarith⟩

/-- Two bounded powers of a cyclic permutation agree at `x` iff their exponents agree. -/
theorem cyclic_pos_pow_eq_iff {D : Type*} [Fintype D] {τ : Equiv.Perm D}
    (hτ : IsCyclicPerm τ) (x : D) {j k : ℕ} (hj : j < Fintype.card D) (hk : k < Fintype.card D) :
    (τ ^ j) x = (τ ^ k) x ↔ j = k := by
  have hper := minimalPeriod_eq_card_of_isCyclicPerm hτ x
  exact ⟨fun h ↦ Function.iterate_injOn_Iio_minimalPeriod (hper ▸ hj) (hper ▸ hk) h,
    fun h ↦ h ▸ rfl⟩

/-- Unique exponent `k < Fintype.card D` sending `x₀` to `d` under a cyclic permutation `τ`. -/
noncomputable def cyclicIdx {D : Type*} [Fintype D] {τ : Equiv.Perm D}
    (hτ : IsCyclicPerm τ) (x₀ d : D) : ℕ :=
  Classical.choose <| show ∃ k < Fintype.card D, (τ ^ k) x₀ = d from by
    have : Nonempty D := ⟨x₀⟩
    obtain ⟨m, hm⟩ := isCyclicPerm_iff.mp hτ x₀ d
    have hn : 0 < (Fintype.card D : ℤ) := Int.natCast_pos.mpr Fintype.card_pos
    refine ⟨(m % (Fintype.card D : ℤ)).toNat, ?_, ?_⟩
    · have := Int.emod_lt_of_pos m hn; have := Int.emod_nonneg m hn.ne'; omega
    · rw [← zpow_mod_card_eq_of_isCyclicPerm hτ x₀ m, hm]

/-- Specification of `cyclicIdx hτ x₀ d`. -/
theorem cyclicIdx_spec {D : Type*} [Fintype D] {τ : Equiv.Perm D}
    (hτ : IsCyclicPerm τ) (x₀ d : D) :
    cyclicIdx hτ x₀ d < Fintype.card D ∧ (τ ^ cyclicIdx hτ x₀ d) x₀ = d :=
  Classical.choose_spec
    (show ∃ k < Fintype.card D, (τ ^ k) x₀ = d from by
      have : Nonempty D := ⟨x₀⟩
      obtain ⟨m, hm⟩ := isCyclicPerm_iff.mp hτ x₀ d
      have hn : 0 < (Fintype.card D : ℤ) := Int.natCast_pos.mpr Fintype.card_pos
      exact ⟨(m % (Fintype.card D : ℤ)).toNat,
        by have := Int.emod_lt_of_pos m hn; have := Int.emod_nonneg m hn.ne'; omega,
        by rw [← zpow_mod_card_eq_of_isCyclicPerm hτ x₀ m, hm]⟩)

/-- `cyclicIdx` inverts `(τ ^ k) x₀` for `k < Fintype.card D`. -/
theorem cyclicIdx_pow {D : Type*} [Fintype D] {τ : Equiv.Perm D}
    (hτ : IsCyclicPerm τ) (x₀ : D) {k : ℕ} (hk : k < Fintype.card D) :
    cyclicIdx hτ x₀ ((τ ^ k) x₀) = k :=
  (cyclic_pos_pow_eq_iff hτ x₀ (cyclicIdx_spec hτ x₀ _).1 hk).mp (cyclicIdx_spec hτ x₀ _).2

/-- `cyclicIdx` at the basepoint `x₀` is `0`. -/
@[simp]
theorem cyclicIdx_zero {D : Type*} [Fintype D] {τ : Equiv.Perm D}
    (hτ : IsCyclicPerm τ) (x₀ : D) : cyclicIdx hτ x₀ x₀ = 0 := by
  simpa using cyclicIdx_pow hτ x₀ (Fintype.card_pos_iff.mpr ⟨x₀⟩)

/-- `headToTailSteps M ω τ e` equals `cyclicIdx hτ (ω.head e) (ω.tail e)`. -/
theorem headToTailSteps_eq_cyclicIdx {M : PaperLib.RibbonGraph.{u}} (ω : MapOrientation M)
    {τ : Equiv.Perm M.D} (hτ : IsCyclicPerm τ) (e : M.Edge) :
    headToTailSteps M ω τ e = cyclicIdx hτ (ω.head e) (ω.tail e) := by
  have hs := headToTailSteps_spec M ω τ hτ e
  have ht := cyclicIdx_spec hτ (ω.head e) (ω.tail e)
  exact (cyclic_pos_pow_eq_iff hτ (ω.head e) hs.2.1 ht.1).mp (hs.2.2.1.trans ht.2.symm)

/-- Membership in `dartInterval M ω τ e` in terms of `cyclicIdx`. -/
theorem mem_dartInterval_iff_cyclicIdx {M : PaperLib.RibbonGraph.{u}} (ω : MapOrientation M)
    {τ : Equiv.Perm M.D} (hτ : IsCyclicPerm τ) (e : M.Edge) (d : M.D) :
    d ∈ dartInterval M ω τ e ↔
      0 < cyclicIdx hτ (ω.head e) d ∧
        cyclicIdx hτ (ω.head e) d < headToTailSteps M ω τ e := by
  have hs := headToTailSteps_spec M ω τ hτ e
  have hd := cyclicIdx_spec hτ (ω.head e) d
  simp only [dartInterval, Finset.mem_image, Finset.mem_Ico]
  refine ⟨fun ⟨k, ⟨hk1, hks⟩, hkd⟩ ↦ ?_,
    fun ⟨hd0, hds⟩ ↦ ⟨cyclicIdx hτ (ω.head e) d, ⟨hd0, hds⟩, hd.2⟩⟩
  have hkeq : k = cyclicIdx hτ (ω.head e) d :=
    (cyclic_pos_pow_eq_iff hτ (ω.head e) (lt_trans hks hs.2.1) hd.1).mp (hkd.trans hd.2.symm)
  omega

/-- The head dart `ω.head e` does not lie in `dartInterval M ω τ e`. -/
theorem head_notMem_dartInterval {M : PaperLib.RibbonGraph.{u}} (ω : MapOrientation M)
    {τ : Equiv.Perm M.D} (hτ : IsCyclicPerm τ) (e : M.Edge) :
    ω.head e ∉ dartInterval M ω τ e := by
  rw [mem_dartInterval_iff_cyclicIdx ω hτ e, cyclicIdx_zero]
  omega

/-- The tail dart `ω.tail e` does not lie in `dartInterval M ω τ e`. -/
theorem tail_notMem_dartInterval {M : PaperLib.RibbonGraph.{u}} (ω : MapOrientation M)
    {τ : Equiv.Perm M.D} (hτ : IsCyclicPerm τ) (e : M.Edge) :
    ω.tail e ∉ dartInterval M ω τ e := by
  rw [mem_dartInterval_iff_cyclicIdx ω hτ e, headToTailSteps_eq_cyclicIdx ω hτ e]
  omega

private lemma firstReturn_four_step_from_idx {D : Type*} [Fintype D] {τ : Equiv.Perm D}
    (hτ : IsCyclicPerm τ) {x₀ a b c d : D}
    (ha : cyclicIdx hτ x₀ a < cyclicIdx hτ x₀ b)
    (hb : cyclicIdx hτ x₀ b < cyclicIdx hτ x₀ c)
    (hc : cyclicIdx hτ x₀ c < cyclicIdx hτ x₀ d) :
    let S : Set D := {a, b, c, d}
    let ρ := firstReturn τ S
    (ρ ⟨a, Or.inl rfl⟩).1 = b ∧
    (ρ ⟨b, Or.inr (Or.inl rfl)⟩).1 = c ∧
    (ρ ⟨c, Or.inr (Or.inr (Or.inl rfl))⟩).1 = d ∧
    (ρ ⟨d, Or.inr (Or.inr (Or.inr rfl))⟩).1 = a := by
  classical
  let S : Set D := {a, b, c, d}
  let iS : DecidablePred (· ∈ S) := Classical.decPred _
  let ia := cyclicIdx hτ x₀ a; let ib := cyclicIdx hτ x₀ b
  let ic := cyclicIdx hτ x₀ c; let id' := cyclicIdx hτ x₀ d
  have ha_s := cyclicIdx_spec hτ x₀ a; have hb_s := cyclicIdx_spec hτ x₀ b
  have hc_s := cyclicIdx_spec hτ x₀ c; have hd_s := cyclicIdx_spec hτ x₀ d
  let N := Fintype.card D
  have hper := minimalPeriod_eq_card_of_isCyclicPerm hτ x₀
  have hpowN : (τ ^ N) x₀ = x₀ := by
    have hp := Function.iterate_minimalPeriod (f := τ) (x := x₀)
    rwa [hper, ← Equiv.Perm.coe_pow] at hp
  have hper_any (z : D) : Function.minimalPeriod τ z = N :=
    minimalPeriod_eq_card_of_isCyclicPerm hτ z
  have hstep : ∀ (x y : {z : D // z ∈ S}) (k : ℕ), 0 < k → k < N → (τ ^ k) x.1 = y.1 →
      (∀ z ∈ S, z = x.1 ∨ z = y.1 ∨ ∃ m : ℕ, k < m ∧ m < N ∧ (τ ^ m) x.1 = z) →
      (firstReturn τ S x).1 = y.1 := by
    intro x y k hk0 hkN hxy hnot
    have htime : @Equiv.Perm.firstReturnTime D _ τ (· ∈ S) iS x = k := by
      rw [@Equiv.Perm.firstReturnTime_eq_iff D _ τ (· ∈ S) iS]
      refine ⟨hk0, hxy ▸ y.2, fun r hr0 hrk hz ↦ ?_⟩
      rcases hnot ((τ ^ r) x.1) hz with hr | hr | ⟨m, hkm, hmN, hm⟩
      · have hdvd : N ∣ r := by
          rw [← hper_any x.1]
          refine Function.isPeriodicPt_iff_minimalPeriod_dvd.mp ?_
          rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
          exact hr
        exact absurd (Nat.le_of_dvd hr0 hdvd) (by omega)
      · have h_inj : (τ ^ (k - r)) y.1 = y.1 := by
          have h1 : (τ ^ (k - r)) ((τ ^ r) x.1) = (τ ^ k) x.1 := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hrk.le]
          rw [hr, hxy] at h1
          exact h1
        have hdvd : N ∣ k - r := by
          rw [← hper_any y.1]
          refine Function.isPeriodicPt_iff_minimalPeriod_dvd.mp ?_
          rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
          exact h_inj
        exact absurd (Nat.le_of_dvd (Nat.sub_pos_of_lt hrk) hdvd) (by omega)
      · have hmeq : r = m := Function.iterate_injOn_Iio_minimalPeriod
          (hper_any x.1 ▸ lt_trans hrk (lt_trans hkm hmN)) (hper_any x.1 ▸ hmN) hm.symm
        omega
    rw [firstReturn_eq_perm τ S iS]
    change ((@Equiv.Perm.firstReturn D _ τ (· ∈ S) iS x : {z : D // z ∈ S}) : D) = y.1
    rw [Equiv.Perm.coe_firstReturn_apply, htime, hxy]
  have hd (x y : D) (ix iy : ℕ) (hix : (τ ^ ix) x₀ = x) (hiy : (τ ^ iy) x₀ = y)
      (hle : ix ≤ iy) : (τ ^ (iy - ix)) x = y := by
    rw [← hix, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle, hiy]
  have hw (x y : D) (ix iy : ℕ) (hix : (τ ^ ix) x₀ = x) (hiy : (τ ^ iy) x₀ = y)
      (hixN : ix ≤ N) : (τ ^ (N - ix + iy)) x = y := by
    rw [← hix, ← Equiv.Perm.mul_apply, ← pow_add,
      show N - ix + iy + ix = iy + N by omega, pow_add, Equiv.Perm.mul_apply, hpowN, hiy]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hstep _ ⟨b, Or.inr (Or.inl rfl)⟩ (ib - ia) (by omega) (by omega)
        (hd a b ia ib ha_s.2 hb_s.2 ha.le) ?_
    rintro z (hz | hz | hz | hz) <;> rw [hz]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨ic - ia, by omega, by omega, hd a c ia ic ha_s.2 hc_s.2 (by omega)⟩)
    · exact Or.inr (Or.inr ⟨id' - ia, by omega, by omega, hd a d ia id' ha_s.2 hd_s.2 (by omega)⟩)
  · refine hstep _ ⟨c, Or.inr (Or.inr (Or.inl rfl))⟩ (ic - ib) (by omega) (by omega)
        (hd b c ib ic hb_s.2 hc_s.2 hb.le) ?_
    rintro z (hz | hz | hz | hz) <;> rw [hz]
    · exact Or.inr (Or.inr ⟨N - ib + ia, by omega, by omega, hw b a ib ia hb_s.2 ha_s.2 hb_s.1.le⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨id' - ib, by omega, by omega, hd b d ib id' hb_s.2 hd_s.2 (by omega)⟩)
  · refine hstep _ ⟨d, Or.inr (Or.inr (Or.inr rfl))⟩ (id' - ic) (by omega) (by omega)
      (hd c d ic id' hc_s.2 hd_s.2 hc.le) ?_
    rintro z (hz | hz | hz | hz) <;> rw [hz]
    · exact Or.inr (Or.inr ⟨N - ic + ia, by omega, by omega, hw c a ic ia hc_s.2 ha_s.2 hc_s.1.le⟩)
    · exact Or.inr (Or.inr ⟨N - ic + ib, by omega, by omega, hw c b ic ib hc_s.2 hb_s.2 hc_s.1.le⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · refine hstep _ ⟨a, Or.inl rfl⟩ (N - id' + ia) (by omega) (by omega)
      (hw d a id' ia hd_s.2 ha_s.2 hd_s.1.le) ?_
    rintro z (hz | hz | hz | hz) <;> rw [hz]
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨N - id' + ib, by omega, by omega,
        hw d b id' ib hd_s.2 hb_s.2 hd_s.1.le⟩)
    · exact Or.inr (Or.inr ⟨N - id' + ic, by omega, by omega,
        hw d c id' ic hd_s.2 hc_s.2 hd_s.1.le⟩)
    · exact Or.inl rfl

private lemma quadSign_of_idx {D : Type*} [Fintype D] {τ : Equiv.Perm D} (hτ : IsCyclicPerm τ)
    {x₀ a b c d : D}
    (ha : cyclicIdx hτ x₀ a < cyclicIdx hτ x₀ b)
    (hb : cyclicIdx hτ x₀ b < cyclicIdx hτ x₀ c)
    (hc : cyclicIdx hτ x₀ c < cyclicIdx hτ x₀ d) :
    (firstReturn τ {a, b, c, d} ⟨a, Or.inl rfl⟩).1 = b ∧
    (firstReturn τ {a, b, c, d} ⟨b, Or.inr (Or.inl rfl)⟩).1 = c ∧
    (firstReturn τ {a, b, c, d} ⟨c, Or.inr (Or.inr (Or.inl rfl))⟩).1 = d ∧
    (firstReturn τ {a, b, c, d} ⟨d, Or.inr (Or.inr (Or.inr rfl))⟩).1 = a :=
  firstReturn_four_step_from_idx hτ ha hb hc

private lemma quadSign_pos_of_idx {D : Type*} [Fintype D] {τ : Equiv.Perm D} (hτ : IsCyclicPerm τ)
    {x₀ a a' b b' : D}
    (h1 : cyclicIdx hτ x₀ a < cyclicIdx hτ x₀ b)
    (h2 : cyclicIdx hτ x₀ b < cyclicIdx hτ x₀ a')
    (h3 : cyclicIdx hτ x₀ a' < cyclicIdx hτ x₀ b') :
    quadSign τ a a' b b' = 1 := by
  classical
  have hord := quadSign_of_idx hτ h1 h2 h3
  have hS : ({a, b, a', b'} : Set D) = {a, a', b, b'} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hfn (x : D) (hx₁ : x ∈ ({a, b, a', b'} : Set D)) (hx₂ : x ∈ ({a, a', b, b'} : Set D)) :=
    firstReturn_apply_eq_of_eq τ hS hx₁ hx₂
  have hc : (firstReturn τ ({a, a', b, b'} : Set D) ⟨a, Or.inl rfl⟩).1 = b ∧
      (firstReturn τ ({a, a', b, b'} : Set D) ⟨b, Or.inr (Or.inr (Or.inl rfl))⟩).1 = a' ∧
      (firstReturn τ ({a, a', b, b'} : Set D) ⟨a', Or.inr (Or.inl rfl)⟩).1 = b' ∧
      (firstReturn τ ({a, a', b, b'} : Set D) ⟨b', Or.inr (Or.inr (Or.inr rfl))⟩).1 = a :=
    ⟨(hfn a (Or.inl rfl) _).trans hord.1,
     (hfn b (Or.inr (Or.inl rfl)) _).trans hord.2.1,
     (hfn a' (Or.inr (Or.inr (Or.inl rfl))) _).trans hord.2.2.1,
     (hfn b' (Or.inr (Or.inr (Or.inr rfl))) _).trans hord.2.2.2⟩
  rw [quadSign_eq_val]
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]

private lemma quadSign_zero_of_idx {D : Type*} [Fintype D] {τ : Equiv.Perm D} (hτ : IsCyclicPerm τ)
    {x₀ a b c d : D}
    (ha : cyclicIdx hτ x₀ a < cyclicIdx hτ x₀ b)
    (hb : cyclicIdx hτ x₀ b < cyclicIdx hτ x₀ c)
    (hc : cyclicIdx hτ x₀ c < cyclicIdx hτ x₀ d)
    (hcd : c ≠ d) (hbc : b ≠ c) (_hbd : b ≠ d) :
    quadSign τ a d b c = 0 := by
  classical
  have hord := quadSign_of_idx hτ ha hb hc
  have hS : ({a, b, c, d} : Set D) = {a, d, b, c} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hfn (x : D) (hx₁ : x ∈ ({a, b, c, d} : Set D)) (hx₂ : x ∈ ({a, d, b, c} : Set D)) :=
    firstReturn_apply_eq_of_eq τ hS hx₁ hx₂
  rw [quadSign_eq_val]
  have h1 : (firstReturn τ ({a, d, b, c} : Set D) ⟨a, Or.inl rfl⟩).1 = b :=
    (hfn a (Or.inl rfl) _).trans hord.1
  have h2 : (firstReturn τ ({a, d, b, c} : Set D) ⟨b, Or.inr (Or.inr (Or.inl rfl))⟩).1 = c :=
    (hfn b (Or.inr (Or.inl rfl)) _).trans hord.2.1
  dsimp only
  split_ifs with ha1 ha2
  · exact absurd (h2.symm.trans ha1.2.1) hcd
  · exact absurd (h1.symm.trans ha2.2.1) hbc
  · rfl

private lemma quadSign_zero_of_idx' {D : Type*} [Fintype D] {τ : Equiv.Perm D} (hτ : IsCyclicPerm τ)
    {x₀ a b c d : D}
    (ha : cyclicIdx hτ x₀ a < cyclicIdx hτ x₀ b)
    (hb : cyclicIdx hτ x₀ b < cyclicIdx hτ x₀ c)
    (hc : cyclicIdx hτ x₀ c < cyclicIdx hτ x₀ d)
    (hbd : b ≠ d) (hbc : b ≠ c) :
    quadSign τ a b c d = 0 := by
  classical
  have hord := quadSign_of_idx hτ ha hb hc
  rw [quadSign_eq_val]
  dsimp only
  split_ifs with ha1 ha2
  · exact absurd (hord.1.symm.trans ha1.1) hbc
  · exact absurd (hord.1.symm.trans ha2.2.1) hbd
  · rfl

/-- **Dart-interval characterization of `interlaceEntry`**: for ANY cyclic permutation `τ` on
`M.D` and ALL edges `e, f : M.Edge` (including `e = f`),
`interlaceEntry M ω τ e f = [ω.head f ∈ dartInterval M ω τ e] - [ω.tail f ∈ dartInterval M ω τ e]`.
-/
theorem interlaceEntry_eq_dartInterval_diff {M : PaperLib.RibbonGraph.{u}} (ω : MapOrientation M)
    {τ : Equiv.Perm M.D} (hτ : IsCyclicPerm τ) (e f : M.Edge) :
    interlaceEntry M ω τ e f =
      (if ω.head f ∈ dartInterval M ω τ e then 1 else 0) -
        (if ω.tail f ∈ dartInterval M ω τ e then 1 else 0) := by
  by_cases hef : e = f
  · subst hef
    simp [interlaceEntry_self, head_notMem_dartInterval ω hτ e, tail_notMem_dartInterval ω hτ e]
  · have hne := fourDart_pairwise_ne ω hef
    let eh := ω.head e; let et := ω.tail e; let fh := ω.head f; let ft := ω.tail f
    let iet := cyclicIdx hτ eh et; let ifh := cyclicIdx hτ eh fh; let ift := cyclicIdx hτ eh ft
    have h0 : cyclicIdx hτ eh eh = 0 := cyclicIdx_zero hτ eh
    have hiet_pos : 0 < iet := Nat.pos_of_ne_zero fun h ↦ hne.1
      ((cyclicIdx_spec hτ eh eh).2.symm.trans (by rw [h0, ← h, (cyclicIdx_spec hτ eh et).2]))
    have hifh_pos : 0 < ifh := Nat.pos_of_ne_zero fun h ↦ hne.2.1
      ((cyclicIdx_spec hτ eh eh).2.symm.trans (by rw [h0, ← h, (cyclicIdx_spec hτ eh fh).2]))
    have hift_pos : 0 < ift := Nat.pos_of_ne_zero fun h ↦ hne.2.2.1
      ((cyclicIdx_spec hτ eh eh).2.symm.trans (by rw [h0, ← h, (cyclicIdx_spec hτ eh ft).2]))
    have hifh_ne_iet : ifh ≠ iet := fun h ↦ hne.2.2.2.1.symm
      ((cyclicIdx_spec hτ eh fh).2.symm.trans (by
        change (τ ^ ifh) eh = et; rw [h]; exact (cyclicIdx_spec hτ eh et).2))
    have hift_ne_iet : ift ≠ iet := fun h ↦ hne.2.2.2.2.1.symm
      ((cyclicIdx_spec hτ eh ft).2.symm.trans (by
        change (τ ^ ift) eh = et; rw [h]; exact (cyclicIdx_spec hτ eh et).2))
    have hifh_ne_ift : ifh ≠ ift := fun h ↦ hne.2.2.2.2.2
      ((cyclicIdx_spec hτ eh fh).2.symm.trans (by
        change (τ ^ ifh) eh = ft; rw [h]; exact (cyclicIdx_spec hτ eh ft).2))
    have hhead : fh ∈ dartInterval M ω τ e ↔ ifh < iet := by
      rw [mem_dartInterval_iff_cyclicIdx ω hτ e fh, headToTailSteps_eq_cyclicIdx ω hτ e]
      exact and_iff_right hifh_pos
    have htail : ft ∈ dartInterval M ω τ e ↔ ift < iet := by
      rw [mem_dartInterval_iff_cyclicIdx ω hτ e ft, headToTailSteps_eq_cyclicIdx ω hτ e]
      exact and_iff_right hift_pos
    rw [interlaceEntry_eq_quadSign ω τ hef]
    by_cases hfh : ifh < iet <;> by_cases hft : ift < iet
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hhead.mpr hfh) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (htail.mpr hft) h), sub_self]
      rcases lt_or_gt_of_ne hifh_ne_ift with hlt | hgt
      · exact quadSign_zero_of_idx hτ (by rw [h0]; exact hifh_pos) hlt hft
          hne.2.2.2.2.1.symm hne.2.2.2.2.2 hne.2.2.2.1.symm
      · rw [← neg_neg (quadSign τ _ _ _ _), ← quadSign_swap_snd τ hne, neg_eq_zero]
        exact quadSign_zero_of_idx hτ (by rw [h0]; exact hift_pos) hgt hfh
          hne.2.2.2.1.symm hne.2.2.2.2.2.symm hne.2.2.2.2.1.symm
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hhead.mpr hfh) h),
        ite_eq_right_iff.mpr (fun h ↦ absurd (htail.mp h) hft), sub_zero]
      have hift_gt : iet < ift := lt_of_le_of_ne (not_lt.mp hft) hift_ne_iet.symm
      exact quadSign_pos_of_idx hτ (by rw [h0]; exact hifh_pos) hfh hift_gt
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hhead.mp h) hfh),
        ite_eq_left_iff.mpr (fun h ↦ absurd (htail.mpr hft) h), zero_sub]
      have hifh_gt : iet < ifh := lt_of_le_of_ne (not_lt.mp hfh) hifh_ne_iet.symm
      rw [← neg_neg (quadSign τ eh et fh ft), ← quadSign_swap_snd τ hne, neg_inj]
      exact quadSign_pos_of_idx hτ (by rw [h0]; exact hift_pos) hft hifh_gt
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hhead.mp h) hfh),
        ite_eq_right_iff.mpr (fun h ↦ absurd (htail.mp h) hft), sub_self]
      have hifh_gt : iet < ifh := lt_of_le_of_ne (not_lt.mp hfh) hifh_ne_iet.symm
      have hift_gt : iet < ift := lt_of_le_of_ne (not_lt.mp hft) hift_ne_iet.symm
      rcases lt_or_gt_of_ne hifh_ne_ift with hlt | hgt
      · exact quadSign_zero_of_idx' hτ (by rw [h0]; exact hiet_pos) hifh_gt hlt
          hne.2.2.2.2.1 hne.2.2.2.1
      · rw [← neg_neg (quadSign τ _ _ _ _), ← quadSign_swap_snd τ hne, neg_eq_zero]
        exact quadSign_zero_of_idx' hτ (by rw [h0]; exact hiet_pos) hift_gt hgt
          hne.2.2.2.1 hne.2.2.2.2.1

/-! ### 2. Submaps, partial duals, edge-direction reversal, and mirror map symmetries -/

/-- `bouquetInterlaceMatrix` of an induced submap `B[X]` agrees with the principal submatrix
`finsetSubmatrix (bouquetInterlaceMatrix B ω) X`. -/
theorem bouquetInterlaceMatrix_submap_eq (B : PaperLib.RibbonGraph.{u}) (ω : MapOrientation B)
    (X : Finset B.Edge) :
    finsetSubmatrix (bouquetInterlaceMatrix B ω) X =
      (bouquetInterlaceMatrix (inducedSubmap B X) (ω.toInducedSubmap X)).submatrix
        (inducedSubmapEdgeEquiv B X).symm (inducedSubmapEdgeEquiv B X).symm := by
  classical
  ext e f
  let e' := (inducedSubmapEdgeEquiv B X).symm e
  let f' := (inducedSubmapEdgeEquiv B X).symm f
  have he : (inducedSubmapEdgeEquiv B X e').1 = e.1 :=
    congrArg Subtype.val ((inducedSubmapEdgeEquiv B X).apply_symm_apply e)
  have hf : (inducedSubmapEdgeEquiv B X f').1 = f.1 :=
    congrArg Subtype.val ((inducedSubmapEdgeEquiv B X).apply_symm_apply f)
  simp only [finsetSubmatrix_apply, bouquetInterlaceMatrix_apply, Matrix.submatrix_apply]
  change interlaceEntry B ω B.rot e.1 f.1 =
    interlaceEntry (inducedSubmap B X) (ω.toInducedSubmap X) (inducedSubmap B X).rot e' f'
  by_cases hef : e.1 = f.1
  · have hef' : e' = f' := congrArg (inducedSubmapEdgeEquiv B X).symm (Subtype.ext hef)
    rw [hef, hef', interlaceEntry_self, interlaceEntry_self]
  · have hef' : e' ≠ f' := fun h ↦
      hef (congrArg Subtype.val ((inducedSubmapEdgeEquiv B X).symm.injective h))
    rw [interlaceEntry_eq_quadSign ω B.rot hef,
      interlaceEntry_eq_quadSign (ω.toInducedSubmap X) (inducedSubmap B X).rot hef',
      rot_inducedSubmap]
    have h1 := quadSign_firstReturn_subset B.rot
      (U := {d : B.D | B.edgeOf d ∈ X})
      (a := ω.head e.1) (a' := ω.tail e.1) (b := ω.head f.1) (b' := ω.tail f.1)
      (by simp [e.2]) (by simp [e.2]) (by simp [f.2]) (by simp [f.2])
    have ha : (⟨ω.head e.1, by simp [e.2]⟩ : (inducedSubmap B X).D) =
        (ω.toInducedSubmap X).head e' :=
      Subtype.ext (by simp [he])
    have ha' : (⟨ω.tail e.1, by simp [e.2]⟩ : (inducedSubmap B X).D) =
        (ω.toInducedSubmap X).tail e' :=
      Subtype.ext (by simp [he])
    have hb : (⟨ω.head f.1, by simp [f.2]⟩ : (inducedSubmap B X).D) =
        (ω.toInducedSubmap X).head f' :=
      Subtype.ext (by simp [hf])
    have hb' : (⟨ω.tail f.1, by simp [f.2]⟩ : (inducedSubmap B X).D) =
        (ω.toInducedSubmap X).tail f' :=
      Subtype.ext (by simp [hf])
    rw [← ha, ← ha', ← hb, ← hb']
    exact h1.symm

/-- `bouquetInterlaceMatrix` of `partialDual M T` equals `interlaceMatrix M ω T`. -/
theorem bouquetInterlaceMatrix_partialDual (M : PaperLib.RibbonGraph.{u}) (ω : MapOrientation M)
    (T : Finset M.Edge) :
    bouquetInterlaceMatrix (partialDual M T) (ω.toPartialDual T) = interlaceMatrix M ω T := by
  ext e f
  let e₀ : M.Edge := e
  let f₀ : M.Edge := f
  change bouquetInterlaceMatrix (partialDual M T) (ω.toPartialDual T) e f =
    interlaceMatrix M ω T e₀ f₀
  rw [bouquetInterlaceMatrix_apply]
  change _ = interlaceEntry M ω (edgeRevRestrict M T * M.rot) e₀ f₀
  by_cases hef : e = f
  · subst hef; rw [interlaceEntry_self, interlaceEntry_self]
  · have hef₀ : e₀ ≠ f₀ := hef
    rw [interlaceEntry_eq_quadSign (ω.toPartialDual T) _ hef,
      interlaceEntry_eq_quadSign ω _ hef₀]
    let φ : (partialDual M T).D ≃ M.D := ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hconj : φ.permCongr (partialDual M T).rot = edgeRevRestrict M T * M.rot := by
      ext d; rfl
    have hq := quadSign_permCongr φ (partialDual M T).rot ((ω.toPartialDual T).head e)
      ((ω.toPartialDual T).tail e) ((ω.toPartialDual T).head f) ((ω.toPartialDual T).tail f)
    rw [hconj] at hq
    have h1 : φ ((ω.toPartialDual T).head e) = ω.head e₀ :=
      MapOrientation.toPartialDual_head ω T e
    have h2 : φ ((ω.toPartialDual T).tail e) = ω.tail e₀ :=
      MapOrientation.toPartialDual_tail ω T e
    have h3 : φ ((ω.toPartialDual T).head f) = ω.head f₀ :=
      MapOrientation.toPartialDual_head ω T f
    have h4 : φ ((ω.toPartialDual T).tail f) = ω.tail f₀ :=
      MapOrientation.toPartialDual_tail ω T f
    rw [h1, h2, h3, h4] at hq
    exact hq.symm

/-- Reversing the edge orientations in `S` conjugates `interlaceMatrix` by `signDiag ℤ S`, i.e.,
applies `matrixNegSet · S`. -/
theorem interlaceMatrix_reverseEdges (M : PaperLib.RibbonGraph.{u}) (ω : MapOrientation M)
    (S T : Finset M.Edge) :
    interlaceMatrix M (ω.reverseEdges S) T = matrixNegSet (interlaceMatrix M ω T) S := by
  let τ : Equiv.Perm M.D := (partialDual M T).rot
  ext e f
  rw [interlaceMatrix_apply, matrixNegSet_apply, interlaceMatrix_apply]
  change interlaceEntry M (ω.reverseEdges S) τ e f =
    if (e ∈ S) = (f ∈ S) then interlaceEntry M ω τ e f else -interlaceEntry M ω τ e f
  by_cases hef : e = f
  · subst hef; simp
  · have hne := fourDart_pairwise_ne ω hef
    have hne' : ω.head e ≠ ω.tail e ∧ ω.head e ≠ ω.tail f ∧ ω.head e ≠ ω.head f ∧
        ω.tail e ≠ ω.tail f ∧ ω.tail e ≠ ω.head f ∧ ω.tail f ≠ ω.head f :=
      ⟨hne.1, hne.2.2.1, hne.2.1, hne.2.2.2.2.1, hne.2.2.2.1, hne.2.2.2.2.2.symm⟩
    rw [interlaceEntry_eq_quadSign (ω.reverseEdges S) τ hef, interlaceEntry_eq_quadSign ω τ hef]
    by_cases he : e ∈ S <;> by_cases hf : f ∈ S
    · simp only [MapOrientation.reverseEdges_head, MapOrientation.reverseEdges_tail,
        he, hf, ite_true]
      rw [quadSign_swap_fst τ hne', quadSign_swap_snd τ hne, neg_neg]
    · simp only [MapOrientation.reverseEdges_head, MapOrientation.reverseEdges_tail,
        he, hf, ite_true, ite_false]
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun h : True = False ↦ h ▸ trivial),
        quadSign_swap_fst τ hne]
    · simp only [MapOrientation.reverseEdges_head, MapOrientation.reverseEdges_tail,
        he, hf, ite_true, ite_false]
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun h : False = True ↦ h.symm ▸ trivial),
        quadSign_swap_snd τ hne]
    · simp only [MapOrientation.reverseEdges_head, MapOrientation.reverseEdges_tail,
        he, hf, ite_false, ite_true]

private lemma interlaceEntry_inv {M : PaperLib.RibbonGraph.{u}} (ω : MapOrientation M)
    (τ : Equiv.Perm M.D) (e f : M.Edge) :
    interlaceEntry M ω τ⁻¹ e f = -interlaceEntry M ω τ e f := by
  by_cases hef : e = f
  · subst hef; simp
  · rw [interlaceEntry_eq_quadSign ω τ⁻¹ hef, interlaceEntry_eq_quadSign ω τ hef]
    exact quadSign_inv τ (fourDart_pairwise_ne ω hef)

private def mirrorEdgeEquiv (M : PaperLib.RibbonGraph.{u}) : (mirrorMap M).Edge ≃ M.Edge :=
  ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma interlaceEntry_mirrorMap {M : PaperLib.RibbonGraph.{u}} (ω : MapOrientation M)
    (τ₁ : Equiv.Perm (mirrorMap M).D) (τ₂ : Equiv.Perm M.D) (hτ : ∀ d : M.D, τ₁ d = τ₂ d)
    (e f : (mirrorMap M).Edge) :
    interlaceEntry (mirrorMap M) ω.toMirrorMap τ₁ e f =
      interlaceEntry M ω τ₂ (mirrorEdgeEquiv M e) (mirrorEdgeEquiv M f) := by
  by_cases hef : e = f
  · subst hef; rw [interlaceEntry_self, interlaceEntry_self]
  · have hef₀ : mirrorEdgeEquiv M e ≠ mirrorEdgeEquiv M f :=
      fun h ↦ hef ((mirrorEdgeEquiv M).injective h)
    rw [interlaceEntry_eq_quadSign ω.toMirrorMap τ₁ hef, interlaceEntry_eq_quadSign ω τ₂ hef₀]
    let φ : (mirrorMap M).D ≃ M.D := ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hconj : φ.permCongr τ₁ = τ₂ := Equiv.ext fun d ↦ hτ d
    have hq := quadSign_permCongr φ τ₁ (ω.toMirrorMap.head e) (ω.toMirrorMap.tail e)
      (ω.toMirrorMap.head f) (ω.toMirrorMap.tail f)
    rw [hconj] at hq
    have h1 : φ (ω.toMirrorMap.head e) = ω.head (mirrorEdgeEquiv M e) :=
      MapOrientation.toMirrorMap_head ω e
    have h2 : φ (ω.toMirrorMap.tail e) = ω.tail (mirrorEdgeEquiv M e) :=
      MapOrientation.toMirrorMap_tail ω e
    have h3 : φ (ω.toMirrorMap.head f) = ω.head (mirrorEdgeEquiv M f) :=
      MapOrientation.toMirrorMap_head ω f
    have h4 : φ (ω.toMirrorMap.tail f) = ω.tail (mirrorEdgeEquiv M f) :=
      MapOrientation.toMirrorMap_tail ω f
    rw [h1, h2, h3, h4] at hq
    exact hq.symm

/-- Inverting the cyclic rotation of a bouquet negates its interlace matrix:
`bouquetInterlaceMatrix (mirrorMap B) ω.toMirrorMap = -bouquetInterlaceMatrix B ω`. -/
theorem bouquetInterlaceMatrix_mirrorMap (B : PaperLib.RibbonGraph.{u}) (ω : MapOrientation B) :
    bouquetInterlaceMatrix (mirrorMap B) ω.toMirrorMap = -bouquetInterlaceMatrix B ω := by
  ext e f
  change bouquetInterlaceMatrix (mirrorMap B) ω.toMirrorMap e f =
    (-bouquetInterlaceMatrix B ω) (mirrorEdgeEquiv B e) (mirrorEdgeEquiv B f)
  rw [bouquetInterlaceMatrix_apply, Matrix.neg_apply, bouquetInterlaceMatrix_apply]
  rw [interlaceEntry_mirrorMap ω (mirrorMap B).rot B.rot⁻¹ (fun _ ↦ rfl) e f,
    interlaceEntry_inv]

private lemma interlaceEntry_conj_edgeRevRestrict (M : PaperLib.RibbonGraph.{u})
    (ω : MapOrientation M) (S : Finset M.Edge) (τ : Equiv.Perm M.D) (e f : M.Edge) :
    interlaceEntry M ω (edgeRevRestrict M S * τ * edgeRevRestrict M S) e f =
      interlaceEntry M (ω.reverseEdges S) τ e f := by
  by_cases hef : e = f
  · subst hef; simp
  · let αS := edgeRevRestrict M S
    have hconj : αS.permCongr τ = αS * τ * αS := by
      ext d
      rw [Equiv.permCongr_apply]
      change αS (τ (αS⁻¹ d)) = (αS * τ * αS) d
      rw [edgeRevRestrict_inv]
      rfl
    have hα_head (x : M.Edge) : αS ((ω.reverseEdges S).head x) = ω.head x := by
      by_cases hx : x ∈ S <;> simp [αS, hx, edgeRevRestrict_apply]
    have hα_tail (x : M.Edge) : αS ((ω.reverseEdges S).tail x) = ω.tail x := by
      by_cases hx : x ∈ S <;> simp [αS, hx, edgeRevRestrict_apply]
    rw [interlaceEntry_eq_quadSign ω _ hef, interlaceEntry_eq_quadSign (ω.reverseEdges S) τ hef,
      ← hconj, ← hα_head e, ← hα_tail e, ← hα_head f, ← hα_tail f]
    exact quadSign_permCongr αS τ _ _ _ _

/-- Surface-orientation reversal formula for `interlaceMatrix`:
`interlaceMatrix (mirrorMap M) ω.toMirrorMap T = matrixNegSet (interlaceMatrix M ω T)ᵀ T`. -/
theorem interlaceMatrix_mirrorMap (M : PaperLib.RibbonGraph.{u}) (ω : MapOrientation M)
    (T : Finset M.Edge) :
    interlaceMatrix (mirrorMap M) ω.toMirrorMap T =
      matrixNegSet (interlaceMatrix M ω T)ᵀ T := by
  ext e f
  let e₀ : M.Edge := mirrorEdgeEquiv M e
  let f₀ : M.Edge := mirrorEdgeEquiv M f
  let τ₁ : Equiv.Perm (mirrorMap M).D := (partialDual (mirrorMap M) T).rot
  let τ₂ : Equiv.Perm M.D :=
    edgeRevRestrict M T * (edgeRevRestrict M T * M.rot)⁻¹ * edgeRevRestrict M T
  have hrot : ∀ d : M.D, τ₁ d = τ₂ d := fun d ↦
    Equiv.congr_fun (rot_partialDual_mirrorMap M T) d
  change interlaceEntry (mirrorMap M) ω.toMirrorMap τ₁ e f =
    matrixNegSet (interlaceMatrix M ω T)ᵀ T e₀ f₀
  rw [interlaceEntry_mirrorMap ω τ₁ τ₂ hrot e f]
  change interlaceEntry M ω τ₂ e₀ f₀ = matrixNegSet (interlaceMatrix M ω T)ᵀ T e₀ f₀
  dsimp only [τ₂]
  rw [interlaceEntry_conj_edgeRevRestrict, interlaceEntry_inv, matrixNegSet_apply,
    Matrix.transpose_apply, interlaceMatrix_apply,
    interlaceEntry_symm_neg M ω (partialDual M T).rot e₀ f₀]
  have hrev := congrFun (congrFun (interlaceMatrix_reverseEdges M ω T T) e₀) f₀
  simp only [interlaceMatrix_apply, matrixNegSet_apply] at hrev
  have hτeq : (edgeRevRestrict M T * M.rot : Equiv.Perm M.D) = (partialDual M T).rot :=
    (rot_partialDual M T).symm
  rw [hτeq, hrev]
  by_cases hc : (e₀ ∈ T) = (f₀ ∈ T)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]

end Papers.arxiv_2308_13342
