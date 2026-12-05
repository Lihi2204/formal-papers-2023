module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuni Iwamasa, "Characterizations of the set
   of integer points in an integral bisubmodular polyhedron", arXiv:2303.06320 (v1),
   https://arxiv.org/abs/2303.06320v1. Original paper copyright (c) 2023 Yuni Iwamasa, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2303_06320.ExchangeToBSConvex

import Mathlib.Analysis.Convex.Extreme

/-!
# Integrality of Integral Bisubmodular Polyhedra (Bouchet–Cunningham Corollary 5.4)

Formalization of Bouchet–Cunningham Corollary 5.4 (cited in Yuni Iwamasa, *Characterizations of
the set of integer points in an integral bisubmodular polyhedron*, `arXiv:2303.06320v1`, Section 2,
line 284): every integral bisubmodular polyhedron `P(f)` is an integral polyhedron.

## Main declarations

- `Papers.arxiv_2303_06320.exists_mem_intBisubmodularPolyhedron_dotProduct_eq`.
- `Papers.arxiv_2303_06320.exists_mem_intBisubmodularPolyhedron_dotProduct_ge_of_eq_top`.
- `Papers.arxiv_2303_06320.jumpSupportFun_intBisubmodularPolyhedron_eq`.
- `Papers.arxiv_2303_06320.intBisubmodularPolyhedron_eq_integerHull`.
- `Papers.arxiv_2303_06320.extremePoints_intBisubmodularPolyhedron_subset_intPoints`.

## Source correspondence

- `arXiv:2303.06320v1`, Section 2 (line 284, citing Bouchet–Cunningham Corollary 5.4):
  `Papers.arxiv_2303_06320.exists_mem_intBisubmodularPolyhedron_dotProduct_eq`,
  `Papers.arxiv_2303_06320.exists_mem_intBisubmodularPolyhedron_dotProduct_ge_of_eq_top`,
  `Papers.arxiv_2303_06320.jumpSupportFun_intBisubmodularPolyhedron_eq`,
  `Papers.arxiv_2303_06320.intBisubmodularPolyhedron_eq_integerHull`,
  `Papers.arxiv_2303_06320.extremePoints_intBisubmodularPolyhedron_subset_intPoints`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_06320

open Combinatorics

section IntegralPolyhedron

private lemma vecSqcup_idem {V : Type*} (x : V → SignType) : vecSqcup x x = x := by
  ext u; simp only [vecSqcup_apply]; cases x u <;> rfl

private lemma fin_cons_vecSqcap {n : ℕ} (a b : SignType) (x y : Fin n → SignType) :
    vecSqcap (Fin.cons a x) (Fin.cons b y) = Fin.cons (signSqcap a b) (vecSqcap x y) := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp [vecSqcap_apply]

private lemma fin_cons_vecSqcup {n : ℕ} (a b : SignType) (x y : Fin n → SignType) :
    vecSqcup (Fin.cons a x) (Fin.cons b y) = Fin.cons (signSqcup a b) (vecSqcup x y) := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp [vecSqcup_apply]

private lemma fin_cons_zero_zero {n : ℕ} :
    Fin.cons (α := fun _ ↦ SignType) (0 : SignType) (0 : Fin n → SignType) = 0 := by
  ext i; refine Fin.cases rfl (fun _ ↦ rfl) i

private lemma fin_cons_dotProduct_signVecInt {n : ℕ} (r : ℤ) (p : Fin n → ℤ)
    (s : SignType) (y : Fin n → SignType) :
    Fin.cons r p ⬝ᵥ signVecInt (Fin.cons s y) = r * (s : ℤ) + p ⬝ᵥ signVecInt y := by
  simp [dotProduct, Fin.sum_univ_succ, signVecInt_apply]

private def reduceFun {n : ℕ} (f : (Fin (n + 1) → SignType) → WithTop ℤ) (r : ℤ) :
    (Fin n → SignType) → WithTop ℤ := fun y ↦
  min (f (Fin.cons 0 y))
    (min (f (Fin.cons 1 y) + ((-r : ℤ) : WithTop ℤ)) (f (Fin.cons (-1) y) + (r : WithTop ℤ)))

private lemma isIntBisubmodular_reduceFun {n : ℕ}
    {f : (Fin (n + 1) → SignType) → WithTop ℤ} (hf : IsIntBisubmodular f) {r : ℤ}
    (hr1 : (r : WithTop ℤ) ≤ f (Fin.cons 1 0))
    (hrn1 : ((-r : ℤ) : WithTop ℤ) ≤ f (Fin.cons (-1) 0)) :
    IsIntBisubmodular (reduceFun f r) := by
  let shift : SignType → ℤ := fun s ↦ match s with | .zero => 0 | .pos => -r | .neg => r
  let term : SignType → (Fin n → SignType) → WithTop ℤ := fun s y ↦
    f (Fin.cons s y) + (shift s : WithTop ℤ)
  have hred : ∀ y, reduceFun f r y = min (term 0 y) (min (term 1 y) (term (-1) y)) := fun y ↦ by
    simp [reduceFun, term, shift]
  have hshift_add : ∀ a b : SignType,
      (shift (signSqcap a b) : WithTop ℤ) + (shift (signSqcup a b) : WithTop ℤ) =
        (shift a : WithTop ℤ) + (shift b : WithTop ℤ) := fun a b ↦ by
    rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe]
    cases a <;> cases b <;> simp [shift, signSqcap_def, signSqcup_def]
  have hex_min : ∀ y, ∃ a : SignType, reduceFun f r y = term a y := fun y ↦ by
    rw [hred]; rcases le_total (term 0 y) (min (term 1 y) (term (-1) y)) with h0 | h0
    · exact ⟨0, min_eq_left h0⟩
    · rw [min_eq_right h0]; rcases le_total (term 1 y) (term (-1) y) with h1 | h1
      · exact ⟨1, min_eq_left h1⟩
      · exact ⟨-1, min_eq_right h1⟩
  have hle_red : ∀ a y, reduceFun f r y ≤ term a y := fun a y ↦ by
    rw [hred]
    cases a with
    | zero => exact min_le_left _ _
    | pos => exact (min_le_right _ _).trans (min_le_left _ _)
    | neg => exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨?_, fun x y ↦ ?_⟩
  · have h0 : f (Fin.cons (0 : SignType) (0 : Fin n → SignType)) = 0 := by
      rw [fin_cons_zero_zero, hf.map_zero]
    have h1 : (0 : WithTop ℤ) ≤ f (Fin.cons 1 0) + ((-r : ℤ) : WithTop ℤ) := by
      have h' := add_le_add hr1 (le_rfl : ((-r : ℤ) : WithTop ℤ) ≤ ((-r : ℤ) : WithTop ℤ))
      rwa [← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero] at h'
    have hn1 : (0 : WithTop ℤ) ≤ f (Fin.cons (-1) 0) + (r : WithTop ℤ) := by
      have h' := add_le_add hrn1 (le_rfl : (r : WithTop ℤ) ≤ (r : WithTop ℤ))
      rwa [← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero] at h'
    exact le_antisymm ((min_le_left _ _).trans h0.le) (le_min h0.ge (le_min h1 hn1))
  · obtain ⟨a, ha⟩ := hex_min x; obtain ⟨b, hb⟩ := hex_min y
    calc reduceFun f r (vecSqcap x y) + reduceFun f r (vecSqcup x y)
        ≤ term (signSqcap a b) (vecSqcap x y) + term (signSqcup a b) (vecSqcup x y) :=
          add_le_add (hle_red _ _) (hle_red _ _)
      _ = (f (vecSqcap (Fin.cons a x) (Fin.cons b y)) +
            f (vecSqcup (Fin.cons a x) (Fin.cons b y))) +
          ((shift (signSqcap a b) : WithTop ℤ) + (shift (signSqcup a b) : WithTop ℤ)) := by
          simp only [term, fin_cons_vecSqcap, fin_cons_vecSqcup]; abel
      _ ≤ (f (Fin.cons a x) + f (Fin.cons b y)) +
          ((shift a : WithTop ℤ) + (shift b : WithTop ℤ)) := by
          rw [hshift_add a b]; exact add_le_add (hf.submod _ _) le_rfl
      _ = reduceFun f r x + reduceFun f r y := by rw [ha, hb]; simp only [term]; abel

private lemma coe_add_le_of_le_add_neg {x y : ℤ} {z : WithTop ℤ}
    (h : (y : WithTop ℤ) ≤ z + ((-x : ℤ) : WithTop ℤ)) : ((x + y : ℤ) : WithTop ℤ) ≤ z := by
  induction z with
  | top => exact le_top
  | coe v => rw [← WithTop.coe_add] at h; rw [WithTop.coe_le_coe] at h ⊢; omega

private lemma cons_valid_of_reduceFun {n : ℕ}
    {f : (Fin (n + 1) → SignType) → WithTop ℤ} {r : ℤ} {p' : Fin n → ℤ}
    (hp' : ∀ y : Fin n → SignType, ((p' ⬝ᵥ signVecInt y : ℤ) : WithTop ℤ) ≤ reduceFun f r y) :
    ∀ z : Fin (n + 1) → SignType,
      ((Fin.cons r p' ⬝ᵥ signVecInt z : ℤ) : WithTop ℤ) ≤ f z := by
  intro z; rw [← Fin.cons_self_tail z, fin_cons_dotProduct_signVecInt]
  have hy := hp' (Fin.tail z)
  cases hs : z 0 with
  | zero => simpa [hs] using hy.trans (min_le_left _ _)
  | pos =>
    have hle := coe_add_le_of_le_add_neg (hy.trans ((min_le_right _ _).trans (min_le_left _ _)))
    simpa [hs] using hle
  | neg =>
    have h0 := hy.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h1 : ((p' ⬝ᵥ signVecInt (Fin.tail z) : ℤ) : WithTop ℤ) ≤
        f (Fin.cons (-1) (Fin.tail z)) + ((-(-r) : ℤ) : WithTop ℤ) := by
      simpa only [neg_neg] using h0
    have h2 := coe_add_le_of_le_add_neg h1
    have h3 : r * (SignType.neg : ℤ) + p' ⬝ᵥ signVecInt (Fin.tail z) =
        -r + p' ⬝ᵥ signVecInt (Fin.tail z) := by
      change r * (-1) + p' ⬝ᵥ signVecInt (Fin.tail z) = -r + p' ⬝ᵥ signVecInt (Fin.tail z)
      ring
    rw [h3]
    exact h2

private def flipZero {n : ℕ} (x : Fin (n + 1) → SignType) : Fin (n + 1) → SignType :=
  Fin.cons (-(x 0)) (Fin.tail x)

private lemma flipZero_involutive {n : ℕ} (x : Fin (n + 1) → SignType) :
    flipZero (flipZero x) = x := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp [flipZero, Fin.tail]

private lemma isIntBisubmodular_flipZero {n : ℕ}
    {f : (Fin (n + 1) → SignType) → WithTop ℤ} (hf : IsIntBisubmodular f) :
    IsIntBisubmodular (fun z ↦ f (flipZero z)) := by
  have h0 : flipZero (0 : Fin (n + 1) → SignType) = 0 := by
    ext i; refine Fin.cases ?_ ?_ i <;> simp [flipZero, Fin.tail]
  have hcap : ∀ x y : Fin (n + 1) → SignType,
      flipZero (vecSqcap x y) = vecSqcap (flipZero x) (flipZero y) := fun x y ↦ by
    ext i; refine Fin.cases ?_ (fun j ↦ by simp [flipZero, Fin.tail, vecSqcap_apply]) i
    simp only [flipZero, vecSqcap_apply, Fin.cons_zero]; cases x 0 <;> cases y 0 <;> rfl
  have hcup : ∀ x y : Fin (n + 1) → SignType,
      flipZero (vecSqcup x y) = vecSqcup (flipZero x) (flipZero y) := fun x y ↦ by
    ext i; refine Fin.cases ?_ (fun j ↦ by simp [flipZero, Fin.tail, vecSqcup_apply]) i
    simp only [flipZero, vecSqcup_apply, Fin.cons_zero]; cases x 0 <;> cases y 0 <;> rfl
  exact ⟨by dsimp only; rw [h0, hf.map_zero],
    fun x y ↦ by dsimp only; rw [hcap, hcup]; exact hf.submod _ _⟩

private lemma flipZero_dotProduct {n : ℕ} (q : Fin (n + 1) → ℤ) (z : Fin (n + 1) → SignType) :
    Fin.cons (-(q 0)) (Fin.tail q) ⬝ᵥ signVecInt z = q ⬝ᵥ signVecInt (flipZero z) := by
  conv_rhs => rw [← Fin.cons_self_tail q]
  conv_lhs => rw [← Fin.cons_self_tail z]
  rw [fin_cons_dotProduct_signVecInt, flipZero, fin_cons_dotProduct_signVecInt]
  cases z 0 <;> simp

private lemma eq_top_of_top_le_coe_add {c : ℤ} {a : WithTop ℤ} (h : ⊤ ≤ (c : WithTop ℤ) + a) :
    a = ⊤ := by
  induction a with | top => rfl | coe v => simp at h

private lemma eq_top_of_top_le_add_coe {c : ℤ} {a : WithTop ℤ} (h : ⊤ ≤ a + (c : WithTop ℤ)) :
    a = ⊤ := by
  induction a with | top => rfl | coe v => simp at h

private lemma sub_coe_le_of_coe_le_add {a : WithTop ℤ} {c d : ℤ}
    (h : (c : WithTop ℤ) ≤ a + (d : WithTop ℤ)) : ((c - d : ℤ) : WithTop ℤ) ≤ a := by
  induction a with
  | top => exact le_top
  | coe v => rw [← WithTop.coe_add] at h; rw [WithTop.coe_le_coe] at h ⊢; omega

private lemma coe_le_add_sub_of_add_le {b : WithTop ℤ} {c₀ c : ℤ}
    (h : (c₀ : WithTop ℤ) + c₀ ≤ (c : WithTop ℤ) + b) :
    (c₀ : WithTop ℤ) ≤ b + ((c - c₀ : ℤ) : WithTop ℤ) := by
  induction b with
  | top => simp
  | coe w => simp only [← WithTop.coe_add, WithTop.coe_le_coe] at h ⊢; omega

private lemma choose_split_int {a b : WithTop ℤ} (h0 : (0 : WithTop ℤ) ≤ a + b) :
    ∃ r : ℤ, (r : WithTop ℤ) ≤ a ∧ ((-r : ℤ) : WithTop ℤ) ≤ b := by
  induction a with
  | top =>
    induction b with
    | top => exact ⟨0, le_top, le_top⟩
    | coe b₀ => exact ⟨-b₀, le_top, WithTop.coe_le_coe.mpr (by omega)⟩
  | coe a₀ =>
    induction b with
    | top => exact ⟨a₀, WithTop.coe_le_coe.mpr le_rfl, le_top⟩
    | coe b₀ =>
      rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe] at h0
      exact ⟨a₀, WithTop.coe_le_coe.mpr le_rfl, WithTop.coe_le_coe.mpr (by omega)⟩

private lemma exists_int_le_withTop (a : WithTop ℤ) (k : ℤ) :
    ∃ r : ℤ, (r : WithTop ℤ) ≤ a ∧ r ≤ k := by
  induction a with
  | top => exact ⟨k, le_top, le_rfl⟩
  | coe v => exact ⟨min v k, WithTop.coe_le_coe.mpr (min_le_left _ _), min_le_right _ _⟩

private lemma exists_int_ge_neg_withTop (b : WithTop ℤ) (k : ℤ) :
    ∃ r : ℤ, ((-r : ℤ) : WithTop ℤ) ≤ b ∧ k ≤ r := by
  induction b with
  | top => exact ⟨k, le_top, le_rfl⟩
  | coe w => exact ⟨max (-w) k, WithTop.coe_le_coe.mpr (by omega), le_max_right _ _⟩

private lemma exists_int_ge_two_withTop (b₁ b₂ : WithTop ℤ) (c₀ k : ℤ) :
    ∃ r : ℤ, ((-r : ℤ) : WithTop ℤ) ≤ b₁ ∧ (c₀ : WithTop ℤ) ≤ b₂ + (r : WithTop ℤ) ∧ k ≤ r := by
  obtain ⟨r₁, hr₁, hk₁⟩ := exists_int_ge_neg_withTop b₁ k
  induction b₂ with
  | top => exact ⟨r₁, hr₁, by simp, hk₁⟩
  | coe w₂ =>
    exact ⟨max r₁ (c₀ - w₂), le_trans (WithTop.coe_le_coe.mpr (by omega)) hr₁,
      by rw [← WithTop.coe_add, WithTop.coe_le_coe]; omega, hk₁.trans (le_max_left _ _)⟩

private lemma choose_split_zero_coe {a₁ a₂ b₁ b₂ : WithTop ℤ} {c : ℤ}
    (h1 : (0 : WithTop ℤ) ≤ a₁ + b₁) (h2 : (c : WithTop ℤ) ≤ a₂ + b₁)
    (h3 : (c : WithTop ℤ) ≤ a₁ + b₂) (h4 : (c : WithTop ℤ) + c ≤ a₂ + b₂) :
    ∃ r : ℤ, (r : WithTop ℤ) ≤ a₁ ∧ ((-r : ℤ) : WithTop ℤ) ≤ b₁ ∧
      (c : WithTop ℤ) ≤ a₂ + ((-r : ℤ) : WithTop ℤ) ∧
      (c : WithTop ℤ) ≤ b₂ + (r : WithTop ℤ) := by
  have hshift : ∀ {x : WithTop ℤ}, (c : WithTop ℤ) ≤ x →
      (0 : WithTop ℤ) ≤ x + ((-c : ℤ) : WithTop ℤ) := fun {x} hx ↦ by
    induction x with
    | top => simp
    | coe v =>
      rw [WithTop.coe_le_coe] at hx
      rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]; omega
  let u := min a₁ (a₂ + ((-c : ℤ) : WithTop ℤ))
  let l := min b₁ (b₂ + ((-c : ℤ) : WithTop ℤ))
  have hul : (0 : WithTop ℤ) ≤ u + l := by
    rcases min_choice a₁ (a₂ + ((-c : ℤ) : WithTop ℤ)) with hu | hu <;>
      rcases min_choice b₁ (b₂ + ((-c : ℤ) : WithTop ℤ)) with hl | hl <;>
      simp only [u, l, hu, hl]
    · exact h1
    · rw [← add_assoc]; exact hshift h3
    · rw [add_right_comm]; exact hshift h2
    · induction a₂ with
      | top => simp
      | coe v₂ =>
        induction b₂ with
        | top => simp
        | coe w₂ =>
          simp only [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe] at h4 ⊢; omega
  obtain ⟨r, hru, hrl⟩ := choose_split_int hul
  refine ⟨r, hru.trans (min_le_left _ _), hrl.trans (min_le_left _ _), ?_, ?_⟩
  · have h := hru.trans (min_le_right _ _)
    induction a₂ with
    | top => simp
    | coe v₂ => rw [← WithTop.coe_add, WithTop.coe_le_coe] at h ⊢; omega
  · have h := hrl.trans (min_le_right _ _)
    induction b₂ with
    | top => simp
    | coe w₂ => rw [← WithTop.coe_add, WithTop.coe_le_coe] at h ⊢; omega

private abbrev AttainFin (n : ℕ) : Prop :=
  ∀ (f : (Fin n → SignType) → WithTop ℤ), IsIntBisubmodular f →
    ∀ x : Fin n → SignType,
      (∀ c : ℤ, f x = (c : WithTop ℤ) →
        ∃ p : Fin n → ℤ, (∀ z, ((p ⬝ᵥ signVecInt z : ℤ) : WithTop ℤ) ≤ f z) ∧
          p ⬝ᵥ signVecInt x = c) ∧
      (f x = ⊤ → ∀ M : ℤ,
        ∃ p : Fin n → ℤ, (∀ z, ((p ⬝ᵥ signVecInt z : ℤ) : WithTop ℤ) ≤ f z) ∧
          M ≤ p ⬝ᵥ signVecInt x)

private lemma lift_coe {n : ℕ} (ih : AttainFin n)
    {f : (Fin (n + 1) → SignType) → WithTop ℤ} (hf : IsIntBisubmodular f)
    (x' : Fin n → SignType) {r c' : ℤ}
    (hr1 : (r : WithTop ℤ) ≤ f (Fin.cons 1 0))
    (hrn1 : ((-r : ℤ) : WithTop ℤ) ≤ f (Fin.cons (-1) 0))
    (hred : reduceFun f r x' = (c' : WithTop ℤ)) (s : SignType) :
    ∃ p : Fin (n + 1) → ℤ, (∀ z, ((p ⬝ᵥ signVecInt z : ℤ) : WithTop ℤ) ≤ f z) ∧
      p ⬝ᵥ signVecInt (Fin.cons s x') = r * (s : ℤ) + c' := by
  obtain ⟨p', hp', hdot⟩ := (ih _ (isIntBisubmodular_reduceFun hf hr1 hrn1) x').1 c' hred
  exact ⟨Fin.cons r p', cons_valid_of_reduceFun hp', by rw [fin_cons_dotProduct_signVecInt, hdot]⟩

private lemma lift_top {n : ℕ} (ih : AttainFin n)
    {f : (Fin (n + 1) → SignType) → WithTop ℤ} (hf : IsIntBisubmodular f)
    (x' : Fin n → SignType) {r M' : ℤ}
    (hr1 : (r : WithTop ℤ) ≤ f (Fin.cons 1 0))
    (hrn1 : ((-r : ℤ) : WithTop ℤ) ≤ f (Fin.cons (-1) 0))
    (hred : reduceFun f r x' = ⊤) (s : SignType) :
    ∃ p : Fin (n + 1) → ℤ, (∀ z, ((p ⬝ᵥ signVecInt z : ℤ) : WithTop ℤ) ≤ f z) ∧
      r * (s : ℤ) + M' ≤ p ⬝ᵥ signVecInt (Fin.cons s x') := by
  obtain ⟨p', hp', hdot⟩ := (ih _ (isIntBisubmodular_reduceFun hf hr1 hrn1) x').2 hred M'
  exact ⟨Fin.cons r p', cons_valid_of_reduceFun hp', by rw [fin_cons_dotProduct_signVecInt]; omega⟩

private lemma exists_attain_fin_zero {n : ℕ} (ih : AttainFin n)
    {f : (Fin (n + 1) → SignType) → WithTop ℤ} (hf : IsIntBisubmodular f)
    (x' : Fin n → SignType) :
    (∀ c : ℤ, f (Fin.cons 0 x') = (c : WithTop ℤ) →
      ∃ p : Fin (n + 1) → ℤ, (∀ z, ((p ⬝ᵥ signVecInt z : ℤ) : WithTop ℤ) ≤ f z) ∧
        p ⬝ᵥ signVecInt (Fin.cons 0 x') = c) ∧
    (f (Fin.cons 0 x') = ⊤ → ∀ M : ℤ,
      ∃ p : Fin (n + 1) → ℤ, (∀ z, ((p ⬝ᵥ signVecInt z : ℤ) : WithTop ℤ) ≤ f z) ∧
        M ≤ p ⬝ᵥ signVecInt (Fin.cons 0 x')) := by
  have h1 : (0 : WithTop ℤ) ≤ f (Fin.cons 1 0) + f (Fin.cons (-1) 0) := by
    simpa [fin_cons_vecSqcap, fin_cons_vecSqcup, fin_cons_zero_zero, hf.map_zero] using
      hf.submod (Fin.cons 1 0) (Fin.cons (-1) 0)
  have h2 : f (Fin.cons 0 x') ≤ f (Fin.cons 1 x') + f (Fin.cons (-1) 0) := by
    simpa [fin_cons_vecSqcap, fin_cons_vecSqcup, fin_cons_zero_zero, hf.map_zero] using
      hf.submod (Fin.cons 1 x') (Fin.cons (-1) 0)
  have h3 : f (Fin.cons 0 x') ≤ f (Fin.cons 1 0) + f (Fin.cons (-1) x') := by
    simpa [fin_cons_vecSqcap, fin_cons_vecSqcup, fin_cons_zero_zero, hf.map_zero] using
      hf.submod (Fin.cons 1 0) (Fin.cons (-1) x')
  have h4 : f (Fin.cons 0 x') + f (Fin.cons 0 x') ≤ f (Fin.cons 1 x') + f (Fin.cons (-1) x') := by
    simpa [fin_cons_vecSqcap, fin_cons_vecSqcup, vecSqcup_idem] using
      hf.submod (Fin.cons 1 x') (Fin.cons (-1) x')
  refine ⟨fun c hc ↦ ?_, fun htop M ↦ ?_⟩
  · rw [hc] at h2 h3 h4
    obtain ⟨r, hr1, hrn1, hra₂, hrb₂⟩ := choose_split_zero_coe h1 h2 h3 h4
    have hred : reduceFun f r x' = (c : WithTop ℤ) :=
      le_antisymm ((min_le_left _ _).trans hc.le) (le_min hc.ge (le_min hra₂ hrb₂))
    simpa using lift_coe ih hf x' hr1 hrn1 hred 0
  · rw [htop] at h2 h3 h4
    cases ha₂ : f (Fin.cons 1 x') with
    | top =>
      cases hb₂ : f (Fin.cons (-1) x') with
      | top =>
        obtain ⟨r, hr1, hrn1⟩ := choose_split_int h1
        simpa using lift_top ih hf x' hr1 hrn1 (by simp [reduceFun, htop, ha₂, hb₂]) (M' := M) 0
      | coe c₂ =>
        have ha₁ : f (Fin.cons 1 0) = ⊤ := eq_top_of_top_le_add_coe (hb₂ ▸ h3)
        obtain ⟨r, hrn1, hMr⟩ := exists_int_ge_neg_withTop (f (Fin.cons (-1) 0)) (M - c₂)
        have hred : reduceFun f r x' = ((c₂ + r : ℤ) : WithTop ℤ) := by
          rw [reduceFun, htop, ha₂, hb₂, WithTop.top_add, ← WithTop.coe_add]; simp
        obtain ⟨p, hp, hdot⟩ := lift_coe ih hf x' (ha₁ ▸ le_top) hrn1 hred 0
        exact ⟨p, hp, by simp only [SignType.coe_zero, mul_zero, zero_add] at hdot; omega⟩
    | coe c₁ =>
      cases hb₂ : f (Fin.cons (-1) x') with
      | top =>
        have hb₁ : f (Fin.cons (-1) 0) = ⊤ := eq_top_of_top_le_coe_add (ha₂ ▸ h2)
        obtain ⟨r, hr1, hMr⟩ := exists_int_le_withTop (f (Fin.cons 1 0)) (c₁ - M)
        have hred : reduceFun f r x' = ((c₁ - r : ℤ) : WithTop ℤ) := by
          rw [reduceFun, htop, ha₂, hb₂, WithTop.top_add, ← WithTop.coe_add]; simp [sub_eq_add_neg]
        obtain ⟨p, hp, hdot⟩ := lift_coe ih hf x' hr1 (hb₁ ▸ le_top) hred 0
        exact ⟨p, hp, by simp only [SignType.coe_zero, mul_zero, zero_add] at hdot; omega⟩
      | coe c₂ => rw [ha₂, hb₂] at h4; simp at h4

private lemma exists_attain_fin_pos {n : ℕ} (ih : AttainFin n)
    {f : (Fin (n + 1) → SignType) → WithTop ℤ} (hf : IsIntBisubmodular f)
    (x' : Fin n → SignType) :
    (∀ c : ℤ, f (Fin.cons 1 x') = (c : WithTop ℤ) →
      ∃ p : Fin (n + 1) → ℤ, (∀ z, ((p ⬝ᵥ signVecInt z : ℤ) : WithTop ℤ) ≤ f z) ∧
        p ⬝ᵥ signVecInt (Fin.cons 1 x') = c) ∧
    (f (Fin.cons 1 x') = ⊤ → ∀ M : ℤ,
      ∃ p : Fin (n + 1) → ℤ, (∀ z, ((p ⬝ᵥ signVecInt z : ℤ) : WithTop ℤ) ≤ f z) ∧
        M ≤ p ⬝ᵥ signVecInt (Fin.cons 1 x')) := by
  have h1 : (0 : WithTop ℤ) ≤ f (Fin.cons 1 0) + f (Fin.cons (-1) 0) := by
    simpa [fin_cons_vecSqcap, fin_cons_vecSqcup, fin_cons_zero_zero, hf.map_zero] using
      hf.submod (Fin.cons 1 0) (Fin.cons (-1) 0)
  have h2 : f (Fin.cons 0 x') ≤ f (Fin.cons 1 x') + f (Fin.cons (-1) 0) := by
    simpa [fin_cons_vecSqcap, fin_cons_vecSqcup, fin_cons_zero_zero, hf.map_zero] using
      hf.submod (Fin.cons 1 x') (Fin.cons (-1) 0)
  have h3 : f (Fin.cons 0 x') ≤ f (Fin.cons 1 0) + f (Fin.cons (-1) x') := by
    simpa [fin_cons_vecSqcap, fin_cons_vecSqcup, fin_cons_zero_zero, hf.map_zero] using
      hf.submod (Fin.cons 1 0) (Fin.cons (-1) x')
  have h4 : f (Fin.cons 0 x') + f (Fin.cons 0 x') ≤ f (Fin.cons 1 x') + f (Fin.cons (-1) x') := by
    simpa [fin_cons_vecSqcap, fin_cons_vecSqcup, vecSqcup_idem] using
      hf.submod (Fin.cons 1 x') (Fin.cons (-1) x')
  have h5 : f (Fin.cons 1 x') ≤ f (Fin.cons 1 0) + f (Fin.cons 0 x') := by
    simpa [fin_cons_vecSqcap, fin_cons_vecSqcup, fin_cons_zero_zero, hf.map_zero] using
      hf.submod (Fin.cons 1 0) (Fin.cons 0 x')
  refine ⟨fun c hc ↦ ?_, fun htop M ↦ ?_⟩
  · cases hz₀ : f (Fin.cons 0 x') with
    | coe c₀ =>
      let r : ℤ := c - c₀
      have hr1 : (r : WithTop ℤ) ≤ f (Fin.cons 1 0) := sub_coe_le_of_coe_le_add (hc ▸ hz₀ ▸ h5)
      have hrn1 : ((-r : ℤ) : WithTop ℤ) ≤ f (Fin.cons (-1) 0) := by
        have h' := hc ▸ hz₀ ▸ h2
        rw [add_comm] at h'
        simpa [r, neg_sub] using sub_coe_le_of_coe_le_add h'
      have hrb₂ : (c₀ : WithTop ℤ) ≤ f (Fin.cons (-1) x') + (r : WithTop ℤ) :=
        coe_le_add_sub_of_add_le (by simpa [hc, hz₀, ← WithTop.coe_add] using h4)
      have hred : reduceFun f r x' = (c₀ : WithTop ℤ) := by
        rw [reduceFun, hz₀, hc, ← WithTop.coe_add, show c + -r = c₀ by omega]
        exact le_antisymm (min_le_left _ _) (le_min le_rfl (le_min le_rfl hrb₂))
      obtain ⟨p, hp, hdot⟩ := lift_coe ih hf x' hr1 hrn1 hred 1
      exact ⟨p, hp, by simp only [SignType.coe_one, mul_one] at hdot; omega⟩
    | top =>
      have hb₁ : f (Fin.cons (-1) 0) = ⊤ := eq_top_of_top_le_coe_add (hc ▸ hz₀ ▸ h2)
      have hb₂ : f (Fin.cons (-1) x') = ⊤ :=
        eq_top_of_top_le_coe_add (by rw [hc, hz₀, WithTop.top_add] at h4; exact h4)
      obtain ⟨r, hr1, _⟩ := exists_int_le_withTop (f (Fin.cons 1 0)) 0
      have hred : reduceFun f r x' = ((c - r : ℤ) : WithTop ℤ) := by
        rw [reduceFun, hz₀, hc, hb₂, WithTop.top_add, ← WithTop.coe_add]; simp [sub_eq_add_neg]
      obtain ⟨p, hp, hdot⟩ := lift_coe ih hf x' hr1 (hb₁ ▸ le_top) hred 1
      exact ⟨p, hp, by simp only [SignType.coe_one, mul_one] at hdot; omega⟩
  · cases ha₁ : f (Fin.cons 1 0) with
    | top =>
      cases hz₀ : f (Fin.cons 0 x') with
      | coe c₀ =>
        obtain ⟨r, hrn1, hrb₂, hMr⟩ :=
          exists_int_ge_two_withTop (f (Fin.cons (-1) 0)) (f (Fin.cons (-1) x')) c₀ (M - c₀)
        have hred : reduceFun f r x' = (c₀ : WithTop ℤ) := by
          rw [reduceFun, hz₀, htop, WithTop.top_add]
          exact le_antisymm (min_le_left _ _) (le_min le_rfl (le_min le_top hrb₂))
        obtain ⟨p, hp, hdot⟩ := lift_coe ih hf x' (ha₁ ▸ le_top) hrn1 hred 1
        exact ⟨p, hp, by simp only [SignType.coe_one, mul_one] at hdot; omega⟩
      | top =>
        cases hb₂ : f (Fin.cons (-1) x') with
        | coe c₂ =>
          obtain ⟨r, hrn1, hMr⟩ :=
            exists_int_ge_neg_withTop (f (Fin.cons (-1) 0)) (max 0 (M - c₂))
          have hred : reduceFun f r x' = ((c₂ + r : ℤ) : WithTop ℤ) := by
            rw [reduceFun, hz₀, htop, hb₂, WithTop.top_add, ← WithTop.coe_add]; simp
          obtain ⟨p, hp, hdot⟩ := lift_coe ih hf x' (ha₁ ▸ le_top) hrn1 hred 1
          exact ⟨p, hp, by simp only [SignType.coe_one, mul_one] at hdot; omega⟩
        | top =>
          obtain ⟨r, hrn1, _⟩ := exists_int_ge_neg_withTop (f (Fin.cons (-1) 0)) 0
          obtain ⟨p, hp, hdot⟩ := lift_top ih hf x' (ha₁ ▸ le_top) hrn1
            (by simp [reduceFun, hz₀, htop, hb₂]) (M' := M - r) 1
          exact ⟨p, hp, by simp only [SignType.coe_one, mul_one] at hdot; omega⟩
    | coe v₁ =>
      have hz₀ : f (Fin.cons 0 x') = ⊤ := eq_top_of_top_le_coe_add (htop ▸ ha₁ ▸ h5)
      have hb₂ : f (Fin.cons (-1) x') = ⊤ := eq_top_of_top_le_coe_add (hz₀ ▸ ha₁ ▸ h3)
      have hrn1 : ((-v₁ : ℤ) : WithTop ℤ) ≤ f (Fin.cons (-1) 0) := by
        have h' := ha₁ ▸ h1
        rw [← WithTop.coe_zero, add_comm] at h'
        simpa using sub_coe_le_of_coe_le_add h'
      obtain ⟨p, hp, hdot⟩ := lift_top ih hf x' (by rw [ha₁]) hrn1
        (by simp [reduceFun, hz₀, htop, hb₂]) (M' := M - v₁) 1
      exact ⟨p, hp, by simp only [SignType.coe_one, mul_one] at hdot; omega⟩

private lemma exists_attain_fin : ∀ n : ℕ, AttainFin n
  | 0 => fun f hf x ↦ by
    have hx : x = 0 := Subsingleton.elim x 0; subst hx
    refine ⟨fun c hc ↦ ?_, fun htop _ ↦ by rw [hf.map_zero] at htop; simp at htop⟩
    rw [hf.map_zero, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hc
    exact ⟨0, fun z ↦ by rw [Subsingleton.elim z 0, hf.map_zero]; simp, by simp [hc]⟩
  | n + 1 => fun f hf x ↦ by
    have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    cases hs : x 0 with
    | zero => rw [hx, hs]; exact exists_attain_fin_zero (exists_attain_fin n) hf _
    | pos => rw [hx, hs]; exact exists_attain_fin_pos (exists_attain_fin n) hf _
    | neg =>
      have hflip_eq : flipZero x = Fin.cons 1 (Fin.tail x) := by simp [flipZero, hs]
      have haux := exists_attain_fin_pos (exists_attain_fin n)
        (isIntBisubmodular_flipZero hf) (Fin.tail x)
      rw [← hflip_eq] at haux
      refine ⟨fun c hc ↦ ?_, fun htop M ↦ ?_⟩
      · obtain ⟨q, hq_le, hq_eq⟩ := haux.1 c (by rwa [flipZero_involutive])
        refine ⟨Fin.cons (-(q 0)) (Fin.tail q), fun z ↦ ?_, by rwa [flipZero_dotProduct]⟩
        rw [flipZero_dotProduct]; simpa [flipZero_involutive] using hq_le (flipZero z)
      · obtain ⟨q, hq_le, hq_ge⟩ := haux.2 (by rwa [flipZero_involutive]) M
        refine ⟨Fin.cons (-(q 0)) (Fin.tail q), fun z ↦ ?_, by rwa [flipZero_dotProduct]⟩
        rw [flipZero_dotProduct]; simpa [flipZero_involutive] using hq_le (flipZero z)

private lemma exists_attain_fintype {V : Type*} [Fintype V]
    {f : (V → SignType) → WithTop ℤ} (hf : IsIntBisubmodular f) (x : V → SignType) :
    (∀ c : ℤ, f x = (c : WithTop ℤ) →
      ∃ p : V → ℤ,
        Pi.intCastAddMonoidHom V p ∈ intBisubmodularPolyhedron f ∧ p ⬝ᵥ signVecInt x = c) ∧
    (f x = ⊤ → ∀ M : ℤ,
      ∃ p : V → ℤ,
        Pi.intCastAddMonoidHom V p ∈ intBisubmodularPolyhedron f ∧ M ≤ p ⬝ᵥ signVecInt x) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f' : (Fin (Fintype.card V) → SignType) → WithTop ℤ := fun y ↦ f (y ∘ e)
  have hf' : IsIntBisubmodular f' := ⟨by simpa [f'] using hf.map_zero, fun y z ↦ hf.submod _ _⟩
  have hdot : ∀ (p' : Fin (Fintype.card V) → ℤ) (z : V → SignType),
      (p' ∘ e) ⬝ᵥ signVecInt z = p' ⬝ᵥ signVecInt (z ∘ e.symm) := fun p' z ↦ by
    simpa [dotProduct, signVecInt_apply] using Fintype.sum_equiv e
      (fun u ↦ p' (e u) * (z u : ℤ)) (fun i ↦ p' i * (z (e.symm i) : ℤ)) fun u ↦ by simp
  have hcomp : (x ∘ e.symm) ∘ e = x := by ext u; simp
  have hfin := exists_attain_fin (Fintype.card V) f' hf' (x ∘ e.symm)
  refine ⟨fun c hc ↦ ?_, fun htop M ↦ ?_⟩
  · obtain ⟨p', hp'_le, hp'_eq⟩ := hfin.1 c (by simpa [f', hcomp] using hc)
    refine ⟨p' ∘ e, mem_intBisubmodularPolyhedron_intCast_iff.mpr fun z ↦ ?_, by rwa [hdot]⟩
    rw [hdot]; simpa [f', Function.comp_assoc] using hp'_le (z ∘ e.symm)
  · obtain ⟨p', hp'_le, hp'_ge⟩ := hfin.2 (by simpa [f', hcomp] using htop) M
    refine ⟨p' ∘ e, mem_intBisubmodularPolyhedron_intCast_iff.mpr fun z ↦ ?_, by rwa [hdot]⟩
    rw [hdot]; simpa [f', Function.comp_assoc] using hp'_le (z ∘ e.symm)

variable {V : Type*} [Fintype V]

/-- For an integral bisubmodular function `f` and `x : V → SignType` with finite value `f x = c`,
some integer point `p ∈ P(f) ∩ ℤ^V` attains `p ⬝ᵥ signVecInt x = c`. -/
theorem exists_mem_intBisubmodularPolyhedron_dotProduct_eq
    {f : (V → SignType) → WithTop ℤ} (hf : IsIntBisubmodular f)
    {x : V → SignType} {c : ℤ} (hfx : f x = (c : WithTop ℤ)) :
    ∃ p : V → ℤ,
      Pi.intCastAddMonoidHom V p ∈ intBisubmodularPolyhedron f ∧
      p ⬝ᵥ signVecInt x = c :=
  (exists_attain_fintype hf x).1 c hfx

/-- For an integral bisubmodular function `f` and `x : V → SignType` with `f x = ⊤`, there exist
integer points `p ∈ P(f) ∩ ℤ^V` with arbitrarily large inner product `p ⬝ᵥ signVecInt x`. -/
theorem exists_mem_intBisubmodularPolyhedron_dotProduct_ge_of_eq_top
    {f : (V → SignType) → WithTop ℤ} (hf : IsIntBisubmodular f)
    {x : V → SignType} (hfx : f x = ⊤) (M : ℤ) :
    ∃ p : V → ℤ,
      Pi.intCastAddMonoidHom V p ∈ intBisubmodularPolyhedron f ∧
      M ≤ p ⬝ᵥ signVecInt x :=
  (exists_attain_fintype hf x).2 hfx M

/-- The signed support function of the integer points `P(f) ∩ ℤ^V` of an integral bisubmodular
polyhedron recovers `f`. -/
theorem jumpSupportFun_intBisubmodularPolyhedron_eq
    {f : (V → SignType) → WithTop ℤ} (hf : IsIntBisubmodular f) :
    jumpSupportFun {p : V → ℤ | Pi.intCastAddMonoidHom V p ∈ intBisubmodularPolyhedron f} = f := by
  classical
  let B : Set (V → ℤ) := {p : V → ℤ | Pi.intCastAddMonoidHom V p ∈ intBisubmodularPolyhedron f}
  funext x; rw [jumpSupportFun_def]
  let S : Set ℤ := {k : ℤ | ∃ p ∈ B, p ⬝ᵥ signVecInt x = k}
  cases hfx : f x with
  | top =>
    have hnot : ¬ BddAbove S := by
      rintro ⟨M, hM⟩
      obtain ⟨p, hp, hge⟩ :=
        exists_mem_intBisubmodularPolyhedron_dotProduct_ge_of_eq_top hf hfx (M + 1)
      have hle : p ⬝ᵥ signVecInt x ≤ M := hM ⟨p, hp, rfl⟩
      omega
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  | coe c =>
    have hupper : ∀ k ∈ S, k ≤ c := by
      rintro k ⟨p, hp, rfl⟩
      have hle := (mem_intBisubmodularPolyhedron_intCast_iff.mp hp) x
      rw [hfx, WithTop.coe_le_coe] at hle; exact hle
    have hbdd : BddAbove S := ⟨c, hupper⟩
    obtain ⟨p, hp, hpeq⟩ := exists_mem_intBisubmodularPolyhedron_dotProduct_eq hf hfx
    have hcS : c ∈ S := ⟨p, hp, hpeq⟩
    have hsup : sSup S = c := le_antisymm (csSup_le ⟨c, hcS⟩ hupper) (le_csSup hbdd hcS)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hbdd h, hsup]

/-- Every integral bisubmodular polyhedron equals its integer hull:
`intBisubmodularPolyhedron f = integerHull (intBisubmodularPolyhedron f)`. -/
theorem intBisubmodularPolyhedron_eq_integerHull
    {f : (V → SignType) → WithTop ℤ} (hf : IsIntBisubmodular f) :
    intBisubmodularPolyhedron f = integerHull (intBisubmodularPolyhedron f) := by
  let B : Set (V → ℤ) := {p : V → ℤ | Pi.intCastAddMonoidHom V p ∈ intBisubmodularPolyhedron f}
  have hconv : convexHull ℝ (Pi.intCastAddMonoidHom V '' B) =
      intBisubmodularPolyhedron (jumpSupportFun B) :=
    convexHull_eq_intBisubmodularPolyhedron_of_isJumpSystem
      hf.isJumpSystem_polyhedron_inter_intPoints (exists_mem_intBisubmodularPolyhedron hf)
  have him : Pi.intCastAddMonoidHom V '' B = intBisubmodularPolyhedron f ∩ intPoints V := by
    ext y
    simp only [B, intPoints_def, Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_range]
    exact ⟨fun ⟨p, hp, hpy⟩ ↦ ⟨hpy ▸ hp, ⟨p, hpy⟩⟩, fun ⟨hy, p, hpy⟩ ↦ ⟨p, hpy.symm ▸ hy, hpy⟩⟩
  rw [integerHull_def, ← him, hconv, jumpSupportFun_intBisubmodularPolyhedron_eq hf]

/-- Every extreme point of an integral bisubmodular polyhedron is an integer lattice point. -/
theorem extremePoints_intBisubmodularPolyhedron_subset_intPoints
    {f : (V → SignType) → WithTop ℤ} (hf : IsIntBisubmodular f) :
    Set.extremePoints ℝ (intBisubmodularPolyhedron f) ⊆ intPoints V := by
  rw [intBisubmodularPolyhedron_eq_integerHull hf, integerHull_def]
  exact extremePoints_convexHull_subset.trans Set.inter_subset_right

end IntegralPolyhedron

end Papers.arxiv_2303_06320
