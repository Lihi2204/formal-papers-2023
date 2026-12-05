module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, William Lochet, Saket
   Saurabh, Jie Xue, "Minimum-Membership Geometric Set Cover, Revisited", arXiv:2305.03985,
   https://arxiv.org/abs/2305.03985. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03985.HalfplaneGeometry
import Mathlib.Analysis.Convex.Radon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 1c): Helly's Theorem and Polynomial-Time Union Checks

This module applies planar Helly's theorem (`Convex.helly_theorem'`) to halfplane unions and builds
step-counted `TimeM ℕ` decision procedures used across Sections 3.1–3.3 (`main.tex:567, 706, 728`):

* `helly_hpUnion_eq_univ`: `⋃ R = ℝ²` iff some subset of size `≤ 3` covers `ℝ²`.
* `helly_halfplane_subset_hpUnion`: `H ⊆ ⋃ R` iff `H ⊆ ⋃ R₀` for some `R₀ ⊆ R` with `|R₀| ≤ 3`.
* `timeCheckUnivCover`: `O(|H|^3)` check for `⋃ H = ℝ²` returning a `≤ 3`-element cover.
* `timeCheckHpSubsetUnion` and `timeCheckSubsetUnion`: `O(|Z₁| * |Z₂|^3)` check for
  `⋃ Z₁ ⊆ ⋃ Z₂`.
-/

public section

namespace Papers.arxiv_2305_03985

open Cslib.Algorithms.Lean

private theorem finrank_point2 : Module.finrank ℝ (Point 2) = 2 :=
  finrank_euclideanSpace_fin

/-- **Helly's theorem for halfplane covers**: a finite family `R` of halfplanes covers `ℝ²` iff
some subset `R₀ ⊆ R` of size at most `3` covers `ℝ²` (`main.tex:567, 706`). -/
theorem helly_hpUnion_eq_univ (R : Finset Halfplane) :
    hpUnion R = Set.univ ↔ ∃ R₀ ⊆ R, R₀.card ≤ 3 ∧ hpUnion R₀ = Set.univ := by
  constructor
  · intro huniv
    by_contra hno
    push Not at hno
    have hnonempty : (⋂ H ∈ R, (H : Set (Point 2))ᶜ).Nonempty := by
      refine Convex.helly_theorem' (𝕜 := ℝ) (fun H _ ↦ H.compl_convex) fun I hIR hIcard ↦ ?_
      rw [finrank_point2] at hIcard
      have hnotu : hpUnion I ≠ Set.univ := hno I hIR hIcard
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      apply hnotu
      ext p
      simp only [mem_hpUnion_iff, Set.mem_univ, iff_true]
      by_contra hnone
      push Not at hnone
      have hpI : p ∈ ⋂ H ∈ I, (H : Set (Point 2))ᶜ := by
        simp only [Set.mem_iInter, Set.mem_compl_iff, SetLike.mem_coe]
        exact hnone
      rw [hemp] at hpI
      exact hpI
    obtain ⟨p, hp⟩ := hnonempty
    have hpU : p ∈ hpUnion R := by rw [huniv]; trivial
    obtain ⟨H, hHR, hpH⟩ := mem_hpUnion_iff.mp hpU
    have hpC : p ∈ (H : Set (Point 2))ᶜ := (Set.mem_iInter₂.mp hp) H hHR
    exact hpC hpH
  · rintro ⟨R₀, hR₀R, _, hR₀u⟩
    exact Set.eq_univ_of_subset (hpUnion_mono hR₀R) hR₀u

/-- **Helly's theorem for halfplane inclusion**: `H ⊆ ⋃ R` iff `H ⊆ ⋃ R₀` for some `R₀ ⊆ R` of
size at most `3`. -/
theorem helly_halfplane_subset_hpUnion (H : Halfplane) (R : Finset Halfplane) :
    (H : Set (Point 2)) ⊆ hpUnion R ↔
      ∃ R₀ ⊆ R, R₀.card ≤ 3 ∧ (H : Set (Point 2)) ⊆ hpUnion R₀ := by
  classical
  constructor
  · intro hsub
    by_contra hno
    push Not at hno
    let F : Option Halfplane → Set (Point 2)
      | none => (H : Set (Point 2))
      | some K => (K : Set (Point 2))ᶜ
    let s : Finset (Option Halfplane) := insert none (R.image some)
    have hconv : ∀ o ∈ s, Convex ℝ (F o) := by
      intro o _
      cases o with
      | none => exact H.convex
      | some K => exact K.compl_convex
    have hinter : ∀ I ⊆ s, I.card ≤ Module.finrank ℝ (Point 2) + 1 →
        (⋂ o ∈ I, F o).Nonempty := by
      intro I hIs hIcard
      rw [finrank_point2] at hIcard
      let R₀ : Finset Halfplane := R.filter fun K ↦ some K ∈ I
      have hR₀R : R₀ ⊆ R := Finset.filter_subset _ _
      have hR₀card : R₀.card ≤ 3 := by
        have h1 : R₀.card = (R₀.image some).card :=
          (Finset.card_image_of_injective R₀ (Option.some_injective Halfplane)).symm
        have h2 : R₀.image some ⊆ I := by
          intro o ho
          obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp ho
          exact (Finset.mem_filter.mp hK).2
        have h3 := Finset.card_le_card h2
        omega
      have hnotSub : ¬ (H : Set (Point 2)) ⊆ hpUnion R₀ := hno R₀ hR₀R hR₀card
      rw [Set.not_subset] at hnotSub
      obtain ⟨p, hpH, hpNot⟩ := hnotSub
      refine ⟨p, Set.mem_iInter₂.mpr fun o ho ↦ ?_⟩
      cases o with
      | none => exact hpH
      | some K =>
        have hKR : K ∈ R := by
          have := hIs ho
          simp only [s, Finset.mem_insert, Finset.mem_image, reduceCtorEq, false_or] at this
          obtain ⟨K', hK'R, hEq⟩ := this
          cases hEq
          exact hK'R
        intro hpK
        exact hpNot (mem_hpUnion_iff.mpr ⟨K, Finset.mem_filter.mpr ⟨hKR, ho⟩, hpK⟩)
    obtain ⟨p, hp⟩ := Convex.helly_theorem' (𝕜 := ℝ) hconv hinter
    have hpH : p ∈ H := (Set.mem_iInter₂.mp hp) none (Finset.mem_insert_self ..)
    obtain ⟨K, hKR, hpK⟩ := mem_hpUnion_iff.mp (hsub hpH)
    have hpC : p ∈ (K : Set (Point 2))ᶜ :=
      (Set.mem_iInter₂.mp hp) (some K)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hKR))
    exact hpC hpK
  · rintro ⟨R₀, hR₀R, _, hR₀sub⟩
    exact hR₀sub.trans (hpUnion_mono hR₀R)

private noncomputable def checkUnivStep3 (H₁ H₂ : Halfplane)
    (acc₃ : Option (List Halfplane)) (H₃ : Halfplane) : TimeM ℕ (Option (List Halfplane)) := by
  classical
  exact match acc₃ with
    | some Z => tickRet (some Z)
    | none =>
      tickRet (if hpUnion (toFset [H₁, H₂, H₃]) = Set.univ then some [H₁, H₂, H₃] else none)

private noncomputable def checkUnivStep2 (H : List Halfplane) (H₁ : Halfplane)
    (acc₂ : Option (List Halfplane)) (H₂ : Halfplane) : TimeM ℕ (Option (List Halfplane)) :=
  match acc₂ with
  | some Z => tickRet (some Z)
  | none => timeFoldl (checkUnivStep3 H₁ H₂) none H

private noncomputable def checkUnivStep1 (H : List Halfplane)
    (acc : Option (List Halfplane)) (H₁ : Halfplane) : TimeM ℕ (Option (List Halfplane)) :=
  match acc with
  | some Z => tickRet (some Z)
  | none => timeFoldl (checkUnivStep2 H H₁) none H

/-- Step-counted check for whether `⋃ H = ℝ²` via Helly's theorem, returning a witnessing cover
of size at most `3` in `O(|H|^3)` steps (`main.tex:567-568, 706-707`). -/
noncomputable def timeCheckUnivCover (H : List Halfplane) : TimeM ℕ (Option (List Halfplane)) :=
  timeFoldl (checkUnivStep1 H) none H

/-- Correctness of `timeCheckUnivCover`: returns a `≤ 3`-element cover of `ℝ²` iff `⋃ H = ℝ²`. -/
theorem timeCheckUnivCover_spec (H : List Halfplane) :
    (∀ Z, (timeCheckUnivCover H).ret = some Z →
      toFset Z ⊆ toFset H ∧ Z.length ≤ 3 ∧ hpUnion (toFset Z) = Set.univ) ∧
    (hpUnion (toFset H) = Set.univ → (timeCheckUnivCover H).ret.isSome) := by
  classical
  have hfold_opt : ∀ {α : Type} (f : α → Option (List Halfplane)) (l : List α)
      (acc : Option (List Halfplane)),
      (∀ Z, acc = some Z →
        toFset Z ⊆ toFset H ∧ Z.length ≤ 3 ∧ hpUnion (toFset Z) = Set.univ) →
      (∀ a ∈ l, ∀ Z, f a = some Z →
        toFset Z ⊆ toFset H ∧ Z.length ≤ 3 ∧ hpUnion (toFset Z) = Set.univ) →
      (∀ Z, l.foldl (fun b a ↦ match b with | some W => some W | none => f a) acc = some Z →
        toFset Z ⊆ toFset H ∧ Z.length ≤ 3 ∧ hpUnion (toFset Z) = Set.univ) ∧
      ((acc.isSome ∨ ∃ a ∈ l, (f a).isSome) →
        (l.foldl (fun b a ↦ match b with | some W => some W | none => f a) acc).isSome) := by
    intro α f l
    induction l with
    | nil =>
      intro acc hacc _
      refine ⟨hacc, fun h ↦ ?_⟩
      rcases h with h1 | ⟨_, h2, _⟩
      · exact h1
      · cases h2
    | cons a l ih =>
      intro acc hacc hf
      simp only [List.foldl_cons]
      cases acc with
      | some W =>
        have hstep := ih (some W) (fun Z hZ ↦ hacc Z hZ)
          (fun x hx ↦ hf x (List.mem_cons_of_mem _ hx))
        exact ⟨hstep.1, fun _ ↦ hstep.2 (Or.inl rfl)⟩
      | none =>
        have hstep := ih (f a) (hf a (List.mem_cons_self ..))
          (fun x hx ↦ hf x (List.mem_cons_of_mem _ hx))
        refine ⟨hstep.1, fun h ↦ hstep.2 ?_⟩
        rcases h with h1 | ⟨x, hx, hfx⟩
        · simp at h1
        · rcases List.mem_cons.mp hx with rfl | hxl
          · exact Or.inl hfx
          · exact Or.inr ⟨x, hxl, hfx⟩
  let f3 : Halfplane → Halfplane → Halfplane → Option (List Halfplane) := fun H₁ H₂ H₃ ↦
    if hpUnion (toFset [H₁, H₂, H₃]) = Set.univ then some [H₁, H₂, H₃] else none
  let f2 : Halfplane → Halfplane → Option (List Halfplane) := fun H₁ H₂ ↦
    H.foldl (fun acc₃ H₃ ↦ match acc₃ with | some W => some W | none => f3 H₁ H₂ H₃) none
  let f1 : Halfplane → Option (List Halfplane) := fun H₁ ↦
    H.foldl (fun acc₂ H₂ ↦ match acc₂ with | some W => some W | none => f2 H₁ H₂) none
  have hret3 : ∀ H₁ H₂, (timeFoldl (checkUnivStep3 H₁ H₂) none H).ret = f2 H₁ H₂ := fun H₁ H₂ ↦ by
    rw [ret_timeFoldl]
    dsimp only [f2]
    congr 1
    funext acc₃ H₃
    cases acc₃ <;> simp [checkUnivStep3, f3]
  have hret2 : ∀ H₁, (timeFoldl (checkUnivStep2 H H₁) none H).ret = f1 H₁ := fun H₁ ↦ by
    rw [ret_timeFoldl]
    dsimp only [f1]
    congr 1
    funext acc₂ H₂
    cases acc₂ with
    | some Z => simp [checkUnivStep2]
    | none => simpa [checkUnivStep2] using hret3 H₁ H₂
  have hret_eq : (timeCheckUnivCover H).ret =
      H.foldl (fun acc H₁ ↦ match acc with | some W => some W | none => f1 H₁) none := by
    unfold timeCheckUnivCover
    rw [ret_timeFoldl]
    congr 1
    funext acc H₁
    cases acc with
    | some Z => simp [checkUnivStep1]
    | none => simpa [checkUnivStep1] using hret2 H₁
  have hf3_ok : ∀ H₁ ∈ H, ∀ H₂ ∈ H, ∀ H₃ ∈ H, ∀ Z, f3 H₁ H₂ H₃ = some Z →
      toFset Z ⊆ toFset H ∧ Z.length ≤ 3 ∧ hpUnion (toFset Z) = Set.univ := by
    intro H₁ h1 H₂ h2 H₃ h3 Z hZ
    dsimp only [f3] at hZ
    split_ifs at hZ with hu
    cases hZ
    refine ⟨fun K hK ↦ ?_, by simp, hu⟩
    simp only [mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hK ⊢
    rcases hK with rfl | rfl | rfl <;> assumption
  have hf2_ok : ∀ H₁ ∈ H, ∀ H₂ ∈ H, ∀ Z, f2 H₁ H₂ = some Z →
      toFset Z ⊆ toFset H ∧ Z.length ≤ 3 ∧ hpUnion (toFset Z) = Set.univ := fun H₁ h1 H₂ h2 ↦
    (hfold_opt (f3 H₁ H₂) H none (fun _ h ↦ by cases h) (hf3_ok H₁ h1 H₂ h2)).1
  have hf1_ok : ∀ H₁ ∈ H, ∀ Z, f1 H₁ = some Z →
      toFset Z ⊆ toFset H ∧ Z.length ≤ 3 ∧ hpUnion (toFset Z) = Set.univ := fun H₁ h1 ↦
    (hfold_opt (f2 H₁) H none (fun _ h ↦ by cases h) (hf2_ok H₁ h1)).1
  have hmain := hfold_opt f1 H none (fun _ h ↦ by cases h) hf1_ok
  rw [hret_eq]
  refine ⟨hmain.1, fun huniv ↦ hmain.2 (Or.inr ?_)⟩
  obtain ⟨R₀, hR₀H, hR₀card, hR₀u⟩ := (helly_hpUnion_eq_univ (toFset H)).mp huniv
  have hR₀ne : R₀.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, hpUnion_empty] at hR₀u
    exact Set.empty_ne_univ hR₀u
  obtain ⟨H₁, H₂, H₃, h1, h2, h3, hsubR₀⟩ :
      ∃ H₁ H₂ H₃, H₁ ∈ R₀ ∧ H₂ ∈ R₀ ∧ H₃ ∈ R₀ ∧ R₀ ⊆ toFset [H₁, H₂, H₃] := by
    obtain ⟨L₀, hL₀⟩ : ∃ L₀ : List Halfplane, L₀ = R₀.toList := ⟨R₀.toList, rfl⟩
    have hlen : L₀.length ≤ 3 := by rw [hL₀, Finset.length_toList]; exact hR₀card
    have hmem : ∀ K, K ∈ L₀ ↔ K ∈ R₀ := fun K ↦ by rw [hL₀, Finset.mem_toList]
    cases L₀ with
    | nil =>
      obtain ⟨K, hK⟩ := hR₀ne
      exact (List.not_mem_nil ((hmem K).mpr hK)).elim
    | cons a l1 =>
      cases l1 with
      | nil =>
        refine ⟨a, a, a, (hmem a).mp (by simp), (hmem a).mp (by simp), (hmem a).mp (by simp),
          fun K hK ↦ ?_⟩
        have := (hmem K).mpr hK
        simp only [List.mem_singleton] at this
        simp [this]
      | cons b l2 =>
        cases l2 with
        | nil =>
          refine ⟨a, b, b, (hmem a).mp (by simp), (hmem b).mp (by simp), (hmem b).mp (by simp),
            fun K hK ↦ ?_⟩
          have := (hmem K).mpr hK
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          simp [this]
        | cons c l3 =>
          cases l3 with
          | nil =>
            refine ⟨a, b, c, (hmem a).mp (by simp), (hmem b).mp (by simp), (hmem c).mp (by simp),
              fun K hK ↦ ?_⟩
            have := (hmem K).mpr hK
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            simp [this]
          | cons d l4 =>
            simp only [List.length_cons] at hlen
            omega
  have hu3 : hpUnion (toFset [H₁, H₂, H₃]) = Set.univ :=
    Set.eq_univ_of_subset (hpUnion_mono hsubR₀) hR₀u
  have h1H : H₁ ∈ H := mem_toFset.mp (hR₀H h1)
  have h2H : H₂ ∈ H := mem_toFset.mp (hR₀H h2)
  have h3H : H₃ ∈ H := mem_toFset.mp (hR₀H h3)
  have hf3_some : (f3 H₁ H₂ H₃).isSome := by
    simp only [f3, hu3, ↓reduceIte]
    rfl
  have hf2_some : (f2 H₁ H₂).isSome :=
    (hfold_opt (f3 H₁ H₂) H none (fun _ h ↦ by cases h) (hf3_ok H₁ h1H H₂ h2H)).2
      (Or.inr ⟨H₃, h3H, hf3_some⟩)
  have hf1_some : (f1 H₁).isSome :=
    (hfold_opt (f2 H₁) H none (fun _ h ↦ by cases h) (hf2_ok H₁ h1H)).2
      (Or.inr ⟨H₂, h2H, hf2_some⟩)
  exact ⟨H₁, h1H, hf1_some⟩

/-- Cubic `O(|H|^3)` time bound for `timeCheckUnivCover`. -/
theorem timeCheckUnivCover_time_le (H : List Halfplane) :
    (timeCheckUnivCover H).time ≤ 4 * (H.length + 1) ^ 3 := by
  unfold timeCheckUnivCover
  have h3 : ∀ (H₁ H₂ : Halfplane),
      (timeFoldl (checkUnivStep3 H₁ H₂) none H).time ≤ 2 * H.length := fun H₁ H₂ ↦ by
    refine (time_timeFoldl_le (checkUnivStep3 H₁ H₂) none H 1 fun b _ _ ↦ ?_).trans (by omega)
    cases b <;> simp [checkUnivStep3]
  have h2 : ∀ (H₁ : Halfplane),
      (timeFoldl (checkUnivStep2 H H₁) none H).time ≤
        H.length * (2 * H.length + 2) := fun H₁ ↦ by
    refine (time_timeFoldl_le (checkUnivStep2 H H₁) none H (2 * H.length + 1)
      fun b H₂ _ ↦ ?_).trans (by nlinarith)
    cases b with
    | some Z => simp [checkUnivStep2]
    | none => exact (h3 H₁ H₂).trans (by omega)
  have h1 := time_timeFoldl_le (checkUnivStep1 H) none H (H.length * (2 * H.length + 2) + 1)
    fun b H₁ _ ↦ by
      cases b with
      | some Z => simp [checkUnivStep1]
      | none => exact (h2 H₁).trans (by omega)
  refine h1.trans ?_
  nlinarith

private noncomputable def checkHpStep3 (K H₁ H₂ : Halfplane)
    (acc₃ : Bool) (H₃ : Halfplane) : TimeM ℕ Bool := by
  classical
  exact if acc₃ then tickRet true
    else tickRet (decide ((K : Set (Point 2)) ⊆ hpUnion (toFset [H₁, H₂, H₃])))

private noncomputable def checkHpStep2 (K : Halfplane) (Z₂ : List Halfplane) (H₁ : Halfplane)
    (acc₂ : Bool) (H₂ : Halfplane) : TimeM ℕ Bool :=
  if acc₂ then tickRet true else timeFoldl (checkHpStep3 K H₁ H₂) false Z₂

private noncomputable def checkHpStep1 (K : Halfplane) (Z₂ : List Halfplane)
    (acc : Bool) (H₁ : Halfplane) : TimeM ℕ Bool :=
  if acc then tickRet true else timeFoldl (checkHpStep2 K Z₂ H₁) false Z₂

/-- Step-counted check for whether a single halfplane `K` is contained in `⋃ Z₂` via Helly's
theorem in `O(|Z₂|^3)` steps. -/
noncomputable def timeCheckHpSubsetUnion (K : Halfplane) (Z₂ : List Halfplane) : TimeM ℕ Bool :=
  timeFoldl (checkHpStep1 K Z₂) false Z₂

private theorem ret_foldl_or_fn {α : Type} (f : α → Bool) (l : List α) (acc : Bool) :
    l.foldl (fun b a ↦ if b then true else f a) acc = (acc || l.any f) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.any_cons, ih]
    cases acc <;> simp

theorem ret_timeCheckHpSubsetUnion (K : Halfplane) (Z₂ : List Halfplane) :
    (timeCheckHpSubsetUnion K Z₂).ret = true ↔ (K : Set (Point 2)) ⊆ hpUnion (toFset Z₂) := by
  classical
  let p3 : Halfplane → Halfplane → Halfplane → Bool := fun H₁ H₂ H₃ ↦
    decide ((K : Set (Point 2)) ⊆ hpUnion (toFset [H₁, H₂, H₃]))
  have hret3 : ∀ H₁ H₂, (timeFoldl (checkHpStep3 K H₁ H₂) false Z₂).ret =
      Z₂.any (fun H₃ ↦ p3 H₁ H₂ H₃) := fun H₁ H₂ ↦ by
    rw [ret_timeFoldl]
    have hfun : (fun acc₃ H₃ ↦ (checkHpStep3 K H₁ H₂ acc₃ H₃).ret) =
        fun acc₃ H₃ ↦ if acc₃ then true else p3 H₁ H₂ H₃ := by
      funext acc₃ H₃
      cases acc₃ <;> simp [checkHpStep3, p3]
    rw [hfun, ret_foldl_or_fn, Bool.false_or]
  have hret2 : ∀ H₁, (timeFoldl (checkHpStep2 K Z₂ H₁) false Z₂).ret =
      Z₂.any (fun H₂ ↦ Z₂.any (fun H₃ ↦ p3 H₁ H₂ H₃)) := fun H₁ ↦ by
    rw [ret_timeFoldl]
    have hfun : (fun acc₂ H₂ ↦ (checkHpStep2 K Z₂ H₁ acc₂ H₂).ret) =
        fun acc₂ H₂ ↦ if acc₂ then true else Z₂.any (fun H₃ ↦ p3 H₁ H₂ H₃) := by
      funext acc₂ H₂
      cases acc₂ with
      | true => simp [checkHpStep2]
      | false => simpa [checkHpStep2] using hret3 H₁ H₂
    rw [hfun, ret_foldl_or_fn, Bool.false_or]
  have hret : (timeCheckHpSubsetUnion K Z₂).ret =
      Z₂.any (fun H₁ ↦ Z₂.any (fun H₂ ↦ Z₂.any (fun H₃ ↦ p3 H₁ H₂ H₃))) := by
    unfold timeCheckHpSubsetUnion
    rw [ret_timeFoldl]
    have hfun : (fun acc H₁ ↦ (checkHpStep1 K Z₂ acc H₁).ret) =
        fun acc H₁ ↦ if acc then true else Z₂.any (fun H₂ ↦ Z₂.any (fun H₃ ↦ p3 H₁ H₂ H₃)) := by
      funext acc H₁
      cases acc with
      | true => simp [checkHpStep1]
      | false => simpa [checkHpStep1] using hret2 H₁
    rw [hfun, ret_foldl_or_fn, Bool.false_or]
  rw [hret]
  simp only [List.any_eq_true, p3, decide_eq_true_eq]
  rw [helly_halfplane_subset_hpUnion]
  constructor
  · rintro ⟨H₁, h1, H₂, h2, H₃, h3, hsub⟩
    refine ⟨toFset [H₁, H₂, H₃], fun J hJ ↦ ?_, ?_, hsub⟩
    · simp only [mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hJ ⊢
      rcases hJ with rfl | rfl | rfl <;> assumption
    · exact (card_toFset_le _).trans (by simp)
  · rintro ⟨R₀, hR₀sub, hR₀card, hsub⟩
    have hR₀ne : R₀.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, hpUnion_empty] at hsub
      obtain ⟨p, hp⟩ := K.nonempty
      exact hsub hp
    obtain ⟨L₀, hL₀⟩ : ∃ L₀ : List Halfplane, L₀ = R₀.toList := ⟨R₀.toList, rfl⟩
    have hlen : L₀.length ≤ 3 := by rw [hL₀, Finset.length_toList]; exact hR₀card
    have hmem : ∀ J, J ∈ L₀ ↔ J ∈ R₀ := fun J ↦ by rw [hL₀, Finset.mem_toList]
    cases L₀ with
    | nil =>
      obtain ⟨J, hJ⟩ := hR₀ne
      exact (List.not_mem_nil ((hmem J).mpr hJ)).elim
    | cons a l1 =>
      cases l1 with
      | nil =>
        have ha : a ∈ Z₂ := mem_toFset.mp (hR₀sub ((hmem a).mp (by simp)))
        refine ⟨a, ha, a, ha, a, ha, hsub.trans (hpUnion_mono fun J hJ ↦ ?_)⟩
        have := (hmem J).mpr hJ; simp only [List.mem_singleton] at this; simp [this]
      | cons b l2 =>
        cases l2 with
        | nil =>
          have ha : a ∈ Z₂ := mem_toFset.mp (hR₀sub ((hmem a).mp (by simp)))
          have hb : b ∈ Z₂ := mem_toFset.mp (hR₀sub ((hmem b).mp (by simp)))
          refine ⟨a, ha, b, hb, b, hb, hsub.trans (hpUnion_mono fun J hJ ↦ ?_)⟩
          have := (hmem J).mpr hJ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          simp [this]
        | cons c l3 =>
          cases l3 with
          | nil =>
            have ha : a ∈ Z₂ := mem_toFset.mp (hR₀sub ((hmem a).mp (by simp)))
            have hb : b ∈ Z₂ := mem_toFset.mp (hR₀sub ((hmem b).mp (by simp)))
            have hc : c ∈ Z₂ := mem_toFset.mp (hR₀sub ((hmem c).mp (by simp)))
            refine ⟨a, ha, b, hb, c, hc, hsub.trans (hpUnion_mono fun J hJ ↦ ?_)⟩
            have := (hmem J).mpr hJ
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            simp [this]
          | cons d l4 =>
            simp only [List.length_cons] at hlen
            omega

theorem time_timeCheckHpSubsetUnion_le (K : Halfplane) (Z₂ : List Halfplane) :
    (timeCheckHpSubsetUnion K Z₂).time ≤ 4 * (Z₂.length + 1) ^ 3 := by
  unfold timeCheckHpSubsetUnion
  have h3 : ∀ (H₁ H₂ : Halfplane),
      (timeFoldl (checkHpStep3 K H₁ H₂) false Z₂).time ≤ 2 * Z₂.length := fun H₁ H₂ ↦ by
    refine (time_timeFoldl_le (checkHpStep3 K H₁ H₂) false Z₂ 1 fun b _ _ ↦ ?_).trans (by omega)
    cases b <;> simp [checkHpStep3]
  have h2 : ∀ (H₁ : Halfplane),
      (timeFoldl (checkHpStep2 K Z₂ H₁) false Z₂).time ≤
        Z₂.length * (2 * Z₂.length + 2) := fun H₁ ↦ by
    refine (time_timeFoldl_le (checkHpStep2 K Z₂ H₁) false Z₂ (2 * Z₂.length + 1)
      fun b H₂ _ ↦ ?_).trans (by nlinarith)
    cases b with
    | true => simp [checkHpStep2]
    | false => exact (h3 H₁ H₂).trans (by omega)
  have h1 := time_timeFoldl_le (checkHpStep1 K Z₂) false Z₂ (Z₂.length * (2 * Z₂.length + 2) + 1)
    fun b H₁ _ ↦ by
      cases b with
      | true => simp [checkHpStep1]
      | false => exact (h2 H₁).trans (by omega)
  refine h1.trans ?_
  nlinarith

/-- Step-counted check for `⋃ Z₁ ⊆ ⋃ Z₂` via Helly's theorem in `O(|Z₁| * (|Z₂| + 1)^3)` steps. -/
noncomputable def timeCheckSubsetUnion (Z₁ Z₂ : List Halfplane) : TimeM ℕ Bool :=
  timeFoldl (fun acc K ↦
    if !acc then tickRet false
    else timeCheckHpSubsetUnion K Z₂) true Z₁

/-- Correctness of `timeCheckSubsetUnion`: returns `true` iff `⋃ Z₁ ⊆ ⋃ Z₂`. -/
theorem ret_timeCheckSubsetUnion (Z₁ Z₂ : List Halfplane) :
    (timeCheckSubsetUnion Z₁ Z₂).ret = true ↔
      hpUnion (toFset Z₁) ⊆ hpUnion (toFset Z₂) := by
  have hand : ∀ (l : List Halfplane) (acc : Bool),
      l.foldl (fun b K ↦ if !b then false else (timeCheckHpSubsetUnion K Z₂).ret) acc =
        (acc && l.all (fun K ↦ (timeCheckHpSubsetUnion K Z₂).ret)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons K l ih =>
      intro acc
      simp only [List.foldl_cons, List.all_cons, ih]
      cases acc <;> simp
  unfold timeCheckSubsetUnion
  rw [ret_timeFoldl]
  have hfun : (fun b K ↦
      (if (!b) = true then tickRet false else timeCheckHpSubsetUnion K Z₂).ret) =
      fun b K ↦ if !b then false else (timeCheckHpSubsetUnion K Z₂).ret := by
    funext b K; cases b <;> simp
  rw [hfun, hand, Bool.true_and, List.all_eq_true]
  simp only [ret_timeCheckHpSubsetUnion]
  constructor
  · intro hall p hp
    obtain ⟨K, hKZ₁, hpK⟩ := mem_hpUnion_iff.mp hp
    exact hall K (mem_toFset.mp hKZ₁) hpK
  · intro hsub K hK p hpK
    exact hsub (mem_hpUnion_iff.mpr ⟨K, mem_toFset.mpr hK, hpK⟩)

/-- Polynomial `O(|Z₁| * (|Z₂| + 1)^3)` time bound for `timeCheckSubsetUnion`. -/
theorem time_timeCheckSubsetUnion_le (Z₁ Z₂ : List Halfplane) :
    (timeCheckSubsetUnion Z₁ Z₂).time ≤ Z₁.length * (4 * (Z₂.length + 1) ^ 3 + 1) := by
  unfold timeCheckSubsetUnion
  refine time_timeFoldl_le _ true Z₁ (4 * (Z₂.length + 1) ^ 3) fun b K _ ↦ ?_
  cases b with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, time_tickRet]
    have h1 : 1 ≤ (Z₂.length + 1) ^ 3 := Nat.one_le_pow 3 _ (by omega)
    omega
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact time_timeCheckHpSubsetUnion_le K Z₂

end Papers.arxiv_2305_03985
