module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurusch Ebrahimi-Fard, Frederic Patras,
   "Effective Action in Free Probability", arXiv:2305.08871, https://arxiv.org/abs/2305.08871,
   DOI: https://doi.org/10.61102/1024-2953-mprf.2024.30.1.006. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ConditionallyFreeProbability.Series.Functional

import Mathlib.Tactic.Ring

/-!
# Free Probability Generating Series and Speicher's Functional Equation

This module formalizes Section 2 of Ebrahimi-Fard and Patras, *Effective Action in Free
Probability* (`arXiv:2305.08871v1`), over the canonical noncommutative formal word-series carrier
`TauCeti.WordSeries ι K`.

## Main declarations

- `Papers.arxiv_2305_08871.jointMomentSeries_eq_one_add_substRight_jointRSeries` and
  `eq_jointRSeries_of_eq_one_add_substRight`: Speicher's functional equation
  `M(x) = 1 + K(x M(x))` and unique characterization of the multivariate free cumulant series.
- `Papers.arxiv_2305_08871.moment_zero`, `moment_one`, `moment_two`, `moment_three`,
  `moment_four`: low-degree moment-cumulant relations through order 4.

## Source correspondence

- `1PI_final-arXiv-1.tex`:
  - Section `\label{sec:freeproba}` (`\eqref{eq:moments}`, `\eqref{eq:cumulants}`,
    `\eqref{eq:speicher}`, low-degree expansions).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_08871

open Finset TauCeti

/-! ### Section 2: Free probability generating series and Speicher's equation -/

section FreeProbability

variable {K A ι : Type*} [CommRing K] [Monoid A] [Fintype ι]

/-- Speicher's functional equation `M(x) = 1 + K(x M(x))` relating the multivariate moment
generating series `jointMomentSeries φ a` and free cumulant generating series
`jointRSeries φ a`. -/
theorem jointMomentSeries_eq_one_add_substRight_jointRSeries (φ : A → K) (hφ : φ 1 = 1)
    (a : ι → A) :
    jointMomentSeries φ a =
      1 + WordSeries.substRight (jointRSeries φ a) (jointMomentSeries φ a) :=
  ProbabilityTheory.jointMomentSeries_eq_one_add_substRight_jointRSeries φ hφ a

/-- The constant-free series `jointRSeries φ a` is uniquely characterized among constant-free
series by `M(x) = 1 + K(x M(x))`. -/
theorem eq_jointRSeries_of_eq_one_add_substRight (φ : A → K) (hφ : φ 1 = 1) (a : ι → A)
    {C : WordSeries ι K} (hC0 : WordSeries.constantCoeff C = 0)
    (hCM : jointMomentSeries φ a = 1 + WordSeries.substRight C (jointMomentSeries φ a)) :
    C = jointRSeries φ a := by
  have hM1 : WordSeries.constantCoeff (jointMomentSeries φ a) = 1 := by simp [hφ]
  exact (WordSeries.existsUnique_eq_one_add_substRight hM1).unique ⟨hC0, hCM⟩
    ⟨constantCoeff_jointRSeries φ a,
      jointMomentSeries_eq_one_add_substRight_jointRSeries φ hφ a⟩

end FreeProbability

section LowDegreeMoments

variable {K A ι : Type*} [CommRing K]

/-- Order-`0` moment `m^{(0)} = φ(1) = 1`. -/
theorem moment_zero [Monoid A] (φ : A → K) (hφ : φ 1 = 1) (a : ι → A) :
    WordSeries.constantCoeff (jointMomentSeries φ a) = 1 := by
  simp [hφ]

/-- Order-`1` moment `m^{(1)}_{j₁} = k^{(1)}_{j₁}`. -/
theorem moment_one [Monoid A] (φ : A → K) (a : ι → A) (j₁ : ι) :
    WordSeries.coeff (FreeMonoid.of j₁) (jointMomentSeries φ a) =
      WordSeries.coeff (FreeMonoid.of j₁) (jointRSeries φ a) := by
  have h1 : (FreeMonoid.of j₁).toList.length = 1 := by simp
  rw [coeff_jointMomentSeries, coeff_jointRSeries _ _ _ (by omega)]
  have hu : (univ : Finset (Fin (FreeMonoid.of j₁).toList.length)) = {⟨0, by simp⟩} := by
    ext x
    simp only [mem_univ, mem_singleton, true_iff, Fin.ext_iff]
    have hx := x.isLt
    omega
  rw [hu, freeCumulant_singleton]
  simp

private lemma freeMonoid_of_mul_ne_one (i : ι) (u : FreeMonoid ι) :
    FreeMonoid.of i * u ≠ 1 := by
  intro h
  have hl := congrArg (fun x : FreeMonoid ι => x.toList.length) h
  simp at hl

private lemma coeff_of_mul_X_mul [DecidableEq ι] (M : WordSeries ι K)
    (i j : ι) (w : FreeMonoid ι) :
    WordSeries.coeff (FreeMonoid.of j * w) (WordSeries.X i * M) =
      if i = j then WordSeries.coeff w M else 0 := by
  have hX : (WordSeries.X i : WordSeries ι K) = WordSeries.monomial (FreeMonoid.of i) 1 := by
    ext v; classical simp
  rw [hX]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, WordSeries.coeff_monomial_mul, one_mul]
  · simp only [hij, ↓reduceIte]
    rw [WordSeries.coeff_mul]
    refine sum_eq_zero fun p hp => ?_
    have hne : p.1 ≠ FreeMonoid.of i := by
      intro hp1
      have hl := congrArg FreeMonoid.toList (mem_mulAntidiagonal.mp hp)
      rw [hp1] at hl
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append] at hl
      exact hij (List.cons.inj hl).1
    simp [hne]

private lemma coeff_lift_intField_cons [DecidableEq ι] (M : WordSeries ι K)
    (i : ι) (u : FreeMonoid ι) (j : ι) (w : FreeMonoid ι) :
    WordSeries.coeff (FreeMonoid.of j * w)
        (FreeMonoid.lift (fun r => WordSeries.X r * M) (FreeMonoid.of i * u)) =
      if j = i then
        WordSeries.coeff w (M * FreeMonoid.lift (fun r => WordSeries.X r * M) u)
      else 0 := by
  rw [map_mul, FreeMonoid.lift_eval_of, mul_assoc, coeff_of_mul_X_mul]
  by_cases hji : j = i
  · subst hji; simp
  · have hij : i ≠ j := Ne.symm hji
    simp [hji, hij]

private lemma coeff_substRight_cons [Fintype ι] (f M : WordSeries ι K)
    (j : ι) (l : List ι) :
    WordSeries.coeff (FreeMonoid.ofList (j :: l)) (WordSeries.substRight f M) =
      ∑ k ∈ range (l.length + 1),
        ∑ u ∈ WordSeries.wordsOfLength k,
          WordSeries.coeff (FreeMonoid.of j * u) f *
            WordSeries.coeff (FreeMonoid.ofList l)
              (M * FreeMonoid.lift (fun r => WordSeries.X r * M) u) := by
  classical
  have hof : FreeMonoid.ofList (j :: l) = FreeMonoid.of j * FreeMonoid.ofList l := rfl
  have hlen : (FreeMonoid.ofList (j :: l)).toList.length = l.length + 1 := by simp
  rw [WordSeries.coeff_substRight, hlen]
  have hw_eq : WordSeries.wordsOfLengthLe (ι := ι) (l.length + 1) =
      insert (1 : FreeMonoid ι)
        ((range (l.length + 1)).biUnion fun k =>
          (WordSeries.wordsOfLength (ι := ι) k).biUnion fun u =>
            (univ : Finset ι).image fun i => FreeMonoid.of i * u) := by
    ext v
    simp only [WordSeries.mem_wordsOfLengthLe, mem_insert, mem_biUnion, mem_range,
      WordSeries.mem_wordsOfLength, mem_image, mem_univ, true_and]
    constructor
    · intro hv
      cases hl : v.toList with
      | nil => exact Or.inl (FreeMonoid.ext hl)
      | cons i xs =>
        refine Or.inr ⟨xs.length, by simp only [hl, List.length_cons] at hv; omega,
          FreeMonoid.ofList xs, by simp, i, FreeMonoid.ext (by simp [hl])⟩
    · rintro (rfl | ⟨k, hk, u, rfl, i, rfl⟩)
      · simp
      · simp; omega
  rw [hw_eq, sum_insert]
  · have h1_ne : FreeMonoid.of j * FreeMonoid.ofList l ≠ 1 :=
      freeMonoid_of_mul_ne_one j (FreeMonoid.ofList l)
    rw [hof, map_one, WordSeries.coeff_one]
    simp only [h1_ne, ↓reduceIte, mul_zero, zero_add]
    rw [sum_biUnion]
    · refine sum_congr rfl fun k _ => ?_
      rw [sum_biUnion]
      · refine sum_congr rfl fun u _ => ?_
        rw [sum_image]
        · rw [sum_eq_single j]
          · rw [coeff_lift_intField_cons]; simp
          · intro i _ hij
            rw [coeff_lift_intField_cons]
            simp [hij.symm]
          · simp
        · intro x _ y _ hab
          have hl := congrArg FreeMonoid.toList hab
          simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append] at hl
          exact (List.cons.inj hl).1
      · intro u₁ _ u₂ _ hu
        refine disjoint_left.mpr fun v hv₁ hv₂ => ?_
        rw [mem_image] at hv₁ hv₂
        obtain ⟨i₁, _, rfl⟩ := hv₁
        obtain ⟨i₂, _, heq⟩ := hv₂
        have hl := congrArg FreeMonoid.toList heq
        simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append] at hl
        exact hu (FreeMonoid.ext (List.cons.inj hl).2.symm)
    · intro k₁ _ k₂ _ hk
      refine disjoint_left.mpr fun v hv₁ hv₂ => ?_
      rw [mem_biUnion] at hv₁ hv₂
      obtain ⟨u₁, hu₁, hv₁⟩ := hv₁
      obtain ⟨u₂, hu₂, hv₂⟩ := hv₂
      rw [mem_image] at hv₁ hv₂
      obtain ⟨i₁, _, rfl⟩ := hv₁
      obtain ⟨i₂, _, heq⟩ := hv₂
      have hl := congrArg (fun x : FreeMonoid ι => x.toList.length) heq
      rw [WordSeries.mem_wordsOfLength] at hu₁ hu₂
      simp [hu₁, hu₂] at hl
      exact hk hl.symm
  · simp only [mem_biUnion, mem_range, WordSeries.mem_wordsOfLength, mem_image, mem_univ,
      true_and]
    rintro ⟨k, _, u, _, i, hi⟩
    exact freeMonoid_of_mul_ne_one i u hi

private lemma sum_wordsOfLength_zero [Fintype ι] {R : Type*} [AddCommMonoid R]
    (g : FreeMonoid ι → R) :
    ∑ u ∈ WordSeries.wordsOfLength (ι := ι) 0, g u = g 1 := by
  classical
  have h0 : WordSeries.wordsOfLength (ι := ι) 0 = {1} := by
    ext u
    simp only [WordSeries.mem_wordsOfLength, mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h => FreeMonoid.ext h, fun h => by subst h; simp⟩
  rw [h0, sum_singleton]

private lemma sum_wordsOfLength_one [Fintype ι] {R : Type*} [AddCommMonoid R]
    (g : FreeMonoid ι → R) :
    ∑ u ∈ WordSeries.wordsOfLength (ι := ι) 1, g u = ∑ i : ι, g (FreeMonoid.of i) := by
  classical
  have h1 : WordSeries.wordsOfLength (ι := ι) 1 = (univ : Finset ι).image FreeMonoid.of := by
    ext u
    simp only [WordSeries.mem_wordsOfLength, mem_image, mem_univ, true_and]
    constructor
    · intro hu
      cases hl : u.toList with
      | nil => simp [hl] at hu
      | cons i xs =>
        have hlen : xs.length + 1 = 1 := by simpa [hl] using hu
        have hxs : xs = [] := List.length_eq_zero_iff.mp (by omega)
        subst hxs
        exact ⟨i, FreeMonoid.ext (by simp [hl])⟩
    · rintro ⟨i, rfl⟩; simp
  rw [h1, sum_image (fun _ _ _ _ h => FreeMonoid.of_injective h)]

private lemma sum_wordsOfLength_two [Fintype ι] {R : Type*} [AddCommMonoid R]
    (g : FreeMonoid ι → R) :
    ∑ u ∈ WordSeries.wordsOfLength (ι := ι) 2, g u =
      ∑ p : ι × ι, g (FreeMonoid.ofList [p.1, p.2]) := by
  classical
  have h2 : WordSeries.wordsOfLength (ι := ι) 2 =
      (univ : Finset (ι × ι)).image (fun p => FreeMonoid.ofList [p.1, p.2]) := by
    ext u
    simp only [WordSeries.mem_wordsOfLength, mem_image, mem_univ, true_and]
    constructor
    · intro hu
      cases hl : u.toList with
      | nil => simp [hl] at hu
      | cons x xs =>
        cases hxs : xs with
        | nil => simp [hl, hxs] at hu
        | cons y ys =>
          have hlen : ys.length + 2 = 2 := by simpa [hl, hxs] using hu
          have hys : ys = [] := List.length_eq_zero_iff.mp (by omega)
          subst hys
          exact ⟨(x, y), FreeMonoid.ext (by simp [hl, hxs])⟩
    · rintro ⟨⟨x, y⟩, rfl⟩; simp
  rw [h2, sum_image]
  intro p₁ _ p₂ _ h
  have hl := congrArg FreeMonoid.toList h
  simp only [List.cons.injEq] at hl
  exact Prod.ext hl.1 hl.2.1

private lemma sum_wordsOfLength_three [Fintype ι] {R : Type*} [AddCommMonoid R]
    (g : FreeMonoid ι → R) :
    ∑ u ∈ WordSeries.wordsOfLength (ι := ι) 3, g u =
      ∑ p : ι × ι × ι, g (FreeMonoid.ofList [p.1, p.2.1, p.2.2]) := by
  classical
  have h3 : WordSeries.wordsOfLength (ι := ι) 3 =
      (univ : Finset (ι × ι × ι)).image (fun p => FreeMonoid.ofList [p.1, p.2.1, p.2.2]) := by
    ext u
    simp only [WordSeries.mem_wordsOfLength, mem_image, mem_univ, true_and]
    constructor
    · intro hu
      cases hl : u.toList with
      | nil => simp [hl] at hu
      | cons x xs =>
        cases hxs : xs with
        | nil => simp [hl, hxs] at hu
        | cons y ys =>
          cases hys : ys with
          | nil => simp [hl, hxs, hys] at hu
          | cons z zs =>
            have hlen : zs.length + 3 = 3 := by simpa [hl, hxs, hys] using hu
            have hzs : zs = [] := List.length_eq_zero_iff.mp (by omega)
            subst hzs
            exact ⟨(x, y, z), FreeMonoid.ext (by simp [hl, hxs, hys])⟩
    · rintro ⟨⟨x, y, z⟩, rfl⟩; simp
  rw [h3, sum_image]
  intro p₁ _ p₂ _ h
  have hl := congrArg FreeMonoid.toList h
  simp only [List.cons.injEq] at hl
  exact Prod.ext hl.1 (Prod.ext hl.2.1 hl.2.2.1)

private lemma coeff_mul_ofList_of_const_zero (M T : WordSeries ι K)
    (hM1 : WordSeries.constantCoeff M = 1) (hT0 : WordSeries.constantCoeff T = 0)
    (l : List ι) :
    WordSeries.coeff (FreeMonoid.ofList l) (M * T) =
      WordSeries.coeff (FreeMonoid.ofList l) T +
        ∑ k ∈ range (l.length - 1),
          WordSeries.coeff (FreeMonoid.ofList (l.take (k + 1))) M *
            WordSeries.coeff (FreeMonoid.ofList (l.drop (k + 1))) T := by
  have hM0 : WordSeries.coeff (1 : FreeMonoid ι) M = 1 := by
    simpa [WordSeries.constantCoeff_apply] using hM1
  have hT0' : WordSeries.coeff (1 : FreeMonoid ι) T = 0 := by
    rw [← WordSeries.constantCoeff_apply]; exact hT0
  rw [WordSeries.coeff_mul, FreeMonoid.sum_mulAntidiagonal]
  cases l with
  | nil =>
    simp [hM0, hT0']
  | cons a xs =>
    rw [List.length_cons, Nat.add_sub_cancel, sum_range_succ']
    simp only [List.take_zero, List.drop_zero, FreeMonoid.ofList_nil, hM0, one_mul,
      add_comm (WordSeries.coeff (FreeMonoid.ofList (a :: xs)) T)]
    congr 1
    rw [sum_range_succ]
    have hlast : WordSeries.coeff (FreeMonoid.ofList ((a :: xs).take (xs.length + 1))) M *
        WordSeries.coeff (FreeMonoid.ofList ((a :: xs).drop (xs.length + 1))) T = 0 := by
      rw [List.drop_eq_nil_of_le (by simp), FreeMonoid.ofList_nil, hT0', mul_zero]
    rw [hlast, add_zero]

private lemma coeff_mul_X_mul_one [DecidableEq ι] (M : WordSeries ι K)
    (hM1 : WordSeries.constantCoeff M = 1) (i j₂ : ι) :
    WordSeries.coeff (FreeMonoid.ofList [j₂]) (M * (WordSeries.X i * M)) =
      if i = j₂ then 1 else 0 := by
  have hM0 : WordSeries.coeff (1 : FreeMonoid ι) M = 1 := by
    simpa [WordSeries.constantCoeff_apply] using hM1
  rw [coeff_mul_ofList_of_const_zero M (WordSeries.X i * M) hM1 (by simp)]
  simp only [List.length_singleton, Nat.sub_self, range_zero, sum_empty, add_zero]
  change WordSeries.coeff (FreeMonoid.of j₂ * 1) (WordSeries.X i * M) = _
  rw [coeff_of_mul_X_mul, hM0]

private lemma coeff_mul_X_mul_two [DecidableEq ι] (M : WordSeries ι K)
    (hM1 : WordSeries.constantCoeff M = 1) (i j₂ j₃ : ι) :
    WordSeries.coeff (FreeMonoid.ofList [j₂, j₃]) (M * (WordSeries.X i * M)) =
      (if i = j₂ then WordSeries.coeff (FreeMonoid.ofList [j₃]) M else 0) +
        (if i = j₃ then WordSeries.coeff (FreeMonoid.ofList [j₂]) M else 0) := by
  have hM0 : WordSeries.coeff (1 : FreeMonoid ι) M = 1 := by
    simpa [WordSeries.constantCoeff_apply] using hM1
  rw [coeff_mul_ofList_of_const_zero M (WordSeries.X i * M) hM1 (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, sum_range_one,
    List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  change WordSeries.coeff (FreeMonoid.of j₂ * FreeMonoid.ofList [j₃]) (WordSeries.X i * M) +
      WordSeries.coeff (FreeMonoid.ofList [j₂]) M *
        WordSeries.coeff (FreeMonoid.of j₃ * 1) (WordSeries.X i * M) = _
  rw [coeff_of_mul_X_mul, coeff_of_mul_X_mul, hM0]
  by_cases h₂ : i = j₂ <;> by_cases h₃ : i = j₃ <;> simp [h₂, h₃, mul_comm]

private lemma coeff_mul_X_mul_two_prod [DecidableEq ι] (M : WordSeries ι K)
    (hM1 : WordSeries.constantCoeff M = 1) (a b j₂ j₃ : ι) :
    WordSeries.coeff (FreeMonoid.ofList [j₂, j₃])
        (M * (WordSeries.X a * (M * (WordSeries.X b * M)))) =
      if a = j₂ ∧ b = j₃ then 1 else 0 := by
  have hXM1 : ∀ y : ι, WordSeries.coeff (FreeMonoid.ofList [y])
      (WordSeries.X a * (M * (WordSeries.X b * M))) = 0 := fun y => by
    change WordSeries.coeff (FreeMonoid.of y * 1) (WordSeries.X a * (M * (WordSeries.X b * M))) = 0
    rw [coeff_of_mul_X_mul]
    split_ifs
    · change WordSeries.coeff (1 : FreeMonoid ι) (M * (WordSeries.X b * M)) = 0
      rw [← WordSeries.constantCoeff_apply]; simp
    · rfl
  rw [coeff_mul_ofList_of_const_zero M _ hM1 (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, sum_range_one,
    List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, hXM1, mul_zero,
    add_zero]
  change WordSeries.coeff (FreeMonoid.of j₂ * FreeMonoid.ofList [j₃])
      (WordSeries.X a * (M * (WordSeries.X b * M))) = _
  rw [coeff_of_mul_X_mul]
  by_cases ha : a = j₂
  · simp only [ha, ↓reduceIte, coeff_mul_X_mul_one M hM1]
    by_cases hb : b = j₃ <;> simp [hb]
  · simp [ha]

private lemma coeff_mul_X_mul_three [DecidableEq ι] (M : WordSeries ι K)
    (hM1 : WordSeries.constantCoeff M = 1) (i j₂ j₃ j₄ : ι) :
    WordSeries.coeff (FreeMonoid.ofList [j₂, j₃, j₄]) (M * (WordSeries.X i * M)) =
      (if i = j₂ then WordSeries.coeff (FreeMonoid.ofList [j₃, j₄]) M else 0) +
      (if i = j₃ then WordSeries.coeff (FreeMonoid.ofList [j₂]) M *
          WordSeries.coeff (FreeMonoid.ofList [j₄]) M else 0) +
      (if i = j₄ then WordSeries.coeff (FreeMonoid.ofList [j₂, j₃]) M else 0) := by
  have hM0 : WordSeries.coeff (1 : FreeMonoid ι) M = 1 := by
    simpa [WordSeries.constantCoeff_apply] using hM1
  rw [coeff_mul_ofList_of_const_zero M (WordSeries.X i * M) hM1 (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, sum_range_succ,
    range_zero, sum_empty, zero_add, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
    List.drop_zero]
  rw [← add_assoc]
  change WordSeries.coeff (FreeMonoid.of j₂ * FreeMonoid.ofList [j₃, j₄])
        (WordSeries.X i * M) +
      WordSeries.coeff (FreeMonoid.ofList [j₂]) M *
        WordSeries.coeff (FreeMonoid.of j₃ * FreeMonoid.ofList [j₄]) (WordSeries.X i * M) +
      WordSeries.coeff (FreeMonoid.ofList [j₂, j₃]) M *
        WordSeries.coeff (FreeMonoid.of j₄ * 1) (WordSeries.X i * M) = _
  rw [coeff_of_mul_X_mul, coeff_of_mul_X_mul, coeff_of_mul_X_mul, hM0]
  by_cases h₂ : i = j₂ <;> by_cases h₃ : i = j₃ <;> by_cases h₄ : i = j₄ <;>
    simp [h₂, h₃, h₄, mul_comm]

private lemma coeff_mul_X_mul_three_prod [DecidableEq ι] (M : WordSeries ι K)
    (hM1 : WordSeries.constantCoeff M = 1) (a b j₂ j₃ j₄ : ι) :
    WordSeries.coeff (FreeMonoid.ofList [j₂, j₃, j₄])
        (M * (WordSeries.X a * (M * (WordSeries.X b * M)))) =
      (if a = j₂ ∧ b = j₃ then WordSeries.coeff (FreeMonoid.ofList [j₄]) M else 0) +
      (if a = j₂ ∧ b = j₄ then WordSeries.coeff (FreeMonoid.ofList [j₃]) M else 0) +
      (if a = j₃ ∧ b = j₄ then WordSeries.coeff (FreeMonoid.ofList [j₂]) M else 0) := by
  have hXM1 : ∀ y : ι, WordSeries.coeff (FreeMonoid.ofList [y])
      (WordSeries.X a * (M * (WordSeries.X b * M))) = 0 := fun y => by
    change WordSeries.coeff (FreeMonoid.of y * 1) (WordSeries.X a * (M * (WordSeries.X b * M))) = 0
    rw [coeff_of_mul_X_mul]
    split_ifs
    · change WordSeries.coeff (1 : FreeMonoid ι) (M * (WordSeries.X b * M)) = 0
      rw [← WordSeries.constantCoeff_apply]; simp
    · rfl
  have hXM2 : ∀ y z : ι, WordSeries.coeff (FreeMonoid.ofList [y, z])
      (WordSeries.X a * (M * (WordSeries.X b * M))) =
      if a = y then
        WordSeries.coeff (FreeMonoid.ofList [z]) (M * (WordSeries.X b * M))
      else 0 := fun y z => by
    change WordSeries.coeff (FreeMonoid.of y * FreeMonoid.ofList [z])
      (WordSeries.X a * (M * (WordSeries.X b * M))) = _
    rw [coeff_of_mul_X_mul]
  rw [coeff_mul_ofList_of_const_zero M _ hM1 (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, sum_range_succ,
    range_zero, sum_empty, zero_add, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
    List.drop_zero, hXM1, hXM2, mul_zero, add_zero, coeff_mul_X_mul_one M hM1]
  change WordSeries.coeff (FreeMonoid.of j₂ * FreeMonoid.ofList [j₃, j₄])
      (WordSeries.X a * (M * (WordSeries.X b * M))) + _ = _
  rw [coeff_of_mul_X_mul]
  by_cases ha2 : a = j₂
  · subst ha2
    simp only [↓reduceIte, coeff_mul_X_mul_two M hM1]
    by_cases ha3 : a = j₃ <;> by_cases hb3 : b = j₃ <;> by_cases hb4 : b = j₄ <;>
      simp [ha3, hb3, hb4]
  · simp only [ha2, ↓reduceIte, zero_add]
    by_cases ha3 : a = j₃ <;> by_cases hb4 : b = j₄ <;>
      simp [ha3, hb4, mul_comm]

private lemma coeff_mul_X_mul_three_triple [DecidableEq ι] (M : WordSeries ι K)
    (hM1 : WordSeries.constantCoeff M = 1) (a b c j₂ j₃ j₄ : ι) :
    WordSeries.coeff (FreeMonoid.ofList [j₂, j₃, j₄])
        (M * (WordSeries.X a * (M * (WordSeries.X b * (M * (WordSeries.X c * M)))))) =
      if a = j₂ ∧ b = j₃ ∧ c = j₄ then 1 else 0 := by
  let tail := WordSeries.X a * (M * (WordSeries.X b * (M * (WordSeries.X c * M))))
  have ht1 : ∀ y : ι, WordSeries.coeff (FreeMonoid.ofList [y]) tail = 0 := fun y => by
    change WordSeries.coeff (FreeMonoid.of y * 1)
      (WordSeries.X a * (M * (WordSeries.X b * (M * (WordSeries.X c * M))))) = 0
    rw [coeff_of_mul_X_mul]
    split_ifs
    · change WordSeries.coeff (1 : FreeMonoid ι)
        (M * (WordSeries.X b * (M * (WordSeries.X c * M)))) = 0
      rw [← WordSeries.constantCoeff_apply]; simp
    · rfl
  have ht2 : ∀ y z : ι, WordSeries.coeff (FreeMonoid.ofList [y, z]) tail = 0 := fun y z => by
    change WordSeries.coeff (FreeMonoid.of y * FreeMonoid.ofList [z])
      (WordSeries.X a * (M * (WordSeries.X b * (M * (WordSeries.X c * M))))) = 0
    rw [coeff_of_mul_X_mul]
    split_ifs
    · rw [coeff_mul_ofList_of_const_zero M _ hM1 (by simp)]
      simp only [List.length_singleton, Nat.sub_self, range_zero, sum_empty, add_zero]
      change WordSeries.coeff (FreeMonoid.of z * 1)
          (WordSeries.X b * (M * (WordSeries.X c * M))) = 0
      rw [coeff_of_mul_X_mul]
      split_ifs
      · change WordSeries.coeff (1 : FreeMonoid ι) (M * (WordSeries.X c * M)) = 0
        rw [← WordSeries.constantCoeff_apply]; simp
      · rfl
    · rfl
  change WordSeries.coeff (FreeMonoid.ofList [j₂, j₃, j₄]) (M * tail) = _
  rw [coeff_mul_ofList_of_const_zero M tail hM1 (by simp [tail])]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, sum_range_succ,
    range_zero, sum_empty, zero_add, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
    List.drop_zero, ht1, ht2, mul_zero, add_zero]
  change WordSeries.coeff (FreeMonoid.of j₂ * FreeMonoid.ofList [j₃, j₄])
      (WordSeries.X a * (M * (WordSeries.X b * (M * (WordSeries.X c * M))))) = _
  rw [coeff_of_mul_X_mul]
  by_cases ha : a = j₂
  · simp only [ha, ↓reduceIte, coeff_mul_X_mul_two_prod M hM1]
    by_cases hbc : b = j₃ ∧ c = j₄ <;> simp [hbc]
  · simp [ha]

/-- Order-`2` moment-cumulant expansion `m^{(2)}_{j₁ j₂} = k^{(1)}_{j₁} m^{(1)}_{j₂} +
k^{(2)}_{j₁ j₂}` and `= k^{(1)}_{j₁} k^{(1)}_{j₂} + k^{(2)}_{j₁ j₂}`. -/
theorem moment_two [Monoid A] [Finite ι] (φ : A → K) (hφ : φ 1 = 1) (a : ι → A) (j₁ j₂ : ι) :
    let m := fun w => WordSeries.coeff (FreeMonoid.ofList w) (jointMomentSeries φ a)
    let k := fun w => WordSeries.coeff (FreeMonoid.ofList w) (jointRSeries φ a)
    m [j₁, j₂] = k [j₁] * m [j₂] + k [j₁, j₂] ∧
      m [j₁, j₂] = k [j₁] * k [j₂] + k [j₁, j₂] := by
  classical
  cases nonempty_fintype ι
  intro m k
  have hM1 : WordSeries.constantCoeff (jointMomentSeries φ a) = 1 := by simp [hφ]
  have hsp := congrArg (WordSeries.coeff (FreeMonoid.ofList [j₁, j₂]))
    (jointMomentSeries_eq_one_add_substRight_jointRSeries φ hφ a)
  have h1 : WordSeries.coeff (FreeMonoid.ofList [j₁, j₂]) (1 : WordSeries ι K) = 0 := by
    rw [WordSeries.coeff_one]
    simp
  rw [WordSeries.coeff_add, h1, zero_add, coeff_substRight_cons] at hsp
  simp only [List.length_singleton, Nat.reduceAdd, sum_range_succ, range_zero, sum_empty,
    zero_add, sum_wordsOfLength_zero, sum_wordsOfLength_one, map_one, mul_one] at hsp
  have h0 : WordSeries.coeff (FreeMonoid.of j₁) (jointRSeries φ a) *
      WordSeries.coeff (FreeMonoid.ofList [j₂]) (jointMomentSeries φ a) = k [j₁] * m [j₂] := by
    rfl
  have hs1 : (∑ i : ι, WordSeries.coeff (FreeMonoid.of j₁ * FreeMonoid.of i) (jointRSeries φ a) *
      WordSeries.coeff (FreeMonoid.ofList [j₂]) (jointMomentSeries φ a *
        FreeMonoid.lift (fun r => WordSeries.X r * jointMomentSeries φ a)
          (FreeMonoid.of i))) = k [j₁, j₂] := by
    simp_rw [FreeMonoid.lift_eval_of, coeff_mul_X_mul_one _ hM1]
    rw [sum_eq_single j₂]
    · simp only [↓reduceIte, mul_one]; rfl
    · intro i _ hij; simp [hij]
    · simp
  rw [h0, hs1] at hsp
  have hm1 : m [j₂] = k [j₂] := by
    simp [m, k]
  exact ⟨hsp, by rw [← hm1]; exact hsp⟩

/-- Order-`3` moment-cumulant expansion in recursive and explicit noncrossing forms. -/
theorem moment_three [Monoid A] [Finite ι] (φ : A → K) (hφ : φ 1 = 1) (a : ι → A)
    (j₁ j₂ j₃ : ι) :
    let m := fun w => WordSeries.coeff (FreeMonoid.ofList w) (jointMomentSeries φ a)
    let k := fun w => WordSeries.coeff (FreeMonoid.ofList w) (jointRSeries φ a)
    m [j₁, j₂, j₃] =
        k [j₁] * m [j₂, j₃] + k [j₁, j₂] * m [j₃] + k [j₁, j₃] * m [j₂] + k [j₁, j₂, j₃] ∧
      m [j₁, j₂, j₃] =
        k [j₁] * k [j₂] * k [j₃] + k [j₁] * k [j₂, j₃] + k [j₁, j₂] * k [j₃] +
          k [j₁, j₃] * k [j₂] + k [j₁, j₂, j₃] := by
  classical
  cases nonempty_fintype ι
  intro m k
  have hM1 : WordSeries.constantCoeff (jointMomentSeries φ a) = 1 := by simp [hφ]
  have hsp := congrArg (WordSeries.coeff (FreeMonoid.ofList [j₁, j₂, j₃]))
    (jointMomentSeries_eq_one_add_substRight_jointRSeries φ hφ a)
  have h1 : WordSeries.coeff (FreeMonoid.ofList [j₁, j₂, j₃]) (1 : WordSeries ι K) = 0 := by
    rw [WordSeries.coeff_one]
    simp
  rw [WordSeries.coeff_add, h1, zero_add, coeff_substRight_cons] at hsp
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, sum_range_succ, range_zero,
    sum_empty, zero_add, sum_wordsOfLength_zero, sum_wordsOfLength_one, sum_wordsOfLength_two,
    map_one, mul_one, FreeMonoid.lift_eval_of] at hsp
  simp_rw [coeff_mul_X_mul_two _ hM1, mul_add] at hsp
  rw [sum_add_distrib] at hsp
  have hs2 : (∑ i : ι, WordSeries.coeff (FreeMonoid.of j₁ * FreeMonoid.of i) (jointRSeries φ a) *
      if i = j₂ then WordSeries.coeff (FreeMonoid.ofList [j₃]) (jointMomentSeries φ a) else 0) =
      k [j₁, j₂] * m [j₃] := by
    rw [sum_eq_single j₂]
    · simp only [↓reduceIte]; rfl
    · intro i _ hij; simp [hij]
    · simp
  have hs3 : (∑ i : ι, WordSeries.coeff (FreeMonoid.of j₁ * FreeMonoid.of i) (jointRSeries φ a) *
      if i = j₃ then WordSeries.coeff (FreeMonoid.ofList [j₂]) (jointMomentSeries φ a) else 0) =
      k [j₁, j₃] * m [j₂] := by
    rw [sum_eq_single j₃]
    · simp only [↓reduceIte]; rfl
    · intro i _ hij; simp [hij]
    · simp
  have hs_pair : (∑ p : ι × ι,
      WordSeries.coeff (FreeMonoid.of j₁ * FreeMonoid.ofList [p.1, p.2]) (jointRSeries φ a) *
        WordSeries.coeff (FreeMonoid.ofList [j₂, j₃])
          (jointMomentSeries φ a * FreeMonoid.lift
            (fun r => WordSeries.X r * jointMomentSeries φ a)
            (FreeMonoid.ofList [p.1, p.2]))) = k [j₁, j₂, j₃] := by
    have hterm : ∀ p : ι × ι,
        WordSeries.coeff (FreeMonoid.ofList [j₂, j₃])
          (jointMomentSeries φ a * FreeMonoid.lift
            (fun r => WordSeries.X r * jointMomentSeries φ a)
            (FreeMonoid.ofList [p.1, p.2])) =
          if p = (j₂, j₃) then 1 else 0 := fun p => by
      change WordSeries.coeff (FreeMonoid.ofList [j₂, j₃])
        (jointMomentSeries φ a * (WordSeries.X p.1 * jointMomentSeries φ a *
          (WordSeries.X p.2 * jointMomentSeries φ a))) = _
      rw [mul_assoc (WordSeries.X p.1), coeff_mul_X_mul_two_prod _ hM1]
      simp [Prod.ext_iff]
    simp_rw [hterm]
    rw [sum_eq_single (j₂, j₃)]
    · simp only [↓reduceIte, mul_one]; rfl
    · intro p _ hp; simp [hp]
    · simp
  rw [hs2, hs3, hs_pair] at hsp
  have h1j : WordSeries.coeff (FreeMonoid.of j₁) (jointRSeries φ a) = k [j₁] := rfl
  have hm23 : WordSeries.coeff (FreeMonoid.ofList [j₂, j₃]) (jointMomentSeries φ a) = m [j₂, j₃] :=
    rfl
  have hrec : m [j₁, j₂, j₃] =
      k [j₁] * m [j₂, j₃] + k [j₁, j₂] * m [j₃] + k [j₁, j₃] * m [j₂] + k [j₁, j₂, j₃] := by
    rw [h1j, hm23] at hsp
    dsimp only [m]
    rw [hsp]
    ring
  have hm1_2 : m [j₂] = k [j₂] := by
    simp [m, k]
  have hm1_3 : m [j₃] = k [j₃] := by
    simp [m, k]
  have hm2 : m [j₂, j₃] = k [j₂] * k [j₃] + k [j₂, j₃] := (moment_two φ hφ a j₂ j₃).2
  refine ⟨hrec, ?_⟩
  rw [hrec, hm2, hm1_2, hm1_3]
  ring

/-- Order-`4` recursive moment-cumulant expansion from Speicher's equation. -/
theorem moment_four [Monoid A] [Finite ι] (φ : A → K) (hφ : φ 1 = 1) (a : ι → A)
    (j₁ j₂ j₃ j₄ : ι) :
    let m := fun w => WordSeries.coeff (FreeMonoid.ofList w) (jointMomentSeries φ a)
    let k := fun w => WordSeries.coeff (FreeMonoid.ofList w) (jointRSeries φ a)
    m [j₁, j₂, j₃, j₄] =
      k [j₁] * m [j₂, j₃, j₄] + k [j₁, j₂] * m [j₃, j₄] +
        k [j₁, j₃] * m [j₂] * m [j₄] + k [j₁, j₄] * m [j₂, j₃] +
        k [j₁, j₂, j₃] * m [j₄] + k [j₁, j₂, j₄] * m [j₃] +
        k [j₁, j₃, j₄] * m [j₂] + k [j₁, j₂, j₃, j₄] := by
  classical
  cases nonempty_fintype ι
  intro m k
  have hM1 : WordSeries.constantCoeff (jointMomentSeries φ a) = 1 := by simp [hφ]
  have hsp := congrArg (WordSeries.coeff (FreeMonoid.ofList [j₁, j₂, j₃, j₄]))
    (jointMomentSeries_eq_one_add_substRight_jointRSeries φ hφ a)
  have h1 : WordSeries.coeff (FreeMonoid.ofList [j₁, j₂, j₃, j₄]) (1 : WordSeries ι K) = 0 := by
    rw [WordSeries.coeff_one]
    simp
  rw [WordSeries.coeff_add, h1, zero_add, coeff_substRight_cons] at hsp
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, sum_range_succ, range_zero,
    sum_empty, zero_add, sum_wordsOfLength_zero, sum_wordsOfLength_one, sum_wordsOfLength_two,
    sum_wordsOfLength_three, map_one, mul_one, FreeMonoid.lift_eval_of] at hsp
  simp_rw [coeff_mul_X_mul_three _ hM1, mul_add] at hsp
  rw [sum_add_distrib, sum_add_distrib] at hsp
  have hL2 : ∀ r : ι, WordSeries.coeff (FreeMonoid.of j₁ * FreeMonoid.of r) (jointRSeries φ a) =
      k [j₁, r] := fun r => rfl
  have s1a : (∑ i : ι, WordSeries.coeff (FreeMonoid.of j₁ * FreeMonoid.of i) (jointRSeries φ a) *
      if i = j₂ then WordSeries.coeff (FreeMonoid.ofList [j₃, j₄]) (jointMomentSeries φ a)
      else 0) = k [j₁, j₂] * m [j₃, j₄] := by
    rw [sum_eq_single j₂]
    · simp only [↓reduceIte, hL2]; rfl
    · intro i _ hij; simp [hij]
    · simp
  have s1b : (∑ i : ι, WordSeries.coeff (FreeMonoid.of j₁ * FreeMonoid.of i) (jointRSeries φ a) *
      if i = j₃ then WordSeries.coeff (FreeMonoid.ofList [j₂]) (jointMomentSeries φ a) *
          WordSeries.coeff (FreeMonoid.ofList [j₄]) (jointMomentSeries φ a) else 0) =
      k [j₁, j₃] * (m [j₂] * m [j₄]) := by
    rw [sum_eq_single j₃]
    · simp only [↓reduceIte, hL2]; rfl
    · intro i _ hij; simp [hij]
    · simp
  have s1c : (∑ i : ι, WordSeries.coeff (FreeMonoid.of j₁ * FreeMonoid.of i) (jointRSeries φ a) *
      if i = j₄ then WordSeries.coeff (FreeMonoid.ofList [j₂, j₃]) (jointMomentSeries φ a)
      else 0) = k [j₁, j₄] * m [j₂, j₃] := by
    rw [sum_eq_single j₄]
    · simp only [↓reduceIte, hL2]; rfl
    · intro i _ hij; simp [hij]
    · simp
  have h2_simp : ∀ p : ι × ι,
      WordSeries.coeff (FreeMonoid.ofList [j₂, j₃, j₄])
        (jointMomentSeries φ a * FreeMonoid.lift
          (fun r => WordSeries.X r * jointMomentSeries φ a)
          (FreeMonoid.ofList [p.1, p.2])) =
      (if p = (j₂, j₃) then m [j₄] else 0) + (if p = (j₂, j₄) then m [j₃] else 0) +
        (if p = (j₃, j₄) then m [j₂] else 0) := fun p => by
    change WordSeries.coeff (FreeMonoid.ofList [j₂, j₃, j₄])
      (jointMomentSeries φ a * (WordSeries.X p.1 * jointMomentSeries φ a *
        (WordSeries.X p.2 * jointMomentSeries φ a))) = _
    rw [mul_assoc (WordSeries.X p.1), coeff_mul_X_mul_three_prod _ hM1]
    simp only [Prod.ext_iff]
    rfl
  simp_rw [h2_simp, mul_add] at hsp
  rw [sum_add_distrib, sum_add_distrib] at hsp
  have hL3 : ∀ u v : ι,
      WordSeries.coeff (FreeMonoid.of j₁ * FreeMonoid.ofList [u, v]) (jointRSeries φ a) =
        k [j₁, u, v] := fun u v => rfl
  have s2a : (∑ p : ι × ι,
      WordSeries.coeff (FreeMonoid.of j₁ * FreeMonoid.ofList [p.1, p.2]) (jointRSeries φ a) *
        if p = (j₂, j₃) then m [j₄] else 0) = k [j₁, j₂, j₃] * m [j₄] := by
    rw [sum_eq_single (j₂, j₃)]
    · simp only [↓reduceIte, hL3]
    · intro p _ hp; simp [hp]
    · simp
  have s2b : (∑ p : ι × ι,
      WordSeries.coeff (FreeMonoid.of j₁ * FreeMonoid.ofList [p.1, p.2]) (jointRSeries φ a) *
        if p = (j₂, j₄) then m [j₃] else 0) = k [j₁, j₂, j₄] * m [j₃] := by
    rw [sum_eq_single (j₂, j₄)]
    · simp only [↓reduceIte, hL3]
    · intro p _ hp; simp [hp]
    · simp
  have s2c : (∑ p : ι × ι,
      WordSeries.coeff (FreeMonoid.of j₁ * FreeMonoid.ofList [p.1, p.2]) (jointRSeries φ a) *
        if p = (j₃, j₄) then m [j₂] else 0) = k [j₁, j₃, j₄] * m [j₂] := by
    rw [sum_eq_single (j₃, j₄)]
    · simp only [↓reduceIte, hL3]
    · intro p _ hp; simp [hp]
    · simp
  have s3 : (∑ p : ι × ι × ι,
      WordSeries.coeff (FreeMonoid.of j₁ * FreeMonoid.ofList [p.1, p.2.1, p.2.2])
          (jointRSeries φ a) *
        WordSeries.coeff (FreeMonoid.ofList [j₂, j₃, j₄])
          (jointMomentSeries φ a * FreeMonoid.lift
            (fun r => WordSeries.X r * jointMomentSeries φ a)
            (FreeMonoid.ofList [p.1, p.2.1, p.2.2]))) = k [j₁, j₂, j₃, j₄] := by
    have h3_simp : ∀ p : ι × ι × ι,
        WordSeries.coeff (FreeMonoid.ofList [j₂, j₃, j₄])
          (jointMomentSeries φ a * FreeMonoid.lift
            (fun r => WordSeries.X r * jointMomentSeries φ a)
            (FreeMonoid.ofList [p.1, p.2.1, p.2.2])) =
        if p = (j₂, j₃, j₄) then 1 else 0 := fun p => by
      change WordSeries.coeff (FreeMonoid.ofList [j₂, j₃, j₄])
        (jointMomentSeries φ a * ((WordSeries.X p.1 * jointMomentSeries φ a *
          (WordSeries.X p.2.1 * jointMomentSeries φ a)) *
            (WordSeries.X p.2.2 * jointMomentSeries φ a))) = _
      simp only [mul_assoc]
      rw [coeff_mul_X_mul_three_triple _ hM1]
      simp [Prod.ext_iff]
    simp_rw [h3_simp]
    rw [sum_eq_single (j₂, j₃, j₄)]
    · simp only [↓reduceIte, mul_one]; rfl
    · intro p _ hp; simp [hp]
    · simp
  rw [s1a, s1b, s1c, s2a, s2b, s2c, s3] at hsp
  have h1j : WordSeries.coeff (FreeMonoid.of j₁) (jointRSeries φ a) = k [j₁] := rfl
  have hm234 : WordSeries.coeff (FreeMonoid.ofList [j₂, j₃, j₄]) (jointMomentSeries φ a) =
      m [j₂, j₃, j₄] := rfl
  rw [h1j, hm234] at hsp
  dsimp only [m]
  rw [hsp]
  ring

end LowDegreeMoments

end Papers.arxiv_2305_08871
