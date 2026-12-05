module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibai Aedo, Uwe Grimm, Ian Short, "Forward
   limit sets of semigroups of substitutions", arXiv:2305.00078 (v1),
   https://arxiv.org/abs/2305.00078. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00078.SAdicAndFixedPoints

/-!
# Non-Injective Finite and Countably Infinite Forward Limit Set Examples

Concrete examples from Section 1 of Ibai Aedo, Uwe Grimm, and Ian Short, *Forward limit sets of
semigroups of substitutions* (`arXiv:2305.00078v1`):

- a non-injective two-generator substitution semigroup on two letters with two-element forward
  limit set;
- a three-letter two-generator substitution semigroup with countably infinite forward limit set
  (Figure `figD`).
-/

public section

namespace Papers.arxiv_2305_00078

open Filter Function Set Topology

private lemma pow_succ_mem {A : Type*} {S : Subsemigroup (Substitution A)} {f : Substitution A}
    (hf : f ∈ S) (n : ℕ) : f ^ (n + 1) ∈ S := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [pow_succ]; exact mul_mem ih hf

private lemma exists_strictMono_mem_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, φ k ∈ S := by
  classical
  let φ : ℕ → ℕ := Nat.rec hS.nonempty.some fun _ prev ↦
    (hS.sdiff (Set.finite_Iic prev)).nonempty.some
  refine ⟨φ, strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_not_ge ((hS.sdiff (Set.finite_Iic (φ n))).nonempty.some_mem).2, fun k ↦ ?_⟩
  cases k with
  | zero => exact hS.nonempty.some_mem
  | succ n => exact ((hS.sdiff (Set.finite_Iic (φ n))).nonempty.some_mem).1

private lemma infForwardLimitSetOf_subset_infForwardLimitSet {A : Type*}
    (S : Subsemigroup (Substitution A)) (B : Set A) :
    infForwardLimitSetOf S B ⊆ infForwardLimitSet S := by
  rw [infForwardLimitSet_def, forwardLimitSet_def, ← infForwardLimitSetOf_def]
  intro x hx
  rw [mem_infForwardLimitSetOf_iff_mem_closure] at hx ⊢
  refine closure_mono (fun v hv ↦ ?_) hx
  rcases mem_letterOrbit.mp hv with ⟨s, hs, a, _, rfl⟩
  exact mem_letterOrbit.mpr ⟨s, hs, a, mem_univ a, rfl⟩

/-! ### 1. Non-Injective Two-Generator Example with Two-Element Limit Set -/

section NonInjectiveTwoElementExample

/-- Constant substitution `f` on `Bool` mapping every letter to `[false, false]`. -/
@[expose] def nonInjExF : Substitution Bool :=
  Substitution.ofLetterMap fun _ ↦ .of false * .of false
theorem nonInjExF_def :
    nonInjExF = Substitution.ofLetterMap fun _ ↦ .of false * .of false := rfl
@[simp, grind =] theorem nonInjExF_apply_of_false :
    nonInjExF (.of false) = .of false * .of false := rfl
@[simp, grind =] theorem nonInjExF_apply_of_true :
    nonInjExF (.of true) = .of false * .of false := rfl

/-- Constant substitution `g` on `Bool` mapping every letter to `[false, true]`. -/
@[expose] def nonInjExG : Substitution Bool :=
  Substitution.ofLetterMap fun _ ↦ .of false * .of true
theorem nonInjExG_def :
    nonInjExG = Substitution.ofLetterMap fun _ ↦ .of false * .of true := rfl
@[simp, grind =] theorem nonInjExG_apply_of_false :
    nonInjExG (.of false) = .of false * .of true := rfl
@[simp, grind =] theorem nonInjExG_apply_of_true :
    nonInjExG (.of true) = .of false * .of true := rfl

private lemma wordToList_nonInjExF_apply (w : FreeSemigroup Bool) :
    wordToList (nonInjExF w) = List.replicate (2 * w.length) false := by
  refine FreeSemigroup.recOnMul w (fun a ↦ by cases a <;> rfl) fun a w' _ ih ↦ ?_
  rw [map_mul, FreeSemigroup.length_mul, FreeSemigroup.length_of, Nat.mul_add, Nat.mul_one]
  simp only [Combinatorics.wordToList_mul, ih, List.replicate_add]
  cases a <;> rfl

private lemma length_nonInjExG_apply (w : FreeSemigroup Bool) :
    (nonInjExG w).length = 2 * w.length := by
  refine FreeSemigroup.recOnMul w (fun a ↦ by cases a <;> rfl) fun a w' _ ih ↦ ?_
  rw [map_mul, FreeSemigroup.length_mul, ih, FreeSemigroup.length_mul, FreeSemigroup.length_of,
    Nat.mul_add, Nat.mul_one]
  cases a <;> rfl

private lemma coord_nonInjExG_apply (w : FreeSemigroup Bool) {k : ℕ} (hk : k < 2 * w.length) :
    (wordToList (nonInjExG w))[k]? = some (decide (Odd k)) := by
  have haux : ∀ k : ℕ, k < 2 * w.length →
      (wordToList (nonInjExG w))[k]? = some (decide (Odd k)) := by
    refine FreeSemigroup.recOnMul w (fun a k hk ↦ ?_) (fun a w' _ ih k hk ↦ ?_)
    · have hk2 : k < 2 := by simpa using hk
      cases a <;> interval_cases k <;> rfl
    · have ha : wordToList (nonInjExG (.of a)) = [false, true] := by cases a <;> rfl
      rw [map_mul]
      simp only [Combinatorics.wordToList_mul, ha]
      rcases k with _ | _ | j
      · rfl
      · rfl
      · have hj : j < 2 * w'.length := by
          rw [FreeSemigroup.length_mul, FreeSemigroup.length_of] at hk; omega
        simpa [Nat.odd_add] using ih j hj
  exact haux k hk

private lemma mem_closure_nonInjEx_left_factor {s : Substitution Bool}
    (hs : s ∈ Subsemigroup.closure ({nonInjExF, nonInjExG} : Set (Substitution Bool))) :
    (∃ t : Substitution Bool, s = nonInjExF ∨ s = nonInjExF * t) ∨
      (∃ t : Substitution Bool, s = nonInjExG ∨ s = nonInjExG * t) := by
  refine Subsemigroup.closure_induction (fun f hf ↦ ?_) (fun s₁ s₂ _ _ ih₁ _ ↦ ?_) hs
  · rcases hf with rfl | rfl
    · exact Or.inl ⟨1, Or.inl rfl⟩
    · exact Or.inr ⟨1, Or.inl rfl⟩
  · rcases ih₁ with ⟨t, rfl | rfl⟩ | ⟨t, rfl | rfl⟩
    · exact Or.inl ⟨s₂, Or.inr rfl⟩
    · exact Or.inl ⟨t * s₂, Or.inr (mul_assoc _ _ _)⟩
    · exact Or.inr ⟨s₂, Or.inr rfl⟩
    · exact Or.inr ⟨t * s₂, Or.inr (mul_assoc _ _ _)⟩

/-- The forward limit set of the non-injective substitution semigroup generated by
`{nonInjExF, nonInjExG}` consists of precisely the two fixed points `false, false, false, ...` and
`false, true, false, true, ...` of `nonInjExF` and `nonInjExG`. -/
theorem forwardLimitSet_closure_nonInjEx_eq :
    forwardLimitSet (Subsemigroup.closure {nonInjExF, nonInjExG}) =
      {.infinite (fun _ ↦ false), .infinite (fun n ↦ decide (Odd n))} := by
  let S := Subsemigroup.closure ({nonInjExF, nonInjExG} : Set (Substitution Bool))
  let xF : ℕ → Bool := fun _ ↦ false
  let xG : ℕ → Bool := fun n ↦ decide (Odd n)
  apply Subset.antisymm
  · intro u hu
    rcases forwardLimitSetOf_subset_range_infinite S univ
      (by rwa [← forwardLimitSet_def]) with ⟨x, rfl⟩
    obtain ⟨a, -, seq, hseq_mem, hlim⟩ :=
      mem_infForwardLimitSetOf_iff_exists_tendsto.mp (infinite_mem_forwardLimitSet.mp hu)
    have hcoord := WordExt.tendsto_iff_forall_coord.mp hlim
    have hlen := WordExt.tendsto_length_atTop_of_tendsto_infinite
      (by simpa only [Substitution.actExt_ofLetter] using hlim)
    have hcases : ∀ n, (∃ w : FreeSemigroup Bool, seq n (.of a) = nonInjExF w) ∨
        (∃ w : FreeSemigroup Bool, seq n (.of a) = nonInjExG w) := fun n ↦ by
      rcases mem_closure_nonInjEx_left_factor (hseq_mem n) with ⟨t, h | h⟩ | ⟨t, h | h⟩
      · exact Or.inl ⟨.of a, by rw [h]⟩
      · exact Or.inl ⟨t (.of a), by rw [h, Combinatorics.Substitution.mul_apply]⟩
      · exact Or.inr ⟨.of a, by rw [h]⟩
      · exact Or.inr ⟨t (.of a), by rw [h, Combinatorics.Substitution.mul_apply]⟩
    by_cases hinfF : ∀ M : ℕ, ∃ n ≥ M, ∃ w : FreeSemigroup Bool, seq n (.of a) = nonInjExF w
    · left; congr 1; ext k
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hcoord k)
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hlen.eventually_ge_atTop (k + 1))
      obtain ⟨n, hn, w, hw⟩ := hinfF (max N₁ N₂)
      have hc := hN₁ n ((le_max_left _ _).trans hn)
      have hl := hN₂ n ((le_max_right _ _).trans hn)
      simp only [Substitution.actExt_ofLetter, Combinatorics.WordExt.coord_finite, hw,
        wordToList_nonInjExF_apply, Combinatorics.WordExt.coord_infinite] at hc
      have hk_lt : k < 2 * w.length := by
        have hlen_w : (seq n (.of a)).length = 2 * w.length := by
          simp only [← Combinatorics.length_wordToList, hw, wordToList_nonInjExF_apply,
            List.length_replicate]
        omega
      rw [List.getElem?_eq_getElem (by simpa using hk_lt), List.getElem_replicate] at hc
      exact (Option.some.inj hc).symm
    · push Not at hinfF
      rcases hinfF with ⟨M₀, hM₀⟩
      right; simp only [mem_singleton_iff]; congr 1; ext k
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hcoord k)
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hlen.eventually_ge_atTop (k + 1))
      let n := max M₀ (max N₁ N₂)
      have hw : ∃ w : FreeSemigroup Bool, seq n (.of a) = nonInjExG w := by
        rcases hcases n with ⟨w, hw⟩ | hG
        · exact (hM₀ n (le_max_left _ _) w hw).elim
        · exact hG
      rcases hw with ⟨w, hw⟩
      have hc := hN₁ n ((le_max_left _ _).trans (le_max_right _ _))
      have hl := hN₂ n ((le_max_right _ _).trans (le_max_right _ _))
      have hk_lt : k < 2 * w.length := by
        have hlen_w : (seq n (.of a)).length = 2 * w.length := by
          rw [hw, length_nonInjExG_apply]
        omega
      simp only [Substitution.actExt_ofLetter, Combinatorics.WordExt.coord_finite, hw,
        coord_nonInjExG_apply w hk_lt, Combinatorics.WordExt.coord_infinite] at hc
      exact (Option.some.inj hc).symm
  · intro u hu
    simp only [mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · rw [infinite_mem_forwardLimitSet]
      apply infForwardLimitSetOf_subset_infForwardLimitSet S {false}
      refine mem_infForwardLimitSetOf_singleton_iff_exists_tendsto.mpr
        ⟨fun n ↦ nonInjExF ^ (n + 1),
          pow_succ_mem (Subsemigroup.subset_closure (Or.inl rfl)), ?_⟩
      rw [WordExt.tendsto_iff_forall_coord]; intro k
      filter_upwards [eventually_ge_atTop k] with n hn
      have hw : nonInjExF ^ (n + 1) = nonInjExF * nonInjExF ^ n := pow_succ' _ _
      have hlen_ge : k < 2 * ((nonInjExF ^ n) (.of false)).length := by
        have h1 := (nonInjExF ^ n).one_le_length_apply (.of false)
        have h2 : n ≤ ((nonInjExF ^ n) (.of false)).length := by
          clear hn hw h1
          induction n with
          | zero => simp
          | succ m ih =>
            rw [pow_succ', Combinatorics.Substitution.mul_apply]
            have hstep : ((nonInjExF ^ m) (.of false)).length + 1 ≤
                (nonInjExF ((nonInjExF ^ m) (.of false))).length := by
              have hlen_f : (nonInjExF ((nonInjExF ^ m) (.of false))).length =
                  2 * ((nonInjExF ^ m) (.of false)).length := by
                rw [← Combinatorics.length_wordToList]
                change (wordToList (nonInjExF ((nonInjExF ^ m) (.of false)))).length =
                  2 * ((nonInjExF ^ m) (.of false)).length
                rw [wordToList_nonInjExF_apply, List.length_replicate]
              have := (nonInjExF ^ m).one_le_length_apply (.of false); omega
            omega
        omega
      simp only [Substitution.actExt_ofLetter, Combinatorics.WordExt.coord_finite, hw,
        Combinatorics.Substitution.mul_apply, wordToList_nonInjExF_apply,
        Combinatorics.WordExt.coord_infinite]
      rw [List.getElem?_eq_getElem (by simpa using hlen_ge), List.getElem_replicate]
    · rw [infinite_mem_forwardLimitSet]
      apply infForwardLimitSetOf_subset_infForwardLimitSet S {false}
      refine mem_infForwardLimitSetOf_singleton_iff_exists_tendsto.mpr
        ⟨fun n ↦ nonInjExG ^ (n + 1),
          pow_succ_mem (Subsemigroup.subset_closure (Or.inr rfl)), ?_⟩
      rw [WordExt.tendsto_iff_forall_coord]; intro k
      filter_upwards [eventually_ge_atTop k] with n hn
      have hw : nonInjExG ^ (n + 1) = nonInjExG * nonInjExG ^ n := pow_succ' _ _
      have hlen_ge : k < 2 * ((nonInjExG ^ n) (.of false)).length := by
        have h1 := (nonInjExG ^ n).one_le_length_apply (.of false)
        have h2 : n ≤ ((nonInjExG ^ n) (.of false)).length := by
          clear hn hw h1
          induction n with
          | zero => simp
          | succ m ih =>
            rw [pow_succ', Combinatorics.Substitution.mul_apply, length_nonInjExG_apply]
            have hm1 := (nonInjExG ^ m).one_le_length_apply (.of false)
            omega
        omega
      simp only [Substitution.actExt_ofLetter, Combinatorics.WordExt.coord_finite, hw,
        Combinatorics.Substitution.mul_apply, coord_nonInjExG_apply _ hlen_ge,
        Combinatorics.WordExt.coord_infinite]

end NonInjectiveTwoElementExample

/-! ### 2. Three-Letter Example with Countably Infinite Forward Limit Set -/

section CountableInfiniteExample

/-- First generator `f` on `Fin 3` (`0 ↦ [0, 2]`, `1 ↦ [2, 1]`, `2 ↦ [2, 1, 0]`). -/
@[expose] def figDF : Substitution (Fin 3) :=
  Substitution.ofLetterMap fun i ↦ match i with
    | 0 => .of 0 * .of 2
    | 1 => .of 2 * .of 1
    | 2 => .of 2 * (.of 1 * .of 0)
theorem figDF_def :
    figDF = Substitution.ofLetterMap fun i ↦ match i with
      | 0 => .of 0 * .of 2
      | 1 => .of 2 * .of 1
      | 2 => .of 2 * (.of 1 * .of 0) := rfl
@[simp, grind =] theorem figDF_apply_of_zero : figDF (.of 0) = .of 0 * .of 2 := rfl
@[simp, grind =] theorem figDF_apply_of_one : figDF (.of 1) = .of 2 * .of 1 := rfl
@[simp, grind =] theorem figDF_apply_of_two : figDF (.of 2) = .of 2 * (.of 1 * .of 0) := rfl

/-- Second generator `g` on `Fin 3` (`0 ↦ [1, 0, 2]`, `1 ↦ [2]`, `2 ↦ [2, 1, 0]`). -/
@[expose] def figDG : Substitution (Fin 3) :=
  Substitution.ofLetterMap fun i ↦ match i with
    | 0 => .of 1 * (.of 0 * .of 2)
    | 1 => .of 2
    | 2 => .of 2 * (.of 1 * .of 0)
theorem figDG_def :
    figDG = Substitution.ofLetterMap fun i ↦ match i with
      | 0 => .of 1 * (.of 0 * .of 2)
      | 1 => .of 2
      | 2 => .of 2 * (.of 1 * .of 0) := rfl
@[simp, grind =] theorem figDG_apply_of_zero :
    figDG (.of 0) = .of 1 * (.of 0 * .of 2) := rfl
@[simp, grind =] theorem figDG_apply_of_one : figDG (.of 1) = .of 2 := rfl
@[simp, grind =] theorem figDG_apply_of_two : figDG (.of 2) = .of 2 * (.of 1 * .of 0) := rfl

/-- Semigroup relation `f * g = g ^ 2` for the generators `{figDF, figDG}`. -/
theorem figDF_mul_figDG : figDF * figDG = figDG ^ 2 := by
  apply Substitution.hom_ext; intro i
  apply Combinatorics.wordToList_injective
  fin_cases i <;> decide

/-- First-letter graph edges for `{figDF, figDG}` on `Fin 3` (`0 = a`, `1 = b`, `2 = c`). -/
theorem firstLetter_figD :
    figDF.firstLetter 0 = 0 ∧ figDG.firstLetter 0 = 1 ∧
    figDF.firstLetter 1 = 2 ∧ figDG.firstLetter 1 = 2 ∧
    figDF.firstLetter 2 = 2 ∧ figDG.firstLetter 2 = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma figDF_mul_figDG_pow_succ (m : ℕ) :
    figDF * figDG ^ (m + 1) = figDG ^ (m + 2) := by
  induction m with
  | zero => simpa [sq] using figDF_mul_figDG
  | succ m ih => rw [pow_succ, ← mul_assoc, ih, ← pow_succ]

private lemma figDF_pow_mul_figDG_pow_succ (n m : ℕ) :
    figDF ^ n * figDG ^ (m + 1) = figDG ^ (m + n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, figDF_mul_figDG_pow_succ,
      show m + n + 2 = m + (n + 1) + 1 by omega]

private lemma exists_figDG_pow_mul_figDF_pow_of_mem_closure {s : Substitution (Fin 3)}
    (hs : s ∈ Subsemigroup.closure ({figDF, figDG} : Set (Substitution (Fin 3)))) :
    ∃ m n : ℕ, 0 < m + n ∧ s = figDG ^ m * figDF ^ n := by
  refine Subsemigroup.closure_induction (fun f hf ↦ ?_) (fun s₁ s₂ _ _ ih₁ ih₂ ↦ ?_) hs
  · rcases hf with rfl | rfl
    · exact ⟨0, 1, by omega, by simp⟩
    · exact ⟨1, 0, by omega, by simp⟩
  · rcases ih₁ with ⟨m₁, n₁, hpos₁, rfl⟩
    rcases ih₂ with ⟨m₂, n₂, hpos₂, rfl⟩
    rcases m₂ with _ | k
    · refine ⟨m₁, n₁ + n₂, by omega, ?_⟩
      simp [pow_add, mul_assoc]
    · refine ⟨m₁ + k + n₁ + 1, n₂, by omega, ?_⟩
      calc figDG ^ m₁ * figDF ^ n₁ * (figDG ^ (k + 1) * figDF ^ n₂)
          = figDG ^ m₁ * (figDF ^ n₁ * figDG ^ (k + 1)) * figDF ^ n₂ := by simp only [mul_assoc]
        _ = figDG ^ m₁ * figDG ^ (k + n₁ + 1) * figDF ^ n₂ := by
              rw [figDF_pow_mul_figDG_pow_succ]
        _ = figDG ^ (m₁ + k + n₁ + 1) * figDF ^ n₂ := by
              rw [← pow_add, show m₁ + (k + n₁ + 1) = m₁ + k + n₁ + 1 by omega]

private lemma figDF_mul_figDG_pow_of_two (m : ℕ) :
    (figDF * figDG ^ m) (.of 2) = (figDG ^ (m + 1)) (.of 2) := by
  cases m with
  | zero => simp
  | succ m => rw [figDF_mul_figDG_pow_succ]

private lemma figDG_pow_apply_of_two (m : ℕ) :
    (figDG ^ m) (.of 2) = (figDF ^ m) (.of 2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← figDF_mul_figDG_pow_of_two, Combinatorics.Substitution.mul_apply, ih,
      ← Combinatorics.Substitution.mul_apply, ← pow_succ']

private lemma figDG_pow_mul_figDF_pow_of_two (m n : ℕ) :
    (figDG ^ m * figDF ^ n) (.of 2) = (figDF ^ (m + n)) (.of 2) := by
  rw [Combinatorics.Substitution.mul_apply, ← figDG_pow_apply_of_two n,
    ← Combinatorics.Substitution.mul_apply, ← pow_add, figDG_pow_apply_of_two]

private lemma figDF_pow_succ_apply_of_one (n : ℕ) :
    ∃ r : FreeSemigroup (Fin 3), (figDF ^ (n + 1)) (.of 1) = (figDF ^ n) (.of 2) * r := by
  induction n with
  | zero => exact ⟨.of 1, by simp⟩
  | succ n ih =>
    rcases ih with ⟨r, hr⟩
    refine ⟨figDF r, ?_⟩
    rw [pow_succ', Combinatorics.Substitution.mul_apply, hr, map_mul,
      ← Combinatorics.Substitution.mul_apply, ← pow_succ']

private lemma figDG_pow_mul_figDF_pow_prefix_of_one {m n : ℕ} (hmn : 2 ≤ m + n) :
    ∃ r : List (Fin 3),
      wordToList ((figDG ^ m * figDF ^ n) (.of 1)) =
        wordToList ((figDF ^ (m + n - 1)) (.of 2)) ++ r := by
  rcases n with _ | n
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    refine ⟨[], ?_⟩
    rw [pow_zero, mul_one, pow_succ, Combinatorics.Substitution.mul_apply, figDG_apply_of_one,
      figDG_pow_apply_of_two]
    simp
  · obtain ⟨r, hr⟩ := figDF_pow_succ_apply_of_one n
    refine ⟨wordToList ((figDG ^ m) r), ?_⟩
    rw [Combinatorics.Substitution.mul_apply, hr, map_mul]
    simp only [Combinatorics.wordToList_mul]
    rw [← Combinatorics.Substitution.mul_apply, figDG_pow_mul_figDF_pow_of_two,
      show m + (n + 1) - 1 = m + n by omega]

private lemma figDG_pow_apply_of_zero_succ2 (k : ℕ) :
    ∃ r : FreeSemigroup (Fin 3), (figDG ^ (k + 2)) (.of 0) = (figDF ^ k) (.of 2) * r := by
  induction k with
  | zero =>
    refine ⟨.of 1 * (.of 0 * (.of 2 * (.of 2 * (.of 1 * .of 0)))), ?_⟩
    apply Combinatorics.wordToList_injective; decide
  | succ k ih =>
    rcases ih with ⟨r, hr⟩
    refine ⟨figDG r, ?_⟩
    rw [pow_succ', Combinatorics.Substitution.mul_apply, hr, map_mul,
      ← figDG_pow_apply_of_two k, ← Combinatorics.Substitution.mul_apply, ← pow_succ',
      figDG_pow_apply_of_two]

private lemma figDG_pow_mul_figDF_pow_prefix_of_zero (k n : ℕ) :
    ∃ r : List (Fin 3),
      wordToList ((figDG ^ (k + 2) * figDF ^ n) (.of 0)) =
        wordToList ((figDF ^ k) (.of 2)) ++ r := by
  induction n with
  | zero =>
    obtain ⟨r, hr⟩ := figDG_pow_apply_of_zero_succ2 k
    exact ⟨wordToList r, by rw [pow_zero, mul_one, hr]; simp only [Combinatorics.wordToList_mul]⟩
  | succ n ih =>
    rcases ih with ⟨r, hr⟩
    refine ⟨r ++ wordToList ((figDG ^ (k + 2) * figDF ^ n) (.of 2)), ?_⟩
    nth_rw 2 [pow_succ]
    rw [← mul_assoc, Combinatorics.Substitution.mul_apply, figDF_apply_of_zero, map_mul]
    simp only [Combinatorics.wordToList_mul, hr, List.append_assoc]

private lemma tendsto_infinite_of_prefix_figDF_pow {x_c : ℕ → Fin 3}
    (hflf : figDF.IsFixedLetterFree) (hxc0 : x_c 0 = 2) (hxc_fix : figDF.actInf x_c = x_c)
    {wSeq : ℕ → FreeSemigroup (Fin 3)} {kSeq : ℕ → ℕ} (hk_top : Tendsto kSeq atTop atTop)
    (hpref : ∀ j, ∃ r : List (Fin 3),
      wordToList (wSeq j) = wordToList ((figDF ^ (kSeq j)) (.of 2)) ++ r) :
    Tendsto (fun j ↦ WordExt.finite (wSeq j)) atTop (𝓝 (.infinite x_c)) := by
  have hpow := (figDF.tendsto_pow_ofLetter_fixedPoint hflf hxc0 hxc_fix).comp hk_top
  have hlen := WordExt.tendsto_length_atTop_of_tendsto_infinite
    (by simpa only [Function.comp_def, Substitution.actExt_ofLetter] using hpow)
  have hcoord := WordExt.tendsto_iff_forall_coord.mp hpow
  rw [WordExt.tendsto_iff_forall_coord]; intro idx
  filter_upwards [hcoord idx, hlen.eventually_ge_atTop (idx + 1)] with j hcj hlenj
  rcases hpref j with ⟨r, hr⟩
  have hlt : idx < (wordToList ((figDF ^ (kSeq j)) (.of 2))).length := by
    rw [Combinatorics.length_wordToList]; omega
  dsimp only [Function.comp_def] at hcj
  simp only [Substitution.actExt_ofLetter, Combinatorics.WordExt.coord_finite] at hcj
  simp only [Combinatorics.WordExt.coord_finite, hr, List.getElem?_append_left hlt]
  exact hcj

private lemma countOne_figDG_apply (w : FreeSemigroup (Fin 3)) :
    (wordToList (figDG w)).count 1 + (wordToList w).count 1 = w.length := by
  refine FreeSemigroup.recOnMul w (fun a ↦ by fin_cases a <;> decide) fun a w' _ ih ↦ ?_
  have ha : (wordToList (figDG (.of a))).count 1 + (wordToList (.of a)).count 1 = 1 := by
    fin_cases a <;> decide
  rw [map_mul, FreeSemigroup.length_mul, FreeSemigroup.length_of]
  simp only [Combinatorics.wordToList_mul, List.count_append]
  change (wordToList (figDG (.of a))).count 1 + (wordToList (figDG w')).count 1 +
    ((wordToList (.of a)).count 1 + (wordToList w').count 1) = 1 + w'.length
  omega

private lemma length_figDG_apply (w : FreeSemigroup (Fin 3)) :
    (figDG w).length + 2 * (wordToList w).count 1 = 3 * w.length := by
  refine FreeSemigroup.recOnMul w (fun a ↦ by fin_cases a <;> decide) fun a w' _ ih ↦ ?_
  have ha : (figDG (.of a)).length + 2 * (wordToList (.of a)).count 1 = 3 := by
    fin_cases a <;> decide
  rw [map_mul, FreeSemigroup.length_mul, FreeSemigroup.length_mul, FreeSemigroup.length_of]
  simp only [Combinatorics.wordToList_mul, List.count_append, Nat.mul_add, Nat.add_add_add_comm, ha,
    ih]

private lemma getLast_wordToList_figDG_apply (w : FreeSemigroup (Fin 3)) :
    (wordToList (figDG w)).getLast (Combinatorics.wordToList_ne_nil _) =
      if (wordToList w).getLast (Combinatorics.wordToList_ne_nil _) = 2 then 0 else 2 := by
  refine FreeSemigroup.recOnMul w (fun a ↦ by fin_cases a <;> decide) fun a w' _ ih ↦ ?_
  have hne₁ := Combinatorics.wordToList_ne_nil (figDG w')
  have hne₂ := Combinatorics.wordToList_ne_nil w'
  have h1 : (wordToList (figDG (.of a * w'))).getLast (Combinatorics.wordToList_ne_nil _) =
      (wordToList (figDG w')).getLast hne₁ := by
    simp only [map_mul, Combinatorics.wordToList_mul, List.getLast_append_of_ne_nil _ hne₁]
  have h2 : (wordToList (.of a * w')).getLast (Combinatorics.wordToList_ne_nil _) =
      (wordToList w').getLast hne₂ := by
    simp only [Combinatorics.wordToList_mul, List.getLast_append_of_ne_nil _ hne₂]
  rw [h1, h2]; exact ih

private lemma figDG_succ2_vs_figDF_succ2 (k : ℕ) :
    ((figDG ^ (k + 2)) (.of 0)).length = ((figDF ^ (k + 2)) (.of 2)).length ∧
    (wordToList ((figDG ^ (k + 2)) (.of 0))).count 1 =
      (wordToList ((figDF ^ (k + 2)) (.of 2))).count 1 ∧
    (wordToList ((figDG ^ (k + 2)) (.of 0))).getLast (Combinatorics.wordToList_ne_nil _) =
      (if Even k then 0 else 2) ∧
    (wordToList ((figDF ^ (k + 2)) (.of 2))).getLast (Combinatorics.wordToList_ne_nil _) =
      (if Even k then 2 else 0) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨hlen, hcnt, hlastG, hlastF⟩
    have hstepG : (figDG ^ (k + 3)) (.of 0) = figDG ((figDG ^ (k + 2)) (.of 0)) := by
      rw [pow_succ', Combinatorics.Substitution.mul_apply]
    have hstepF : (figDF ^ (k + 3)) (.of 2) = figDG ((figDF ^ (k + 2)) (.of 2)) := by
      rw [← figDG_pow_apply_of_two (k + 3), pow_succ', Combinatorics.Substitution.mul_apply,
        figDG_pow_apply_of_two (k + 2)]
    have hcnt' : (wordToList ((figDG ^ (k + 3)) (.of 0))).count 1 =
        (wordToList ((figDF ^ (k + 3)) (.of 2))).count 1 := by
      have hc1 := countOne_figDG_apply ((figDG ^ (k + 2)) (.of 0))
      have hc2 := countOne_figDG_apply ((figDF ^ (k + 2)) (.of 2))
      rw [hstepG, hstepF]; omega
    have hlen' : ((figDG ^ (k + 3)) (.of 0)).length = ((figDF ^ (k + 3)) (.of 2)).length := by
      have hl1 := length_figDG_apply ((figDG ^ (k + 2)) (.of 0))
      have hl2 := length_figDG_apply ((figDF ^ (k + 2)) (.of 2))
      rw [hstepG, hstepF]; omega
    have hlastG' : (wordToList ((figDG ^ (k + 3)) (.of 0))).getLast
        (Combinatorics.wordToList_ne_nil _) = if Even (k + 1) then 0 else 2 := by
      rw [hstepG, getLast_wordToList_figDG_apply, hlastG]
      by_cases hev : Even k <;> simp [hev, Nat.even_add_one]
    have hlastF' : (wordToList ((figDF ^ (k + 3)) (.of 2))).getLast
        (Combinatorics.wordToList_ne_nil _) = if Even (k + 1) then 2 else 0 := by
      rw [hstepF, getLast_wordToList_figDG_apply, hlastF]
      by_cases hev : Even k <;> simp [hev, Nat.even_add_one]
    exact ⟨hlen', hcnt', hlastG', hlastF'⟩

private lemma actInf_pow_of_fixed {A : Type*} {f : Substitution A} {x : ℕ → A}
    (hx : f.actInf x = x) (n : ℕ) : (f ^ n).actInf x = x := by
  induction n with
  | zero => exact Substitution.actInf_one x
  | succ n ih => rw [pow_succ', Substitution.actInf_mul, ih, hx]

private lemma actInf_prefix_coord {A : Type*} (s : Substitution A) {a : A} {x : ℕ → A}
    (hx0 : x 0 = a) {idx : ℕ} (hidx : idx < (s (.of a)).length) :
    s.actInf x idx = (wordToList (s (.of a)))[idx]'(by rwa [Combinatorics.length_wordToList]) := by
  have hprep : x = PiNat.prependWord [a] fun k ↦ x (1 + k) :=
    (PiNat.prependWord_eq_self (w := [a]) (y := x) fun i hi ↦ by
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; exact hx0).symm
  have hact : s.actInf x =
      PiNat.prependWord (wordToList (s (.of a))) (s.actInf fun k ↦ x (1 + k)) := by
    calc s.actInf x = s.actInf (PiNat.prependWord [a] fun k ↦ x (1 + k)) := congrArg s.actInf hprep
      _ = _ := s.actInf_prependWord_of a _
  rw [hact, PiNat.prependWord_apply_of_lt (by rwa [Combinatorics.length_wordToList])]

/-- The forward limit set of the three-letter substitution semigroup generated by
`{figDF, figDG}` consists of `x_c` (the common fixed point of `figDF` and `figDG` starting with
`2`) together with the sequence `(figDG ^ m).actInf y_a` (`m : ℕ`), where `y_a` is the fixed
point of `figDF` starting with `0`. -/
theorem forwardLimitSet_closure_figD_eq :
    ∃ x_c y_a : ℕ → Fin 3,
      x_c 0 = 2 ∧ figDF.actInf x_c = x_c ∧ figDG.actInf x_c = x_c ∧
      y_a 0 = 0 ∧ figDF.actInf y_a = y_a ∧
      forwardLimitSet (Subsemigroup.closure {figDF, figDG}) =
        insert (.infinite x_c) (range fun m : ℕ ↦ .infinite ((figDG ^ m).actInf y_a)) := by
  let S := Subsemigroup.closure ({figDF, figDG} : Set (Substitution (Fin 3)))
  have hflfF : figDF.IsFixedLetterFree := by
    simp only [Combinatorics.Substitution.isFixedLetterFree_iff]; intro i
    fin_cases i <;> intro heq <;> have := congrArg FreeSemigroup.length heq <;>
      simp [FreeSemigroup.length_mul] at this
  obtain ⟨x_c, ⟨hxc0, hxc_fix⟩, -⟩ :=
    figDF.existsUnique_fixed_actInf (a := 2) hflfF rfl
  obtain ⟨y_a, ⟨hya0, hya_fix⟩, -⟩ :=
    figDF.existsUnique_fixed_actInf (a := 0) hflfF rfl
  have hxc_fixG : figDG.actInf x_c = x_c := by
    have hpowF := figDF.tendsto_pow_ofLetter_fixedPoint hflfF hxc0 hxc_fix
    have hlim₁ : Tendsto (fun n ↦ figDG.actExt ((figDF ^ n).actExt (.ofLetter 2))) atTop
        (𝓝 (figDG.actExt (.infinite x_c))) :=
      (figDG.continuous_actExt.tendsto (.infinite x_c)).comp hpowF
    have hlim₂ : Tendsto (fun n ↦ figDG.actExt ((figDF ^ n).actExt (.ofLetter 2))) atTop
        (𝓝 (.infinite x_c)) := by
      refine ((tendsto_add_atTop_iff_nat 1).mpr hpowF).congr' (Eventually.of_forall fun n ↦ ?_)
      simp only [Substitution.actExt_ofLetter, Combinatorics.Substitution.actExt_finite]
      rw [← figDG_pow_apply_of_two n, ← Combinatorics.Substitution.mul_apply, ← pow_succ',
        figDG_pow_apply_of_two (n + 1)]
    have heqExt := tendsto_nhds_unique hlim₁ hlim₂
    simp only [Combinatorics.Substitution.actExt_infinite] at heqExt
    exact Combinatorics.WordExt.infinite.inj heqExt
  refine ⟨x_c, y_a, hxc0, hxc_fix, hxc_fixG, hya0, hya_fix, ?_⟩
  apply Subset.antisymm
  · intro u hu
    rcases forwardLimitSetOf_subset_range_infinite S univ
      (by rwa [← forwardLimitSet_def]) with ⟨z, rfl⟩
    obtain ⟨a, -, seq, hseq_mem, hlim⟩ :=
      mem_infForwardLimitSetOf_iff_exists_tendsto.mp (infinite_mem_forwardLimitSet.mp hu)
    choose mSeq nSeq hmn_pos hseq_eq using fun n ↦
      exists_figDG_pow_mul_figDF_pow_of_mem_closure (hseq_mem n)
    have hlen := WordExt.tendsto_length_atTop_of_tendsto_infinite
      (by simpa only [Substitution.actExt_ofLetter] using hlim)
    fin_cases a
    · change Tendsto (fun n ↦ (seq n).actExt (.ofLetter 0)) atTop (𝓝 (.infinite z)) at hlim
      change Tendsto (fun n ↦ (seq n (.of 0)).length) atTop atTop at hlen
      by_cases hm_unbdd : ∀ M : ℕ, ∃ n ≥ M, M ≤ mSeq n
      · choose φ_raw hφ_ge hm_ge using hm_unbdd
        let φ : ℕ → ℕ := Nat.rec (φ_raw 2) fun j prev ↦ φ_raw (max (prev + 1) (j + 3))
        have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
          Nat.lt_of_succ_le ((le_max_left _ _).trans (hφ_ge _))
        have hm_ge2 : ∀ j, 2 ≤ mSeq (φ j) := fun j ↦ by
          cases j with
          | zero => exact hm_ge 2
          | succ j => exact le_trans (by omega) ((le_max_right _ _).trans (hm_ge _))
        have hm_top : Tendsto (fun j ↦ mSeq (φ j) - 2) atTop atTop :=
          tendsto_atTop.mpr fun K ↦ eventually_atTop.mpr ⟨K, fun j hj ↦ by
            cases j with
            | zero => have h0 : 2 ≤ mSeq (φ 0) := hm_ge 2; omega
            | succ j =>
              have hj' : j + 3 ≤ mSeq (φ (j + 1)) :=
                (le_max_right (φ j + 1) (j + 3)).trans (hm_ge (max (φ j + 1) (j + 3)))
              omega⟩
        have hsub_lim :
            Tendsto (fun j ↦ WordExt.finite (seq (φ j) (.of 0))) atTop (𝓝 (.infinite x_c)) := by
          refine tendsto_infinite_of_prefix_figDF_pow hflfF hxc0 hxc_fix hm_top fun j ↦ ?_
          obtain ⟨k, hk⟩ : ∃ k, mSeq (φ j) = k + 2 := ⟨mSeq (φ j) - 2, by have := hm_ge2 j; omega⟩
          rw [hseq_eq (φ j), hk, show k + 2 - 2 = k by omega]
          exact figDG_pow_mul_figDF_pow_prefix_of_zero k (nSeq (φ j))
        have hlim' : Tendsto (fun j ↦ WordExt.finite (seq (φ j) (.of 0))) atTop
            (𝓝 (.infinite z)) := by
          simpa only [Function.comp_def, Substitution.actExt_ofLetter] using
            hlim.comp hφ_mono.tendsto_atTop
        exact Or.inl (tendsto_nhds_unique hlim' hsub_lim)
      · push Not at hm_unbdd
        rcases hm_unbdd with ⟨M, hM⟩
        have hm_lt : ∀ n ≥ M, mSeq n < M := fun n hn ↦ hM n hn
        obtain ⟨m₀, hm₀_inf⟩ := Finite.exists_infinite_fiber
          fun k : ℕ ↦ (⟨mSeq (k + M), hm_lt (k + M) (Nat.le_add_left M k)⟩ : Fin M)
        obtain ⟨ψ, hψ_mono, hψ_mem⟩ :=
          exists_strictMono_mem_of_infinite (Set.infinite_coe_iff.mp hm₀_inf)
        let φ : ℕ → ℕ := fun j ↦ ψ j + M
        have hφ_mono : StrictMono φ := fun _ _ hij ↦ Nat.add_lt_add_right (hψ_mono hij) M
        have hm_const : ∀ j, mSeq (φ j) = m₀.1 := fun j ↦
          congrArg Fin.val (mem_preimage.mp (hψ_mem j))
        have hn_top : Tendsto (fun j ↦ nSeq (φ j)) atTop atTop := by
          refine tendsto_atTop.mpr fun L ↦ ?_
          let B : ℕ :=
            (Finset.Iic L).sup (fun r ↦ ((figDG ^ m₀.1 * figDF ^ r) (.of 0)).length) + 1
          filter_upwards [(hlen.comp hφ_mono.tendsto_atTop).eventually_ge_atTop B] with j hj
          by_contra hlt
          have hle : ((figDG ^ m₀.1 * figDF ^ nSeq (φ j)) (.of 0)).length ≤ B - 1 :=
            Finset.le_sup (f := fun r ↦ ((figDG ^ m₀.1 * figDF ^ r) (.of 0)).length)
              (Finset.mem_Iic.mpr (Nat.le_of_not_ge hlt))
          dsimp only [Function.comp_def] at hj
          rw [hseq_eq (φ j), hm_const j] at hj; omega
        have hsub_lim : Tendsto (fun j ↦ (seq (φ j)).actExt (.ofLetter 0)) atTop
            (𝓝 (.infinite ((figDG ^ m₀.1).actInf y_a))) := by
          have hpow_y :=
            (figDF.tendsto_pow_ofLetter_fixedPoint hflfF hya0 hya_fix).comp hn_top
          have hcont :=
            ((figDG ^ m₀.1).continuous_actExt.tendsto (.infinite y_a)).comp hpow_y
          refine hcont.congr' (Eventually.of_forall fun j ↦ ?_)
          dsimp only [Function.comp_def]
          rw [hseq_eq (φ j), hm_const j, Substitution.actExt_mul]
        have hlim' := hlim.comp hφ_mono.tendsto_atTop
        exact Or.inr ⟨m₀.1, tendsto_nhds_unique hsub_lim hlim'⟩
    · change Tendsto (fun n ↦ (seq n).actExt (.ofLetter 1)) atTop (𝓝 (.infinite z)) at hlim
      change Tendsto (fun n ↦ (seq n (.of 1)).length) atTop atTop at hlen
      have hmn_top : Tendsto (fun n ↦ mSeq n + nSeq n - 1) atTop atTop := by
        refine tendsto_atTop.mpr fun L ↦ ?_
        let B : ℕ := (Finset.product (Finset.Iic (L + 1)) (Finset.Iic (L + 1))).sup
          (fun p : ℕ × ℕ ↦ ((figDG ^ p.1 * figDF ^ p.2) (.of 1)).length) + 1
        filter_upwards [hlen.eventually_ge_atTop B] with n hn
        by_contra hlt
        have hle : ((figDG ^ mSeq n * figDF ^ nSeq n) (.of 1)).length ≤ B - 1 :=
          Finset.le_sup (f := fun p : ℕ × ℕ ↦ ((figDG ^ p.1 * figDF ^ p.2) (.of 1)).length)
            (b := (mSeq n, nSeq n))
            (Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr (by omega), Finset.mem_Iic.mpr (by omega)⟩)
        rw [hseq_eq n] at hn; omega
      have hsub_lim :
          Tendsto (fun n ↦ WordExt.finite (seq n (.of 1))) atTop (𝓝 (.infinite x_c)) := by
        refine tendsto_infinite_of_prefix_figDF_pow hflfF hxc0 hxc_fix hmn_top fun n ↦ ?_
        rw [hseq_eq n]
        by_cases h2 : 2 ≤ mSeq n + nSeq n
        · exact figDG_pow_mul_figDF_pow_prefix_of_one h2
        · have h1 : mSeq n + nSeq n = 1 := by have := hmn_pos n; omega
          rcases eq_or_ne (mSeq n) 0 with hm0 | hm1
          · have hn1 : nSeq n = 1 := by omega
            refine ⟨[1], ?_⟩
            rw [hm0, hn1, pow_zero, pow_one, one_mul]
            rfl
          · have hm_eq1 : mSeq n = 1 := by omega
            have hn0 : nSeq n = 0 := by omega
            refine ⟨[], ?_⟩
            rw [hm_eq1, hn0, pow_one, pow_zero, mul_one]
            rfl
      have hlim' : Tendsto (fun n ↦ WordExt.finite (seq n (.of 1))) atTop (𝓝 (.infinite z)) := by
        simpa only [Substitution.actExt_ofLetter] using hlim
      exact Or.inl (tendsto_nhds_unique hlim' hsub_lim)
    · change Tendsto (fun n ↦ (seq n).actExt (.ofLetter 2)) atTop (𝓝 (.infinite z)) at hlim
      change Tendsto (fun n ↦ (seq n (.of 2)).length) atTop atTop at hlen
      have hmn_top : Tendsto (fun n ↦ mSeq n + nSeq n) atTop atTop := by
        refine tendsto_atTop.mpr fun L ↦ ?_
        let B : ℕ := (Finset.Iic L).sup (fun r ↦ ((figDF ^ r) (.of 2)).length) + 1
        filter_upwards [hlen.eventually_ge_atTop B] with n hn
        by_contra hlt
        have hle : ((figDF ^ (mSeq n + nSeq n)) (.of 2)).length ≤ B - 1 :=
          Finset.le_sup (f := fun r ↦ ((figDF ^ r) (.of 2)).length)
            (Finset.mem_Iic.mpr (Nat.le_of_not_ge hlt))
        rw [hseq_eq n, figDG_pow_mul_figDF_pow_of_two] at hn; omega
      have hsub_lim :
          Tendsto (fun n ↦ WordExt.finite (seq n (.of 2))) atTop (𝓝 (.infinite x_c)) := by
        refine tendsto_infinite_of_prefix_figDF_pow hflfF hxc0 hxc_fix hmn_top fun n ↦ ⟨[], ?_⟩
        rw [hseq_eq n, figDG_pow_mul_figDF_pow_of_two, List.append_nil]
      have hlim' : Tendsto (fun n ↦ WordExt.finite (seq n (.of 2))) atTop (𝓝 (.infinite z)) := by
        simpa only [Substitution.actExt_ofLetter] using hlim
      exact Or.inl (tendsto_nhds_unique hlim' hsub_lim)
  · intro u hu
    simp only [mem_insert_iff, mem_range] at hu
    rcases hu with rfl | ⟨m, rfl⟩
    · rw [infinite_mem_forwardLimitSet]
      apply infForwardLimitSetOf_subset_infForwardLimitSet S {2}
      refine mem_infForwardLimitSetOf_singleton_iff_exists_tendsto.mpr
        ⟨fun n ↦ figDF ^ (n + 1),
          pow_succ_mem (Subsemigroup.subset_closure (Or.inl rfl)),
          (tendsto_add_atTop_iff_nat 1).mpr
            (figDF.tendsto_pow_ofLetter_fixedPoint hflfF hxc0 hxc_fix)⟩
    · rw [infinite_mem_forwardLimitSet]
      apply infForwardLimitSetOf_subset_infForwardLimitSet S {0}
      refine mem_infForwardLimitSetOf_singleton_iff_exists_tendsto.mpr
        ⟨fun n ↦ figDG ^ m * figDF ^ (n + 1), fun n ↦ ?_, ?_⟩
      · rcases m with _ | m'
        · simpa using pow_succ_mem (Subsemigroup.subset_closure (Or.inl rfl)) n
        · exact mul_mem (pow_succ_mem (Subsemigroup.subset_closure (Or.inr rfl)) m')
            (pow_succ_mem (Subsemigroup.subset_closure (Or.inl rfl)) n)
      · have hpow_y := (tendsto_add_atTop_iff_nat 1).mpr
          (figDF.tendsto_pow_ofLetter_fixedPoint hflfF hya0 hya_fix)
        have hcont := ((figDG ^ m).continuous_actExt.tendsto (.infinite y_a)).comp hpow_y
        refine hcont.congr' (Eventually.of_forall fun n ↦ ?_)
        dsimp only [Function.comp_def]; rw [Substitution.actExt_mul]

/-- The forward limit set of `Subsemigroup.closure {figDF, figDG}` is countable. -/
theorem countable_forwardLimitSet_closure_figD :
    (forwardLimitSet (Subsemigroup.closure {figDF, figDG})).Countable := by
  obtain ⟨_, _, _, _, _, _, _, heq⟩ := forwardLimitSet_closure_figD_eq
  rw [heq]; exact (countable_range _).insert _

/-- The forward limit set of `Subsemigroup.closure {figDF, figDG}` is infinite. -/
theorem infinite_forwardLimitSet_closure_figD :
    (forwardLimitSet (Subsemigroup.closure {figDF, figDG})).Infinite := by
  obtain ⟨x_c, y_a, hxc0, hxc_fix, _, hya0, hya_fix, heq⟩ := forwardLimitSet_closure_figD_eq
  have hflfF : figDF.IsFixedLetterFree := by
    simp only [Combinatorics.Substitution.isFixedLetterFree_iff]; intro i
    fin_cases i <;> intro heq' <;> have := congrArg FreeSemigroup.length heq' <;>
      simp [FreeSemigroup.length_mul] at this
  let z : ℕ → WordExt (Fin 3) := fun m ↦ .infinite ((figDG ^ m).actInf y_a)
  have hz_lim : Tendsto z atTop (𝓝 (.infinite x_c)) := by
    rw [← tendsto_add_atTop_iff_nat 2]
    have hpref_lim :
        Tendsto (fun k ↦ WordExt.finite ((figDG ^ (k + 2)) (.of 0))) atTop (𝓝 (.infinite x_c)) :=
      tendsto_infinite_of_prefix_figDF_pow hflfF hxc0 hxc_fix tendsto_id fun k ↦ by
        obtain ⟨r, hr⟩ := figDG_pow_apply_of_zero_succ2 k
        refine ⟨wordToList r, ?_⟩
        rw [hr]; simp only [Combinatorics.wordToList_mul]; rfl
    have hlen := WordExt.tendsto_length_atTop_of_tendsto_infinite hpref_lim
    have hcoord := WordExt.tendsto_iff_forall_coord.mp hpref_lim
    rw [WordExt.tendsto_iff_forall_coord]; intro idx
    filter_upwards [hcoord idx, hlen.eventually_ge_atTop (idx + 1)] with k hck hlenk
    dsimp only [z]
    simp only [Combinatorics.WordExt.coord_finite, Combinatorics.WordExt.coord_infinite] at hck
    simp only [Combinatorics.WordExt.coord_infinite]
    rw [actInf_prefix_coord _ hya0 (by omega),
      ← List.getElem?_eq_getElem (by rw [Combinatorics.length_wordToList]; omega)]
    exact hck
  have hz_ne : ∀ m : ℕ, z m ≠ .infinite x_c := fun m hEq ↦ by
    have hfun := Combinatorics.WordExt.infinite.inj hEq
    rcases m with _ | _ | k
    · have h0 := congrFun hfun 0
      rw [pow_zero, Substitution.actInf_one, hya0, hxc0] at h0; exact absurd h0 (by decide)
    · have h0 := congrFun hfun 0
      rw [pow_one, Substitution.actInf_zero, hya0, hxc0] at h0; exact absurd h0 (by decide)
    · obtain ⟨hlen, _, hlastG, hlastF⟩ := figDG_succ2_vs_figDF_succ2 k
      let wG := (figDG ^ (k + 2)) (.of 0)
      let wF := (figDF ^ (k + 2)) (.of 2)
      have hlen' : wG.length = wF.length := hlen
      have hpos : 0 < wG.length := (figDG ^ (k + 2)).one_le_length_apply (.of 0)
      let idx := wG.length - 1
      have hidxG : idx < wG.length := by omega
      have hidxF : idx < wF.length := by omega
      have hcG : ((figDG ^ (k + 2)).actInf y_a) idx = if Even k then 0 else 2 := by
        rw [actInf_prefix_coord _ hya0 hidxG]
        have hlast_eq : (wordToList wG).getLast (Combinatorics.wordToList_ne_nil _) =
            (wordToList wG)[idx]'(by rw [Combinatorics.length_wordToList]; omega) := by
          rw [List.getLast_eq_getElem]; congr 1
        exact hlast_eq.symm.trans hlastG
      have hcF : x_c idx = if Even k then 2 else 0 := by
        rw [← actInf_pow_of_fixed hxc_fix (k + 2), actInf_prefix_coord _ hxc0 hidxF]
        have hlast_eq : (wordToList wF).getLast (Combinatorics.wordToList_ne_nil _) =
            (wordToList wF)[idx]'(by rw [Combinatorics.length_wordToList]; omega) := by
          rw [List.getLast_eq_getElem]; congr 1
          rw [Combinatorics.length_wordToList]
          exact congrArg (· - 1) hlen'.symm
        exact hlast_eq.symm.trans hlastF
      have hidx_eq := congrFun hfun idx
      rw [hcG, hcF] at hidx_eq
      by_cases hev : Even k <;> simp [hev] at hidx_eq
  have hrange_inf : (range z).Infinite := by
    intro hfin
    have hfin' : (range z \ {WordExt.infinite x_c}).Finite := hfin.sdiff
    have hopen : IsOpen ((range z \ {WordExt.infinite x_c})ᶜ) := hfin'.isClosed.isOpen_compl
    have hmem : WordExt.infinite x_c ∈ (range z \ {WordExt.infinite x_c})ᶜ := fun h ↦ h.2 rfl
    obtain ⟨m, hm⟩ := (hz_lim.eventually (hopen.mem_nhds hmem)).exists
    exact hm ⟨⟨m, rfl⟩, hz_ne m⟩
  rw [heq]; exact hrange_inf.mono (subset_insert _ _)

end CountableInfiniteExample

end Papers.arxiv_2305_00078
