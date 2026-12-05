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

public import Papers.arxiv_2305_00078.HausdorffDimensionUpper

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProductMeasure

/-!
# Lower Bound and Sharpness for Logarithmic Hausdorff Dimension of Forward Limit Sets

Distinctness of word images under first-letter-fixing substitutions, pairwise disjointness of
substitution cylinders, uniform coding probability measures, and sharpness of the logarithmic
Hausdorff dimension bound `log_r s`, formalizing Section 9 (Part 2) and Theorem 1.6 (Part 2) of
Ibai Aedo, Uwe Grimm, and Ian Short, *Forward limit sets of semigroups of substitutions*
(`arXiv:2305.00078v1`).
-/

public section

namespace Papers.arxiv_2305_00078

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Private Combinatorial and Gauge Helpers -/

section Helpers

private def wordOfFn {X : Type*} {n : ℕ} (φ : Fin (n + 1) → X) : FreeSemigroup X :=
  wordOfList (List.ofFn φ) (by simp)

private lemma length_wordOfFn {X : Type*} {n : ℕ} (φ : Fin (n + 1) → X) :
    (wordOfFn φ).length = n + 1 := by
  simp [wordOfFn]

private def wordOfFnEquiv (X : Type*) (n : ℕ) :
    (Fin (n + 1) → X) ≃ {w : FreeSemigroup X // w.length = n + 1} where
  toFun φ := ⟨wordOfFn φ, length_wordOfFn φ⟩
  invFun w i :=
    (wordToList w.1)[i.1]'(by rw [Combinatorics.length_wordToList, w.2]; exact i.2)
  left_inv φ := by
    ext i
    simp only [wordOfFn, Combinatorics.wordToList_wordOfList, List.getElem_ofFn]
  right_inv w := by
    ext1
    dsimp only
    apply Combinatorics.wordToList_injective
    refine List.ext_getElem
      (by
        rw [wordOfFn, Combinatorics.wordToList_wordOfList, List.length_ofFn,
          Combinatorics.length_wordToList, w.2])
      fun i _ _ ↦ ?_
    simp only [wordOfFn, Combinatorics.wordToList_wordOfList, List.getElem_ofFn]

private lemma isWordPrefix_apply_of_head {A : Type*} (f : Substitution A) (u : FreeSemigroup A) :
    IsWordPrefix (f (.of u.head)) (f u) := by
  have hpref : IsWordPrefix (.of u.head) u := by
    change Combinatorics.wordToList (.of u.head) <+: Combinatorics.wordToList u
    rw [Combinatorics.wordToList_of, Combinatorics.wordToList_def]
    exact ⟨u.tail, rfl⟩
  rcases isWordPrefix_iff_eq_or_exists_mul.mp hpref with hEq | ⟨c, hEq⟩
  · rw [← hEq]
    exact List.prefix_refl _
  · rw [hEq, map_mul, isWordPrefix_iff_eq_or_exists_mul]
    exact .inr ⟨f c, rfl⟩

private lemma half_pow_le_exp_neg_one {m : ℕ} (hm : 2 ≤ m) :
    (1 / 2 : ℝ) ^ m ≤ Real.exp (-1) := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2)]
  have hsq : (1 / 2 : ℝ) ^ 2 ≤ Real.exp (-1) := by
    calc (1 / 2 : ℝ) ^ 2 = (1 / 2 : ℝ) * (1 / 2 : ℝ) := sq (1 / 2 : ℝ)
      _ ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) := mul_self_le_mul_self (by positivity) hhalf
      _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  exact (pow_le_pow_of_le_one (by positivity) (by norm_num) hm).trans hsq

private lemma logHausdorffGauge_half_pow {t : ℝ} {m : ℕ} (hm : 2 ≤ m) :
    MeasureTheory.logHausdorffGauge t ((1 / 2 : ℝ) ^ m) =
      1 / ((m : ℝ) * Real.log 2) ^ t := by
  rw [MeasureTheory.logHausdorffGauge_of_pos_le (by positivity) (half_pow_le_exp_neg_one hm)]
  have hinv : (1 : ℝ) / (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ m := by
    rw [one_div_pow, one_div, one_div, inv_inv]
  rw [hinv, Real.log_pow]

private lemma firstLetter_evalSubstWord_eq_self {A : Type*} {F : Set (Substitution A)}
    (hfirst : ∀ f ∈ F, ∀ a : A, f.firstLetter a = a) (w : FreeSemigroup F) (a : A) :
    (evalSubstWord F w).firstLetter a = a :=
  FreeSemigroup.recOnMul w
    (fun f ↦ hfirst f.1 f.2 a)
    fun f v _ ih ↦ by
      rw [map_mul, evalSubstWord_of, Substitution.firstLetter_mul, ih, hfirst f.1 f.2 a]

private lemma isPrefixFreeOnLetters_of_firstLetter_id {A : Type*} {f : Substitution A}
    (hf : ∀ a : A, f.firstLetter a = a) : f.IsPrefixFreeOnLetters := by
  change Combinatorics.Substitution.IsPrefixFreeOnLetters f
  rw [Combinatorics.Substitution.isPrefixFreeOnLetters_iff]
  intro a b hab hpref
  rw [Combinatorics.isWordPrefix_iff, Combinatorics.wordToList_def,
    Combinatorics.wordToList_def] at hpref
  have hhead : (f (.of a)).head = (f (.of b)).head := (List.cons_prefix_cons.mp hpref).1
  change Substitution.firstLetter f a = Substitution.firstLetter f b at hhead
  exact hab ((hf a).symm.trans (hhead.trans (hf b)))

private lemma eq_of_word_of_length_eq_one {X : Type*} {w : FreeSemigroup X} (hw : w.length = 1) :
    w = .of w.head :=
  FreeSemigroup.recOnMul w (fun _ _ ↦ rfl)
    (fun _ v _ _ h ↦ by
      rw [FreeSemigroup.length_mul, FreeSemigroup.length_of] at h
      have hv : 1 ≤ v.length := by
        rw [← Combinatorics.length_wordToList]
        exact List.length_pos_iff.mpr (Combinatorics.wordToList_ne_nil v)
      omega) hw

private lemma getElem_zero_wordToList {X : Type*} (u : FreeSemigroup X)
    (h0 : 0 < (wordToList u).length) : (wordToList u)[0]'h0 = u.head :=
  Option.some.inj (by rw [← List.getElem?_eq_getElem]; rfl)

end Helpers

/-! ### 2. Distinctness Lemma and Disjointness of Cylinders -/

section DistinctnessAndCylinders

/-- If every `f ∈ F` fixes every first letter and distinct `f, g ∈ F` map each letter `a` to
distinct words of equal length, then for every `n : ℕ` and `a : A`, evaluating length-`(n + 1)`
words over `F` at `.of a` is injective. -/
theorem evalSubstWord_injective_of_firstLetter_id_of_length_eq {A : Type*}
    {F : Set (Substitution A)}
    (hfirst : ∀ f ∈ F, ∀ a : A, f.firstLetter a = a)
    (hsep : ∀ f ∈ F, ∀ g ∈ F, f ≠ g →
      ∀ a : A, (f (.of a)).length = (g (.of a)).length ∧ f (.of a) ≠ g (.of a))
    (n : ℕ) (a : A) :
    Injective (fun w : {w : FreeSemigroup F // w.length = n + 1} ↦
      evalSubstWord F w.1 (.of a)) := by
  induction n with
  | zero =>
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
    apply Subtype.ext
    dsimp only at heq ⊢
    rw [eq_of_word_of_length_eq_one hw₁, eq_of_word_of_length_eq_one hw₂] at heq ⊢
    simp only [evalSubstWord_of] at heq
    have hhead : w₁.head = w₂.head := by
      by_contra hne
      have hne_val : w₁.head.1 ≠ w₂.head.1 := fun h ↦ hne (Subtype.ext h)
      exact (hsep w₁.head.1 w₁.head.2 w₂.head.1 w₂.head.2 hne_val a).2 heq
    exact congrArg FreeSemigroup.of hhead
  | succ n ih =>
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
    apply Subtype.ext
    dsimp only at heq ⊢
    obtain ⟨u₁, v₁, hu₁, rfl⟩ :=
      Combinatorics.exists_eq_mul_of_lt_length Nat.one_pos (by omega : 1 < w₁.length)
    obtain ⟨u₂, v₂, hu₂, rfl⟩ :=
      Combinatorics.exists_eq_mul_of_lt_length Nat.one_pos (by omega : 1 < w₂.length)
    have hv₁ : v₁.length = n + 1 := by
      rw [FreeSemigroup.length_mul, hu₁] at hw₁; omega
    have hv₂ : v₂.length = n + 1 := by
      rw [FreeSemigroup.length_mul, hu₂] at hw₂; omega
    rw [eq_of_word_of_length_eq_one hu₁, eq_of_word_of_length_eq_one hu₂] at heq ⊢
    set f₁ : F := u₁.head
    set f₂ : F := u₂.head
    rw [map_mul, map_mul, evalSubstWord_of, evalSubstWord_of, Combinatorics.Substitution.mul_apply,
      Combinatorics.Substitution.mul_apply] at heq
    have hhead₁ : (evalSubstWord F v₁ (.of a)).head = a := by
      rw [← Combinatorics.Substitution.firstLetter_def]
      exact firstLetter_evalSubstWord_eq_self hfirst v₁ a
    have hhead₂ : (evalSubstWord F v₂ (.of a)).head = a := by
      rw [← Combinatorics.Substitution.firstLetter_def]
      exact firstLetter_evalSubstWord_eq_self hfirst v₂ a
    have hpref₁ : wordToList (f₁.1 (.of a)) <+:
        wordToList (f₁.1 (evalSubstWord F v₁ (.of a))) := by
      simpa only [hhead₁, Combinatorics.isWordPrefix_iff] using
        isWordPrefix_apply_of_head f₁.1 (evalSubstWord F v₁ (.of a))
    have hpref₂ : wordToList (f₂.1 (.of a)) <+:
        wordToList (f₁.1 (evalSubstWord F v₁ (.of a))) := by
      rw [heq]
      simpa only [hhead₂, Combinatorics.isWordPrefix_iff] using
        isWordPrefix_apply_of_head f₂.1 (evalSubstWord F v₂ (.of a))
    have hf_eq : f₁ = f₂ := by
      by_contra hne
      have hne_val : f₁.1 ≠ f₂.1 := fun h ↦ hne (Subtype.ext h)
      obtain ⟨hlen_eq, hword_ne⟩ := hsep f₁.1 f₁.2 f₂.1 f₂.2 hne_val a
      have htake₁ := List.prefix_iff_eq_take.mp hpref₁
      have htake₂ := List.prefix_iff_eq_take.mp hpref₂
      rw [Combinatorics.length_wordToList, hlen_eq, ← Combinatorics.length_wordToList,
        ← htake₂] at htake₁
      exact hword_ne (Combinatorics.wordToList_injective htake₁)
    rw [← hf_eq] at heq ⊢
    have hinj_f₁ : Injective f₁.1 :=
      f₁.1.injective_of_prefixFree (isPrefixFreeOnLetters_of_firstLetter_id (hfirst f₁.1 f₁.2))
    have hv_eq : (⟨v₁, hv₁⟩ : {w : FreeSemigroup F // w.length = n + 1}) = ⟨v₂, hv₂⟩ :=
      ih (hinj_f₁ heq)
    exact congrArg (fun v : {w : FreeSemigroup F // w.length = n + 1} ↦ .of f₁ * v.1) hv_eq

/-- Under first-letter identity, uniform letter-image length `r`, and distinctness on letters, the
cylinders `substCylinder F w.1 a` for `(w, a)` at word length `n + 1` are pairwise disjoint. -/
theorem disjoint_substCylinder_of_ne {A : Type*} {F : Set (Substitution A)} {r : ℕ}
    (hfirst : ∀ f ∈ F, ∀ a : A, f.firstLetter a = a)
    (hunif : ∀ f ∈ F, ∀ a : A, (f (.of a)).length = r)
    (hne_sep : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → ∀ a : A, f (.of a) ≠ g (.of a))
    {n : ℕ} {p₁ p₂ : {w : FreeSemigroup F // w.length = n + 1} × A} (hp : p₁ ≠ p₂) :
    Disjoint (substCylinder F p₁.1.1 p₁.2) (substCylinder F p₂.1.1 p₂.2) := by
  rcases p₁ with ⟨w₁, a₁⟩
  rcases p₂ with ⟨w₂, a₂⟩
  refine disjoint_left.mpr fun x hx₁ hx₂ ↦ hp ?_
  rw [mem_substCylinder_iff] at hx₁ hx₂
  have hpos₁ : 0 < (evalSubstWord F w₁.1 (.of a₁)).length :=
    (evalSubstWord F w₁.1).one_le_length_apply (.of a₁)
  have hpos₂ : 0 < (evalSubstWord F w₂.1 (.of a₂)).length :=
    (evalSubstWord F w₂.1).one_le_length_apply (.of a₂)
  have hx0₁ : x 0 = a₁ := by
    rw [hx₁ 0 hpos₁, getElem_zero_wordToList]
    exact firstLetter_evalSubstWord_eq_self hfirst w₁.1 a₁
  have hx0₂ : x 0 = a₂ := by
    rw [hx₂ 0 hpos₂, getElem_zero_wordToList]
    exact firstLetter_evalSubstWord_eq_self hfirst w₂.1 a₂
  have ha_eq : a₁ = a₂ := hx0₁.symm.trans hx0₂
  subst ha_eq
  have hlen₁ : (evalSubstWord F w₁.1 (.of a₁)).length = r ^ (n + 1) := by
    rw [length_evalSubstWord_of_length_eq hunif, w₁.2]
  have hlen₂ : (evalSubstWord F w₂.1 (.of a₁)).length = r ^ (n + 1) := by
    rw [length_evalSubstWord_of_length_eq hunif, w₂.2]
  have hword_eq : evalSubstWord F w₁.1 (.of a₁) = evalSubstWord F w₂.1 (.of a₁) := by
    apply Combinatorics.wordToList_injective
    refine List.ext_getElem
      (by rw [Combinatorics.length_wordToList, Combinatorics.length_wordToList, hlen₁, hlen₂])
      fun i hi₁ hi₂ ↦ ?_
    rw [Combinatorics.length_wordToList] at hi₁ hi₂
    exact (hx₁ i hi₁).symm.trans (hx₂ i hi₂)
  have hw_eq : w₁ = w₂ :=
    evalSubstWord_injective_of_firstLetter_id_of_length_eq hfirst
      (fun f hf g hg hfg b ↦ ⟨(hunif f hf b).trans (hunif g hg b).symm, hne_sep f hf g hg hfg b⟩)
      n a₁ hword_eq
  exact Prod.ext hw_eq rfl

end DistinctnessAndCylinders

/-! ### 3. Coding Measure and Sharpness of the Logarithmic Hausdorff Dimension Bound -/

section Sharpness

private lemma borelSpace_piNatMetricSpace (A : Type*) [Countable A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [MeasurableSingletonClass A] :
    @BorelSpace (ℕ → A) PiNat.metricSpace.toUniformSpace.toTopologicalSpace
      MeasurableSpace.pi := by
  change @BorelSpace (ℕ → A) Pi.topologicalSpace MeasurableSpace.pi
  refine ⟨le_antisymm ?_ ?_⟩
  · refine iSup_le fun k ↦ ?_
    rintro _ ⟨S, -, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      ((isOpen_discrete S).preimage (continuous_apply k))
  · refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    obtain ⟨S, hS_sub, rfl⟩ := (PiNat.isTopologicalBasis_wordCylinder A).open_eq_sUnion hU
    have hS_cnt : S.Countable := (Set.countable_range _).mono hS_sub
    exact MeasurableSet.sUnion hS_cnt fun c hc ↦ by
      rcases hS_sub hc with ⟨l, rfl⟩
      exact PiNat.measurableSet_wordCylinder l

private noncomputable def uniformFintypePMF (X : Type*) [Fintype X] [Nonempty X] : PMF X :=
  PMF.ofFintype (fun _ ↦ (Fintype.card X : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

private lemma uniformFintypePMF_toMeasure_singleton {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (x : X) :
    (uniformFintypePMF X).toMeasure {x} = (Fintype.card X : ℝ≥0∞)⁻¹ := by
  rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), uniformFintypePMF,
    PMF.ofFintype_apply]

private def codeWord {A : Type*} {F : Set (Substitution A)} {s : ℕ} (e : Fin s ≃ F)
    (ω : ℕ → Fin s) : ℕ → FreeSemigroup F
  | 0 => .of (e (ω 0))
  | n + 1 => codeWord e ω n * .of (e (ω (n + 1)))

private lemma length_codeWord {A : Type*} {F : Set (Substitution A)} {s : ℕ} (e : Fin s ≃ F)
    (ω : ℕ → Fin s) (n : ℕ) : (codeWord e ω n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [codeWord, FreeSemigroup.length_mul, ih, FreeSemigroup.length_of]

private lemma getElem?_wordToList_codeWord {A : Type*} {F : Set (Substitution A)} {s : ℕ}
    (e : Fin s ≃ F) (ω : ℕ → Fin s) (n m : ℕ) (hm : m < n + 1) :
    (wordToList (codeWord e ω n))[m]? = some (e (ω m)) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
    rfl
  | succ n ih =>
    have hlist : wordToList (codeWord e ω (n + 1)) =
        wordToList (codeWord e ω n) ++ [e (ω (n + 1))] :=
      (Combinatorics.wordToList_mul _ _).trans
        (congrArg _ (Combinatorics.wordToList_of _))
    rw [hlist]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
    · rw [List.getElem?_append_left
        (by rw [Combinatorics.length_wordToList, length_codeWord]; exact hlt)]
      exact ih hlt
    · rw [List.getElem?_append_right
        (by rw [Combinatorics.length_wordToList, length_codeWord]),
        Combinatorics.length_wordToList, length_codeWord, Nat.sub_self]
      rfl

private lemma lt_pow_succ_of_one_lt {r : ℕ} (hr : 1 < r) (k : ℕ) : k < r ^ (k + 1) :=
  calc k < k + 1 := Nat.lt_succ_self k
    _ < 2 ^ (k + 1) := Nat.lt_two_pow_self
    _ ≤ r ^ (k + 1) := Nat.pow_le_pow_left (by omega) (k + 1)

private noncomputable def limitCodingMap {A : Type*} {F : Set (Substitution A)} {r s : ℕ}
    (hr : 1 < r) (hunif : ∀ f ∈ F, ∀ a : A, (f (.of a)).length = r)
    (e : Fin s ≃ F) (p : A × (ℕ → Fin s)) (k : ℕ) : A :=
  (wordToList (evalSubstWord F (codeWord e p.2 k) (.of p.1)))[k]'(by
    rw [Combinatorics.length_wordToList, length_evalSubstWord_of_length_eq hunif, length_codeWord]
    exact lt_pow_succ_of_one_lt hr k)

private lemma limitCodingMap_eq_of_lt {A : Type*} {F : Set (Substitution A)} {r s : ℕ}
    (hr : 1 < r) (hfirst : ∀ f ∈ F, ∀ a : A, f.firstLetter a = a)
    (hunif : ∀ f ∈ F, ∀ a : A, (f (.of a)).length = r)
    (e : Fin s ≃ F) (a : A) (ω : ℕ → Fin s) (n k : ℕ)
    (hk : k < (evalSubstWord F (codeWord e ω n) (.of a)).length) :
    limitCodingMap hr hunif e (a, ω) k =
      (wordToList (evalSubstWord F (codeWord e ω n) (.of a)))[k]'(by
        rwa [Combinatorics.length_wordToList]) := by
  have hstep : ∀ m : ℕ,
      wordToList (evalSubstWord F (codeWord e ω m) (.of a)) <+:
        wordToList (evalSubstWord F (codeWord e ω (m + 1)) (.of a)) := fun m ↦ by
    rw [codeWord, map_mul, evalSubstWord_of, Combinatorics.Substitution.mul_apply,
      ← Combinatorics.isWordPrefix_iff]
    have hhead : ((e (ω (m + 1))).1 (.of a)).head = a := by
      rw [← Combinatorics.Substitution.firstLetter_def]
      exact hfirst _ (e (ω (m + 1))).2 a
    simpa only [hhead] using isWordPrefix_apply_of_head (evalSubstWord F (codeWord e ω m))
      ((e (ω (m + 1))).1 (.of a))
  have hmono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ →
      wordToList (evalSubstWord F (codeWord e ω m₁) (.of a)) <+:
        wordToList (evalSubstWord F (codeWord e ω m₂) (.of a)) := by
    intro m₁ m₂ hm
    induction m₂, hm using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ m₂ _ ih => exact ih.trans (hstep m₂)
  have hk_n : k < (wordToList (evalSubstWord F (codeWord e ω n) (.of a))).length := by
    rwa [Combinatorics.length_wordToList]
  have hk_k : k < (wordToList (evalSubstWord F (codeWord e ω k) (.of a))).length := by
    rw [Combinatorics.length_wordToList, length_evalSubstWord_of_length_eq hunif, length_codeWord]
    exact lt_pow_succ_of_one_lt hr k
  dsimp only [limitCodingMap]
  rcases le_or_gt k n with hkn | hnk
  · exact (hmono hkn).getElem hk_k
  · exact ((hmono hnk.le).getElem hk_n).symm

private lemma limitCodingMap_mem_substCylinder {A : Type*} {F : Set (Substitution A)} {r s : ℕ}
    (hr : 1 < r) (hfirst : ∀ f ∈ F, ∀ a : A, f.firstLetter a = a)
    (hunif : ∀ f ∈ F, ∀ a : A, (f (.of a)).length = r)
    (e : Fin s ≃ F) (a : A) (ω : ℕ → Fin s) (n : ℕ) :
    limitCodingMap hr hunif e (a, ω) ∈ substCylinder F (codeWord e ω n) a :=
  mem_substCylinder_iff.mpr fun k hk ↦ limitCodingMap_eq_of_lt hr hfirst hunif e a ω n k hk

private lemma measurable_limitCodingMap {A : Type*} [Countable A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {F : Set (Substitution A)} {r s : ℕ}
    (hr : 1 < r) (hunif : ∀ f ∈ F, ∀ a : A, (f (.of a)).length = r) (e : Fin s ≃ F) :
    Measurable (limitCodingMap hr hunif e) := by
  refine Measurable.of_eval fun k ↦ ?_
  have hcode_eq : ∀ (ω : ℕ → Fin s) (m : ℕ),
      codeWord e ω m = wordOfFn (fun i : Fin (m + 1) ↦ e (ω i.1)) := fun ω m ↦ by
    apply Combinatorics.wordToList_injective
    refine List.ext_getElem
      (by rw [Combinatorics.length_wordToList, length_codeWord, wordOfFn,
            Combinatorics.wordToList_wordOfList, List.length_ofFn])
      fun i hi₁ hi₂ ↦ ?_
    rw [Combinatorics.length_wordToList, length_codeWord] at hi₁
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, getElem?_wordToList_codeWord e ω m i hi₁]
    simp only [wordOfFn, Combinatorics.wordToList_wordOfList, List.getElem_ofFn]
  let proj : A × (ℕ → Fin s) → A × (Fin (k + 1) → Fin s) :=
    fun p ↦ (p.1, fun i ↦ p.2 i.1)
  let evalCoord : A × (Fin (k + 1) → Fin s) → A := fun q ↦
    (wordToList (evalSubstWord F (wordOfFn fun i ↦ e (q.2 i)) (.of q.1)))[k]'(by
      rw [Combinatorics.length_wordToList, length_evalSubstWord_of_length_eq hunif,
        length_wordOfFn]
      exact lt_pow_succ_of_one_lt hr k)
  have hproj : Measurable proj :=
    measurable_fst.prodMk (Measurable.of_eval fun i : Fin (k + 1) ↦
      (measurable_pi_apply i.1).comp measurable_snd)
  have heq : (fun p : A × (ℕ → Fin s) ↦ limitCodingMap hr hunif e p k) = evalCoord ∘ proj := by
    ext p
    dsimp only [limitCodingMap, evalCoord, proj, Function.comp_apply]
    congr 2
    rw [hcode_eq p.2 k]
  rw [heq]
  exact (measurable_of_countable evalCoord).comp hproj

private lemma preimage_limitCodingMap_substCylinder {A : Type*} {F : Set (Substitution A)}
    {r s : ℕ} (hr : 1 < r) (hfirst : ∀ f ∈ F, ∀ a : A, f.firstLetter a = a)
    (hunif : ∀ f ∈ F, ∀ a : A, (f (.of a)).length = r)
    (hsep : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → ∀ a : A, f (.of a) ≠ g (.of a))
    (e : Fin s ≃ F) (n : ℕ) (w : {w : FreeSemigroup F // w.length = n + 1}) (b : A) :
    limitCodingMap hr hunif e ⁻¹' substCylinder F w.1 b =
      ({b} : Set A) ×ˢ Set.pi (Finset.range (n + 1)) (fun m ↦
        if hm : m < n + 1 then {e.symm ((wordOfFnEquiv F n).symm w ⟨m, hm⟩)} else univ) := by
  let v : Fin (n + 1) → Fin s := fun i ↦ e.symm ((wordOfFnEquiv F n).symm w i)
  have hw_get : ∀ m (hm : m < n + 1),
      (wordToList w.1)[m]? = some (e (v ⟨m, hm⟩)) := fun m hm ↦ by
    rw [List.getElem?_eq_getElem (by rw [Combinatorics.length_wordToList, w.2]; exact hm)]
    simp only [v, Equiv.apply_symm_apply, wordOfFnEquiv, Equiv.coe_fn_symm_mk]
  ext ⟨a, ω⟩
  simp only [mem_preimage, mem_prod, mem_singleton_iff, Set.mem_pi, Finset.mem_coe,
    Finset.mem_range]
  constructor
  · intro hmem
    have hp_eq : ((⟨codeWord e ω n, length_codeWord e ω n⟩ :
        {u : FreeSemigroup F // u.length = n + 1}), a) = (w, b) := by
      by_contra hne
      exact disjoint_left.mp (disjoint_substCylinder_of_ne hfirst hunif hsep hne)
        (limitCodingMap_mem_substCylinder hr hfirst hunif e a ω n) hmem
    refine ⟨congrArg Prod.snd hp_eq, fun m hm ↦ ?_⟩
    simp only [hm, ↓reduceDIte, mem_singleton_iff]
    have hw_eq : codeWord e ω n = w.1 :=
      congrArg (fun p : {u : FreeSemigroup F // u.length = n + 1} × A ↦ p.1.1) hp_eq
    have hget := congrArg (fun u ↦ (wordToList u)[m]?) hw_eq
    rw [getElem?_wordToList_codeWord e ω n m hm, hw_get m hm] at hget
    exact e.injective (Option.some.inj hget)
  · rintro ⟨rfl, hω⟩
    have hcode_eq : codeWord e ω n = w.1 := by
      apply Combinatorics.wordToList_injective
      refine List.ext_getElem? fun m ↦ ?_
      rcases lt_or_ge m (n + 1) with hm | hm
      · have hi := hω m hm
        simp only [hm, ↓reduceDIte, mem_singleton_iff] at hi
        rw [getElem?_wordToList_codeWord e ω n m hm, hw_get m hm, hi]
      · rw [List.getElem?_eq_none
            (by rw [Combinatorics.length_wordToList, length_codeWord]; exact hm),
          List.getElem?_eq_none (by rw [Combinatorics.length_wordToList, w.2]; exact hm)]
    rw [← hcode_eq]
    exact limitCodingMap_mem_substCylinder hr hfirst hunif e a ω n

private lemma exists_uniform_coding_measure {A : Type*} [Fintype A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {F : Set (Substitution A)} {r s : ℕ} (hr : 1 < r) (hs2 : 1 < s)
    (hfirst : ∀ f ∈ F, ∀ a : A, f.firstLetter a = a)
    (hunif : ∀ f ∈ F, ∀ a : A, (f (.of a)).length = r)
    (hsep : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → ∀ a : A, f (.of a) ≠ g (.of a))
    (e : Fin s ≃ F) [Nonempty A] :
    ∃ μ : Measure (ℕ → A),
      μ (infForwardLimitSet (Subsemigroup.closure F)) = 1 ∧
      (∀ (n : ℕ) (w : {w : FreeSemigroup F // w.length = n + 1}) (b : A),
        μ (substCylinder F w.1 b) = ((Fintype.card A : ℝ≥0∞) * (s : ℝ≥0∞) ^ (n + 1))⁻¹) ∧
      ∀ x ∈ infForwardLimitSet (Subsemigroup.closure F),
        μ (infForwardLimitSet (Subsemigroup.closure F) ∩ {x}) = 0 := by
  have instNeFinS : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp (zero_lt_one.trans hs2)
  set Φ := limitCodingMap hr hunif e
  have hΦ_meas : Measurable Φ := measurable_limitCodingMap hr hunif e
  have hΦ_inj : Injective Φ := by
    rintro ⟨a₁, ω₁⟩ ⟨a₂, ω₂⟩ hEq
    have hpair : ∀ n : ℕ,
        ((⟨codeWord e ω₁ n, length_codeWord e ω₁ n⟩ :
          {w : FreeSemigroup F // w.length = n + 1}), a₁) =
        (⟨codeWord e ω₂ n, length_codeWord e ω₂ n⟩, a₂) := fun n ↦ by
      by_contra hne
      have hmem₁ : Φ (a₁, ω₁) ∈ substCylinder F (codeWord e ω₁ n) a₁ :=
        limitCodingMap_mem_substCylinder hr hfirst hunif e a₁ ω₁ n
      have hmem₂ : Φ (a₁, ω₁) ∈ substCylinder F (codeWord e ω₂ n) a₂ := by
        rw [hEq]
        exact limitCodingMap_mem_substCylinder hr hfirst hunif e a₂ ω₂ n
      exact disjoint_left.mp (disjoint_substCylinder_of_ne hfirst hunif hsep hne) hmem₁ hmem₂
    refine Prod.ext (congrArg Prod.snd (hpair 0)) (funext fun n ↦ ?_)
    have hw : codeWord e ω₁ n = codeWord e ω₂ n :=
      congrArg (fun p : {w : FreeSemigroup F // w.length = n + 1} × A ↦ p.1.1) (hpair n)
    have hget := congrArg (fun u ↦ (wordToList u)[n]?) hw
    rw [getElem?_wordToList_codeWord e ω₁ n n (Nat.lt_succ_self n),
      getElem?_wordToList_codeWord e ω₂ n n (Nat.lt_succ_self n)] at hget
    exact e.injective (Option.some.inj hget)
  let Λ : Set (ℕ → A) := infForwardLimitSet (Subsemigroup.closure F)
  have hrange_Φ : range Φ ⊆ Λ := by
    rintro _ ⟨⟨a, ω⟩, rfl⟩
    rw [show Λ = infForwardLimitSetOf (Subsemigroup.closure F) univ by
      dsimp only [Λ]; rw [infForwardLimitSet_def, forwardLimitSet_def, infForwardLimitSetOf_def],
      infForwardLimitSetOf_eq_biUnion]
    refine mem_iUnion₂.mpr ⟨a, mem_univ a,
      mem_infForwardLimitSetOf_singleton_iff_exists_tendsto.mpr
        ⟨fun n ↦ evalSubstWord F (codeWord e ω n),
          fun n ↦ evalSubstWord_mem_closure F _, ?_⟩⟩
    rw [WordExt.tendsto_iff_forall_coord]
    intro k
    filter_upwards [Ici_mem_atTop k] with n hn
    have hk_len : k < (evalSubstWord F (codeWord e ω n) (.of a)).length := by
      rw [length_evalSubstWord_of_length_eq hunif, length_codeWord]
      exact (lt_pow_succ_of_one_lt hr k).trans_le
        (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hn))
    have hcoord_fin : (WordExt.finite (evalSubstWord F (codeWord e ω n) (.of a))).coord k =
        (wordToList (evalSubstWord F (codeWord e ω n) (.of a)))[k]? :=
      Combinatorics.WordExt.coord_finite _ _
    have hcoord_inf : (WordExt.infinite (limitCodingMap hr hunif e (a, ω))).coord k =
        some (limitCodingMap hr hunif e (a, ω) k) :=
      Combinatorics.WordExt.coord_infinite _ _
    dsimp only [Φ]
    rw [Substitution.actExt_ofLetter, hcoord_fin, hcoord_inf,
      List.getElem?_eq_getElem (by rwa [Combinatorics.length_wordToList]),
      limitCodingMap_eq_of_lt hr hfirst hunif e a ω n k hk_len]
  let νA : Measure A := (uniformFintypePMF A).toMeasure
  let νS : Measure (Fin s) := (uniformFintypePMF (Fin s)).toMeasure
  let P : Measure (ℕ → Fin s) := MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ νS
  let ν : Measure (A × (ℕ → Fin s)) := νA.prod P
  let μ : Measure (ℕ → A) := ν.map Φ
  have hP_box : ∀ (n : ℕ) (v : Fin (n + 1) → Fin s),
      P (Set.pi (Finset.range (n + 1))
        (fun m ↦ if hm : m < n + 1 then {v ⟨m, hm⟩} else univ)) =
        ((s : ℝ≥0∞)⁻¹) ^ (n + 1) := fun n v ↦ by
    rw [MeasureTheory.Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
    have hcongr : ∀ m ∈ Finset.range (n + 1),
        νS (if hm : m < n + 1 then {v ⟨m, hm⟩} else univ) = (s : ℝ≥0∞)⁻¹ := fun m hm ↦ by
      have hm_lt : m < n + 1 := Finset.mem_range.mp hm
      simp only [hm_lt, ↓reduceDIte]
      dsimp only [νS]
      rw [uniformFintypePMF_toMeasure_singleton, Fintype.card_fin]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_range]
  have instBorelPi : @BorelSpace (ℕ → A) Pi.topologicalSpace MeasurableSpace.pi :=
    borelSpace_piNatMetricSpace A
  refine ⟨μ, ?_, ?_, ?_⟩
  · have hΛ_meas : MeasurableSet Λ := by
      dsimp only [Λ]
      rw [infForwardLimitSet_def, forwardLimitSet_def, ← infForwardLimitSetOf_def]
      exact (isClosed_infForwardLimitSetOf _ _).measurableSet
    rw [Measure.map_apply hΦ_meas hΛ_meas, preimage_eq_univ_iff.mpr hrange_Φ, measure_univ]
  · intro n w b
    let v : Fin (n + 1) → Fin s := fun i ↦ e.symm ((wordOfFnEquiv F n).symm w i)
    have hmeas_cyl : MeasurableSet (substCylinder F w.1 b) :=
      (isClopen_substCylinder F w.1 b).isOpen.measurableSet
    rw [Measure.map_apply hΦ_meas hmeas_cyl,
      preimage_limitCodingMap_substCylinder hr hfirst hunif hsep e n w b, Measure.prod_prod,
      uniformFintypePMF_toMeasure_singleton, hP_box n v, ← ENNReal.inv_pow,
      ← ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _))]
  · intro x _
    have hν_singleton : ∀ p : A × (ℕ → Fin s), ν {p} = 0 := fun ⟨b, ω⟩ ↦ by
      have hs_enn : (1 : ℝ≥0∞) < s := by norm_cast
      refine nonpos_iff_eq_zero.mp <| ge_of_tendsto
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.mpr hs_enn))
        (Eventually.of_forall fun m ↦ ?_)
      rcases eq_zero_or_pos m with rfl | hm_pos
      · rw [pow_zero]
        exact prob_le_one
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
        let box : Set (ℕ → Fin s) :=
          Set.pi (Finset.range (n + 1)) (fun j ↦ if hj : j < n + 1 then {ω j} else univ)
        have hsub : ({(b, ω)} : Set (A × (ℕ → Fin s))) ⊆ univ ×ˢ box := by
          rintro ⟨a', ω'⟩ hmem
          rcases mem_singleton_iff.mp hmem with ⟨⟩
          refine ⟨trivial, fun j hj ↦ ?_⟩
          have hj_lt : j < n + 1 := Finset.mem_range.mp hj
          simp [hj_lt]
        calc ν {(b, ω)} ≤ ν (univ ×ˢ box) := measure_mono hsub
          _ = νA univ * P box := Measure.prod_prod univ box
          _ = ((s : ℝ≥0∞)⁻¹) ^ (n + 1) := by rw [measure_univ, one_mul, hP_box n fun i ↦ ω i.1]
    refine nonpos_iff_eq_zero.mp ((measure_mono inter_subset_right).trans_eq ?_)
    rw [Measure.map_apply hΦ_meas isClosed_singleton.measurableSet]
    rcases (Φ ⁻¹' {x}).eq_empty_or_nonempty with hemp | ⟨p, hp⟩
    · simp [hemp]
    · have hpre_eq : Φ ⁻¹' {x} = {p} :=
        Subset.antisymm (fun q hq ↦ mem_singleton_iff.mpr <|
          hΦ_inj ((mem_singleton_iff.mp hq).trans (mem_singleton_iff.mp hp).symm))
          (singleton_subset_iff.mpr hp)
      rw [hpre_eq, hν_singleton p]

private lemma le_logDimH_infForwardLimitSet_of_uniform_sep {A : Type*} [Finite A] [Nontrivial A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {F : Set (Substitution A)} (hFfin : F.Finite) {r s : ℕ} (hr : 1 < r) (hs2 : 1 < s)
    (hfirst : ∀ f ∈ F, ∀ a : A, f.firstLetter a = a)
    (hunif : ∀ f ∈ F, ∀ a : A, (f (.of a)).length = r)
    (hsep : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → ∀ a : A, f (.of a) ≠ g (.of a))
    (e : Fin s ≃ F) :
    ENNReal.ofReal (Real.logb r s) ≤
      @MeasureTheory.logDimH (ℕ → A) PiNat.metricSpace.toEMetricSpace
        (infForwardLimitSet (Subsemigroup.closure F)) := by
  classical
  let instFintypeA : Fintype A := Fintype.ofFinite A
  let instMetPi : MetricSpace (ℕ → A) := PiNat.metricSpace
  have instBorelPi : BorelSpace (ℕ → A) := borelSpace_piNatMetricSpace A
  let Λ : Set (ℕ → A) := infForwardLimitSet (Subsemigroup.closure F)
  obtain ⟨μ, hμ_Λ, hμ_cyl, hatom⟩ :=
    exists_uniform_coding_measure hr hs2 hfirst hunif hsep e
  let tReal : ℝ := Real.logb r s
  have hr_gt1 : (1 : ℝ) < r := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < r := zero_lt_one.trans hr_gt1
  have hs_gt1 : (1 : ℝ) < s := by exact_mod_cast hs2
  have hs_rpos : (0 : ℝ) < s := zero_lt_one.trans hs_gt1
  have ht_pos : 0 < tReal := Real.logb_pos hr_gt1 hs_gt1
  let t : ℝ≥0 := ⟨tReal, ht_pos.le⟩
  have ht_coe : (t : ℝ≥0∞) = ENNReal.ofReal (Real.logb r s) :=
    (ENNReal.ofReal_eq_coe_nnreal ht_pos.le).symm
  let c : ℝ := ((r : ℝ) * Real.log 2) ^ tReal / (Fintype.card A : ℝ)
  have hc_pos : 0 < c :=
    div_pos (Real.rpow_pos_of_pos (mul_pos hr_pos (Real.log_pos one_lt_two)) _)
      (Nat.cast_pos.mpr Fintype.card_pos)
  let r₀ : ℝ := (1 / 2 : ℝ) ^ (r ^ 2)
  have hr₀_pos : 0 < r₀ := by positivity
  have hmass := MeasureTheory.le_gaugeHausdorffMeasure_of_measure_le
    (f := MeasureTheory.logHausdorffGauge tReal) (μ := μ) (s := Λ)
    hc_pos hr₀_pos hatom fun U hed_pos hed_le ↦ ?_
  · have hmeas_ne0 : MeasureTheory.logHausdorffMeasure (t : ℝ) Λ ≠ 0 := by
      rw [MeasureTheory.logHausdorffMeasure_def]
      intro hzero
      change MeasureTheory.gaugeHausdorffMeasure
        (MeasureTheory.logHausdorffGauge tReal) Λ = 0 at hzero
      rw [hμ_Λ, hzero, mul_zero] at hmass
      exact one_ne_zero (nonpos_iff_eq_zero.mp hmass)
    rw [← ht_coe]
    exact MeasureTheory.le_logDimH_of_logHausdorffMeasure_ne_zero
      (NNReal.coe_pos.mp ht_pos) hmeas_ne0
  · rcases (Λ ∩ U).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀Λ, hx₀U⟩
    · simp [hemp]
    have hed_top : Metric.ediam U ≠ ⊤ := (hed_le.trans_lt ENNReal.ofReal_lt_top).ne
    set d : ℝ := (Metric.ediam U).toReal
    have hd_pos : 0 < d := ENNReal.toReal_pos hed_pos.ne' hed_top
    have hd_le : d ≤ r₀ := ENNReal.toReal_le_of_le_ofReal hr₀_pos.le hed_le
    have hex_m : ∃ m : ℕ, (1 / 2 : ℝ) ^ (r ^ (m + 1)) ≤ d := by
      have hrpow : Tendsto (fun m : ℕ ↦ r ^ (m + 1)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hr).comp (tendsto_add_atTop_nat 1)
      have h0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (r ^ (m + 1))) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp hrpow
      obtain ⟨m, hm⟩ := (h0.eventually (gt_mem_nhds hd_pos)).exists
      exact ⟨m, hm.le⟩
    classical
    let k : ℕ := Nat.find hex_m
    have hk_spec : (1 / 2 : ℝ) ^ (r ^ (k + 1)) ≤ d := Nat.find_spec hex_m
    have hd_lt_r1 : d < (1 / 2 : ℝ) ^ (r ^ 1) :=
      hd_le.trans_lt (pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num)
        (Nat.pow_lt_pow_right hr (by omega)))
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦
      hd_lt_r1.not_ge (by simpa [k, hk0] using hk_spec)
    let m : ℕ := k - 1
    have hm_eq : m + 1 = k := Nat.sub_add_cancel hk_pos
    have hd_lt_rk : d < (1 / 2 : ℝ) ^ (r ^ k) := by
      have hnot : ¬ (1 / 2 : ℝ) ^ (r ^ (m + 1)) ≤ d := Nat.find_min hex_m (by omega : m < k)
      rw [hm_eq] at hnot
      exact not_le.mp hnot
    rcases mem_iUnion.mp (infForwardLimitSet_subset_iUnion_substCylinder hFfin m hx₀Λ)
      with ⟨w₀, hxw₀⟩
    rcases mem_iUnion.mp hxw₀ with ⟨a₀, hx₀_cyl⟩
    have hsub_cyl : Λ ∩ U ⊆ substCylinder F w₀.1 a₀ := fun y ⟨_, hyU⟩ ↦ by
      rw [mem_substCylinder_iff]
      intro i hi
      have hlen_w₀ : (evalSubstWord F w₀.1 (.of a₀)).length = r ^ k := by
        rw [length_evalSubstWord_of_length_eq hunif, w₀.2, hm_eq]
      have hi_le : i ≤ r ^ k := (hi.trans_eq hlen_w₀).le
      have hdist_le_d : dist y x₀ ≤ d := by
        rw [dist_edist]
        exact ENNReal.toReal_mono hed_top (Metric.edist_le_ediam_of_mem hyU hx₀U)
      rw [PiNat.apply_eq_of_dist_lt (hdist_le_d.trans_lt hd_lt_rk) hi_le]
      exact mem_substCylinder_iff.mp hx₀_cyl i hi
    have hμ_le : μ (Λ ∩ U) ≤ ((Fintype.card A : ℝ≥0∞) * (s : ℝ≥0∞) ^ k)⁻¹ :=
      calc μ (Λ ∩ U) ≤ μ (substCylinder F w₀.1 a₀) := measure_mono hsub_cyl
        _ = ((Fintype.card A : ℝ≥0∞) * (s : ℝ≥0∞) ^ (m + 1))⁻¹ := hμ_cyl m w₀ a₀
        _ = ((Fintype.card A : ℝ≥0∞) * (s : ℝ≥0∞) ^ k)⁻¹ := by rw [hm_eq]
    have hm_ge2 : 2 ≤ r ^ (k + 1) :=
      calc 2 ≤ r ^ 1 := by rw [pow_one]; omega
        _ ≤ r ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos k)
    have hgauge_ge : 1 / (((r : ℝ) * Real.log 2) ^ tReal * (s : ℝ) ^ k) ≤
        MeasureTheory.logHausdorffGauge tReal d := by
      have ha_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (r ^ (k + 1)) := by positivity
      have hmono := MeasureTheory.monotoneOn_logHausdorffGauge ht_pos ha_pos hd_pos hk_spec
      rw [logHausdorffGauge_half_pow hm_ge2] at hmono
      have hden : (((r ^ (k + 1) : ℕ) : ℝ) * Real.log 2) ^ tReal =
          ((r : ℝ) * Real.log 2) ^ tReal * (s : ℝ) ^ k := by
        have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
        calc (((r ^ (k + 1) : ℕ) : ℝ) * Real.log 2) ^ tReal
            = ((r : ℝ) ^ k * ((r : ℝ) * Real.log 2)) ^ tReal := by
              rw [Nat.cast_pow, pow_succ]; ring_nf
          _ = ((r : ℝ) ^ k) ^ tReal * ((r : ℝ) * Real.log 2) ^ tReal :=
              Real.mul_rpow (pow_nonneg hr_pos.le k) (mul_nonneg hr_pos.le hlog2_nn)
          _ = ((r : ℝ) ^ tReal) ^ k * ((r : ℝ) * Real.log 2) ^ tReal := by
              rw [← Real.rpow_natCast (r : ℝ) k, ← Real.rpow_mul hr_pos.le,
                mul_comm (k : ℝ) tReal, Real.rpow_mul hr_pos.le, Real.rpow_natCast]
          _ = ((r : ℝ) * Real.log 2) ^ tReal * (s : ℝ) ^ k := by
              rw [Real.rpow_logb hr_pos hr_gt1.ne' hs_rpos, mul_comm]
      rwa [hden] at hmono
    rw [MeasureTheory.gaugeWeight_eq_ofReal _ hed_pos.ne' hed_top]
    have hprod : ENNReal.ofReal (1 / ((Fintype.card A : ℝ) * (s : ℝ) ^ k)) ≤
        ENNReal.ofReal c * ENNReal.ofReal (MeasureTheory.logHausdorffGauge tReal d) := by
      rw [← ENNReal.ofReal_mul hc_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      calc 1 / ((Fintype.card A : ℝ) * (s : ℝ) ^ k)
          = c * (1 / (((r : ℝ) * Real.log 2) ^ tReal * (s : ℝ) ^ k)) := by
            dsimp [c]
            have hden1 : ((r : ℝ) * Real.log 2) ^ tReal ≠ 0 :=
              (Real.rpow_pos_of_pos (mul_pos hr_pos (Real.log_pos one_lt_two)) _).ne'
            have hden2 : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
            have hden3 : (s : ℝ) ^ k ≠ 0 := pow_ne_zero k hs_rpos.ne'
            field_simp [hden1, hden2, hden3]
        _ ≤ c * MeasureTheory.logHausdorffGauge tReal d :=
            mul_le_mul_of_nonneg_left hgauge_ge hc_pos.le
    have hcast_eq : ((Fintype.card A : ℝ≥0∞) * (s : ℝ≥0∞) ^ k)⁻¹ =
        ENNReal.ofReal (1 / ((Fintype.card A : ℝ) * (s : ℝ) ^ k)) := by
      have hpos_den : 0 < (Fintype.card A : ℝ) * (s : ℝ) ^ k :=
        mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (pow_pos hs_rpos k)
      rw [one_div, ENNReal.ofReal_inv_of_pos hpos_den,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow hs_rpos.le, ENNReal.ofReal_natCast]
    exact hμ_le.trans (hcast_eq.symm ▸ hprod)

/-- Sharpness of the logarithmic Hausdorff dimension bound: over a finite nontrivial alphabet `A`,
for any integers `1 < r` and `0 < s ≤ (Nat.card A) ^ (r - 1)`, there exists a finite nonempty set
`F` of substitutions of length `r` and cardinality `s` whose generated semigroup has forward limit
set of logarithmic Hausdorff dimension `log_r s`. -/
theorem exists_semigroup_logDimH_forwardLimitSet_eq {A : Type*} [Finite A] [Nontrivial A]
    {r s : ℕ} (hr : 1 < r) (hs_pos : 0 < s) (hs_le : s ≤ (Nat.card A) ^ (r - 1)) :
    ∃ F : Set (Substitution A),
      F.Finite ∧ F.Nonempty ∧ substSetLength F = r ∧ Nat.card F = s ∧
        MeasureTheory.logDimH (forwardLimitSet (Subsemigroup.closure F)) =
          ENNReal.ofReal (Real.logb r s) := by
  let instFintypeA : Fintype A := Fintype.ofFinite A
  have hs_le' : s ≤ (Fintype.card A) ^ (r - 1) := by
    rwa [Fintype.card_eq_nat_card]
  let tailEquiv : Fin ((Fintype.card A) ^ (r - 1)) ≃ (Fin (r - 1) → A) :=
    (finCongr (by simp)).trans (Fintype.equivFin (Fin (r - 1) → A)).symm
  let tailMap : Fin s → (Fin (r - 1) → A) := fun i ↦ tailEquiv (Fin.castLE hs_le' i)
  have htail_inj : Injective tailMap :=
    tailEquiv.injective.comp (Fin.castLE_injective hs_le')
  let genWord : Fin s → A → FreeSemigroup A := fun i a ↦
    wordOfList (a :: List.ofFn (tailMap i)) (List.cons_ne_nil _ _)
  let gen : Fin s → Substitution A := fun i ↦ Substitution.ofLetterMap (genWord i)
  have hgen_apply : ∀ (i : Fin s) (a : A), gen i (.of a) = genWord i a := fun i a ↦
    Combinatorics.Substitution.ofLetterMap_apply_of (genWord i) a
  have hgen_first : ∀ (i : Fin s) (a : A), (gen i).firstLetter a = a := fun i a ↦ by
    have hdef : (gen i).firstLetter a = (gen i (.of a)).head :=
      Combinatorics.Substitution.firstLetter_def (gen i) a
    rw [hdef, hgen_apply]
    rfl
  have hgen_len : ∀ (i : Fin s) (a : A), (gen i (.of a)).length = r := fun i a ↦ by
    rw [hgen_apply, Combinatorics.length_wordOfList, List.length_cons, List.length_ofFn]; omega
  have hgen_sep : ∀ {i j : Fin s}, i ≠ j → ∀ a : A, gen i (.of a) ≠ gen j (.of a) :=
    fun {i j} hij a heq ↦ hij <| htail_inj <| List.ofFn_inj.mp <| by
      have hlist : wordToList (genWord i a) = wordToList (genWord j a) := by
        simpa only [hgen_apply] using congrArg wordToList heq
      have hi : wordToList (genWord i a) = a :: List.ofFn (tailMap i) :=
        Combinatorics.wordToList_wordOfList _ _
      have hj : wordToList (genWord j a) = a :: List.ofFn (tailMap j) :=
        Combinatorics.wordToList_wordOfList _ _
      rw [hi, hj] at hlist
      exact (List.cons.inj hlist).2
  have hgen_inj : Injective gen := fun i j hij ↦ by
    by_contra hne
    obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
    exact hgen_sep hne a₀ (by rw [hij])
  have instNeFinS : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs_pos
  let F : Set (Substitution A) := range gen
  have hFfin : F.Finite := finite_range gen
  have hFne : F.Nonempty := range_nonempty gen
  have hfirst_F : ∀ f ∈ F, ∀ a : A, f.firstLetter a = a := by
    rintro _ ⟨i, rfl⟩ a; exact hgen_first i a
  have hunif_F : ∀ f ∈ F, ∀ a : A, (f (.of a)).length = r := by
    rintro _ ⟨i, rfl⟩ a; exact hgen_len i a
  have hsep_F : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → ∀ a : A, f (.of a) ≠ g (.of a) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hfg a
    exact hgen_sep (fun hij ↦ hfg (congrArg gen hij)) a
  have hlen_F : substSetLength F = r := by
    obtain ⟨f, hf, a, hfa⟩ := exists_length_eq_substSetLength hFne
    rw [← hfa, hunif_F f hf a]
  have hcard_F : Nat.card F = s := by
    rw [← Nat.card_congr (Equiv.ofInjective gen hgen_inj), Nat.card_fin]
  refine ⟨F, hFfin, hFne, hlen_F, hcard_F, ?_⟩
  have hupper : MeasureTheory.logDimH (forwardLimitSet (Subsemigroup.closure F)) ≤
      ENNReal.ofReal (Real.logb r s) := by
    simpa only [hlen_F, hcard_F] using
      logDimH_forwardLimitSet_le hFfin hFne (hlen_F.symm ▸ hr)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs_pos) with rfl | hs2
  · simp only [Nat.cast_one, Real.logb_one, ENNReal.ofReal_zero] at hupper ⊢
    exact nonpos_iff_eq_zero.mp hupper
  · refine le_antisymm hupper ?_
    let instTopA : TopologicalSpace A := ⊥
    have instDiscA : DiscreteTopology A := ⟨rfl⟩
    let instMeasA : MeasurableSpace A := ⊤
    have instDiscMeasA : DiscreteMeasurableSpace A := ⟨fun _ ↦ trivial⟩
    let instMetPi : MetricSpace (ℕ → A) := PiNat.metricSpace
    have hiso : Isometry (WordExt.infinite (A := A)) := WordExt.isometry_infinite
    have himg : WordExt.infinite '' infForwardLimitSet (Subsemigroup.closure F) =
        forwardLimitSet (Subsemigroup.closure F) := by
      rw [infForwardLimitSet_def, forwardLimitSet_def, ← infForwardLimitSetOf_def,
        image_infinite_infForwardLimitSetOf]
    rw [← himg, hiso.logDimH_image]
    exact le_logDimH_infForwardLimitSet_of_uniform_sep hFfin hr hs2 hfirst_F hunif_F hsep_F
      (Equiv.ofInjective gen hgen_inj)

end Sharpness

end Papers.arxiv_2305_00078
