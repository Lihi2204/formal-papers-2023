module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ashwin, Andrea Ceni, "Transitions in
   echo index and dependence on input repetitions", arXiv:2309.04728,
   https://arxiv.org/abs/2309.04728v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Min-Max Repetition Subshifts and Run-Counter Markov Kernels

This module formalizes finite words, subshifts of finite type (`k`-step subshifts and minimal
forbidden word sets), min-max repetition subshifts, the two-symbol forbidden-word example, and the
run-counter Markov transition kernel from Sections 1.1 and 2.1 of Ashwin and Ceni
(`arXiv:2309.04728`).

## Main declarations

* `wordSlice`, `AvoidsWords`, `sftOfWords`, `IsMinimalForbiddenSet`, `IsKStepSubshift`, and
  `sftOfWords_isOfFiniteType`: finite contiguous words `u[k, m]` in bi-infinite sequences,
  avoidance subshifts, minimal forbidden sets, `k`-step subshifts, and finite-type presentation.
* `forbiddenMinRep`, `forbiddenMaxRep`, `runLengthForbiddenSet`, `runLengthSubshift`, and
  `runLengthSubshift_isOfFiniteType`: subshifts specified by minimum and maximum symbol repetition
  bounds `mMinus : U → ℕ` and `mPlus : U → WithTop ℕ`.
* `runLengthSubshift_min_run_length`, `runLengthSubshift_max_run_length`,
  `nonSymbolBlock_length_le_of_card_le_two`, `nonSymbolBlock_length_le_one_of_one_le_mMinus`,
  `exists_le_eq_of_card_le_two`, and `exists_le_eq_of_one_le_mMinus`: run-length bounds and
  bounded-gap recurrence to a target symbol `i₀`.
* `fig1ForbiddenSet`, `fig1_runLengthForbiddenSet_eq`, `fig1PeriodicSeq`,
  `fig1PeriodicSeq_mem_runLengthSubshift`, `fig1_runLengthSubshift_nonempty`, and
  `fig1_runLengthSubshift_isSixStep`: the two-symbol example with `m₀⁻ = 3`, `m₀⁺ = ∞`, `m₁⁻ = 4`,
  and `m₁⁺ = 6`.
* `RunCounterState`, `markovKernel`, `markovKernel_nonneg`, `markovKernel_sum_one`, and
  `markovKernel_path_mem_runLengthSubshift`: the finite-state run-counter Markov transition kernel
  for two symbols with repeat probabilities `p₀, p₁ ∈ (0, 1)` and compatibility of positive-weight
  trajectories with `runLengthSubshift`.

## Source correspondence

* `Transitions-in-echo-index.tex`:
  - Section 1.1 (lines 170–183): finite words `u[k, m]`, subshifts of finite type `𝒰_ℬ`, minimal
    forbidden sets, and `k`-step subshifts (`wordSlice`, `AvoidsWords`, `sftOfWords`,
    `IsMinimalForbiddenSet`, `IsKStepSubshift`, `sftOfWords_isOfFiniteType`).
  - Section 2.1 (, lines 230–277): min-max repetition subshifts `𝒰(m⁻, m⁺)`
    (`forbiddenMinRep`, `forbiddenMaxRep`, `runLengthForbiddenSet`, `runLengthSubshift`,
    `runLengthSubshift_min_run_length`, `runLengthSubshift_max_run_length`), the two-symbol
    example in Figure 1 (`fig1ForbiddenSet`, `fig1_runLengthForbiddenSet_eq`, `fig1PeriodicSeq`,
    `fig1_runLengthSubshift_isSixStep`), and the Markov transition process
    `𝒰(m₀±, m₁±, p₀, p₁)` in Figure 2 (`RunCounterState`, `markovKernel`, `markovKernel_nonneg`,
    `markovKernel_sum_one`, `markovKernel_path_mem_runLengthSubshift`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_04728

open SymbolicDynamics.FullShift

/-! ### Finite words and subshifts of finite type -/

section WordsAndSFT

variable {U : Type*}

/-- Finite contiguous word `[u k, u (k + 1), ..., u m]` for `k ≤ m`, and `[]` when `m < k`. -/
def wordSlice (u : ℤ → U) (k m : ℤ) : List U :=
  if k ≤ m then List.ofFn fun i : Fin (m - k + 1).toNat ↦ u (k + i.1) else []

/-- Definitional expansion of `wordSlice`. -/
theorem wordSlice_def (u : ℤ → U) (k m : ℤ) :
    wordSlice u k m =
      if k ≤ m then List.ofFn fun i : Fin (m - k + 1).toNat ↦ u (k + i.1) else [] := rfl

/-- When `m < k`, the word slice `wordSlice u k m` is empty. -/
@[simp]
theorem wordSlice_of_lt (u : ℤ → U) {k m : ℤ} (h : m < k) : wordSlice u k m = [] :=
  ite_eq_right (not_le.mpr h)

/-- The length of `wordSlice u k m` equals `(m - k + 1).toNat`. -/
@[simp, grind =]
theorem length_wordSlice (u : ℤ → U) (k m : ℤ) :
    (wordSlice u k m).length = (m - k + 1).toNat := by
  rw [wordSlice_def]
  split_ifs with h
  · simp
  · simp only [List.length_nil]
    omega

/-- Indexing into `wordSlice u k m` returns `u (k + i)`. -/
@[simp]
theorem wordSlice_getElem (u : ℤ → U) (k m : ℤ) (i : ℕ) (hi : i < (wordSlice u k m).length) :
    (wordSlice u k m)[i] = u (k + i) := by
  have hkm : k ≤ m := by
    rw [length_wordSlice] at hi
    omega
  simp only [wordSlice_def, hkm, ↓reduceIte, List.getElem_ofFn]

/-- Extracting a word slice from `shift g u` shifts the endpoints by `g`. -/
@[simp]
theorem wordSlice_shift (g : ℤ) (u : ℤ → U) (k m : ℤ) :
    wordSlice (shift g u) k m = wordSlice u (g + k) (g + m) := by
  refine List.ext_getElem ?_ fun i h1 h2 ↦ ?_
  · simp only [length_wordSlice]
    congr 1
    omega
  · simp only [wordSlice_getElem, shift_apply]
    congr 1
    omega

/-- A single-index slice `wordSlice u k k` is the singleton list `[u k]`. -/
@[simp]
theorem wordSlice_self (u : ℤ → U) (k : ℤ) : wordSlice u k k = [u k] := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  have hi : i = 0 := by simp at h1; omega
  subst hi
  simp

/-- Characterization of when a non-empty slice `wordSlice u k m` equals `List.replicate n a`. -/
theorem wordSlice_eq_replicate_iff (u : ℤ → U) {k m : ℤ} (hkm : k ≤ m) (n : ℕ) (a : U) :
    wordSlice u k m = List.replicate n a ↔
      n = (m - k + 1).toNat ∧ ∀ t ∈ Set.Icc k m, u t = a := by
  refine ⟨fun h ↦ ?_, fun ⟨hn, hconst⟩ ↦ ?_⟩
  · have hlen : (m - k + 1).toNat = n := by simpa using congrArg List.length h
    refine ⟨hlen.symm, fun t ht ↦ ?_⟩
    have hidx : (t - k).toNat < (wordSlice u k m).length := by
      rw [length_wordSlice]; have := ht.1; have := ht.2; omega
    have hidx' : (t - k).toNat < (List.replicate n a).length := by
      rw [List.length_replicate, ← hlen]
      rw [length_wordSlice] at hidx
      exact hidx
    have hget := congrArg (fun l : List U ↦ l[(t - k).toNat]?) h
    rw [List.getElem?_eq_getElem hidx, wordSlice_getElem,
      List.getElem?_eq_getElem hidx', List.getElem_replicate, Option.some.injEq] at hget
    have htk : k + ↑(t - k).toNat = t := by have := ht.1; omega
    rwa [htk] at hget
  · refine List.ext_getElem ?_ fun i h1 h2 ↦ ?_
    · rw [length_wordSlice, List.length_replicate, hn]
    · rw [wordSlice_getElem, List.getElem_replicate]
      refine hconst (k + i) ⟨by omega, ?_⟩
      rw [length_wordSlice] at h1
      omega

/-- A bi-infinite sequence `u : ℤ → U` avoids a set of forbidden words `ℬ` if no contiguous slice
`wordSlice u k m` (`k ≤ m`) belongs to `ℬ`. -/
def AvoidsWords (ℬ : Set (List U)) (u : ℤ → U) : Prop :=
  ∀ k m : ℤ, k ≤ m → wordSlice u k m ∉ ℬ

/-- Definitional expansion of `AvoidsWords`. -/
theorem avoidsWords_def (ℬ : Set (List U)) (u : ℤ → U) :
    AvoidsWords ℬ u = ∀ k m : ℤ, k ≤ m → wordSlice u k m ∉ ℬ := rfl

/-- Characterization of `AvoidsWords ℬ u`. -/
@[simp, grind =]
theorem avoidsWords_iff {ℬ : Set (List U)} {u : ℤ → U} :
    AvoidsWords ℬ u ↔ ∀ k m : ℤ, k ≤ m → wordSlice u k m ∉ ℬ := Iff.rfl

/-- Avoidance of a word set is invariant under integer shifts. -/
theorem avoidsWords_shift {ℬ : Set (List U)} {u : ℤ → U} (hu : AvoidsWords ℬ u) (g : ℤ) :
    AvoidsWords ℬ (shift g u) := fun k m hkm ↦ by
  rw [wordSlice_shift]
  exact hu (g + k) (g + m) (by omega)

/-- The subshift on `ℤ → U` consisting of all configurations avoiding every word in `ℬ`. -/
def sftOfWords [TopologicalSpace U] [DiscreteTopology U] (ℬ : Set (List U)) : Subshift U ℤ where
  carrier := {u | AvoidsWords ℬ u}
  isClosed := by
    have heq : {u : ℤ → U | AvoidsWords ℬ u} =
        ⋂ (k : ℤ) (m : ℤ) (_ : k ≤ m), {u : ℤ → U | wordSlice u k m ∉ ℬ} := by
      ext u; simp [AvoidsWords]
    rw [heq]
    refine isClosed_iInter fun k ↦ isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦ ?_
    rw [← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.mpr fun u hu ↦ ?_
    refine Filter.mem_of_superset
      ((isOpen_cylinder (Finset.Icc k m) u).mem_nhds fun _ _ ↦ rfl) fun v hv ↦ ?_
    have hslice : wordSlice v k m = wordSlice u k m := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      rw [wordSlice_getElem, wordSlice_getElem]
      rw [length_wordSlice] at hi
      exact hv (k + i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hu
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, hslice]
    exact hu
  mapsTo g _ hu := avoidsWords_shift hu g

/-- Definitional expansion of `sftOfWords`. -/
theorem sftOfWords_def [TopologicalSpace U] [DiscreteTopology U] (ℬ : Set (List U)) :
    (sftOfWords ℬ : Set (ℤ → U)) = {u | AvoidsWords ℬ u} := rfl

/-- Membership in `sftOfWords ℬ` coincides with `AvoidsWords ℬ`. -/
@[simp, grind =]
theorem mem_sftOfWords_iff [TopologicalSpace U] [DiscreteTopology U]
    {ℬ : Set (List U)} {u : ℤ → U} :
    u ∈ sftOfWords ℬ ↔ AvoidsWords ℬ u := Iff.rfl

/-- Enlarging the forbidden word set shrinks the resulting subshift. -/
theorem sftOfWords_anti [TopologicalSpace U] [DiscreteTopology U]
    {ℬ₁ ℬ₂ : Set (List U)} (h : ℬ₁ ⊆ ℬ₂) :
    sftOfWords ℬ₂ ≤ sftOfWords ℬ₁ := fun _ hu k m hkm hmem ↦ hu k m hkm (h hmem)

/-- Forbidding a union of word sets yields the intersection of the corresponding subshifts. -/
@[simp]
theorem sftOfWords_union [TopologicalSpace U] [DiscreteTopology U] (ℬ₁ ℬ₂ : Set (List U)) :
    sftOfWords (ℬ₁ ∪ ℬ₂) = sftOfWords ℬ₁ ⊓ sftOfWords ℬ₂ := by
  ext u
  simp only [mem_sftOfWords_iff, avoidsWords_iff, Set.mem_union, not_or, Subshift.mem_inf]
  exact ⟨fun h ↦ ⟨fun k m hkm ↦ (h k m hkm).1, fun k m hkm ↦ (h k m hkm).2⟩,
    fun h k m hkm ↦ ⟨h.1 k m hkm, h.2 k m hkm⟩⟩

/-- A forbidden word set `ℬ` is minimal if no proper subset `ℬ' ⊂ ℬ` defines the same subshift. -/
def IsMinimalForbiddenSet [TopologicalSpace U] [DiscreteTopology U] (ℬ : Set (List U)) : Prop :=
  ∀ ℬ', ℬ' ⊂ ℬ → sftOfWords ℬ' ≠ sftOfWords ℬ

/-- Definitional expansion of `IsMinimalForbiddenSet`. -/
theorem isMinimalForbiddenSet_def [TopologicalSpace U] [DiscreteTopology U] (ℬ : Set (List U)) :
    IsMinimalForbiddenSet ℬ = ∀ ℬ', ℬ' ⊂ ℬ → sftOfWords ℬ' ≠ sftOfWords ℬ := rfl

/-- Characterization of `IsMinimalForbiddenSet`. -/
@[simp, grind =]
theorem isMinimalForbiddenSet_iff [TopologicalSpace U] [DiscreteTopology U] {ℬ : Set (List U)} :
    IsMinimalForbiddenSet ℬ ↔ ∀ ℬ', ℬ' ⊂ ℬ → sftOfWords ℬ' ≠ sftOfWords ℬ := Iff.rfl

/-- A subshift `𝒱` on `ℤ → U` is a `k`-step subshift if it is presented by a set of forbidden
words each of length at most `k + 1`. -/
def IsKStepSubshift [TopologicalSpace U] [DiscreteTopology U]
    (k : ℕ) (𝒱 : Subshift U ℤ) : Prop :=
  ∃ ℬ : Set (List U), (∀ w ∈ ℬ, w.length ≤ k + 1) ∧ sftOfWords ℬ = 𝒱

/-- Definitional expansion of `IsKStepSubshift`. -/
theorem isKStepSubshift_def [TopologicalSpace U] [DiscreteTopology U]
    (k : ℕ) (𝒱 : Subshift U ℤ) :
    IsKStepSubshift k 𝒱 =
      ∃ ℬ : Set (List U), (∀ w ∈ ℬ, w.length ≤ k + 1) ∧ sftOfWords ℬ = 𝒱 := rfl

/-- Characterization of `IsKStepSubshift`. -/
@[simp, grind =]
theorem isKStepSubshift_iff [TopologicalSpace U] [DiscreteTopology U]
    {k : ℕ} {𝒱 : Subshift U ℤ} :
    IsKStepSubshift k 𝒱 ↔
      ∃ ℬ : Set (List U), (∀ w ∈ ℬ, w.length ≤ k + 1) ∧ sftOfWords ℬ = 𝒱 := Iff.rfl

private noncomputable def wordToPattern [Inhabited U] (w : List U) : Pattern U ℤ := by
  classical
  exact
    { config := fun g ↦ if h : 0 ≤ g ∧ g.toNat < w.length then w[g.toNat] else default
      support := Finset.Ico (0 : ℤ) (w.length : ℤ)
      condition := fun g hg ↦ by
        simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hg
        exact dite_eq_right (by omega) }

private theorem occursInAt_wordToPattern_iff [Inhabited U] {w : List U} (hw : w ≠ [])
    (u : ℤ → U) (k : ℤ) :
    (wordToPattern w).occursInAt u k ↔ wordSlice u k (k + w.length - 1) = w := by
  have hwlen : 1 ≤ w.length := List.length_pos_iff.mpr hw
  rw [Pattern.occursInAt_iff]
  refine ⟨fun h ↦ List.ext_getElem (by rw [length_wordSlice]; omega) fun i hi _ ↦ ?_,
    fun h j hj ↦ ?_⟩
  · have hi' : i < w.length := by rw [length_wordSlice] at hi; omega
    rw [wordSlice_getElem]
    have hmem : (i : ℤ) ∈ (wordToPattern w).support := by
      change (i : ℤ) ∈ Finset.Ico (0 : ℤ) (w.length : ℤ)
      rw [Finset.mem_Ico]; omega
    have hj := h (i : ℤ) hmem
    have hcfg : (wordToPattern w).config (i : ℤ) = w[i] := by
      change (if h' : 0 ≤ (i : ℤ) ∧ (i : ℤ).toNat < w.length then w[(i : ℤ).toNat] else default) =
        w[i]
      rw [dite_eq_left ⟨by omega, by simpa using hi'⟩]
      simp
    rwa [hcfg] at hj
  · change j ∈ Finset.Ico (0 : ℤ) (w.length : ℤ) at hj
    rw [Finset.mem_Ico] at hj
    have hidx : j.toNat < (wordSlice u k (k + w.length - 1)).length := by
      rw [length_wordSlice]; omega
    have hget := congrArg (fun l : List U ↦ l[j.toNat]?) h
    rw [List.getElem?_eq_getElem hidx, wordSlice_getElem,
      List.getElem?_eq_getElem (by omega), Option.some.injEq] at hget
    have hkj : k + ↑j.toNat = k + j := by omega
    have hcfg : (wordToPattern w).config j = w[j.toNat] := by
      change (if h' : 0 ≤ j ∧ j.toNat < w.length then w[j.toNat] else default) = w[j.toNat]
      exact dite_eq_left ⟨hj.1, by omega⟩
    rw [hkj] at hget
    rw [hget, hcfg]

/-- Over a discrete inhabited alphabet, any subshift defined by a finite set of forbidden words
is a subshift of finite type in the sense of `Subshift.IsOfFiniteType`. -/
theorem sftOfWords_isOfFiniteType [Inhabited U] [TopologicalSpace U] [DiscreteTopology U]
    {ℬ : Set (List U)} (hℬ : ℬ.Finite) :
    (sftOfWords ℬ).IsOfFiniteType := by
  have hfin : (wordToPattern '' {w ∈ ℬ | w ≠ []}).Finite :=
    (hℬ.subset fun _ h ↦ (Set.mem_ofPred_eq.mp h).1).image wordToPattern
  refine ⟨hfin.toFinset, ?_⟩
  rw [hfin.coe_toFinset]
  ext u
  simp only [mem_sftOfWords_iff, avoidsWords_iff, Subshift.mem_ofForbidden_iff, Set.mem_image,
    Set.mem_ofPred_eq, forall_exists_index, and_imp]
  refine ⟨fun h p w hwB hwne hp k hoc ↦ ?_, fun h k m hkm hmem ↦ ?_⟩
  · subst hp
    have hwlen : 1 ≤ w.length := List.length_pos_iff.mpr hwne
    rw [occursInAt_wordToPattern_iff hwne] at hoc
    exact h k (k + w.length - 1) (by omega) (by rwa [hoc])
  · have hwne : wordSlice u k m ≠ [] := by
      intro hemp
      have := congrArg List.length hemp
      rw [length_wordSlice, List.length_nil] at this
      omega
    have hkm' : k + (wordSlice u k m).length - 1 = m := by rw [length_wordSlice]; omega
    exact h (wordToPattern (wordSlice u k m)) (wordSlice u k m) hmem hwne rfl k
      ((occursInAt_wordToPattern_iff hwne u k).mpr (by rw [hkm']))

end WordsAndSFT

/-! ### Min-max repetition subshifts -/

section MinMaxSubshifts

variable {U : Type*}

/-- Forbidden words enforcing minimum repetition `mMinus` of symbol `i`: all words
`[j] ++ List.replicate m i ++ [k]` with `1 ≤ m < mMinus` and `j, k ≠ i`. -/
def forbiddenMinRep (i : U) (mMinus : ℕ) : Set (List U) :=
  {w | ∃ (m : ℕ) (j k : U), 1 ≤ m ∧ m < mMinus ∧ j ≠ i ∧ k ≠ i ∧
    w = [j] ++ List.replicate m i ++ [k]}

/-- Definitional expansion of `forbiddenMinRep`. -/
theorem forbiddenMinRep_def (i : U) (mMinus : ℕ) :
    forbiddenMinRep i mMinus =
      {w | ∃ (m : ℕ) (j k : U), 1 ≤ m ∧ m < mMinus ∧ j ≠ i ∧ k ≠ i ∧
        w = [j] ++ List.replicate m i ++ [k]} := rfl

/-- Membership characterization for `forbiddenMinRep`. -/
@[simp, grind =]
theorem mem_forbiddenMinRep_iff {i : U} {mMinus : ℕ} {w : List U} :
    w ∈ forbiddenMinRep i mMinus ↔
      ∃ (m : ℕ) (j k : U), 1 ≤ m ∧ m < mMinus ∧ j ≠ i ∧ k ≠ i ∧
        w = [j] ++ List.replicate m i ++ [k] := Iff.rfl

/-- Forbidden words enforcing maximum repetition `mPlus` of symbol `i`: empty when `mPlus = ⊤`,
and `{List.replicate (n + 1) i}` when `mPlus = (n : ℕ)`. -/
def forbiddenMaxRep (i : U) (mPlus : WithTop ℕ) : Set (List U) :=
  match mPlus with
  | ⊤ => ∅
  | (n : ℕ) => {List.replicate (n + 1) i}

/-- Definitional expansion of `forbiddenMaxRep`. -/
theorem forbiddenMaxRep_def (i : U) (mPlus : WithTop ℕ) :
    forbiddenMaxRep i mPlus =
      match mPlus with
      | ⊤ => ∅
      | (n : ℕ) => {List.replicate (n + 1) i} := rfl

/-- When `mPlus = ⊤`, `forbiddenMaxRep i ⊤` is empty. -/
@[simp]
theorem forbiddenMaxRep_top (i : U) : forbiddenMaxRep i ⊤ = ∅ := rfl

/-- When `mPlus = (n : ℕ)`, `forbiddenMaxRep i n` is `{List.replicate (n + 1) i}`. -/
@[simp]
theorem forbiddenMaxRep_coe (i : U) (n : ℕ) :
    forbiddenMaxRep i (n : WithTop ℕ) = {List.replicate (n + 1) i} := rfl

/-- The union of all minimum and maximum repetition forbidden words across all symbols `i : U`. -/
def runLengthForbiddenSet (mMinus : U → ℕ) (mPlus : U → WithTop ℕ) : Set (List U) :=
  ⋃ i : U, forbiddenMinRep i (mMinus i) ∪ forbiddenMaxRep i (mPlus i)

/-- Definitional expansion of `runLengthForbiddenSet`. -/
theorem runLengthForbiddenSet_def (mMinus : U → ℕ) (mPlus : U → WithTop ℕ) :
    runLengthForbiddenSet mMinus mPlus =
      ⋃ i : U, forbiddenMinRep i (mMinus i) ∪ forbiddenMaxRep i (mPlus i) := rfl

/-- Membership characterization for `runLengthForbiddenSet`. -/
@[simp, grind =]
theorem mem_runLengthForbiddenSet_iff {mMinus : U → ℕ} {mPlus : U → WithTop ℕ} {w : List U} :
    w ∈ runLengthForbiddenSet mMinus mPlus ↔
      ∃ i : U, w ∈ forbiddenMinRep i (mMinus i) ∨ w ∈ forbiddenMaxRep i (mPlus i) := by
  simp [runLengthForbiddenSet]

/-- Over a finite alphabet `U`, `runLengthForbiddenSet mMinus mPlus` is finite. -/
theorem finite_runLengthForbiddenSet [Finite U] (mMinus : U → ℕ) (mPlus : U → WithTop ℕ) :
    (runLengthForbiddenSet mMinus mPlus).Finite := by
  cases nonempty_fintype U
  refine Set.finite_iUnion fun i ↦ Set.Finite.union ?_ ?_
  · let S : Finset (ℕ × U × U) := Finset.range (mMinus i) ×ˢ Finset.univ ×ˢ Finset.univ
    have hsub : forbiddenMinRep i (mMinus i) ⊆
        (fun t : ℕ × U × U ↦ [t.2.1] ++ List.replicate t.1 i ++ [t.2.2]) '' (↑S : Set _) := by
      rintro w ⟨m, j, k, _, hm, _, _, rfl⟩
      exact ⟨(m, j, k), by simp [S, hm], rfl⟩
    exact (S.finite_toSet.image _).subset hsub
  · cases mPlus i with
    | top => exact Set.finite_empty
    | coe n => exact Set.finite_singleton _

/-- The min-max repetition subshift `𝒰(m⁻, m⁺)` on `ℤ → U`. -/
def runLengthSubshift [TopologicalSpace U] [DiscreteTopology U]
    (mMinus : U → ℕ) (mPlus : U → WithTop ℕ) : Subshift U ℤ :=
  sftOfWords (runLengthForbiddenSet mMinus mPlus)

/-- Definitional expansion of `runLengthSubshift`. -/
theorem runLengthSubshift_def [TopologicalSpace U] [DiscreteTopology U]
    (mMinus : U → ℕ) (mPlus : U → WithTop ℕ) :
    runLengthSubshift mMinus mPlus = sftOfWords (runLengthForbiddenSet mMinus mPlus) := rfl

/-- Membership characterization for `runLengthSubshift`. -/
@[simp, grind =]
theorem mem_runLengthSubshift_iff [TopologicalSpace U] [DiscreteTopology U]
    {mMinus : U → ℕ} {mPlus : U → WithTop ℕ} {u : ℤ → U} :
    u ∈ runLengthSubshift mMinus mPlus ↔ AvoidsWords (runLengthForbiddenSet mMinus mPlus) u :=
  Iff.rfl

/-- Over a finite inhabited discrete alphabet, `runLengthSubshift mMinus mPlus` is an SFT. -/
theorem runLengthSubshift_isOfFiniteType [Finite U] [Inhabited U]
    [TopologicalSpace U] [DiscreteTopology U] (mMinus : U → ℕ) (mPlus : U → WithTop ℕ) :
    (runLengthSubshift mMinus mPlus).IsOfFiniteType :=
  sftOfWords_isOfFiniteType (finite_runLengthForbiddenSet mMinus mPlus)

/-- **Minimum run-length bound**: in any sequence `u ∈ runLengthSubshift mMinus mPlus`, every
maximal finite constant-`i` run `u[a, b]` has length `(b - a + 1).toNat ≥ mMinus i`. -/
theorem runLengthSubshift_min_run_length [TopologicalSpace U] [DiscreteTopology U]
    {mMinus : U → ℕ} {mPlus : U → WithTop ℕ} {u : ℤ → U}
    (hu : u ∈ runLengthSubshift mMinus mPlus) {i : U} {a b : ℤ} (hab : a ≤ b)
    (hconst : ∀ t ∈ Set.Icc a b, u t = i) (hleft : u (a - 1) ≠ i) (hright : u (b + 1) ≠ i) :
    mMinus i ≤ (b - a + 1).toNat := by
  by_contra hlt
  push Not at hlt
  set m := (b - a + 1).toNat
  have hm1 : 1 ≤ m := by omega
  have hword : wordSlice u (a - 1) (b + 1) = [u (a - 1)] ++ List.replicate m i ++ [u (b + 1)] := by
    refine List.ext_getElem ?_ fun r hr _ ↦ ?_
    · rw [length_wordSlice]
      simp only [List.length_append, List.length_singleton, List.length_replicate]
      omega
    · rw [wordSlice_getElem]
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · rcases eq_or_ne r (m + 1) with rfl | hrm
        · rw [List.getElem_append_right (by simp)]
          simp only [List.length_append, List.length_singleton, List.length_replicate,
            List.getElem_singleton]
          congr 1
          omega
        · rw [length_wordSlice] at hr
          have hr_lt : r < ([u (a - 1)] ++ List.replicate m i).length := by simp; omega
          obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
          have hget_l := List.getElem_append_left (as := [u (a - 1)] ++ List.replicate m i)
            (bs := [u (b + 1)]) hr_lt (h' := by simp; omega)
          rw [hget_l]
          simp only [List.cons_append, List.nil_append, List.getElem_cons_succ,
            List.getElem_replicate]
          refine hconst (a - 1 + (r' + 1 : ℕ)) ⟨by omega, by omega⟩
  exact hu (a - 1) (b + 1) (by omega)
    (mem_runLengthForbiddenSet_iff.mpr
      ⟨i, Or.inl ⟨m, u (a - 1), u (b + 1), hm1, hlt, hleft, hright, hword⟩⟩)

/-- **Maximum run-length bound**: in any sequence `u ∈ runLengthSubshift mMinus mPlus`, every
constant-`i` block `u[a, b]` has length `(b - a + 1).toNat ≤ mPlus i`. -/
theorem runLengthSubshift_max_run_length [TopologicalSpace U] [DiscreteTopology U]
    {mMinus : U → ℕ} {mPlus : U → WithTop ℕ} {u : ℤ → U}
    (hu : u ∈ runLengthSubshift mMinus mPlus) {i : U} {a b : ℤ} (hab : a ≤ b)
    (hconst : ∀ t ∈ Set.Icc a b, u t = i) :
    ((b - a + 1).toNat : WithTop ℕ) ≤ mPlus i := by
  cases hm : mPlus i with
  | top => exact le_top
  | coe n =>
    suffices (b - a + 1).toNat ≤ n from WithTop.coe_le_coe.mpr this
    by_contra hgt
    push Not at hgt
    have hsub : wordSlice u a (a + n) = List.replicate (n + 1) i := by
      rw [wordSlice_eq_replicate_iff u (by omega)]
      refine ⟨by omega, fun t ht ↦ hconst t ⟨ht.1, ?_⟩⟩
      have := ht.2
      omega
    have hforb : wordSlice u a (a + n) ∈ runLengthForbiddenSet mMinus mPlus := by
      rw [mem_runLengthForbiddenSet_iff]
      refine ⟨i, Or.inr ?_⟩
      rw [hm]
      change wordSlice u a (a + n) ∈ ({List.replicate (n + 1) i} : Set (List U))
      exact Set.mem_singleton_iff.mpr hsub
    exact hu a (a + n) (by omega) hforb

/-! ### Bounded-gap recurrence to a target symbol -/

section BoundedGap

/-- Maximum finite upper bound `mPlus j` across all symbols `j ≠ i₀`. -/
noncomputable def maxOtherRep [Fintype U] (i₀ : U) (mPlus : U → WithTop ℕ) : ℕ := by
  classical
  exact Finset.univ.sup fun j : U ↦ if j = i₀ then 0 else (mPlus j).untopD 0

/-- Definitional expansion of `maxOtherRep`. -/
theorem maxOtherRep_def [Fintype U] (i₀ : U) (mPlus : U → WithTop ℕ) :
    maxOtherRep i₀ mPlus = by
      classical
      exact Finset.univ.sup fun j : U ↦ if j = i₀ then 0 else (mPlus j).untopD 0 := rfl

private theorem le_maxOtherRep [Fintype U] {i₀ j : U}
    {mPlus : U → WithTop ℕ} (hj : j ≠ i₀) {B : ℕ} (hB : mPlus j ≤ (B : WithTop ℕ)) :
    ∀ n : ℕ, (n : WithTop ℕ) ≤ mPlus j → n ≤ maxOtherRep i₀ mPlus := by
  classical
  intro n hn
  cases hm : mPlus j with
  | top =>
    rw [hm] at hB
    cases hB
  | coe m =>
    rw [hm] at hn
    have hn' : n ≤ m := WithTop.coe_le_coe.mp hn
    have hsup : (if j = i₀ then 0 else (mPlus j).untopD 0) ≤ maxOtherRep i₀ mPlus := by
      rw [maxOtherRep_def]
      exact Finset.le_sup (f := fun k : U ↦ if k = i₀ then 0 else (mPlus k).untopD 0)
        (Finset.mem_univ j)
    rw [ite_eq_right hj, hm, WithTop.untopD_coe] at hsup
    exact hn'.trans hsup

/-- On an alphabet of size at most `2` where every `j ≠ i₀` has a finite maximum repetition bound,
any contiguous block of non-`i₀` symbols has length at most `(Fintype.card U - 1) * B_max`. -/
theorem nonSymbolBlock_length_le_of_card_le_two [Fintype U]
    [TopologicalSpace U] [DiscreteTopology U] {mMinus : U → ℕ} {mPlus : U → WithTop ℕ}
    (hcard : Fintype.card U ≤ 2) {i₀ : U} (hbnd : ∀ j ≠ i₀, ∃ B : ℕ, mPlus j ≤ (B : WithTop ℕ))
    {u : ℤ → U} (hu : u ∈ runLengthSubshift mMinus mPlus) {a b : ℤ} (hab : a ≤ b)
    (havoid : ∀ t ∈ Set.Icc a b, u t ≠ i₀) :
    (b - a + 1).toNat ≤ (Fintype.card U - 1) * maxOtherRep i₀ mPlus := by
  have ha_ne : u a ≠ i₀ := havoid a ⟨le_rfl, hab⟩
  have hconst : ∀ t ∈ Set.Icc a b, u t = u a := by
    intro t ht
    by_contra hne
    have ht_ne : u t ≠ i₀ := havoid t ht
    have hinj : Function.Injective ![i₀, u a, u t] := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;>
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk] at hxy <;>
        first | rfl | exact absurd hxy ha_ne | exact absurd hxy ha_ne.symm |
          exact absurd hxy ht_ne | exact absurd hxy ht_ne.symm |
          exact absurd hxy hne | exact absurd hxy (Ne.symm hne)
    have h3 : 3 ≤ Fintype.card U := by simpa using Fintype.card_le_of_injective _ hinj
    omega
  obtain ⟨B, hB⟩ := hbnd (u a) ha_ne
  have hlen : (b - a + 1).toNat ≤ maxOtherRep i₀ mPlus :=
    le_maxOtherRep ha_ne hB _ (runLengthSubshift_max_run_length hu hab hconst)
  have hinj2 : Function.Injective ![i₀, u a] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;>
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.zero_eta, Fin.mk_one, Fin.isValue] at hxy <;>
      first | rfl | exact absurd hxy ha_ne | exact absurd hxy ha_ne.symm
  have h2 : 2 ≤ Fintype.card U := by simpa using Fintype.card_le_of_injective _ hinj2
  have hcard_eq : Fintype.card U = 2 := by omega
  rw [hcard_eq]
  simpa using hlen

/-- On an alphabet of size at most `2` where every `j ≠ i₀` has a finite maximum repetition bound,
for every `K : ℤ` there exists `k ≤ K` with `u k = i₀`. -/
theorem exists_le_eq_of_card_le_two [Fintype U]
    [TopologicalSpace U] [DiscreteTopology U] {mMinus : U → ℕ} {mPlus : U → WithTop ℕ}
    (hcard : Fintype.card U ≤ 2) {i₀ : U} (hbnd : ∀ j ≠ i₀, ∃ B : ℕ, mPlus j ≤ (B : WithTop ℕ))
    {u : ℤ → U} (hu : u ∈ runLengthSubshift mMinus mPlus) (K : ℤ) :
    ∃ k : ℤ, k ≤ K ∧ u k = i₀ := by
  by_contra hno
  push Not at hno
  set L : ℤ := ↑((Fintype.card U - 1) * maxOtherRep i₀ mPlus)
  have hlen := nonSymbolBlock_length_le_of_card_le_two hcard hbnd hu (a := K - L) (b := K)
    (by omega) fun t ht ↦ hno t ht.2
  omega

end BoundedGap

/-! ### Two-symbol example (Figure 1) -/

section Fig1Example

/-- The six-word forbidden set `{010, 0110, 01110, 1111111, 101, 1001}` on `Fin 2`. -/
def fig1ForbiddenSet : Set (List (Fin 2)) :=
  {([0, 1, 0] : List (Fin 2)), [0, 1, 1, 0], [0, 1, 1, 1, 0],
    [1, 1, 1, 1, 1, 1, 1], [1, 0, 1], [1, 0, 0, 1]}

/-- Definitional expansion of `fig1ForbiddenSet`. -/
theorem fig1ForbiddenSet_def :
    fig1ForbiddenSet =
      {([0, 1, 0] : List (Fin 2)), [0, 1, 1, 0], [0, 1, 1, 1, 0],
        [1, 1, 1, 1, 1, 1, 1], [1, 0, 1], [1, 0, 0, 1]} := rfl

/-- For `mMinus = ![3, 4]` and `mPlus = ![⊤, 6]` on `Fin 2`, `runLengthForbiddenSet` coincides
with `fig1ForbiddenSet`. -/
theorem fig1_runLengthForbiddenSet_eq :
    runLengthForbiddenSet (![3, 4] : Fin 2 → ℕ) (![⊤, (6 : WithTop ℕ)] : Fin 2 → WithTop ℕ) =
      fig1ForbiddenSet := by
  ext w
  rw [mem_runLengthForbiddenSet_iff]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · rcases hi with ⟨m, j, k, hm1, hm3, hj, hk, rfl⟩ | hmax
      · fin_cases j <;> fin_cases k <;> simp at hj hk hm3
        rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl <;> simp [fig1ForbiddenSet]
      · simp at hmax
    · rcases hi with ⟨m, j, k, hm1, hm4, hj, hk, rfl⟩ | hmax
      · fin_cases j <;> fin_cases k <;> simp at hj hk hm4
        rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl <;>
          simp [fig1ForbiddenSet]
      · change w ∈ forbiddenMaxRep 1 (6 : ℕ) at hmax
        rw [forbiddenMaxRep_coe, Set.mem_singleton_iff] at hmax
        subst hmax
        simp [fig1ForbiddenSet]
  · intro hw
    simp only [fig1ForbiddenSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, Or.inl ⟨1, 0, 0, by decide, by decide, by decide, by decide, rfl⟩⟩
    · exact ⟨1, Or.inl ⟨2, 0, 0, by decide, by decide, by decide, by decide, rfl⟩⟩
    · exact ⟨1, Or.inl ⟨3, 0, 0, by decide, by decide, by decide, by decide, rfl⟩⟩
    · exact ⟨1, Or.inr rfl⟩
    · exact ⟨0, Or.inl ⟨1, 1, 1, by decide, by decide, by decide, by decide, rfl⟩⟩
    · exact ⟨0, Or.inl ⟨2, 1, 1, by decide, by decide, by decide, by decide, rfl⟩⟩

/-- The period-`7` sequence `(0, 0, 0, 1, 1, 1, 1)^∞` on `ℤ → Fin 2`. -/
def fig1PeriodicSeq (n : ℤ) : Fin 2 :=
  if n % 7 < 3 then 0 else 1

/-- Definitional expansion of `fig1PeriodicSeq`. -/
theorem fig1PeriodicSeq_def (n : ℤ) :
    fig1PeriodicSeq n = if n % 7 < 3 then 0 else 1 := rfl

private theorem wordSlice_fig1PeriodicSeq_notMem (k : ℤ) (len : ℕ) (hlen1 : 1 ≤ len)
    (hlen7 : len ≤ 7) :
    wordSlice fig1PeriodicSeq k (k + len - 1) ∉ fig1ForbiddenSet := by
  have hk0 : 0 ≤ k % 7 ∧ k % 7 < 7 :=
    ⟨Int.emod_nonneg k (by decide), Int.emod_lt_of_pos k (by decide)⟩
  have hred : wordSlice fig1PeriodicSeq k (k + len - 1) =
      wordSlice fig1PeriodicSeq (k % 7) (k % 7 + len - 1) := by
    refine List.ext_getElem (by simp only [length_wordSlice]; congr 1; omega) fun i hi _ ↦ ?_
    rw [wordSlice_getElem, wordSlice_getElem]
    simp only [fig1PeriodicSeq_def]
    congr 1
    have hmod : (k + ↑i) % 7 = (k % 7 + ↑i) % 7 := by omega
    rw [hmod]
  rw [hred]
  set r := k % 7
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6) with
    h | h | h | h | h | h | h <;> rw [h] <;>
    rcases (by omega : len = 1 ∨ len = 2 ∨ len = 3 ∨ len = 4 ∨ len = 5 ∨ len = 6 ∨ len = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [fig1ForbiddenSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      decide

/-- The periodic sequence `(0, 0, 0, 1, 1, 1, 1)^∞` belongs to the Figure 1 min-max subshift. -/
theorem fig1PeriodicSeq_mem_runLengthSubshift :
    fig1PeriodicSeq ∈
      runLengthSubshift (![3, 4] : Fin 2 → ℕ) (![⊤, (6 : WithTop ℕ)] : Fin 2 → WithTop ℕ) := by
  rw [mem_runLengthSubshift_iff, fig1_runLengthForbiddenSet_eq]
  intro k m hkm hmem
  have hlen : (wordSlice fig1PeriodicSeq k m).length ≤ 7 := by
    simp only [fig1ForbiddenSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h | h | h | h <;> rw [h] <;> simp
  rw [length_wordSlice] at hlen
  set len := (m - k + 1).toNat
  have hm_eq : m = k + len - 1 := by omega
  rw [hm_eq] at hmem
  exact wordSlice_fig1PeriodicSeq_notMem k len (by omega) hlen hmem

/-- The Figure 1 min-max repetition subshift is nonempty. -/
theorem fig1_runLengthSubshift_nonempty :
    (runLengthSubshift (![3, 4] : Fin 2 → ℕ)
      (![⊤, (6 : WithTop ℕ)] : Fin 2 → WithTop ℕ) : Set (ℤ → Fin 2)).Nonempty :=
  ⟨fig1PeriodicSeq, fig1PeriodicSeq_mem_runLengthSubshift⟩

/-- The Figure 1 min-max repetition subshift is a `6`-step subshift. -/
theorem fig1_runLengthSubshift_isSixStep :
    IsKStepSubshift 6
      (runLengthSubshift (![3, 4] : Fin 2 → ℕ)
        (![⊤, (6 : WithTop ℕ)] : Fin 2 → WithTop ℕ)) := by
  refine ⟨fig1ForbiddenSet, fun w hw ↦ ?_, ?_⟩
  · simp only [fig1ForbiddenSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [runLengthSubshift_def, fig1_runLengthForbiddenSet_eq]

end Fig1Example

/-! ### Run-counter Markov transition kernel (Figure 2) -/

section RunCounterMarkov

/-- Maximum counter state for symbol `i` with minimum repetition `mMinus` and maximum `mPlus`:
equals `n` when `mPlus = (n : ℕ)`, and `mMinus` when `mPlus = ⊤` (where further repeats
self-loop). -/
def stateCap (mMinus : ℕ) (mPlus : WithTop ℕ) : ℕ :=
  mPlus.getD mMinus

/-- Definitional expansion of `stateCap`. -/
theorem stateCap_def (mMinus : ℕ) (mPlus : WithTop ℕ) :
    stateCap mMinus mPlus = mPlus.getD mMinus := rfl

/-- When `mPlus = ⊤`, `stateCap mMinus ⊤ = mMinus`. -/
@[simp]
theorem stateCap_top (mMinus : ℕ) : stateCap mMinus ⊤ = mMinus := rfl

/-- When `mPlus = (n : ℕ)`, `stateCap mMinus n = n`. -/
@[simp]
theorem stateCap_coe (mMinus n : ℕ) : stateCap mMinus (n : WithTop ℕ) = n := rfl

/-- State of the two-symbol run-counter Markov chain recording the current symbol `sym : Fin 2`
and the capped current run length `count`. -/
structure RunCounterState (m0Min m1Min : ℕ) (m0Max m1Max : WithTop ℕ) where
  /-- Current symbol in `{0, 1}`. -/
  sym : Fin 2
  /-- Current run length (capped at `mᵢ⁻` when `mᵢ⁺ = ⊤`). -/
  count : ℕ
  /-- Every state has positive run count. -/
  one_le_count : 1 ≤ count
  /-- The run count does not exceed the state cap for `sym`. -/
  count_le_cap : count ≤ stateCap (if sym = 0 then m0Min else m1Min)
    (if sym = 0 then m0Max else m1Max)

/-- Extensionality for `RunCounterState`. -/
@[ext]
theorem RunCounterState.ext {m0Min m1Min : ℕ} {m0Max m1Max : WithTop ℕ}
    {s₁ s₂ : RunCounterState m0Min m1Min m0Max m1Max}
    (hsym : s₁.sym = s₂.sym) (hcount : s₁.count = s₂.count) : s₁ = s₂ := by
  cases s₁; cases s₂; cases hsym; cases hcount; rfl

/-- Decidable equality on `RunCounterState`. -/
instance instDecidableEqRunCounterState (m0Min m1Min : ℕ) (m0Max m1Max : WithTop ℕ) :
    DecidableEq (RunCounterState m0Min m1Min m0Max m1Max) := fun s₁ s₂ ↦
  if h : s₁.sym = s₂.sym ∧ s₁.count = s₂.count then
    isTrue (RunCounterState.ext h.1 h.2)
  else
    isFalse fun heq ↦ h ⟨congrArg RunCounterState.sym heq, congrArg RunCounterState.count heq⟩

/-- Finiteness of `RunCounterState`. -/
instance instFintypeRunCounterState (m0Min m1Min : ℕ) (m0Max m1Max : WithTop ℕ) :
    Fintype (RunCounterState m0Min m1Min m0Max m1Max) :=
  let N := max (stateCap m0Min m0Max) (stateCap m1Min m1Max)
  Fintype.ofEquiv
    {p : Fin 2 × Fin (N + 1) // 1 ≤ p.2.1 ∧
      p.2.1 ≤ stateCap (if p.1 = 0 then m0Min else m1Min) (if p.1 = 0 then m0Max else m1Max)}
    { toFun := fun ⟨⟨i, c⟩, hc1, hc2⟩ ↦ ⟨i, c.1, hc1, hc2⟩
      invFun := fun s ↦ ⟨⟨s.sym, ⟨s.count, by
          have := s.count_le_cap
          split_ifs at this <;> omega⟩⟩, s.one_le_count, s.count_le_cap⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
      right_inv := fun _ ↦ RunCounterState.ext rfl rfl }

/-- Transition probability kernel for the two-symbol run-counter Markov chain
`𝒰(m₀±, m₁±, p₀, p₁)`. -/
def markovKernel (m0Min m1Min : ℕ) (m0Max m1Max : WithTop ℕ) (p0 p1 : ℝ)
    (s s' : RunCounterState m0Min m1Min m0Max m1Max) : ℝ :=
  let mMin := if s.sym = 0 then m0Min else m1Min
  let mMax := if s.sym = 0 then m0Max else m1Max
  let p := if s.sym = 0 then p0 else p1
  if s.count < mMin then
    if s'.sym = s.sym ∧ s'.count = s.count + 1 then 1 else 0
  else if s.count < stateCap mMin mMax then
    if s'.sym = s.sym ∧ s'.count = s.count + 1 then p
    else if s'.sym = 1 - s.sym ∧ s'.count = 1 then 1 - p
    else 0
  else
    match mMax with
    | ⊤ =>
      if s'.sym = s.sym ∧ s'.count = s.count then p
      else if s'.sym = 1 - s.sym ∧ s'.count = 1 then 1 - p
      else 0
    | (_ : ℕ) =>
      if s'.sym = 1 - s.sym ∧ s'.count = 1 then 1 else 0

/-- Definitional expansion of `markovKernel`. -/
theorem markovKernel_def (m0Min m1Min : ℕ) (m0Max m1Max : WithTop ℕ) (p0 p1 : ℝ)
    (s s' : RunCounterState m0Min m1Min m0Max m1Max) :
    markovKernel m0Min m1Min m0Max m1Max p0 p1 s s' =
      let mMin := if s.sym = 0 then m0Min else m1Min
      let mMax := if s.sym = 0 then m0Max else m1Max
      let p := if s.sym = 0 then p0 else p1
      if s.count < mMin then
        if s'.sym = s.sym ∧ s'.count = s.count + 1 then 1 else 0
      else if s.count < stateCap mMin mMax then
        if s'.sym = s.sym ∧ s'.count = s.count + 1 then p
        else if s'.sym = 1 - s.sym ∧ s'.count = 1 then 1 - p
        else 0
      else
        match mMax with
        | ⊤ =>
          if s'.sym = s.sym ∧ s'.count = s.count then p
          else if s'.sym = 1 - s.sym ∧ s'.count = 1 then 1 - p
          else 0
        | (_ : ℕ) =>
          if s'.sym = 1 - s.sym ∧ s'.count = 1 then 1 else 0 := rfl

/-- Every transition entry of `markovKernel` is nonnegative for `p0, p1 ∈ (0, 1)`. -/
theorem markovKernel_nonneg {m0Min m1Min : ℕ} {m0Max m1Max : WithTop ℕ} {p0 p1 : ℝ}
    (hp0 : p0 ∈ Set.Ioo (0 : ℝ) 1) (hp1 : p1 ∈ Set.Ioo (0 : ℝ) 1)
    (s s' : RunCounterState m0Min m1Min m0Max m1Max) :
    0 ≤ markovKernel m0Min m1Min m0Max m1Max p0 p1 s s' := by
  rcases Fin.exists_fin_two.mp ⟨s.sym, rfl⟩ with hsym | hsym
  · simp only [markovKernel, hsym, ↓reduceIte]
    cases m0Max <;> split_ifs <;> linarith [hp0.1, hp0.2]
  · simp only [markovKernel, hsym, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte]
    cases m1Max <;> split_ifs <;> linarith [hp1.1, hp1.2]

private theorem sum_indicator_state {m0Min m1Min : ℕ} {m0Max m1Max : WithTop ℕ}
    (i : Fin 2) (c : ℕ) (hc1 : 1 ≤ c)
    (hccap : c ≤ stateCap (if i = 0 then m0Min else m1Min) (if i = 0 then m0Max else m1Max))
    (w : ℝ) :
    ∑ s' : RunCounterState m0Min m1Min m0Max m1Max,
      (if s'.sym = i ∧ s'.count = c then w else 0) = w := by
  let target : RunCounterState m0Min m1Min m0Max m1Max := ⟨i, c, hc1, hccap⟩
  rw [Finset.sum_eq_single target]
  · simp [target]
  · intro s' _ hne
    exact ite_eq_right fun h ↦ hne (RunCounterState.ext h.1 h.2)
  · intro hmem
    exact (hmem (Finset.mem_univ target)).elim

private theorem sum_two_indicator_state {m0Min m1Min : ℕ} {m0Max m1Max : WithTop ℕ}
    {i₁ i₂ : Fin 2} {c₁ c₂ : ℕ} (hne : i₁ ≠ i₂) (hc1 : 1 ≤ c₁) (hc2 : 1 ≤ c₂)
    (hcap1 : c₁ ≤ stateCap (if i₁ = 0 then m0Min else m1Min) (if i₁ = 0 then m0Max else m1Max))
    (hcap2 : c₂ ≤ stateCap (if i₂ = 0 then m0Min else m1Min) (if i₂ = 0 then m0Max else m1Max))
    (p : ℝ) :
    ∑ s' : RunCounterState m0Min m1Min m0Max m1Max,
      (if s'.sym = i₁ ∧ s'.count = c₁ then p
       else if s'.sym = i₂ ∧ s'.count = c₂ then 1 - p else 0) = 1 := by
  have hsplit : ∀ s' : RunCounterState m0Min m1Min m0Max m1Max,
      (if s'.sym = i₁ ∧ s'.count = c₁ then p
       else if s'.sym = i₂ ∧ s'.count = c₂ then 1 - p else 0) =
      (if s'.sym = i₁ ∧ s'.count = c₁ then p else 0) +
      (if s'.sym = i₂ ∧ s'.count = c₂ then 1 - p else 0) := by
    intro s'; split_ifs with h1 h2 <;> simp_all
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [sum_indicator_state i₁ c₁ hc1 hcap1 p, sum_indicator_state i₂ c₂ hc2 hcap2 (1 - p)]
  linarith

private theorem one_le_stateCap_of_le {mMin : ℕ} {mMax : WithTop ℕ}
    (hm : 1 ≤ mMin) (hcap : (mMin : WithTop ℕ) ≤ mMax) :
    1 ≤ stateCap mMin mMax := by
  cases mMax with
  | top => simpa using hm
  | coe n =>
    have hcap' : mMin ≤ n := WithTop.coe_le_coe.mp hcap
    dsimp only [stateCap, Option.getD]
    omega

private theorem lt_stateCap_of_lt {mMin : ℕ} {mMax : WithTop ℕ}
    (hcap : (mMin : WithTop ℕ) ≤ mMax) {c : ℕ} (hc : c < mMin) :
    c + 1 ≤ stateCap mMin mMax := by
  cases mMax with
  | top =>
    dsimp only [stateCap, Option.getD]
    omega
  | coe n =>
    have hcap' : mMin ≤ n := WithTop.coe_le_coe.mp hcap
    dsimp only [stateCap, Option.getD]
    omega

/-- Every row of `markovKernel` sums to `1`. -/
theorem markovKernel_sum_one {m0Min m1Min : ℕ} {m0Max m1Max : WithTop ℕ}
    (hm0 : 1 ≤ m0Min) (hm1 : 1 ≤ m1Min)
    (hcap0 : (m0Min : WithTop ℕ) ≤ m0Max) (hcap1 : (m1Min : WithTop ℕ) ≤ m1Max)
    (p0 p1 : ℝ) (s : RunCounterState m0Min m1Min m0Max m1Max) :
    ∑ s' : RunCounterState m0Min m1Min m0Max m1Max,
      markovKernel m0Min m1Min m0Max m1Max p0 p1 s s' = 1 := by
  have hcap_s := s.count_le_cap
  rcases Fin.exists_fin_two.mp ⟨s.sym, rfl⟩ with hsym | hsym
  · simp only [markovKernel, hsym, ↓reduceIte]
    simp only [hsym, ↓reduceIte] at hcap_s
    have hsw : 1 ≤ stateCap (if (1 - (0 : Fin 2)) = 0 then m0Min else m1Min)
        (if (1 - (0 : Fin 2)) = 0 then m0Max else m1Max) := by
      simpa using one_le_stateCap_of_le hm1 hcap1
    split_ifs with hltMin hltCap
    · exact sum_indicator_state 0 (s.count + 1) (by omega)
        (by simpa using lt_stateCap_of_lt hcap0 hltMin) 1
    · exact sum_two_indicator_state (by decide) (by omega) le_rfl
        (by simpa using Nat.succ_le_of_lt hltCap) hsw p0
    · cases m0Max with
      | top =>
        exact sum_two_indicator_state (by decide) s.one_le_count le_rfl
          (by simpa using hcap_s) hsw p0
      | coe n =>
        exact sum_indicator_state (1 - 0) 1 le_rfl hsw 1
  · simp only [markovKernel, hsym, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte]
    simp only [hsym, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte] at hcap_s
    have hsw : 1 ≤ stateCap (if (1 - (1 : Fin 2)) = 0 then m0Min else m1Min)
        (if (1 - (1 : Fin 2)) = 0 then m0Max else m1Max) := by
      simpa using one_le_stateCap_of_le hm0 hcap0
    split_ifs with hltMin hltCap
    · exact sum_indicator_state 1 (s.count + 1) (by omega)
        (by simpa [Fin.one_eq_zero_iff] using lt_stateCap_of_lt hcap1 hltMin) 1
    · exact sum_two_indicator_state (by decide) (by omega) le_rfl
        (by simpa [Fin.one_eq_zero_iff] using Nat.succ_le_of_lt hltCap) hsw p1
    · cases m1Max with
      | top =>
        exact sum_two_indicator_state (by decide) s.one_le_count le_rfl
          (by simpa [Fin.one_eq_zero_iff] using hcap_s) hsw p1
      | coe n =>
        exact sum_indicator_state (1 - 1) 1 le_rfl hsw 1

private theorem markovKernel_pos_cases {m0Min m1Min : ℕ} {m0Max m1Max : WithTop ℕ} {p0 p1 : ℝ}
    {s s' : RunCounterState m0Min m1Min m0Max m1Max}
    (hpos : 0 < markovKernel m0Min m1Min m0Max m1Max p0 p1 s s') :
    (s'.sym = s.sym ∧
      ((s.count < stateCap (if s.sym = 0 then m0Min else m1Min)
          (if s.sym = 0 then m0Max else m1Max) ∧ s'.count = s.count + 1) ∨
       ((if s.sym = 0 then m0Max else m1Max) = ⊤ ∧
          s.count = (if s.sym = 0 then m0Min else m1Min) ∧ s'.count = s.count))) ∨
    (s'.sym = 1 - s.sym ∧ s'.count = 1 ∧
      (if s.sym = 0 then m0Min else m1Min) ≤ s.count) := by
  dsimp only [markovKernel] at hpos
  set mMin := if s.sym = 0 then m0Min else m1Min
  set mMax := if s.sym = 0 then m0Max else m1Max
  set p := if s.sym = 0 then p0 else p1
  by_cases hltMin : s.count < mMin
  · simp only [hltMin, ↓reduceIte] at hpos
    split_ifs at hpos with h1
    · have hcap' := s'.count_le_cap
      rw [h1.1] at hcap'
      have hlt_cap : s.count < stateCap mMin mMax :=
        lt_of_lt_of_le (by omega : s.count < s'.count) hcap'
      exact Or.inl ⟨h1.1, Or.inl ⟨hlt_cap, h1.2⟩⟩
    · linarith
  · simp only [hltMin, ↓reduceIte] at hpos
    by_cases hltCap : s.count < stateCap mMin mMax
    · simp only [hltCap, ↓reduceIte] at hpos
      split_ifs at hpos with h1 h2
      · exact Or.inl ⟨h1.1, Or.inl ⟨hltCap, h1.2⟩⟩
      · exact Or.inr ⟨h2.1, h2.2, Nat.le_of_not_gt hltMin⟩
      · linarith
    · simp only [hltCap, ↓reduceIte] at hpos
      cases hm : mMax with
      | top =>
        rw [hm] at hpos
        dsimp only at hpos
        split_ifs at hpos with h1 h2
        · have hcap' : s.count ≤ mMin := by
            have h := s.count_le_cap
            change s.count ≤ stateCap mMin mMax at h
            rw [hm] at h
            dsimp only [stateCap, Option.getD] at h
            exact h
          exact Or.inl ⟨h1.1, Or.inr ⟨rfl, by omega, h1.2⟩⟩
        · exact Or.inr ⟨h2.1, h2.2, Nat.le_of_not_gt hltMin⟩
        · linarith
      | coe n =>
        rw [hm] at hpos
        dsimp only at hpos
        split_ifs at hpos with h1
        · exact Or.inr ⟨h1.1, h1.2, Nat.le_of_not_gt hltMin⟩
        · linarith

/-- **Markov-to-subshift compatibility**: every bi-infinite trajectory of `markovKernel` with
strictly positive step probabilities projects via `.sym` into `runLengthSubshift`. -/
theorem markovKernel_path_mem_runLengthSubshift {m0Min m1Min : ℕ} {m0Max m1Max : WithTop ℕ}
    {p0 p1 : ℝ} {path : ℤ → RunCounterState m0Min m1Min m0Max m1Max}
    (hpath : ∀ k : ℤ, 0 < markovKernel m0Min m1Min m0Max m1Max p0 p1 (path k) (path (k + 1))) :
    (fun k ↦ (path k).sym) ∈ runLengthSubshift (![m0Min, m1Min] : Fin 2 → ℕ)
      (![m0Max, m1Max] : Fin 2 → WithTop ℕ) := by
  rw [mem_runLengthSubshift_iff]
  intro k m hkm hforb
  rw [mem_runLengthForbiddenSet_iff] at hforb
  rcases hforb with ⟨i, hmin | hmax⟩
  · rcases hmin with ⟨r, j, l, hr1, hrMin, hj, hl, hword⟩
    have hlen : (m - k + 1).toNat = r + 2 := by
      have := congrArg List.length hword
      rw [length_wordSlice] at this
      simp only [List.length_append, List.length_singleton, List.length_replicate] at this
      omega
    have hsym_at : ∀ idx (hidx : idx < r + 2),
        (path (k + idx)).sym =
          ([j] ++ List.replicate r i ++ [l])[idx]'(by simp; omega) := by
      intro idx hidx
      have hidx' : idx < (wordSlice (fun t ↦ (path t).sym) k m).length := by
        rw [length_wordSlice]; omega
      have hidx2 : idx < ([j] ++ List.replicate r i ++ [l]).length := by simp; omega
      have hget := congrArg (fun lst : List (Fin 2) ↦ lst[idx]?) hword
      rw [List.getElem?_eq_getElem hidx', wordSlice_getElem,
        List.getElem?_eq_getElem hidx2, Option.some.injEq] at hget
      exact hget
    have hk_eq : (path k).sym = j := by simpa using hsym_at 0 (by omega)
    have hsym_inner : ∀ d, d < r → (path (k + ((d + 1 : ℕ) : ℤ))).sym = i := by
      intro d hd
      have h0 : d + 1 < ([j] ++ List.replicate r i).length := by simp; omega
      have := hsym_at (d + 1) (by omega)
      rw [List.getElem_append_left h0] at this
      simpa using this
    have hk1_eq : (path (k + 1)).sym = i := by simpa using hsym_inner 0 (by omega)
    have hkr1_eq : (path (k + (r + 1))).sym = l := by
      have := hsym_at (r + 1) (by omega)
      rw [List.getElem_append_right (by simp)] at this
      simpa using this
    have hc1 : (path (k + 1)).count = 1 := by
      rcases markovKernel_pos_cases (hpath k) with ⟨hsym, _⟩ | ⟨_, hcnt, _⟩
      · exact (hj (hk_eq.symm.trans (hsym.symm.trans hk1_eq))).elim
      · exact hcnt
    have hbound : ∀ t ≤ r - 1, (path (k + 1 + t)).count ≤ t + 1 := by
      intro t ht
      induction t with
      | zero => simpa using hc1.le
      | succ d ih =>
        have hstep := markovKernel_pos_cases (hpath (k + 1 + d))
        have hsym_d : (path (k + 1 + d)).sym = i := by
          have h1 : k + 1 + (d : ℤ) = k + ((d + 1 : ℕ) : ℤ) := by omega
          rw [h1]; exact hsym_inner d (by omega)
        have hsym_d1 : (path (k + 1 + d + 1)).sym = i := by
          have h1 : k + 1 + (d : ℤ) + 1 = k + ((d + 2 : ℕ) : ℤ) := by omega
          rw [h1]; exact hsym_inner (d + 1) (by omega)
        have h1 : k + 1 + ((d + 1 : ℕ) : ℤ) = k + 1 + (d : ℤ) + 1 := by omega
        rw [h1]
        rcases hstep with ⟨_, ⟨_, hcnt⟩ | ⟨_, _, hcnt⟩⟩ | ⟨hsym_sw, _, _⟩
        · rw [hcnt]; have := ih (by omega); omega
        · rw [hcnt]; have := ih (by omega); omega
        · exfalso
          rw [hsym_sw, hsym_d] at hsym_d1
          fin_cases i <;> simp at hsym_d1
    have hlast_step := markovKernel_pos_cases (hpath (k + r))
    have hsym_kr : (path (k + r)).sym = i := by
      have h1 : k + (r : ℤ) = k + (((r - 1) + 1 : ℕ) : ℤ) := by omega
      rw [h1]; exact hsym_inner (r - 1) (by omega)
    rcases hlast_step with ⟨hsym_eq, _⟩ | ⟨_, _, hmin_le⟩
    · have h1 : k + (r : ℤ) + 1 = k + ((r + 1 : ℕ) : ℤ) := by omega
      have h2 : k + ((r + 1 : ℕ) : ℤ) = k + ((r : ℤ) + 1) := by omega
      rw [h1, h2, hkr1_eq, hsym_kr] at hsym_eq
      exact hl hsym_eq
    · rw [hsym_kr] at hmin_le
      have hm_eq : (if i = 0 then m0Min else m1Min) = (![m0Min, m1Min] : Fin 2 → ℕ) i := by
        fin_cases i <;> rfl
      rw [hm_eq] at hmin_le
      have hkr_le := hbound (r - 1) le_rfl
      have h1 : k + 1 + ((r - 1 : ℕ) : ℤ) = k + (r : ℤ) := by omega
      rw [h1] at hkr_le
      omega
  · cases hmPlus : (![m0Max, m1Max] : Fin 2 → WithTop ℕ) i with
    | top =>
      rw [hmPlus, forbiddenMaxRep_top] at hmax
      exact hmax
    | coe n =>
      rw [hmPlus] at hmax
      change wordSlice (fun t ↦ (path t).sym) k m ∈ forbiddenMaxRep i (n : ℕ) at hmax
      rw [forbiddenMaxRep_coe, Set.mem_singleton_iff] at hmax
      rw [wordSlice_eq_replicate_iff _ hkm] at hmax
      rcases hmax with ⟨hlen, hconst⟩
      have hinc : ∀ t ≤ n, t + 1 ≤ (path (k + t)).count := by
        intro t ht
        induction t with
        | zero => simpa using (path k).one_le_count
        | succ d ih =>
          have hsym_d : (path (k + d)).sym = i := hconst (k + d) ⟨by omega, by omega⟩
          have hsym_d1 : (path (k + (d + 1))).sym = i := hconst (k + (d + 1)) ⟨by omega, by omega⟩
          have h1 : k + ((d + 1 : ℕ) : ℤ) = k + (d : ℤ) + 1 := by omega
          rw [h1]
          rcases markovKernel_pos_cases (hpath (k + d)) with
            ⟨_, ⟨_, hcnt⟩ | ⟨htop, _, _⟩⟩ | ⟨hsym_sw, _, _⟩
          · rw [hcnt]; have := ih (by omega); omega
          · exfalso
            rw [hsym_d] at htop
            have hm_eq : (if i = 0 then m0Max else m1Max) =
                (![m0Max, m1Max] : Fin 2 → WithTop ℕ) i := by
              fin_cases i <;> rfl
            rw [hm_eq, hmPlus] at htop
            cases htop
          · exfalso
            have h2 : k + ((d : ℤ) + 1) = k + (d : ℤ) + 1 := by omega
            rw [h2] at hsym_d1
            rw [hsym_d1, hsym_d] at hsym_sw
            fin_cases i <;> simp at hsym_sw
      have hsym_kn : (path (k + n)).sym = i := hconst (k + n) ⟨by omega, by omega⟩
      have hcap := (path (k + n)).count_le_cap
      rw [hsym_kn] at hcap
      have hm_eq : (if i = 0 then m0Max else m1Max) =
          (![m0Max, m1Max] : Fin 2 → WithTop ℕ) i := by
        fin_cases i <;> rfl
      rw [hm_eq, hmPlus] at hcap
      dsimp only [stateCap, Option.getD] at hcap
      have := hinc n le_rfl
      omega

end RunCounterMarkov

end MinMaxSubshifts

end Papers.arxiv_2309_04728
