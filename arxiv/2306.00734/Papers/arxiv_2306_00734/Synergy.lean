module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron J. Gutknecht, Abdullah Makkeh,
   Michael Wibral, "From Babel to Boole: The Logical Organization of Information
   Decompositions", arXiv:2306.00734 (v1), https://arxiv.org/abs/2306.00734v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00734.Parthood
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Proper Synergy, Weak Synergy, and the Synergy Lattice

This module formalizes Section 3 (`sec:babel_to_boole:synergy_based_pid`) of Gutknecht,
Makkeh, and Wibral (`arXiv:2306.00734v1`), covering:

1. **Proper synergy** (`Subsection 3.1`, Equations 14–15): definition `properSynergyOfSet`,
   symmetry `properSynergyTuple_perm`, subset invariance `properSynergyOfSet_erase_subset`,
   the Union Condition `properSynergyOfSet_union_eq`, singleton reduction
   `properSynergyOfSet_singleton`, and non-injectivity `properSynergy_not_injective_fin3` for
   `n = 3` sources.
2. **Weak synergy** (`Subsection 3.2`, Equations 16–20): definition `weakSynergyOfSet`, symmetry
   `weakSynergyTuple_perm`, subset invariance `weakSynergyOfSet_erase_subset`, and the equivalence
   `weakSynergy_self_iff_consistent` between self-synergy and the PID consistency equation.
3. **Synergy lattice and Möbius inversion** (`Subsection 3.2`, Equations 21–25): the domain
   `SynergyAntichain` (`𝒮`) with `DistribLattice` and `BoundedOrder` structures, the order
   isomorphism `weakSynergyOrderIso : SynergyAntichain ι ≃o (ParthoodDist ι)ᵒᵈ`, Möbius-inverted
   atom reconstruction `atomsOfWeakSynergy` with existence, uniqueness, and consistency, and the
   conversion identities `atomConversion_eq` between redundancy-indexed and synergy-indexed atom
   notations.

## Source correspondence

- `main.tex`, Section 3 (`sec:babel_to_boole:synergy_based_pid`,
  lines 179–260), Equations (14)–(25).

## Formalization Notes

- In Equation (23) (`main.tex`, line 240), $\mathbf{b} \subset \mathbf{a}$ is printed for
  $\mathbf{b} \supset \mathbf{a}$; the surrounding prose (line 242) states the intended maximal-set
  condition ($\mathbf{a} \subset \mathbf{b} \implies f(\mathbf{b}) = 1$), which is used in
  `maximalZeroAntichainOfParthood`.
- In Equation (24) (`main.tex`, line 244), the summation index $\alpha \preceq' \beta$ has the
  inequality reversed relative to Equation (22) ($\beta \preceq' \alpha \Leftrightarrow
  \tilde{f}_\beta \sqsupseteq \tilde{f}_\alpha$); see `weakSynergyOfAntichain_eq_sum_antichain`.
-/

namespace Papers.arxiv_2306_00734

open Finset

@[expose] public section

/-! ### Proper Synergy (Subsection 3.1, Equations 14–15) -/

section ProperSynergy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Proper synergy `I_syn(C : T)` of a finite family `C` of source subsets induced by atom
weights `atom` (Equation 14): sums `atom(f)` over parthood distributions `f` satisfying
`f(b) = 0` for all `b ⊂ ⋃ C` and `f(⋃ C) = 1`. -/
def properSynergyOfSet (atom : ParthoodDist ι → ℝ) (C : Finset (Finset ι)) : ℝ :=
  ∑ f : ParthoodDist ι with
    (∀ b : Finset ι, b ⊂ C.biUnion id → f b = false) ∧ f (C.biUnion id) = true, atom f

/-- Definitional unfolding of `properSynergyOfSet`. -/
lemma properSynergyOfSet_def (atom : ParthoodDist ι → ℝ) (C : Finset (Finset ι)) :
    properSynergyOfSet atom C =
      ∑ f : ParthoodDist ι with
        (∀ b : Finset ι, b ⊂ C.biUnion id → f b = false) ∧ f (C.biUnion id) = true, atom f :=
  rfl

/-- Proper synergy of the empty family of source subsets is zero (`Section 3.1`, line 191). -/
theorem properSynergyOfSet_empty (atom : ParthoodDist ι → ℝ) :
    properSynergyOfSet atom ∅ = 0 := by
  rw [properSynergyOfSet_def]
  refine Finset.sum_eq_zero fun f hf ↦ ?_
  simp only [mem_filter, mem_univ, true_and, biUnion_empty, ParthoodDist.map_empty] at hf
  cases hf.2

/-- Symmetry of proper synergy under arbitrary permutations of an indexed tuple
`(a₁, ..., aₘ)` (`Section 3.1`, line 185). -/
theorem properSynergyTuple_perm {m : ℕ} (atom : ParthoodDist ι → ℝ) (a : Fin m → Finset ι)
    (σ : Equiv.Perm (Fin m)) :
    properSynergyOfSet atom (Finset.univ.image (a ∘ σ)) =
      properSynergyOfSet atom (Finset.univ.image a) := by
  have himg : Finset.univ.image (a ∘ σ) = Finset.univ.image a := by
    ext b
    simp only [mem_image, mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩⟩
  rw [properSynergyOfSet_def, properSynergyOfSet_def, himg]

/-- Subset invariance of proper synergy (`Section 3.1`, line 185): if `a ∈ C`, `b ∈ C`, `a ≠ b`,
and `a ⊆ b`, removing `a` from `C` leaves `properSynergyOfSet atom C` unchanged. -/
theorem properSynergyOfSet_erase_subset (atom : ParthoodDist ι → ℝ)
    {C : Finset (Finset ι)} {a b : Finset ι} (ha : a ∈ C) (hb : b ∈ C) (hab_ne : a ≠ b)
    (hab : a ⊆ b) :
    properSynergyOfSet atom (C.erase a) = properSynergyOfSet atom C := by
  have hunion : (C.erase a).biUnion id = C.biUnion id := by
    ext x
    simp only [mem_biUnion, id_eq, mem_erase]
    refine ⟨fun ⟨c, hc, hx⟩ ↦ ⟨c, hc.2, hx⟩, ?_⟩
    rintro ⟨c, hc, hx⟩
    by_cases hca : c = a
    · subst hca
      exact ⟨b, ⟨hab_ne.symm, hb⟩, hab hx⟩
    · exact ⟨c, ⟨hca, hc⟩, hx⟩
  rw [properSynergyOfSet_def, properSynergyOfSet_def, hunion]

/-- Union Condition (Equation 15): whenever two families `C₁` and `C₂` have the same union,
their proper synergies are equal. -/
theorem properSynergyOfSet_union_eq (atom : ParthoodDist ι → ℝ)
    {C₁ C₂ : Finset (Finset ι)} (h : C₁.biUnion id = C₂.biUnion id) :
    properSynergyOfSet atom C₁ = properSynergyOfSet atom C₂ := by
  simp only [properSynergyOfSet_def, h]

/-- Singleton reduction (`Section 3.1`, line 191): under the consistency equation, the proper
synergy of a single singleton source `{i}` reduces to `I({i} : T)`. -/
theorem properSynergyOfSet_singleton {I_mi : Finset ι → ℝ} {atom : ParthoodDist ι → ℝ}
    (h : IsConsistentAtoms I_mi atom) (i : ι) :
    properSynergyOfSet atom {{i}} = I_mi {i} := by
  rw [properSynergyOfSet_def, h {i}]
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and, Finset.singleton_biUnion, id_eq,
    ssubset_singleton_iff]
  refine ⟨fun hf ↦ hf.2, fun hf ↦ ⟨?_, hf⟩⟩
  rintro b rfl
  exact f.map_empty

private def properSetFin3 : Fin 6 → Finset (Fin 3)
  | 0 => {0}
  | 1 => {1}
  | 2 => {2}
  | 3 => {0, 1}
  | 4 => {0, 2}
  | 5 => {1, 2}

private def properIdxFin3 (s : Finset (Fin 3)) : Option (Fin 6) :=
  if s = {0} then some 0
  else if s = {1} then some 1
  else if s = {2} then some 2
  else if s = {0, 1} then some 3
  else if s = {0, 2} then some 4
  else if s = {1, 2} then some 5
  else none

private lemma properIdxFin3_spec {s : Finset (Fin 3)} (hs0 : s ≠ ∅) (hsu : s ≠ Finset.univ) :
    ∃ k : Fin 6, properIdxFin3 s = some k ∧ properSetFin3 k = s := by
  revert s
  decide

private lemma properIdxFin3_properSetFin3 (k : Fin 6) :
    properIdxFin3 (properSetFin3 k) = some k := by
  revert k
  decide

private def extendFin3 (h : Fin 6 → Bool) (s : Finset (Fin 3)) : Bool :=
  if s = ∅ then false
  else if s = Finset.univ then true
  else match properIdxFin3 s with
    | some k => h k
    | none => false

private def isMonotoneFin3 (h : Fin 6 → Bool) : Bool :=
  decide (∀ a b : Fin 6, properSetFin3 a ⊆ properSetFin3 b → h a = true → h b = true)

private def weightFin3 (h : Fin 6 → Bool) : ℤ :=
  if h 0 = false ∧ h 1 = false ∧ h 2 = false then
    let k : ℕ :=
      (if h 3 then 1 else 0) + (if h 4 then 1 else 0) + (if h 5 then 1 else 0)
    if k = 1 then 1
    else if k = 2 then -2
    else if k = 3 then 3
    else 0
  else 0

private def weightOfParthoodFin3 (f : ParthoodDist (Fin 3)) : ℤ :=
  weightFin3 (fun k ↦ f (properSetFin3 k))

private def properSynergyWitnessFin3 (f : ParthoodDist (Fin 3)) : ℝ :=
  (weightOfParthoodFin3 f : ℝ)

private def parthoodPair01Fin3 : ParthoodDist (Fin 3) where
  toFun s := decide ({0, 1} ⊆ s)
  map_empty' := by decide
  map_univ' := by decide
  monotone' _ _ hab := by
    simp only [Bool.le_iff_imp, decide_eq_true_eq]
    exact fun h ↦ h.trans hab

private lemma properSynergyWitnessFin3_ne_zero :
    properSynergyWitnessFin3 ≠ (0 : ParthoodDist (Fin 3) → ℝ) := by
  intro hzero
  have hval : weightOfParthoodFin3 parthoodPair01Fin3 = 1 := by
    simp only [weightOfParthoodFin3, weightFin3, properSetFin3, parthoodPair01Fin3]
    decide
  have h1 : properSynergyWitnessFin3 parthoodPair01Fin3 = 1 := by
    simp [properSynergyWitnessFin3, hval]
  have h0 : properSynergyWitnessFin3 parthoodPair01Fin3 = 0 := congrFun hzero parthoodPair01Fin3
  linarith

private def parthoodOfMonotoneFin3 {h : Fin 6 → Bool} (hm : isMonotoneFin3 h = true) :
    ParthoodDist (Fin 3) where
  toFun := extendFin3 h
  map_empty' := by simp [extendFin3]
  map_univ' := by simp [extendFin3, Finset.univ_nonempty.ne_empty]
  monotone' a b hab := by
    by_cases ha0 : a = ∅
    · simp [extendFin3, ha0]
    by_cases hbu : b = Finset.univ
    · simp [extendFin3, ha0, hbu, Finset.univ_nonempty.ne_empty]
    have hau : a ≠ Finset.univ := fun h' ↦
      hbu (Finset.eq_univ_iff_forall.mpr fun x ↦ (h' ▸ hab) (Finset.mem_univ x))
    have hb0 : b ≠ ∅ := fun h' ↦ ha0 (Finset.subset_empty.mp (h' ▸ hab))
    obtain ⟨ka, hka, rfl⟩ := properIdxFin3_spec ha0 hau
    obtain ⟨kb, hkb, rfl⟩ := properIdxFin3_spec hb0 hbu
    simp only [extendFin3, ha0, hau, hb0, hbu, hka, hkb, ↓reduceIte]
    simp only [isMonotoneFin3, decide_eq_true_eq] at hm
    cases hfa : h ka with
    | false => exact Bool.false_le _
    | true =>
      have hfb := hm ka kb hab hfa
      simp [hfb]

private lemma extendFin3_restrict (f : ParthoodDist (Fin 3)) :
    extendFin3 (fun k : Fin 6 ↦ f (properSetFin3 k)) = f.toFun := by
  ext s
  by_cases hs0 : s = ∅
  · simp [extendFin3, hs0]
  by_cases hsu : s = Finset.univ
  · simp [extendFin3, hsu, Finset.univ_nonempty.ne_empty]
  obtain ⟨k, hk, rfl⟩ := properIdxFin3_spec hs0 hsu
  simp [extendFin3, hs0, hsu, hk]

private lemma sum_properSynergyWitnessFin3_eq_intCast (Q : (Finset (Fin 3) → Bool) → Bool) :
    (∑ f : ParthoodDist (Fin 3) with Q f.toFun = true, properSynergyWitnessFin3 f) =
      ((∑ h : Fin 6 → Bool with isMonotoneFin3 h && Q (extendFin3 h),
        weightFin3 h : ℤ) : ℝ) := by
  rw [Int.cast_sum]
  refine Finset.sum_bij (fun f _ ↦ fun k : Fin 6 ↦ f (properSetFin3 k)) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, isMonotoneFin3,
      decide_eq_true_eq, extendFin3_restrict]
    exact ⟨fun a b hab ha ↦ f.of_subset hab ha, hf⟩
  · intro f₁ _ f₂ _ h
    apply ParthoodDist.toFun_inj
    rw [← extendFin3_restrict f₁, ← extendFin3_restrict f₂, h]
  · intro h hh
    simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true] at hh
    refine ⟨parthoodOfMonotoneFin3 hh.1, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      exact hh.2
    · ext k
      simp only [parthoodOfMonotoneFin3, extendFin3, properIdxFin3_properSetFin3]
      cases h k <;> revert k <;> decide
  · intro _ _
    rfl

private lemma sum_weightFin3_mi (s : Finset (Fin 3)) :
    (∑ h : Fin 6 → Bool with isMonotoneFin3 h && extendFin3 h s, weightFin3 h) = 0 := by
  revert s
  decide

private lemma sum_weightFin3_syn (u : Finset (Fin 3)) :
    (∑ h : Fin 6 → Bool with
      isMonotoneFin3 h && (decide (∀ b ⊂ u, extendFin3 h b = false) && extendFin3 h u),
      weightFin3 h) = 0 := by
  revert u
  decide

/-- Underdetermination of proper synergy for `n = 3` (`Section 3.1`, lines 185–200): there exist
two distinct atom assignments `atom₁ ≠ atom₂` on `ParthoodDist (Fin 3)` that satisfy the PID
consistency equation for the same mutual information `I_mi` and induce the exact same proper
synergy `properSynergyOfSet atom₁ C = properSynergyOfSet atom₂ C` for every family `C`. -/
theorem properSynergy_not_injective_fin3 :
    ∃ (I_mi : Finset (Fin 3) → ℝ) (atom₁ atom₂ : ParthoodDist (Fin 3) → ℝ),
      atom₁ ≠ atom₂ ∧
      IsConsistentAtoms I_mi atom₁ ∧
      IsConsistentAtoms I_mi atom₂ ∧
      ∀ C : Finset (Finset (Fin 3)),
        properSynergyOfSet atom₁ C = properSynergyOfSet atom₂ C := by
  refine ⟨fun _ ↦ 0, 0, properSynergyWitnessFin3, properSynergyWitnessFin3_ne_zero.symm, ?_, ?_, ?_⟩
  · intro s
    simp
  · intro s
    have hq := sum_properSynergyWitnessFin3_eq_intCast (fun g ↦ g s)
    rw [sum_weightFin3_mi s, Int.cast_zero] at hq
    exact hq.symm
  · intro C
    have h0 : properSynergyOfSet (0 : ParthoodDist (Fin 3) → ℝ) C = 0 := by
      simp [properSynergyOfSet_def]
    rw [h0]
    have hq := sum_properSynergyWitnessFin3_eq_intCast
      (fun g ↦ decide (∀ b ⊂ C.biUnion id, g b = false) && g (C.biUnion id))
    have hfilt :
        (Finset.univ.filter fun f : ParthoodDist (Fin 3) ↦
          (∀ b ⊂ C.biUnion id, f b = false) ∧ f (C.biUnion id) = true) =
        (Finset.univ.filter fun f : ParthoodDist (Fin 3) ↦
          (decide (∀ b ⊂ C.biUnion id, f.toFun b = false) && f.toFun (C.biUnion id)) = true) := by
      ext f
      simp
    rw [properSynergyOfSet_def, hfilt, hq, sum_weightFin3_syn (C.biUnion id), Int.cast_zero]

/-- For every consistent atom assignment `atom₁` on `Fin 3`, adding the kernel witness yields a
distinct consistent assignment `atom₂ ≠ atom₁` with identical proper synergy on every family `C`
(`Section 3.1`, lines 185–200). -/
theorem properSynergy_not_injective_of_consistent_fin3 {I_mi : Finset (Fin 3) → ℝ}
    {atom₁ : ParthoodDist (Fin 3) → ℝ} (h₁ : IsConsistentAtoms I_mi atom₁) :
    ∃ atom₂ : ParthoodDist (Fin 3) → ℝ,
      atom₂ ≠ atom₁ ∧
      IsConsistentAtoms I_mi atom₂ ∧
      ∀ C : Finset (Finset (Fin 3)),
        properSynergyOfSet atom₂ C = properSynergyOfSet atom₁ C := by
  refine ⟨fun f ↦ atom₁ f + properSynergyWitnessFin3 f, ?_, ?_, ?_⟩
  · intro heq
    apply properSynergyWitnessFin3_ne_zero
    funext f
    have hf := congrFun heq f
    rw [Pi.zero_apply]
    linarith
  · intro s
    rw [Finset.sum_add_distrib, ← h₁ s]
    have hq := sum_properSynergyWitnessFin3_eq_intCast (fun g ↦ g s)
    rw [sum_weightFin3_mi s, Int.cast_zero] at hq
    rw [hq, add_zero]
  · intro C
    rw [properSynergyOfSet_def, properSynergyOfSet_def, Finset.sum_add_distrib]
    have hq := sum_properSynergyWitnessFin3_eq_intCast
      (fun g ↦ decide (∀ b ⊂ C.biUnion id, g b = false) && g (C.biUnion id))
    have hfilt :
        (Finset.univ.filter fun f : ParthoodDist (Fin 3) ↦
          (∀ b ⊂ C.biUnion id, f b = false) ∧ f (C.biUnion id) = true) =
        (Finset.univ.filter fun f : ParthoodDist (Fin 3) ↦
          (decide (∀ b ⊂ C.biUnion id, f.toFun b = false) && f.toFun (C.biUnion id)) = true) := by
      ext f
      simp
    rw [hfilt, hq, sum_weightFin3_syn (C.biUnion id), Int.cast_zero, add_zero]

end ProperSynergy

/-! ### Weak Synergy (Subsection 3.2, Equations 16–20) -/

section WeakSynergy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weak synergy `I_ws(C : T)` of a finite family `C` of source subsets induced by atom weights
`atom` (Equation 16): sums `atom(f)` over parthood distributions `f` assigning `0` (`false`) to
every collection `a ∈ C`. -/
def weakSynergyOfSet (atom : ParthoodDist ι → ℝ) (C : Finset (Finset ι)) : ℝ :=
  ∑ f : ParthoodDist ι with ∀ a ∈ C, f a = false, atom f

/-- Definitional unfolding of `weakSynergyOfSet`. -/
lemma weakSynergyOfSet_def (atom : ParthoodDist ι → ℝ) (C : Finset (Finset ι)) :
    weakSynergyOfSet atom C = ∑ f : ParthoodDist ι with ∀ a ∈ C, f a = false, atom f := rfl

/-- Symmetry of weak synergy under arbitrary permutations of an indexed tuple `(a₁, ..., aₘ)`
(Equation 17). -/
theorem weakSynergyTuple_perm {m : ℕ} (atom : ParthoodDist ι → ℝ) (a : Fin m → Finset ι)
    (σ : Equiv.Perm (Fin m)) :
    weakSynergyOfSet atom (Finset.univ.image (a ∘ σ)) =
      weakSynergyOfSet atom (Finset.univ.image a) := by
  congr 1
  ext b
  simp only [mem_image, mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩⟩

/-- Subset invariance of weak synergy (Equation 18): if `a ∈ C`, `b ∈ C`, `a ≠ b`, and `a ⊆ b`,
removing `a` from `C` leaves `weakSynergyOfSet atom C` unchanged. -/
theorem weakSynergyOfSet_erase_subset (atom : ParthoodDist ι → ℝ)
    {C : Finset (Finset ι)} {a b : Finset ι} (ha : a ∈ C) (hb : b ∈ C) (hab_ne : a ≠ b)
    (hab : a ⊆ b) :
    weakSynergyOfSet atom (C.erase a) = weakSynergyOfSet atom C := by
  rw [weakSynergyOfSet_def, weakSynergyOfSet_def]
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and, mem_erase]
  refine ⟨fun h c hc ↦ ?_, fun h c hc ↦ h c hc.2⟩
  by_cases hca : c = a
  · subst hca
    exact f.of_subset_false hab (h b ⟨hab_ne.symm, hb⟩)
  · exact h c ⟨hca, hc⟩

/-- Complement decomposition of singleton weak synergy: `I_ws({a} : T)` equals the total atom
sum minus `∑_{f(a)=1} atom(f)`. -/
theorem weakSynergyOfSet_singleton_eq_sub (atom : ParthoodDist ι → ℝ) (a : Finset ι) :
    weakSynergyOfSet atom {a} =
      (∑ f : ParthoodDist ι, atom f) - ∑ f : ParthoodDist ι with f a = true, atom f := by
  have hsum := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (ParthoodDist ι)))
    (p := fun f : ParthoodDist ι ↦ f a = true) atom
  have hnot :
      (Finset.univ.filter fun f : ParthoodDist ι ↦ ¬ f a = true) =
        Finset.univ.filter fun f : ParthoodDist ι ↦
          ∀ b ∈ ({a} : Finset (Finset ι)), f b = false := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Bool.not_eq_true, mem_singleton, forall_eq]
  rw [hnot, ← weakSynergyOfSet_def] at hsum
  linarith

/-- Equivalence of self-synergy and the PID consistency equation (Equations 19–20): given the
mutual-information chain rule `I(a : T) + I(aᶜ : T | a) = I([n] : T)` and `I(∅ : T) = 0`,
consistency `I(a : T) = ∑_{f(a)=1} atom(f)` holds for all `a` if and only if self-synergy
`I_ws({a} : T) = I(aᶜ : T | a)` holds for all `a`. -/
theorem weakSynergy_self_iff_consistent {I_mi I_cmi : Finset ι → ℝ}
    {atom : ParthoodDist ι → ℝ}
    (hchain : ∀ a : Finset ι, I_mi a + I_cmi a = I_mi Finset.univ)
    (hmi0 : I_mi ∅ = 0) :
    (∀ a : Finset ι, I_mi a = ∑ f : ParthoodDist ι with f a = true, atom f) ↔
      ∀ a : Finset ι, weakSynergyOfSet atom {a} = I_cmi a := by
  refine ⟨fun hcons a ↦ ?_, fun hws a ↦ ?_⟩
  · have htot : ∑ f : ParthoodDist ι, atom f = I_mi Finset.univ := by
      rw [hcons Finset.univ]
      congr 1
      ext f
      simp
    rw [weakSynergyOfSet_singleton_eq_sub, htot, ← hcons a]
    linarith [hchain a]
  · have htot : ∑ f : ParthoodDist ι, atom f = I_mi Finset.univ := by
      have h0 := hws ∅
      have hws0 : weakSynergyOfSet atom {∅} = ∑ f : ParthoodDist ι, atom f := by
        rw [weakSynergyOfSet_def]
        congr 1
        ext f
        simp
      rw [hws0] at h0
      linarith [hchain ∅, hmi0]
    have hsub := weakSynergyOfSet_singleton_eq_sub atom a
    rw [hws a, htot] at hsub
    linarith [hchain a]

end WeakSynergy

/-! ### Synergy Lattice `(𝒮, ⪯')` and Möbius Inversion (Equations 21–26) -/

section SynergyLattice

/-- The domain `𝒮` of weak synergy functions: antichains of `(Finset ι, ⊆)` excluding `∅` and
`{Finset.univ}` (`Section 3.2`, line 221). -/
@[ext]
structure SynergyAntichain (ι : Type*) [Fintype ι] where
  /-- Underlying antichain in `(Finset ι, ⊆)`. -/
  toAntichain : Order.Antichain (Finset ι)
  /-- Non-emptiness (`α ≠ ∅`). -/
  ne_bot : toAntichain ≠ ⊥
  /-- Excludes the trivial singleton antichain `{Finset.univ}`. -/
  ne_singleton_univ : toAntichain ≠ Order.Antichain.singleton Finset.univ

/-- Every member of an antichain `α ∈ 𝒮` is a proper subset of `Finset.univ`. -/
lemma ne_univ_of_mem_synergyAntichain {ι : Type*} [Fintype ι] (α : SynergyAntichain ι)
    {a : Finset ι} (ha : a ∈ α.toAntichain) : a ≠ Finset.univ := by
  rintro rfl
  apply α.ne_singleton_univ
  ext b
  rw [Order.Antichain.mem_singleton_iff]
  refine ⟨fun hb ↦ Order.Antichain.eq hb ha (Finset.subset_univ b), ?_⟩
  rintro rfl
  exact ha

/-- Every antichain `α ∈ 𝒮` has a nonempty underlying set. -/
lemma set_nonempty_of_synergyAntichain {ι : Type*} [Fintype ι] (α : SynergyAntichain ι) :
    (α.toAntichain : Set (Finset ι)).Nonempty :=
  Order.Antichain.coe_nonempty.mpr α.ne_bot

variable {ι : Type*} [Fintype ι]

/-- The parthood distribution `f̃_α` assigning `0` (`false`) to exactly the elements of `α` and
their subsets, and `1` (`true`) elsewhere (`Section 3.2`, line 227). -/
noncomputable def parthoodOfWeakSynergy (α : SynergyAntichain ι) : ParthoodDist ι where
  toFun b := by
    classical
    exact decide (¬ ∃ a ∈ α.toAntichain, b ⊆ a)
  map_empty' := by
    classical
    simp only [decide_eq_false_iff_not, not_not]
    obtain ⟨a, ha⟩ := set_nonempty_of_synergyAntichain α
    exact ⟨a, ha, Finset.empty_subset a⟩
  map_univ' := by
    classical
    simp only [decide_eq_true_eq, not_exists, not_and]
    intro a ha hsub
    exact ne_univ_of_mem_synergyAntichain α ha
      (Finset.eq_univ_iff_forall.mpr fun x ↦ hsub (Finset.mem_univ x))
  monotone' b₁ b₂ hbb := by
    classical
    simp only [Bool.le_iff_imp, decide_eq_true_eq, not_exists, not_and]
    intro h a ha hb₂a
    exact h a ha (hbb.trans hb₂a)

/-- Evaluation criterion (`= true`) for `parthoodOfWeakSynergy α`. -/
@[simp] lemma parthoodOfWeakSynergy_apply (α : SynergyAntichain ι) (b : Finset ι) :
    parthoodOfWeakSynergy α b = true ↔ ¬ ∃ a ∈ α.toAntichain, b ⊆ a := by
  classical
  simp [parthoodOfWeakSynergy]

/-- Evaluation criterion (`= false`) for `parthoodOfWeakSynergy α`. -/
@[simp] lemma parthoodOfWeakSynergy_apply_false (α : SynergyAntichain ι) (b : Finset ι) :
    parthoodOfWeakSynergy α b = false ↔ ∃ a ∈ α.toAntichain, b ⊆ a := by
  classical
  simp [parthoodOfWeakSynergy]

/-- Lower set `{ b : Finset ι | f b = false }` associated to a parthood distribution `f`. -/
def falseLowerSet (f : ParthoodDist ι) : LowerSet (Finset ι) :=
  ⟨{ b : Finset ι | f b = false }, fun _ _ h ha ↦ f.of_subset_false h ha⟩

/-- The antichain `α̃_f` of `⊆`-maximal subsets `a` with `f(a) = 0` (Equation 23). -/
def maximalZeroAntichainOfParthood (f : ParthoodDist ι) : SynergyAntichain ι where
  toAntichain := (falseLowerSet f).maximalAntichain
  ne_bot hbot := by
    have hmem : (∅ : Finset ι) ∈ falseLowerSet f := f.map_empty
    rw [← (falseLowerSet f).lowerClosure_maximalAntichain, hbot] at hmem
    simp at hmem
  ne_singleton_univ hsing := by
    have hmem : (Finset.univ : Finset ι) ∈ (falseLowerSet f).maximalAntichain := by
      rw [hsing, Order.Antichain.mem_singleton_iff]
    have h0 : f Finset.univ = false := hmem.1
    simp at h0

/-- Membership characterization for `maximalZeroAntichainOfParthood f` (Equation 23). -/
@[simp] lemma mem_maximalZeroAntichainOfParthood_iff (f : ParthoodDist ι) (a : Finset ι) :
    a ∈ (maximalZeroAntichainOfParthood f).toAntichain ↔
      f a = false ∧ ∀ b : Finset ι, a ⊂ b → f b = true := by
  change Maximal (fun b : Finset ι ↦ f b = false) a ↔ _
  simp only [Maximal]
  refine ⟨fun ⟨ha, hmax⟩ ↦ ⟨ha, fun b hb ↦ ?_⟩, fun ⟨ha, hmax⟩ ↦ ⟨ha, fun b hb hab ↦ ?_⟩⟩
  · cases hfb : f b with
    | true => rfl
    | false => exact absurd (hmax hfb hb.1) (not_le_of_gt hb)
  · by_contra hba
    have hlt : a ⊂ b := lt_of_le_of_ne hab fun h ↦ hba (h ▸ le_rfl)
    have hfb := hmax b hlt
    rw [hb] at hfb
    cases hfb

/-- Left inverse: `maximalZeroAntichainOfParthood (parthoodOfWeakSynergy α) = α`. -/
@[simp] theorem maximalZeroAntichainOfParthood_parthoodOfWeakSynergy (α : SynergyAntichain ι) :
    maximalZeroAntichainOfParthood (parthoodOfWeakSynergy α) = α := by
  apply SynergyAntichain.ext
  have hlow : falseLowerSet (parthoodOfWeakSynergy α) =
      lowerClosure (α.toAntichain : Set (Finset ι)) := by
    ext b
    simp [falseLowerSet, mem_lowerClosure]
  change (falseLowerSet (parthoodOfWeakSynergy α)).maximalAntichain = α.toAntichain
  rw [hlow, LowerSet.maximalAntichain_lowerClosure]

/-- Right inverse: `parthoodOfWeakSynergy (maximalZeroAntichainOfParthood f) = f`. -/
@[simp] theorem parthoodOfWeakSynergy_maximalZeroAntichainOfParthood (f : ParthoodDist ι) :
    parthoodOfWeakSynergy (maximalZeroAntichainOfParthood f) = f := by
  ext b
  rw [Bool.eq_iff_iff, parthoodOfWeakSynergy_apply]
  have hmem :
      (∃ a ∈ (maximalZeroAntichainOfParthood f).toAntichain, b ⊆ a) ↔
        b ∈ lowerClosure ((falseLowerSet f).maximalAntichain : Set (Finset ι)) := Iff.rfl
  rw [hmem, (falseLowerSet f).lowerClosure_maximalAntichain]
  change ¬ f b = false ↔ f b = true
  cases f b <;> simp

/-- Synergy ordering `α ⪯' β ↔ f̃_β ⊑ f̃_α` on `SynergyAntichain ι` (Equation 22). -/
instance instPartialOrderSynergyAntichain : PartialOrder (SynergyAntichain ι) where
  le α β := parthoodOfWeakSynergy β ≤ parthoodOfWeakSynergy α
  le_refl _ := le_refl _
  le_trans _ _ _ hαβ hβγ := le_trans hβγ hαβ
  le_antisymm _ _ hαβ hβα := by
    have h := le_antisymm hβα hαβ
    have := congrArg maximalZeroAntichainOfParthood h
    simpa using this

/-- Definitional unfolding of `≤` on `SynergyAntichain ι` (Equation 22). -/
lemma synergyAntichain_le_def {α β : SynergyAntichain ι} :
    α ≤ β ↔ parthoodOfWeakSynergy β ≤ parthoodOfWeakSynergy α := Iff.rfl

/-- Characterization of `α ≤ β` on `SynergyAntichain ι`: every `b ∈ β` is contained in some
`a ∈ α` (i.e. `β.toAntichain ≤ α.toAntichain` in `Order.Antichain (Finset ι)`). -/
theorem synergyAntichain_le_iff {α β : SynergyAntichain ι} :
    α ≤ β ↔ ∀ b ∈ β.toAntichain, ∃ a ∈ α.toAntichain, b ⊆ a := by
  rw [synergyAntichain_le_def, ParthoodDist.le_iff_false]
  simp only [parthoodOfWeakSynergy_apply_false]
  refine ⟨fun h b hb ↦ h b ⟨b, hb, Finset.Subset.refl b⟩, ?_⟩
  rintro h c ⟨b, hb, hcb⟩
  obtain ⟨a, ha, hba⟩ := h b hb
  exact ⟨a, ha, hcb.trans hba⟩

/-- Order isomorphism `(𝒮, ⪯') ≃o (ParthoodDist ι)ᵒᵈ` between the synergy lattice and the
order-dual parthood lattice (`Section 3.2`, line 238). -/
noncomputable def weakSynergyOrderIso : SynergyAntichain ι ≃o (ParthoodDist ι)ᵒᵈ where
  toFun α := OrderDual.toDual (parthoodOfWeakSynergy α)
  invFun f := maximalZeroAntichainOfParthood (OrderDual.ofDual f)
  left_inv := maximalZeroAntichainOfParthood_parthoodOfWeakSynergy
  right_inv f := by simp [parthoodOfWeakSynergy_maximalZeroAntichainOfParthood]
  map_rel_iff' := Iff.rfl

/-- Evaluation of `weakSynergyOrderIso` at `α`. -/
@[simp] lemma weakSynergyOrderIso_apply (α : SynergyAntichain ι) :
    weakSynergyOrderIso α = OrderDual.toDual (parthoodOfWeakSynergy α) := rfl

/-- Evaluation of `weakSynergyOrderIso.symm` at `f`. -/
@[simp] lemma weakSynergyOrderIso_symm_apply (f : (ParthoodDist ι)ᵒᵈ) :
    weakSynergyOrderIso.symm f = maximalZeroAntichainOfParthood (OrderDual.ofDual f) := rfl

noncomputable instance instLatticeSynergyAntichain :
    Lattice (SynergyAntichain ι) where
  inf α β := maximalZeroAntichainOfParthood (parthoodOfWeakSynergy α ⊔ parthoodOfWeakSynergy β)
  sup α β := maximalZeroAntichainOfParthood (parthoodOfWeakSynergy α ⊓ parthoodOfWeakSynergy β)
  inf_le_left α β := by
    rw [synergyAntichain_le_def, parthoodOfWeakSynergy_maximalZeroAntichainOfParthood]
    exact le_sup_left
  inf_le_right α β := by
    rw [synergyAntichain_le_def, parthoodOfWeakSynergy_maximalZeroAntichainOfParthood]
    exact le_sup_right
  le_inf α β γ hαβ hαγ := by
    rw [synergyAntichain_le_def, parthoodOfWeakSynergy_maximalZeroAntichainOfParthood]
    exact sup_le hαβ hαγ
  le_sup_left α β := by
    rw [synergyAntichain_le_def, parthoodOfWeakSynergy_maximalZeroAntichainOfParthood]
    exact inf_le_left
  le_sup_right α β := by
    rw [synergyAntichain_le_def, parthoodOfWeakSynergy_maximalZeroAntichainOfParthood]
    exact inf_le_right
  sup_le α β γ hαγ hβγ := by
    rw [synergyAntichain_le_def, parthoodOfWeakSynergy_maximalZeroAntichainOfParthood]
    exact le_inf hαγ hβγ

/-- `parthoodOfWeakSynergy` sends meet in `SynergyAntichain` to join in `ParthoodDist`. -/
@[simp] lemma parthoodOfWeakSynergy_inf (α β : SynergyAntichain ι) :
    parthoodOfWeakSynergy (α ⊓ β) = parthoodOfWeakSynergy α ⊔ parthoodOfWeakSynergy β :=
  parthoodOfWeakSynergy_maximalZeroAntichainOfParthood _

/-- `parthoodOfWeakSynergy` sends join in `SynergyAntichain` to meet in `ParthoodDist`. -/
@[simp] lemma parthoodOfWeakSynergy_sup (α β : SynergyAntichain ι) :
    parthoodOfWeakSynergy (α ⊔ β) = parthoodOfWeakSynergy α ⊓ parthoodOfWeakSynergy β :=
  parthoodOfWeakSynergy_maximalZeroAntichainOfParthood _

noncomputable instance instDistribLatticeSynergyAntichain :
    DistribLattice (SynergyAntichain ι) where
  le_sup_inf α β γ := by
    rw [synergyAntichain_le_def, parthoodOfWeakSynergy_inf, parthoodOfWeakSynergy_sup,
      parthoodOfWeakSynergy_sup, parthoodOfWeakSynergy_sup, parthoodOfWeakSynergy_inf]
    exact inf_sup_le

noncomputable instance instBoundedOrderSynergyAntichain [DecidableEq ι] [Nonempty ι] :
    BoundedOrder (SynergyAntichain ι) where
  bot := maximalZeroAntichainOfParthood ⊤
  top := maximalZeroAntichainOfParthood ⊥
  bot_le α := by
    rw [synergyAntichain_le_def, parthoodOfWeakSynergy_maximalZeroAntichainOfParthood]
    exact le_top
  le_top α := by
    rw [synergyAntichain_le_def, parthoodOfWeakSynergy_maximalZeroAntichainOfParthood]
    exact bot_le

noncomputable instance instFintypeSynergyAntichain [DecidableEq ι] :
    Fintype (SynergyAntichain ι) :=
  Fintype.ofEquiv (ParthoodDist ι)ᵒᵈ weakSynergyOrderIso.symm.toEquiv

noncomputable instance instDecidableLESynergyAntichain :
    DecidableRel (α := SynergyAntichain ι) (· ≤ ·) :=
  fun _ _ ↦ Classical.propDecidable _

section Moebius

variable [DecidableEq ι] [Nonempty ι]

/-- Weak synergy `I_ws(α : T)` evaluated at an antichain `α ∈ 𝒮` via `parthoodOfWeakSynergy α`
(Equation 21): `I_ws(α : T) = ∑_{g ⊒ f̃_α} atom(g)`. -/
noncomputable def weakSynergyOfAntichain (atom : ParthoodDist ι → ℝ)
    (α : SynergyAntichain ι) : ℝ :=
  ∑ g ∈ Finset.Ici (parthoodOfWeakSynergy α), atom g

/-- Equation 21: `weakSynergyOfAntichain atom α` equals the sum over all `g` assigning `0` to
every element of `α`. -/
theorem weakSynergyOfAntichain_eq_sum_mem (atom : ParthoodDist ι → ℝ)
    (α : SynergyAntichain ι)
    [DecidablePred fun g : ParthoodDist ι ↦ ∀ a ∈ α.toAntichain, g a = false] :
    weakSynergyOfAntichain atom α =
      ∑ g : ParthoodDist ι with ∀ a ∈ α.toAntichain, g a = false, atom g := by
  rw [weakSynergyOfAntichain]
  congr 1
  ext g
  simp only [mem_Ici, mem_filter, mem_univ, true_and, ParthoodDist.le_iff_false,
    parthoodOfWeakSynergy_apply_false]
  refine ⟨fun h a ha ↦ h a ⟨a, ha, Finset.Subset.refl a⟩, ?_⟩
  rintro h b ⟨a, ha, hba⟩
  exact g.of_subset_false hba (h a ha)

/-- Equation 24: `weakSynergyOfAntichain atom α = ∑_{β ⪯' α} atom(f̃_β)`. -/
theorem weakSynergyOfAntichain_eq_sum_antichain (atom : ParthoodDist ι → ℝ)
    (α : SynergyAntichain ι) :
    weakSynergyOfAntichain atom α =
      ∑ β : SynergyAntichain ι with β ≤ α, atom (parthoodOfWeakSynergy β) := by
  rw [weakSynergyOfAntichain]
  refine Finset.sum_bij (fun g _ ↦ maximalZeroAntichainOfParthood g) ?_ ?_ ?_ ?_
  · intro g hg
    rw [mem_Ici] at hg
    simp only [mem_filter, mem_univ, true_and, synergyAntichain_le_def,
      parthoodOfWeakSynergy_maximalZeroAntichainOfParthood]
    exact hg
  · intro g₁ _ g₂ _ h
    have h' := congrArg parthoodOfWeakSynergy h
    simpa using h'
  · intro β hβ
    simp only [mem_filter, mem_univ, true_and, synergyAntichain_le_def] at hβ
    exact ⟨parthoodOfWeakSynergy β, mem_Ici.mpr hβ,
      maximalZeroAntichainOfParthood_parthoodOfWeakSynergy β⟩
  · intro g _
    rw [parthoodOfWeakSynergy_maximalZeroAntichainOfParthood]

/-- Möbius-inverted atom weights `Π(f) = ∑_{g ⊒ f} μ(f, g) I_ws(α̃_g : T)` from a weak synergy
measure `I_ws : 𝒮 → ℝ` (`Section 3.2`, Equation 24). -/
noncomputable def atomsOfWeakSynergy (I_ws : SynergyAntichain ι → ℝ)
    (f : ParthoodDist ι) : ℝ :=
  ∑ g ∈ Finset.Ici f,
    IncidenceAlgebra.mu ℝ f g * I_ws (weakSynergyOrderIso.symm (OrderDual.toDual g))

/-- Existence of a weak-synergy-based PID: `atomsOfWeakSynergy I_ws` recovers `I_ws` at every
antichain `α ∈ 𝒮` (Equations 21 and 24). -/
theorem weakSynergyOfAntichain_atomsOfWeakSynergy (I_ws : SynergyAntichain ι → ℝ)
    (α : SynergyAntichain ι) :
    weakSynergyOfAntichain (atomsOfWeakSynergy I_ws) α = I_ws α := by
  let f := parthoodOfWeakSynergy α
  let G : ParthoodDist ι → ℝ :=
    fun g ↦ I_ws (weakSynergyOrderIso.symm (OrderDual.toDual g))
  have h1 : weakSynergyOfAntichain (atomsOfWeakSynergy I_ws) α =
      ∑ y ∈ Finset.Ici f, ∑ z ∈ Finset.Ici y, IncidenceAlgebra.mu ℝ y z * G z := rfl
  rw [h1, Finset.sum_sigma' (Finset.Ici f) fun y ↦ Finset.Ici y]
  have hswap : ∑ p ∈ (Finset.Ici f).sigma fun y ↦ Finset.Ici y,
      IncidenceAlgebra.mu ℝ p.1 p.2 * G p.2 =
      ∑ q ∈ (Finset.Ici f).sigma fun z ↦ Finset.Icc f z,
      IncidenceAlgebra.mu ℝ q.2 q.1 * G q.1 := by
    refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_sigma, mem_Ici, mem_Icc] at hp ⊢
      exact ⟨hp.1.trans hp.2, hp.1, hp.2⟩
    · intro q hq
      simp only [mem_sigma, mem_Ici, mem_Icc] at hq ⊢
      exact ⟨hq.2.1, hq.2.2⟩
    · intro _ _
      rfl
    · intro _ _
      rfl
    · intro _ _
      rfl
  rw [hswap, ← Finset.sum_sigma' (Finset.Ici f) (fun z ↦ Finset.Icc f z)
    (fun z y ↦ IncidenceAlgebra.mu ℝ y z * G z)]
  simp_rw [← Finset.sum_mul, IncidenceAlgebra.sum_Icc_mu_left]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_Ici, le_refl, ↓reduceIte]
  change I_ws (weakSynergyOrderIso.symm (weakSynergyOrderIso α)) = I_ws α
  rw [weakSynergyOrderIso.symm_apply_apply]

/-- Uniqueness of the Möbius-inverted atom solution on `(ParthoodDist ι)ᵒᵈ` (`Section 3.2`,
line 246): any atom weights `atom` inducing `I_ws` equal `atomsOfWeakSynergy I_ws`. -/
theorem atomsOfWeakSynergy_unique {I_ws : SynergyAntichain ι → ℝ}
    {atom : ParthoodDist ι → ℝ}
    (h : ∀ α : SynergyAntichain ι, weakSynergyOfAntichain atom α = I_ws α) :
    atom = atomsOfWeakSynergy I_ws := by
  ext f
  have hG : ∀ g : ParthoodDist ι,
      I_ws (weakSynergyOrderIso.symm (OrderDual.toDual g)) = ∑ x ∈ Finset.Ici g, atom x := by
    intro g
    rw [← h (weakSynergyOrderIso.symm (OrderDual.toDual g)), weakSynergyOfAntichain,
      weakSynergyOrderIso_symm_apply, OrderDual.ofDual_toDual,
      parthoodOfWeakSynergy_maximalZeroAntichainOfParthood]
  exact IncidenceAlgebra.moebius_inversion_top atom
    (fun g ↦ I_ws (weakSynergyOrderIso.symm (OrderDual.toDual g))) hG f

/-- Consistency of a weak-synergy-based PID (Equations 19–20): if `I_ws` satisfies self-synergy
`I_ws {a} = I_cmi a` on all proper subsets `a ≠ univ`, and `I_mi`, `I_cmi` satisfy the chain rule
with `I_mi ∅ = 0`, then `atomsOfWeakSynergy I_ws` satisfies `IsConsistentAtoms I_mi`. -/
theorem atomsOfWeakSynergy_consistent {I_mi I_cmi : Finset ι → ℝ}
    {I_ws : SynergyAntichain ι → ℝ}
    (hchain : ∀ a : Finset ι, I_mi a + I_cmi a = I_mi Finset.univ)
    (hmi0 : I_mi ∅ = 0)
    (hself : ∀ (a : Finset ι) (ha : a ≠ Finset.univ),
      I_ws ⟨Order.Antichain.singleton a, Order.Antichain.singleton_ne_bot a,
        fun h ↦ ha (Order.Antichain.singleton_injective h)⟩ = I_cmi a) :
    IsConsistentAtoms I_mi (atomsOfWeakSynergy I_ws) := by
  classical
  refine (weakSynergy_self_iff_consistent hchain hmi0).mpr fun a ↦ ?_
  by_cases ha : a = Finset.univ
  · subst ha
    have hws0 : weakSynergyOfSet (atomsOfWeakSynergy I_ws) {Finset.univ} = 0 := by
      rw [weakSynergyOfSet_def]
      refine Finset.sum_eq_zero fun f hf ↦ ?_
      simp only [mem_filter, mem_univ, true_and, mem_singleton, forall_eq,
        ParthoodDist.map_univ] at hf
      cases hf
    have hcmi0 : I_cmi Finset.univ = 0 := by linarith [hchain Finset.univ]
    rw [hws0, hcmi0]
  · let αa : SynergyAntichain ι :=
      ⟨Order.Antichain.singleton a, Order.Antichain.singleton_ne_bot a,
        fun h ↦ ha (Order.Antichain.singleton_injective h)⟩
    have hws_eq : weakSynergyOfSet (atomsOfWeakSynergy I_ws) {a} =
        weakSynergyOfAntichain (atomsOfWeakSynergy I_ws) αa := by
      rw [weakSynergyOfAntichain_eq_sum_mem, weakSynergyOfSet_def]
      congr 1; ext f; simp [αa]
    rw [hws_eq, weakSynergyOfAntichain_atomsOfWeakSynergy, hself a ha]

end Moebius

/-- Conversion from synergy-indexed atom notation `Π̃(α) := Π(f̃_α)` to redundancy-indexed atom
notation `Π(β) := Π(f_β)` (Equation 25, left). -/
theorem atomConversion_eq_of_synergy (atom : ParthoodDist ι → ℝ) (α : SynergyAntichain ι) :
    atom (parthoodOfWeakSynergy α) =
      atom (parthoodOfRedundancy (minimalAntichainOfParthood (parthoodOfWeakSynergy α))) := by
  rw [parthoodOfRedundancy_minimalAntichainOfParthood]

/-- Conversion from redundancy-indexed atom notation `Π(α) := Π(f_α)` to synergy-indexed atom
notation `Π̃(β) := Π(f̃_β)` (Equation 25, right). -/
theorem atomConversion_eq_of_redundancy (atom : ParthoodDist ι → ℝ) (α : RedundancyAntichain ι) :
    atom (parthoodOfRedundancy α) =
      atom (parthoodOfWeakSynergy (maximalZeroAntichainOfParthood (parthoodOfRedundancy α))) := by
  rw [parthoodOfWeakSynergy_maximalZeroAntichainOfParthood]

/-- Combined conversion identities between redundancy-indexed and synergy-indexed atom
notations (Equation 25). -/
theorem atomConversion_eq (atom : ParthoodDist ι → ℝ) :
    (∀ α : SynergyAntichain ι,
      atom (parthoodOfWeakSynergy α) =
        atom (parthoodOfRedundancy (minimalAntichainOfParthood (parthoodOfWeakSynergy α)))) ∧
    (∀ α : RedundancyAntichain ι,
      atom (parthoodOfRedundancy α) =
        atom (parthoodOfWeakSynergy
          (maximalZeroAntichainOfParthood (parthoodOfRedundancy α)))) :=
  ⟨atomConversion_eq_of_synergy atom, atomConversion_eq_of_redundancy atom⟩

/-! ### Counterexamples for Equation (23) and Equation (24) Discrepancies -/

/-- The literal Equation (23) formula `{a | f a = false ∧ ¬ ∃ b ⊂ a, f b = false}` collapses to
`{∅}` for every parthood distribution `f` because `f ∅ = false` and `∅ ⊂ a` for all `a ≠ ∅`. -/
theorem literalEq23ZeroSet_eq_singleton_empty (f : ParthoodDist ι) :
    { a : Finset ι | f a = false ∧ ∀ b : Finset ι, b ⊂ a → f b = true } = {∅} := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hmin⟩ ↦ ?_, ?_⟩
  · by_contra ha0
    have hempty : (∅ : Finset ι) ⊂ a :=
      Finset.empty_ssubset.mpr (Finset.nonempty_iff_ne_empty.mpr ha0)
    have h0 := hmin ∅ hempty
    simp at h0
  · rintro rfl
    exact ⟨f.map_empty, fun b hb ↦ False.elim (Finset.not_ssubset_empty b hb)⟩

/-- Counterexample on `Fin 2` (`main.tex` line 240, Eq. 23): for `f = ⊤`, the literal Eq. (23)
set `{∅}` differs from `(maximalZeroAntichainOfParthood ⊤).toAntichain = {{0}, {1}}`. -/
theorem not_literalEq23_eq_maximalZeroAntichain_fin2 :
    { a : Finset (Fin 2) | (⊤ : ParthoodDist (Fin 2)) a = false ∧
      ∀ b : Finset (Fin 2), b ⊂ a → (⊤ : ParthoodDist (Fin 2)) b = true } ≠
      ((maximalZeroAntichainOfParthood (⊤ : ParthoodDist (Fin 2))).toAntichain :
        Set (Finset (Fin 2))) := by
  rw [literalEq23ZeroSet_eq_singleton_empty]
  intro h
  have hmem : ({0} : Finset (Fin 2)) ∈
      (maximalZeroAntichainOfParthood (⊤ : ParthoodDist (Fin 2))).toAntichain := by
    rw [mem_maximalZeroAntichainOfParthood_iff]
    refine ⟨by decide, fun b hb ↦ ?_⟩
    revert b hb
    decide
  change ({0} : Finset (Fin 2)) ∈
    ((maximalZeroAntichainOfParthood (⊤ : ParthoodDist (Fin 2))).toAntichain :
      Set (Finset (Fin 2))) at hmem
  rw [← h, Set.mem_singleton_iff] at hmem
  revert hmem
  decide

private def singletonZeroSynergyFin2 : SynergyAntichain (Fin 2) where
  toAntichain := Order.Antichain.singleton ({0} : Finset (Fin 2))
  ne_bot := by simp
  ne_singleton_univ h := by
    have hm : ({0} : Finset (Fin 2)) ∈
        Order.Antichain.singleton (Finset.univ : Finset (Fin 2)) := by
      rw [← h]
      simp
    rw [Order.Antichain.mem_singleton_iff] at hm
    revert hm
    decide

/-- Counterexample on `Fin 2` (`main.tex` line 244, Eq. 24): with `α = {{0}}` and `atom = 1_{⊤}`,
`weakSynergyOfAntichain atom α = 1`, whereas the reversed upwards sum
`∑ β with α ≤ β, atom (parthoodOfWeakSynergy β) = 0`. -/
theorem not_weakSynergyOfAntichain_eq_sum_upwards_fin2 :
    ∃ (atom : ParthoodDist (Fin 2) → ℝ) (α : SynergyAntichain (Fin 2)),
      weakSynergyOfAntichain atom α ≠
        ∑ β : SynergyAntichain (Fin 2) with α ≤ β, atom (parthoodOfWeakSynergy β) := by
  let atom : ParthoodDist (Fin 2) → ℝ := fun g ↦ if g = ⊤ then 1 else 0
  refine ⟨atom, singletonZeroSynergyFin2, ?_⟩
  have htop_mem : (⊤ : ParthoodDist (Fin 2)) ∈
      Finset.Ici (parthoodOfWeakSynergy singletonZeroSynergyFin2) := by
    rw [Finset.mem_Ici]
    exact le_top
  have hlhs : weakSynergyOfAntichain atom singletonZeroSynergyFin2 = 1 := by
    rw [weakSynergyOfAntichain]
    have hsum :
        (∑ g ∈ Finset.Ici (parthoodOfWeakSynergy singletonZeroSynergyFin2), atom g) =
          ∑ g ∈ Finset.Ici (parthoodOfWeakSynergy singletonZeroSynergyFin2),
            if g = ⊤ then (1 : ℝ) else 0 := rfl
    rw [hsum, Finset.sum_ite_eq']
    simp [htop_mem]
  have hrhs :
      (∑ β : SynergyAntichain (Fin 2) with singletonZeroSynergyFin2 ≤ β,
        atom (parthoodOfWeakSynergy β)) = 0 := by
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hβ
    have hne : parthoodOfWeakSynergy β ≠ (⊤ : ParthoodDist (Fin 2)) := by
      intro heq
      have h1 : parthoodOfWeakSynergy β ({1} : Finset (Fin 2)) = true := by
        rw [parthoodOfWeakSynergy_apply]
        rintro ⟨b, hb, h1b⟩
        obtain ⟨a, ha, hba⟩ := (synergyAntichain_le_iff.mp hβ) b hb
        change a ∈ Order.Antichain.singleton ({0} : Finset (Fin 2)) at ha
        rw [Order.Antichain.mem_singleton_iff] at ha
        subst ha
        have h10 : ({1} : Finset (Fin 2)) ⊆ {0} := h1b.trans hba
        revert h10
        decide
      rw [heq, ParthoodDist.top_apply] at h1
      revert h1
      decide
    simp [atom, hne]
  rw [hlhs, hrhs]
  norm_num

end SynergyLattice

end

end Papers.arxiv_2306_00734
