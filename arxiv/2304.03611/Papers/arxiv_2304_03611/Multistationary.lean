module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo R. Mendoza, Dylan Antonio SJ.
   Talabis, Editha C. Jose, Lauro L. Fontanil, "Absolute Concentration Robustness in Rank-One
   Kinetic Systems", arXiv:2304.03611v1, https://arxiv.org/abs/2304.03611v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.ReactionNetwork.LogParam

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eduardo R. Mendoza, Dylan Antonio SJ.
Talabis, Editha C. Jose, Lauro L. Fontanil, "Absolute Concentration Robustness in Rank-One
Kinetic Systems", arXiv:2304.03611v1, https://arxiv.org/abs/2304.03611v1. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

/-!
# Necessary Condition for ACR in Multistationary Rank-One Kinetic Systems

Formalization of Section 4 of Eduardo R. Mendoza, Dylan Antonio SJ. Talabis, Editha C. Jose, and
Lauro L. Fontanil, *Absolute Concentration Robustness in Rank-One Kinetic Systems*
(`arXiv:2304.03611v1`):

1. **Theorem 4.1.1 (`stoichSubspace_le_speciesHyperplane_of_isMultistationary`,
   `basis_apply_eq_zero_of_isMultistationary`)**: If a chemical reaction network `N` has
   stoichiometric rank one and `(N, K)` is multistationary, then the stoichiometric line `S` lies
   inside the species hyperplane `H_X` of every ACR species `X`, i.e., `v X = 0` for every
   `v ∈ S` (in particular, every basis vector `v` of `S`).
2. **Corollary 4.1.1 (`numACRSpecies_le_sub_card_support`)**: For any nonzero `v ∈ S` (in
   particular any basis vector of `S`), `m_ACR ≤ m - |supp v|`.
3. **Definition 4.1.1 & Corollary 4.1.2 (`not_hasACR_of_isCoConservative_of_isMultistationary`,
   `numACRSpecies_eq_zero_of_isCoConservative_of_isMultistationary`)**: If `N` is rank-one and
   co-conservative (`S` contains a strictly positive vector) and `(N, K)` is multistationary,
   then `(N, K)` has no ACR species (`m_ACR = 0`).
4. **Section 4.2 Examples (`exampleClass1AltC`, `exampleClass2Alt`)**: Rank-one networks from
   Pantea–Voitiuk Classes `1-alt^c` (five species `{A, B, C, D, E}`, basis vector
   `(1, 1, 1, 0, -1)` vanishing at `D`) and `2-alt` (three species `{X, Y, Z}`, basis vector
   `(2, 1, 0)` vanishing at `Z`), together with explicit steady-state polynomial equations and
   multistationarity witnesses.
-/

public section

open Finset Function Dynamics

namespace Papers.arxiv_2304_03611

/-! ### 1. Necessary Condition for ACR in Rank-One Multistationary Systems (Section 4.1) -/

section NecessaryCondition

/-- **Theorem 4.1.1 (hyperplane form)**: If `N` has stoichiometric rank one, `(N, K)` is
multistationary, and `X` is an ACR species of `(N, K)`, then the stoichiometric subspace `S` lies
in the species hyperplane `H_X = {w | w X = 0}`. -/
theorem stoichSubspace_le_speciesHyperplane_of_isMultistationary
    {S : Type*} [Finite S] {N : ReactionNetwork S} (hrank : N.rank = 1)
    {K : (S → ℝ) → ↥N.reactions → ℝ} (hmulti : N.IsMultistationary K)
    {X : S} (hacr : N.HasACR K X) :
    N.stoichSubspace ≤ speciesHyperplane S X := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hne, hdiff_mem⟩ := hmulti
  have hdiff_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  let d : ↥N.stoichSubspace := ⟨x₁ - x₂, hdiff_mem⟩
  have hd_ne : d ≠ 0 := fun h ↦ hdiff_ne (congrArg Subtype.val h)
  have hspan : Submodule.span ℝ ({d} : Set ↥N.stoichSubspace) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_singleton hd_ne, ← ReactionNetwork.rank_def, hrank])
  intro w hw
  have hw_top : (⟨w, hw⟩ : ↥N.stoichSubspace) ∈ Submodule.span ℝ ({d} : Set ↥N.stoichSubspace) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw_top
  have hw_eq : w = c • (x₁ - x₂) := (congrArg Subtype.val hc).symm
  have hx_eq : x₁ X = x₂ X := hacr.2 x₁ hx₁ x₂ hx₂
  rw [mem_speciesHyperplane_iff, hw_eq, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hx_eq, sub_self,
    mul_zero]

/-- **Theorem 4.1.1 (coordinate form)**: Under the hypotheses of Theorem 4.1.1, every vector
`v ∈ N.stoichSubspace` (and in particular every basis vector of `N.stoichSubspace`) satisfies
`v X = 0`. -/
theorem basis_apply_eq_zero_of_isMultistationary
    {S : Type*} [Finite S] {N : ReactionNetwork S} (hrank : N.rank = 1)
    {K : (S → ℝ) → ↥N.reactions → ℝ} (hmulti : N.IsMultistationary K)
    {X : S} (hacr : N.HasACR K X) {v : S → ℝ} (hv : v ∈ N.stoichSubspace) :
    v X = 0 :=
  stoichSubspace_le_speciesHyperplane_of_isMultistationary hrank hmulti hacr hv

/-- **Corollary 4.1.1**: Let `m_ACR` be the number of ACR species of a rank-one multistationary
kinetic system `(N, K)`, and let `v ∈ N.stoichSubspace` (for instance, any basis vector of
`N.stoichSubspace`). Then `m_ACR ≤ m - |supp v|`. -/
theorem numACRSpecies_le_sub_card_support
    {S : Type*} [Fintype S] {N : ReactionNetwork S} (hrank : N.rank = 1)
    {K : (S → ℝ) → ↥N.reactions → ℝ} (hmulti : N.IsMultistationary K)
    {v : S → ℝ} (hv : v ∈ N.stoichSubspace) :
    N.numACRSpecies K ≤
      N.numSpecies -
        (@Finset.filter S (fun s : S ↦ v s ≠ 0) (Classical.decPred _) Finset.univ).card := by
  classical
  let acrFin : Finset S := Finset.univ.filter fun X ↦ N.HasACR K X
  let suppFin : Finset S := Finset.univ.filter fun s ↦ v s ≠ 0
  have hsub : acrFin ⊆ Finset.univ \ suppFin := by
    intro X hX
    have hacr : N.HasACR K X := (Finset.mem_filter.mp hX).2
    have hv0 : v X = 0 := basis_apply_eq_zero_of_isMultistationary hrank hmulti hacr hv
    simp [suppFin, hv0]
  have hcard_le : acrFin.card ≤ (Finset.univ \ suppFin).card := Finset.card_le_card hsub
  have hsdiff : (Finset.univ \ suppFin).card = Fintype.card S - suppFin.card := by
    rw [Finset.card_sdiff]
    simp
  have hsupp_eq :
      suppFin = @Finset.filter S (fun s : S ↦ v s ≠ 0) (Classical.decPred _) Finset.univ := by
    ext s; simp [suppFin]
  rw [ReactionNetwork.numACRSpecies_def, ReactionNetwork.numSpecies_def]
  calc
    (@Finset.filter S (fun X ↦ N.HasACR K X) (Classical.decPred _) Finset.univ).card
        = acrFin.card := by congr 1
    _ ≤ (Finset.univ \ suppFin).card := hcard_le
    _ = Fintype.card S - suppFin.card := hsdiff
    _ = Fintype.card S -
          (@Finset.filter S (fun s : S ↦ v s ≠ 0) (Classical.decPred _) Finset.univ).card := by
        rw [hsupp_eq]

/-- **Corollary 4.1.2 (species form)**: If a rank-one and co-conservative network
(`Definition 4.1.1`) is multistationary, then it has no ACR species. -/
theorem not_hasACR_of_isCoConservative_of_isMultistationary
    {S : Type*} [Finite S] {N : ReactionNetwork S} (hrank : N.rank = 1)
    (hcocon : N.IsCoConservative) {K : (S → ℝ) → ↥N.reactions → ℝ}
    (hmulti : N.IsMultistationary K) (X : S) :
    ¬ N.HasACR K X := by
  intro hacr
  obtain ⟨v, hv_mem, hv_pos⟩ := hcocon
  have hv0 : v X = 0 := basis_apply_eq_zero_of_isMultistationary hrank hmulti hacr hv_mem
  linarith [hv_pos X]

/-- **Corollary 4.1.2 (count form)**: A multistationary rank-one co-conservative kinetic system
satisfies `m_ACR = 0`. -/
theorem numACRSpecies_eq_zero_of_isCoConservative_of_isMultistationary
    {S : Type*} [Fintype S] {N : ReactionNetwork S} (hrank : N.rank = 1)
    (hcocon : N.IsCoConservative) {K : (S → ℝ) → ↥N.reactions → ℝ}
    (hmulti : N.IsMultistationary K) :
    N.numACRSpecies K = 0 := by
  classical
  rw [ReactionNetwork.numACRSpecies_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro X _
  exact not_hasACR_of_isCoConservative_of_isMultistationary hrank hcocon hmulti X

end NecessaryCondition

/-! ### 2. Examples from Multistationary Rank-One Mass-Action Systems (Section 4.2) -/

section Examples

/-! #### Example 4.2.1: Class 1-alt^c (`{A, B, C, D, E}`, `v = (1, 1, 1, 0, -1)`) -/

/-- Helper stoichiometric vector in `Fin 5 → ℕ` for Example 4.2.1. -/
@[expose] def vec5 (a b c d e : ℕ) : Fin 5 → ℕ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e

/-- Reaction 1 of Example 4.2.1: `B + 2C + 2E → A + 2B + 3C + E`. -/
@[expose] def c1AltR1 : (Fin 5 → ℕ) × (Fin 5 → ℕ) := (vec5 0 1 2 0 2, vec5 1 2 3 0 1)
/-- Reaction 2 of Example 4.2.1: `2A + 2B + C + 2D + E → A + B + 2D + 2E`. -/
@[expose] def c1AltR2 : (Fin 5 → ℕ) × (Fin 5 → ℕ) := (vec5 2 2 1 2 1, vec5 1 1 0 2 2)
/-- Reaction 3 of Example 4.2.1: `A + 3C + D + 2E → 2A + B + 4C + D + E`. -/
@[expose] def c1AltR3 : (Fin 5 → ℕ) × (Fin 5 → ℕ) := (vec5 1 0 3 1 2, vec5 2 1 4 1 1)
/-- Reaction 4 of Example 4.2.1: `3A + 3B + C + E → 2A + 2B + 2E`. -/
@[expose] def c1AltR4 : (Fin 5 → ℕ) × (Fin 5 → ℕ) := (vec5 3 3 1 0 1, vec5 2 2 0 0 2)

/-- Reaction network of **Example 4.2.1** (Pantea–Voitiuk Class `1-alt^c`) over the five species
`A = 0, B = 1, C = 2, D = 3, E = 4`. -/
@[expose] def exampleClass1AltC : ReactionNetwork (Fin 5) where
  complexes := {c1AltR1.1, c1AltR1.2, c1AltR2.1, c1AltR2.2,
    c1AltR3.1, c1AltR3.2, c1AltR4.1, c1AltR4.2}
  reactions := {c1AltR1, c1AltR2, c1AltR3, c1AltR4}
  complexes_nonempty := ⟨c1AltR1.1, by simp⟩
  reactions_subset := by
    rintro r hr; simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp
  loopless := by
    intro y _ hy; simp only [mem_insert, mem_singleton, Prod.ext_iff] at hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      have := congrFun (h1.symm.trans h2) 0 <;>
      simp [c1AltR1, c1AltR2, c1AltR3, c1AltR4, vec5] at this
  no_isolated := by
    intro y hy; simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨c1AltR1.2, by simp, Or.inl (by simp)⟩
    · exact ⟨c1AltR1.1, by simp, Or.inr (by simp)⟩
    · exact ⟨c1AltR2.2, by simp, Or.inl (by simp)⟩
    · exact ⟨c1AltR2.1, by simp, Or.inr (by simp)⟩
    · exact ⟨c1AltR3.2, by simp, Or.inl (by simp)⟩
    · exact ⟨c1AltR3.1, by simp, Or.inr (by simp)⟩
    · exact ⟨c1AltR4.2, by simp, Or.inl (by simp)⟩
    · exact ⟨c1AltR4.1, by simp, Or.inr (by simp)⟩

/-- Basis vector `v = (1, 1, 1, 0, -1)` of the stoichiometric subspace of `exampleClass1AltC`. -/
@[expose] def exampleClass1AltCBasis : Fin 5 → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => -1

private lemma exampleClass1AltC_reactionVectors :
    ReactionNetwork.reactionVector c1AltR1 = exampleClass1AltCBasis ∧
    ReactionNetwork.reactionVector c1AltR2 = -exampleClass1AltCBasis ∧
    ReactionNetwork.reactionVector c1AltR3 = exampleClass1AltCBasis ∧
    ReactionNetwork.reactionVector c1AltR4 = -exampleClass1AltCBasis := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i; fin_cases i <;>
      simp [ReactionNetwork.reactionVector_apply, c1AltR1, c1AltR2, c1AltR3, c1AltR4,
        vec5, exampleClass1AltCBasis] <;> norm_num

/-- `exampleClass1AltC` has stoichiometric rank `1` spanned by `v = (1, 1, 1, 0, -1)`, whose
`D`-coordinate (`i = 3`) is `0`, and is multistationary under mass-action kinetics (e.g. for
`k = (174, 100, 9201, 2)` with positive equilibria `(5, 5, 1, 1, 2)` and `(6, 6, 2, 1, 1)`). -/
theorem exampleClass1AltC_properties :
    exampleClass1AltC.rank = 1 ∧
    exampleClass1AltCBasis ∈ exampleClass1AltC.stoichSubspace ∧
    exampleClass1AltCBasis 3 = 0 ∧
    ∃ K : MassActionKinetics exampleClass1AltC,
      exampleClass1AltC.IsMultistationary K.toPowerLawKinetics.rate := by
  have hr1 : c1AltR1 ∈ exampleClass1AltC.reactions := by simp [exampleClass1AltC]
  obtain ⟨hv1, hv2, hv3, hv4⟩ := exampleClass1AltC_reactionVectors
  have hv_mem : exampleClass1AltCBasis ∈ exampleClass1AltC.stoichSubspace := by
    simpa [hv1] using exampleClass1AltC.reactionVector_mem_stoichSubspace hr1
  have hrank : exampleClass1AltC.rank = 1 := by
    rw [ReactionNetwork.rank_def]
    let e : ↥exampleClass1AltC.stoichSubspace := ⟨exampleClass1AltCBasis, hv_mem⟩
    have he : e ≠ 0 := fun h ↦ by
      have := congrFun (congrArg Subtype.val h) 0
      simp [e, exampleClass1AltCBasis] at this
    refine (finrank_eq_one_iff_of_ne_zero' e he).mpr fun w ↦ ?_
    have hsub : exampleClass1AltC.stoichSubspace ≤ Submodule.span ℝ {exampleClass1AltCBasis} := by
      rw [exampleClass1AltC.stoichSubspace_def, Submodule.span_le]
      rintro _ ⟨r, hr, rfl⟩
      simp only [exampleClass1AltC, mem_coe, mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact Submodule.mem_span_singleton.mpr ⟨1, by simpa using hv1.symm⟩
      · exact Submodule.mem_span_singleton.mpr ⟨-1, by simpa using hv2.symm⟩
      · exact Submodule.mem_span_singleton.mpr ⟨1, by simpa using hv3.symm⟩
      · exact Submodule.mem_span_singleton.mpr ⟨-1, by simpa using hv4.symm⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hsub w.2)
    exact ⟨c, Subtype.ext hc⟩
  refine ⟨hrank, hv_mem, rfl, ?_⟩
  let K : MassActionKinetics exampleClass1AltC :=
    { rateConst := fun r ↦
        if r.1 = c1AltR1 then 174
        else if r.1 = c1AltR2 then 100
        else if r.1 = c1AltR3 then 9201
        else 2
      rateConst_pos := fun r ↦ by split_ifs <;> norm_num }
  refine ⟨K, ?_⟩
  let x₁ : Fin 5 → ℝ := fun i ↦ match i with
    | 0 => 5
    | 1 => 5
    | 2 => 1
    | 3 => 1
    | 4 => 2
  let x₂ : Fin 5 → ℝ := fun i ↦ match i with
    | 0 => 6
    | 1 => 6
    | 2 => 2
    | 3 => 1
    | 4 => 1
  let rOfIdx : Fin 4 → ↥exampleClass1AltC.reactions
    | 0 => ⟨c1AltR1, by simp [exampleClass1AltC]⟩
    | 1 => ⟨c1AltR2, by simp [exampleClass1AltC]⟩
    | 2 => ⟨c1AltR3, by simp [exampleClass1AltC]⟩
    | 3 => ⟨c1AltR4, by simp [exampleClass1AltC]⟩
  have hrOfIdx_inj : Function.Injective rOfIdx := fun j₁ j₂ h ↦ by
    have hval := congrArg Subtype.val h
    fin_cases j₁ <;> fin_cases j₂ <;> first
      | rfl
      | (exfalso; have := congrFun (congrArg Prod.fst hval) 0
         simp only [rOfIdx, c1AltR1, c1AltR2, c1AltR3, c1AltR4, vec5] at this
         contradiction)
  have huniv : (Finset.univ : Finset ↥exampleClass1AltC.reactions) = Finset.univ.image rOfIdx := by
    ext ⟨r, hr⟩
    simp only [exampleClass1AltC, mem_insert, mem_singleton] at hr
    simp only [mem_univ, mem_image, true_and, Subtype.ext_iff, true_iff,
      Fin.exists_fin_succ, Fin.isValue]
    simpa [rOfIdx, eq_comm] using hr
  have hrate_eq : ∀ x : Fin 5 → ℝ,
      exampleClass1AltC.speciesRate K.toPowerLawKinetics.rate x =
        (174 * (x 1 * x 2 ^ 2 * x 4 ^ 2) - 100 * (x 0 ^ 2 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4) +
          9201 * (x 0 * x 2 ^ 3 * x 3 * x 4 ^ 2) -
          2 * (x 0 ^ 3 * x 1 ^ 3 * x 2 * x 4)) •
          exampleClass1AltCBasis := by
    intro x
    ext i
    rw [ReactionNetwork.speciesRate_apply, huniv,
      Finset.sum_image (fun a _ b _ h ↦ hrOfIdx_inj h), Fin.sum_univ_four]
    have hne12 : c1AltR2 ≠ c1AltR1 := fun h ↦ by
      have := congrFun (congrArg Prod.fst h) 0; simp [c1AltR1, c1AltR2, vec5] at this
    have hne13 : c1AltR3 ≠ c1AltR1 := fun h ↦ by
      have := congrFun (congrArg Prod.fst h) 0; simp [c1AltR1, c1AltR3, vec5] at this
    have hne23 : c1AltR3 ≠ c1AltR2 := fun h ↦ by
      have := congrFun (congrArg Prod.fst h) 0; simp [c1AltR2, c1AltR3, vec5] at this
    have hne14 : c1AltR4 ≠ c1AltR1 := fun h ↦ by
      have := congrFun (congrArg Prod.fst h) 0; simp [c1AltR1, c1AltR4, vec5] at this
    have hne24 : c1AltR4 ≠ c1AltR2 := fun h ↦ by
      have := congrFun (congrArg Prod.fst h) 0; simp [c1AltR2, c1AltR4, vec5] at this
    have hne34 : c1AltR4 ≠ c1AltR3 := fun h ↦ by
      have := congrFun (congrArg Prod.fst h) 0; simp [c1AltR3, c1AltR4, vec5] at this
    have hrk0 : K.rateConst (rOfIdx 0) = 174 := by simp [K, rOfIdx]
    have hrk1 : K.rateConst (rOfIdx 1) = 100 := by simp [K, rOfIdx, hne12]
    have hrk2 : K.rateConst (rOfIdx 2) = 9201 := by simp [K, rOfIdx, hne13, hne23]
    have hrk3 : K.rateConst (rOfIdx 3) = 2 := by simp [K, rOfIdx, hne14, hne24, hne34]
    have hr0 : K.toPowerLawKinetics.rate x (rOfIdx 0) = 174 * (x 1 * x 2 ^ 2 * x 4 ^ 2) := by
      rw [MassActionKinetics.rate_eq_prod_pow, hrk0, Fin.prod_univ_five]
      simp [rOfIdx, c1AltR1, vec5]
    have hr1 : K.toPowerLawKinetics.rate x (rOfIdx 1) =
        100 * (x 0 ^ 2 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4) := by
      rw [MassActionKinetics.rate_eq_prod_pow, hrk1, Fin.prod_univ_five]
      simp [rOfIdx, c1AltR2, vec5]
    have hr2 : K.toPowerLawKinetics.rate x (rOfIdx 2) =
        9201 * (x 0 * x 2 ^ 3 * x 3 * x 4 ^ 2) := by
      rw [MassActionKinetics.rate_eq_prod_pow, hrk2, Fin.prod_univ_five]
      simp [rOfIdx, c1AltR3, vec5]
    have hr3 : K.toPowerLawKinetics.rate x (rOfIdx 3) =
        2 * (x 0 ^ 3 * x 1 ^ 3 * x 2 * x 4) := by
      rw [MassActionKinetics.rate_eq_prod_pow, hrk3, Fin.prod_univ_five]
      simp [rOfIdx, c1AltR4, vec5]
    rw [hr0, hr1, hr2, hr3]
    fin_cases i <;>
      simp [ReactionNetwork.reactionVector_apply, rOfIdx, c1AltR1, c1AltR2, c1AltR3, c1AltR4,
        vec5, exampleClass1AltCBasis] <;>
      ring
  have hx₁_vals : x₁ 0 = 5 ∧ x₁ 1 = 5 ∧ x₁ 2 = 1 ∧ x₁ 3 = 1 ∧ x₁ 4 = 2 :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hx₂_vals : x₂ 0 = 6 ∧ x₂ 1 = 6 ∧ x₂ 2 = 2 ∧ x₂ 3 = 1 ∧ x₂ 4 = 1 :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨x₁, ⟨fun i ↦ by fin_cases i <;> norm_num [hx₁_vals], ?_⟩,
    x₂, ⟨fun i ↦ by fin_cases i <;> norm_num [hx₂_vals], ?_⟩, ?_, ?_⟩
  · rw [hrate_eq]
    have hcoeff : 174 * (x₁ 1 * x₁ 2 ^ 2 * x₁ 4 ^ 2) -
        100 * (x₁ 0 ^ 2 * x₁ 1 ^ 2 * x₁ 2 * x₁ 3 ^ 2 * x₁ 4) +
        9201 * (x₁ 0 * x₁ 2 ^ 3 * x₁ 3 * x₁ 4 ^ 2) -
        2 * (x₁ 0 ^ 3 * x₁ 1 ^ 3 * x₁ 2 * x₁ 4) = 0 := by
      norm_num [hx₁_vals]
    rw [hcoeff, zero_smul]
  · rw [hrate_eq]
    have hcoeff : 174 * (x₂ 1 * x₂ 2 ^ 2 * x₂ 4 ^ 2) -
        100 * (x₂ 0 ^ 2 * x₂ 1 ^ 2 * x₂ 2 * x₂ 3 ^ 2 * x₂ 4) +
        9201 * (x₂ 0 * x₂ 2 ^ 3 * x₂ 3 * x₂ 4 ^ 2) -
        2 * (x₂ 0 ^ 3 * x₂ 1 ^ 3 * x₂ 2 * x₂ 4) = 0 := by
      norm_num [hx₂_vals]
    rw [hcoeff, zero_smul]
  · intro heq
    have h0 := congrFun heq 0
    rw [hx₁_vals.1, hx₂_vals.1] at h0
    norm_num at h0
  · have hdiff : x₂ - x₁ = (1 : ℝ) • exampleClass1AltCBasis := by
      ext i; fin_cases i <;>
        simp [hx₁_vals.1, hx₁_vals.2.1, hx₁_vals.2.2.1, hx₁_vals.2.2.2.1, hx₁_vals.2.2.2.2,
          hx₂_vals.1, hx₂_vals.2.1, hx₂_vals.2.2.1, hx₂_vals.2.2.2.1, hx₂_vals.2.2.2.2,
          exampleClass1AltCBasis] <;>
        norm_num
    rw [← neg_sub, hdiff]
    exact exampleClass1AltC.stoichSubspace.neg_mem
      (exampleClass1AltC.stoichSubspace.smul_mem 1 hv_mem)

/-! #### Example 4.2.2: Class 2-alt (`{X, Y, Z}`, `v = (2, 1, 0)`) -/

/-- Helper stoichiometric vector in `Fin 3 → ℕ` for Example 4.2.2. -/
@[expose] def vec3 (a b c : ℕ) : Fin 3 → ℕ
  | 0 => a
  | 1 => b
  | 2 => c

/-- Reaction 1 of Example 4.2.2: `2X + 2Y → Y`. -/
@[expose] def c2AltR1 : (Fin 3 → ℕ) × (Fin 3 → ℕ) := (vec3 2 2 0, vec3 0 1 0)
/-- Reaction 2 of Example 4.2.2: `3X + Y → 5X + 2Y`. -/
@[expose] def c2AltR2 : (Fin 3 → ℕ) × (Fin 3 → ℕ) := (vec3 3 1 0, vec3 5 2 0)
/-- Reaction 3 of Example 4.2.2: `4X + 2Y + Z → Z`. -/
@[expose] def c2AltR3 : (Fin 3 → ℕ) × (Fin 3 → ℕ) := (vec3 4 2 1, vec3 0 0 1)
/-- Reaction 4 of Example 4.2.2: `4X + 2Y + 2Z → 2X + Y + 2Z`. -/
@[expose] def c2AltR4 : (Fin 3 → ℕ) × (Fin 3 → ℕ) := (vec3 4 2 2, vec3 2 1 2)

/-- Reaction network of **Example 4.2.2** (Pantea–Voitiuk Class `2-alt`) over the three species
`X = 0, Y = 1, Z = 2`. -/
@[expose] def exampleClass2Alt : ReactionNetwork (Fin 3) where
  complexes := {c2AltR1.1, c2AltR1.2, c2AltR2.1, c2AltR2.2,
    c2AltR3.1, c2AltR3.2, c2AltR4.1, c2AltR4.2}
  reactions := {c2AltR1, c2AltR2, c2AltR3, c2AltR4}
  complexes_nonempty := ⟨c2AltR1.1, by simp⟩
  reactions_subset := by
    rintro r hr; simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp
  loopless := by
    intro y _ hy; simp only [mem_insert, mem_singleton, Prod.ext_iff] at hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      have := congrFun (h1.symm.trans h2) 0 <;>
      simp [c2AltR1, c2AltR2, c2AltR3, c2AltR4, vec3] at this
  no_isolated := by
    intro y hy; simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨c2AltR1.2, by simp, Or.inl (by simp)⟩
    · exact ⟨c2AltR1.1, by simp, Or.inr (by simp)⟩
    · exact ⟨c2AltR2.2, by simp, Or.inl (by simp)⟩
    · exact ⟨c2AltR2.1, by simp, Or.inr (by simp)⟩
    · exact ⟨c2AltR3.2, by simp, Or.inl (by simp)⟩
    · exact ⟨c2AltR3.1, by simp, Or.inr (by simp)⟩
    · exact ⟨c2AltR4.2, by simp, Or.inl (by simp)⟩
    · exact ⟨c2AltR4.1, by simp, Or.inr (by simp)⟩

/-- Basis vector `v = (2, 1, 0)` of the stoichiometric subspace of `exampleClass2Alt`. -/
@[expose] def exampleClass2AltBasis : Fin 3 → ℝ
  | 0 => 2
  | 1 => 1
  | 2 => 0

private lemma exampleClass2Alt_reactionVectors :
    ReactionNetwork.reactionVector c2AltR1 = (-1 : ℝ) • exampleClass2AltBasis ∧
    ReactionNetwork.reactionVector c2AltR2 = exampleClass2AltBasis ∧
    ReactionNetwork.reactionVector c2AltR3 = (-2 : ℝ) • exampleClass2AltBasis ∧
    ReactionNetwork.reactionVector c2AltR4 = (-1 : ℝ) • exampleClass2AltBasis := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i; fin_cases i <;>
      simp [ReactionNetwork.reactionVector_apply, c2AltR1, c2AltR2, c2AltR3, c2AltR4,
        vec3, exampleClass2AltBasis] <;> norm_num

/-- `exampleClass2Alt` has stoichiometric rank `1` spanned by `v = (2, 1, 0)`, whose
`Z`-coordinate (`i = 2`) is `0`, and is multistationary under mass-action kinetics (e.g. for
`k = (21, 48, 1, 1)` with positive equilibria `(1, 2, 1)` and `(3, 3, 1)`). -/
theorem exampleClass2Alt_properties :
    exampleClass2Alt.rank = 1 ∧
    exampleClass2AltBasis ∈ exampleClass2Alt.stoichSubspace ∧
    exampleClass2AltBasis 2 = 0 ∧
    ∃ K : MassActionKinetics exampleClass2Alt,
      exampleClass2Alt.IsMultistationary K.toPowerLawKinetics.rate := by
  have hr2 : c2AltR2 ∈ exampleClass2Alt.reactions := by simp [exampleClass2Alt]
  obtain ⟨hv1, hv2, hv3, hv4⟩ := exampleClass2Alt_reactionVectors
  have hv_mem : exampleClass2AltBasis ∈ exampleClass2Alt.stoichSubspace := by
    simpa [hv2] using exampleClass2Alt.reactionVector_mem_stoichSubspace hr2
  have hrank : exampleClass2Alt.rank = 1 := by
    rw [ReactionNetwork.rank_def]
    let e : ↥exampleClass2Alt.stoichSubspace := ⟨exampleClass2AltBasis, hv_mem⟩
    have he : e ≠ 0 := fun h ↦ by
      have := congrFun (congrArg Subtype.val h) 0
      simp [e, exampleClass2AltBasis] at this
    refine (finrank_eq_one_iff_of_ne_zero' e he).mpr fun w ↦ ?_
    have hsub : exampleClass2Alt.stoichSubspace ≤ Submodule.span ℝ {exampleClass2AltBasis} := by
      rw [exampleClass2Alt.stoichSubspace_def, Submodule.span_le]
      rintro _ ⟨r, hr, rfl⟩
      simp only [exampleClass2Alt, mem_coe, mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact Submodule.mem_span_singleton.mpr ⟨-1, by simpa using hv1.symm⟩
      · exact Submodule.mem_span_singleton.mpr ⟨1, by simpa using hv2.symm⟩
      · exact Submodule.mem_span_singleton.mpr ⟨-2, by simpa using hv3.symm⟩
      · exact Submodule.mem_span_singleton.mpr ⟨-1, by simpa using hv4.symm⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hsub w.2)
    exact ⟨c, Subtype.ext hc⟩
  refine ⟨hrank, hv_mem, rfl, ?_⟩
  let K : MassActionKinetics exampleClass2Alt :=
    { rateConst := fun r ↦ if r.1 = c2AltR1 then 21 else if r.1 = c2AltR2 then 48 else 1
      rateConst_pos := fun r ↦ by split_ifs <;> norm_num }
  refine ⟨K, ?_⟩
  let x₁ : Fin 3 → ℝ := fun i ↦ match i with
    | 0 => 1
    | 1 => 2
    | 2 => 1
  let x₂ : Fin 3 → ℝ := fun i ↦ match i with
    | 0 => 3
    | 1 => 3
    | 2 => 1
  let rOfIdx : Fin 4 → ↥exampleClass2Alt.reactions
    | 0 => ⟨c2AltR1, by simp [exampleClass2Alt]⟩
    | 1 => ⟨c2AltR2, by simp [exampleClass2Alt]⟩
    | 2 => ⟨c2AltR3, by simp [exampleClass2Alt]⟩
    | 3 => ⟨c2AltR4, by simp [exampleClass2Alt]⟩
  have hrOfIdx_inj : Function.Injective rOfIdx := fun j₁ j₂ h ↦ by
    have hval := congrArg Subtype.val h
    fin_cases j₁ <;> fin_cases j₂ <;> first
      | rfl
      | (exfalso; have := congrFun (congrArg Prod.fst hval) 0
         simp only [rOfIdx, c2AltR1, c2AltR2, c2AltR3, c2AltR4, vec3] at this
         contradiction)
      | (exfalso; have := congrFun (congrArg Prod.fst hval) 2
         simp only [rOfIdx, c2AltR3, c2AltR4, vec3] at this
         contradiction)
  have huniv : (Finset.univ : Finset ↥exampleClass2Alt.reactions) = Finset.univ.image rOfIdx := by
    ext ⟨r, hr⟩
    simp only [exampleClass2Alt, mem_insert, mem_singleton] at hr
    simp only [mem_univ, mem_image, true_and, Subtype.ext_iff, true_iff,
      Fin.exists_fin_succ, Fin.isValue]
    simpa [rOfIdx, eq_comm] using hr
  have hrate_eq : ∀ x : Fin 3 → ℝ,
      exampleClass2Alt.speciesRate K.toPowerLawKinetics.rate x =
        (-21 * (x 0 ^ 2 * x 1 ^ 2) + 48 * (x 0 ^ 3 * x 1) -
          2 * (x 0 ^ 4 * x 1 ^ 2 * x 2) - x 0 ^ 4 * x 1 ^ 2 * x 2 ^ 2) •
          exampleClass2AltBasis := by
    intro x
    ext i
    rw [ReactionNetwork.speciesRate_apply, huniv,
      Finset.sum_image (fun a _ b _ h ↦ hrOfIdx_inj h), Fin.sum_univ_four]
    have hne12 : c2AltR2 ≠ c2AltR1 := fun h ↦ by
      have := congrFun (congrArg Prod.fst h) 0; simp [c2AltR1, c2AltR2, vec3] at this
    have hne13 : c2AltR3 ≠ c2AltR1 := fun h ↦ by
      have := congrFun (congrArg Prod.fst h) 0; simp [c2AltR1, c2AltR3, vec3] at this
    have hne23 : c2AltR3 ≠ c2AltR2 := fun h ↦ by
      have := congrFun (congrArg Prod.fst h) 0; simp [c2AltR2, c2AltR3, vec3] at this
    have hne14 : c2AltR4 ≠ c2AltR1 := fun h ↦ by
      have := congrFun (congrArg Prod.fst h) 0; simp [c2AltR1, c2AltR4, vec3] at this
    have hne24 : c2AltR4 ≠ c2AltR2 := fun h ↦ by
      have := congrFun (congrArg Prod.fst h) 0; simp [c2AltR2, c2AltR4, vec3] at this
    have hrk0 : K.rateConst (rOfIdx 0) = 21 := by simp [K, rOfIdx]
    have hrk1 : K.rateConst (rOfIdx 1) = 48 := by simp [K, rOfIdx, hne12]
    have hrk2 : K.rateConst (rOfIdx 2) = 1 := by simp [K, rOfIdx, hne13, hne23]
    have hrk3 : K.rateConst (rOfIdx 3) = 1 := by simp [K, rOfIdx, hne14, hne24]
    have hr0 : K.toPowerLawKinetics.rate x (rOfIdx 0) = 21 * (x 0 ^ 2 * x 1 ^ 2) := by
      rw [MassActionKinetics.rate_eq_prod_pow, hrk0, Fin.prod_univ_three]
      simp [rOfIdx, c2AltR1, vec3]
    have hr1 : K.toPowerLawKinetics.rate x (rOfIdx 1) = 48 * (x 0 ^ 3 * x 1) := by
      rw [MassActionKinetics.rate_eq_prod_pow, hrk1, Fin.prod_univ_three]
      simp [rOfIdx, c2AltR2, vec3]
    have hr2 : K.toPowerLawKinetics.rate x (rOfIdx 2) = x 0 ^ 4 * x 1 ^ 2 * x 2 := by
      rw [MassActionKinetics.rate_eq_prod_pow, hrk2, Fin.prod_univ_three]
      simp [rOfIdx, c2AltR3, vec3]
    have hr3 : K.toPowerLawKinetics.rate x (rOfIdx 3) = x 0 ^ 4 * x 1 ^ 2 * x 2 ^ 2 := by
      rw [MassActionKinetics.rate_eq_prod_pow, hrk3, Fin.prod_univ_three]
      simp [rOfIdx, c2AltR4, vec3]
    rw [hr0, hr1, hr2, hr3]
    fin_cases i <;>
      simp [ReactionNetwork.reactionVector_apply, rOfIdx, c2AltR1, c2AltR2, c2AltR3, c2AltR4,
        vec3, exampleClass2AltBasis] <;>
      ring
  have hx₁_vals : x₁ 0 = 1 ∧ x₁ 1 = 2 ∧ x₁ 2 = 1 := ⟨rfl, rfl, rfl⟩
  have hx₂_vals : x₂ 0 = 3 ∧ x₂ 1 = 3 ∧ x₂ 2 = 1 := ⟨rfl, rfl, rfl⟩
  refine ⟨x₁, ⟨fun i ↦ by fin_cases i <;> norm_num [hx₁_vals], ?_⟩,
    x₂, ⟨fun i ↦ by fin_cases i <;> norm_num [hx₂_vals], ?_⟩, ?_, ?_⟩
  · rw [hrate_eq]
    have hcoeff : -21 * (x₁ 0 ^ 2 * x₁ 1 ^ 2) + 48 * (x₁ 0 ^ 3 * x₁ 1) -
        2 * (x₁ 0 ^ 4 * x₁ 1 ^ 2 * x₁ 2) - x₁ 0 ^ 4 * x₁ 1 ^ 2 * x₁ 2 ^ 2 = 0 := by
      norm_num [hx₁_vals]
    rw [hcoeff, zero_smul]
  · rw [hrate_eq]
    have hcoeff : -21 * (x₂ 0 ^ 2 * x₂ 1 ^ 2) + 48 * (x₂ 0 ^ 3 * x₂ 1) -
        2 * (x₂ 0 ^ 4 * x₂ 1 ^ 2 * x₂ 2) - x₂ 0 ^ 4 * x₂ 1 ^ 2 * x₂ 2 ^ 2 = 0 := by
      norm_num [hx₂_vals]
    rw [hcoeff, zero_smul]
  · intro heq
    have h0 := congrFun heq 0
    rw [hx₁_vals.1, hx₂_vals.1] at h0
    norm_num at h0
  · have hdiff : x₂ - x₁ = (1 : ℝ) • exampleClass2AltBasis := by
      ext i; fin_cases i <;>
        simp [hx₁_vals.1, hx₁_vals.2.1, hx₁_vals.2.2,
          hx₂_vals.1, hx₂_vals.2.1, hx₂_vals.2.2, exampleClass2AltBasis] <;>
        norm_num
    rw [← neg_sub, hdiff]
    exact exampleClass2Alt.stoichSubspace.neg_mem
      (exampleClass2Alt.stoichSubspace.smul_mem 1 hv_mem)

/-- **Counterexample witness for Examples 4.2.1 & 4.2.2 (`PYMRS_preprint.tex`, line 635)**:
While the stoichiometric basis vectors of `exampleClass1AltC` and `exampleClass2Alt` vanish at
species `D` (`i = 3`) and `Z` (`i = 2`), respectively (satisfying the necessary condition of
Theorem 4.1.1), neither network has ACR in `D` or `Z` across all mass-action rate constants:
- on `exampleClass1AltC` with `k = (1, 1, 3, 3)`, both `(1, 1, 1, 1, 1)` and `(1, 1, 1, 2, 1)`
  are positive steady states with distinct `D`-coordinates `1 ≠ 2`;
- on `exampleClass2Alt` with `k = (1, 9, 1, 1)`, both `(1, 1, 2)` and `(1, 4, 1 / 2)` are
  positive steady states with distinct `Z`-coordinates `2 ≠ 1 / 2`. -/
theorem exampleClass1AltC_and_exampleClass2Alt_not_acr_D_Z :
    (∃ K : MassActionKinetics exampleClass1AltC,
      ¬ exampleClass1AltC.HasACR K.toPowerLawKinetics.rate 3) ∧
    (∃ K : MassActionKinetics exampleClass2Alt,
      ¬ exampleClass2Alt.HasACR K.toPowerLawKinetics.rate 2) := by
  refine ⟨?_, ?_⟩
  · let K : MassActionKinetics exampleClass1AltC :=
      { rateConst := fun r ↦
          if r.1 = c1AltR1 then 1
          else if r.1 = c1AltR2 then 1
          else if r.1 = c1AltR3 then 3
          else 3
        rateConst_pos := fun r ↦ by split_ifs <;> norm_num }
    refine ⟨K, fun hacr ↦ ?_⟩
    let rOfIdx : Fin 4 → ↥exampleClass1AltC.reactions
      | 0 => ⟨c1AltR1, by simp [exampleClass1AltC]⟩
      | 1 => ⟨c1AltR2, by simp [exampleClass1AltC]⟩
      | 2 => ⟨c1AltR3, by simp [exampleClass1AltC]⟩
      | 3 => ⟨c1AltR4, by simp [exampleClass1AltC]⟩
    have hrOfIdx_inj : Function.Injective rOfIdx := fun j₁ j₂ h ↦ by
      have hval := congrArg Subtype.val h
      fin_cases j₁ <;> fin_cases j₂ <;> first
        | rfl
        | (exfalso; have := congrFun (congrArg Prod.fst hval) 0
           simp only [rOfIdx, c1AltR1, c1AltR2, c1AltR3, c1AltR4, vec5] at this
           contradiction)
    have huniv :
        (Finset.univ : Finset ↥exampleClass1AltC.reactions) = Finset.univ.image rOfIdx := by
      ext ⟨r, hr⟩
      simp only [exampleClass1AltC, mem_insert, mem_singleton] at hr
      simp only [mem_univ, mem_image, true_and, Subtype.ext_iff, true_iff,
        Fin.exists_fin_succ, Fin.isValue]
      simpa [rOfIdx, eq_comm] using hr
    have hne12 : c1AltR2 ≠ c1AltR1 := fun h ↦ by
      have := congrFun (congrArg Prod.fst h) 0; simp [c1AltR1, c1AltR2, vec5] at this
    have hne13 : c1AltR3 ≠ c1AltR1 := fun h ↦ by
      have := congrFun (congrArg Prod.fst h) 0; simp [c1AltR1, c1AltR3, vec5] at this
    have hne23 : c1AltR3 ≠ c1AltR2 := fun h ↦ by
      have := congrFun (congrArg Prod.fst h) 0; simp [c1AltR2, c1AltR3, vec5] at this
    have hne14 : c1AltR4 ≠ c1AltR1 := fun h ↦ by
      have := congrFun (congrArg Prod.fst h) 0; simp [c1AltR1, c1AltR4, vec5] at this
    have hne24 : c1AltR4 ≠ c1AltR2 := fun h ↦ by
      have := congrFun (congrArg Prod.fst h) 0; simp [c1AltR2, c1AltR4, vec5] at this
    have hne34 : c1AltR4 ≠ c1AltR3 := fun h ↦ by
      have := congrFun (congrArg Prod.fst h) 0; simp [c1AltR3, c1AltR4, vec5] at this
    have hrate_eq : ∀ x : Fin 5 → ℝ,
        exampleClass1AltC.speciesRate K.toPowerLawKinetics.rate x =
          (x 1 * x 2 ^ 2 * x 4 ^ 2 - x 0 ^ 2 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 +
            3 * (x 0 * x 2 ^ 3 * x 3 * x 4 ^ 2) - 3 * (x 0 ^ 3 * x 1 ^ 3 * x 2 * x 4)) •
            exampleClass1AltCBasis := by
      intro x; ext i
      rw [ReactionNetwork.speciesRate_apply, huniv,
        Finset.sum_image (fun a _ b _ h ↦ hrOfIdx_inj h), Fin.sum_univ_four]
      have hr0 : K.toPowerLawKinetics.rate x (rOfIdx 0) = x 1 * x 2 ^ 2 * x 4 ^ 2 := by
        rw [MassActionKinetics.rate_eq_prod_pow]
        dsimp [K, rOfIdx]
        simp [Fin.prod_univ_five, c1AltR1, vec5]
      have hr1 : K.toPowerLawKinetics.rate x (rOfIdx 1) =
          x 0 ^ 2 * x 1 ^ 2 * x 2 * x 3 ^ 2 * x 4 := by
        rw [MassActionKinetics.rate_eq_prod_pow]
        dsimp [K, rOfIdx]
        rw [ite_eq_right hne12]
        simp [Fin.prod_univ_five, c1AltR2, vec5]
      have hr2 : K.toPowerLawKinetics.rate x (rOfIdx 2) =
          3 * (x 0 * x 2 ^ 3 * x 3 * x 4 ^ 2) := by
        rw [MassActionKinetics.rate_eq_prod_pow]
        dsimp [K, rOfIdx]
        rw [ite_eq_right hne13, ite_eq_right hne23]
        simp [Fin.prod_univ_five, c1AltR3, vec5]
      have hr3 : K.toPowerLawKinetics.rate x (rOfIdx 3) =
          3 * (x 0 ^ 3 * x 1 ^ 3 * x 2 * x 4) := by
        rw [MassActionKinetics.rate_eq_prod_pow]
        dsimp [K, rOfIdx]
        rw [ite_eq_right hne14, ite_eq_right hne24, ite_eq_right hne34]
        simp [Fin.prod_univ_five, c1AltR4, vec5]
      rw [hr0, hr1, hr2, hr3]
      fin_cases i <;>
        simp [ReactionNetwork.reactionVector_apply, rOfIdx, c1AltR1, c1AltR2, c1AltR3, c1AltR4,
          vec5, exampleClass1AltCBasis] <;>
        ring
    let x₁ : Fin 5 → ℝ := fun _ ↦ 1
    let x₂ : Fin 5 → ℝ := fun i ↦ if i = 3 then 2 else 1
    have hx₁ : x₁ ∈ exampleClass1AltC.posEquilibria K.toPowerLawKinetics.rate := by
      refine ⟨fun _ ↦ one_pos, ?_⟩
      rw [hrate_eq]
      have hc : x₁ 1 * x₁ 2 ^ 2 * x₁ 4 ^ 2 - x₁ 0 ^ 2 * x₁ 1 ^ 2 * x₁ 2 * x₁ 3 ^ 2 * x₁ 4 +
          3 * (x₁ 0 * x₁ 2 ^ 3 * x₁ 3 * x₁ 4 ^ 2) -
          3 * (x₁ 0 ^ 3 * x₁ 1 ^ 3 * x₁ 2 * x₁ 4) = 0 := by
        simp [x₁]
      rw [hc, zero_smul]
    have hx₂ : x₂ ∈ exampleClass1AltC.posEquilibria K.toPowerLawKinetics.rate := by
      refine ⟨fun i ↦ by fin_cases i <;> simp [x₂], ?_⟩
      rw [hrate_eq]
      have hc : x₂ 1 * x₂ 2 ^ 2 * x₂ 4 ^ 2 - x₂ 0 ^ 2 * x₂ 1 ^ 2 * x₂ 2 * x₂ 3 ^ 2 * x₂ 4 +
          3 * (x₂ 0 * x₂ 2 ^ 3 * x₂ 3 * x₂ 4 ^ 2) -
          3 * (x₂ 0 ^ 3 * x₂ 1 ^ 3 * x₂ 2 * x₂ 4) = 0 := by
        simp [x₂]; norm_num
      rw [hc, zero_smul]
    have heq := hacr.2 x₁ hx₁ x₂ hx₂
    simp [x₁, x₂] at heq
  · let K : MassActionKinetics exampleClass2Alt :=
      { rateConst := fun r ↦ if r.1 = c2AltR1 then 1 else if r.1 = c2AltR2 then 9 else 1
        rateConst_pos := fun r ↦ by split_ifs <;> norm_num }
    refine ⟨K, fun hacr ↦ ?_⟩
    let rOfIdx : Fin 4 → ↥exampleClass2Alt.reactions
      | 0 => ⟨c2AltR1, by simp [exampleClass2Alt]⟩
      | 1 => ⟨c2AltR2, by simp [exampleClass2Alt]⟩
      | 2 => ⟨c2AltR3, by simp [exampleClass2Alt]⟩
      | 3 => ⟨c2AltR4, by simp [exampleClass2Alt]⟩
    have hrOfIdx_inj : Function.Injective rOfIdx := fun j₁ j₂ h ↦ by
      have hval := congrArg Subtype.val h
      fin_cases j₁ <;> fin_cases j₂ <;> first
        | rfl
        | (exfalso; have := congrFun (congrArg Prod.fst hval) 0
           simp only [rOfIdx, c2AltR1, c2AltR2, c2AltR3, c2AltR4, vec3] at this
           contradiction)
        | (exfalso; have := congrFun (congrArg Prod.fst hval) 2
           simp only [rOfIdx, c2AltR3, c2AltR4, vec3] at this
           contradiction)
    have huniv : (Finset.univ : Finset ↥exampleClass2Alt.reactions) = Finset.univ.image rOfIdx := by
      ext ⟨r, hr⟩
      simp only [exampleClass2Alt, mem_insert, mem_singleton] at hr
      simp only [mem_univ, mem_image, true_and, Subtype.ext_iff, true_iff,
        Fin.exists_fin_succ, Fin.isValue]
      simpa [rOfIdx, eq_comm] using hr
    have hne12 : c2AltR2 ≠ c2AltR1 := fun h ↦ by
      have := congrFun (congrArg Prod.fst h) 0; simp [c2AltR1, c2AltR2, vec3] at this
    have hne13 : c2AltR3 ≠ c2AltR1 := fun h ↦ by
      have := congrFun (congrArg Prod.fst h) 0; simp [c2AltR1, c2AltR3, vec3] at this
    have hne23 : c2AltR3 ≠ c2AltR2 := fun h ↦ by
      have := congrFun (congrArg Prod.fst h) 0; simp [c2AltR2, c2AltR3, vec3] at this
    have hne14 : c2AltR4 ≠ c2AltR1 := fun h ↦ by
      have := congrFun (congrArg Prod.fst h) 0; simp [c2AltR1, c2AltR4, vec3] at this
    have hne24 : c2AltR4 ≠ c2AltR2 := fun h ↦ by
      have := congrFun (congrArg Prod.fst h) 0; simp [c2AltR2, c2AltR4, vec3] at this
    have hrate_eq : ∀ x : Fin 3 → ℝ,
        exampleClass2Alt.speciesRate K.toPowerLawKinetics.rate x =
          (-(x 0 ^ 2 * x 1 ^ 2) + 9 * (x 0 ^ 3 * x 1) -
            2 * (x 0 ^ 4 * x 1 ^ 2 * x 2) - x 0 ^ 4 * x 1 ^ 2 * x 2 ^ 2) •
            exampleClass2AltBasis := by
      intro x; ext i
      rw [ReactionNetwork.speciesRate_apply, huniv,
        Finset.sum_image (fun a _ b _ h ↦ hrOfIdx_inj h), Fin.sum_univ_four]
      have hr0 : K.toPowerLawKinetics.rate x (rOfIdx 0) = x 0 ^ 2 * x 1 ^ 2 := by
        rw [MassActionKinetics.rate_eq_prod_pow]
        dsimp [K, rOfIdx]
        simp [Fin.prod_univ_three, c2AltR1, vec3]
      have hr1 : K.toPowerLawKinetics.rate x (rOfIdx 1) = 9 * (x 0 ^ 3 * x 1) := by
        rw [MassActionKinetics.rate_eq_prod_pow]
        dsimp [K, rOfIdx]
        rw [ite_eq_right hne12]
        simp [Fin.prod_univ_three, c2AltR2, vec3]
      have hr2 : K.toPowerLawKinetics.rate x (rOfIdx 2) = x 0 ^ 4 * x 1 ^ 2 * x 2 := by
        rw [MassActionKinetics.rate_eq_prod_pow]
        dsimp [K, rOfIdx]
        rw [ite_eq_right hne13, ite_eq_right hne23]
        simp [Fin.prod_univ_three, c2AltR3, vec3]
      have hr3 : K.toPowerLawKinetics.rate x (rOfIdx 3) = x 0 ^ 4 * x 1 ^ 2 * x 2 ^ 2 := by
        rw [MassActionKinetics.rate_eq_prod_pow]
        dsimp [K, rOfIdx]
        rw [ite_eq_right hne14, ite_eq_right hne24]
        simp [Fin.prod_univ_three, c2AltR4, vec3]
      rw [hr0, hr1, hr2, hr3]
      fin_cases i <;>
        simp [ReactionNetwork.reactionVector_apply, rOfIdx, c2AltR1, c2AltR2, c2AltR3, c2AltR4,
          vec3, exampleClass2AltBasis] <;>
        ring
    let x₁ : Fin 3 → ℝ := fun i ↦ match i with | 0 => 1 | 1 => 1 | 2 => 2
    let x₂ : Fin 3 → ℝ := fun i ↦ match i with | 0 => 1 | 1 => 4 | 2 => 1 / 2
    have hx₁ : x₁ ∈ exampleClass2Alt.posEquilibria K.toPowerLawKinetics.rate := by
      refine ⟨fun i ↦ by fin_cases i <;> norm_num [x₁], ?_⟩
      rw [hrate_eq]
      have hc : -(x₁ 0 ^ 2 * x₁ 1 ^ 2) + 9 * (x₁ 0 ^ 3 * x₁ 1) -
          2 * (x₁ 0 ^ 4 * x₁ 1 ^ 2 * x₁ 2) - x₁ 0 ^ 4 * x₁ 1 ^ 2 * x₁ 2 ^ 2 = 0 := by
        norm_num [x₁]
      rw [hc, zero_smul]
    have hx₂ : x₂ ∈ exampleClass2Alt.posEquilibria K.toPowerLawKinetics.rate := by
      refine ⟨fun i ↦ by fin_cases i <;> norm_num [x₂], ?_⟩
      rw [hrate_eq]
      have hc : -(x₂ 0 ^ 2 * x₂ 1 ^ 2) + 9 * (x₂ 0 ^ 3 * x₂ 1) -
          2 * (x₂ 0 ^ 4 * x₂ 1 ^ 2 * x₂ 2) - x₂ 0 ^ 4 * x₂ 1 ^ 2 * x₂ 2 ^ 2 = 0 := by
        norm_num [x₂]
      rw [hc, zero_smul]
    have heq := hacr.2 x₁ hx₁ x₂ hx₂
    norm_num [x₁, x₂] at heq

end Examples

end Papers.arxiv_2304_03611
