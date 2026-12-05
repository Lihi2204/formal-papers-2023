module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Bilkova, Sabine Frittella, Daniil
   Kozhemiachenko, Ondrej Majer, "Two-layered logics for paraconsistent probabilities",
   arXiv:2303.04565, https://arxiv.org/abs/2303.04565, DOI:
   https://doi.org/10.1007/978-3-031-39784-4_7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2303_04565.ParaconsistentProbabilities
import Mathlib.Order.Minimal
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Classicalization of Paraconsistent Probabilities over Belnap–Dunn Logic

This module formalizes the finite upset/Möbius classicalization over `FinBDState F` and the
Tychonoff compactness classicalization over `V → Bool × Bool` for both $\pm$-probability models and
four-valued probability models over Belnap–Dunn logic $\mathsf{BD}$, together with the uniform
four-state benchmark `uniformFourClassicalModel`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2303.04565».FinBDState`, `Papers.«arxiv-2303.04565».finCanonicalBDModel`,
  `Papers.«arxiv-2303.04565».finBotState`, `Papers.«arxiv-2303.04565».finTopState`,
  `Papers.«arxiv-2303.04565».IsFinBDUpSet`: finite truth-table states $F \to \mathrm{Bool} \times
  \mathrm{Bool}$, canonical finite Belnap–Dunn model, extreme information states, and finite upsets.
- `Papers.«arxiv-2303.04565».exists_bdForm_extPos_eq_upset`,
  `Papers.«arxiv-2303.04565».exists_fin_weight_of_upset_modular`: definability of nonempty upsets
  avoiding $w_{\mathbf{N}}$ by $\mathcal{L}_{\mathsf{BD}}$ formulas, and Möbius inversion of
  monotone modular upset functions into discrete probability distributions.
- `Papers.«arxiv-2303.04565».exists_fin_classicalBDProbModel_of_modular_fn`,
  `Papers.«arxiv-2303.04565».exists_fin_classicalBDProbModel_of_pmProb`,
  `Papers.«arxiv-2303.04565».exists_fin_classicalBDProbModel_of_fourProb`: finite-variable
  classicalization theorems.
- `Papers.«arxiv-2303.04565».exists_classicalBDProbModel_of_pmProb`,
  `Papers.«arxiv-2303.04565».exists_classicalBDProbModel_of_fourProb`: Tychonoff compactness
  classicalization theorems over arbitrary variable types.
- `Papers.«arxiv-2303.04565».uniformFourClassicalModel`,
  `Papers.«arxiv-2303.04565».uniformFourClassicalModel_var_probs`: non-degenerate four-state
  benchmark model assigning probability $1/4$ to each of the four Belnapian extensions.

## Source correspondence

All declarations correspond to Section 2 (`\label{sec:probabilities}`, `\label{rem:classicality}`)
of `arXiv:2303.04565`:

- Finite upset definability and Möbius inversion: `FinBDState`, `finCanonicalBDModel`,
  `finBotState`, `finTopState`, `IsFinBDUpSet`, `exists_bdForm_extPos_eq_upset`,
  `exists_fin_weight_of_upset_modular`.
- Classical probability representation (`\label{rem:classicality}`):
  `exists_fin_classicalBDProbModel_of_modular_fn`, `exists_fin_classicalBDProbModel_of_pmProb`,
  `exists_fin_classicalBDProbModel_of_fourProb`, `exists_classicalBDProbModel_of_pmProb`,
  `exists_classicalBDProbModel_of_fourProb`, `uniformFourClassicalModel`,
  `uniformFourClassicalModel_var_probs`.

-/

@[expose] public section

namespace Papers.arxiv_2303_04565

section Classicalization

universe u w

/-- Finite truth-table state space $F \to \mathrm{Bool} \times \mathrm{Bool}$ over $F$. -/
abbrev FinBDState {V : Type u} (F : Finset V) : Type u := F → Bool × Bool

/-- Canonical Belnap–Dunn model on `FinBDState F`. -/
def finCanonicalBDModel {V : Type u} [DecidableEq V] (F : Finset V) (p₀ : V) :
    BDModel V (FinBDState F) where
  valPos p := if h : p ∈ F then {x | (x ⟨p, h⟩).1 = true} else if p = p₀ then Set.univ else ∅
  valNeg p := if h : p ∈ F then {x | (x ⟨p, h⟩).2 = true} else ∅

/-- Positive valuation on $p \in F$ in `finCanonicalBDModel`. -/
@[simp, grind =] lemma finCanonicalBDModel_valPos_of_mem {V : Type u} [DecidableEq V]
    {F : Finset V} (p₀ : V) {p : V} (hp : p ∈ F) :
    (finCanonicalBDModel F p₀).valPos p = {x | (x ⟨p, hp⟩).1 = true} := by
  simp [finCanonicalBDModel, hp]

/-- Negative valuation on $p \in F$ in `finCanonicalBDModel`. -/
@[simp, grind =] lemma finCanonicalBDModel_valNeg_of_mem {V : Type u} [DecidableEq V]
    {F : Finset V} (p₀ : V) {p : V} (hp : p ∈ F) :
    (finCanonicalBDModel F p₀).valNeg p = {x | (x ⟨p, hp⟩).2 = true} := by
  simp [finCanonicalBDModel, hp]

/-- Bottom information state $w_{\mathbf{N}}$ assigning `(false, false)` to all variables in $F$.
-/
def finBotState {V : Type u} (F : Finset V) : FinBDState F := fun _ ↦ (false, false)

/-- Top information state $w_{\mathbf{B}}$ assigning `(true, true)` to all variables in $F$. -/
def finTopState {V : Type u} (F : Finset V) : FinBDState F := fun _ ↦ (true, true)

private lemma finBotState_le {V : Type u} {F : Finset V} (x : FinBDState F) :
    finBotState F ≤ x := fun _ ↦ ⟨Bool.false_le _, Bool.false_le _⟩

private lemma le_finTopState {V : Type u} {F : Finset V} (x : FinBDState F) :
    x ≤ finTopState F := fun _ ↦ ⟨Bool.le_true _, Bool.le_true _⟩

/-- Upward closure predicate for finite subsets of `FinBDState F`. -/
def IsFinBDUpSet {V : Type u} {F : Finset V} (U : Finset (FinBDState F)) : Prop :=
  ∀ ⦃x y : FinBDState F⦄, x ∈ U → x ≤ y → y ∈ U

private noncomputable def principalUpSet {V : Type u} {F : Finset V} (x : FinBDState F) :
    Finset (FinBDState F) := by classical exact Finset.univ.filter (fun y ↦ x ≤ y)

private noncomputable def strictUpSet {V : Type u} {F : Finset V} (x : FinBDState F) :
    Finset (FinBDState F) := by classical exact Finset.univ.filter (fun y ↦ x < y)

private lemma mem_principalUpSet {V : Type u} {F : Finset V} {x y : FinBDState F} :
    y ∈ principalUpSet x ↔ x ≤ y := by classical simp [principalUpSet]

private lemma mem_strictUpSet {V : Type u} {F : Finset V} {x y : FinBDState F} :
    y ∈ strictUpSet x ↔ x < y := by classical simp [strictUpSet]

private lemma isFinBDUpSet_principal {V : Type u} {F : Finset V} (x : FinBDState F) :
    IsFinBDUpSet (principalUpSet x) :=
  fun _ _ hy hyz ↦ mem_principalUpSet.mpr ((mem_principalUpSet.mp hy).trans hyz)

private lemma isFinBDUpSet_strict {V : Type u} {F : Finset V} (x : FinBDState F) :
    IsFinBDUpSet (strictUpSet x) :=
  fun _ _ hy hyz ↦ mem_strictUpSet.mpr (lt_of_lt_of_le (mem_strictUpSet.mp hy) hyz)

private lemma principalUpSet_nonempty {V : Type u} {F : Finset V} (x : FinBDState F) :
    (principalUpSet x).Nonempty := ⟨x, mem_principalUpSet.mpr le_rfl⟩

private lemma strictUpSet_nonempty_of_ne_top {V : Type u} {F : Finset V} {x : FinBDState F}
    (hx : x ≠ finTopState F) : (strictUpSet x).Nonempty :=
  ⟨finTopState F, mem_strictUpSet.mpr (lt_of_le_of_ne (le_finTopState x) hx)⟩

private lemma notMem_principalUpSet_bot_of_ne {V : Type u} {F : Finset V} {x : FinBDState F}
    (hx : x ≠ finBotState F) : finBotState F ∉ principalUpSet x :=
  fun h ↦ hx (le_antisymm (mem_principalUpSet.mp h) (finBotState_le x))

private lemma notMem_strictUpSet_bot {V : Type u} {F : Finset V} (x : FinBDState F) :
    finBotState F ∉ strictUpSet x :=
  fun h ↦ not_lt_of_ge (finBotState_le x) (mem_strictUpSet.mp h)

private def foldForm {V : Type u} (op : BDForm V → BDForm V → BDForm V) :
    (l : List (BDForm V)) → l ≠ [] → BDForm V
  | [φ], _ => φ
  | φ :: ψ :: tl, _ => op φ (foldForm op (ψ :: tl) (List.cons_ne_nil ψ tl))

private lemma varSet_foldForm {V : Type u} {F : Finset V} (op : BDForm V → BDForm V → BDForm V)
    (hop : ∀ φ ψ, (op φ ψ).varSet = φ.varSet ∪ ψ.varSet) :
    ∀ (l : List (BDForm V)) (hl : l ≠ []),
      (∀ φ ∈ l, φ.varSet ⊆ (F : Set V)) → (foldForm op l hl).varSet ⊆ (F : Set V)
  | [φ], _, h => h φ (by simp)
  | φ :: ψ :: tl, _, h => by
    rw [foldForm, hop]
    exact Set.union_subset (h φ (by simp))
      (varSet_foldForm op hop (ψ :: tl) (List.cons_ne_nil ψ tl) fun χ hχ ↦ h χ (by simp [hχ]))

private lemma satPos_foldConj {V : Type u} {W : Type w} [Nonempty W] (M : BDModel V W) (y : W) :
    ∀ (l : List (BDForm V)) (hl : l ≠ []),
      M.SatPos y (foldForm BDForm.conj l hl) ↔ ∀ φ ∈ l, M.SatPos y φ
  | [_], _ => by simp [foldForm]
  | _ :: ψ :: tl, _ => by simp only [foldForm, BDModel.satPos_conj,
      satPos_foldConj M y (ψ :: tl) (List.cons_ne_nil ψ tl), List.mem_cons, forall_eq_or_imp]

private lemma satPos_foldDisj {V : Type u} {W : Type w} [Nonempty W] (M : BDModel V W) (y : W) :
    ∀ (l : List (BDForm V)) (hl : l ≠ []),
      M.SatPos y (foldForm BDForm.disj l hl) ↔ ∃ φ ∈ l, M.SatPos y φ
  | [_], _ => by simp [foldForm]
  | _ :: ψ :: tl, _ => by simp only [foldForm, BDModel.satPos_disj,
      satPos_foldDisj M y (ψ :: tl) (List.cons_ne_nil ψ tl), List.mem_cons, exists_eq_or_imp]

private noncomputable def stateFormula {V : Type u} {F : Finset V}
    (x : FinBDState F) (hx : x ≠ finBotState F) : BDForm V :=
  let posLits := ((Finset.univ.filter fun p : F ↦ (x p).1 = true).toList).map fun p ↦
    BDForm.var p.1
  let negLits := ((Finset.univ.filter fun p : F ↦ (x p).2 = true).toList).map fun p ↦
    (BDForm.var p.1).neg
  have hne : posLits ++ negLits ≠ [] := by
    intro hemp; apply hx; funext p
    rcases hp1 : (x p).1 with _ | _ <;> rcases hp2 : (x p).2 with _ | _
    · exact Prod.ext hp1 hp2
    · exact False.elim (List.ne_nil_of_mem (List.mem_append_right _ (List.mem_map.mpr
        ⟨p, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp2⟩), rfl⟩)) hemp)
    all_goals exact False.elim (List.ne_nil_of_mem (List.mem_append_left _ (List.mem_map.mpr
      ⟨p, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp1⟩), rfl⟩)) hemp)
  foldForm BDForm.conj (posLits ++ negLits) hne

private theorem stateFormula_spec {V : Type u} [DecidableEq V] {F : Finset V} (p₀ : V)
    (x : FinBDState F) (hx : x ≠ finBotState F) :
    (stateFormula x hx).varSet ⊆ (F : Set V) ∧
      ∀ y : FinBDState F, (finCanonicalBDModel F p₀).SatPos y (stateFormula x hx) ↔ x ≤ y := by
  dsimp only [stateFormula]
  refine ⟨varSet_foldForm BDForm.conj (fun _ _ ↦ rfl) _ _ fun φ hφ ↦ ?_, fun y ↦ ?_⟩
  · rcases List.mem_append.mp hφ with hφ | hφ <;>
      (rcases List.mem_map.mp hφ with ⟨p, _, rfl⟩; exact Set.singleton_subset_iff.mpr p.2)
  · rw [satPos_foldConj]; refine ⟨fun h p ↦ ⟨?_, ?_⟩, fun hxy φ hφ ↦ ?_⟩
    · cases hp1 : (x p).1; · exact Bool.false_le _
      have hs : (y p).1 = true := by
        simpa [finCanonicalBDModel_valPos_of_mem p₀ p.2] using h (BDForm.var p.1)
          (List.mem_append_left _ (List.mem_map.mpr ⟨p, Finset.mem_toList.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp1⟩), rfl⟩))
      simp [hs]
    · cases hp2 : (x p).2; · exact Bool.false_le _
      have hs : (y p).2 = true := by
        simpa [finCanonicalBDModel_valNeg_of_mem p₀ p.2] using h (BDForm.var p.1).neg
          (List.mem_append_right _ (List.mem_map.mpr ⟨p, Finset.mem_toList.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp2⟩), rfl⟩))
      simp [hs]
    · rcases List.mem_append.mp hφ with hφ | hφ <;> rcases List.mem_map.mp hφ with ⟨p, hp, rfl⟩
      · have hle := (hxy p).1; rw [(Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2] at hle
        simpa [finCanonicalBDModel_valPos_of_mem p₀ p.2] using le_antisymm (Bool.le_true _) hle
      · have hle := (hxy p).2; rw [(Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2] at hle
        simpa [finCanonicalBDModel_valNeg_of_mem p₀ p.2] using le_antisymm (Bool.le_true _) hle

/-- Every nonempty upset $U \subseteq \mathrm{FinBDState}(F) \setminus \{w_{\mathbf{N}}\}$ is the
positive extension of an explicit Belnap–Dunn formula whose variables lie in $F$. -/
theorem exists_bdForm_extPos_eq_upset {V : Type u} [DecidableEq V] {F : Finset V} (p₀ : V)
    (U : Finset (FinBDState F)) (hU_ne : U.Nonempty) (hU_bot : finBotState F ∉ U)
    (hU_up : IsFinBDUpSet U) :
    ∃ φ : BDForm V, φ.varSet ⊆ (F : Set V) ∧
      (finCanonicalBDModel F p₀).extPos φ = (U : Set (FinBDState F)) := by
  let forms := U.attach.toList.map fun x ↦ stateFormula x.1 (fun h ↦ hU_bot (h ▸ x.2))
  have hforms : forms ≠ [] := by
    rcases hU_ne with ⟨x, hx⟩; intro hemp
    exact List.ne_nil_of_mem (Finset.mem_toList.mpr (Finset.mem_attach U ⟨x, hx⟩))
      (List.map_eq_nil_iff.mp hemp)
  refine ⟨foldForm BDForm.disj forms hforms,
    varSet_foldForm BDForm.disj (fun _ _ ↦ rfl) forms hforms fun φ hφ ↦ ?_, ?_⟩
  · rcases List.mem_map.mp hφ with ⟨x, _, rfl⟩; exact (stateFormula_spec p₀ x.1 _).1
  · ext y; simp only [BDModel.mem_extPos_iff, satPos_foldDisj, Finset.mem_coe, forms, List.mem_map]
    exact ⟨fun ⟨_, ⟨⟨x, hxU⟩, _, rfl⟩, hy⟩ ↦ hU_up hxU (((stateFormula_spec p₀ x _).2 y).mp hy),
      fun hyU ↦ ⟨_, ⟨⟨y, hyU⟩, Finset.mem_toList.mpr (Finset.mem_attach U ⟨y, hyU⟩), rfl⟩,
        ((stateFormula_spec p₀ y _).2 y).mpr le_rfl⟩⟩

private theorem extPos_isUpSet_and_top_not_bot {V : Type u} [DecidableEq V] {F : Finset V}
    (p₀ : V) {φ : BDForm V} (hφ : φ.varSet ⊆ (F : Set V)) :
    (∀ x y : FinBDState F, x ≤ y →
        ((finCanonicalBDModel F p₀).SatPos x φ → (finCanonicalBDModel F p₀).SatPos y φ) ∧
        ((finCanonicalBDModel F p₀).SatNeg x φ → (finCanonicalBDModel F p₀).SatNeg y φ)) ∧
      ¬(finCanonicalBDModel F p₀).SatPos (finBotState F) φ ∧
      ¬(finCanonicalBDModel F p₀).SatNeg (finBotState F) φ ∧
      (finCanonicalBDModel F p₀).SatPos (finTopState F) φ ∧
      (finCanonicalBDModel F p₀).SatNeg (finTopState F) φ := by
  induction φ with
  | var p =>
    have hpF : p ∈ F := hφ rfl
    refine ⟨fun x y hxy ↦ ?_, by simp [finCanonicalBDModel_valPos_of_mem p₀ hpF, finBotState],
      by simp [finCanonicalBDModel_valNeg_of_mem p₀ hpF, finBotState],
      by simp [finCanonicalBDModel_valPos_of_mem p₀ hpF, finTopState],
      by simp [finCanonicalBDModel_valNeg_of_mem p₀ hpF, finTopState]⟩
    simp only [BDModel.satPos_var, BDModel.satNeg_var, finCanonicalBDModel_valPos_of_mem p₀ hpF,
      finCanonicalBDModel_valNeg_of_mem p₀ hpF, Set.mem_ofPred_eq]
    exact ⟨fun h1 ↦ le_antisymm (Bool.le_true _) (h1 ▸ (hxy ⟨p, hpF⟩).1),
      fun h2 ↦ le_antisymm (Bool.le_true _) (h2 ▸ (hxy ⟨p, hpF⟩).2)⟩
  | neg _ ih =>
    rcases ih hφ with ⟨hmon, hnp, hnn, htp, htn⟩
    exact ⟨fun x y hxy ↦ ⟨(hmon x y hxy).2, (hmon x y hxy).1⟩, hnn, hnp, htn, htp⟩
  | conj _ _ ihφ ihψ =>
    rcases ihφ (Set.Subset.trans Set.subset_union_left hφ) with ⟨hm1, hnp1, hnn1, htp1, htn1⟩
    rcases ihψ (Set.Subset.trans Set.subset_union_right hφ) with ⟨hm2, _, hnn2, htp2, _⟩
    exact ⟨fun x y hxy ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨(hm1 x y hxy).1 h1, (hm2 x y hxy).1 h2⟩,
      fun h ↦ h.elim (fun h1 ↦ Or.inl ((hm1 x y hxy).2 h1))
        (fun h2 ↦ Or.inr ((hm2 x y hxy).2 h2))⟩,
      by simp [hnp1], by simp [hnn1, hnn2], ⟨htp1, htp2⟩, Or.inl htn1⟩
  | disj _ _ ihφ ihψ =>
    rcases ihφ (Set.Subset.trans Set.subset_union_left hφ) with ⟨hm1, hnp1, hnn1, htp1, htn1⟩
    rcases ihψ (Set.Subset.trans Set.subset_union_right hφ) with ⟨hm2, hnp2, _, _, htn2⟩
    exact ⟨fun x y hxy ↦ ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl ((hm1 x y hxy).1 h1))
        (fun h2 ↦ Or.inr ((hm2 x y hxy).1 h2)),
      fun ⟨h1, h2⟩ ↦ ⟨(hm1 x y hxy).2 h1, (hm2 x y hxy).2 h2⟩⟩,
      by simp [hnp1, hnp2], by simp [hnn1], Or.inl htp1, ⟨htn1, htn2⟩⟩

/-- Finite Upset/Möbius Classicalization: any $[0, 1]$-valued monotone modular function $P$ on
nonempty upsets of `FinBDState F \ {finBotState F}` is represented by a nonnegative atom weight
distribution $m : \mathrm{FinBDState}(F) \to \mathbb{R}$ summing to $1$. -/
theorem exists_fin_weight_of_upset_modular {V : Type u} [DecidableEq V] (F : Finset V)
    (hF : F.Nonempty) (P : Finset (FinBDState F) → ℝ)
    (hP_mem : ∀ U, U.Nonempty → finBotState F ∉ U → IsFinBDUpSet U → P U ∈ Set.Icc (0 : ℝ) 1)
    (hP_mono : ∀ {U₁ U₂}, U₁.Nonempty → finBotState F ∉ U₂ → IsFinBDUpSet U₁ → IsFinBDUpSet U₂ →
      U₁ ⊆ U₂ → P U₁ ≤ P U₂)
    (hP_mod : ∀ {U₁ U₂}, (U₁ ∩ U₂).Nonempty → finBotState F ∉ U₁ → finBotState F ∉ U₂ →
      IsFinBDUpSet U₁ → IsFinBDUpSet U₂ → P (U₁ ∪ U₂) + P (U₁ ∩ U₂) = P U₁ + P U₂) :
    ∃ m : FinBDState F → ℝ, (∀ x, 0 ≤ m x) ∧ (∑ x, m x = 1) ∧
      ∀ U, U.Nonempty → finBotState F ∉ U → IsFinBDUpSet U → P U = ∑ x ∈ U, m x := by
  classical
  have hBotNeTop : finBotState F ≠ finTopState F := by
    rcases hF with ⟨p₀, hp₀⟩; intro heq
    have h := congr_fun heq ⟨p₀, hp₀⟩; simp [finBotState, finTopState] at h
  let m : FinBDState F → ℝ := fun x ↦
    if x = finBotState F then 1 - P (Finset.univ.erase (finBotState F))
    else if x = finTopState F then P (principalUpSet (finTopState F))
    else P (principalUpSet x) - P (strictUpSet x)
  have hErase_ne : (Finset.univ.erase (finBotState F)).Nonempty :=
    ⟨finTopState F, Finset.mem_erase.mpr ⟨hBotNeTop.symm, Finset.mem_univ _⟩⟩
  have hErase_bot : finBotState F ∉ Finset.univ.erase (finBotState F) := Finset.notMem_erase _ _
  have hErase_up : IsFinBDUpSet (Finset.univ.erase (finBotState F)) := fun x y hx hxy ↦
    Finset.mem_erase.mpr ⟨fun hybot ↦ (Finset.mem_erase.mp hx).1
      (le_antisymm (hybot ▸ hxy) (finBotState_le x)), Finset.mem_univ y⟩
  have hm_nonneg : ∀ x, 0 ≤ m x := by
    intro x; dsimp only [m]; split_ifs with hxb hxt
    · linarith [(hP_mem _ hErase_ne hErase_bot hErase_up).2]
    · subst hxt; exact (hP_mem _ (principalUpSet_nonempty _)
        (notMem_principalUpSet_bot_of_ne hxb) (isFinBDUpSet_principal _)).1
    · linarith [hP_mono (strictUpSet_nonempty_of_ne_top hxt)
        (notMem_principalUpSet_bot_of_ne hxb) (isFinBDUpSet_strict x) (isFinBDUpSet_principal x)
        (fun y hy ↦ mem_principalUpSet.mpr (le_of_lt (mem_strictUpSet.mp hy)))]
  have hP_principal : ∀ x, x ≠ finBotState F → P (principalUpSet x) =
      if x = finTopState F then m x else m x + P (strictUpSet x) := by
    intro x hxb; dsimp only [m]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxb]
    split_ifs with hxt
    · subst hxt; rfl
    · linarith
  have hU_eq : ∀ n : ℕ, ∀ U : Finset (FinBDState F), U.card = n → U.Nonempty →
      finBotState F ∉ U → IsFinBDUpSet U → P U = ∑ x ∈ U, m x := by
    intro n; refine Nat.strongRecOn n fun n ih U hcard hUne hUbot hUup ↦ ?_
    obtain ⟨x₀, hx₀min⟩ := exists_minimal_of_wellFoundedLT (fun x ↦ x ∈ U) hUne
    have hx₀U : x₀ ∈ U := hx₀min.prop
    have hx₀_ne_bot : x₀ ≠ finBotState F := fun h ↦ hUbot (h ▸ hx₀U)
    have hprinc_sub : principalUpSet x₀ ⊆ U := fun y hy ↦ hUup hx₀U (mem_principalUpSet.mp hy)
    by_cases hsingle : U = {x₀}
    · subst hsingle
      have hx₀_top : x₀ = finTopState F :=
        (Finset.mem_singleton.mp (hprinc_sub (mem_principalUpSet.mpr (le_finTopState x₀)))).symm
      subst hx₀_top
      have hpeq : principalUpSet (finTopState F) = {finTopState F} := by
        ext y; simp only [mem_principalUpSet, Finset.mem_singleton]
        exact ⟨fun h ↦ le_antisymm (le_finTopState y) h, fun h ↦ h ▸ le_rfl⟩
      rw [Finset.sum_singleton, ← hpeq]; dsimp only [m]; simp [hBotNeTop.symm]
    · have hU'_ne : (U.erase x₀).Nonempty := by
        have hnt : U.Nontrivial := ⟨x₀, hx₀U, by
          by_contra! hnot; apply hsingle; ext z
          exact ⟨fun hz ↦ Finset.mem_singleton.mpr (hnot z hz).symm,
            fun hz ↦ (Finset.mem_singleton.mp hz) ▸ hx₀U⟩⟩
        rcases Finset.exists_mem_ne (Finset.one_lt_card_iff_nontrivial.mpr hnt) x₀
          with ⟨y, hyU, hyne⟩
        exact ⟨y, Finset.mem_erase.mpr ⟨hyne, hyU⟩⟩
      let U' := U.erase x₀
      have hU'_bot : finBotState F ∉ U' := fun h ↦ hUbot (Finset.mem_of_mem_erase h)
      have hU'_up : IsFinBDUpSet U' := fun y z hy hyz ↦ by
        rcases Finset.mem_erase.mp hy with ⟨hyne, hyU⟩
        exact Finset.mem_erase.mpr
          ⟨fun hz ↦ hyne (hx₀min.eq_of_le hyU (hz ▸ hyz)), hUup hyU hyz⟩
      have hx₀_not_top : x₀ ≠ finTopState F := by
        rintro rfl; rcases hU'_ne with ⟨y, hy⟩
        rcases Finset.mem_erase.mp hy with ⟨hyne, hyU⟩
        exact hyne (hx₀min.eq_of_le hyU (le_finTopState y))
      have hunion : U' ∪ principalUpSet x₀ = U := by
        ext y; simp only [U', Finset.mem_union, Finset.mem_erase, mem_principalUpSet]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ hUup hx₀U h2),
          fun hyU ↦ if hyx : y = x₀ then Or.inr (hyx ▸ le_rfl) else Or.inl ⟨hyx, hyU⟩⟩
      have hinter : U' ∩ principalUpSet x₀ = strictUpSet x₀ := by
        ext y
        simp only [U', Finset.mem_inter, Finset.mem_erase, mem_principalUpSet, mem_strictUpSet]
        exact ⟨fun ⟨⟨hyne, _⟩, hx₀y⟩ ↦ lt_of_le_of_ne hx₀y hyne.symm,
          fun hlt ↦ ⟨⟨hlt.ne', hUup hx₀U hlt.le⟩, hlt.le⟩⟩
      have hmod := hP_mod (hinter.symm ▸ strictUpSet_nonempty_of_ne_top hx₀_not_top) hU'_bot
        (notMem_principalUpSet_bot_of_ne hx₀_ne_bot) hU'_up (isFinBDUpSet_principal x₀)
      rw [hunion, hinter] at hmod
      have hstrict_sub : strictUpSet x₀ ⊂ U := by
        rw [Finset.ssubset_iff_of_subset (fun y hy ↦ hUup hx₀U (mem_strictUpSet.mp hy).le)]
        exact ⟨x₀, hx₀U, by simp [mem_strictUpSet]⟩
      have ih1 := ih U'.card (hcard ▸ Finset.card_erase_lt_of_mem hx₀U) U' rfl hU'_ne hU'_bot hU'_up
      have ih2 := ih (strictUpSet x₀).card (hcard ▸ Finset.card_lt_card hstrict_sub)
        (strictUpSet x₀) rfl (strictUpSet_nonempty_of_ne_top hx₀_not_top)
        (notMem_strictUpSet_bot x₀) (isFinBDUpSet_strict x₀)
      have hpr := hP_principal x₀ hx₀_ne_bot
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx₀_not_top] at hpr
      linarith [(Finset.add_sum_erase U m hx₀U).symm]
  have hsum_erase := hU_eq _ _ rfl hErase_ne hErase_bot hErase_up
  have hm_bot : m (finBotState F) = 1 - P (Finset.univ.erase (finBotState F)) := by simp [m]
  have hm_sum : ∑ x : FinBDState F, m x = 1 := by
    linarith [(Finset.add_sum_erase (Finset.univ : Finset (FinBDState F)) m
      (Finset.mem_univ (finBotState F))).symm]
  exact ⟨m, hm_nonneg, hm_sum, fun U hne hbot hup ↦ hU_eq U.card U rfl hne hbot hup⟩

/-- Finite-variable classicalization from any modular `[0, 1]`-valued positive-formula valuation. -/
theorem exists_fin_classicalBDProbModel_of_modular_fn {V : Type u} [DecidableEq V]
    (F : Finset V) (p₀ : V) (f : BDForm V → ℝ)
    (hf_mem : ∀ φ, φ.varSet ⊆ (F : Set V) → f φ ∈ Set.Icc (0 : ℝ) 1)
    (hf_mono : ∀ {φ χ}, φ.varSet ⊆ (F : Set V) → χ.varSet ⊆ (F : Set V) →
      BDValidSequent φ χ → f φ ≤ f χ)
    (hf_ex : ∀ φ χ, φ.varSet ⊆ (F : Set V) → χ.varSet ⊆ (F : Set V) →
      f (φ.disj χ) + f (φ.conj χ) = f φ + f χ) :
    ∃ C : ClassicalBDProbModel V (FinBDState F),
      C.toBDModel = finCanonicalBDModel F p₀ ∧
      (∀ φ : BDForm V, φ.varSet ⊆ (F : Set V) →
        C.prob (C.extPos φ) = f φ ∧ C.prob (C.extNeg φ) = f φ.neg) := by
  classical
  by_cases hF : F.Nonempty
  · have hEq : ∀ {φ χ : BDForm V}, φ.varSet ⊆ (F : Set V) → χ.varSet ⊆ (F : Set V) →
        (finCanonicalBDModel F p₀).extPos φ = (finCanonicalBDModel F p₀).extPos χ → f φ = f χ := by
      intro φ χ hφ hχ hext
      have hseq : ∀ {ψ₁ ψ₂ : BDForm V}, ψ₁.varSet ⊆ (F : Set V) → ψ₂.varSet ⊆ (F : Set V) →
          (finCanonicalBDModel F p₀).extPos ψ₁ ⊆ (finCanonicalBDModel F p₀).extPos ψ₂ →
          BDValidSequent ψ₁ ψ₂ := by
        intro ψ₁ ψ₂ h1 h2 hsub; rw [bdValidSequent_iff_canonical]; intro v hv
        let x : FinBDState F := fun p ↦ v p.1
        have hx1 : (finCanonicalBDModel F p₀).SatPos x ψ₁ :=
          (@BDModel.sat_congr_on_varSet V _ _ _ _ (canonicalBDModel V) (finCanonicalBDModel F p₀)
            v x ψ₁
            (fun p hp ↦ by simp [finCanonicalBDModel_valPos_of_mem p₀ (h1 hp), x])
            (fun p hp ↦ by simp [finCanonicalBDModel_valNeg_of_mem p₀ (h1 hp), x])).1.mp hv
        exact (@BDModel.sat_congr_on_varSet V _ _ _ _ (finCanonicalBDModel F p₀)
          (canonicalBDModel V) x v ψ₂
          (fun p hp ↦ by simp [finCanonicalBDModel_valPos_of_mem p₀ (h2 hp), x])
          (fun p hp ↦ by simp [finCanonicalBDModel_valNeg_of_mem p₀ (h2 hp), x])).1.mp
          (hsub hx1)
      exact le_antisymm (hf_mono hφ hχ (hseq hφ hχ hext.subset))
        (hf_mono hχ hφ (hseq hχ hφ hext.symm.subset))
    let P : Finset (FinBDState F) → ℝ := fun U ↦
      if h : U.Nonempty ∧ finBotState F ∉ U ∧ IsFinBDUpSet U then
        f (exists_bdForm_extPos_eq_upset p₀ U h.1 h.2.1 h.2.2).choose
      else 0
    have hP_spec : ∀ U (hne : U.Nonempty) (hbot : finBotState F ∉ U) (hup : IsFinBDUpSet U)
        (φ : BDForm V), φ.varSet ⊆ (F : Set V) →
        (finCanonicalBDModel F p₀).extPos φ = (U : Set (FinBDState F)) → P U = f φ := by
      intro U hne hbot hup φ hφ hext
      have hcond : U.Nonempty ∧ finBotState F ∉ U ∧ IsFinBDUpSet U := ⟨hne, hbot, hup⟩
      have hPU : P U = f (exists_bdForm_extPos_eq_upset p₀ U hcond.1 hcond.2.1 hcond.2.2).choose :=
        by simp [P, hcond]
      have hch := (exists_bdForm_extPos_eq_upset p₀ U hcond.1 hcond.2.1 hcond.2.2).choose_spec
      exact hPU.trans (hEq hch.1 hφ (hch.2.trans hext.symm))
    obtain ⟨m, hm_nonneg, hm_sum, hm_upset⟩ := exists_fin_weight_of_upset_modular F hF P
      (fun U hne hbot hup ↦ by
        rcases exists_bdForm_extPos_eq_upset p₀ U hne hbot hup with ⟨φ, hφ, hext⟩
        rw [hP_spec U hne hbot hup φ hφ hext]; exact hf_mem φ hφ)
      (fun {U₁ U₂} hne1 hbot2 hup1 hup2 hsub ↦ by
        rcases exists_bdForm_extPos_eq_upset p₀ U₁ hne1 (fun h ↦ hbot2 (hsub h)) hup1
          with ⟨φ₁, hφ₁, hext1⟩
        rcases exists_bdForm_extPos_eq_upset p₀ U₂ (hne1.mono hsub) hbot2 hup2
          with ⟨φ₂, hφ₂, hext2⟩
        rw [hP_spec U₁ hne1 (fun h ↦ hbot2 (hsub h)) hup1 φ₁ hφ₁ hext1,
          hP_spec U₂ (hne1.mono hsub) hbot2 hup2 φ₂ hφ₂ hext2]
        have h12 : (φ₁.disj φ₂).varSet ⊆ (F : Set V) := Set.union_subset hφ₁ hφ₂
        rw [← hEq h12 hφ₂ (by rw [BDModel.extPos_disj, hext1, hext2]
                              exact Set.union_eq_right.mpr (Finset.coe_subset.mpr hsub))]
        exact hf_mono hφ₁ h12 (bdValidSequent_disj_left φ₁ φ₂))
      (fun {U₁ U₂} hint_ne hbot1 hbot2 hup1 hup2 ↦ by
        have hne1 := hint_ne.mono Finset.inter_subset_left
        have hne2 := hint_ne.mono Finset.inter_subset_right
        have hun_up : IsFinBDUpSet (U₁ ∪ U₂) := fun _ _ hx hxy ↦
          (Finset.mem_union.mp hx).elim (fun h ↦ Finset.mem_union_left _ (hup1 h hxy))
            (fun h ↦ Finset.mem_union_right _ (hup2 h hxy))
        have hint_up : IsFinBDUpSet (U₁ ∩ U₂) := fun _ _ hx hxy ↦
          Finset.mem_inter.mpr ⟨hup1 (Finset.mem_inter.mp hx).1 hxy,
            hup2 (Finset.mem_inter.mp hx).2 hxy⟩
        rcases exists_bdForm_extPos_eq_upset p₀ U₁ hne1 hbot1 hup1 with ⟨φ₁, hφ₁, hext1⟩
        rcases exists_bdForm_extPos_eq_upset p₀ U₂ hne2 hbot2 hup2 with ⟨φ₂, hφ₂, hext2⟩
        rw [hP_spec U₁ hne1 hbot1 hup1 φ₁ hφ₁ hext1, hP_spec U₂ hne2 hbot2 hup2 φ₂ hφ₂ hext2,
          hP_spec (U₁ ∪ U₂) (hne1.mono Finset.subset_union_left) (by simp [hbot1, hbot2]) hun_up
            (φ₁.disj φ₂) (Set.union_subset hφ₁ hφ₂)
            (by rw [BDModel.extPos_disj, hext1, hext2, Finset.coe_union]),
          hP_spec (U₁ ∩ U₂) hint_ne (by simp [hbot1]) hint_up (φ₁.conj φ₂)
            (Set.union_subset hφ₁ hφ₂)
            (by rw [BDModel.extPos_conj, hext1, hext2, Finset.coe_inter])]
        exact hf_ex φ₁ φ₂ hφ₁ hφ₂)
    let C := ClassicalBDProbModel.ofFinWeight (finCanonicalBDModel F p₀) m hm_nonneg hm_sum
    have hPos : ∀ ψ : BDForm V, ψ.varSet ⊆ (F : Set V) → C.prob (C.extPos ψ) = f ψ := by
      intro ψ hψ
      let Uψ := Finset.univ.filter (· ∈ (finCanonicalBDModel F p₀).extPos ψ)
      have hprop := extPos_isUpSet_and_top_not_bot p₀ hψ
      have hUne : Uψ.Nonempty := ⟨finTopState F, by simp [Uψ, hprop.2.2.2.1]⟩
      have hbot : finBotState F ∉ Uψ := by simp [Uψ, hprop.2.1]
      have hup : IsFinBDUpSet Uψ := fun x y hx hxy ↦ by
        simp only [Uψ, Finset.mem_filter, Finset.mem_univ, true_and, BDModel.mem_extPos_iff]
          at hx ⊢
        exact (hprop.1 x y hxy).1 hx
      change (ClassicalBDProbModel.ofFinWeight _ m hm_nonneg hm_sum).prob
        ((finCanonicalBDModel F p₀).extPos ψ) = f ψ
      rw [ClassicalBDProbModel.ofFinWeight_prob (finCanonicalBDModel F p₀) m hm_nonneg hm_sum]
      exact (hm_upset Uψ hUne hbot hup).symm.trans
        (hP_spec Uψ hUne hbot hup ψ hψ (by ext x; simp [Uψ]))
    exact ⟨C, rfl, fun φ hφ ↦ ⟨hPos φ hφ, hPos φ.neg hφ⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hF; subst hF
    refine ⟨ClassicalBDProbModel.ofFinWeight (finCanonicalBDModel ∅ p₀) (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) (by simp), rfl, fun φ hφ ↦ ?_⟩
    rcases φ.varSet_nonempty with ⟨q, hq⟩
    have hq_emp : q ∈ (∅ : Finset V) := hφ hq; simp at hq_emp

/-- Finite-variable classicalization of any `BDPMProbModel`. -/
theorem exists_fin_classicalBDProbModel_of_pmProb {V : Type u} [DecidableEq V] {W : Type w}
    [Nonempty W] (M : BDPMProbModel V W) (F : Finset V) (p₀ : V) :
    ∃ C : ClassicalBDProbModel V (FinBDState F),
      C.toBDModel = finCanonicalBDModel F p₀ ∧
      (∀ φ : BDForm V, φ.varSet ⊆ (F : Set V) →
        C.prob (C.extPos φ) = M.mu (M.extPos φ) ∧ C.prob (C.extNeg φ) = M.mu (M.extNeg φ)) := by
  obtain ⟨C, hCmod, hC⟩ := exists_fin_classicalBDProbModel_of_modular_fn F p₀
    (fun φ ↦ M.mu (M.extPos φ)) (fun _ _ ↦ M.mu_mem _)
    (fun _ _ hseq ↦ M.mon (hseq.validSequent M.toBDModel).1)
    (fun φ χ _ _ ↦ by linarith [M.ex φ χ])
  exact ⟨C, hCmod, fun φ hφ ↦ ⟨(hC φ hφ).1, (hC φ hφ).2.trans (M.neg φ).symm⟩⟩

/-- Finite-variable classicalization of any `BDFourProbModel`. -/
theorem exists_fin_classicalBDProbModel_of_fourProb {V : Type u} [DecidableEq V] {W : Type w}
    [Nonempty W] (M : BDFourProbModel V W) (F : Finset V) (p₀ : V) :
    ∃ C : ClassicalBDProbModel V (FinBDState F),
      C.toBDModel = finCanonicalBDModel F p₀ ∧
      (∀ φ : BDForm V, φ.varSet ⊆ (F : Set V) →
        C.prob (C.extPureBel φ) = M.mu4 (M.extPureBel φ) ∧
        C.prob (C.extPureDisbel φ) = M.mu4 (M.extPureDisbel φ) ∧
        C.prob (C.extConfl φ) = M.mu4 (M.extConfl φ) ∧
        C.prob (C.extUncert φ) = M.mu4 (M.extUncert φ)) := by
  obtain ⟨C, hCmod, hC⟩ := exists_fin_classicalBDProbModel_of_modular_fn F p₀
    (fun φ ↦ M.posMass φ) (fun φ _ ↦ M.posMass_mem_Icc φ)
    (fun _ _ hseq ↦ M.bcMon (hseq.validSequent M.toBDModel))
    (fun φ χ _ _ ↦ by have hex := M.bcEx φ χ; simp only [BDFourProbModel.posMass_def] at hex ⊢
                      linarith)
  refine ⟨C, hCmod, fun φ hφ ↦ ?_⟩
  have hpos := (hC φ hφ).1; have hneg := (hC φ hφ).2
  have hcn := (hC (φ.conj φ.neg) (by simp [hφ])).1
  have hdn := (hC (φ.disj φ.neg) (by simp [hφ])).1
  have hCpos := C.prob_extPos_eq φ; have hCneg := C.prob_extNeg_eq φ
  have hCcn : C.prob (C.extPos (φ.conj φ.neg)) = C.prob (C.extConfl φ) := by rw [C.extPos_conj_neg]
  have hCdn := C.prob_extPos_disj_neg_eq φ
  rw [M.posMass_conj_neg] at hcn; rw [M.posMass_disj_neg] at hdn
  rw [M.posMass_neg] at hneg; rw [M.posMass_def] at hpos
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private def restrictFin {V : Type u} (F : Finset V) (v : V → Bool × Bool) : FinBDState F :=
  fun p ↦ v p.1

private theorem preimage_restrictFin_extPos {V : Type u} [DecidableEq V] {F : Finset V} (p₀ : V)
    {φ : BDForm V} (hφ : φ.varSet ⊆ (F : Set V)) :
    restrictFin F ⁻¹' (finCanonicalBDModel F p₀).extPos φ = (canonicalBDModel V).extPos φ :=
  Set.ext fun v ↦ (@BDModel.sat_congr_on_varSet V _ _ _ _ (finCanonicalBDModel F p₀)
    (canonicalBDModel V) (restrictFin F v) v φ
    (fun p hp ↦ by simp [finCanonicalBDModel_valPos_of_mem p₀ (hφ hp), restrictFin])
    (fun p hp ↦ by simp [finCanonicalBDModel_valNeg_of_mem p₀ (hφ hp), restrictFin])).1

private theorem glue_classicalBDProbModels {V : Type u} [DecidableEq V] (p₀ : V)
    (C_fin : ∀ F : Finset V, ClassicalBDProbModel V (FinBDState F))
    (hmod : ∀ F, (C_fin F).toBDModel = finCanonicalBDModel F p₀) :
    ∃ C : ClassicalBDProbModel V (V → Bool × Bool),
      C.toBDModel = canonicalBDModel V ∧
      ∀ (φ : BDForm V) (c : ℝ),
        (∀ F : Finset V, φ.vars ⊆ F → (C_fin F).prob ((C_fin F).extPos φ) = c) →
        C.prob (C.extPos φ) = c := by
  let Ω := Set (V → Bool × Bool) → Set.Icc (0 : ℝ) 1
  let sect : ∀ F : Finset V, FinBDState F → V → Bool × Bool := fun F x p ↦
    if hp : p ∈ F then x ⟨p, hp⟩ else (false, false)
  have hsect_left : ∀ (F : Finset V) (x : FinBDState F), restrictFin F (sect F x) = x := by
    intro F x; funext ⟨p, hp⟩; simp [restrictFin, sect, hp]
  let net : Finset V → Ω := fun F X ↦ ⟨(C_fin F).prob (sect F ⁻¹' X), (C_fin F).prob_mem _⟩
  obtain ⟨π, hπ⟩ : ∃ π : Ω, MapClusterPt π Filter.atTop net :=
    exists_clusterPt_of_compactSpace (Filter.map net Filter.atTop)
  have eval_cont : ∀ X : Set (V → Bool × Bool), Continuous (fun ω : Ω ↦ (ω X : ℝ)) :=
    fun X ↦ continuous_subtype_val.comp (continuous_apply X)
  have h_empty : (π ∅ : ℝ) = 0 :=
    (isClosed_eq (eval_cont ∅) continuous_const).mem_of_mapClusterPt hπ
      (Filter.Eventually.of_forall fun F ↦ by
        change (C_fin F).prob (sect F ⁻¹' ∅) = 0; simpa using (C_fin F).prob_empty)
  have h_univ : (π Set.univ : ℝ) = 1 :=
    (isClosed_eq (eval_cont Set.univ) continuous_const).mem_of_mapClusterPt hπ
      (Filter.Eventually.of_forall fun F ↦ by
        change (C_fin F).prob (sect F ⁻¹' Set.univ) = 1; simpa using (C_fin F).prob_univ)
  have h_add : ∀ {X Y : Set (V → Bool × Bool)}, Disjoint X Y →
      (π (X ∪ Y) : ℝ) = (π X : ℝ) + (π Y : ℝ) := fun {X Y} hXY ↦
    (isClosed_eq (eval_cont (X ∪ Y)) ((eval_cont X).add (eval_cont Y))).mem_of_mapClusterPt
      hπ (Filter.Eventually.of_forall fun F ↦ by
        change (C_fin F).prob (sect F ⁻¹' (X ∪ Y)) =
          (C_fin F).prob (sect F ⁻¹' X) + (C_fin F).prob (sect F ⁻¹' Y)
        rw [Set.preimage_union]; exact (C_fin F).prob_union_disjoint (hXY.preimage (sect F)))
  refine ⟨⟨canonicalBDModel V, fun X ↦ (π X : ℝ), fun X ↦ (π X).2, h_empty, h_univ,
    fun hXY ↦ h_add hXY⟩, rfl, fun φ c hc ↦ ?_⟩
  refine (isClosed_eq (eval_cont ((canonicalBDModel V).extPos φ))
    continuous_const).mem_of_mapClusterPt hπ ?_
  filter_upwards [Filter.eventually_ge_atTop φ.vars] with F hF
  change (C_fin F).prob (sect F ⁻¹' (canonicalBDModel V).extPos φ) = c
  rw [← preimage_restrictFin_extPos p₀ (φ.coe_vars ▸ Finset.coe_subset.mpr hF)]
  have hpre2 : sect F ⁻¹' (restrictFin F ⁻¹' (finCanonicalBDModel F p₀).extPos φ) =
      (finCanonicalBDModel F p₀).extPos φ := by ext x; simp [hsect_left F x]
  rw [hpre2, ← hmod F]; exact hc F hF

/-- Every Belnap–Dunn model with a $\pm$-probability admits a classical probability model on
`V → Bool × Bool` assigning identical probabilities to all positive and negative formula extensions.
-/
theorem exists_classicalBDProbModel_of_pmProb {V : Type u} {W : Type w} [Nonempty W]
    (M : BDPMProbModel V W) :
    ∃ C : ClassicalBDProbModel V (V → Bool × Bool),
      ∀ φ : BDForm V,
        C.prob (C.extPos φ) = M.mu (M.extPos φ) ∧
        C.prob (C.extNeg φ) = M.mu (M.extNeg φ) := by
  classical
  by_cases hV : Nonempty V
  · rcases hV with ⟨p₀⟩
    choose C_fin hmod hspec using fun F : Finset V ↦
      exists_fin_classicalBDProbModel_of_pmProb M F p₀
    obtain ⟨C, _, hglue⟩ := glue_classicalBDProbModels p₀ C_fin hmod
    refine ⟨C, fun φ ↦ ?_⟩
    have hp := hglue φ (M.mu (M.extPos φ)) fun F hF ↦
      (hspec F φ (φ.coe_vars ▸ Finset.coe_subset.mpr hF)).1
    have hpn := hglue φ.neg (M.mu (M.extPos φ.neg)) fun F hF ↦
      (hspec F φ.neg (φ.neg.coe_vars ▸ Finset.coe_subset.mpr hF)).1
    exact ⟨hp, hpn.trans (M.neg φ).symm⟩
  · have hEmpty : IsEmpty V := not_nonempty_iff.mp hV
    refine ⟨ClassicalBDProbModel.ofFinWeight (canonicalBDModel V) (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) (by simp), fun φ ↦ ?_⟩
    rcases φ.varSet_nonempty with ⟨p, _⟩; exact hEmpty.elim p

/-- Every Belnap–Dunn model with a four-valued probability admits a classical probability model on
`V → Bool × Bool` assigning identical probabilities to all four Belnapian formula extensions. -/
theorem exists_classicalBDProbModel_of_fourProb {V : Type u} {W : Type w} [Nonempty W]
    (M : BDFourProbModel V W) :
    ∃ C : ClassicalBDProbModel V (V → Bool × Bool),
      ∀ φ : BDForm V,
        C.prob (C.extPureBel φ) = M.mu4 (M.extPureBel φ) ∧
        C.prob (C.extPureDisbel φ) = M.mu4 (M.extPureDisbel φ) ∧
        C.prob (C.extConfl φ) = M.mu4 (M.extConfl φ) ∧
        C.prob (C.extUncert φ) = M.mu4 (M.extUncert φ) := by
  classical
  by_cases hV : Nonempty V
  · rcases hV with ⟨p₀⟩
    choose C_fin hmod hspec using fun F : Finset V ↦
      exists_fin_classicalBDProbModel_of_fourProb M F p₀
    obtain ⟨C, _, hglue⟩ := glue_classicalBDProbModels p₀ C_fin hmod
    refine ⟨C, fun φ ↦ ?_⟩
    have hglue_pos : ∀ ψ : BDForm V, ψ.vars = φ.vars → C.prob (C.extPos ψ) = M.posMass ψ :=
      fun ψ hvars ↦ hglue ψ (M.posMass ψ) fun F hF ↦ by
        have hψF : ψ.varSet ⊆ (F : Set V) := ψ.coe_vars ▸ Finset.coe_subset.mpr hF
        have hs := hspec F ψ hψF
        rw [(C_fin F).prob_extPos_eq ψ, hs.1, hs.2.2.1, M.posMass_def]
    have hpos : C.prob (C.extPos φ) = M.posMass φ := hglue_pos φ rfl
    have hneg : C.prob (C.extNeg φ) = M.mu4 (M.extPureDisbel φ) + M.mu4 (M.extConfl φ) :=
      (hglue_pos φ.neg rfl).trans (M.posMass_neg φ)
    have hcn : C.prob (C.extPos (φ.conj φ.neg)) = M.mu4 (M.extConfl φ) :=
      (hglue_pos (φ.conj φ.neg) (by simp)).trans (M.posMass_conj_neg φ)
    have hdn : C.prob (C.extPos (φ.disj φ.neg)) = 1 - M.mu4 (M.extUncert φ) :=
      (hglue_pos (φ.disj φ.neg) (by simp)).trans (M.posMass_disj_neg φ)
    have hCpos := C.prob_extPos_eq φ; have hCneg := C.prob_extNeg_eq φ
    have hCcn : C.prob (C.extPos (φ.conj φ.neg)) = C.prob (C.extConfl φ) := by
      rw [C.extPos_conj_neg]
    have hCdn := C.prob_extPos_disj_neg_eq φ
    rw [M.posMass_def] at hpos
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hEmpty : IsEmpty V := not_nonempty_iff.mp hV
    refine ⟨ClassicalBDProbModel.ofFinWeight (canonicalBDModel V) (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) (by simp), fun φ ↦ ?_⟩
    rcases φ.varSet_nonempty with ⟨p, _⟩; exact hEmpty.elim p

/-- Uniform 4-state classical benchmark model over `BelnapFour` giving weight $1/4$ to each of the
four Belnapian truth values $\mathbf{T}, \mathbf{F}, \mathbf{B}, \mathbf{N}$ for every variable. -/
noncomputable def uniformFourClassicalModel (V : Type u) : ClassicalBDProbModel V BelnapFour :=
  ClassicalBDProbModel.ofFinWeight
    { valPos := fun _ ↦ {.t, .b}, valNeg := fun _ ↦ {.f, .b} }
    (fun _ ↦ (1 : ℝ) / 4) (fun _ ↦ by norm_num)
    (by have hu : (Finset.univ : Finset BelnapFour) = {.f, .n, .b, .t} := by ext x; cases x <;> simp
        rw [hu]; simp)

/-- In `uniformFourClassicalModel`, every variable $p$ has strictly positive probability $1/4$ on
all four Belnapian extensions (`extPureBel`, `extPureDisbel`, `extConfl`, `extUncert`). -/
theorem uniformFourClassicalModel_var_probs {V : Type u} (p : V) :
    (uniformFourClassicalModel V).prob ((uniformFourClassicalModel V).extPureBel (.var p)) = 1 / 4 ∧
    (uniformFourClassicalModel V).prob ((uniformFourClassicalModel V).extPureDisbel (.var p)) =
      1 / 4 ∧
    (uniformFourClassicalModel V).prob ((uniformFourClassicalModel V).extConfl (.var p)) = 1 / 4 ∧
    (uniformFourClassicalModel V).prob ((uniformFourClassicalModel V).extUncert (.var p)) =
      1 / 4 := by
  have hu : (Finset.univ : Finset BelnapFour) = {.f, .n, .b, .t} := by ext x; cases x <;> simp
  have eval4 (X : Set BelnapFour) : (uniformFourClassicalModel V).prob X =
      ∑ x ∈ ({.f, .n, .b, .t} : Finset BelnapFour),
        @ite ℝ (x ∈ X) (Classical.propDecidable _) (1 / 4) 0 := by
    rw [uniformFourClassicalModel, ClassicalBDProbModel.ofFinWeight_prob_def]; rw [hu]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [eval4]; simp [uniformFourClassicalModel, BDModel.extPureBel_def, BDModel.extPureDisbel_def,
      BDModel.extConfl_def, BDModel.extUncert_def])

end Classicalization

end Papers.arxiv_2303_04565
