module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Lichman, Michał Pawlikowski, Szymon
   Smolarek, Jarosław Swaczyna, "Free group of Hamel functions", arXiv:2306.12445,
   https://arxiv.org/abs/2306.12445. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.SetTheory.Ordinal.Basic
public import Papers.arxiv_2306_12445.WordExtension

/-!
# Transfinite Construction and Free Group of Hamel Bijections (Section 3, `main.tex:90-288`)

This module completes Section 3 of Lichman, Pawlikowski, Smolarek, and Swaczyna, *"Free group of
Hamel functions"* (`arXiv:2306.12445`):

* `ContIdx`: Canonical index type `(Cardinal.ord 𝔠).ToType` of order type $\mathfrak{c}$, carrying
  a well-founded linear order with `#ContIdx = 𝔠` and `#(Set.Iio κ) < 𝔠` for every $\kappa$.
* `wordEnum` and `stageEnum`: Enumerations of nontrivial reduced words `A \ B` (`main.tex:99-103`)
  and of $\mathbb{R} \times \mathfrak{c} = \{(x_\kappa, \alpha_\kappa) : \kappa < \mathfrak{c}\}$
  (`main.tex:105-106`).
* `stageBefore` (`{}_\kappa f_\beta`): Transfinite sequence of families of one-to-one partial
  functions satisfying conditions **(I)–(VII)** (`main.tex:119-135`), together with base, successor,
  and limit union equations (`main.tex:159`).
* `hamelGen` (`f_\beta`) and `hamelFreeSubgroup` (`H`): The $\mathfrak{c}$-indexed family of Hamel
  autobijections of $\mathbb{R}$ and the subgroup they generate under composition.
* `exists_continuum_freeGroup_of_hamel_bijections` and `exists_injective_freeGroup_real_hom_hamel`:
  **Theorem 1** (`\label{T: main}`, `main.tex:92-94`).
* `EmbedsInHamelBijections`, `embedsInHamelBijections_freeGroup_of_card_le_continuum`,
  `card_le_two_power_continuum_of_embedsInHamelBijections`, and
  `Question1FreeGroupTwoPowContinuum`: Formalization and sharp cardinal bounds for **Question 1**
  (`main.tex:286-288`).
-/

@[expose] public section

noncomputable section

open Cardinal Function Module Set Submodule

namespace Papers.arxiv_2306_12445

/-! ### Index Ordinal Type of Cardinality $\mathfrak{c}$ (`main.tex:97-106`) -/

/-- Canonical small well-ordered index type of order type $\mathrm{ord}(\mathfrak{c})$ and
cardinality $\mathfrak{c}$ (`main.tex:93, 97-106`). -/
abbrev ContIdx : Type :=
  (Cardinal.ord 𝔠).ToType

theorem card_contIdx : #ContIdx = 𝔠 :=
  Cardinal.mk_ord_toType 𝔠

local instance instNonemptyContIdx : Nonempty ContIdx := by
  rw [← Cardinal.mk_ne_zero_iff, card_contIdx]
  exact (aleph0_pos.trans aleph0_lt_continuum).ne'

theorem card_Iio_contIdx_lt (κ : ContIdx) : #(Iio κ) < 𝔠 := by
  have hlt : #(Iio κ) < #ContIdx :=
    Cardinal.mk_Iio_lt κ (by rw [card_contIdx, Ordinal.type_toType])
  rwa [card_contIdx] at hlt

theorem contIdx_not_isMax (κ : ContIdx) : ¬ IsMax κ := by
  intro hmax
  have huniv : Iic κ = (univ : Set ContIdx) := eq_univ_of_forall fun x => hmax.isTop x
  have hsub : Iic κ = insert κ (Iio κ) := by
    ext x
    simp [le_iff_eq_or_lt]
  have hlt : #(Iic κ) < 𝔠 := by
    rw [hsub]
    exact Cardinal.mk_insert_le.trans_lt
      (Cardinal.add_lt_of_lt aleph0_le_continuum (card_Iio_contIdx_lt κ) (nat_lt_continuum 1))
  have heq : #(Iic κ) = 𝔠 := by
    rw [huniv, Cardinal.mk_univ, card_contIdx]
  exact hlt.ne heq

theorem freeGroup_of_ne_one {ι : Type*} (i : ι) : FreeGroup.of i ≠ (1 : FreeGroup ι) := by
  classical
  intro h
  have hw := congrArg FreeGroup.toWord h
  simp at hw

/-- Enumeration `α ↦ h_α` of all nontrivial elements of `FreeGroup ContIdx` (`A \ B`,
`main.tex:99-103`). -/
def wordEnum : ContIdx ≃ { w : FreeGroup ContIdx // w ≠ 1 } := by
  have hcard : #{ w : FreeGroup ContIdx // w ≠ 1 } = 𝔠 := by
    apply le_antisymm
    · have hle : #{ w : FreeGroup ContIdx // w ≠ 1 } ≤ #(FreeGroup ContIdx) :=
        Cardinal.mk_le_of_injective Subtype.val_injective
      have hfg : #(FreeGroup ContIdx) = 𝔠 := by
        rw [Cardinal.mk_freeGroup ContIdx, card_contIdx, max_eq_left aleph0_le_continuum]
      exact hle.trans_eq hfg
    · let emb : ContIdx → { w : FreeGroup ContIdx // w ≠ 1 } :=
        fun β => ⟨FreeGroup.of β, freeGroup_of_ne_one β⟩
      have hinj : Injective emb := fun a b h =>
        FreeGroup.of_injective (congrArg Subtype.val h)
      simpa [card_contIdx] using Cardinal.mk_le_of_injective hinj
  exact Classical.choice (Cardinal.eq.mp (card_contIdx.trans hcard.symm))

/-- Well-ordered enumeration `κ ↦ (x_κ, α_κ)` of `ℝ × ContIdx` (`main.tex:105-106`). -/
def stageEnum : ContIdx ≃ ℝ × ContIdx := by
  have hcard : #(ℝ × ContIdx) = 𝔠 := by
    rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.lift_uzero, Cardinal.mk_real,
      card_contIdx, Cardinal.mul_eq_self aleph0_le_continuum]
  exact Classical.choice (Cardinal.eq.mp (card_contIdx.trans hcard.symm))

/-- Left-to-right reduced step list associated to `w : FreeGroup ContIdx` (`main.tex:111`),
defined as the reversal of `FreeGroup.toWord w` so that `evalSteps` matches group multiplication
`(g₁ * g₂) x = g₁ (g₂ x)` in `Equiv.Perm ℝ`. -/
def wordSteps (w : FreeGroup ContIdx) : List (ContIdx × Bool) :=
  (@FreeGroup.toWord ContIdx (Classical.decEq ContIdx) w).reverse

theorem wordSteps_ne_nil {w : FreeGroup ContIdx} (hw : w ≠ 1) : wordSteps w ≠ [] := by
  intro hnil
  let _ := Classical.decEq ContIdx
  have htw : FreeGroup.toWord w = [] := List.reverse_eq_nil_iff.mp hnil
  have hone : FreeGroup.toWord (1 : FreeGroup ContIdx) = [] := FreeGroup.toWord_one
  exact hw (FreeGroup.toWord_injective (htw.trans hone.symm))

theorem isReduced_wordSteps (w : FreeGroup ContIdx) : FreeGroup.IsReduced (wordSteps w) :=
  isReduced_reverse.mpr (@isReduced_toWord ContIdx (Classical.decEq ContIdx) w)

theorem evalSteps_ofPerm_wordSteps (e : ContIdx → Equiv.Perm ℝ) (w : FreeGroup ContIdx) :
    (evalSteps (fun β => PartialBij.ofPerm (e β)) (wordSteps w)).graph =
      fnGraph (FreeGroup.lift e w) := by
  rw [wordSteps, evalSteps_ofPerm_reverse]
  let _ := Classical.decEq ContIdx
  rw [FreeGroup.mk_toWord]

/-! ### Transfinite Recursion over `ContIdx` (`main.tex:118-165`) -/

/-- Well-formedness predicate for a history of partial-bijection families below stage $\kappa$. -/
def ValidPrev {κ : ContIdx} (prev : ∀ α : ContIdx, α < κ → ContIdx → PartialBij) : Prop :=
  (∀ (α₁ α₂ : ContIdx) (h₁ : α₁ < κ) (h₂ : α₂ < κ), α₁ ≤ α₂ →
    ∀ β : ContIdx, prev α₁ h₁ β ≤ prev α₂ h₂ β) ∧
  (∀ (α : ContIdx) (hα : α < κ), WordPLIF (prev α hα)) ∧
  (∀ (α : ContIdx) (hα : α < κ),
    #(⋃ β : ContIdx, (prev α hα β).graph) ≤ ℵ₀ + #(Iio α))

theorem prevDirected {κ : ContIdx}
    {prev : ∀ α : ContIdx, α < κ → ContIdx → PartialBij} (hvalid : ValidPrev prev) :
    ∀ i j : Iio κ, ∃ m : Iio κ, ∀ β : ContIdx,
      prev i.1 (mem_Iio.mp i.2) β ≤ prev m.1 (mem_Iio.mp m.2) β ∧
      prev j.1 (mem_Iio.mp j.2) β ≤ prev m.1 (mem_Iio.mp m.2) β :=
  fun i j =>
    let m : Iio κ := ⟨max i.1 j.1, mem_Iio.mpr (max_lt (mem_Iio.mp i.2) (mem_Iio.mp j.2))⟩
    ⟨m, fun β =>
      ⟨hvalid.1 i.1 m.1 (mem_Iio.mp i.2) (mem_Iio.mp m.2) (le_max_left _ _) β,
       hvalid.1 j.1 m.1 (mem_Iio.mp j.2) (mem_Iio.mp m.2) (le_max_right _ _) β⟩⟩

/-- Directed union of a valid history `prev` below stage $\kappa$. -/
def prevSup {κ : ContIdx}
    (prev : ∀ α : ContIdx, α < κ → ContIdx → PartialBij) (hvalid : ValidPrev prev) :
    ContIdx → PartialBij :=
  @dite _ (Nonempty (Iio κ)) (Classical.propDecidable _)
    (fun _ => fun β =>
      PartialBij.directedSup (fun α : Iio κ => prev α.1 (mem_Iio.mp α.2) β)
        (fun i j =>
          let ⟨m, hm⟩ := prevDirected hvalid i j
          ⟨m, (hm β).1, (hm β).2⟩))
    (fun _ => fun _ => PartialBij.empty)

theorem prevSup_graph {κ : ContIdx}
    {prev : ∀ α : ContIdx, α < κ → ContIdx → PartialBij} (hvalid : ValidPrev prev)
    (β : ContIdx) :
    (prevSup prev hvalid β).graph = ⋃ α : Iio κ, (prev α.1 (mem_Iio.mp α.2) β).graph := by
  by_cases hemp : Nonempty (Iio κ)
  · have hdef : prevSup prev hvalid = fun b =>
        PartialBij.directedSup (fun α : Iio κ => prev α.1 (mem_Iio.mp α.2) b)
          (fun i j =>
            let ⟨m, hm⟩ := prevDirected hvalid i j
            ⟨m, (hm b).1, (hm b).2⟩) := by
      dsimp only [prevSup]
      exact dite_eq_left hemp
    have hdef_b := congrFun hdef β
    rw [hdef_b]
    rfl
  · have hdef : prevSup prev hvalid = fun _ => PartialBij.empty := by
      dsimp only [prevSup]
      exact dite_eq_right hemp
    have hdef_b := congrFun hdef β
    rw [hdef_b, PartialBij.empty_graph]
    ext p
    simp only [mem_empty_iff_false, mem_iUnion, false_iff, not_exists]
    intro α _
    exact hemp ⟨α⟩

theorem le_prevSup {κ : ContIdx}
    {prev : ∀ α : ContIdx, α < κ → ContIdx → PartialBij} (hvalid : ValidPrev prev)
    {α : ContIdx} (hα : α < κ) (β : ContIdx) :
    prev α hα β ≤ prevSup prev hvalid β := by
  intro p hp
  rw [prevSup_graph]
  exact mem_iUnion.mpr ⟨⟨α, mem_Iio.mpr hα⟩, hp⟩

theorem prevSup_wordPLIF {κ : ContIdx}
    {prev : ∀ α : ContIdx, α < κ → ContIdx → PartialBij} (hvalid : ValidPrev prev) :
    WordPLIF (prevSup prev hvalid) := by
  by_cases hemp : Nonempty (Iio κ)
  · have hdef : prevSup prev hvalid = fun b =>
        PartialBij.directedSup (fun α : Iio κ => prev α.1 (mem_Iio.mp α.2) b)
          (fun i j =>
            let ⟨m, hm⟩ := prevDirected hvalid i j
            ⟨m, (hm b).1, (hm b).2⟩) := by
      dsimp only [prevSup]
      exact dite_eq_left hemp
    rw [hdef]
    exact @wordPLIF_directedSup ContIdx (Iio κ) hemp (fun α => prev α.1 (mem_Iio.mp α.2))
      (prevDirected hvalid) (fun α => hvalid.2.1 α.1 (mem_Iio.mp α.2))
  · have hdef : prevSup prev hvalid = fun _ => PartialBij.empty := by
      dsimp only [prevSup]
      exact dite_eq_right hemp
    rw [hdef]
    exact wordPLIF_empty

theorem prevSup_card_le {κ : ContIdx}
    {prev : ∀ α : ContIdx, α < κ → ContIdx → PartialBij} (hvalid : ValidPrev prev) :
    #(⋃ β : ContIdx, (prevSup prev hvalid β).graph) ≤ ℵ₀ + #(Iio κ) := by
  have heq : (⋃ β : ContIdx, (prevSup prev hvalid β).graph) =
      ⋃ α : Iio κ, ⋃ β : ContIdx, (prev α.1 (mem_Iio.mp α.2) β).graph := by
    simp_rw [prevSup_graph]
    exact iUnion_comm _
  rw [heq]
  calc
    #(⋃ α : Iio κ, ⋃ β : ContIdx, (prev α.1 (mem_Iio.mp α.2) β).graph)
        ≤ Cardinal.sum
            (fun α : Iio κ => #(⋃ β : ContIdx, (prev α.1 (mem_Iio.mp α.2) β).graph)) :=
      Cardinal.mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum (fun _ : Iio κ => ℵ₀ + #(Iio κ)) :=
      Cardinal.sum_le_sum _ _ fun α =>
        (hvalid.2.2 α.1 (mem_Iio.mp α.2)).trans
          (add_le_add le_rfl
            (Cardinal.mk_le_mk_of_subset fun _ hγ =>
              mem_Iio.mpr ((mem_Iio.mp hγ).trans (mem_Iio.mp α.2))))
    _ = #(Iio κ) * (ℵ₀ + #(Iio κ)) := Cardinal.sum_const' _ _
    _ ≤ (ℵ₀ + #(Iio κ)) * (ℵ₀ + #(Iio κ)) := mul_le_mul' le_add_self le_rfl
    _ = ℵ₀ + #(Iio κ) := Cardinal.mul_eq_self le_self_add

theorem prevSup_card_lt {κ : ContIdx}
    {prev : ∀ α : ContIdx, α < κ → ContIdx → PartialBij} (hvalid : ValidPrev prev) :
    #(⋃ β : ContIdx, (prevSup prev hvalid β).graph) < 𝔠 :=
  (prevSup_card_le hvalid).trans_lt
    (Cardinal.add_lt_of_lt aleph0_le_continuum aleph0_lt_continuum (card_Iio_contIdx_lt κ))

/-- Single-stage step operator passed to `WellFounded.fix'`. -/
def stageStep (κ : ContIdx)
    (prev : ∀ α : ContIdx, α < κ → ContIdx → PartialBij) : ContIdx → PartialBij :=
  @dite _ (ValidPrev prev) (Classical.propDecidable _)
    (fun hvalid =>
      Classical.choose
        (exists_stage_extension_wordPLIF
          (prevSup prev hvalid)
          (prevSup_wordPLIF hvalid)
          (prevSup_card_lt hvalid)
          (wordSteps (wordEnum (stageEnum κ).2).1)
          (wordSteps_ne_nil (wordEnum (stageEnum κ).2).2)
          (isReduced_wordSteps (wordEnum (stageEnum κ).2).1)
          (stageEnum κ).2
          (stageEnum κ).1))
    (fun _ => fun _ => PartialBij.empty)

/-- State `{}_{\kappa+1} f_\beta` produced at the end of stage $\kappa < \mathfrak{c}$ after
performing Steps I, II, and III (`main.tex:159-284`). -/
def stageAfter : ContIdx → ContIdx → PartialBij :=
  WellFounded.fix' (· < ·) stageStep

private theorem stageAfter_eq (κ : ContIdx) :
    stageAfter κ = stageStep κ (fun α _ => stageAfter α) :=
  WellFounded.fix'_eq (· < ·) stageStep κ

private def StageInvariant (κ : ContIdx) : Prop :=
  (∀ α : ContIdx, α ≤ κ → ∀ β : ContIdx, stageAfter α β ≤ stageAfter κ β) ∧
  WordPLIF (stageAfter κ) ∧
  #(⋃ β : ContIdx, (stageAfter κ β).graph) ≤ ℵ₀ + #(Iio κ) ∧
  (0, (stageEnum κ).1) ∈
    span ℚ (evalSteps (stageAfter κ) (wordSteps (wordEnum (stageEnum κ).2).1)).graph ∧
  (stageEnum κ).1 ∈ (stageAfter κ (stageEnum κ).2).dom ∧
  (stageEnum κ).1 ∈ (stageAfter κ (stageEnum κ).2).rng

private theorem stageAfter_invariant (κ : ContIdx) : StageInvariant κ := by
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    have hvalid : ValidPrev (fun α (_ : α < κ) => stageAfter α) :=
      ⟨fun α₁ α₂ _ h₂ h₁₂ => (ih α₂ h₂).1 α₁ h₁₂,
       fun α hα => (ih α hα).2.1,
       fun α hα => (ih α hα).2.2.1⟩
    let F₀ := prevSup (fun α (_ : α < κ) => stageAfter α) hvalid
    have hex := exists_stage_extension_wordPLIF F₀
      (prevSup_wordPLIF hvalid)
      (prevSup_card_lt hvalid)
      (wordSteps (wordEnum (stageEnum κ).2).1)
      (wordSteps_ne_nil (wordEnum (stageEnum κ).2).2)
      (isReduced_wordSteps (wordEnum (stageEnum κ).2).1)
      (stageEnum κ).2
      (stageEnum κ).1
    have hchoose_eq : stageAfter κ = Classical.choose hex := by
      rw [stageAfter_eq κ]
      dsimp only [stageStep]
      exact dite_eq_left hvalid
    rcases Classical.choose_spec hex with ⟨hle₀, hvert, hdom, hrng, hfin, hplif⟩
    rw [← hchoose_eq] at hle₀ hvert hdom hrng hfin hplif
    refine ⟨?_, hplif, ?_, hvert, hdom, hrng⟩
    · intro α hακ β
      rcases eq_or_lt_of_le hακ with rfl | hlt
      · exact le_rfl
      · exact (le_prevSup hvalid hlt β).trans (hle₀ β)
    · have hsub : (⋃ β : ContIdx, (stageAfter κ β).graph) ⊆
          (⋃ β : ContIdx, (F₀ β).graph) ∪
          (⋃ β : ContIdx, (stageAfter κ β).graph \ (F₀ β).graph) := by
        intro q hq
        rw [mem_iUnion] at hq
        rcases hq with ⟨β, hqβ⟩
        by_cases hq₀ : q ∈ (F₀ β).graph
        · exact Or.inl (mem_iUnion.mpr ⟨β, hq₀⟩)
        · exact Or.inr (mem_iUnion.mpr ⟨β, hqβ, hq₀⟩)
      have hfin_le : #(⋃ β : ContIdx, (stageAfter κ β).graph \ (F₀ β).graph) ≤ ℵ₀ + #(Iio κ) :=
        hfin.lt_aleph0.le.trans le_self_add
      calc
        #(⋃ β : ContIdx, (stageAfter κ β).graph)
            ≤ #(⋃ β : ContIdx, (F₀ β).graph) +
              #(⋃ β : ContIdx, (stageAfter κ β).graph \ (F₀ β).graph) :=
          (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_union_le _ _)
        _ ≤ (ℵ₀ + #(Iio κ)) + #(⋃ β : ContIdx, (stageAfter κ β).graph \ (F₀ β).graph) :=
          add_le_add (prevSup_card_le hvalid) le_rfl
        _ = ℵ₀ + #(Iio κ) := Cardinal.add_eq_left le_self_add hfin_le

theorem stageAfter_mono {α κ : ContIdx} (h : α ≤ κ) (β : ContIdx) :
    stageAfter α β ≤ stageAfter κ β :=
  (stageAfter_invariant κ).1 α h β

theorem stageAfter_wordPLIF (κ : ContIdx) : WordPLIF (stageAfter κ) :=
  (stageAfter_invariant κ).2.1

theorem stageAfter_validPrev (κ : ContIdx) :
    ValidPrev (fun α (_ : α < κ) => stageAfter α) :=
  ⟨fun _ _ _ _ h₁₂ => stageAfter_mono h₁₂,
   fun α _ => stageAfter_wordPLIF α,
   fun α _ => (stageAfter_invariant α).2.2.1⟩

/-- State `{}_\kappa f_\beta` at the beginning of stage $\kappa < \mathfrak{c}$ (`main.tex:97,
118-135, 159`), defined as $\bigcup_{\alpha < \kappa} {}_{\alpha+1} f_\beta$ (which equals
$\emptyset$ at $\kappa = 0$, ${}_{\alpha+1} f_\beta$ at successor stages $\kappa = \alpha + 1$,
and $\bigcup_{\alpha < \kappa} {}_\alpha f_\beta$ at limit stages). -/
def stageBefore (κ : ContIdx) : ContIdx → PartialBij :=
  prevSup (fun α (_ : α < κ) => stageAfter α) (stageAfter_validPrev κ)

theorem stageBefore_graph (κ β : ContIdx) :
    (stageBefore κ β).graph = ⋃ α : Iio κ, (stageAfter α.1 β).graph :=
  prevSup_graph (stageAfter_validPrev κ) β

/-- **Condition (I)** of `main.tex:119-121`: Every nonempty reduced word evaluated on
`${}_\kappa f$ belongs to $\mathrm{PLIF}$. -/
theorem stageBefore_wordPLIF (κ : ContIdx) : WordPLIF (stageBefore κ) :=
  prevSup_wordPLIF (stageAfter_validPrev κ)

/-- **Condition (III)** of `main.tex:124-125`:
$\left|\bigcup_{\beta < \mathfrak{c}} {}_\kappa f_\beta\right| \le \omega + |\kappa|$. -/
theorem stageBefore_card_le (κ : ContIdx) :
    #(⋃ β : ContIdx, (stageBefore κ β).graph) ≤ ℵ₀ + #(Iio κ) :=
  prevSup_card_le (stageAfter_validPrev κ)

/-- **Condition (IV)** of `main.tex:127-128`: ${}_\kappa f_\beta \subseteq {}_\gamma f_\beta$
whenever $\kappa < \gamma$ (and more generally $\kappa \le \gamma$). -/
theorem stageBefore_mono {κ γ : ContIdx} (h : κ ≤ γ) (β : ContIdx) :
    stageBefore κ β ≤ stageBefore γ β := by
  intro q hq
  rw [stageBefore_graph] at hq ⊢
  rcases mem_iUnion.mp hq with ⟨⟨α, hακ⟩, hqα⟩
  exact mem_iUnion.mpr ⟨⟨α, mem_Iio.mpr ((mem_Iio.mp hακ).trans_le h)⟩, hqα⟩

/-- At every successor stage `Order.succ κ`, `stageBefore (Order.succ κ)` coincides with
`stageAfter κ` (`main.tex:130-135, 159`). -/
theorem stageBefore_succ (κ : ContIdx) :
    stageBefore (Order.succ κ) = stageAfter κ := by
  funext β
  apply PartialBij.ext
  rw [stageBefore_graph]
  apply Subset.antisymm
  · intro q hq
    rcases mem_iUnion.mp hq with ⟨⟨α, hα⟩, hqα⟩
    have hle : α ≤ κ := (Order.lt_succ_iff_of_not_isMax (contIdx_not_isMax κ)).mp (mem_Iio.mp hα)
    exact stageAfter_mono hle β hqα
  · intro q hq
    have hlt : κ < Order.succ κ := Order.lt_succ_of_not_isMax (contIdx_not_isMax κ)
    exact mem_iUnion.mpr ⟨⟨κ, mem_Iio.mpr hlt⟩, hq⟩

/-- **Condition (V)** of `main.tex:129-130`:
$(0, x_\kappa) \in \mathrm{LIN}_{\mathbb{Q}}({}_{\kappa+1} h_{\alpha_\kappa})$. -/
theorem stageBefore_succ_vertical_mem_span (κ : ContIdx) :
    (0, (stageEnum κ).1) ∈ span ℚ
      (evalSteps (stageBefore (Order.succ κ)) (wordSteps (wordEnum (stageEnum κ).2).1)).graph := by
  rw [stageBefore_succ]
  exact (stageAfter_invariant κ).2.2.2.1

/-- **Condition (VI)** of `main.tex:131-132`:
$x_\kappa \in \mathrm{dom}({}_{\kappa+1} f_{\alpha_\kappa})$. -/
theorem stageBefore_succ_mem_dom (κ : ContIdx) :
    (stageEnum κ).1 ∈ (stageBefore (Order.succ κ) (stageEnum κ).2).dom := by
  rw [stageBefore_succ]
  exact (stageAfter_invariant κ).2.2.2.2.1

/-- **Condition (VII)** of `main.tex:133-134`:
$x_\kappa \in \mathrm{rng}({}_{\kappa+1} f_{\alpha_\kappa})$. -/
theorem stageBefore_succ_mem_rng (κ : ContIdx) :
    (stageEnum κ).1 ∈ (stageBefore (Order.succ κ) (stageEnum κ).2).rng := by
  rw [stageBefore_succ]
  exact (stageAfter_invariant κ).2.2.2.2.2

/-- Base-stage identity (`main.tex:159`): if $\gamma$ has no predecessors ($\gamma = \emptyset$),
then ${}_\gamma f_\beta = \emptyset$. -/
theorem stageBefore_of_isMin {γ : ContIdx} (hmin : IsMin γ) (β : ContIdx) :
    stageBefore γ β = PartialBij.empty := by
  apply PartialBij.ext
  rw [stageBefore_graph, PartialBij.empty_graph]
  ext q
  simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
  rintro ⟨α, hαγ⟩ _
  exact not_lt_of_ge (hmin (mem_Iio.mp hαγ).le) (mem_Iio.mp hαγ)

/-- Limit-stage union identity (`main.tex:159`): if $\gamma$ is a limit ordinal, then
${}_\gamma f_\beta = \bigcup_{\alpha < \gamma} {}_\alpha f_\beta$. -/
theorem stageBefore_of_isSuccLimit {γ : ContIdx} (hlim : Order.IsSuccLimit γ) (β : ContIdx) :
    (stageBefore γ β).graph = ⋃ α : Iio γ, (stageBefore α.1 β).graph := by
  apply Subset.antisymm
  · intro q hq
    rw [stageBefore_graph] at hq
    rcases mem_iUnion.mp hq with ⟨⟨α, hαγ⟩, hqα⟩
    have hsucc_lt : Order.succ α < γ := hlim.succ_lt (mem_Iio.mp hαγ)
    rw [mem_iUnion]
    refine ⟨⟨Order.succ α, mem_Iio.mpr hsucc_lt⟩, ?_⟩
    simpa [stageBefore_succ] using hqα
  · intro q hq
    rcases mem_iUnion.mp hq with ⟨⟨α, hαγ⟩, hqα⟩
    exact stageBefore_mono (mem_Iio.mp hαγ).le β hqα

/-! ### Total Autobijections $f_\beta$ and Proof of Theorem 1 -/

theorem stageAfterDirected :
    ∀ κ₁ κ₂ : ContIdx, ∃ m : ContIdx, ∀ β : ContIdx,
      stageAfter κ₁ β ≤ stageAfter m β ∧ stageAfter κ₂ β ≤ stageAfter m β :=
  fun κ₁ κ₂ =>
    ⟨max κ₁ κ₂, fun β =>
      ⟨stageAfter_mono (le_max_left _ _) β, stageAfter_mono (le_max_right _ _) β⟩⟩

/-- Union $f_\beta = \bigcup_{\kappa < \mathfrak{c}} {}_\kappa f_\beta$ as a one-to-one partial
function (`main.tex:136`). -/
def hamelPartialBij (β : ContIdx) : PartialBij :=
  PartialBij.directedSup (fun κ => stageAfter κ β)
    (fun κ₁ κ₂ =>
      let ⟨m, hm⟩ := stageAfterDirected κ₁ κ₂
      ⟨m, (hm β).1, (hm β).2⟩)

theorem le_hamelPartialBij (κ β : ContIdx) : stageAfter κ β ≤ hamelPartialBij β := fun _ hq =>
  mem_iUnion.mpr ⟨κ, hq⟩

theorem hamelPartialBij_eq_iUnion_stageBefore (β : ContIdx) :
    (hamelPartialBij β).graph = ⋃ κ : ContIdx, (stageBefore κ β).graph := by
  apply Subset.antisymm
  · intro q hq
    rcases mem_iUnion.mp hq with ⟨κ, hqκ⟩
    exact mem_iUnion.mpr ⟨Order.succ κ, by simpa [stageBefore_succ] using hqκ⟩
  · intro q hq
    rcases mem_iUnion.mp hq with ⟨κ, hqκ⟩
    rw [stageBefore_graph] at hqκ
    rcases mem_iUnion.mp hqκ with ⟨⟨α, _⟩, hqα⟩
    exact le_hamelPartialBij α β hqα

theorem hamelPartialBij_wordPLIF : WordPLIF hamelPartialBij :=
  wordPLIF_directedSup stageAfter stageAfterDirected stageAfter_wordPLIF

theorem hamelPartialBij_dom_eq_univ (β : ContIdx) : (hamelPartialBij β).dom = Set.univ := by
  refine eq_univ_of_forall fun x => ?_
  let κ : ContIdx := stageEnum.symm (x, β)
  have hκ : stageEnum κ = (x, β) := stageEnum.apply_symm_apply (x, β)
  have hx : x ∈ (stageAfter κ β).dom := by
    have hdom := (stageAfter_invariant κ).2.2.2.2.1
    rwa [hκ] at hdom
  exact PartialBij.dom_mono (le_hamelPartialBij κ β) hx

theorem hamelPartialBij_rng_eq_univ (β : ContIdx) : (hamelPartialBij β).rng = Set.univ := by
  refine eq_univ_of_forall fun x => ?_
  let κ : ContIdx := stageEnum.symm (x, β)
  have hκ : stageEnum κ = (x, β) := stageEnum.apply_symm_apply (x, β)
  have hx : x ∈ (stageAfter κ β).rng := by
    have hrng := (stageAfter_invariant κ).2.2.2.2.2
    rwa [hκ] at hrng
  exact PartialBij.rng_mono (le_hamelPartialBij κ β) hx

/-- The $\mathfrak{c}$-indexed family $\{f_\beta : \beta < \mathfrak{c}\}$ of autobijections of
$\mathbb{R}$ constructed in Section 3 (`main.tex:136-139`). -/
def hamelGen (β : ContIdx) : Equiv.Perm ℝ :=
  (hamelPartialBij β).toPerm (hamelPartialBij_dom_eq_univ β) (hamelPartialBij_rng_eq_univ β)

@[simp]
theorem ofPerm_hamelGen (β : ContIdx) : PartialBij.ofPerm (hamelGen β) = hamelPartialBij β :=
  PartialBij.ofPerm_toPerm _ _ _

/-- Every nontrivial word $w \in \mathrm{FreeGroup}(\mathfrak{c}) \setminus \{1\}$ evaluates under
`hamelGen` to a Hamel bijection (`main.tex:141`). -/
theorem hamelLift_isHamelFunction {w : FreeGroup ContIdx} (hw : w ≠ 1) :
    IsHamelFunction (FreeGroup.lift hamelGen w) := by
  have hgraph : fnGraph (FreeGroup.lift hamelGen w) =
      (evalSteps hamelPartialBij (wordSteps w)).graph := by
    rw [← evalSteps_ofPerm_wordSteps hamelGen w]
    simp only [ofPerm_hamelGen]
  have hlif : IsLIF (FreeGroup.lift hamelGen w) := by
    rw [isLIF_def, hgraph]
    exact (wordPLIF_iff.mp hamelPartialBij_wordPLIF)
      (wordSteps w) (wordSteps_ne_nil hw) (isReduced_wordSteps w)
  rw [isHamelFunction_iff_vertical_mem_span hlif]
  intro x
  let α : ContIdx := wordEnum.symm ⟨w, hw⟩
  let κ : ContIdx := stageEnum.symm (x, α)
  have hκ : stageEnum κ = (x, α) := stageEnum.apply_symm_apply (x, α)
  have hα : (wordEnum α).1 = w := congrArg Subtype.val (wordEnum.apply_symm_apply ⟨w, hw⟩)
  have hvert := (stageAfter_invariant κ).2.2.2.1
  rw [hκ, hα] at hvert
  rw [hgraph]
  exact span_mono (evalSteps_mono (le_hamelPartialBij κ) (wordSteps w)) hvert

/-- The canonical evaluation homomorphism `FreeGroup.lift hamelGen : FreeGroup ContIdx →* Perm ℝ`
is injective (`main.tex:143-154`, uniqueness of reduced words via $\mathrm{id}_{\mathbb{R}} \notin
\mathrm{LIF}$). -/
theorem hamelLift_injective : Injective (FreeGroup.lift hamelGen) := by
  intro w₁ w₂ hw
  by_contra hne
  have hmul_ne : w₁ * w₂⁻¹ ≠ 1 := fun h => hne (by simpa using congrArg (· * w₂) h)
  have hhf : IsHamelFunction (FreeGroup.lift hamelGen (w₁ * w₂⁻¹)) :=
    hamelLift_isHamelFunction hmul_ne
  have h1 : FreeGroup.lift hamelGen (w₁ * w₂⁻¹) = 1 := by
    rw [map_mul, map_inv, hw, mul_inv_cancel]
  rw [h1] at hhf
  exact not_isHamelFunction_id hhf

/-- Each generator $f_\beta$ (`hamelGen β`) is a Hamel bijection (`main.tex:93`). -/
theorem hamelGen_isHamelFunction (β : ContIdx) : IsHamelFunction (hamelGen β) := by
  have hhf := hamelLift_isHamelFunction (freeGroup_of_ne_one β)
  simpa using hhf

/-- Distinct indices $\alpha \neq \beta < \mathfrak{c}$ yield distinct generators $f_\alpha \neq
f_\beta$, so $|\{f_\beta : \beta < \mathfrak{c}\}| = \mathfrak{c}$ (`main.tex:155`). -/
theorem hamelGen_injective : Injective hamelGen := fun α β h => by
  apply FreeGroup.of_injective
  apply hamelLift_injective
  simpa using h

theorem card_range_hamelGen : #(range hamelGen) = 𝔠 := by
  simpa [Cardinal.lift_id, card_contIdx] using
    Cardinal.mk_range_eq_of_injective hamelGen_injective

/-- Subgroup $H = \langle \{f_\beta : \beta < \mathfrak{c}\} \rangle \le \mathrm{Perm}(\mathbb{R})$
generated by `hamelGen` under composition (`main.tex:157`). -/
def hamelFreeSubgroup : Subgroup (Equiv.Perm ℝ) :=
  (FreeGroup.lift hamelGen).range

theorem hamelFreeSubgroup_eq_closure :
    hamelFreeSubgroup = Subgroup.closure (range hamelGen) :=
  FreeGroup.range_lift_eq_closure

/-- Canonical `FreeGroupBasis` witnessing that `hamelFreeSubgroup` is freely generated by
`hamelGen` (`main.tex:93, 143-157`). -/
def hamelFreeGroupBasis : FreeGroupBasis ContIdx hamelFreeSubgroup :=
  FreeGroupBasis.ofRepr (MonoidHom.ofInjective hamelLift_injective).symm

@[simp]
theorem hamelFreeGroupBasis_coe (β : ContIdx) :
    (hamelFreeGroupBasis β : Equiv.Perm ℝ) = hamelGen β := by
  change ((MonoidHom.ofInjective hamelLift_injective) (FreeGroup.of β) : Equiv.Perm ℝ) = hamelGen β
  rw [MonoidHom.ofInjective_apply, FreeGroup.lift_apply_of]

theorem hamelFreeSubgroup_isFreeGroup : IsFreeGroup hamelFreeSubgroup :=
  hamelFreeGroupBasis.isFreeGroup

theorem hamelFreeSubgroup_isHamelFunction {g : hamelFreeSubgroup} (hg : g ≠ 1) :
    IsHamelFunction (g : Equiv.Perm ℝ) := by
  rcases g with ⟨e, w, rfl⟩
  have hw : w ≠ 1 := by
    rintro rfl
    exact hg (Subtype.ext (map_one (FreeGroup.lift hamelGen)))
  exact hamelLift_isHamelFunction hw

/-- **Theorem 1** (`\label{T: main}`, `main.tex:92-94`):
There exists a family $\{f_\beta : \beta < \mathfrak{c}\}$ of Hamel bijections (of cardinality
$\mathfrak{c}$) that freely generates a subgroup $H \le \mathrm{Perm}(\mathbb{R})$ under
composition such that every non-identity element of $H$ is also a Hamel bijection. -/
theorem exists_continuum_freeGroup_of_hamel_bijections :
    ∃ (f : ContIdx → Equiv.Perm ℝ) (H : Subgroup (Equiv.Perm ℝ)) (b : FreeGroupBasis ContIdx H),
      H = Subgroup.closure (range f) ∧
      IsFreeGroup H ∧
      (∀ β : ContIdx, (b β : Equiv.Perm ℝ) = f β) ∧
      #(range f) = 𝔠 ∧
      (∀ β : ContIdx, IsHamelFunction (f β)) ∧
      (∀ g : H, g ≠ 1 → IsHamelFunction (g : Equiv.Perm ℝ)) :=
  ⟨hamelGen, hamelFreeSubgroup, hamelFreeGroupBasis, hamelFreeSubgroup_eq_closure,
    hamelFreeSubgroup_isFreeGroup, hamelFreeGroupBasis_coe, card_range_hamelGen,
    hamelGen_isHamelFunction, fun _ hg => hamelFreeSubgroup_isHamelFunction hg⟩

/-- Equivalent formulation of **Theorem 1** (`\label{T: main}`, `main.tex:92-94`) directly over
`FreeGroup ℝ`: there exists an injective group homomorphism `FreeGroup ℝ →* Equiv.Perm ℝ` sending
every non-identity element to a Hamel bijection. -/
theorem exists_injective_freeGroup_real_hom_hamel :
    ∃ φ : FreeGroup ℝ →* Equiv.Perm ℝ,
      Injective φ ∧ ∀ w : FreeGroup ℝ, w ≠ 1 → IsHamelFunction (φ w) := by
  have heq : #ℝ = #ContIdx := Cardinal.mk_real.trans card_contIdx.symm
  let e : ℝ ≃ ContIdx := Classical.choice (Cardinal.eq.mp heq)
  let ψ : FreeGroup ℝ ≃* FreeGroup ContIdx := FreeGroup.freeGroupCongr e
  let φ : FreeGroup ℝ →* Equiv.Perm ℝ := (FreeGroup.lift hamelGen).comp ψ.toMonoidHom
  refine ⟨φ, hamelLift_injective.comp ψ.injective, ?_⟩
  intro w hw
  have hψw : ψ w ≠ 1 := fun h => hw (ψ.injective (h.trans (map_one ψ).symm))
  exact hamelLift_isHamelFunction hψw

/-! ### Question 1: Embedding Groups in Hamel Bijections (`main.tex:286-288`) -/

/-- A group `G` embeds into the family of Hamel autobijections of `ℝ` together with the identity
(`main.tex:286-288`, first part of **Question 1**) if there exists an injective group homomorphism
`φ : G →* Equiv.Perm ℝ` such that `φ g` is a Hamel function for every `g ≠ 1`. -/
def EmbedsInHamelBijections (G : Type*) [Group G] : Prop :=
  ∃ φ : G →* Equiv.Perm ℝ, Injective φ ∧ ∀ g : G, g ≠ 1 → IsHamelFunction (φ g)

/-- By Theorem 1, every free group on at most $\mathfrak{c}$ generators embeds
into the family of Hamel autobijections of $\mathbb{R}$ together with $\mathrm{id}_{\mathbb{R}}$. -/
theorem embedsInHamelBijections_freeGroup_of_card_le_continuum {ι : Type} (hι : #ι ≤ 𝔠) :
    EmbedsInHamelBijections (FreeGroup ι) := by
  rw [← card_contIdx] at hι
  rcases (Cardinal.le_def ι ContIdx).mp hι with ⟨j⟩
  let μ : FreeGroup ι →* FreeGroup ContIdx := FreeGroup.map j
  have hμ_inj : Injective μ := FreeGroup.map_injective j.injective
  refine ⟨(FreeGroup.lift hamelGen).comp μ, hamelLift_injective.comp hμ_inj, ?_⟩
  intro w hw
  have hμw : μ w ≠ 1 := fun h => hw (hμ_inj (h.trans (map_one μ).symm))
  exact hamelLift_isHamelFunction hμw

/-- Sharp set-theoretic upper bound for **Question 1** (`main.tex:286-288`): since
$|\mathrm{Perm}(\mathbb{R})| = 2^{\mathfrak{c}}$, any group embedding into the Hamel bijections
with identity has cardinality at most $2^{\mathfrak{c}}$. -/
theorem card_le_two_power_continuum_of_embedsInHamelBijections {G : Type} [Group G]
    (hG : EmbedsInHamelBijections G) : #G ≤ 2 ^ 𝔠 := by
  rcases hG with ⟨φ, hφ_inj, _⟩
  calc
    #G ≤ #(Equiv.Perm ℝ) := Cardinal.mk_le_of_injective hφ_inj
    _ = 2 ^ #ℝ := Cardinal.mk_perm_eq_two_power
    _ = 2 ^ 𝔠 := by rw [Cardinal.mk_real]

/-- **Open Question 1** (`main.tex:286-288`): Does there exist a family of $2^{\mathfrak{c}}$ Hamel
bijections freely generating a subgroup of $\mathrm{Perm}(\mathbb{R})$ whose non-identity elements
are all Hamel bijections? -/
def Question1FreeGroupTwoPowContinuum : Prop :=
  ∃ (ι : Type) (f : ι → Equiv.Perm ℝ) (H : Subgroup (Equiv.Perm ℝ)) (b : FreeGroupBasis ι H),
    #(range f) = 2 ^ 𝔠 ∧
    H = Subgroup.closure (range f) ∧
    (∀ i : ι, (b i : Equiv.Perm ℝ) = f i) ∧
    (∀ g : H, g ≠ 1 → IsHamelFunction (g : Equiv.Perm ℝ))

/-- Equivalence of the subgroup/free-basis formulation of **Question 1** (`main.tex:286-288`) with
`EmbedsInHamelBijections (FreeGroup (Set ℝ))`. -/
theorem question1FreeGroupTwoPowContinuum_iff :
    Question1FreeGroupTwoPowContinuum ↔ EmbedsInHamelBijections (FreeGroup (Set ℝ)) := by
  have hset_card : #(Set ℝ) = 2 ^ 𝔠 := by rw [Cardinal.mk_set, Cardinal.mk_real]
  constructor
  · rintro ⟨ι, f, H, b, hcard_rng, _, hb_coe, hH_hf⟩
    have hsub_inj : Injective (Subtype.val : H → Equiv.Perm ℝ) := Subtype.val_injective
    have hf_eq : f = Subtype.val ∘ b := funext fun i => (hb_coe i).symm
    have hf_inj : Injective f := by
      rw [hf_eq]
      exact hsub_inj.comp b.injective
    have hι_card : #ι = #(Set ℝ) := by
      have hrng_eq : #(range f) = #ι := by
        simpa [Cardinal.lift_id] using Cardinal.mk_range_eq_of_injective hf_inj
      rw [← hrng_eq, hcard_rng, hset_card]
    let e : Set ℝ ≃ ι := Classical.choice (Cardinal.eq.mp hι_card.symm)
    let ψ : FreeGroup (Set ℝ) ≃* H := (FreeGroup.freeGroupCongr e).trans b.repr.symm
    let φ : FreeGroup (Set ℝ) →* Equiv.Perm ℝ := H.subtype.comp ψ.toMonoidHom
    refine ⟨φ, hsub_inj.comp ψ.injective, ?_⟩
    intro w hw
    have hψw : ψ w ≠ 1 := fun h => hw (ψ.injective (h.trans (map_one ψ).symm))
    exact hH_hf (ψ w) hψw
  · rintro ⟨φ, hφ_inj, hφ_hf⟩
    let f : Set ℝ → Equiv.Perm ℝ := fun s => φ (FreeGroup.of s)
    have hφ_eq : φ = FreeGroup.lift f := by
      apply FreeGroup.ext_hom
      intro s
      simp [f]
    rw [hφ_eq] at hφ_inj hφ_hf
    let H : Subgroup (Equiv.Perm ℝ) := (FreeGroup.lift f).range
    let b : FreeGroupBasis (Set ℝ) H := FreeGroupBasis.ofRepr (MonoidHom.ofInjective hφ_inj).symm
    have hf_inj : Injective f := fun s₁ s₂ hs =>
      FreeGroup.of_injective (hφ_inj (by simpa [f] using hs))
    refine ⟨Set ℝ, f, H, b, ?_, FreeGroup.range_lift_eq_closure, ?_, ?_⟩
    · have hrng_eq : #(range f) = #(Set ℝ) := by
        simpa [Cardinal.lift_id] using Cardinal.mk_range_eq_of_injective hf_inj
      rw [hrng_eq, hset_card]
    · intro s
      change ((MonoidHom.ofInjective hφ_inj) (FreeGroup.of s) : Equiv.Perm ℝ) = f s
      rw [MonoidHom.ofInjective_apply, FreeGroup.lift_apply_of]
    · rintro ⟨e, w, rfl⟩ hg
      have hw : w ≠ 1 := by
        rintro rfl
        exact hg (Subtype.ext (map_one (FreeGroup.lift f)))
      exact hφ_hf w hw

end Papers.arxiv_2306_12445
