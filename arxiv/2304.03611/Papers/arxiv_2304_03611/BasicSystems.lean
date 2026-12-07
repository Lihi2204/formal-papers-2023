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
public import PaperLib.Dynamics.ReactionNetwork.MstWitnesses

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
# Running Example 1 and Meshkat–Shiu–Torres Example 3.1.1

Formalization of Running Example 1 (Section 2.1–2.2) and Example 3.1.1 (Section 3.1) of
Eduardo R. Mendoza, Dylan Antonio SJ. Talabis, Editha C. Jose, and Lauro L. Fontanil,
*Absolute Concentration Robustness in Rank-One Kinetic Systems* (`arXiv:2304.03611v1`):

1. **Running Example 1 (`runningExample1`, `runningExample1Kinetics`)**:
   Three-species (`X₁, X₂, X₃`), seven-complex, four-reaction network with `m = 3`, `n = 7`,
   `n_r = 3`, `r = 4`, `l = 3`, `rank = 1`, `deficiency = 3`, neither weakly reversible,
   `t`-minimal, nor cycle-terminal, endowed with PL-RDK kinetics and verified species formation
   rate vector field `f(x) = N K(x)`.
2. **Example 3.1.1 (`example312Network`, `example312_properties`)**:
   Two-species rank-one network `{B → A, 2A + B → A + 2B}`, verifying projected arrow diagrams
   `(→, ←)` in `A` and `(↔)` in `B`, reactant agreement outside `A`, and stable ACR in `A`
   for every mass-action kinetics.
-/

public section

open Finset Function Dynamics

namespace Papers.arxiv_2304_03611

/-! ### 1. Running Example 1 (Section 2.1–2.2) -/

section RunningExample1

/-- Helper stoichiometric vector in `Fin 3 → ℕ` for Running Example 1. -/
@[expose] def ex1Vec (a b c : ℕ) : Fin 3 → ℕ
  | 0 => a
  | 1 => b
  | 2 => c

/-- Complex `C₁ = X₁ + X₂ + X₃` in Running Example 1. -/
@[expose] def ex1C1 : Fin 3 → ℕ := ex1Vec 1 1 1
/-- Complex `C₂ = X₃` in Running Example 1. -/
@[expose] def ex1C2 : Fin 3 → ℕ := ex1Vec 0 0 1
/-- Complex `C₃ = 2X₁` in Running Example 1. -/
@[expose] def ex1C3 : Fin 3 → ℕ := ex1Vec 2 0 0
/-- Complex `C₄ = 3X₁ + X₂` in Running Example 1. -/
@[expose] def ex1C4 : Fin 3 → ℕ := ex1Vec 3 1 0
/-- Complex `C₅ = 4X₁ + 2X₂` in Running Example 1. -/
@[expose] def ex1C5 : Fin 3 → ℕ := ex1Vec 4 2 0
/-- Complex `C₆ = 4X₁ + X₂` in Running Example 1. -/
@[expose] def ex1C6 : Fin 3 → ℕ := ex1Vec 4 1 0
/-- Complex `C₇ = 3X₁` in Running Example 1. -/
@[expose] def ex1C7 : Fin 3 → ℕ := ex1Vec 3 0 0

/-- Reaction `R₁ : X₁ + X₂ + X₃ → X₃` in Running Example 1. -/
@[expose] def ex1R1 : (Fin 3 → ℕ) × (Fin 3 → ℕ) := (ex1C1, ex1C2)
/-- Reaction `R₂ : 3X₁ + X₂ → 2X₁` in Running Example 1. -/
@[expose] def ex1R2 : (Fin 3 → ℕ) × (Fin 3 → ℕ) := (ex1C4, ex1C3)
/-- Reaction `R₃ : 3X₁ + X₂ → 4X₁ + 2X₂` in Running Example 1. -/
@[expose] def ex1R3 : (Fin 3 → ℕ) × (Fin 3 → ℕ) := (ex1C4, ex1C5)
/-- Reaction `R₄ : 3X₁ → 4X₁ + X₂` in Running Example 1. -/
@[expose] def ex1R4 : (Fin 3 → ℕ) × (Fin 3 → ℕ) := (ex1C7, ex1C6)

/-- Chemical reaction network of **Running Example 1** (Section 2.1) over `{X₁, X₂, X₃}`. -/
@[expose] def runningExample1 : ReactionNetwork (Fin 3) where
  complexes := {ex1C1, ex1C2, ex1C3, ex1C4, ex1C5, ex1C6, ex1C7}
  reactions := {ex1R1, ex1R2, ex1R3, ex1R4}
  complexes_nonempty := ⟨ex1C1, by simp⟩
  reactions_subset := by
    rintro r hr; simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [ex1R1, ex1R2, ex1R3, ex1R4]
  loopless := by
    intro y _ hy; simp only [mem_insert, mem_singleton, Prod.ext_iff] at hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      have := congrFun (h1.symm.trans h2) 0 <;>
      simp [ex1R1, ex1R2, ex1R3, ex1R4, ex1C1, ex1C2, ex1C3, ex1C4, ex1C5, ex1C6, ex1C7,
        ex1Vec] at this
  no_isolated := by
    intro y hy; simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨ex1C2, by simp, Or.inl (by simp [ex1R1])⟩
    · exact ⟨ex1C1, by simp, Or.inr (by simp [ex1R1])⟩
    · exact ⟨ex1C4, by simp, Or.inr (by simp [ex1R2])⟩
    · exact ⟨ex1C3, by simp, Or.inl (by simp [ex1R2])⟩
    · exact ⟨ex1C4, by simp, Or.inr (by simp [ex1R3])⟩
    · exact ⟨ex1C7, by simp, Or.inr (by simp [ex1R4])⟩
    · exact ⟨ex1C6, by simp, Or.inl (by simp [ex1R4])⟩

private lemma ex1Vec_ne {a b c a' b' c' : ℕ} (h : a ≠ a' ∨ b ≠ b' ∨ c ≠ c') :
    ex1Vec a b c ≠ ex1Vec a' b' c' := fun heq ↦ by
  rcases h with h | h | h
  · exact h (congrFun heq 0)
  · exact h (congrFun heq 1)
  · exact h (congrFun heq 2)

/-- Structural invariants of `runningExample1`: `m = 3`, `n = 7`, `n_r = 3`, `r = 4`,
`rank = 1`, `l = 3`, `deficiency = 3`, and failure of weak reversibility, `t`-minimality, and
cycle-terminality. -/
theorem runningExample1_structural_properties :
    runningExample1.numSpecies = 3 ∧
    runningExample1.numComplexes = 7 ∧
    runningExample1.numReactantComplexes = 3 ∧
    runningExample1.numReactions = 4 ∧
    runningExample1.rank = 1 ∧
    runningExample1.numLinkageClasses = 3 ∧
    runningExample1.deficiency = 3 ∧
    ¬ runningExample1.IsWeaklyReversible ∧
    ¬ runningExample1.IsTMinimal ∧
    ¬ runningExample1.IsCycleTerminal := by
  have hm : runningExample1.numSpecies = 3 := by simp [runningExample1]
  let cOfIdx : Fin 7 → (Fin 3 → ℕ)
    | 0 => ex1C1 | 1 => ex1C2 | 2 => ex1C3 | 3 => ex1C4 | 4 => ex1C5 | 5 => ex1C6 | 6 => ex1C7
  have hcOfIdx_inj : Function.Injective cOfIdx := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (ex1Vec_ne (by decide) h)
  have hcOfIdx_img : Finset.univ.image cOfIdx = runningExample1.complexes := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, runningExample1,
      mem_insert, mem_singleton, Fin.exists_fin_succ, Fin.isValue]
    simp [cOfIdx, eq_comm]
  have hn : runningExample1.numComplexes = 7 := by
    rw [ReactionNetwork.numComplexes_def, ← hcOfIdx_img,
      Finset.card_image_of_injective _ hcOfIdx_inj, Finset.card_fin]
  have hreact_eq : runningExample1.reactantComplexes = {ex1C1, ex1C4, ex1C7} := by
    ext y
    simp only [ReactionNetwork.mem_reactantComplexes_iff, runningExample1, mem_insert,
      mem_singleton, Prod.ext_iff]
    constructor
    · rintro ⟨y', ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> simp [ex1R1, ex1R2, ex1R3, ex1R4]
    · rintro (rfl | rfl | rfl)
      · exact ⟨ex1C2, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨ex1C3, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨ex1C6, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  let rcOfIdx : Fin 3 → (Fin 3 → ℕ)
    | 0 => ex1C1 | 1 => ex1C4 | 2 => ex1C7
  have hrcOfIdx_inj : Function.Injective rcOfIdx := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (ex1Vec_ne (by decide) h)
  have hrcOfIdx_img : Finset.univ.image rcOfIdx = runningExample1.reactantComplexes := by
    rw [hreact_eq]; ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_insert, mem_singleton,
      Fin.exists_fin_succ, Fin.isValue]
    simp [rcOfIdx, eq_comm]
  have hnr : runningExample1.numReactantComplexes = 3 := by
    rw [ReactionNetwork.numReactantComplexes_def, ← hrcOfIdx_img,
      Finset.card_image_of_injective _ hrcOfIdx_inj, Finset.card_fin]
  let rOfIdx : Fin 4 → (Fin 3 → ℕ) × (Fin 3 → ℕ)
    | 0 => ex1R1 | 1 => ex1R2 | 2 => ex1R3 | 3 => ex1R4
  have hrOfIdx_inj : Function.Injective rOfIdx := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ex1Vec_ne (by decide) (congrArg Prod.fst h))
      | exact False.elim (ex1Vec_ne (by decide) (congrArg Prod.snd h))
  have hrOfIdx_img : Finset.univ.image rOfIdx = runningExample1.reactions := by
    ext r
    simp only [Finset.mem_image, Finset.mem_univ, true_and, runningExample1,
      mem_insert, mem_singleton, Fin.exists_fin_succ, Fin.isValue]
    simp [rOfIdx, eq_comm]
  have hr : runningExample1.numReactions = 4 := by
    rw [ReactionNetwork.numReactions_def, ← hrOfIdx_img,
      Finset.card_image_of_injective _ hrOfIdx_inj, Finset.card_fin]
  let v₀ : Fin 3 → ℝ := fun i ↦ match i with | 0 => 1 | 1 => 1 | 2 => 0
  have hv3 : ReactionNetwork.reactionVector ex1R3 = v₀ := by
    ext i; fin_cases i <;>
      simp [ReactionNetwork.reactionVector_apply, ex1R3, ex1C4, ex1C5, ex1Vec, v₀] <;> norm_num
  have hv1 : ReactionNetwork.reactionVector ex1R1 = (-1 : ℝ) • v₀ := by
    ext i; fin_cases i <;>
      simp [ReactionNetwork.reactionVector_apply, ex1R1, ex1C1, ex1C2, ex1Vec, v₀]
  have hv2 : ReactionNetwork.reactionVector ex1R2 = (-1 : ℝ) • v₀ := by
    ext i; fin_cases i <;>
      simp [ReactionNetwork.reactionVector_apply, ex1R2, ex1C4, ex1C3, ex1Vec, v₀]; norm_num
  have hv4 : ReactionNetwork.reactionVector ex1R4 = v₀ := by
    ext i; fin_cases i <;>
      simp [ReactionNetwork.reactionVector_apply, ex1R4, ex1C7, ex1C6, ex1Vec, v₀]; norm_num
  have hv_mem : v₀ ∈ runningExample1.stoichSubspace := by
    have hmem3 : ex1R3 ∈ runningExample1.reactions := by simp [runningExample1]
    simpa [hv3] using runningExample1.reactionVector_mem_stoichSubspace hmem3
  have hrank : runningExample1.rank = 1 := by
    rw [ReactionNetwork.rank_def]
    let e : ↥runningExample1.stoichSubspace := ⟨v₀, hv_mem⟩
    have he : e ≠ 0 := fun h ↦ by
      have := congrFun (congrArg Subtype.val h) 0
      simp [e, v₀] at this
    refine (finrank_eq_one_iff_of_ne_zero' e he).mpr fun w ↦ ?_
    have hsub : runningExample1.stoichSubspace ≤ Submodule.span ℝ {v₀} := by
      rw [runningExample1.stoichSubspace_def, Submodule.span_le]
      rintro _ ⟨r, hmem, rfl⟩
      simp only [runningExample1, mem_coe, mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact Submodule.mem_span_singleton.mpr ⟨-1, by simpa using hv1.symm⟩
      · exact Submodule.mem_span_singleton.mpr ⟨-1, by simpa using hv2.symm⟩
      · exact Submodule.mem_span_singleton.mpr ⟨1, by simpa using hv3.symm⟩
      · exact Submodule.mem_span_singleton.mpr ⟨1, by simpa using hv4.symm⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hsub w.2)
    exact ⟨c, Subtype.ext hc⟩
  let uOfIdx : Fin 7 → ↥runningExample1.complexes := fun k ↦
    ⟨cOfIdx k, hcOfIdx_img ▸ Finset.mem_image_of_mem cOfIdx (Finset.mem_univ k)⟩
  have huOfIdx_surj : Function.Surjective uOfIdx := fun ⟨y, hy⟩ ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hcOfIdx_img.symm ▸ hy)
    exact ⟨k, rfl⟩
  let wccOfFin7 : Fin 7 → Fin 3
    | 0 | 1 => 0
    | 2 | 3 | 4 => 1
    | 5 | 6 => 2
  let idxOfU : ↥runningExample1.complexes → Fin 7 := fun u ↦ Classical.choose (huOfIdx_surj u)
  have hidxOfU : ∀ k : Fin 7, idxOfU (uOfIdx k) = k := fun k ↦
    hcOfIdx_inj (congrArg Subtype.val (Classical.choose_spec (huOfIdx_surj (uOfIdx k))))
  let wccIdx : ↥runningExample1.complexes → Fin 3 := fun u ↦ wccOfFin7 (idxOfU u)
  have hwcc_uOfIdx : ∀ k : Fin 7, wccIdx (uOfIdx k) = wccOfFin7 k := fun k ↦ by
    dsimp [wccIdx]; rw [hidxOfU]
  have hwcc_adj : ∀ u v : ↥runningExample1.complexes,
      runningExample1.reactionDigraph.Adj u v → wccIdx u = wccIdx v := by
    intro u v hadj
    obtain ⟨i, rfl⟩ := huOfIdx_surj u
    obtain ⟨j, rfl⟩ := huOfIdx_surj v
    rw [hwcc_uOfIdx, hwcc_uOfIdx]
    change (cOfIdx i, cOfIdx j) ∈ runningExample1.reactions at hadj
    simp only [runningExample1, mem_insert, mem_singleton, Prod.ext_iff] at hadj
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
         first | exact ex1Vec_ne (by decide) h1 | exact ex1Vec_ne (by decide) h2)
  have hwcc_reach : ∀ u v : ↥runningExample1.complexes,
      runningExample1.reactionDigraph.toWCC u = runningExample1.reactionDigraph.toWCC v →
      wccIdx u = wccIdx v := by
    intro u v h
    obtain ⟨p⟩ := Digraph.toWCC_eq_iff_reachable.mp h
    clear h
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih =>
      rcases hab with ⟨_, hdir | hdir⟩
      · exact (hwcc_adj a b hdir).trans ih
      · exact (hwcc_adj b a hdir).symm.trans ih
  let fwd : runningExample1.LinkageClass → Fin 3 := fun W ↦
    wccIdx (Classical.choose (runningExample1.reactionDigraph.toWCC_surjective W))
  have hfwd_toWCC : ∀ u : ↥runningExample1.complexes,
      fwd (runningExample1.reactionDigraph.toWCC u) = wccIdx u := fun u ↦
    hwcc_reach _ u (Classical.choose_spec (runningExample1.reactionDigraph.toWCC_surjective _))
  have hbij : Function.Bijective fwd := by
    refine ⟨?_, ?_⟩
    · intro W₁ W₂ heq
      obtain ⟨a, rfl⟩ := runningExample1.reactionDigraph.toWCC_surjective W₁
      obtain ⟨b, rfl⟩ := runningExample1.reactionDigraph.toWCC_surjective W₂
      obtain ⟨i, rfl⟩ := huOfIdx_surj a
      obtain ⟨j, rfl⟩ := huOfIdx_surj b
      rw [hfwd_toWCC, hfwd_toWCC, hwcc_uOfIdx, hwcc_uOfIdx] at heq
      have h01 : runningExample1.reactionDigraph.toWCC (uOfIdx 0) =
          runningExample1.reactionDigraph.toWCC (uOfIdx 1) :=
        Digraph.toWCC_eq_of_adj (by simp [runningExample1, ex1R1, uOfIdx, cOfIdx])
      have h32 : runningExample1.reactionDigraph.toWCC (uOfIdx 3) =
          runningExample1.reactionDigraph.toWCC (uOfIdx 2) :=
        Digraph.toWCC_eq_of_adj (by simp [runningExample1, ex1R2, uOfIdx, cOfIdx])
      have h34 : runningExample1.reactionDigraph.toWCC (uOfIdx 3) =
          runningExample1.reactionDigraph.toWCC (uOfIdx 4) :=
        Digraph.toWCC_eq_of_adj (by simp [runningExample1, ex1R3, uOfIdx, cOfIdx])
      have h65 : runningExample1.reactionDigraph.toWCC (uOfIdx 6) =
          runningExample1.reactionDigraph.toWCC (uOfIdx 5) :=
        Digraph.toWCC_eq_of_adj (by simp [runningExample1, ex1R4, uOfIdx, cOfIdx])
      fin_cases i <;> fin_cases j <;> simp only [wccOfFin7] at heq <;> try contradiction
      all_goals first
        | rfl
        | exact h01
        | exact h01.symm
        | exact h32
        | exact h32.symm
        | exact h34
        | exact h34.symm
        | exact h32.symm.trans h34
        | exact h34.symm.trans h32
        | exact h65
        | exact h65.symm
    · intro k
      fin_cases k
      · refine ⟨runningExample1.reactionDigraph.toWCC (uOfIdx 0), ?_⟩
        simp [hfwd_toWCC, hwcc_uOfIdx, wccOfFin7]
      · refine ⟨runningExample1.reactionDigraph.toWCC (uOfIdx 3), ?_⟩
        simp [hfwd_toWCC, hwcc_uOfIdx, wccOfFin7]
      · refine ⟨runningExample1.reactionDigraph.toWCC (uOfIdx 6), ?_⟩
        simp [hfwd_toWCC, hwcc_uOfIdx, wccOfFin7]
  have hl : runningExample1.numLinkageClasses = 3 := by
    rw [ReactionNetwork.numLinkageClasses_def, Nat.card_eq_of_bijective fwd hbij, Nat.card_fin]
  have hδ : runningExample1.deficiency = 3 := by
    rw [ReactionNetwork.deficiency_def, hn, hl, hrank]
  have hnot_ct : ¬ runningExample1.IsCycleTerminal := by
    rw [ReactionNetwork.isCycleTerminal_iff, hnr, hn]; decide
  have hnot_wr : ¬ runningExample1.IsWeaklyReversible := fun hwr ↦ hnot_ct hwr.isCycleTerminal
  have hsink1 : (runningExample1.reactionDigraph.toSCC (uOfIdx 1)).IsSink := by
    rw [Digraph.SCC.isSink_iff_forall_adj]
    intro u hu v hadj
    obtain ⟨i, rfl⟩ := huOfIdx_surj u
    obtain ⟨j, rfl⟩ := huOfIdx_surj v
    have h1 : i = 1 := by
      obtain ⟨_, p2⟩ := Digraph.toSCC_eq_iff.mp (Digraph.SCC.mem_carrier.mp hu)
      rcases Relation.ReflTransGen.cases_head p2 with heq | ⟨b, hstep, _⟩
      · exact (@hcOfIdx_inj 1 i (congrArg Subtype.val heq)).symm
      · change (ex1C2, b.1) ∈ runningExample1.reactions at hstep
        simp only [runningExample1, mem_insert, mem_singleton, Prod.ext_iff] at hstep
        rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
          exact False.elim (ex1Vec_ne (by decide) h)
    subst h1
    change (ex1C2, (uOfIdx j).1) ∈ runningExample1.reactions at hadj
    simp only [runningExample1, mem_insert, mem_singleton, Prod.ext_iff] at hadj
    rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      exact False.elim (ex1Vec_ne (by decide) h)
  have hsink2 : (runningExample1.reactionDigraph.toSCC (uOfIdx 2)).IsSink := by
    rw [Digraph.SCC.isSink_iff_forall_adj]
    intro u hu v hadj
    obtain ⟨i, rfl⟩ := huOfIdx_surj u
    obtain ⟨j, rfl⟩ := huOfIdx_surj v
    have h2 : i = 2 := by
      obtain ⟨_, p2⟩ := Digraph.toSCC_eq_iff.mp (Digraph.SCC.mem_carrier.mp hu)
      rcases Relation.ReflTransGen.cases_head p2 with heq | ⟨b, hstep, _⟩
      · exact (@hcOfIdx_inj 2 i (congrArg Subtype.val heq)).symm
      · change (ex1C3, b.1) ∈ runningExample1.reactions at hstep
        simp only [runningExample1, mem_insert, mem_singleton, Prod.ext_iff] at hstep
        rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
          exact False.elim (ex1Vec_ne (by decide) h)
    subst h2
    change (ex1C3, (uOfIdx j).1) ∈ runningExample1.reactions at hadj
    simp only [runningExample1, mem_insert, mem_singleton, Prod.ext_iff] at hadj
    rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      exact False.elim (ex1Vec_ne (by decide) h)
  have hsink4 : (runningExample1.reactionDigraph.toSCC (uOfIdx 4)).IsSink := by
    rw [Digraph.SCC.isSink_iff_forall_adj]
    intro u hu v hadj
    obtain ⟨i, rfl⟩ := huOfIdx_surj u
    obtain ⟨j, rfl⟩ := huOfIdx_surj v
    have h4 : i = 4 := by
      obtain ⟨_, p2⟩ := Digraph.toSCC_eq_iff.mp (Digraph.SCC.mem_carrier.mp hu)
      rcases Relation.ReflTransGen.cases_head p2 with heq | ⟨b, hstep, _⟩
      · exact (@hcOfIdx_inj 4 i (congrArg Subtype.val heq)).symm
      · change (ex1C5, b.1) ∈ runningExample1.reactions at hstep
        simp only [runningExample1, mem_insert, mem_singleton, Prod.ext_iff] at hstep
        rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
          exact False.elim (ex1Vec_ne (by decide) h)
    subst h4
    change (ex1C5, (uOfIdx j).1) ∈ runningExample1.reactions at hadj
    simp only [runningExample1, mem_insert, mem_singleton, Prod.ext_iff] at hadj
    rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      exact False.elim (ex1Vec_ne (by decide) h)
  have hsink5 : (runningExample1.reactionDigraph.toSCC (uOfIdx 5)).IsSink := by
    rw [Digraph.SCC.isSink_iff_forall_adj]
    intro u hu v hadj
    obtain ⟨i, rfl⟩ := huOfIdx_surj u
    obtain ⟨j, rfl⟩ := huOfIdx_surj v
    have h5 : i = 5 := by
      obtain ⟨_, p2⟩ := Digraph.toSCC_eq_iff.mp (Digraph.SCC.mem_carrier.mp hu)
      rcases Relation.ReflTransGen.cases_head p2 with heq | ⟨b, hstep, _⟩
      · exact (@hcOfIdx_inj 5 i (congrArg Subtype.val heq)).symm
      · change (ex1C6, b.1) ∈ runningExample1.reactions at hstep
        simp only [runningExample1, mem_insert, mem_singleton, Prod.ext_iff] at hstep
        rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
          exact False.elim (ex1Vec_ne (by decide) h)
    subst h5
    change (ex1C6, (uOfIdx j).1) ∈ runningExample1.reactions at hadj
    simp only [runningExample1, mem_insert, mem_singleton, Prod.ext_iff] at hadj
    rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      exact False.elim (ex1Vec_ne (by decide) h)
  let sOfIdx : Fin 4 → {C : runningExample1.StrongLinkageClass // C.IsSink}
    | 0 => ⟨runningExample1.reactionDigraph.toSCC (uOfIdx 1), hsink1⟩
    | 1 => ⟨runningExample1.reactionDigraph.toSCC (uOfIdx 2), hsink2⟩
    | 2 => ⟨runningExample1.reactionDigraph.toSCC (uOfIdx 4), hsink4⟩
    | 3 => ⟨runningExample1.reactionDigraph.toSCC (uOfIdx 5), hsink5⟩
  have hsOfIdx_inj : Function.Injective sOfIdx := fun a b hab ↦ by
    have hv := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | (exfalso
         simp only [sOfIdx] at hv
         have hreach := (Digraph.toSCC_eq_iff.mp hv).1
         rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨y, hstep, _⟩
         · exact absurd (congrArg Subtype.val heq) (ex1Vec_ne (by decide))
         · change (_, y.1) ∈ runningExample1.reactions at hstep
           simp only [runningExample1, mem_insert, mem_singleton, Prod.ext_iff] at hstep
           rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
             exact ex1Vec_ne (by decide) h)
  have h4_le_t : 4 ≤ runningExample1.numTerminalStrongLinkageClasses := by
    rw [ReactionNetwork.numTerminalStrongLinkageClasses_def]
    have := Nat.card_le_card_of_injective sOfIdx hsOfIdx_inj
    simpa using this
  have hnot_tm : ¬ runningExample1.IsTMinimal := by
    rw [ReactionNetwork.isTMinimal_iff, hl]
    omega
  exact ⟨hm, hn, hnr, hr, hrank, hl, hδ, hnot_wr, hnot_tm, hnot_ct⟩

/-- PL-RDK kinetics on `runningExample1` (Section 2.2) with rate constants `k₁, k₂, k₃, k₄ > 0`
and kinetic order rows `(0, 0, 2)`, `(1, 1, 0)`, `(1, 1, 0)`, `(1, 0, 0)`. -/
@[expose] def runningExample1Kinetics (k₁ k₂ k₃ k₄ : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) :
    PowerLawKinetics runningExample1 where
  rateConst r :=
    if r.1 = ex1R1 then k₁ else if r.1 = ex1R2 then k₂ else if r.1 = ex1R3 then k₃ else k₄
  rateConst_pos r := by split_ifs <;> assumption
  kineticOrder r s :=
    if r.1 = ex1R1 then (if s = 2 then 2 else 0)
    else if r.1 = ex1R2 ∨ r.1 = ex1R3 then (if s = 2 then 0 else 1)
    else (if s = 0 then 1 else 0)

/-- `runningExample1Kinetics` is reactant-determined (PL-RDK) and reproduces the exact species
formation rate ODE of Section 2.2 on `posOrthant (Fin 3)`. -/
theorem runningExample1Kinetics_isRDK_and_speciesRate
    (k₁ k₂ k₃ k₄ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) :
    (runningExample1Kinetics k₁ k₂ k₃ k₄ hk₁ hk₂ hk₃ hk₄).IsReactantDetermined ∧
    ∀ x : Fin 3 → ℝ, (∀ i, 0 < x i) →
      runningExample1.speciesRate (runningExample1Kinetics k₁ k₂ k₃ k₄ hk₁ hk₂ hk₃ hk₄).rate x =
        fun i : Fin 3 ↦ match i with
          | 0 => -k₁ * x 2 ^ 2 - k₂ * x 0 * x 1 + k₃ * x 0 * x 1 + k₄ * x 0
          | 1 => -k₁ * x 2 ^ 2 - k₂ * x 0 * x 1 + k₃ * x 0 * x 1 + k₄ * x 0
          | 2 => 0 := by
  let K := runningExample1Kinetics k₁ k₂ k₃ k₄ hk₁ hk₂ hk₃ hk₄
  have hrdk : K.IsReactantDetermined := by
    rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ hreact
    ext s
    simp only [runningExample1, mem_insert, mem_singleton] at hr₁ hr₂
    rcases hr₁ with rfl | rfl | rfl | rfl <;> rcases hr₂ with rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | (simp [K, runningExample1Kinetics, ex1R1, ex1R2, ex1R3, ex1R4]; done)
      | (exfalso; exact ex1Vec_ne (by decide) hreact)
  refine ⟨hrdk, fun x hx ↦ ?_⟩
  let rOfIdx : Fin 4 → ↥runningExample1.reactions
    | 0 => ⟨ex1R1, by simp [runningExample1]⟩
    | 1 => ⟨ex1R2, by simp [runningExample1]⟩
    | 2 => ⟨ex1R3, by simp [runningExample1]⟩
    | 3 => ⟨ex1R4, by simp [runningExample1]⟩
  have hrOfIdx_inj : Function.Injective rOfIdx := fun j₁ j₂ h ↦ by
    have hval := congrArg Subtype.val h
    fin_cases j₁ <;> fin_cases j₂ <;> first
      | rfl
      | exact False.elim (ex1Vec_ne (by decide) (congrArg Prod.fst hval))
      | exact False.elim (ex1Vec_ne (by decide) (congrArg Prod.snd hval))
  have huniv : (Finset.univ : Finset ↥runningExample1.reactions) = Finset.univ.image rOfIdx := by
    ext ⟨r, hr⟩
    simp only [runningExample1, mem_insert, mem_singleton] at hr
    simp only [Finset.mem_univ, Finset.mem_image, true_and, Subtype.ext_iff, true_iff,
      Fin.exists_fin_succ, Fin.isValue]
    simpa [rOfIdx, eq_comm] using hr
  ext i
  rw [ReactionNetwork.speciesRate_apply, huniv, Finset.sum_image (fun a _ b _ h ↦ hrOfIdx_inj h),
    Fin.sum_univ_four]
  have hrate0 : K.rate x (rOfIdx 0) = k₁ * x 2 ^ 2 := by
    simp only [PowerLawKinetics.rate_apply, Fin.prod_univ_three, K, runningExample1Kinetics,
      rOfIdx, ite_true]
    simp
  have hrate1 : K.rate x (rOfIdx 1) = k₂ * x 0 * x 1 := by
    have hne : ex1R2 ≠ ex1R1 := fun h ↦ ex1Vec_ne (by decide) (congrArg Prod.fst h)
    simp only [PowerLawKinetics.rate_apply, Fin.prod_univ_three, K, runningExample1Kinetics,
      rOfIdx, hne, ite_true, ite_false, true_or, mul_assoc]
    simp
  have hrate2 : K.rate x (rOfIdx 2) = k₃ * x 0 * x 1 := by
    have hne1 : ex1R3 ≠ ex1R1 := fun h ↦ ex1Vec_ne (by decide) (congrArg Prod.fst h)
    have hne2 : ex1R3 ≠ ex1R2 := fun h ↦ ex1Vec_ne (by decide) (congrArg Prod.snd h)
    simp only [PowerLawKinetics.rate_apply, Fin.prod_univ_three, K, runningExample1Kinetics,
      rOfIdx, hne1, hne2, ite_true, ite_false, or_true, mul_assoc]
    simp
  have hrate3 : K.rate x (rOfIdx 3) = k₄ * x 0 := by
    have hne1 : ex1R4 ≠ ex1R1 := fun h ↦ ex1Vec_ne (by decide) (congrArg Prod.fst h)
    have hne2 : ex1R4 ≠ ex1R2 := fun h ↦ ex1Vec_ne (by decide) (congrArg Prod.fst h)
    have hne3 : ex1R4 ≠ ex1R3 := fun h ↦ ex1Vec_ne (by decide) (congrArg Prod.fst h)
    simp only [PowerLawKinetics.rate_apply, Fin.prod_univ_three, K, runningExample1Kinetics,
      rOfIdx, hne1, hne2, hne3, ite_true, ite_false, or_self]
    simp
  rw [hrate0, hrate1, hrate2, hrate3]
  fin_cases i <;>
    simp [ReactionNetwork.reactionVector_apply, rOfIdx, ex1R1, ex1R2, ex1R3, ex1R4,
      ex1C1, ex1C2, ex1C3, ex1C4, ex1C5, ex1C6, ex1C7, ex1Vec] <;> ring

end RunningExample1

/-! ### 2. Example 3.1.1: Rank-One Network `{B → A, 2A + B → A + 2B}` -/

section Example312

/-- Network of **Example 3.1.1** (`{B → A, 2A + B → A + 2B}`, `false = A`, `true = B`). -/
abbrev example312Network : ReactionNetwork Bool := mstExamplePositive

/-- **Example 3.1.1**: `example312Network` has stoichiometric rank `1`, projected one-species
arrow diagrams `(→, ←)` in `A` (`false`) and length-one `(↔)` in `B` (`true`), reactant
complexes agreeing outside `A` (but not outside `B`), and stable ACR in `A` for every
mass-action kinetics. -/
theorem example312_properties :
    example312Network.rank = 1 ∧
    example312Network.projOneSpeciesReactions false = {(0, 1), (2, 1)} ∧
    example312Network.projOneSpeciesReactions true = {(1, 0), (1, 2)} ∧
    (example312Network.arrowDiagramAt false).HasMstPattern ∧
    (∃ hcard : (oneSpeciesReactants (example312Network.projOneSpeciesReactions true)).card = 1,
      example312Network.arrowDiagramAt true ⟨0, by omega⟩ = .both) ∧
    example312Network.ReactantsAgreeOutside false ∧
    ¬ example312Network.ReactantsAgreeOutside true ∧
    ∀ K : MassActionKinetics example312Network,
      example312Network.HasStableACR K.toPowerLawKinetics.rate false := by
  have hprojA : example312Network.projOneSpeciesReactions false = {(0, 1), (2, 1)} := by
    ext p
    simp only [ReactionNetwork.mem_projOneSpeciesReactions_iff, example312Network,
      mstExamplePositive_reactions, mem_insert, mem_singleton]
    constructor
    · rintro ⟨r, rfl | rfl, _, h1, h2⟩
      · exact Or.inl (Prod.ext (by simpa using h1.symm) (by simpa using h2.symm))
      · exact Or.inr (Prod.ext (by simpa using h1.symm) (by simpa using h2.symm))
    · rintro (rfl | rfl)
      · exact ⟨(boolPair 0 1, boolPair 1 0), Or.inl rfl, by simp⟩
      · exact ⟨(boolPair 2 1, boolPair 1 2), Or.inr rfl, by simp⟩
  have hprojB : example312Network.projOneSpeciesReactions true = {(1, 0), (1, 2)} := by
    ext p
    simp only [ReactionNetwork.mem_projOneSpeciesReactions_iff, example312Network,
      mstExamplePositive_reactions, mem_insert, mem_singleton]
    constructor
    · rintro ⟨r, rfl | rfl, _, h1, h2⟩
      · exact Or.inl (Prod.ext (by simpa using h1.symm) (by simpa using h2.symm))
      · exact Or.inr (Prod.ext (by simpa using h1.symm) (by simpa using h2.symm))
    · rintro (rfl | rfl)
      · exact ⟨(boolPair 0 1, boolPair 1 0), Or.inl rfl, by simp⟩
      · exact ⟨(boolPair 2 1, boolPair 1 2), Or.inr rfl, by simp⟩
  have hreactA :
      oneSpeciesReactants (example312Network.projOneSpeciesReactions false) = {0, 2} := by
    rw [hprojA]; ext x; simp only [mem_oneSpeciesReactants_iff, mem_insert, mem_singleton]
    refine ⟨fun ⟨b, h⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases h with h | h
      · exact Or.inl (congrArg Prod.fst h)
      · exact Or.inr (congrArg Prod.fst h)
    · rcases h with rfl | rfl <;> exact ⟨1, by simp⟩
  have hcardA :
      (oneSpeciesReactants (example312Network.projOneSpeciesReactions false)).card = 2 := by
    rw [hreactA]; exact Finset.card_pair (by decide)
  have hpatA : ArrowDiagram.HasMstPattern (example312Network.arrowDiagramAt false) := by
    let j0 : Fin (oneSpeciesReactants (example312Network.projOneSpeciesReactions false)).card :=
      ⟨0, by omega⟩
    let j1 : Fin (oneSpeciesReactants (example312Network.projOneSpeciesReactions false)).card :=
      ⟨1, by omega⟩
    have hlt_j : j0 < j1 := by simp [j0, j1, Fin.lt_def, -Fin.val_fin_lt]
    have hlt :=
      oneSpeciesOrderEmb_strictMono (example312Network.projOneSpeciesReactions false) hlt_j
    have hm0 :
        oneSpeciesOrderEmb (example312Network.projOneSpeciesReactions false) j0 ∈
          ({0, 2} : Finset ℕ) :=
      hreactA ▸ oneSpeciesOrderEmb_mem _ j0
    have hm1 :
        oneSpeciesOrderEmb (example312Network.projOneSpeciesReactions false) j1 ∈
          ({0, 2} : Finset ℕ) :=
      hreactA ▸ oneSpeciesOrderEmb_mem _ j1
    simp only [mem_insert, mem_singleton] at hm0 hm1
    have h0 :
        oneSpeciesOrderEmb (example312Network.projOneSpeciesReactions false) j0 = 0 := by omega
    have h1 :
        oneSpeciesOrderEmb (example312Network.projOneSpeciesReactions false) j1 = 2 := by omega
    have hr0 : example312Network.arrowDiagramAt false j0 = .right := by
      rw [ReactionNetwork.arrowDiagramAt_apply, h0, arrowSignAt_eq_right_iff, hprojA]
      rintro p hp hpa; simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp at hpa ⊢
    have hl1 : example312Network.arrowDiagramAt false j1 = .left := by
      rw [ReactionNetwork.arrowDiagramAt_apply, h1, arrowSignAt_eq_left_iff
        (fun _ hp ↦ example312Network.ne_of_mem_projOneSpeciesReactions hp)
        (by rw [hreactA]; simp), hprojA]
      rintro p hp hpa; simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp at hpa ⊢
    refine ⟨by omega, ⟨j0, Or.inr (Or.inr (Or.inr ⟨by dsimp [j0]; omega, ?_, ?_⟩))⟩⟩
    · intro j hj
      have : j = j0 := Fin.ext (by dsimp [j0] at hj ⊢; omega)
      subst this; exact hr0
    · intro j hj
      have : j = j1 := Fin.ext (by dsimp [j0, j1] at hj ⊢; omega)
      subst this; exact hl1
  have hreactB :
      oneSpeciesReactants (example312Network.projOneSpeciesReactions true) = {1} := by
    rw [hprojB]; ext x; simp only [mem_oneSpeciesReactants_iff, mem_insert, mem_singleton]
    exact ⟨fun ⟨b, h⟩ ↦ by rcases h with h | h <;> exact congrArg Prod.fst h,
      fun h ↦ h ▸ ⟨0, Or.inl rfl⟩⟩
  have hcardB :
      (oneSpeciesReactants (example312Network.projOneSpeciesReactions true)).card = 1 := by
    rw [hreactB]; exact Finset.card_singleton 1
  have hbothB : example312Network.arrowDiagramAt true ⟨0, by omega⟩ = .both := by
    have hm :
        oneSpeciesOrderEmb (example312Network.projOneSpeciesReactions true) ⟨0, by omega⟩ ∈
          ({1} : Finset ℕ) :=
      hreactB ▸ oneSpeciesOrderEmb_mem _ ⟨0, by omega⟩
    have hval :
        oneSpeciesOrderEmb (example312Network.projOneSpeciesReactions true) ⟨0, by omega⟩ = 1 :=
      Finset.mem_singleton.mp hm
    rw [ReactionNetwork.arrowDiagramAt_apply, hval, arrowSignAt_eq_both_iff
      (fun _ hp ↦ example312Network.ne_of_mem_projOneSpeciesReactions hp), hprojB]
    exact ⟨⟨(1, 2), by simp, rfl, by decide⟩, ⟨(1, 0), by simp, rfl, by decide⟩⟩
  have hagreeA : example312Network.ReactantsAgreeOutside false := by
    intro y₁ hy₁ y₂ hy₂ j hj
    have hjt : j = true := by cases j <;> simp_all
    subst hjt
    obtain ⟨_, hr1⟩ := example312Network.mem_reactantComplexes_iff.mp hy₁
    obtain ⟨_, hr2⟩ := example312Network.mem_reactantComplexes_iff.mp hy₂
    simp only [example312Network, mstExamplePositive_reactions, mem_insert, mem_singleton,
      Prod.ext_iff] at hr1 hr2
    rcases hr1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hr2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have hnot_agreeB : ¬ example312Network.ReactantsAgreeOutside true := by
    intro h
    have hy1 : boolPair 0 1 ∈ example312Network.reactantComplexes :=
      example312Network.mem_reactantComplexes_iff.mpr
        ⟨boolPair 1 0, by simp [example312Network, mstExamplePositive_reactions]⟩
    have hy2 : boolPair 2 1 ∈ example312Network.reactantComplexes :=
      example312Network.mem_reactantComplexes_iff.mpr
        ⟨boolPair 1 2, by simp [example312Network, mstExamplePositive_reactions]⟩
    have := h _ hy1 _ hy2 false (by decide)
    simp at this
  obtain ⟨hrank, hstable⟩ := mstExamplePositive_hasStableACR
  exact ⟨hrank, hprojA, hprojB, hpatA, ⟨hcardB, hbothB⟩, hagreeA, hnot_agreeB, hstable⟩

end Example312

end Papers.arxiv_2304_03611
