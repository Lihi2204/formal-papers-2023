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

public import PaperLib.Dynamics.ReactionNetwork.MstWitnesses
public import PaperLib.Dynamics.ReactionNetwork.OneSpecies

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import PaperLib.Dynamics.ReactionNetwork.RankOneACR
import Papers.arxiv_2304_03611.BasicSystems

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
# Extension Problem for the Rank-One ACR Criterion to Power-Law Systems

Formalization of Section 3.2–3.3 of Eduardo R. Mendoza, Dylan Antonio SJ. Talabis, Editha C. Jose,
and Lauro L. Fontanil, *Absolute Concentration Robustness in Rank-One Kinetic Systems*
(`arXiv:2304.03611v1`):

1. **Example 3.2.1 (`example321Network`, `example321Kinetics`)**:
   Two-species (`A, B`), four-reaction rank-one PL-RDK network
   `{B → A, 2A + B → 3A, 3A + B → 2A + 2B, 4A + B → 3A + 2B}` whose projected network in `A`
   has arrow diagram `(→, →, ←, ←)` (`HasMstPattern`) and whose kinetic order rows are pairwise
   SF-pairs in `A`:
   - For `(p₁, p₂, p₃, p₄) = (0, 3, 1, 2)` and `(r₁, r₂, r₃, r₄) = (4, 1, 2, 3)`, the steady-state
     polynomial `4 + A³ - 2A - 3A²` has two positive roots `A = 1` and `A = 1 + √5`, refuting ACR
     in `A` and `B` (`example321_counterexample`).
   - When `p₁ < p₂ < p₃ < p₄`, Descartes-sign monotonicity yields a unique positive root and ACR in
     `A` (`example321_acr_of_strictMono_exponents`).
2. **Section 3.3 (`homogeneousPLQuotient`, `IsHomogeneousPLQuotientOf`, `Proposition 3.3.2`)**:
   Every homogeneous power-law quotient `F_{PLK} = F_{MAK} - F_β` of a mass-action system is
   PFF-equivalent to the underlying mass-action kinetics (`ArePffEquivalent`), sharing the exact
   same positive equilibria and linear stability, so the Meshkat–Shiu–Torres stable ACR criterion
   extends intact to homogeneous PL-quotients of rank-one mass-action systems
   (`exists_hasStableACR_iff_of_homogeneousPLQuotient`).
-/

public section

open Finset Function Dynamics

namespace Papers.arxiv_2304_03611

/-! ### 1. Example 3.2.1: Counterexample and Monotone Positive Case for PL-RDK Systems -/

section Example321

/-- Reaction `R₁ : B → A` in Example 3.2.1 (`false = A`, `true = B`). -/
@[expose] def ex321R1 : (Bool → ℕ) × (Bool → ℕ) := (boolPair 0 1, boolPair 1 0)
/-- Reaction `R₂ : 2A + B → 3A` in Example 3.2.1. -/
@[expose] def ex321R2 : (Bool → ℕ) × (Bool → ℕ) := (boolPair 2 1, boolPair 3 0)
/-- Reaction `R₃ : 3A + B → 2A + 2B` in Example 3.2.1. -/
@[expose] def ex321R3 : (Bool → ℕ) × (Bool → ℕ) := (boolPair 3 1, boolPair 2 2)
/-- Reaction `R₄ : 4A + B → 3A + 2B` in Example 3.2.1. -/
@[expose] def ex321R4 : (Bool → ℕ) × (Bool → ℕ) := (boolPair 4 1, boolPair 3 2)

/-- Reaction network of **Example 3.2.1** over `{A, B}` (`false = A`, `true = B`). -/
@[expose] def example321Network : ReactionNetwork Bool where
  complexes := {boolPair 0 1, boolPair 1 0, boolPair 2 1, boolPair 3 0,
    boolPair 3 1, boolPair 2 2, boolPair 4 1, boolPair 3 2}
  reactions := {ex321R1, ex321R2, ex321R3, ex321R4}
  complexes_nonempty := ⟨boolPair 0 1, by simp⟩
  reactions_subset := by
    rintro r hr; simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [ex321R1, ex321R2, ex321R3, ex321R4]
  loopless := by
    intro y _ hy; simp only [mem_insert, mem_singleton, Prod.ext_iff] at hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      have := congrFun (h1.symm.trans h2) false <;>
      simp [ex321R1, ex321R2, ex321R3, ex321R4] at this
  no_isolated := by
    intro y hy; simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨boolPair 1 0, by simp, Or.inl (by simp [ex321R1])⟩
    · exact ⟨boolPair 0 1, by simp, Or.inr (by simp [ex321R1])⟩
    · exact ⟨boolPair 3 0, by simp, Or.inl (by simp [ex321R2])⟩
    · exact ⟨boolPair 2 1, by simp, Or.inr (by simp [ex321R2])⟩
    · exact ⟨boolPair 2 2, by simp, Or.inl (by simp [ex321R3])⟩
    · exact ⟨boolPair 3 1, by simp, Or.inr (by simp [ex321R3])⟩
    · exact ⟨boolPair 3 2, by simp, Or.inl (by simp [ex321R4])⟩
    · exact ⟨boolPair 4 1, by simp, Or.inr (by simp [ex321R4])⟩

/-- `example321Network` has rank `1` spanned by `A - B`, projected one-species reactions
`{(0, 1), (2, 3), (3, 2), (4, 3)}` in `A` (`false`), and arrow diagram `(→, →, ←, ←)` satisfying
`ArrowDiagram.HasMstPattern`. -/
theorem example321_structural_and_mst_pattern :
    example321Network.rank = 1 ∧
    example321Network.projOneSpeciesReactions false = {(0, 1), (2, 3), (3, 2), (4, 3)} ∧
    ArrowDiagram.HasMstPattern (example321Network.arrowDiagramAt false) := by
  let v : Bool → ℝ := fun x ↦ if x then -1 else 1
  have hr1 : ex321R1 ∈ example321Network.reactions := by simp [example321Network]
  have hv1 : ReactionNetwork.reactionVector ex321R1 = v := by
    ext x; cases x <;> simp [ReactionNetwork.reactionVector_apply, ex321R1, v]
  have hv2 : ReactionNetwork.reactionVector ex321R2 = v := by
    ext x; cases x <;> simp [ReactionNetwork.reactionVector_apply, ex321R2, v]; norm_num
  have hv3 : ReactionNetwork.reactionVector ex321R3 = (-1 : ℝ) • v := by
    ext x; cases x <;> simp [ReactionNetwork.reactionVector_apply, ex321R3, v] <;> norm_num
  have hv4 : ReactionNetwork.reactionVector ex321R4 = (-1 : ℝ) • v := by
    ext x; cases x <;> simp [ReactionNetwork.reactionVector_apply, ex321R4, v] <;> norm_num
  have hv_mem : v ∈ example321Network.stoichSubspace := by
    simpa [hv1] using example321Network.reactionVector_mem_stoichSubspace hr1
  have hrank : example321Network.rank = 1 := by
    rw [ReactionNetwork.rank_def]
    let e : ↥example321Network.stoichSubspace := ⟨v, hv_mem⟩
    have he : e ≠ 0 := fun h ↦ by
      have := congrFun (congrArg Subtype.val h) false; simp [e, v] at this
    refine (finrank_eq_one_iff_of_ne_zero' e he).mpr fun w ↦ ?_
    have hsub : example321Network.stoichSubspace ≤ Submodule.span ℝ {v} := by
      rw [example321Network.stoichSubspace_def, Submodule.span_le]
      rintro _ ⟨r, hmem, rfl⟩
      simp only [example321Network, mem_coe, mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact Submodule.mem_span_singleton.mpr ⟨1, by simpa using hv1.symm⟩
      · exact Submodule.mem_span_singleton.mpr ⟨1, by simpa using hv2.symm⟩
      · exact Submodule.mem_span_singleton.mpr ⟨-1, by simpa using hv3.symm⟩
      · exact Submodule.mem_span_singleton.mpr ⟨-1, by simpa using hv4.symm⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hsub w.2)
    exact ⟨c, Subtype.ext hc⟩
  have hproj :
      example321Network.projOneSpeciesReactions false = {(0, 1), (2, 3), (3, 2), (4, 3)} := by
    ext p
    simp only [ReactionNetwork.mem_projOneSpeciesReactions_iff, example321Network,
      mem_insert, mem_singleton]
    constructor
    · rintro ⟨r, rfl | rfl | rfl | rfl, _, h1, h2⟩
      · exact Or.inl (Prod.ext (by simpa [ex321R1] using h1.symm)
          (by simpa [ex321R1] using h2.symm))
      · exact Or.inr (Or.inl (Prod.ext (by simpa [ex321R2] using h1.symm)
          (by simpa [ex321R2] using h2.symm)))
      · exact Or.inr (Or.inr (Or.inl (Prod.ext (by simpa [ex321R3] using h1.symm)
          (by simpa [ex321R3] using h2.symm))))
      · exact Or.inr (Or.inr (Or.inr (Prod.ext (by simpa [ex321R4] using h1.symm)
          (by simpa [ex321R4] using h2.symm))))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨ex321R1, Or.inl rfl, by simp [ex321R1]⟩
      · exact ⟨ex321R2, Or.inr (Or.inl rfl), by simp [ex321R2]⟩
      · exact ⟨ex321R3, Or.inr (Or.inr (Or.inl rfl)), by simp [ex321R3]⟩
      · exact ⟨ex321R4, Or.inr (Or.inr (Or.inr rfl)), by simp [ex321R4]⟩
  have hreact :
      oneSpeciesReactants (example321Network.projOneSpeciesReactions false) = {0, 2, 3, 4} := by
    rw [hproj]; ext x; simp only [mem_oneSpeciesReactants_iff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨b, h | h | h | h⟩
      · exact Or.inl (congrArg Prod.fst h)
      · exact Or.inr (Or.inl (congrArg Prod.fst h))
      · exact Or.inr (Or.inr (Or.inl (congrArg Prod.fst h)))
      · exact Or.inr (Or.inr (Or.inr (congrArg Prod.fst h)))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, Or.inl rfl⟩
      · exact ⟨3, Or.inr (Or.inl rfl)⟩
      · exact ⟨2, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨3, Or.inr (Or.inr (Or.inr rfl))⟩
  have hcard :
      (oneSpeciesReactants (example321Network.projOneSpeciesReactions false)).card = 4 := by
    rw [hreact]
    repeat rw [Finset.card_insert_of_notMem (by decide)]
    simp
  let j0 : Fin (oneSpeciesReactants (example321Network.projOneSpeciesReactions false)).card :=
    ⟨0, by omega⟩
  let j1 : Fin (oneSpeciesReactants (example321Network.projOneSpeciesReactions false)).card :=
    ⟨1, by omega⟩
  let j2 : Fin (oneSpeciesReactants (example321Network.projOneSpeciesReactions false)).card :=
    ⟨2, by omega⟩
  let j3 : Fin (oneSpeciesReactants (example321Network.projOneSpeciesReactions false)).card :=
    ⟨3, by omega⟩
  have h01 : oneSpeciesOrderEmb (example321Network.projOneSpeciesReactions false) j0 <
      oneSpeciesOrderEmb (example321Network.projOneSpeciesReactions false) j1 :=
    oneSpeciesOrderEmb_strictMono _ (show j0 < j1 from Fin.mk_lt_mk.mpr (by decide))
  have h12 : oneSpeciesOrderEmb (example321Network.projOneSpeciesReactions false) j1 <
      oneSpeciesOrderEmb (example321Network.projOneSpeciesReactions false) j2 :=
    oneSpeciesOrderEmb_strictMono _ (show j1 < j2 from Fin.mk_lt_mk.mpr (by decide))
  have h23 : oneSpeciesOrderEmb (example321Network.projOneSpeciesReactions false) j2 <
      oneSpeciesOrderEmb (example321Network.projOneSpeciesReactions false) j3 :=
    oneSpeciesOrderEmb_strictMono _ (show j2 < j3 from Fin.mk_lt_mk.mpr (by decide))
  have hm_mem :
      ∀ j : Fin (oneSpeciesReactants (example321Network.projOneSpeciesReactions false)).card,
      oneSpeciesOrderEmb (example321Network.projOneSpeciesReactions false) j = 0 ∨
      oneSpeciesOrderEmb (example321Network.projOneSpeciesReactions false) j = 2 ∨
      oneSpeciesOrderEmb (example321Network.projOneSpeciesReactions false) j = 3 ∨
      oneSpeciesOrderEmb (example321Network.projOneSpeciesReactions false) j = 4 := fun j ↦ by
    have hm :
        oneSpeciesOrderEmb (example321Network.projOneSpeciesReactions false) j ∈
          ({0, 2, 3, 4} : Finset ℕ) := hreact ▸ oneSpeciesOrderEmb_mem _ j
    simpa only [mem_insert, mem_singleton] using hm
  have he3_le : oneSpeciesOrderEmb (example321Network.projOneSpeciesReactions false) j3 ≤ 4 := by
    rcases hm_mem j3 with h | h | h | h <;> omega
  have he2_le : oneSpeciesOrderEmb (example321Network.projOneSpeciesReactions false) j2 ≤ 3 := by
    omega
  have he1_le : oneSpeciesOrderEmb (example321Network.projOneSpeciesReactions false) j1 ≤ 2 := by
    omega
  have he0 : oneSpeciesOrderEmb (example321Network.projOneSpeciesReactions false) j0 = 0 := by
    rcases hm_mem j0 with h | h | h | h <;> omega
  have he1 : oneSpeciesOrderEmb (example321Network.projOneSpeciesReactions false) j1 = 2 := by
    rcases hm_mem j1 with h | h | h | h <;> omega
  have he2 : oneSpeciesOrderEmb (example321Network.projOneSpeciesReactions false) j2 = 3 := by
    rcases hm_mem j2 with h | h | h | h <;> omega
  have he3 : oneSpeciesOrderEmb (example321Network.projOneSpeciesReactions false) j3 = 4 := by
    rcases hm_mem j3 with h | h | h | h <;> omega
  have hs0 : example321Network.arrowDiagramAt false j0 = .right := by
    rw [ReactionNetwork.arrowDiagramAt_apply, he0, arrowSignAt_eq_right_iff, hproj]
    rintro p hp hpa; simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp at hpa ⊢
  have hs1 : example321Network.arrowDiagramAt false j1 = .right := by
    rw [ReactionNetwork.arrowDiagramAt_apply, he1, arrowSignAt_eq_right_iff, hproj]
    rintro p hp hpa; simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp at hpa ⊢
  have hs2 : example321Network.arrowDiagramAt false j2 = .left := by
    rw [ReactionNetwork.arrowDiagramAt_apply, he2, arrowSignAt_eq_left_iff
      (fun _ hp ↦ example321Network.ne_of_mem_projOneSpeciesReactions hp)
      (by rw [hreact]; simp), hproj]
    rintro p hp hpa; simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp at hpa ⊢
  have hs3 : example321Network.arrowDiagramAt false j3 = .left := by
    rw [ReactionNetwork.arrowDiagramAt_apply, he3, arrowSignAt_eq_left_iff
      (fun _ hp ↦ example321Network.ne_of_mem_projOneSpeciesReactions hp)
      (by rw [hreact]; simp), hproj]
    rintro p hp hpa; simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp at hpa ⊢
  have hpat : ArrowDiagram.HasMstPattern (example321Network.arrowDiagramAt false) := by
    refine ⟨by omega, ⟨j1, Or.inr (Or.inr (Or.inr ⟨by dsimp [j1]; omega, ?_, ?_⟩))⟩⟩
    · intro j hj
      have hjv : j.1 ≤ 1 := by simpa [j1] using hj
      have h01' : j.1 = 0 ∨ j.1 = 1 := by omega
      rcases h01' with h0' | h1'
      · have heq : j = j0 := Fin.ext h0'; subst heq; exact hs0
      · have heq : j = j1 := Fin.ext h1'; subst heq; exact hs1
    · intro j hj
      have hjv : 1 < j.1 := by simpa [j1] using hj
      have h23' : j.1 = 2 ∨ j.1 = 3 := by
        have hlt : j.1 < 4 := by
          have := j.isLt
          omega
        omega
      rcases h23' with h2' | h3'
      · have heq : j = j2 := Fin.ext h2'; subst heq; exact hs2
      · have heq : j = j3 := Fin.ext h3'; subst heq; exact hs3
  exact ⟨hrank, hproj, hpat⟩

/-- Power-law kinetics on `example321Network` with rate constants `(r₁, r₂, r₃, r₄)` and kinetic
order matrix `F = [[p₁, q], [p₂, q], [p₃, q], [p₄, q]]`. -/
@[expose] def example321Kinetics (r₁ r₂ r₃ r₄ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (hr₄ : 0 < r₄)
    (p₁ p₂ p₃ p₄ q : ℝ) : PowerLawKinetics example321Network where
  rateConst r :=
    if r.1 = ex321R1 then r₁ else if r.1 = ex321R2 then r₂ else if r.1 = ex321R3 then r₃ else r₄
  rateConst_pos r := by split_ifs <;> assumption
  kineticOrder r s :=
    if s then q
    else if r.1 = ex321R1 then p₁
    else if r.1 = ex321R2 then p₂ else if r.1 = ex321R3 then p₃ else p₄

/-- `example321Kinetics` is PL-RDK, all reactions form pairwise SF-pairs in `A`, and its species
formation rate factors as `B^q (r₁ A^{p₁} + r₂ A^{p₂} - r₃ A^{p₃} - r₄ A^{p₄}) (A - B)`. -/
theorem example321Kinetics_properties (r₁ r₂ r₃ r₄ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (hr₄ : 0 < r₄)
    (p₁ p₂ p₃ p₄ q : ℝ) :
    let K := example321Kinetics r₁ r₂ r₃ r₄ hr₁ hr₂ hr₃ hr₄ p₁ p₂ p₃ p₄ q
    K.IsReactantDetermined ∧
    (∀ s₁ s₂ : ↥example321Network.reactions, K.IsSFPair false s₁ s₂) ∧
    ∀ x : Bool → ℝ, (∀ b, 0 < x b) →
      example321Network.speciesRate K.rate x false =
        Real.rpow (x true) q *
          (r₁ * Real.rpow (x false) p₁ + r₂ * Real.rpow (x false) p₂ -
            r₃ * Real.rpow (x false) p₃ - r₄ * Real.rpow (x false) p₄) ∧
      example321Network.speciesRate K.rate x true =
        -(example321Network.speciesRate K.rate x false) := by
  intro K
  have hrdk : K.IsReactantDetermined := by
    rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hreact
    ext b
    simp only [example321Network, mem_insert, mem_singleton] at hs₁ hs₂
    rcases hs₁ with rfl | rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | (exfalso; have := congrFun hreact false;
         simp [ex321R1, ex321R2, ex321R3, ex321R4] at this)
  have hsf : ∀ s₁ s₂ : ↥example321Network.reactions, K.IsSFPair false s₁ s₂ := by
    intro s₁ s₂ b hb
    have hbt : b = true := by cases b <;> simp_all
    subst hbt
    simp [K, example321Kinetics]
  let rOfIdx : Fin 4 → ↥example321Network.reactions
    | 0 => ⟨ex321R1, by simp [example321Network]⟩
    | 1 => ⟨ex321R2, by simp [example321Network]⟩
    | 2 => ⟨ex321R3, by simp [example321Network]⟩
    | 3 => ⟨ex321R4, by simp [example321Network]⟩
  have hrOfIdx_inj : Function.Injective rOfIdx := fun j₁ j₂ h ↦ by
    have hval := congrArg Subtype.val h
    fin_cases j₁ <;> fin_cases j₂ <;> first
      | rfl
      | (exfalso; have := congrFun (congrArg Prod.fst hval) false
         simp only [rOfIdx, ex321R1, ex321R2, ex321R3, ex321R4, boolPair_false] at this
         contradiction)
  have huniv : (Finset.univ : Finset ↥example321Network.reactions) = Finset.univ.image rOfIdx := by
    ext ⟨r, hr⟩
    simp only [example321Network, mem_insert, mem_singleton] at hr
    simp only [Finset.mem_univ, Finset.mem_image, true_and, Subtype.ext_iff, true_iff,
      Fin.exists_fin_succ, Fin.isValue]
    simpa [rOfIdx, eq_comm] using hr
  refine ⟨hrdk, hsf, fun x _ ↦ ?_⟩
  have hne12 : ex321R2 ≠ ex321R1 := fun h ↦ by
    have := congrFun (congrArg Prod.fst h) false; simp [ex321R1, ex321R2] at this
  have hne13 : ex321R3 ≠ ex321R1 := fun h ↦ by
    have := congrFun (congrArg Prod.fst h) false; simp [ex321R1, ex321R3] at this
  have hne23 : ex321R3 ≠ ex321R2 := fun h ↦ by
    have := congrFun (congrArg Prod.fst h) false; simp [ex321R2, ex321R3] at this
  have hne14 : ex321R4 ≠ ex321R1 := fun h ↦ by
    have := congrFun (congrArg Prod.fst h) false; simp [ex321R1, ex321R4] at this
  have hne24 : ex321R4 ≠ ex321R2 := fun h ↦ by
    have := congrFun (congrArg Prod.fst h) false; simp [ex321R2, ex321R4] at this
  have hne34 : ex321R4 ≠ ex321R3 := fun h ↦ by
    have := congrFun (congrArg Prod.fst h) false; simp [ex321R3, ex321R4] at this
  have hcoord : ∀ b : Bool,
      example321Network.speciesRate K.rate x b =
        (if b then (-1 : ℝ) else 1) * Real.rpow (x true) q *
          (r₁ * Real.rpow (x false) p₁ + r₂ * Real.rpow (x false) p₂ -
            r₃ * Real.rpow (x false) p₃ - r₄ * Real.rpow (x false) p₄) := by
    intro b
    rw [ReactionNetwork.speciesRate_apply, huniv,
      Finset.sum_image (fun i _ j _ h ↦ hrOfIdx_inj h), Fin.sum_univ_four]
    have hrate0 : K.rate x (rOfIdx 0) = r₁ * Real.rpow (x false) p₁ * Real.rpow (x true) q := by
      simp [PowerLawKinetics.rate_apply, K, example321Kinetics, rOfIdx]; ring
    have hrate1 : K.rate x (rOfIdx 1) = r₂ * Real.rpow (x false) p₂ * Real.rpow (x true) q := by
      simp [PowerLawKinetics.rate_apply, K, example321Kinetics, rOfIdx, hne12]; ring
    have hrate2 : K.rate x (rOfIdx 2) = r₃ * Real.rpow (x false) p₃ * Real.rpow (x true) q := by
      simp [PowerLawKinetics.rate_apply, K, example321Kinetics, rOfIdx, hne13, hne23]; ring
    have hrate3 : K.rate x (rOfIdx 3) = r₄ * Real.rpow (x false) p₄ * Real.rpow (x true) q := by
      simp [PowerLawKinetics.rate_apply, K, example321Kinetics, rOfIdx, hne14, hne24, hne34]; ring
    rw [hrate0, hrate1, hrate2, hrate3]
    cases b <;>
      simp [ReactionNetwork.reactionVector_apply, rOfIdx, ex321R1, ex321R2, ex321R3, ex321R4] <;>
      ring
  refine ⟨by simpa using hcoord false, ?_⟩
  rw [hcoord false, hcoord true]
  simp

/-- **Example 3.2.1 (Counterexample)**: For `(p₁, p₂, p₃, p₄) = (0, 3, 1, 2)` and
`(r₁, r₂, r₃, r₄) = (4, 1, 2, 3)`, the polynomial `4 + A³ - 2A - 3A²` has two positive roots
`A = 1` and `A = 1 + √5`, so `(example321Network, K)` has neither ACR in `A` nor ACR in `B`. -/
theorem example321_counterexample (q : ℝ) :
    let K := example321Kinetics 4 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 3 1 2 q
    ¬ example321Network.HasACR K.rate false ∧ ¬ example321Network.HasACR K.rate true := by
  intro K
  obtain ⟨_, _, hrate⟩ :=
    example321Kinetics_properties 4 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 3 1 2 q
  let x₁ : Bool → ℝ := fun _ ↦ 1
  let x₂ : Bool → ℝ := fun b ↦ if b then 1 else 1 + Real.sqrt 5
  let x₃ : Bool → ℝ := fun b ↦ if b then 2 else 1
  have hsqrt5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hx1_pos : ∀ b, 0 < x₁ b := fun b ↦ by cases b <;> simp [x₁]
  have hx2_pos : ∀ b, 0 < x₂ b := fun b ↦ by cases b <;> simp [x₂]; linarith
  have hx3_pos : ∀ b, 0 < x₃ b := fun b ↦ by cases b <;> simp [x₃]
  have hx1_mem : x₁ ∈ example321Network.posEquilibria K.rate := by
    refine ⟨hx1_pos, ?_⟩
    obtain ⟨hf, ht⟩ := hrate x₁ hx1_pos
    ext b; cases b
    · rw [hf]; simp [x₁]; norm_num
    · rw [ht, hf]; simp [x₁]; norm_num
  have hx2_mem : x₂ ∈ example321Network.posEquilibria K.rate := by
    refine ⟨hx2_pos, ?_⟩
    obtain ⟨hf, ht⟩ := hrate x₂ hx2_pos
    have hpoly : (4 : ℝ) + (1 + Real.sqrt 5) ^ 3 - 2 * (1 + Real.sqrt 5) -
        3 * (1 + Real.sqrt 5) ^ 2 = 0 := by
      calc (4 : ℝ) + (1 + Real.sqrt 5) ^ 3 - 2 * (1 + Real.sqrt 5) - 3 * (1 + Real.sqrt 5) ^ 2
          = Real.sqrt 5 * (Real.sqrt 5 ^ 2 - 5) := by ring
        _ = 0 := by rw [hsq5]; ring
    ext b; cases b
    · rw [hf]; simp [x₂]; linarith
    · rw [ht, hf]; simp [x₂]; linarith
  have hx3_mem : x₃ ∈ example321Network.posEquilibria K.rate := by
    refine ⟨hx3_pos, ?_⟩
    obtain ⟨hf, ht⟩ := hrate x₃ hx3_pos
    ext b; cases b
    · rw [hf]; simp [x₃]; norm_num
    · rw [ht, hf]; simp [x₃]; norm_num
  refine ⟨fun hacr ↦ ?_, fun hacr ↦ ?_⟩
  · have heq := hacr.2 x₁ hx1_mem x₂ hx2_mem
    simp [x₁, x₂] at heq
  · have heq := hacr.2 x₁ hx1_mem x₃ hx3_mem
    simp [x₁, x₃] at heq

/-- **Example 3.2.1 (Descartes monotone case)**: When `p₁ < p₂ < p₃ < p₄`, the steady-state
equation has a unique positive root in `A`, so `(example321Network, K)` has ACR in `A`. -/
theorem example321_acr_of_strictMono_exponents (r₁ r₂ r₃ r₄ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (hr₄ : 0 < r₄)
    {p₁ p₂ p₃ p₄ q : ℝ} (hp12 : p₁ < p₂) (hp23 : p₂ < p₃) (hp34 : p₃ < p₄) :
    example321Network.HasACR
      (example321Kinetics r₁ r₂ r₃ r₄ hr₁ hr₂ hr₃ hr₄ p₁ p₂ p₃ p₄ q).rate false := by
  let K := example321Kinetics r₁ r₂ r₃ r₄ hr₁ hr₂ hr₃ hr₄ p₁ p₂ p₃ p₄ q
  obtain ⟨_, _, hrate⟩ := example321Kinetics_properties r₁ r₂ r₃ r₄ hr₁ hr₂ hr₃ hr₄ p₁ p₂ p₃ p₄ q
  let h : ℝ → ℝ := fun u ↦
    r₁ * Real.rpow u (p₁ - p₂) + r₂ - r₃ * Real.rpow u (p₃ - p₂) - r₄ * Real.rpow u (p₄ - p₂)
  have hanti : StrictAntiOn h (Set.Ioi 0) := by
    intro u hu v hv huv
    have h1 : Real.rpow v (p₁ - p₂) < Real.rpow u (p₁ - p₂) :=
      Real.rpow_lt_rpow_of_neg hu huv (by linarith)
    have h3 : Real.rpow u (p₃ - p₂) < Real.rpow v (p₃ - p₂) :=
      Real.rpow_lt_rpow hu.le huv (by linarith)
    have h4 : Real.rpow u (p₄ - p₂) < Real.rpow v (p₄ - p₂) :=
      Real.rpow_lt_rpow hu.le huv (by linarith)
    simp only [h, Real.rpow_eq_pow] at *
    nlinarith
  have hne : (example321Network.posEquilibria K.rate).Nonempty := by
    let c₁ : ℝ := r₁ / (r₃ + r₄ + 1)
    have hc₁_pos : 0 < c₁ := div_pos hr₁ (by linarith)
    let u₁ : ℝ := min (1 / 2) (Real.rpow c₁ (1 / (p₂ - p₁)))
    have hu₁_pos : 0 < u₁ := lt_min (by norm_num) (Real.rpow_pos_of_pos hc₁_pos _)
    have hu₁_le_one : u₁ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hu₁_pow1 : Real.rpow (Real.rpow c₁ (1 / (p₂ - p₁))) (p₁ - p₂) ≤
        Real.rpow u₁ (p₁ - p₂) := by
      simpa only [Real.rpow_eq_pow] using
        Real.rpow_le_rpow_of_nonpos hu₁_pos (min_le_right _ _) (by linarith [hp12] : p₁ - p₂ ≤ 0)
    have hc₁_inv : Real.rpow (Real.rpow c₁ (1 / (p₂ - p₁))) (p₁ - p₂) =
        (r₃ + r₄ + 1) / r₁ := by
      have hne_p : p₂ - p₁ ≠ 0 := by linarith
      have hmul : (1 / (p₂ - p₁)) * (p₁ - p₂) = -1 := by field_simp [hne_p]; ring
      rw [Real.rpow_eq_pow, Real.rpow_eq_pow, ← Real.rpow_mul hc₁_pos.le, hmul, Real.rpow_neg_one]
      simp [c₁]
    have hu₁_pow3 : Real.rpow u₁ (p₃ - p₂) ≤ 1 := by
      simpa using Real.rpow_le_one hu₁_pos.le hu₁_le_one (by linarith [hp23] : 0 ≤ p₃ - p₂)
    have hu₁_pow4 : Real.rpow u₁ (p₄ - p₂) ≤ 1 := by
      simpa using Real.rpow_le_one hu₁_pos.le hu₁_le_one (by linarith [hp23, hp34] : 0 ≤ p₄ - p₂)
    have hhu₁_pos : 0 < h u₁ := by
      have hr1_ge : r₃ + r₄ + 1 ≤ r₁ * Real.rpow u₁ (p₁ - p₂) := by
        have hle : (r₃ + r₄ + 1) / r₁ ≤ Real.rpow u₁ (p₁ - p₂) := hc₁_inv ▸ hu₁_pow1
        have := mul_le_mul_of_nonneg_left hle hr₁.le
        simpa [mul_div_cancel₀ _ hr₁.ne'] using this
      simp only [h, Real.rpow_eq_pow] at hr1_ge hu₁_pow3 hu₁_pow4 ⊢
      nlinarith [hr₂, hr₃, hr₄]
    let c₂ : ℝ := (r₁ + r₂ + 1) / r₄
    have hc₂_pos : 0 < c₂ := div_pos (by linarith) hr₄
    let u₂ : ℝ := max 1 (Real.rpow c₂ (1 / (p₄ - p₂)))
    have hu₂_ge_one : 1 ≤ u₂ := le_max_left _ _
    have hu₁_le_u₂ : u₁ ≤ u₂ := hu₁_le_one.trans hu₂_ge_one
    have hu₂_pow1 : Real.rpow u₂ (p₁ - p₂) ≤ 1 :=
      (Real.rpow_le_rpow_of_nonpos zero_lt_one hu₂_ge_one
        (by linarith [hp12] : p₁ - p₂ ≤ 0)).trans_eq (Real.one_rpow _)
    have hu₂_pow3 : 0 ≤ Real.rpow u₂ (p₃ - p₂) := Real.rpow_nonneg (by linarith) _
    have hc₂_eq : Real.rpow (Real.rpow c₂ (1 / (p₄ - p₂))) (p₄ - p₂) =
        (r₁ + r₂ + 1) / r₄ := by
      have hne_p : p₄ - p₂ ≠ 0 := by linarith
      have hmul : (1 / (p₄ - p₂)) * (p₄ - p₂) = 1 := by field_simp [hne_p]
      rw [Real.rpow_eq_pow, Real.rpow_eq_pow, ← Real.rpow_mul hc₂_pos.le, hmul, Real.rpow_one]
    have hu₂_pow4 : (r₁ + r₂ + 1) / r₄ ≤ Real.rpow u₂ (p₄ - p₂) := by
      rw [← hc₂_eq]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hc₂_pos.le _) (le_max_right _ _)
        (by linarith [hp23, hp34])
    have hhu₂_neg : h u₂ < 0 := by
      have hr4_ge : r₁ + r₂ + 1 ≤ r₄ * Real.rpow u₂ (p₄ - p₂) := by
        have := mul_le_mul_of_nonneg_left hu₂_pow4 hr₄.le
        simpa [mul_div_cancel₀ _ hr₄.ne'] using this
      simp only [h, Real.rpow_eq_pow] at hr4_ge hu₂_pow1 hu₂_pow3 ⊢
      nlinarith [hr₁, hr₃]
    have hcont : ContinuousOn h (Set.Icc u₁ u₂) := by
      have hne0 : ∀ u ∈ Set.Icc u₁ u₂, u ≠ 0 := fun u hu ↦
        (lt_of_lt_of_le hu₁_pos hu.1).ne'
      have hc1 : ContinuousOn (fun u ↦ Real.rpow u (p₁ - p₂)) (Set.Icc u₁ u₂) :=
        fun u hu ↦
          (Real.continuousAt_rpow_const u (p₁ - p₂) (Or.inl (hne0 u hu))).continuousWithinAt
      have hc3 : ContinuousOn (fun u ↦ Real.rpow u (p₃ - p₂)) (Set.Icc u₁ u₂) :=
        fun u hu ↦
          (Real.continuousAt_rpow_const u (p₃ - p₂) (Or.inl (hne0 u hu))).continuousWithinAt
      have hc4 : ContinuousOn (fun u ↦ Real.rpow u (p₄ - p₂)) (Set.Icc u₁ u₂) :=
        fun u hu ↦
          (Real.continuousAt_rpow_const u (p₄ - p₂) (Or.inl (hne0 u hu))).continuousWithinAt
      exact (((continuousOn_const.mul hc1).add continuousOn_const).sub
        (continuousOn_const.mul hc3)).sub (continuousOn_const.mul hc4)
    obtain ⟨a, ha_mem, ha_root⟩ :=
      intermediate_value_Icc' hu₁_le_u₂ hcont ⟨hhu₂_neg.le, hhu₁_pos.le⟩
    have ha_pos : 0 < a := lt_of_lt_of_le hu₁_pos ha_mem.1
    let x₀ : Bool → ℝ := fun b ↦ if b then 1 else a
    have hx₀_pos : ∀ b : Bool, 0 < x₀ b := fun b ↦ by cases b <;> simp [x₀, ha_pos]
    refine ⟨x₀, hx₀_pos, ?_⟩
    obtain ⟨hf, ht⟩ := hrate x₀ hx₀_pos
    have hsum0 : r₁ * Real.rpow a p₁ + r₂ * Real.rpow a p₂ -
        r₃ * Real.rpow a p₃ - r₄ * Real.rpow a p₄ = 0 := by
      have ha1 : Real.rpow a p₂ * Real.rpow a (p₁ - p₂) = Real.rpow a p₁ := by
        simpa [Real.rpow_eq_pow] using (Real.rpow_add ha_pos p₂ (p₁ - p₂)).symm.trans
          (by congr 1; ring)
      have ha3 : Real.rpow a p₂ * Real.rpow a (p₃ - p₂) = Real.rpow a p₃ := by
        simpa [Real.rpow_eq_pow] using (Real.rpow_add ha_pos p₂ (p₃ - p₂)).symm.trans
          (by congr 1; ring)
      have ha4 : Real.rpow a p₂ * Real.rpow a (p₄ - p₂) = Real.rpow a p₄ := by
        simpa [Real.rpow_eq_pow] using (Real.rpow_add ha_pos p₂ (p₄ - p₂)).symm.trans
          (by congr 1; ring)
      have hmul : Real.rpow a p₂ * h a =
          r₁ * Real.rpow a p₁ + r₂ * Real.rpow a p₂ -
            r₃ * Real.rpow a p₃ - r₄ * Real.rpow a p₄ := by
        dsimp [h]
        calc Real.rpow a p₂ *
              (r₁ * Real.rpow a (p₁ - p₂) + r₂ -
                r₃ * Real.rpow a (p₃ - p₂) - r₄ * Real.rpow a (p₄ - p₂))
            = r₁ * (Real.rpow a p₂ * Real.rpow a (p₁ - p₂)) + r₂ * Real.rpow a p₂ -
                r₃ * (Real.rpow a p₂ * Real.rpow a (p₃ - p₂)) -
                r₄ * (Real.rpow a p₂ * Real.rpow a (p₄ - p₂)) := by ring
          _ = r₁ * Real.rpow a p₁ + r₂ * Real.rpow a p₂ -
                r₃ * Real.rpow a p₃ - r₄ * Real.rpow a p₄ := by rw [ha1, ha3, ha4]
      rw [← hmul, ha_root, mul_zero]
    simp only [Real.rpow_eq_pow] at hsum0 hf
    ext b
    cases b
    · rw [hf]; simp [x₀]; linarith
    · rw [ht, hf]; simp [x₀]; linarith
  have hroot : ∀ x ∈ example321Network.posEquilibria K.rate, h (x false) = 0 := by
    intro x hx
    obtain ⟨hf, _⟩ := hrate x hx.1
    have hf0 : example321Network.speciesRate K.rate x false = 0 := congrFun hx.2 false
    rw [hf] at hf0
    have hBq_ne : Real.rpow (x true) q ≠ 0 := (Real.rpow_pos_of_pos (hx.1 true) q).ne'
    have hsum0 : r₁ * Real.rpow (x false) p₁ + r₂ * Real.rpow (x false) p₂ -
        r₃ * Real.rpow (x false) p₃ - r₄ * Real.rpow (x false) p₄ = 0 :=
      (mul_eq_zero.mp hf0).resolve_left hBq_ne
    have hmul : Real.rpow (x false) (-p₂) *
        (r₁ * Real.rpow (x false) p₁ + r₂ * Real.rpow (x false) p₂ -
          r₃ * Real.rpow (x false) p₃ - r₄ * Real.rpow (x false) p₄) = h (x false) := by
      have ha : Real.rpow (x false) (-p₂) * Real.rpow (x false) p₁ =
          Real.rpow (x false) (p₁ - p₂) := by
        simpa [Real.rpow_eq_pow] using (Real.rpow_add (hx.1 false) (-p₂) p₁).symm.trans
          (by congr 1; ring)
      have hb : Real.rpow (x false) (-p₂) * Real.rpow (x false) p₂ = 1 := by
        have hadd := (Real.rpow_add (hx.1 false) (-p₂) p₂).symm
        simpa [Real.rpow_eq_pow] using hadd.trans (by simp)
      have hc : Real.rpow (x false) (-p₂) * Real.rpow (x false) p₃ =
          Real.rpow (x false) (p₃ - p₂) := by
        simpa [Real.rpow_eq_pow] using (Real.rpow_add (hx.1 false) (-p₂) p₃).symm.trans
          (by congr 1; ring)
      have hd : Real.rpow (x false) (-p₂) * Real.rpow (x false) p₄ =
          Real.rpow (x false) (p₄ - p₂) := by
        simpa [Real.rpow_eq_pow] using (Real.rpow_add (hx.1 false) (-p₂) p₄).symm.trans
          (by congr 1; ring)
      dsimp [h]
      calc Real.rpow (x false) (-p₂) *
            (r₁ * Real.rpow (x false) p₁ + r₂ * Real.rpow (x false) p₂ -
              r₃ * Real.rpow (x false) p₃ - r₄ * Real.rpow (x false) p₄)
          = r₁ * (Real.rpow (x false) (-p₂) * Real.rpow (x false) p₁) +
              r₂ * (Real.rpow (x false) (-p₂) * Real.rpow (x false) p₂) -
              r₃ * (Real.rpow (x false) (-p₂) * Real.rpow (x false) p₃) -
              r₄ * (Real.rpow (x false) (-p₂) * Real.rpow (x false) p₄) := by ring
        _ = r₁ * Real.rpow (x false) (p₁ - p₂) + r₂ -
              r₃ * Real.rpow (x false) (p₃ - p₂) - r₄ * Real.rpow (x false) (p₄ - p₂) := by
            rw [ha, hb, hc, hd, mul_one]
        _ = h (x false) := rfl
    rw [← hmul, hsum0, mul_zero]
  refine ⟨hne, fun x hx y hy ↦ ?_⟩
  exact hanti.injOn (hx.1 false) (hy.1 false) ((hroot x hx).trans (hroot y hy).symm)

end Example321

/-! ### 2. Homogeneous PL-Quotients of Mass-Action Systems (Section 3.3) -/

section HomogeneousPLQuotients

/-- **Definition 3.3.2**: Homogeneous power-law quotient of a mass-action kinetics `K` by an
exponent shift `β : S → ℝ`, having the same rate constants and kinetic orders
`F_{PLK, r, s} = F_{MAK, r, s} - β_s`. -/
@[expose] def homogeneousPLQuotient {S : Type*} {N : ReactionNetwork S}
    (K : MassActionKinetics N) (β : S → ℝ) : PowerLawKinetics N where
  rateConst := K.rateConst
  rateConst_pos := K.rateConst_pos
  kineticOrder r s := (r.1.1 s : ℝ) - β s

/-- Predicate stating that `K_plk` is a homogeneous PL-quotient of `K_mak` for some shift `β`. -/
@[expose] def IsHomogeneousPLQuotientOf {S : Type*} {N : ReactionNetwork S}
    (K_plk : PowerLawKinetics N) (K_mak : MassActionKinetics N) : Prop :=
  ∃ β : S → ℝ, K_plk = homogeneousPLQuotient K_mak β

theorem isHomogeneousPLQuotientOf_iff {S : Type*} {N : ReactionNetwork S}
    (K_plk : PowerLawKinetics N) (K_mak : MassActionKinetics N) :
    IsHomogeneousPLQuotientOf K_plk K_mak ↔
      ∃ β : S → ℝ, K_plk = homogeneousPLQuotient K_mak β :=
  Iff.rfl

theorem isHomogeneousPLQuotientOf_homogeneousPLQuotient {S : Type*} {N : ReactionNetwork S}
    (K_mak : MassActionKinetics N) (β : S → ℝ) :
    IsHomogeneousPLQuotientOf (homogeneousPLQuotient K_mak β) K_mak :=
  ⟨β, rfl⟩

/-- Every homogeneous PL-quotient `K_plk` of `K_mak` is PFF-equivalent (`Definition 3.3.1`) to
`K_mak` with smooth positive factor `φ(x) = ∏_s x_s^{-β_s}` on `posOrthant S`, and shares the
same positive equilibria (`Proposition 3.3.1`) and linear stability at every positive
equilibrium. -/
theorem arePffEquivalent_homogeneousPLQuotient {S : Type*} [Fintype S] {N : ReactionNetwork S}
    (K_mak : MassActionKinetics N) (β : S → ℝ) :
    N.ArePffEquivalent (homogeneousPLQuotient K_mak β).rate K_mak.toPowerLawKinetics.rate ∧
    N.posEquilibria (homogeneousPLQuotient K_mak β).rate =
      N.posEquilibria K_mak.toPowerLawKinetics.rate ∧
    ∀ x ∈ N.posEquilibria K_mak.toPowerLawKinetics.rate,
      N.IsLinearlyStableOnStoich (homogeneousPLQuotient K_mak β).rate x ↔
        N.IsLinearlyStableOnStoich K_mak.toPowerLawKinetics.rate x := by
  let φ : (S → ℝ) → ℝ := fun x ↦ ∏ s : S, Real.rpow (x s) (-β s)
  have hφ_pos : ∀ x : S → ℝ, (∀ s, 0 < x s) → 0 < φ x := fun x hx ↦
    Finset.prod_pos fun s _ ↦ Real.rpow_pos_of_pos (hx s) _
  have hφ_eq : ∀ x : S → ℝ, (∀ s, 0 < x s) → ∀ r : ↥N.reactions,
      (homogeneousPLQuotient K_mak β).rate x r = φ x * K_mak.toPowerLawKinetics.rate x r := by
    intro x hx r
    simp only [PowerLawKinetics.rate_apply, homogeneousPLQuotient,
      MassActionKinetics.toPowerLawKinetics_rateConst,
      MassActionKinetics.toPowerLawKinetics_kineticOrder, φ]
    have hprod : (∏ s : S, Real.rpow (x s) ((r.1.1 s : ℝ) - β s)) =
        (∏ s : S, Real.rpow (x s) (-β s)) * (∏ s : S, Real.rpow (x s) (r.1.1 s : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      have hadd := Real.rpow_add (hx s) (-β s) (r.1.1 s : ℝ)
      simpa [Real.rpow_eq_pow, sub_eq_neg_add] using hadd
    rw [hprod]
    ring
  have hφ_diff : ∀ x : S → ℝ, (∀ s, 0 < x s) → DifferentiableAt ℝ φ x := by
    intro x hx
    classical
    let K_neg : PowerLawKinetics N :=
      { rateConst := fun _ ↦ 1
        rateConst_pos := fun _ ↦ one_pos
        kineticOrder := fun _ s ↦ -β s }
    have hφ_const : ∃ r₀ : ↥N.reactions, φ = fun y ↦ K_neg.rate y r₀ := by
      classical
      obtain ⟨y₀, hy₀⟩ := N.complexes_nonempty
      obtain ⟨y₁, _, hy₁⟩ := N.no_isolated y₀ hy₀
      rcases hy₁ with hmem | hmem
      · exact ⟨⟨(y₀, y₁), hmem⟩,
          funext fun y ↦ by simp [K_neg, PowerLawKinetics.rate_apply, φ]⟩
      · exact ⟨⟨(y₁, y₀), hmem⟩,
          funext fun y ↦ by simp [K_neg, PowerLawKinetics.rate_apply, φ]⟩
    obtain ⟨r₀, hr₀⟩ := hφ_const
    rw [hr₀]
    exact K_neg.differentiableAt_rate hx r₀
  have hpff :
      N.ArePffEquivalent (homogeneousPLQuotient K_mak β).rate K_mak.toPowerLawKinetics.rate :=
    ⟨φ, hφ_pos, hφ_eq⟩
  refine ⟨hpff, N.posEquilibria_eq_of_arePffEquivalent hpff, fun x hx ↦ ?_⟩
  exact N.isLinearlyStableOnStoich_iff_of_pff_factor hφ_pos hφ_eq hx (hφ_diff x hx.1)
    (K_mak.toPowerLawKinetics.differentiableAt_speciesRate hx.1)

/-- Any homogeneous PL-quotient `K_plk` of `K_mak` has the exact same ACR species and stable-ACR
species as `K_mak`. -/
theorem hasACR_and_hasStableACR_iff_of_isHomogeneousPLQuotientOf
    {S : Type*} [Fintype S] {N : ReactionNetwork S}
    {K_plk : PowerLawKinetics N} {K_mak : MassActionKinetics N}
    (hq : IsHomogeneousPLQuotientOf K_plk K_mak) (X : S) :
    (N.HasACR K_plk.rate X ↔ N.HasACR K_mak.toPowerLawKinetics.rate X) ∧
    (N.HasStableACR K_plk.rate X ↔ N.HasStableACR K_mak.toPowerLawKinetics.rate X) := by
  obtain ⟨β, rfl⟩ := hq
  obtain ⟨_, heq_pos, hstab_iff⟩ := arePffEquivalent_homogeneousPLQuotient K_mak β
  refine ⟨?_, ?_⟩
  · simp [ReactionNetwork.hasACR_iff, heq_pos]
  · simp only [ReactionNetwork.hasStableACR_iff, ReactionNetwork.hasACR_iff, heq_pos]
    constructor
    · rintro ⟨⟨hne, hacr⟩, hstab⟩
      exact ⟨⟨hne, hacr⟩, fun x hx ↦ (hstab_iff x hx).mp (hstab x hx)⟩
    · rintro ⟨⟨hne, hacr⟩, hstab⟩
      exact ⟨⟨hne, hacr⟩, fun x hx ↦ (hstab_iff x hx).mpr (hstab x hx)⟩

/-- **Proposition 3.3.2**: The Meshkat–Shiu–Torres stable ACR criterion holds for homogeneous
power-law quotients of any rank-one chemical reaction network `N`: for any fixed exponent shift
`β : S → ℝ`, the family `{K_mak.homogeneousPLQuotient β | K_mak : MassActionKinetics N}` admits a
positively equilibrated member and has stable ACR in some species whenever a positive steady state
exists if and only if there is a species `i₀` whose projected one-species network has an MST
arrow diagram and whose reactant complexes agree outside `i₀`. -/
theorem exists_hasStableACR_iff_of_homogeneousPLQuotient
    {S : Type*} [Fintype S] (N : ReactionNetwork S) (hrank : N.rank = 1) (β : S → ℝ) :
    ((∃ K_mak : MassActionKinetics N,
        (N.posEquilibria (homogeneousPLQuotient K_mak β).rate).Nonempty) ∧
      ∀ K_mak : MassActionKinetics N,
        (N.posEquilibria (homogeneousPLQuotient K_mak β).rate).Nonempty →
          ∃ X : S, N.HasStableACR (homogeneousPLQuotient K_mak β).rate X) ↔
    ∃ i₀ : S, (N.projOneSpeciesReactions i₀).Nonempty ∧
      ArrowDiagram.HasMstPattern (N.arrowDiagramAt i₀) ∧
      N.ReactantsAgreeOutside i₀ := by
  have heq_set : ∀ K_mak : MassActionKinetics N,
      N.posEquilibria (homogeneousPLQuotient K_mak β).rate =
        N.posEquilibria K_mak.toPowerLawKinetics.rate :=
    fun K_mak ↦ (arePffEquivalent_homogeneousPLQuotient K_mak β).2.1
  have hstab_eq : ∀ (K_mak : MassActionKinetics N) (X : S),
      N.HasStableACR (homogeneousPLQuotient K_mak β).rate X ↔
        N.HasStableACR K_mak.toPowerLawKinetics.rate X :=
    fun K_mak X ↦ (hasACR_and_hasStableACR_iff_of_isHomogeneousPLQuotientOf ⟨β, rfl⟩ X).2
  simp only [heq_set, hstab_eq]
  exact N.exists_hasStableACR_iff_of_rank_one hrank

/-- **Proposition 3.3.2 (member sufficiency form)**: if a rank-one network `N` satisfies the MST
conditions at species `i₀`, then *every* homogeneous power-law quotient `K_plk` of any mass-action
kinetics `K_mak` that admits a positive steady state has stable ACR in `i₀`. -/
theorem hasStableACR_of_isHomogeneousPLQuotientOf_of_hasMstPattern
    {S : Type*} [Fintype S] {N : ReactionNetwork S} (hrank : N.rank = 1)
    {K_plk : PowerLawKinetics N} {K_mak : MassActionKinetics N}
    (hq : IsHomogeneousPLQuotientOf K_plk K_mak) {i₀ : S}
    (hne : (N.projOneSpeciesReactions i₀).Nonempty)
    (hpat : ArrowDiagram.HasMstPattern (N.arrowDiagramAt i₀))
    (hagree : N.ReactantsAgreeOutside i₀)
    (hpos : (N.posEquilibria K_plk.rate).Nonempty) :
    N.HasStableACR K_plk.rate i₀ := by
  have hpos_mak : (N.posEquilibria K_mak.toPowerLawKinetics.rate).Nonempty := by
    obtain ⟨β, rfl⟩ := hq
    rwa [(arePffEquivalent_homogeneousPLQuotient K_mak β).2.1] at hpos
  exact ((hasACR_and_hasStableACR_iff_of_isHomogeneousPLQuotientOf hq i₀).2).mpr
    (N.hasStableACR_of_hasMstPattern hrank hne hpat hagree K_mak hpos_mak)

end HomogeneousPLQuotients

end Papers.arxiv_2304_03611
