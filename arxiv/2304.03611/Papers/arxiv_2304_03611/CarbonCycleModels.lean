module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo R. Mendoza, Dylan Antonio SJ.
   Talabis, Editha C. Jose, Lauro L. Fontanil, "Absolute Concentration Robustness in Rank-One
   Kinetic Systems", arXiv:2304.03611, https://arxiv.org/abs/2304.03611. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03611.EquilibriaVariation

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eduardo R. Mendoza, Dylan Antonio SJ.
Talabis, Editha C. Jose, Lauro L. Fontanil, "Absolute Concentration Robustness in Rank-One
Kinetic Systems", arXiv:2304.03611, https://arxiv.org/abs/2304.03611. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2304_03611/README.md.
-/

/-!
# Worked Pre-Industrial Carbon-Cycle Models (Examples 5.1.4 and 5.2.1)

Formalization of the two pre-industrial carbon-cycle kinetic models in Section 5 of Eduardo R.
Mendoza, Dylan Antonio SJ. Talabis, Editha C. Jose, and Lauro L. Fontanil, *Absolute Concentration
Robustness in Rank-One Kinetic Systems* (`arXiv:2304.03611`):

1. **Example 5.1.4 (`schmitzNetwork`, `schmitzKinetics`, `schmitz_structural_properties`,
   `schmitz_equilibriaVariation_and_monostationary`)**:
   Schmitz's 6-species (`M₁, …, M₆`), 6-complex, 13-reaction pre-industrial carbon cycle
   PL-NDK model (`rank = 5 < 6` closed network, `deficiency = 0`, weakly reversible,
   conservative): has no ACR species (`m_ACR = 0`), attains `v_+(N, K) = 1 > 1/6`, and is
   monostationary.
2. **Example 5.2.1 (`anderiesNetwork`, `anderies_structural_numbers`, `anderies_regime_analysis`)**:
   Anderies et al.'s 3-species (`A₁, A₂, A₃`), 6-complex, 4-reaction pre-industrial carbon cycle
   model (`rank = 2`, `deficiency = 1`), dynamically equivalent to a weakly reversible
   deficiency-zero system with `S̃^⊥ = span{(-1, R, R)}`, analyzed across all three parameter
   regimes `R > 0` (`AND_>`, multistationary, `v_+ = 1`), `R = 0` (`AND_0`, monostationary,
   `m_ACR = 2`, `v_+ = 1/3`), and `R < 0` (`AND_<`, `v_+ = 1`).
-/

@[expose] public section

open Finset Function Dynamics

namespace Papers.arxiv_2304_03611

/-! ### 1. Example 5.1.4: Schmitz's Pre-Industrial Carbon Cycle Model -/

section SchmitzModel

/-- Standard unit complex vector `e_i : Fin 6 → ℕ` for Schmitz's carbon cycle model. -/
def unit6 (i : Fin 6) : Fin 6 → ℕ := fun j ↦ if j = i then 1 else 0

/-- Directed reaction pair `e_i → e_j` in `Fin 6 → ℕ`. -/
def schmitzEdge (i j : Fin 6) : (Fin 6 → ℕ) × (Fin 6 → ℕ) := (unit6 i, unit6 j)

/-- The 13 directed reactions of Schmitz's pre-industrial carbon cycle model. -/
def schmitzReactions : Finset ((Fin 6 → ℕ) × (Fin 6 → ℕ)) :=
  {schmitzEdge 4 5, schmitzEdge 4 0, schmitzEdge 0 4, schmitzEdge 5 0,
   schmitzEdge 1 0, schmitzEdge 0 1, schmitzEdge 2 0, schmitzEdge 0 2,
   schmitzEdge 1 2, schmitzEdge 3 1, schmitzEdge 1 3, schmitzEdge 3 2,
   schmitzEdge 2 3}

/-- Kinetic order entry `F_{r, j}` for Schmitz's PL-NDK carbon cycle model (Figure 1(b)). -/
noncomputable def schmitzOrder (r : (Fin 6 → ℕ) × (Fin 6 → ℕ)) (j : Fin 6) : ℝ :=
  if r = schmitzEdge 0 4 then (if j = 0 then (36 / 100 : ℝ) else 0)
  else if r = schmitzEdge 1 0 then (if j = 1 then (94 / 10 : ℝ) else 0)
  else if r = schmitzEdge 2 0 then (if j = 2 then (102 / 10 : ℝ) else 0)
  else (r.1 j : ℝ)

private lemma unit6_injective : Function.Injective unit6 := by
  intro i j h
  have := congrFun h i
  simp only [unit6, ite_true] at this
  split_ifs at this with hji
  exact hji

/-- Schmitz's 6-species, 6-complex, 13-reaction pre-industrial carbon cycle network
(**Example 5.1.4**), with `M₁ = 0, M₂ = 1, M₃ = 2, M₄ = 3, M₅ = 4, M₆ = 5`. -/
def schmitzNetwork : ReactionNetwork (Fin 6) where
  complexes := Finset.univ.image unit6
  reactions := schmitzReactions
  complexes_nonempty := ⟨unit6 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  reactions_subset := by
    intro r hr
    simp only [schmitzReactions, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
             Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  loopless := by
    intro y _ hy
    simp only [schmitzReactions, mem_insert, mem_singleton, Prod.ext_iff] at hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact absurd (unit6_injective (h1.symm.trans h2)) (by decide)
  no_isolated := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    fin_cases i
    · exact ⟨unit6 4, Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩,
        Or.inl (by simp [schmitzReactions, schmitzEdge])⟩
    · exact ⟨unit6 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩,
        Or.inl (by simp [schmitzReactions, schmitzEdge])⟩
    · exact ⟨unit6 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩,
        Or.inl (by simp [schmitzReactions, schmitzEdge])⟩
    · exact ⟨unit6 1, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩,
        Or.inl (by simp [schmitzReactions, schmitzEdge])⟩
    · exact ⟨unit6 5, Finset.mem_image.mpr ⟨5, Finset.mem_univ _, rfl⟩,
        Or.inl (by simp [schmitzReactions, schmitzEdge])⟩
    · exact ⟨unit6 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩,
        Or.inl (by simp [schmitzReactions, schmitzEdge])⟩

/-- Unit-rate power-law kinetics on `schmitzNetwork` with Schmitz's kinetic order matrix. -/
noncomputable def schmitzKinetics : PowerLawKinetics schmitzNetwork where
  rateConst := fun _ ↦ 1
  rateConst_pos := fun _ ↦ one_pos
  kineticOrder := fun r j ↦ schmitzOrder r.1 j

private lemma schmitz_reachable_to_zero (i : Fin 6) :
    Relation.ReflTransGen schmitzNetwork.reactionDigraph.Adj
      ⟨unit6 i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
      ⟨unit6 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩ := by
  fin_cases i
  · exact .refl
  · exact .single (by simp [schmitzNetwork, schmitzReactions, schmitzEdge])
  · exact .single (by simp [schmitzNetwork, schmitzReactions, schmitzEdge])
  · exact .head (by simp [schmitzNetwork, schmitzReactions, schmitzEdge] :
      schmitzNetwork.reactionDigraph.Adj
        ⟨unit6 3, Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩⟩
        ⟨unit6 1, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩⟩)
      (.single (by simp [schmitzNetwork, schmitzReactions, schmitzEdge]))
  · exact .head (by simp [schmitzNetwork, schmitzReactions, schmitzEdge] :
      schmitzNetwork.reactionDigraph.Adj
        ⟨unit6 4, Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩⟩
        ⟨unit6 5, Finset.mem_image.mpr ⟨5, Finset.mem_univ _, rfl⟩⟩)
      (.single (by simp [schmitzNetwork, schmitzReactions, schmitzEdge]))
  · exact .single (by simp [schmitzNetwork, schmitzReactions, schmitzEdge])

private lemma schmitz_reachable_from_zero (i : Fin 6) :
    Relation.ReflTransGen schmitzNetwork.reactionDigraph.Adj
      ⟨unit6 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
      ⟨unit6 i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ := by
  fin_cases i
  · exact .refl
  · exact .single (by simp [schmitzNetwork, schmitzReactions, schmitzEdge])
  · exact .single (by simp [schmitzNetwork, schmitzReactions, schmitzEdge])
  · exact .head (by simp [schmitzNetwork, schmitzReactions, schmitzEdge] :
      schmitzNetwork.reactionDigraph.Adj
        ⟨unit6 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
        ⟨unit6 1, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩⟩)
      (.single (by simp [schmitzNetwork, schmitzReactions, schmitzEdge]))
  · exact .single (by simp [schmitzNetwork, schmitzReactions, schmitzEdge])
  · exact .head (by simp [schmitzNetwork, schmitzReactions, schmitzEdge] :
      schmitzNetwork.reactionDigraph.Adj
        ⟨unit6 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
        ⟨unit6 4, Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩⟩)
      (.single (by simp [schmitzNetwork, schmitzReactions, schmitzEdge]))

/-- Structural invariants of `schmitzNetwork`: `m = 6`, `n = 6`, `r = 13`, `l = 1`,
weak reversibility, `rank = 5` (closed network), `deficiency = 0`, and non-RDK kinetics. -/
theorem schmitz_structural_properties :
    schmitzNetwork.numSpecies = 6 ∧
    schmitzNetwork.numComplexes = 6 ∧
    schmitzNetwork.numReactions = 13 ∧
    schmitzNetwork.IsWeaklyReversible ∧
    schmitzNetwork.numLinkageClasses = 1 ∧
    schmitzNetwork.rank = 5 ∧
    schmitzNetwork.deficiency = 0 ∧
    ¬ schmitzKinetics.IsReactantDetermined := by
  have hm : schmitzNetwork.numSpecies = 6 := by simp [schmitzNetwork]
  have hn : schmitzNetwork.numComplexes = 6 := by
    rw [ReactionNetwork.numComplexes_def]
    change (Finset.univ.image unit6).card = 6
    rw [Finset.card_image_of_injective _ unit6_injective, Finset.card_univ, Fintype.card_fin]
  have hr : schmitzNetwork.numReactions = 13 := by
    rw [ReactionNetwork.numReactions_def]
    change schmitzReactions.card = 13
    let e : Fin 13 → (Fin 6 → ℕ) × (Fin 6 → ℕ)
      | 0 => schmitzEdge 4 5 | 1 => schmitzEdge 4 0 | 2 => schmitzEdge 0 4
      | 3 => schmitzEdge 5 0 | 4 => schmitzEdge 1 0 | 5 => schmitzEdge 0 1
      | 6 => schmitzEdge 2 0 | 7 => schmitzEdge 0 2 | 8 => schmitzEdge 1 2
      | 9 => schmitzEdge 3 1 | 10 => schmitzEdge 1 3 | 11 => schmitzEdge 3 2
      | 12 => schmitzEdge 2 3
    have hinj : Function.Injective e := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact False.elim (by
            have h1 := unit6_injective (congrArg Prod.fst h)
            contradiction)
        | exact False.elim (by
            have h2 := unit6_injective (congrArg Prod.snd h)
            contradiction)
    have himg : Finset.univ.image e = schmitzReactions := by
      ext r
      simp only [schmitzReactions, mem_image, mem_univ, true_and, mem_insert, mem_singleton,
        Fin.exists_fin_succ, Fin.isValue]
      simp [e, eq_comm]
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hwr : schmitzNetwork.IsWeaklyReversible := by
    rw [ReactionNetwork.isWeaklyReversible_iff_forall_adj_reachable]
    intro u v _
    obtain ⟨iu, _, hiu⟩ := Finset.mem_image.mp u.2
    obtain ⟨iv, _, hiv⟩ := Finset.mem_image.mp v.2
    have hu_eq : u = ⟨unit6 iu, Finset.mem_image.mpr ⟨iu, Finset.mem_univ _, rfl⟩⟩ :=
      Subtype.ext hiu.symm
    have hv_eq : v = ⟨unit6 iv, Finset.mem_image.mpr ⟨iv, Finset.mem_univ _, rfl⟩⟩ :=
      Subtype.ext hiv.symm
    rw [hu_eq, hv_eq]
    exact (schmitz_reachable_to_zero iv).trans (schmitz_reachable_from_zero iu)
  have hl : schmitzNetwork.numLinkageClasses = 1 := by
    rw [ReactionNetwork.numLinkageClasses_def, Nat.card_eq_one_iff_unique]
    have hwcc_zero : ∀ u : ↥schmitzNetwork.complexes,
        schmitzNetwork.reactionDigraph.toWCC u =
          schmitzNetwork.reactionDigraph.toWCC
            ⟨unit6 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩ := by
      intro u
      obtain ⟨iu, _, hiu⟩ := Finset.mem_image.mp u.2
      have hu_eq : u = ⟨unit6 iu, Finset.mem_image.mpr ⟨iu, Finset.mem_univ _, rfl⟩⟩ :=
        Subtype.ext hiu.symm
      rw [hu_eq]
      have hreach_gen : ∀ a b : ↥schmitzNetwork.complexes,
          Relation.ReflTransGen schmitzNetwork.reactionDigraph.Adj a b →
          schmitzNetwork.reactionDigraph.toWCC a = schmitzNetwork.reactionDigraph.toWCC b := by
        intro a b h
        induction h with
        | refl => rfl
        | @tail b c _ hadj ih => exact ih.trans (Digraph.toWCC_eq_of_adj hadj)
      exact hreach_gen _ _ (schmitz_reachable_to_zero iu)
    have huniv : ∀ W₁ W₂ : schmitzNetwork.LinkageClass, W₁ = W₂ := fun W₁ W₂ ↦ by
      obtain ⟨u₁, rfl⟩ := schmitzNetwork.reactionDigraph.toWCC_surjective W₁
      obtain ⟨u₂, rfl⟩ := schmitzNetwork.reactionDigraph.toWCC_surjective W₂
      exact (hwcc_zero u₁).trans (hwcc_zero u₂).symm
    exact ⟨⟨fun a b ↦ huniv a b⟩,
      ⟨schmitzNetwork.reactionDigraph.toWCC
        ⟨unit6 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩⟩⟩
  let sumZero : Submodule ℝ (Fin 6 → ℝ) :=
    { carrier := {v | ∑ i : Fin 6, v i = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change ∑ i : Fin 6, (a + b) i = 0
        change ∑ i : Fin 6, a i = 0 at ha
        change ∑ i : Fin 6, b i = 0 at hb
        simp only [Pi.add_apply, Finset.sum_add_distrib, ha, hb, add_zero]
      smul_mem' := fun c {a} ha ↦ by
        change ∑ i : Fin 6, (c • a) i = 0
        change ∑ i : Fin 6, a i = 0 at ha
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha, mul_zero] }
  have hstoich_eq : schmitzNetwork.stoichSubspace = sumZero := by
    apply le_antisymm
    · rw [schmitzNetwork.stoichSubspace_def, Submodule.span_le]
      rintro _ ⟨r, hmem, rfl⟩
      simp only [schmitzNetwork, schmitzReactions, mem_coe, mem_insert, mem_singleton] at hmem
      change ∑ k : Fin 6, ReactionNetwork.reactionVector r k = 0
      rcases hmem with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [ReactionNetwork.reactionVector_apply, schmitzEdge, unit6]
    · intro v hv
      have hvsum : ∑ i : Fin 6, v i = 0 := hv
      have hdecomp : v =
          v 1 • ReactionNetwork.reactionVector (schmitzEdge 0 1) +
          v 2 • ReactionNetwork.reactionVector (schmitzEdge 0 2) +
          v 3 • (ReactionNetwork.reactionVector (schmitzEdge 0 1) +
                 ReactionNetwork.reactionVector (schmitzEdge 1 3)) +
          v 4 • ReactionNetwork.reactionVector (schmitzEdge 0 4) +
          v 5 • (ReactionNetwork.reactionVector (schmitzEdge 0 4) +
                 ReactionNetwork.reactionVector (schmitzEdge 4 5)) := by
        ext k
        fin_cases k <;>
          simp [Fin.sum_univ_six, ReactionNetwork.reactionVector_apply,
            schmitzEdge, unit6] at hvsum ⊢ ;
          linarith
      rw [hdecomp]
      have h01 : schmitzEdge 0 1 ∈ schmitzNetwork.reactions := by
        simp [schmitzNetwork, schmitzReactions]
      have h02 : schmitzEdge 0 2 ∈ schmitzNetwork.reactions := by
        simp [schmitzNetwork, schmitzReactions]
      have h13 : schmitzEdge 1 3 ∈ schmitzNetwork.reactions := by
        simp [schmitzNetwork, schmitzReactions]
      have h04 : schmitzEdge 0 4 ∈ schmitzNetwork.reactions := by
        simp [schmitzNetwork, schmitzReactions]
      have h45 : schmitzEdge 4 5 ∈ schmitzNetwork.reactions := by
        simp [schmitzNetwork, schmitzReactions]
      refine schmitzNetwork.stoichSubspace.add_mem
        (schmitzNetwork.stoichSubspace.add_mem
          (schmitzNetwork.stoichSubspace.add_mem
            (schmitzNetwork.stoichSubspace.add_mem ?_ ?_) ?_) ?_) ?_
      · exact schmitzNetwork.stoichSubspace.smul_mem _
          (schmitzNetwork.reactionVector_mem_stoichSubspace h01)
      · exact schmitzNetwork.stoichSubspace.smul_mem _
          (schmitzNetwork.reactionVector_mem_stoichSubspace h02)
      · exact schmitzNetwork.stoichSubspace.smul_mem _
          (schmitzNetwork.stoichSubspace.add_mem
            (schmitzNetwork.reactionVector_mem_stoichSubspace h01)
            (schmitzNetwork.reactionVector_mem_stoichSubspace h13))
      · exact schmitzNetwork.stoichSubspace.smul_mem _
          (schmitzNetwork.reactionVector_mem_stoichSubspace h04)
      · exact schmitzNetwork.stoichSubspace.smul_mem _
          (schmitzNetwork.stoichSubspace.add_mem
            (schmitzNetwork.reactionVector_mem_stoichSubspace h04)
            (schmitzNetwork.reactionVector_mem_stoichSubspace h45))
  have hrank : schmitzNetwork.rank = 5 := by
    rw [ReactionNetwork.rank_def, hstoich_eq]
    let e : sumZero ≃ₗ[ℝ] (Fin 5 → ℝ) :=
      { toFun := fun v i ↦ v.1 i.succ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun w ↦ ⟨Fin.cons (-∑ i : Fin 5, w i) w, by
          change ∑ k : Fin 6, Fin.cons (-∑ i : Fin 5, w i) w k = 0
          rw [Fin.sum_univ_succ]
          simp⟩
        left_inv := fun ⟨v, hv⟩ ↦ by
          apply Subtype.ext
          ext k
          refine Fin.cases ?_ (fun i ↦ rfl) k
          have hv0 : ∑ i : Fin 6, v i = 0 := hv
          rw [Fin.sum_univ_succ] at hv0
          simp only [Fin.cons_zero]
          linarith
        right_inv := fun w ↦ by ext i; rfl }
    rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hδ : schmitzNetwork.deficiency = 0 := by
    rw [ReactionNetwork.deficiency_def, hn, hl, hrank]
  have hnot_rdk : ¬ schmitzKinetics.IsReactantDetermined := by
    intro hrdk
    have hr1 : schmitzEdge 0 4 ∈ schmitzNetwork.reactions := by
      simp [schmitzNetwork, schmitzReactions]
    have hr2 : schmitzEdge 0 1 ∈ schmitzNetwork.reactions := by
      simp [schmitzNetwork, schmitzReactions]
    have heq := congrFun (hrdk ⟨schmitzEdge 0 4, hr1⟩ ⟨schmitzEdge 0 1, hr2⟩ rfl) 0
    have h14 : schmitzEdge 0 1 ≠ schmitzEdge 0 4 := fun h ↦ by
      have := unit6_injective (congrArg Prod.snd h)
      contradiction
    have h10 : schmitzEdge 0 1 ≠ schmitzEdge 1 0 := fun h ↦ by
      have := unit6_injective (congrArg Prod.fst h)
      contradiction
    have h20 : schmitzEdge 0 1 ≠ schmitzEdge 2 0 := fun h ↦ by
      have := unit6_injective (congrArg Prod.fst h)
      contradiction
    simp only [schmitzKinetics, schmitzOrder, h14, h10, h20, ↓reduceIte] at heq
    simp [schmitzEdge, unit6] at heq
    norm_num at heq
  exact ⟨hm, hn, hr, hwr, hl, hrank, hδ, hnot_rdk⟩

private noncomputable def schmitzG (y : ℝ) : ℝ :=
  Real.rpow y (94 / 10 : ℝ) + (3 / 2 : ℝ) * y
private noncomputable def schmitzH (z : ℝ) : ℝ :=
  Real.rpow z (102 / 10 : ℝ) + (1 / 2 : ℝ) * z

private lemma schmitzG_strictMono : StrictMonoOn schmitzG (Set.Ici 0) := by
  intro a ha b hb hab
  unfold schmitzG
  have h1 : Real.rpow a (94 / 10 : ℝ) < Real.rpow b (94 / 10 : ℝ) :=
    Real.rpow_lt_rpow ha hab (by norm_num)
  linarith

private lemma schmitzH_strictMono : StrictMonoOn schmitzH (Set.Ici 0) := by
  intro a ha b hb hab
  unfold schmitzH
  have h1 : Real.rpow a (102 / 10 : ℝ) < Real.rpow b (102 / 10 : ℝ) :=
    Real.rpow_lt_rpow ha hab (by norm_num)
  linarith

private lemma schmitz_rate_of_edge {i j : Fin 6} (hmem : schmitzEdge i j ∈ schmitzReactions)
    (x : Fin 6 → ℝ) (hne04 : schmitzEdge i j ≠ schmitzEdge 0 4)
    (hne10 : schmitzEdge i j ≠ schmitzEdge 1 0)
    (hne20 : schmitzEdge i j ≠ schmitzEdge 2 0) :
    schmitzKinetics.rate x ⟨schmitzEdge i j, hmem⟩ = x i := by
  rw [PowerLawKinetics.rate_apply]
  simp only [schmitzKinetics, schmitzOrder, hne04, hne10, hne20, ↓reduceIte, one_mul]
  rw [Finset.prod_eq_single i
    (fun k _ hk ↦ by simp [schmitzEdge, unit6, hk])
    (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp [schmitzEdge, unit6]

private lemma schmitz_speciesRate_coords (x : Fin 6 → ℝ) :
    schmitzNetwork.speciesRate schmitzKinetics.rate x 0 =
      x 4 + x 5 + Real.rpow (x 1) (94 / 10 : ℝ) + Real.rpow (x 2) (102 / 10 : ℝ) -
        (Real.rpow (x 0) (36 / 100 : ℝ) + 2 * x 0) ∧
    schmitzNetwork.speciesRate schmitzKinetics.rate x 1 =
      x 0 + x 3 - (Real.rpow (x 1) (94 / 10 : ℝ) + 2 * x 1) ∧
    schmitzNetwork.speciesRate schmitzKinetics.rate x 2 =
      x 0 + x 1 + x 3 - (Real.rpow (x 2) (102 / 10 : ℝ) + x 2) ∧
    schmitzNetwork.speciesRate schmitzKinetics.rate x 3 =
      x 1 + x 2 - 2 * x 3 ∧
    schmitzNetwork.speciesRate schmitzKinetics.rate x 4 =
      Real.rpow (x 0) (36 / 100 : ℝ) - 2 * x 4 ∧
    schmitzNetwork.speciesRate schmitzKinetics.rate x 5 =
      x 4 - x 5 := by
  let rOfIdx : Fin 13 → ↥schmitzNetwork.reactions
    | 0 => ⟨schmitzEdge 4 5, by simp [schmitzNetwork, schmitzReactions]⟩
    | 1 => ⟨schmitzEdge 4 0, by simp [schmitzNetwork, schmitzReactions]⟩
    | 2 => ⟨schmitzEdge 0 4, by simp [schmitzNetwork, schmitzReactions]⟩
    | 3 => ⟨schmitzEdge 5 0, by simp [schmitzNetwork, schmitzReactions]⟩
    | 4 => ⟨schmitzEdge 1 0, by simp [schmitzNetwork, schmitzReactions]⟩
    | 5 => ⟨schmitzEdge 0 1, by simp [schmitzNetwork, schmitzReactions]⟩
    | 6 => ⟨schmitzEdge 2 0, by simp [schmitzNetwork, schmitzReactions]⟩
    | 7 => ⟨schmitzEdge 0 2, by simp [schmitzNetwork, schmitzReactions]⟩
    | 8 => ⟨schmitzEdge 1 2, by simp [schmitzNetwork, schmitzReactions]⟩
    | 9 => ⟨schmitzEdge 3 1, by simp [schmitzNetwork, schmitzReactions]⟩
    | 10 => ⟨schmitzEdge 1 3, by simp [schmitzNetwork, schmitzReactions]⟩
    | 11 => ⟨schmitzEdge 3 2, by simp [schmitzNetwork, schmitzReactions]⟩
    | 12 => ⟨schmitzEdge 2 3, by simp [schmitzNetwork, schmitzReactions]⟩
  have hrOfIdx_inj : Function.Injective rOfIdx := fun i j h ↦ by
    have hv := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (by
          have h1 := unit6_injective (congrArg Prod.fst hv)
          contradiction)
      | exact False.elim (by
          have h2 := unit6_injective (congrArg Prod.snd hv)
          contradiction)
  have huniv : (Finset.univ : Finset ↥schmitzNetwork.reactions) = Finset.univ.image rOfIdx := by
    ext ⟨r, hr⟩
    simp only [schmitzNetwork, schmitzReactions, mem_insert, mem_singleton] at hr
    simp only [Finset.mem_univ, Finset.mem_image, true_and, Subtype.ext_iff, true_iff]
    rcases hr with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩
    · exact ⟨9, rfl⟩
    · exact ⟨10, rfl⟩
    · exact ⟨11, rfl⟩
    · exact ⟨12, rfl⟩
  have hr2 : schmitzKinetics.rate x (rOfIdx 2) = Real.rpow (x 0) (36 / 100 : ℝ) := by
    rw [PowerLawKinetics.rate_apply]
    simp only [rOfIdx, schmitzKinetics, schmitzOrder, ↓reduceIte, one_mul]
    rw [Finset.prod_eq_single 0
      (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ 0) h)]
    simp
  have hr4 : schmitzKinetics.rate x (rOfIdx 4) = Real.rpow (x 1) (94 / 10 : ℝ) := by
    have hne : schmitzEdge 1 0 ≠ schmitzEdge 0 4 := fun h ↦ by
      have := unit6_injective (congrArg Prod.fst h); contradiction
    rw [PowerLawKinetics.rate_apply]
    simp only [rOfIdx, schmitzKinetics, schmitzOrder, hne, ↓reduceIte, one_mul]
    rw [Finset.prod_eq_single 1
      (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ 1) h)]
    simp
  have hr6 : schmitzKinetics.rate x (rOfIdx 6) = Real.rpow (x 2) (102 / 10 : ℝ) := by
    have hne1 : schmitzEdge 2 0 ≠ schmitzEdge 0 4 := fun h ↦ by
      have := unit6_injective (congrArg Prod.fst h); contradiction
    have hne2 : schmitzEdge 2 0 ≠ schmitzEdge 1 0 := fun h ↦ by
      have := unit6_injective (congrArg Prod.fst h); contradiction
    rw [PowerLawKinetics.rate_apply]
    simp only [rOfIdx, schmitzKinetics, schmitzOrder, hne1, hne2, ↓reduceIte, one_mul]
    rw [Finset.prod_eq_single 2
      (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ 2) h)]
    simp
  have hr0 : schmitzKinetics.rate x (rOfIdx 0) = x 4 :=
    schmitz_rate_of_edge _ x
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
  have hr1 : schmitzKinetics.rate x (rOfIdx 1) = x 4 :=
    schmitz_rate_of_edge _ x
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
  have hr3 : schmitzKinetics.rate x (rOfIdx 3) = x 5 :=
    schmitz_rate_of_edge _ x
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
  have hr5 : schmitzKinetics.rate x (rOfIdx 5) = x 0 :=
    schmitz_rate_of_edge _ x
      (fun h ↦ by have := unit6_injective (congrArg Prod.snd h); contradiction)
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
  have hr7 : schmitzKinetics.rate x (rOfIdx 7) = x 0 :=
    schmitz_rate_of_edge _ x
      (fun h ↦ by have := unit6_injective (congrArg Prod.snd h); contradiction)
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
  have hr8 : schmitzKinetics.rate x (rOfIdx 8) = x 1 :=
    schmitz_rate_of_edge _ x
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
      (fun h ↦ by have := unit6_injective (congrArg Prod.snd h); contradiction)
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
  have hr9 : schmitzKinetics.rate x (rOfIdx 9) = x 3 :=
    schmitz_rate_of_edge _ x
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
  have hr10 : schmitzKinetics.rate x (rOfIdx 10) = x 1 :=
    schmitz_rate_of_edge _ x
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
      (fun h ↦ by have := unit6_injective (congrArg Prod.snd h); contradiction)
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
  have hr11 : schmitzKinetics.rate x (rOfIdx 11) = x 3 :=
    schmitz_rate_of_edge _ x
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
  have hr12 : schmitzKinetics.rate x (rOfIdx 12) = x 2 :=
    schmitz_rate_of_edge _ x
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
      (fun h ↦ by have := unit6_injective (congrArg Prod.fst h); contradiction)
      (fun h ↦ by have := unit6_injective (congrArg Prod.snd h); contradiction)
  have hcalc : ∀ s : Fin 6,
      schmitzNetwork.speciesRate schmitzKinetics.rate x s =
        (fun j : Fin 6 ↦ match j with
          | 0 => x 4 + x 5 + Real.rpow (x 1) (94 / 10 : ℝ) + Real.rpow (x 2) (102 / 10 : ℝ) -
              (Real.rpow (x 0) (36 / 100 : ℝ) + 2 * x 0)
          | 1 => x 0 + x 3 - (Real.rpow (x 1) (94 / 10 : ℝ) + 2 * x 1)
          | 2 => x 0 + x 1 + x 3 - (Real.rpow (x 2) (102 / 10 : ℝ) + x 2)
          | 3 => x 1 + x 2 - 2 * x 3
          | 4 => Real.rpow (x 0) (36 / 100 : ℝ) - 2 * x 4
          | 5 => x 4 - x 5) s := by
    intro s
    have hsum13 : ∀ f : Fin 13 → ℝ, (∑ i : Fin 13, f i) =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
      intro f
      simp [Fin.sum_univ_succ]
      ring
    rw [ReactionNetwork.speciesRate_apply, huniv,
      Finset.sum_image (fun a _ b _ h ↦ hrOfIdx_inj h), hsum13,
      hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12]
    fin_cases s <;>
      simp [rOfIdx, ReactionNetwork.reactionVector_apply, schmitzEdge, unit6] <;>
      ring
  exact ⟨hcalc 0, hcalc 1, hcalc 2, hcalc 3, hcalc 4, hcalc 5⟩

private lemma schmitz_exists_equilibrium_at (u : ℝ) (hu : 0 < u) :
    ∃ x ∈ schmitzNetwork.posEquilibria schmitzKinetics.rate, x 0 = u := by
  have hG_cont : Continuous schmitzG := by
    unfold schmitzG
    exact (Real.continuous_rpow_const (by norm_num)).add (continuous_const.mul continuous_id)
  have hH_cont : Continuous schmitzH := by
    unfold schmitzH
    exact (Real.continuous_rpow_const (by norm_num)).add (continuous_const.mul continuous_id)
  have hG0 : schmitzG 0 = 0 := by
    simp [schmitzG, Real.zero_rpow (by norm_num : (94 / 10 : ℝ) ≠ 0)]
  let R : ℝ := 2 * u + 2
  have hR_pos : 0 < R := by linarith
  have hGR : u < schmitzG R := by
    unfold schmitzG
    have hpow : 0 ≤ Real.rpow R (94 / 10 : ℝ) := Real.rpow_nonneg hR_pos.le (94 / 10 : ℝ)
    linarith
  obtain ⟨y₀, hy₀Icc, hy₀⟩ :=
    intermediate_value_Icc hR_pos.le hG_cont.continuousOn ⟨by linarith, hGR.le⟩
  have hy₀_pos : 0 < y₀ := by
    refine lt_of_le_of_ne hy₀Icc.1 fun h0 ↦ ?_
    rw [← h0, hG0] at hy₀
    linarith
  have hy₀_lt_R : y₀ < R := by
    refine lt_of_le_of_ne hy₀Icc.2 fun hR_eq ↦ ?_
    rw [hR_eq] at hy₀
    linarith
  let F : ℝ → ℝ := fun y ↦ schmitzH (2 * schmitzG y - 2 * u) - (3 / 2 : ℝ) * y - u
  have hF_cont : Continuous F := by
    change Continuous fun y ↦ schmitzH (2 * schmitzG y - 2 * u) - 3 / 2 * y - u
    exact ((hH_cont.comp ((continuous_const.mul hG_cont).sub continuous_const)).sub
      (continuous_const.mul continuous_id)).sub continuous_const
  have hFy₀ : F y₀ < 0 := by
    have hH0 : schmitzH 0 = 0 := by
      simp [schmitzH, Real.zero_rpow (by norm_num : (102 / 10 : ℝ) ≠ 0)]
    dsimp [F]
    rw [hy₀, show 2 * u - 2 * u = 0 by ring, hH0]
    linarith
  have hFR : 0 < F R := by
    have hG_ge : (3 / 2 : ℝ) * R ≤ schmitzG R := by
      unfold schmitzG
      have hpow : 0 ≤ Real.rpow R (94 / 10 : ℝ) := Real.rpow_nonneg hR_pos.le (94 / 10 : ℝ)
      linarith
    have hz_ge : 2 * R ≤ 2 * schmitzG R - 2 * u := by dsimp [R] at *; linarith
    have hz_one : 1 ≤ 2 * schmitzG R - 2 * u := by dsimp [R] at *; linarith
    have hH_ge : (3 / 2 : ℝ) * (2 * schmitzG R - 2 * u) ≤ schmitzH (2 * schmitzG R - 2 * u) := by
      unfold schmitzH
      have hpow : 2 * schmitzG R - 2 * u ≤ Real.rpow (2 * schmitzG R - 2 * u) (102 / 10 : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hz_one (by norm_num : (1 : ℝ) ≤ 102 / 10)
      linarith
    dsimp [F, R] at *
    linarith
  obtain ⟨y, hyIcc, hyF⟩ :=
    intermediate_value_Icc hy₀_lt_R.le hF_cont.continuousOn ⟨hFy₀.le, hFR.le⟩
  have hy_pos : 0 < y := lt_of_lt_of_le hy₀_pos hyIcc.1
  let z : ℝ := 2 * schmitzG y - 2 * u
  have hz_pos : 0 < z := by
    refine lt_of_le_of_ne ?_ fun hz0 ↦ ?_
    · have hG_le : schmitzG y₀ ≤ schmitzG y :=
        schmitzG_strictMono.monotoneOn hy₀Icc.1 (hy_pos.le) hyIcc.1
      dsimp [z]; linarith
    · have hH0 : schmitzH z = 0 := by
        rw [← hz0]
        simp [schmitzH, Real.zero_rpow (by norm_num : (102 / 10 : ℝ) ≠ 0)]
      dsimp [F] at hyF
      rw [hH0] at hyF
      linarith
  let x : Fin 6 → ℝ := fun i ↦ match i with
    | 0 => u
    | 1 => y
    | 2 => z
    | 3 => (y + z) / 2
    | 4 => Real.rpow u (36 / 100 : ℝ) / 2
    | 5 => Real.rpow u (36 / 100 : ℝ) / 2
  have hx_pos : ∀ i : Fin 6, 0 < x i := fun i ↦ by
    fin_cases i <;> simp only [x]
    · exact hu
    · exact hy_pos
    · exact hz_pos
    · linarith
    · exact half_pos (Real.rpow_pos_of_pos hu _)
    · exact half_pos (Real.rpow_pos_of_pos hu _)
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5⟩ := schmitz_speciesRate_coords x
  have hz_def : Real.rpow y (94 / 10 : ℝ) + (3 / 2 : ℝ) * y = u + z / 2 := by
    have : schmitzG y = u + z / 2 := by dsimp [z]; linarith
    simpa [schmitzG] using this
  have hh_def : Real.rpow z (102 / 10 : ℝ) + (1 / 2 : ℝ) * z = u + (3 / 2 : ℝ) * y := by
    have : schmitzH z = u + (3 / 2 : ℝ) * y := by dsimp [F, z] at hyF; linarith
    simpa [schmitzH] using this
  refine ⟨x, ⟨hx_pos, ?_⟩, rfl⟩
  ext i
  fin_cases i
  · change schmitzNetwork.speciesRate schmitzKinetics.rate x 0 = 0
    rw [hf0]; simp only [x]
    linarith [add_halves (Real.rpow u (36 / 100 : ℝ))]
  · change schmitzNetwork.speciesRate schmitzKinetics.rate x 1 = 0
    rw [hf1]
    change u + (y + z) / 2 - (Real.rpow y (94 / 10 : ℝ) + 2 * y) = 0
    linarith
  · change schmitzNetwork.speciesRate schmitzKinetics.rate x 2 = 0
    rw [hf2]
    change u + y + (y + z) / 2 - (Real.rpow z (102 / 10 : ℝ) + z) = 0
    linarith
  · change schmitzNetwork.speciesRate schmitzKinetics.rate x 3 = 0
    rw [hf3]; dsimp [x]; linarith
  · change schmitzNetwork.speciesRate schmitzKinetics.rate x 4 = 0
    rw [hf4]; dsimp [x]; ring
  · change schmitzNetwork.speciesRate schmitzKinetics.rate x 5 = 0
    rw [hf5]; dsimp [x]; ring

/-- **Example 5.1.4**: Schmitz's pre-industrial carbon cycle system
`(schmitzNetwork, schmitzKinetics)` has no ACR species (`m_ACR = 0`), attains
`v_+(N, K) = 1 > 1/6`, and is monostationary. -/
theorem schmitz_equilibriaVariation_and_monostationary :
    (∀ X : Fin 6, ¬ schmitzNetwork.HasACR schmitzKinetics.rate X) ∧
    schmitzNetwork.numACRSpecies schmitzKinetics.rate = 0 ∧
    equilibriaVariation schmitzNetwork schmitzKinetics.rate = 1 ∧
    (1 / 6 : ℝ) < equilibriaVariation schmitzNetwork schmitzKinetics.rate ∧
    schmitzNetwork.IsMonostationary schmitzKinetics.rate := by
  have hmono_coord : ∀ {x x' : Fin 6 → ℝ},
      x ∈ schmitzNetwork.posEquilibria schmitzKinetics.rate →
      x' ∈ schmitzNetwork.posEquilibria schmitzKinetics.rate →
      x 0 < x' 0 → ∀ i : Fin 6, x i < x' i := by
    intro x x' hx hx' h0
    obtain ⟨_, hf1, hf2, hf3, hf4, hf5⟩ := schmitz_speciesRate_coords x
    obtain ⟨_, hf1', hf2', hf3', hf4', hf5'⟩ := schmitz_speciesRate_coords x'
    have h10 : schmitzNetwork.speciesRate schmitzKinetics.rate x 1 = 0 := congrFun hx.2 1
    have h20 : schmitzNetwork.speciesRate schmitzKinetics.rate x 2 = 0 := congrFun hx.2 2
    have h30 : schmitzNetwork.speciesRate schmitzKinetics.rate x 3 = 0 := congrFun hx.2 3
    have h40 : schmitzNetwork.speciesRate schmitzKinetics.rate x 4 = 0 := congrFun hx.2 4
    have h50 : schmitzNetwork.speciesRate schmitzKinetics.rate x 5 = 0 := congrFun hx.2 5
    have h10' : schmitzNetwork.speciesRate schmitzKinetics.rate x' 1 = 0 := congrFun hx'.2 1
    have h20' : schmitzNetwork.speciesRate schmitzKinetics.rate x' 2 = 0 := congrFun hx'.2 2
    have h30' : schmitzNetwork.speciesRate schmitzKinetics.rate x' 3 = 0 := congrFun hx'.2 3
    have h40' : schmitzNetwork.speciesRate schmitzKinetics.rate x' 4 = 0 := congrFun hx'.2 4
    have h50' : schmitzNetwork.speciesRate schmitzKinetics.rate x' 5 = 0 := congrFun hx'.2 5
    have hx3 : x 3 = (x 1 + x 2) / 2 := by linarith
    have hx3' : x' 3 = (x' 1 + x' 2) / 2 := by linarith
    have hg_eq : schmitzG (x 1) = x 0 + (1 / 2 : ℝ) * x 2 := by
      unfold schmitzG; linarith
    have hh_eq : schmitzH (x 2) = x 0 + (3 / 2 : ℝ) * x 1 := by
      unfold schmitzH; linarith
    have hg_eq' : schmitzG (x' 1) = x' 0 + (1 / 2 : ℝ) * x' 2 := by
      unfold schmitzG; linarith
    have hh_eq' : schmitzH (x' 2) = x' 0 + (3 / 2 : ℝ) * x' 1 := by
      unfold schmitzH; linarith
    have hinv : Real.rpow (x 1) (94 / 10 : ℝ) + Real.rpow (x 2) (102 / 10 : ℝ) =
        2 * x 0 := by
      unfold schmitzG at hg_eq
      unfold schmitzH at hh_eq
      linarith
    have hinv' : Real.rpow (x' 1) (94 / 10 : ℝ) + Real.rpow (x' 2) (102 / 10 : ℝ) =
        2 * x' 0 := by
      unfold schmitzG at hg_eq'
      unfold schmitzH at hh_eq'
      linarith
    have hy_lt : x 1 < x' 1 := by
      by_contra hle
      push Not at hle
      have hg_le : schmitzG (x' 1) ≤ schmitzG (x 1) :=
        schmitzG_strictMono.monotoneOn (hx'.1 1).le (hx.1 1).le hle
      have hz_lt : x' 2 < x 2 := by linarith
      have hp1 : Real.rpow (x' 1) (94 / 10 : ℝ) ≤ Real.rpow (x 1) (94 / 10 : ℝ) :=
        Real.rpow_le_rpow (hx'.1 1).le hle (by norm_num)
      have hp2 : Real.rpow (x' 2) (102 / 10 : ℝ) ≤ Real.rpow (x 2) (102 / 10 : ℝ) :=
        Real.rpow_le_rpow (hx'.1 2).le hz_lt.le (by norm_num)
      linarith
    have hz_lt : x 2 < x' 2 := by
      by_contra hle
      push Not at hle
      have hh_le : schmitzH (x' 2) ≤ schmitzH (x 2) :=
        schmitzH_strictMono.monotoneOn (hx'.1 2).le (hx.1 2).le hle
      have hy_lt' : x' 1 < x 1 := by linarith
      have hp1 : Real.rpow (x' 1) (94 / 10 : ℝ) ≤ Real.rpow (x 1) (94 / 10 : ℝ) :=
        Real.rpow_le_rpow (hx'.1 1).le hy_lt'.le (by norm_num)
      have hp2 : Real.rpow (x' 2) (102 / 10 : ℝ) ≤ Real.rpow (x 2) (102 / 10 : ℝ) :=
        Real.rpow_le_rpow (hx'.1 2).le hle (by norm_num)
      linarith
    have hx3_lt : x 3 < x' 3 := by linarith
    have hx4_lt : x 4 < x' 4 := by
      have hp : Real.rpow (x 0) (36 / 100 : ℝ) < Real.rpow (x' 0) (36 / 100 : ℝ) :=
        Real.rpow_lt_rpow (hx.1 0).le h0 (by norm_num)
      linarith
    have hx5_lt : x 5 < x' 5 := by linarith
    intro i
    fin_cases i
    · exact h0
    · exact hy_lt
    · exact hz_lt
    · exact hx3_lt
    · exact hx4_lt
    · exact hx5_lt
  obtain ⟨x₁, hx₁, hx₁0⟩ := schmitz_exists_equilibrium_at 1 one_pos
  obtain ⟨x₂, hx₂, hx₂0⟩ := schmitz_exists_equilibrium_at 2 two_pos
  have hlt_all : ∀ i : Fin 6, x₁ i < x₂ i :=
    hmono_coord hx₁ hx₂ (by rw [hx₁0, hx₂0]; exact one_lt_two)
  have hno_acr : ∀ X : Fin 6, ¬ schmitzNetwork.HasACR schmitzKinetics.rate X := by
    intro X hacr
    linarith [hlt_all X, hacr.2 x₁ hx₁ x₂ hx₂]
  have hv1 : equilibriaVariation schmitzNetwork schmitzKinetics.rate = 1 :=
    (equilibriaVariation_eq_one_iff schmitzNetwork schmitzKinetics.rate).mpr hno_acr
  have hm0 : schmitzNetwork.numACRSpecies schmitzKinetics.rate = 0 := by
    classical
    rw [ReactionNetwork.numACRSpecies_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro X _
    exact hno_acr X
  have hmono : schmitzNetwork.IsMonostationary schmitzKinetics.rate := by
    rintro ⟨y₁, hy₁, y₂, hy₂, hyne, hydiff⟩
    have hsum_eq : ∑ i : Fin 6, y₁ i = ∑ i : Fin 6, y₂ i := by
      rw [schmitzNetwork.stoichSubspace_def] at hydiff
      have h0 : ∑ i : Fin 6, (y₁ - y₂) i = 0 := by
        have hmem : ∀ w ∈ Submodule.span ℝ
            (ReactionNetwork.reactionVector '' (schmitzNetwork.reactions : Set _)),
            ∑ i : Fin 6, w i = 0 := by
          intro w hw
          induction hw using Submodule.span_induction with
          | mem u hu =>
            obtain ⟨r, hmem, rfl⟩ := hu
            simp only [schmitzNetwork, schmitzReactions, mem_coe, mem_insert, mem_singleton] at hmem
            rcases hmem with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [ReactionNetwork.reactionVector_apply, schmitzEdge, unit6]
          | zero => simp
          | add a b _ _ ha hb => simp [Finset.sum_add_distrib, ha, hb]
          | smul c a _ ha => simp [← Finset.mul_sum, ha]
        exact hmem _ hydiff
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, sub_eq_zero] at h0
      exact h0
    rcases lt_trichotomy (y₁ 0) (y₂ 0) with hlt | heq0 | hgt
    · have hsum_lt : ∑ i : Fin 6, y₁ i < ∑ i : Fin 6, y₂ i :=
        Finset.sum_lt_sum (fun i _ ↦ (hmono_coord hy₁ hy₂ hlt i).le)
          ⟨0, Finset.mem_univ 0, hlt⟩
      linarith
    · apply hyne
      obtain ⟨_, hf1, hf2, hf3, hf4, hf5⟩ := schmitz_speciesRate_coords y₁
      obtain ⟨_, hf1', hf2', hf3', hf4', hf5'⟩ := schmitz_speciesRate_coords y₂
      have h10 : schmitzNetwork.speciesRate schmitzKinetics.rate y₁ 1 = 0 := congrFun hy₁.2 1
      have h20 : schmitzNetwork.speciesRate schmitzKinetics.rate y₁ 2 = 0 := congrFun hy₁.2 2
      have h30 : schmitzNetwork.speciesRate schmitzKinetics.rate y₁ 3 = 0 := congrFun hy₁.2 3
      have h40 : schmitzNetwork.speciesRate schmitzKinetics.rate y₁ 4 = 0 := congrFun hy₁.2 4
      have h50 : schmitzNetwork.speciesRate schmitzKinetics.rate y₁ 5 = 0 := congrFun hy₁.2 5
      have h10' : schmitzNetwork.speciesRate schmitzKinetics.rate y₂ 1 = 0 := congrFun hy₂.2 1
      have h20' : schmitzNetwork.speciesRate schmitzKinetics.rate y₂ 2 = 0 := congrFun hy₂.2 2
      have h30' : schmitzNetwork.speciesRate schmitzKinetics.rate y₂ 3 = 0 := congrFun hy₂.2 3
      have h40' : schmitzNetwork.speciesRate schmitzKinetics.rate y₂ 4 = 0 := congrFun hy₂.2 4
      have h50' : schmitzNetwork.speciesRate schmitzKinetics.rate y₂ 5 = 0 := congrFun hy₂.2 5
      have hy3 : y₁ 3 = (y₁ 1 + y₁ 2) / 2 := by linarith
      have hy3' : y₂ 3 = (y₂ 1 + y₂ 2) / 2 := by linarith
      have hg_eq : schmitzG (y₁ 1) = y₁ 0 + (1 / 2 : ℝ) * y₁ 2 := by unfold schmitzG; linarith
      have hg_eq' : schmitzG (y₂ 1) = y₂ 0 + (1 / 2 : ℝ) * y₂ 2 := by unfold schmitzG; linarith
      have hh_eq : schmitzH (y₁ 2) = y₁ 0 + (3 / 2 : ℝ) * y₁ 1 := by unfold schmitzH; linarith
      have hh_eq' : schmitzH (y₂ 2) = y₂ 0 + (3 / 2 : ℝ) * y₂ 1 := by unfold schmitzH; linarith
      have hinv1 : Real.rpow (y₁ 1) (94 / 10 : ℝ) + Real.rpow (y₁ 2) (102 / 10 : ℝ) =
          2 * y₁ 0 := by
        unfold schmitzG at hg_eq
        unfold schmitzH at hh_eq
        linarith
      have hinv2 : Real.rpow (y₂ 1) (94 / 10 : ℝ) + Real.rpow (y₂ 2) (102 / 10 : ℝ) =
          2 * y₂ 0 := by
        unfold schmitzG at hg_eq'
        unfold schmitzH at hh_eq'
        linarith
      rw [heq0] at hg_eq hh_eq hinv1
      have heq1 : y₁ 1 = y₂ 1 := by
        rcases lt_trichotomy (y₁ 1) (y₂ 1) with h1 | h1 | h1
        · have hg_lt : schmitzG (y₁ 1) < schmitzG (y₂ 1) :=
            schmitzG_strictMono (hy₁.1 1).le (hy₂.1 1).le h1
          have hz_lt : y₁ 2 < y₂ 2 := by linarith
          have hp1 : Real.rpow (y₁ 1) (94 / 10 : ℝ) < Real.rpow (y₂ 1) (94 / 10 : ℝ) :=
            Real.rpow_lt_rpow (hy₁.1 1).le h1 (by norm_num)
          have hp2 : Real.rpow (y₁ 2) (102 / 10 : ℝ) ≤ Real.rpow (y₂ 2) (102 / 10 : ℝ) :=
            Real.rpow_le_rpow (hy₁.1 2).le hz_lt.le (by norm_num)
          linarith
        · exact h1
        · have hg_lt : schmitzG (y₂ 1) < schmitzG (y₁ 1) :=
            schmitzG_strictMono (hy₂.1 1).le (hy₁.1 1).le h1
          have hz_lt : y₂ 2 < y₁ 2 := by linarith
          have hp1 : Real.rpow (y₂ 1) (94 / 10 : ℝ) < Real.rpow (y₁ 1) (94 / 10 : ℝ) :=
            Real.rpow_lt_rpow (hy₂.1 1).le h1 (by norm_num)
          have hp2 : Real.rpow (y₂ 2) (102 / 10 : ℝ) ≤ Real.rpow (y₁ 2) (102 / 10 : ℝ) :=
            Real.rpow_le_rpow (hy₂.1 2).le hz_lt.le (by norm_num)
          linarith
      have heq2 : y₁ 2 = y₂ 2 := by
        have : schmitzG (y₁ 1) = schmitzG (y₂ 1) := by rw [heq1]
        linarith
      have heq3 : y₁ 3 = y₂ 3 := by linarith
      have heq4 : y₁ 4 = y₂ 4 := by
        have h4a : Real.rpow (y₁ 0) (36 / 100 : ℝ) - 2 * y₁ 4 = 0 := by linarith
        have h4b : Real.rpow (y₂ 0) (36 / 100 : ℝ) - 2 * y₂ 4 = 0 := by linarith
        rw [heq0] at h4a
        linarith
      have heq5 : y₁ 5 = y₂ 5 := by linarith
      ext i
      fin_cases i
      · exact heq0
      · exact heq1
      · exact heq2
      · exact heq3
      · exact heq4
      · exact heq5
    · have hsum_lt : ∑ i : Fin 6, y₂ i < ∑ i : Fin 6, y₁ i :=
        Finset.sum_lt_sum (fun i _ ↦ (hmono_coord hy₂ hy₁ hgt i).le)
          ⟨0, Finset.mem_univ 0, hgt⟩
      linarith
  exact ⟨hno_acr, hm0, hv1, by rw [hv1]; norm_num, hmono⟩

end SchmitzModel

/-! ### 2. Example 5.2.1: Anderies et al. Pre-Industrial Carbon Cycle Model -/

section AnderiesModel

/-- Helper stoichiometric vector in `Fin 3 → ℕ` for Example 5.2.1. -/
def andVec (a b c : ℕ) : Fin 3 → ℕ
  | 0 => a
  | 1 => b
  | 2 => c

/-- Reaction 1 of Example 5.2.1: `A₁ + 2A₂ → 2A₁ + A₂`. -/
def andR1 : (Fin 3 → ℕ) × (Fin 3 → ℕ) := (andVec 1 2 0, andVec 2 1 0)
/-- Reaction 2 of Example 5.2.1: `A₁ + A₂ → 2A₂`. -/
def andR2 : (Fin 3 → ℕ) × (Fin 3 → ℕ) := (andVec 1 1 0, andVec 0 2 0)
/-- Reaction 3 of Example 5.2.1: `A₂ → A₃`. -/
def andR3 : (Fin 3 → ℕ) × (Fin 3 → ℕ) := (andVec 0 1 0, andVec 0 0 1)
/-- Reaction 4 of Example 5.2.1: `A₃ → A₂`. -/
def andR4 : (Fin 3 → ℕ) × (Fin 3 → ℕ) := (andVec 0 0 1, andVec 0 1 0)

/-- Anderies et al.'s 3-species (`A₁, A₂, A₃`), 6-complex, 4-reaction pre-industrial carbon
cycle network (**Example 5.2.1**). -/
def anderiesNetwork : ReactionNetwork (Fin 3) where
  complexes := {andR1.1, andR1.2, andR2.1, andR2.2, andR3.1, andR3.2}
  reactions := {andR1, andR2, andR3, andR4}
  complexes_nonempty := ⟨andR1.1, by simp⟩
  reactions_subset := by
    rintro r hr; simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [andR1, andR2, andR3, andR4]
  loopless := by
    intro y _ hy; simp only [mem_insert, mem_singleton, Prod.ext_iff] at hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := congrFun (h1.symm.trans h2) 0; simp [andR1, andVec] at this
    · have := congrFun (h1.symm.trans h2) 0; simp [andR2, andVec] at this
    · have := congrFun (h1.symm.trans h2) 1; simp [andR3, andVec] at this
    · have := congrFun (h1.symm.trans h2) 1; simp [andR4, andVec] at this
  no_isolated := by
    intro y hy; simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨andR1.2, by simp, Or.inl (by simp)⟩
    · exact ⟨andR1.1, by simp, Or.inr (by simp)⟩
    · exact ⟨andR2.2, by simp, Or.inl (by simp)⟩
    · exact ⟨andR2.1, by simp, Or.inr (by simp)⟩
    · exact ⟨andR3.2, by simp, Or.inl (by simp)⟩
    · exact ⟨andR3.1, by simp, Or.inr (by simp)⟩

private lemma anderies_stoichSubspace_iff_sum_eq_zero (v : Fin 3 → ℝ) :
    v ∈ anderiesNetwork.stoichSubspace ↔ ∑ i : Fin 3, v i = 0 := by
  let sumZero3 : Submodule ℝ (Fin 3 → ℝ) :=
    { carrier := {w | ∑ i : Fin 3, w i = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change ∑ i : Fin 3, (a + b) i = 0
        change ∑ i : Fin 3, a i = 0 at ha
        change ∑ i : Fin 3, b i = 0 at hb
        simp only [Pi.add_apply, Finset.sum_add_distrib, ha, hb, add_zero]
      smul_mem' := fun c {a} ha ↦ by
        change ∑ i : Fin 3, (c • a) i = 0
        change ∑ i : Fin 3, a i = 0 at ha
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha, mul_zero] }
  have hstoich : anderiesNetwork.stoichSubspace = sumZero3 := by
    apply le_antisymm
    · rw [anderiesNetwork.stoichSubspace_def, Submodule.span_le]
      rintro _ ⟨r, hmem, rfl⟩
      simp only [anderiesNetwork, mem_coe, mem_insert, mem_singleton] at hmem
      change ∑ i : Fin 3, ReactionNetwork.reactionVector r i = 0
      rcases hmem with rfl | rfl | rfl | rfl <;>
        simp only [Fin.sum_univ_three, ReactionNetwork.reactionVector_apply,
          andR1, andR2, andR3, andR4, andVec, Nat.cast_zero, Nat.cast_one,
          Nat.cast_ofNat] <;>
        norm_num
    · intro w hw
      have hwsum : ∑ i : Fin 3, w i = 0 := hw
      have hdecomp : w =
          w 0 • ReactionNetwork.reactionVector andR1 +
          w 2 • ReactionNetwork.reactionVector andR3 := by
        ext i; fin_cases i <;>
          simp [Fin.sum_univ_three, ReactionNetwork.reactionVector_apply,
            andR1, andR3, andVec] at hwsum ⊢ <;>
          linarith
      rw [hdecomp]
      exact anderiesNetwork.stoichSubspace.add_mem
        (anderiesNetwork.stoichSubspace.smul_mem _
          (anderiesNetwork.reactionVector_mem_stoichSubspace (by simp [anderiesNetwork])))
        (anderiesNetwork.stoichSubspace.smul_mem _
          (anderiesNetwork.reactionVector_mem_stoichSubspace (by simp [anderiesNetwork])))
  rw [hstoich]
  rfl

/-- Structural numbers of `anderiesNetwork`: `m = 3`, `n = 6`, `r = 4`, and `rank = 2`
(conservative with `∑ i, v i = 0`). -/
theorem anderies_structural_numbers :
    anderiesNetwork.numSpecies = 3 ∧
    anderiesNetwork.numComplexes = 6 ∧
    anderiesNetwork.numReactions = 4 ∧
    anderiesNetwork.rank = 2 := by
  have hm : anderiesNetwork.numSpecies = 3 := by simp [anderiesNetwork]
  let cOfIdx : Fin 6 → (Fin 3 → ℕ)
    | 0 => andR1.1 | 1 => andR1.2 | 2 => andR2.1
    | 3 => andR2.2 | 4 => andR3.1 | 5 => andR3.2
  have hcOfIdx_inj : Function.Injective cOfIdx := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; have := congrFun h 0
         simp only [cOfIdx, andR1, andR2, andR3, andVec] at this; contradiction)
      | (exfalso; have := congrFun h 1
         simp only [cOfIdx, andR1, andR2, andR3, andVec] at this; contradiction)
  have hcOfIdx_img : Finset.univ.image cOfIdx = anderiesNetwork.complexes := by
    ext y
    simp only [anderiesNetwork, Finset.mem_image, Finset.mem_univ, true_and,
      mem_insert, mem_singleton, Fin.exists_fin_succ, Fin.isValue]
    simp [cOfIdx, eq_comm]
  have hn : anderiesNetwork.numComplexes = 6 := by
    rw [ReactionNetwork.numComplexes_def, ← hcOfIdx_img,
      Finset.card_image_of_injective _ hcOfIdx_inj, Finset.card_fin]
  let rOfIdx : Fin 4 → (Fin 3 → ℕ) × (Fin 3 → ℕ)
    | 0 => andR1 | 1 => andR2 | 2 => andR3 | 3 => andR4
  have hrOfIdx_inj : Function.Injective rOfIdx := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; have := congrFun (congrArg Prod.fst h) 0
         simp only [rOfIdx, andR1, andR2, andR3, andR4, andVec] at this; contradiction)
      | (exfalso; have := congrFun (congrArg Prod.fst h) 1
         simp only [rOfIdx, andR1, andR2, andR3, andR4, andVec] at this; contradiction)
  have hrOfIdx_img : Finset.univ.image rOfIdx = anderiesNetwork.reactions := by
    ext r
    simp only [anderiesNetwork, Finset.mem_image, Finset.mem_univ, true_and,
      mem_insert, mem_singleton, Fin.exists_fin_succ, Fin.isValue]
    simp [rOfIdx, eq_comm]
  have hr : anderiesNetwork.numReactions = 4 := by
    rw [ReactionNetwork.numReactions_def, ← hrOfIdx_img,
      Finset.card_image_of_injective _ hrOfIdx_inj, Finset.card_fin]
  have hrank : anderiesNetwork.rank = 2 := by
    rw [ReactionNetwork.rank_def]
    let e : ↥anderiesNetwork.stoichSubspace ≃ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun v i ↦ v.1 i.succ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun w ↦ ⟨Fin.cons (-∑ i : Fin 2, w i) w, by
          rw [anderies_stoichSubspace_iff_sum_eq_zero, Fin.sum_univ_succ]
          simp⟩
        left_inv := fun ⟨v, hv⟩ ↦ by
          apply Subtype.ext; ext k
          refine Fin.cases ?_ (fun i ↦ rfl) k
          have hv0 : ∑ i : Fin 3, v i = 0 := (anderies_stoichSubspace_iff_sum_eq_zero v).mp hv
          rw [Fin.sum_univ_succ] at hv0
          simp only [Fin.cons_zero]
          linarith
        right_inv := fun w ↦ by ext i; rfl }
    rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  exact ⟨hm, hn, hr, hrank⟩

/-- **Example 5.2.1 (Equilibria variation across the three Anderies regimes)**:
For any kinetics `K` on `anderiesNetwork` that is PLP with flux subspace
`P_E = span{(-1, R, R)}^⊥` (equivalently, `E_+(anderiesNetwork, K) =
{x > 0 | ∃ t : ℝ, x = (x₀ 0 * exp (-t), x₀ 1 * exp (R * t), x₀ 2 * exp (R * t))}`):
- if `R > 0` (`AND_>`), `v_+ = 1` and `(anderiesNetwork, K)` is multistationary;
- if `R = 0` (`AND_0`), `m_ACR = 2`, `v_+ = 1/3`, and `(anderiesNetwork, K)` is monostationary;
- if `R < 0` (`AND_<`), `v_+ = 1`. -/
theorem anderies_regime_analysis
    {K : (Fin 3 → ℝ) → ↥anderiesNetwork.reactions → ℝ}
    {x₀ : Fin 3 → ℝ} (hx₀ : ∀ i, 0 < x₀ i) (R : ℝ)
    (hchar : ∀ x : Fin 3 → ℝ,
      x ∈ anderiesNetwork.posEquilibria K ↔
        ∃ t : ℝ, x = fun i : Fin 3 ↦ match i with
          | 0 => x₀ 0 * Real.exp (-t)
          | 1 => x₀ 1 * Real.exp (R * t)
          | 2 => x₀ 2 * Real.exp (R * t)) :
    (0 < R →
      equilibriaVariation anderiesNetwork K = 1 ∧ anderiesNetwork.IsMultistationary K) ∧
    (R = 0 →
      anderiesNetwork.numACRSpecies K = 2 ∧
      equilibriaVariation anderiesNetwork K = 1 / 3 ∧
      anderiesNetwork.IsMonostationary K) ∧
    (R < 0 →
      equilibriaVariation anderiesNetwork K = 1) := by
  let pt : ℝ → Fin 3 → ℝ := fun t i ↦ match i with
    | 0 => x₀ 0 * Real.exp (-t)
    | 1 => x₀ 1 * Real.exp (R * t)
    | 2 => x₀ 2 * Real.exp (R * t)
  have hpt_mem : ∀ t : ℝ, pt t ∈ anderiesNetwork.posEquilibria K := fun t ↦
    (hchar (pt t)).mpr ⟨t, rfl⟩
  have hno_acr_of_ne : R ≠ 0 → equilibriaVariation anderiesNetwork K = 1 := by
    intro hR
    rw [equilibriaVariation_eq_one_iff]
    intro X hacr
    have heq := hacr.2 (pt 0) (hpt_mem 0) (pt 1) (hpt_mem 1)
    fin_cases X
    · dsimp [pt] at heq
      simp only [neg_zero, Real.exp_zero, mul_one] at heq
      have hexp : Real.exp (-1) = 1 := by
        apply mul_left_cancel₀ (hx₀ 0).ne'
        linarith
      have := Real.exp_injective (hexp.trans Real.exp_zero.symm)
      norm_num at this
    · dsimp [pt] at heq
      simp only [mul_zero, Real.exp_zero, mul_one] at heq
      have hexp : Real.exp R = 1 := by
        apply mul_left_cancel₀ (hx₀ 1).ne'
        linarith
      exact hR (Real.exp_injective (hexp.trans Real.exp_zero.symm))
    · dsimp [pt] at heq
      simp only [mul_zero, Real.exp_zero, mul_one] at heq
      have hexp : Real.exp R = 1 := by
        apply mul_left_cancel₀ (hx₀ 2).ne'
        linarith
      exact hR (Real.exp_injective (hexp.trans Real.exp_zero.symm))
  refine ⟨?_, ?_, ?_⟩
  · intro hR
    refine ⟨hno_acr_of_ne hR.ne', ?_⟩
    let φ : ℝ → ℝ := fun t ↦ x₀ 0 * Real.exp (-t) + (x₀ 1 + x₀ 2) * Real.exp (R * t)
    have hφ_cont : Continuous φ :=
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).add
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    let C : ℝ := φ 0 + 1
    have hφ0 : φ 0 < C := by dsimp [C]; linarith
    have hexp_ge : ∀ u : ℝ, 1 + u ≤ Real.exp u := fun u ↦ by linarith [Real.add_one_le_exp u]
    let t₁ : ℝ := -((C + 1) / x₀ 0)
    have ht₁_neg : t₁ < 0 := neg_lt_zero.mpr
      (div_pos (by dsimp [C, φ]; positivity [hx₀ 0, hx₀ 1, hx₀ 2]) (hx₀ 0))
    have hφ_t₁ : C < φ t₁ := by
      have h1 : 1 + (-t₁) ≤ Real.exp (-t₁) := hexp_ge (-t₁)
      have h2 : x₀ 0 * (-t₁) = C + 1 := by
        dsimp [t₁]; rw [neg_neg, mul_div_cancel₀ _ (hx₀ 0).ne']
      have h3 : 0 < (x₀ 1 + x₀ 2) * Real.exp (R * t₁) :=
        mul_pos (add_pos (hx₀ 1) (hx₀ 2)) (Real.exp_pos _)
      dsimp [φ]
      nlinarith [hx₀ 0]
    let t₂ : ℝ := (C + 1) / (R * (x₀ 1 + x₀ 2))
    have ht₂_pos : 0 < t₂ :=
      div_pos (by dsimp [C, φ]; positivity [hx₀ 0, hx₀ 1, hx₀ 2])
        (mul_pos hR (add_pos (hx₀ 1) (hx₀ 2)))
    have hφ_t₂ : C < φ t₂ := by
      have h1 : 1 + R * t₂ ≤ Real.exp (R * t₂) := hexp_ge (R * t₂)
      have h2 : (x₀ 1 + x₀ 2) * (R * t₂) = C + 1 := by
        dsimp [t₂]; field_simp [hR.ne', (add_pos (hx₀ 1) (hx₀ 2)).ne']
      have h3 : 0 < x₀ 0 * Real.exp (-t₂) := mul_pos (hx₀ 0) (Real.exp_pos _)
      dsimp [φ]
      nlinarith [add_pos (hx₀ 1) (hx₀ 2)]
    obtain ⟨s₁, hs₁Icc, hs₁⟩ :=
      intermediate_value_Icc' ht₁_neg.le hφ_cont.continuousOn ⟨hφ0.le, hφ_t₁.le⟩
    obtain ⟨s₂, hs₂Icc, hs₂⟩ :=
      intermediate_value_Icc ht₂_pos.le hφ_cont.continuousOn ⟨hφ0.le, hφ_t₂.le⟩
    have hs₁_lt_0 : s₁ < 0 := lt_of_le_of_ne hs₁Icc.2 fun h0 ↦ by rw [h0] at hs₁; linarith
    have hs₂_gt_0 : 0 < s₂ := lt_of_le_of_ne hs₂Icc.1 fun h0 ↦ by rw [← h0] at hs₂; linarith
    refine ⟨pt s₁, hpt_mem s₁, pt s₂, hpt_mem s₂, ?_, ?_⟩
    · intro heq
      have h1 := congrFun heq 0
      dsimp [pt] at h1
      have hexp := Real.exp_injective (mul_left_cancel₀ (hx₀ 0).ne' h1)
      linarith
    · rw [anderies_stoichSubspace_iff_sum_eq_zero]
      simp only [Fin.sum_univ_three, Pi.sub_apply, pt]
      dsimp [φ] at hs₁ hs₂
      linarith
  · rintro rfl
    have hacr0 : ¬ anderiesNetwork.HasACR K 0 := by
      intro hacr
      have heq := hacr.2 (pt 0) (hpt_mem 0) (pt 1) (hpt_mem 1)
      dsimp [pt] at heq
      simp only [neg_zero, Real.exp_zero, mul_one] at heq
      have hexp : Real.exp (-1) = 1 := by
        apply mul_left_cancel₀ (hx₀ 0).ne'
        linarith
      have := Real.exp_injective (hexp.trans Real.exp_zero.symm)
      norm_num at this
    have hacr1 : anderiesNetwork.HasACR K 1 := by
      refine ⟨⟨pt 0, hpt_mem 0⟩, fun x hx y hy ↦ ?_⟩
      obtain ⟨tx, rfl⟩ := (hchar x).mp hx
      obtain ⟨ty, rfl⟩ := (hchar y).mp hy
      simp
    have hacr2 : anderiesNetwork.HasACR K 2 := by
      refine ⟨⟨pt 0, hpt_mem 0⟩, fun x hx y hy ↦ ?_⟩
      obtain ⟨tx, rfl⟩ := (hchar x).mp hx
      obtain ⟨ty, rfl⟩ := (hchar y).mp hy
      simp
    have hm_acr : anderiesNetwork.numACRSpecies K = 2 := by
      classical
      rw [ReactionNetwork.numACRSpecies_def]
      have hfilt : (@Finset.filter (Fin 3) (fun X ↦ anderiesNetwork.HasACR K X)
          (Classical.decPred _) Finset.univ) = {1, 2} := by
        ext X
        rw [@Finset.mem_filter _ _ (Classical.decPred _)]
        fin_cases X
        · simpa using hacr0
        · simpa using hacr1
        · simpa using hacr2
      rw [hfilt]
      decide
    have hv : equilibriaVariation anderiesNetwork K = 1 / 3 := by
      rw [equilibriaVariation_def, hm_acr, anderies_structural_numbers.1]
      norm_num
    have hmono : anderiesNetwork.IsMonostationary K := by
      rintro ⟨x, hx, y, hy, hne, hydiff⟩
      obtain ⟨tx, rfl⟩ := (hchar x).mp hx
      obtain ⟨ty, rfl⟩ := (hchar y).mp hy
      have hsum_eq : ∑ i : Fin 3, (pt tx - pt ty) i = 0 :=
        (anderies_stoichSubspace_iff_sum_eq_zero _).mp hydiff
      simp only [Fin.sum_univ_three, Pi.sub_apply, pt, zero_mul, Real.exp_zero, mul_one] at hsum_eq
      have heq0 : x₀ 0 * Real.exp (-tx) = x₀ 0 * Real.exp (-ty) := by linarith
      have htx_ty : tx = ty := by
        have := Real.exp_injective (mul_left_cancel₀ (hx₀ 0).ne' heq0)
        linarith
      subst htx_ty
      exact hne rfl
    exact ⟨hm_acr, hv, hmono⟩
  · intro hR
    exact hno_acr_of_ne hR.ne

end AnderiesModel

end Papers.arxiv_2304_03611
