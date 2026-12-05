module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linsong Wei, Yuqi Xu, Weihua Yang, Yunxia
   Zhang, "A Characterization of $4$-Connected Graphs with no $ K_{3,3}+v $-Minor",
   arXiv:2310.12283, https://arxiv.org/abs/2310.12283. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12283.Gamma1Splits
public import Papers.arxiv_2310_12283.Gamma2Splits
public import Papers.arxiv_2310_12283.DoubleWheelHubSplits
public import Papers.arxiv_2310_12283.K6Splits
public import Papers.arxiv_2310_12283.C5SquareSplits
public import Papers.arxiv_2310_12283.ChainReduction

import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski

/-!
# Classification of $4$-Connected $(K_{3,3}+v)$-Minor-Free Graphs & Source Refutations

This module assembles the complete characterization of finite $4$-connected
$(K_{3,3}+v)$-minor-free simple graphs (Wei, Xu, Yang, and Zhang, `arXiv:2310.12283`, Section 1
`\label{thm1.2}` / Section 3) together with zero-`sorry`, standard-Lean-axiom disproofs of the
false literal statements in the source paper and joint non-vacuity witnesses:

1. **Basic $K_6$ facts (`isVertexConnected_four_completeGraph_fin6`,
   `not_isTopologicallyPlanar_completeGraph_fin6`, `not_isMinor_k33PlusV_completeGraph_fin6`,
   `inDoubleWheelClass_doubleWheel_four`)**: $4$-connectivity, non-planarity, and
   $(K_{3,3}+v)$-minor-freeness of $K_6$, plus membership of $DW_4$ in `InDoubleWheelClass`.
2. **Standard-Lean-axiom refutations (`not_literal_thm_1_1_with_gamma3`,
   `not_literal_thm_jia`, `not_literal_lem3_5`)**: explicit disproofs of the literal statement of
   Theorem 1.1 with $\Gamma_3$ (even for arbitrary $\mathcal{M}$), the literal
   converse of Theorem 2.3, and the literal claim of Lemma 3.5 regarding $\Gamma_3$.
3. **Intended-domain non-vacuity (`standing_hypotheses_nonvacuous`)**: joint inhabitation under
   standard Lean axioms of all $4$-connected $(K_{3,3}+v)$-minor-free classes and counterexamples.
4. **Sharp repaired main classification (`thm_1_1_classification_iff`)**: a finite $4$-connected
   simple graph is $(K_{3,3}+v)$-minor-free if and only if it is planar, belongs to
   `InDoubleWheelClass` or `InOddCycleSquareClass`, or is isomorphic to $L(K_{3,3})$, $K_6$,
   $K_6 \setminus e$, $\Gamma_1$, or $\Gamma_2$.

## Source correspondence

Corresponds to `\label{thm1.2}` (referred to as Theorem 1.1 in Section 3) of `arXiv:2310.12283`
(`A_characterization_of_4-connected_graphs_with_no_K3,3+v-minor.tex`).

## Formalization notes

* `\label{thm1.2}` falsely includes $\Gamma_3$ (`isMinor_k33PlusV_gamma3`), lists the undefined
  class $\mathcal{M}$, and redundantly lists $DW_4 \in \mathcal{DW}$. Disproved in
  `not_literal_thm_1_1_with_gamma3` and repaired in `thm_1_1_classification_iff`.
* `\label{thm:jia}` omits $(K_{3,3}+v)$-minor-freeness on repeated $4$-splits of $C_5^2$; disproved
  in `not_literal_thm_jia`.
* `\label{lem3.5}` falsely lists $\Gamma_3$ as $(K_{3,3}+v)$-minor-free; disproved in
  `not_literal_lem3_5`.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_12283

open SimpleGraph

/-! ### 1. Basic $K_6$ Properties and $DW_4$ Class Membership -/

/-- `completeGraph (Fin 6)` ($K_6$) is $4$-vertex-connected. -/
theorem isVertexConnected_four_completeGraph_fin6 :
    (completeGraph (Fin 6)).IsVertexConnected 4 := by
  rw [isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; norm_cast,
    fun _ _ ⟨u, _⟩ ⟨v, _⟩ ↦ ?_⟩
  by_cases huv : u = v
  · exact huv ▸ Reachable.refl _
  · exact Adj.reachable huv

/-- `completeGraph (Fin 6)` ($K_6$) is not topologically planar since it contains $K_5$. -/
theorem not_isTopologicallyPlanar_completeGraph_fin6 :
    ¬ (completeGraph (Fin 6)).IsTopologicallyPlanar := by
  intro hplan
  let f : Copy (completeGraph (Fin 5)) (completeGraph (Fin 6)) :=
    { toHom :=
        { toFun := Fin.castSucc
          map_rel' := fun {u v} huv ↦ Fin.castSucc_injective 5 |>.ne huv }
      injective' := Fin.castSucc_injective 5 }
  exact not_isTopologicallyPlanar_completeGraph_fin5 (Copy.isTopologicallyPlanar f hplan)

/-- `completeGraph (Fin 6)` ($K_6$) is $(K_{3,3}+v)$-minor-free by vertex cardinality (`6 < 7`). -/
theorem not_isMinor_k33PlusV_completeGraph_fin6 :
    ¬ IsMinor k33PlusV (completeGraph (Fin 6)) :=
  fun h ↦ absurd h.card_le (by decide)

/-- `doubleWheel 4` already belongs to `InDoubleWheelClass`. -/
theorem inDoubleWheelClass_doubleWheel_four : InDoubleWheelClass (doubleWheel 4) :=
  inDoubleWheelClass_iff.mpr ⟨4, by decide, ⟨Iso.refl⟩⟩

/-! ### 2. Refutations of False Literal Statements in `arXiv:2310.12283` -/

universe u

/-- Refutation (under standard Lean axioms) of the literal biconditional `\label{thm1.2}`
containing `gamma3`: for every graph predicate `M`, the `4`-connected finite graph `gamma3`
matches the right-hand disjunction (`Nonempty (H ≃g gamma3)`) yet contains `k33PlusV` as a
minor (`isMinor_k33PlusV_gamma3`). -/
theorem not_literal_thm_1_1_with_gamma3 :
    ¬ ∃ M : ∀ {W : Type u} [Finite W], SimpleGraph W → Prop,
      ∀ {W : Type u} [Finite W] (H : SimpleGraph W), H.IsVertexConnected 4 →
        (¬ IsMinor k33PlusV H ↔
          H.IsTopologicallyPlanar ∨ InDoubleWheelClass H ∨ InOddCycleSquareClass H ∨
            M H ∨ Nonempty (H ≃g (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph) ∨
            Nonempty (H ≃g completeGraph (Fin 6)) ∨ Nonempty (H ≃g k6MinusEdge) ∨
            Nonempty (H ≃g doubleWheel 4) ∨ Nonempty (H ≃g gamma1) ∨
            Nonempty (H ≃g gamma2) ∨ Nonempty (H ≃g gamma3)) := by
  rintro ⟨_, hthm⟩
  let H : SimpleGraph (ULift.{u} (Fin 8)) := gamma3.comap Equiv.ulift.toFun
  let e : H ≃g gamma3 := { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
  have h4 : H.IsVertexConnected 4 := e.isVertexConnected_iff.mp isVertexConnected_four_gamma3
  have hfree : ¬ IsMinor k33PlusV H :=
    (hthm H h4).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr ⟨e⟩))))))))))
  exact hfree ((Iso.isMinor_congr_right e).mpr isMinor_k33PlusV_gamma3)

/-- Refutation (under standard Lean axioms) of the literal biconditional `\label{thm:jia}`
omitting `(K_{3,3}+v)`-minor-freeness on repeated $4$-splits of $C_5^2$: `completeGraph (Fin 7)` is
a $4$-connected repeated $4$-split of `cyclePowerGraph 5 2` containing `k33PlusV` as a minor. -/
theorem not_literal_thm_jia :
    ¬ ∀ {W : Type u} [Finite W] (H : SimpleGraph W), H.IsVertexConnected 4 →
      (¬ IsMinor k33PlusV H ↔
        H.IsTopologicallyPlanar ∨ InOddCycleSquareClass H ∨
          Nonempty (H ≃g (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph) ∨
          (cyclePowerGraph 5 2).IsRepeatedFourSplit H) := by
  intro hthm
  let H : SimpleGraph (ULift.{u} (Fin 7)) := (completeGraph (Fin 7)).comap Equiv.ulift.toFun
  let e : H ≃g completeGraph (Fin 7) := { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
  obtain ⟨h4k, hrep, hmin⟩ :=
    isVertexConnected_four_and_isRepeatedFourSplit_and_isMinor_k33PlusV_completeGraph_fin7
  have h4 : H.IsVertexConnected 4 := e.isVertexConnected_iff.mp h4k
  have hrepH : (cyclePowerGraph 5 2).IsRepeatedFourSplit H :=
    (Iso.isRepeatedFourSplit_congr (Iso.refl : cyclePowerGraph 5 2 ≃g _) e).mpr hrep
  have hfree : ¬ IsMinor k33PlusV H := (hthm H h4).mpr (Or.inr (Or.inr (Or.inr hrepH)))
  exact hfree ((Iso.isMinor_congr_right e).mpr hmin)

/-- Refutation (under standard Lean axioms) of the literal statement `\label{lem3.5}` claiming
`gamma3` is $(K_{3,3}+v)$-minor-free among $4$-splits of the degree-$6$ vertex of `gamma1`. -/
theorem not_literal_lem3_5 :
    ¬ ∀ {W : Type u} [Finite W] (H : SimpleGraph W) {v : Fin 7},
      (gamma1.neighborSet v).ncard = 6 →
      gamma1.IsFourSplitAt v H →
      (¬ IsMinor k33PlusV H ↔ Nonempty (H ≃g gamma2) ∨ Nonempty (H ≃g gamma3)) := by
  intro hlem
  let H : SimpleGraph (ULift.{u} (Fin 8)) := gamma3.comap Equiv.ulift.toFun
  let e : H ≃g gamma3 := { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
  obtain ⟨_, hsplit, hmin⟩ := isVertexConnected_four_and_isFourSplitAt_and_isMinor_k33PlusV_gamma3
  have hdeg3 : (gamma1.neighborSet 3).ncard = 6 := by
    rw [← gamma1.coe_neighborFinset 3, Set.ncard_coe_finset]; decide
  have hsplitH : gamma1.IsFourSplitAt 3 H :=
    (Iso.isFourSplitAt_iff (Iso.refl : gamma1 ≃g gamma1) e.symm 3).mp hsplit
  have hfree : ¬ IsMinor k33PlusV H := (hlem H hdeg3 hsplitH).mpr (Or.inr ⟨e⟩)
  exact hfree ((Iso.isMinor_congr_right e).mpr hmin)

/-! ### 3. Standing-Hypothesis Non-Vacuity Witnesses (Standard Lean Axioms) -/

/-- Joint non-vacuity theorem under standard Lean axioms showing that every standing hypothesis
and every graph class / exceptional witness in the characterization and refutations is inhabited by
genuine non-degenerate finite $4$-connected graphs. -/
theorem standing_hypotheses_nonvacuous :
    ((cyclePowerGraph 5 2).IsVertexConnected 4 ∧
      InOddCycleSquareClass (cyclePowerGraph 5 2) ∧
      ¬ IsMinor k33PlusV (cyclePowerGraph 5 2)) ∧
    ((cyclePowerGraph 6 2).IsVertexConnected 4 ∧
      (cyclePowerGraph 6 2).IsTopologicallyPlanar ∧
      InEvenCycleSquareClass (cyclePowerGraph 6 2) ∧
      ¬ IsMinor k33PlusV (cyclePowerGraph 6 2)) ∧
    ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph.IsVertexConnected 4 ∧
      InCubicCycFourLineGraphClass (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ∧
      ¬ IsMinor k33PlusV (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph) ∧
    ((doubleWheel 4).IsVertexConnected 4 ∧
      InDoubleWheelClass (doubleWheel 4) ∧
      ¬ IsMinor k33PlusV (doubleWheel 4)) ∧
    ((doubleWheel 5).IsVertexConnected 4 ∧
      InDoubleWheelClass (doubleWheel 5) ∧
      ¬ IsMinor k33PlusV (doubleWheel 5)) ∧
    ((completeGraph (Fin 6)).IsVertexConnected 4 ∧
      ¬ (completeGraph (Fin 6)).IsTopologicallyPlanar ∧
      ¬ IsMinor k33PlusV (completeGraph (Fin 6))) ∧
    (k6MinusEdge.IsVertexConnected 4 ∧
      ¬ k6MinusEdge.IsTopologicallyPlanar ∧
      ¬ IsMinor k33PlusV k6MinusEdge) ∧
    (gamma1.IsVertexConnected 4 ∧
      ¬ gamma1.IsTopologicallyPlanar ∧
      ¬ IsMinor k33PlusV gamma1) ∧
    (gamma2.IsVertexConnected 4 ∧
      ¬ gamma2.IsTopologicallyPlanar ∧
      ¬ IsMinor k33PlusV gamma2) ∧
    (gamma3.IsVertexConnected 4 ∧
      gamma1.IsFourSplitAt 3 gamma3 ∧
      IsMinor k33PlusV gamma3 ∧
      gamma2 < gamma3) ∧
    ((completeGraph (Fin 7)).IsVertexConnected 4 ∧
      (cyclePowerGraph 5 2).IsRepeatedFourSplit (completeGraph (Fin 7)) ∧
      IsMinor k33PlusV (completeGraph (Fin 7))) := by
  refine ⟨⟨isVertexConnected_four_cyclePowerGraph_two (by decide),
      inOddCycleSquareClass_iff.mpr ⟨2, le_rfl, ⟨Iso.refl⟩⟩,
      not_isMinor_k33PlusV_cyclePowerGraph (by decide)⟩,
    ⟨isVertexConnected_four_cyclePowerGraph_six_two,
      isTopologicallyPlanar_cyclePowerGraph_six_two,
      inEvenCycleSquareClass_iff.mpr ⟨3, le_rfl, ⟨Iso.refl⟩⟩,
      not_isMinor_k33PlusV_cyclePowerGraph (by decide)⟩,
    ⟨not_isFourConnectedChain_lineGraph_completeBipartiteGraph_fin3.1,
      inCubicCycFourLineGraphClass_iff.mpr (by
        let R : SimpleGraph (Fin 6) :=
          (completeBipartiteGraph (Fin 3) (Fin 3)).comap (finSumFinEquiv (m := 3) (n := 3)).symm
        let eR : R ≃g completeBipartiteGraph (Fin 3) (Fin 3) :=
          { toEquiv := (finSumFinEquiv (m := 3) (n := 3)).symm, map_rel_iff' := Iff.rfl }
        refine ⟨6, R, fun w ↦ ?_,
          (Iso.isCyclicallyFourConnected_iff eR).mpr
            isCyclicallyFourConnected_completeBipartiteGraph_fin3,
          ⟨eR.symm.lineGraph⟩⟩
        have himg : eR '' R.neighborSet w =
            (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (eR w) := by
          ext y; constructor
          · rintro ⟨x, hx, rfl⟩; exact eR.map_rel_iff.mpr hx
          · intro hy
            exact ⟨eR.symm y, by simpa using eR.symm.map_rel_iff.mpr hy, eR.apply_symm_apply y⟩
        rw [← Set.ncard_image_of_injective _ eR.injective, himg]
        rcases eR w with i | j
        · have hset : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (.inl i) =
              Sum.inr '' (Set.univ : Set (Fin 3)) := by ext x; rcases x with a | b <;> simp
          rw [hset, Set.ncard_image_of_injective _ Sum.inr_injective]; simp
        · have hset : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (.inr j) =
              Sum.inl '' (Set.univ : Set (Fin 3)) := by ext x; rcases x with a | b <;> simp
          rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective]; simp),
      not_isMinor_k33PlusV_lineGraph_completeBipartiteGraph_fin3⟩,
    ⟨isVertexConnected_four_doubleWheel (by decide), inDoubleWheelClass_doubleWheel_four,
      not_isMinor_k33PlusV_doubleWheel 4⟩,
    ⟨isVertexConnected_four_doubleWheel (by decide),
      inDoubleWheelClass_iff.mpr ⟨5, by decide, ⟨Iso.refl⟩⟩,
      not_isMinor_k33PlusV_doubleWheel 5⟩,
    ⟨isVertexConnected_four_completeGraph_fin6, not_isTopologicallyPlanar_completeGraph_fin6,
      not_isMinor_k33PlusV_completeGraph_fin6⟩,
    ⟨isVertexConnected_four_k6MinusEdge, not_isTopologicallyPlanar_k6MinusEdge,
      not_isMinor_k33PlusV_k6MinusEdge⟩,
    ⟨isVertexConnected_four_gamma1, not_isTopologicallyPlanar_gamma1, not_isMinor_k33PlusV_gamma1⟩,
    ⟨isVertexConnected_four_gamma2, not_isTopologicallyPlanar_gamma2, not_isMinor_k33PlusV_gamma2⟩,
    ⟨isVertexConnected_four_and_isFourSplitAt_and_isMinor_k33PlusV_gamma3.1,
      isVertexConnected_four_and_isFourSplitAt_and_isMinor_k33PlusV_gamma3.2.1,
      isVertexConnected_four_and_isFourSplitAt_and_isMinor_k33PlusV_gamma3.2.2,
      gamma2_lt_gamma3⟩,
    isVertexConnected_four_and_isRepeatedFourSplit_and_isMinor_k33PlusV_completeGraph_fin7⟩

/-! ### 4. Sharp Repaired Main Classification (Theorem 1.1 / `\label{thm1.2}`) -/

/-- Sharp repaired classification of finite $4$-connected $(K_{3,3}+v)$-minor-free simple graphs
(`\label{thm1.2}` / Theorem 1.1 of Wei, Xu, Yang, and Zhang, `arXiv:2310.12283`): a finite
$4$-vertex-connected simple graph `G` is $(K_{3,3}+v)$-minor-free if and only if `G` is
topologically planar, belongs to `InDoubleWheelClass` ($DW_n$ for $n \ge 3$) or
`InOddCycleSquareClass` ($C_{2k+1}^2$ for $k \ge 2$), or is isomorphic to `L(K_{3,3})`,
`completeGraph (Fin 6)`, `k6MinusEdge`, `gamma1`, or `gamma2` (removing the erroneous $\Gamma_3$,
undefined $\mathcal{M}$, and redundant $DW_4$ present in the source wording). -/
theorem thm_1_1_classification_iff {V : Type u} [Finite V] {G : SimpleGraph V}
    (h4 : G.IsVertexConnected 4) :
    ¬ IsMinor k33PlusV G ↔
      G.IsTopologicallyPlanar ∨ InDoubleWheelClass G ∨ InOddCycleSquareClass G ∨
        Nonempty (G ≃g (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph) ∨
        Nonempty (G ≃g completeGraph (Fin 6)) ∨ Nonempty (G ≃g k6MinusEdge) ∨
        Nonempty (G ≃g gamma1) ∨ Nonempty (G ≃g gamma2) := by
  refine ⟨fun hfree ↦ ?_, fun hclass ↦ ?_⟩
  · rcases thm_jia_forward h4 hfree with hplan | hOdd | hL | hrep
    · exact Or.inl hplan
    · exact Or.inr (Or.inr (Or.inl hOdd))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hL)))
    · have hinv :
          Nonempty (G ≃g cyclePowerGraph 5 2) ∨ InDoubleWheelClass G ∨
            Nonempty (G ≃g completeGraph (Fin 6)) ∨ Nonempty (G ≃g k6MinusEdge) ∨
            Nonempty (G ≃g gamma1) ∨ Nonempty (G ≃g gamma2) := by
        refine IsRepeatedFourSplit.step_induction hrep
          (P := fun Y (F : SimpleGraph Y) ↦
            ¬ IsMinor k33PlusV F →
              Nonempty (F ≃g cyclePowerGraph 5 2) ∨ InDoubleWheelClass F ∨
                Nonempty (F ≃g completeGraph (Fin 6)) ∨ Nonempty (F ≃g k6MinusEdge) ∨
                Nonempty (F ≃g gamma1) ∨ Nonempty (F ≃g gamma2))
          (fun _ _ ⟨e⟩ _ ↦ Or.inl ⟨e.symm⟩)
          (fun _ _ F₁ F₂ _ hsplit ih hfree2 ↦ ?_) hfree
        have hfree1 : ¬ IsMinor k33PlusV F₁ := fun hm ↦ hfree2 (hm.trans hsplit.isMinor)
        have hc5 : ∀ {e : F₁ ≃g cyclePowerGraph 5 2},
            Nonempty (F₂ ≃g completeGraph (Fin 6)) ∨ Nonempty (F₂ ≃g k6MinusEdge) ∨
              InDoubleWheelClass F₂ := fun {e} ↦ by
          rcases lem2_1_isFourSplit_cyclePowerFive_iff.mp
              ((Iso.isFourSplit_iff e (Iso.refl : F₂ ≃g F₂)).mp hsplit) with hK6 | hK6e | hDW4
          · exact Or.inl hK6
          · exact Or.inr (Or.inl hK6e)
          · exact Or.inr (Or.inr (inDoubleWheelClass_iff.mpr ⟨4, by decide, hDW4⟩))
        rcases ih hfree1 with ⟨⟨e1⟩⟩ | hDW | ⟨⟨e1⟩⟩ | ⟨⟨e1⟩⟩ | ⟨⟨e1⟩⟩ | ⟨⟨e1⟩⟩
        · rcases @hc5 e1 with hK6 | hK6e | hDW
          · exact Or.inr (Or.inr (Or.inl hK6))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hK6e)))
          · exact Or.inr (Or.inl hDW)
        · obtain ⟨n, hn3, ⟨e1⟩⟩ := inDoubleWheelClass_iff.mp hDW
          have hdw_split : (doubleWheel n).IsFourSplit F₂ :=
            (Iso.isFourSplit_iff e1 (Iso.refl : F₂ ≃g F₂)).mp hsplit
          rcases lt_trichotomy n 4 with hn_lt | rfl | hn_gt
          · have hn_eq : n = 3 := by omega
            subst hn_eq
            let e_c5 : F₁ ≃g cyclePowerGraph 5 2 :=
              e1.trans (doubleWheelThreeIso.trans cyclePowerFiveIso.symm)
            rcases @hc5 e_c5 with hK6 | hK6e | hDW'
            · exact Or.inr (Or.inr (Or.inl hK6))
            · exact Or.inr (Or.inr (Or.inr (Or.inl hK6e)))
            · exact Or.inr (Or.inl hDW')
          · obtain ⟨v, hv⟩ := isFourSplit_iff.mp hdw_split
            rcases v with i | b
            · have hdeg : ((doubleWheel 4).neighborSet (.inl i)).ncard = 4 :=
                ncard_neighborSet_doubleWheel_inl (by decide) i
              have hiso5 := (lem3_16_isFourSplitAt_doubleWheel_four_deg_four_iff hdeg).mp
                ⟨hv, hfree2⟩
              exact Or.inr (Or.inl (inDoubleWheelClass_iff.mpr ⟨5, by decide, hiso5⟩))
            · have hdeg : ((doubleWheel 4).neighborSet (.inr b)).ncard = 5 :=
                ncard_neighborSet_doubleWheel_inr 4 b
              have hisog1 := (lem3_2_isFourSplitAt_doubleWheel_four_deg_five_iff hdeg).mp
                ⟨hv, hfree2⟩
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hisog1))))
          · have hison := (isFourSplit_doubleWheel_not_isMinor_k33PlusV_iff (by omega)).mp
              ⟨hdw_split, hfree2⟩
            exact Or.inr (Or.inl (inDoubleWheelClass_iff.mpr ⟨n + 1, by omega, hison⟩))
        · exact (hfree2 (lem3_15_isMinor_k33PlusV_of_isFourSplit_completeGraph_fin6
            ((Iso.isFourSplit_iff e1 (Iso.refl : F₂ ≃g F₂)).mp hsplit))).elim
        · exact (hfree2 (lem3_14_isMinor_k33PlusV_of_isFourSplit_k6MinusEdge
            ((Iso.isFourSplit_iff e1 (Iso.refl : F₂ ≃g F₂)).mp hsplit))).elim
        · obtain ⟨v, hv⟩ := isFourSplit_iff.mp
            ((Iso.isFourSplit_iff e1 (Iso.refl : F₂ ≃g F₂)).mp hsplit)
          by_cases hv3 : v = 3
          · subst hv3
            have hdeg : (gamma1.neighborSet 3).ncard = 6 := by
              rw [← gamma1.coe_neighborFinset 3, Set.ncard_coe_finset]; decide
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ((lem3_5_isFourSplitAt_gamma1_deg_six_iff hdeg).mp ⟨hv, hfree2⟩)))))
          · have hdeg : (gamma1.neighborSet v).ncard = 4 := by
              rw [← gamma1.coe_neighborFinset v, Set.ncard_coe_finset]
              clear hv; revert v hv3; decide
            exact (hfree2 (lem3_3_isMinor_k33PlusV_of_isFourSplitAt_gamma1_deg_four hdeg hv)).elim
        · exact (hfree2 (lem3_6_isMinor_k33PlusV_of_isFourSplit_gamma2
            ((Iso.isFourSplit_iff e1 (Iso.refl : F₂ ≃g F₂)).mp hsplit))).elim
      rcases hinv with ⟨⟨e⟩⟩ | hDW | hK6 | hK6e | hG1 | hG2
      · exact Or.inr (Or.inr (Or.inl (inOddCycleSquareClass_iff.mpr ⟨2, le_rfl, ⟨e⟩⟩)))
      · exact Or.inr (Or.inl hDW)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hK6))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hK6e)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hG1))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hG2))))))
  · rcases hclass with hplan | hDW | hOdd | hL | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact thm_jia_converse_three (Or.inl hplan)
    · obtain ⟨n, _, ⟨e⟩⟩ := inDoubleWheelClass_iff.mp hDW
      exact fun hmin ↦ not_isMinor_k33PlusV_doubleWheel n ((Iso.isMinor_congr_right e).mp hmin)
    · exact thm_jia_converse_three (Or.inr (Or.inl hOdd))
    · exact thm_jia_converse_three (Or.inr (Or.inr hL))
    · exact fun hmin ↦ not_isMinor_k33PlusV_completeGraph_fin6
        ((Iso.isMinor_congr_right e).mp hmin)
    · exact fun hmin ↦ not_isMinor_k33PlusV_k6MinusEdge ((Iso.isMinor_congr_right e).mp hmin)
    · exact fun hmin ↦ not_isMinor_k33PlusV_gamma1 ((Iso.isMinor_congr_right e).mp hmin)
    · exact fun hmin ↦ not_isMinor_k33PlusV_gamma2 ((Iso.isMinor_congr_right e).mp hmin)

end Papers.arxiv_2310_12283
