module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Grasegger, Jan Legerský, "Flexibility
   and rigidity of frameworks consisting of triangles and parallelograms", arXiv:2305.01570v2,
   https://arxiv.org/abs/2305.01570, DOI: https://doi.org/10.1016/j.comgeo.2023.102055. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01570.Defs
public import Papers.arxiv_2305_01570.PFrameworks

/-!
# Counterexamples for Braced P-Frameworks on the 3-Cube $Q_3$

This file constructs two explicit braced P-frameworks on the 3-cube $Q_3$ under standard Lean
axioms:

* `counterexample_lem_zeroSumPframework`: A braced P-framework `(G, G', ρ)` on $Q_3$ with two
  braces creating an induced trapezoid 4-cycle, showing that a braced P-framework need not be a
  parallelogram placement of `G` and therefore need not be walk-independent as literally stated in
  Lemma 1.17.
* `counterexample_bracedPFramework_collinear_triangle`: A braced P-framework `(G, G', ρ)` on $Q_3$
  with three braces forming a collinear 3-cycle, refuting the claim in the proof of Corollary 1.18
  that every 3-cycle of a braced P-framework lies inside a braced 4-cycle.
-/

public section

open scoped EuclideanGeometry InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_01570

section Counterexamples

private abbrev Cube3 := Fin 2 × Fin 2 × Fin 2
private def cube3Coord (p : Cube3) : Fin 3 → Fin 2 | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
private def cube3Flip : Fin 3 → Cube3 → Cube3
  | 0, (a, b, c) => (1 - a, b, c) | 1, (a, b, c) => (a, 1 - b, c) | 2, (a, b, c) => (a, b, 1 - c)
private theorem cube3Flip_invol (i : Fin 3) (p : Cube3) : cube3Flip i (cube3Flip i p) = p := by
  rcases p with ⟨a, b, c⟩; fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
private theorem cube3Flip_comm (i j : Fin 3) (p : Cube3) :
    cube3Flip i (cube3Flip j p) = cube3Flip j (cube3Flip i p) := by
  rcases p with ⟨a, b, c⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
private theorem cube3Flip_ne (i : Fin 3) (p : Cube3) : cube3Flip i p ≠ p := by
  rcases p with ⟨a, b, c⟩; fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
private theorem cube3Flip_inj_dir {i j : Fin 3} {p : Cube3} (h : cube3Flip i p = cube3Flip j p) :
    i = j := by
  rcases p with ⟨a, b, c⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp_all [cube3Flip]
private theorem cube3Coord_flip_ne {i j : Fin 3} (hij : i ≠ j) (p : Cube3) :
    cube3Coord (cube3Flip j p) i = cube3Coord p i := by
  rcases p with ⟨a, b, c⟩; fin_cases i <;> fin_cases j <;> simp_all [cube3Coord, cube3Flip]
private theorem cube3Coord_flip_self (i : Fin 3) (p : Cube3) :
    cube3Coord (cube3Flip i p) i ≠ cube3Coord p i := by
  rcases p with ⟨a, b, c⟩; fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private def cube3Graph : SimpleGraph Cube3 where
  Adj u v := ∃ i : Fin 3, v = cube3Flip i u
  symm := ⟨by rintro u v ⟨i, rfl⟩; exact ⟨i, (cube3Flip_invol i u).symm⟩⟩
  loopless := ⟨by rintro u ⟨i, h⟩; exact cube3Flip_ne i u h.symm⟩

private theorem cube3Graph_connected : cube3Graph.Connected := by
  have h0 : ∀ p : Cube3, cube3Graph.Reachable (0, 0, 0) p := fun ⟨a, b, c⟩ ↦
    (show cube3Graph.Reachable (0, 0, 0) (a, 0, 0) by
      fin_cases a; exacts [.refl _, SimpleGraph.Adj.reachable ⟨0, by decide⟩]).trans
    ((show cube3Graph.Reachable (a, 0, 0) (a, b, 0) by
      fin_cases b; exacts [.refl _, SimpleGraph.Adj.reachable ⟨1, by fin_cases a <;> decide⟩]).trans
    (show cube3Graph.Reachable (a, b, 0) (a, b, c) by
      fin_cases c; exacts [.refl _,
        SimpleGraph.Adj.reachable ⟨2, by fin_cases a <;> fin_cases b <;> decide⟩]))
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

private def cube3Placement (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (p : Cube3) :
    EuclideanSpace ℝ (Fin 2) :=
  (p.1 : ℝ) • v 0 + (p.2.1 : ℝ) • v 1 + (p.2.2 : ℝ) • v 2
private theorem cube3Placement_flip_sub (v : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (i : Fin 3) (p : Cube3) :
    cube3Placement v (cube3Flip i p) - cube3Placement v p =
      (if cube3Coord p i = 0 then (1 : ℝ) else -1) • v i := by
  rcases p with ⟨a, b, c⟩
  fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [cube3Placement, cube3Flip, cube3Coord]

private theorem cube3_fourCycle_dirs {u v w z : Cube3} (h4 : IsFourCycle cube3Graph u v w z) :
    ∃ i j : Fin 3, i ≠ j ∧ v = cube3Flip i u ∧ w = cube3Flip j v ∧
      z = cube3Flip i w ∧ u = cube3Flip j z := by
  rcases (isFourCycle_def cube3Graph u v w z ▸ h4) with
    ⟨huw, hvz, ⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩, ⟨l, hu⟩⟩
  have hij : i ≠ j := by rintro rfl; rw [cube3Flip_invol] at huw; exact huw rfl
  have hjk : j ≠ k := by rintro rfl; rw [cube3Flip_invol] at hvz; exact hvz rfl
  have hki : k = i := by
    by_contra hki'
    have hc1 : cube3Coord (cube3Flip k (cube3Flip j (cube3Flip i u))) i ≠ cube3Coord u i := by
      rw [cube3Coord_flip_ne (Ne.symm hki'), cube3Coord_flip_ne hij]
      exact cube3Coord_flip_self i u
    have hc2 : cube3Coord (cube3Flip k (cube3Flip j (cube3Flip i u))) k ≠ cube3Coord u k := by
      rw [← show cube3Coord (cube3Flip j (cube3Flip i u)) k = cube3Coord u k by
        rw [cube3Coord_flip_ne hjk.symm, cube3Coord_flip_ne hki']]; exact cube3Coord_flip_self k _
    by_cases hli : l = i
    · have := congrArg (fun p ↦ cube3Coord p k) hu
      rw [hli, cube3Coord_flip_ne hki'] at this; exact hc2 this.symm
    · have := congrArg (fun p ↦ cube3Coord p i) hu
      rw [cube3Coord_flip_ne (Ne.symm hli)] at this; exact hc1 this.symm
  subst k
  have hlj : l = j := by
    rw [show cube3Flip i (cube3Flip j (cube3Flip i u)) = cube3Flip j u by
      rw [cube3Flip_comm j i, ← cube3Flip_comm i i, cube3Flip_invol]] at hu
    exact cube3Flip_inj_dir (show cube3Flip l (cube3Flip j u) = cube3Flip j (cube3Flip j u) by
      rw [cube3Flip_invol]; exact hu.symm)
  subst l; exact ⟨i, j, hij, rfl, rfl, rfl, hu⟩

private theorem cube3_ribbonRel_iff {u₁ u₂ : Cube3} {i₁ i₂ : Fin 3} :
    RibbonRel cube3Graph
      ⟨s(u₁, cube3Flip i₁ u₁), cube3Graph.mem_edgeSet.mpr ⟨i₁, rfl⟩⟩
      ⟨s(u₂, cube3Flip i₂ u₂), cube3Graph.mem_edgeSet.mpr ⟨i₂, rfl⟩⟩ ↔ i₁ = i₂ := by
  constructor
  · intro hrel
    have hedge_dir : ∀ {a b : Cube3} {j₁ j₂ : Fin 3},
        s(a, cube3Flip j₁ a) = s(b, cube3Flip j₂ b) → j₁ = j₂ := by
      intro a b j₁ j₂ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · exact cube3Flip_inj_dir h2
      · have := congrArg (cube3Flip j₁) h2; rw [cube3Flip_invol] at this
        exact (cube3Flip_inj_dir this).symm
    have hinv : ∀ e₁ e₂ : cube3Graph.edgeSet, RibbonRel cube3Graph e₁ e₂ →
        ∀ a₁ a₂ j₁ j₂, e₁.1 = s(a₁, cube3Flip j₁ a₁) → e₂.1 = s(a₂, cube3Flip j₂ a₂) →
          j₁ = j₂ := by
      intro e₁ e₂ h; rw [ribbonRel_def] at h; induction h with
      | refl => intro _ _ _ _ h1 h2; exact hedge_dir (h1.symm.trans h2)
      | @tail _ _ _ hstep ih =>
        intro a₁ _ j₁ _ h1 h3
        rcases (parRel_def cube3Graph _ _ ▸ hstep) with ⟨p, _, _, _, h4, he₂, he₃⟩
        rcases cube3_fourCycle_dirs h4 with ⟨i, _, _, rfl, rfl, rfl, _⟩
        exact (ih a₁ p j₁ i h1 he₂).trans (hedge_dir (he₃.symm.trans h3))
    exact hinv _ _ hrel u₁ u₂ i₁ i₂ rfl rfl
  · rintro rfl
    have hmove : ∀ (p : Cube3) (j : Fin 3), RibbonRel cube3Graph
        ⟨s(p, cube3Flip i₁ p), cube3Graph.mem_edgeSet.mpr ⟨i₁, rfl⟩⟩
        ⟨s(cube3Flip j p, cube3Flip i₁ (cube3Flip j p)),
          cube3Graph.mem_edgeSet.mpr ⟨i₁, rfl⟩⟩ := by
      intro p j
      by_cases hji : j = i₁
      · subst hji
        rw [show (⟨s(cube3Flip j p, cube3Flip j (cube3Flip j p)),
            cube3Graph.mem_edgeSet.mpr ⟨j, rfl⟩⟩ : cube3Graph.edgeSet) =
            ⟨s(p, cube3Flip j p), cube3Graph.mem_edgeSet.mpr ⟨j, rfl⟩⟩ from
          Subtype.ext (show s(cube3Flip j p, cube3Flip j (cube3Flip j p)) = s(p, cube3Flip j p) by
            rw [cube3Flip_invol, Sym2.eq_swap])]
        exact RibbonRel.refl _ _
      · have h4 : IsFourCycle cube3Graph p (cube3Flip i₁ p)
            (cube3Flip j (cube3Flip i₁ p)) (cube3Flip j p) :=
          isFourCycle_def cube3Graph _ _ _ _ ▸ ⟨fun hEq ↦ by
              have h1 := cube3Coord_flip_self i₁ p
              rw [← cube3Coord_flip_ne (Ne.symm hji) (cube3Flip i₁ p), ← hEq] at h1; exact h1 rfl,
            fun hEq ↦ (Ne.symm hji) (cube3Flip_inj_dir hEq),
            ⟨i₁, rfl⟩, ⟨j, rfl⟩, ⟨i₁, by rw [cube3Flip_comm, cube3Flip_invol]⟩,
            ⟨j, (cube3Flip_invol j p).symm⟩⟩
        exact RibbonRel.of_par (parRel_def cube3Graph _ _ ▸
          ⟨p, cube3Flip i₁ p, cube3Flip j (cube3Flip i₁ p), cube3Flip j p, h4, rfl,
            show s(cube3Flip j p, cube3Flip i₁ (cube3Flip j p)) =
              s(cube3Flip j (cube3Flip i₁ p), cube3Flip j p) by
              rw [Sym2.eq_swap, cube3Flip_comm]⟩)
    have hwalk : ∀ {a b : Cube3}, cube3Graph.Walk a b → RibbonRel cube3Graph
        ⟨s(a, cube3Flip i₁ a), cube3Graph.mem_edgeSet.mpr ⟨i₁, rfl⟩⟩
        ⟨s(b, cube3Flip i₁ b), cube3Graph.mem_edgeSet.mpr ⟨i₁, rfl⟩⟩ := by
      intro a b W; induction W with
      | nil => exact RibbonRel.refl _ _
      | @cons x _ _ hxy _ ih => rcases hxy with ⟨j, rfl⟩; exact (hmove x j).trans ih
    exact hwalk (cube3Graph_connected u₁ u₂).some

private theorem cube3_isPFramework_xy {x y : ℝ} (hx : x ≠ 0) (hy : 1 < y) :
    IsPFramework cube3Graph (cube3Placement ![!₂[1, 0], !₂[0, 1], !₂[x, y]]) := by
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[0, 1], !₂[x, y]]
  have hinj : Function.Injective (cube3Placement v) := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
    have hc : c₁ = c₂ := by
      fin_cases b₁ <;> fin_cases b₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
        simp [cube3Placement, v] at h1 <;> first | rfl | linarith
    subst hc
    have hb : b₁ = b₂ := by
      fin_cases b₁ <;> fin_cases b₂ <;> fin_cases c₁ <;>
        simp [cube3Placement, v] at h1 <;> rfl
    have ha : a₁ = a₂ := by
      fin_cases a₁ <;> fin_cases a₂ <;> fin_cases c₁ <;>
        simp [cube3Placement, v] at h0 <;> rfl
    subst ha; subst hb; rfl
  have hy0 : y ≠ 0 := by linarith
  have hdet : ∀ i j : Fin 3, i ≠ j → det2 (v i) (v j) ≠ 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [det2_def, v, hx, hy0] at hij ⊢
  refine isPFramework_def cube3Graph _ ▸ ⟨cube3Graph_connected,
    isParallelogramPlacement_def cube3Graph _ ▸ ⟨hinj, ?_⟩, ?_⟩
  · intro u v' w z hind
    rcases cube3_fourCycle_dirs (isInducedFourCycle_def cube3Graph u v' w z ▸ hind).1 with
      ⟨i, j, hij, rfl, rfl, rfl, _⟩
    rw [isNonDegenerateParallelogram_def,
      show cube3Flip i (cube3Flip j (cube3Flip i u)) = cube3Flip j u by
        rw [cube3Flip_comm j i, ← cube3Flip_comm i i, cube3Flip_invol],
      cube3Flip_comm j i u, cube3Placement_flip_sub, cube3Placement_flip_sub,
      cube3Placement_flip_sub, cube3Coord_flip_ne hij]
    refine ⟨rfl, ?_⟩
    rw [det2_smul_left, det2_smul_right]
    split_ifs <;> simp only [one_mul, neg_mul, mul_neg, neg_neg, neg_ne_zero] <;>
      exact hdet i j hij
  · intro rib
    obtain ⟨⟨e_val, he⟩, hrib⟩ := ribbonOf_surjective cube3Graph rib
    induction e_val using Sym2.ind with | _ u₀ v₀ =>
      rcases cube3Graph.mem_edgeSet.mp he with ⟨i, rfl⟩
      have h₀' : cube3Graph.Adj u₀ (cube3Flip i u₀) := ⟨i, rfl⟩
      have hrib₀ : ribbonOfAdj cube3Graph h₀' = rib := by rw [ribbonOfAdj_def]; exact hrib
      have hne0 : cube3Coord (cube3Flip i (0, 0, 0)) i ≠ 0 := by
        have hne := cube3Coord_flip_self i (0, 0, 0)
        rwa [show cube3Coord (0, 0, 0) i = 0 by fin_cases i <;> rfl] at hne
      refine isBipartitionEdgeCut_def cube3Graph _ ▸
        ⟨{p : Cube3 | cube3Coord p i = 0}, ⟨(0, 0, 0), by fin_cases i <;> rfl⟩,
          ⟨cube3Flip i (0, 0, 0), hne0⟩, fun u v' huv ↦ ?_⟩
      rcases huv with ⟨j, rfl⟩
      have huv' : cube3Graph.Adj u (cube3Flip j u) := ⟨j, rfl⟩
      rw [mem_ribbonEdges_iff, show (∃ h : cube3Graph.Adj u (cube3Flip j u),
          ribbonOfAdj cube3Graph h = rib) ↔ j = i from
        ⟨fun ⟨_, hr⟩ ↦ cube3_ribbonRel_iff.mp
          ((ribbonOfAdj_eq_iff cube3Graph huv' h₀').mp (hr.trans hrib₀.symm)),
         fun hji ↦ ⟨huv', by subst hji; exact ((ribbonOfAdj_eq_iff cube3Graph huv' h₀').mpr
           (cube3_ribbonRel_iff.mpr rfl)).trans hrib₀⟩⟩]
      constructor
      · rintro rfl; have hne := cube3Coord_flip_self j u
        change (cube3Coord u j = 0 ∧ cube3Coord (cube3Flip j u) j ≠ 0) ∨
          (cube3Coord (cube3Flip j u) j = 0 ∧ cube3Coord u j ≠ 0)
        generalize cube3Coord u j = a at hne ⊢
        generalize cube3Coord (cube3Flip j u) j = b at hne ⊢
        fin_cases a <;> fin_cases b <;> simp_all
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> (by_contra hne)
        · exact h2 ((cube3Coord_flip_ne (Ne.symm hne) u).trans h1)
        · exact h2 ((cube3Coord_flip_ne (Ne.symm hne) u).symm.trans h1)

private theorem cube3_brace_of_eq {u v' a b : Cube3} (heq : s(u, v') = s(a, b))
    (x z : Cube3) (i j : Fin 3)
    (h : a ≠ b ∧ x ≠ z ∧ x = cube3Flip i a ∧ b = cube3Flip j x ∧ z = cube3Flip i b ∧
      a = cube3Flip j z) : ∃ x' z', IsFourCycle cube3Graph u x' v' z' := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨x, z, isFourCycle_def cube3Graph _ _ _ _ ▸
      ⟨h1, h2, ⟨i, h3⟩, ⟨j, h4⟩, ⟨i, h5⟩, ⟨j, h6⟩⟩⟩
  · exact ⟨z, x, isFourCycle_def cube3Graph _ _ _ _ ▸
      ⟨h1.symm, h2.symm, ⟨i, h5⟩, ⟨j, h6⟩, ⟨i, h3⟩, ⟨j, h4⟩⟩⟩

/-- A braced P-framework `(G, G', ρ)` on the 3-cube that is not a parallelogram placement of `G`,
and hence not walk-independent. -/
theorem counterexample_lem_zeroSumPframework :
    ∃ (G G' : SimpleGraph (Fin 2 × Fin 2 × Fin 2))
      (ρ : Fin 2 × Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 2)),
      IsBracedPFramework G G' ρ ∧ ¬IsParallelogramPlacement G ρ ∧ ¬IsWalkIndependent G ρ := by
  let G : SimpleGraph Cube3 :=
    cube3Graph ⊔ SimpleGraph.fromEdgeSet {s((0, 0, 0), (1, 1, 0)), s((0, 0, 0), (0, 1, 1))}
  let ρ := cube3Placement ![!₂[1, 0], !₂[0, 1], !₂[2, 3]]
  have hbp : IsBracedPFramework G cube3Graph ρ := by
    refine isBracedPFramework_def G cube3Graph ρ ▸
      ⟨cube3_isPFramework_xy (by norm_num) (by norm_num), le_sup_left,
      ⟨s((0, 0, 0), (1, 1, 0)), G.mem_edgeSet.mpr (Or.inr ⟨Or.inl rfl, by decide⟩),
        fun ⟨i, hi⟩ ↦ by fin_cases i <;> exact absurd hi (by decide)⟩,
      ⟨s((0, 0, 0), (1, 0, 0)), cube3Graph.mem_edgeSet.mpr ⟨0, by decide⟩⟩, ?_⟩
    rintro u v' (h | ⟨h1 | h2, _⟩) hnot
    · exact (hnot h).elim
    · exact cube3_brace_of_eq h1 (1, 0, 0) (0, 1, 0) 0 1 (by decide)
    · exact cube3_brace_of_eq h2 (0, 1, 0) (0, 0, 1) 1 2 (by decide)
  have hnotpp : ¬IsParallelogramPlacement G ρ := fun hpp ↦ by
    have hind : IsInducedFourCycle G (0, 0, 0) (1, 1, 0) (1, 1, 1) (0, 1, 1) := by
      refine isInducedFourCycle_def G _ _ _ _ ▸ ⟨isFourCycle_def G _ _ _ _ ▸
        ⟨by decide, by decide, Or.inr ⟨Or.inl rfl, by decide⟩, Or.inl ⟨2, by decide⟩,
          Or.inl ⟨0, by decide⟩, Or.inr ⟨Or.inr Sym2.eq_swap, by decide⟩⟩, ?_, ?_⟩
      · rintro (⟨i, hi⟩ | ⟨h1 | h1, _⟩)
        · fin_cases i <;> exact absurd hi (by decide)
        · rcases Sym2.eq_iff.mp h1 with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
        · rcases Sym2.eq_iff.mp h1 with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      · rintro (⟨i, hi⟩ | ⟨h1 | h1, _⟩)
        · fin_cases i <;> exact absurd hi (by decide)
        · rcases Sym2.eq_iff.mp h1 with ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
        · rcases Sym2.eq_iff.mp h1 with ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
      (isNonDegenerateParallelogram_def ρ _ _ _ _ ▸
        ((isParallelogramPlacement_def G ρ ▸ hpp).2 _ _ _ _ hind)).1
    simp [ρ, cube3Placement] at h1
  exact ⟨G, cube3Graph, ρ, hbp, hnotpp, fun hwi ↦ hnotpp (isWalkIndependent_def G ρ ▸ hwi).1⟩

/-- A braced P-framework `(G, G', ρ)` on the 3-cube containing a collinear 3-cycle formed by three
braces. -/
theorem counterexample_bracedPFramework_collinear_triangle :
    ∃ (G G' : SimpleGraph (Fin 2 × Fin 2 × Fin 2))
      (ρ : Fin 2 × Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 2))
      (u v w : Fin 2 × Fin 2 × Fin 2),
      IsBracedPFramework G G' ρ ∧ IsThreeCycle G u v w ∧ ¬IsNonDegenerateTriangle ρ u v w := by
  let G : SimpleGraph Cube3 := cube3Graph ⊔ SimpleGraph.fromEdgeSet
    {s((1, 0, 0), (0, 1, 0)), s((0, 1, 0), (0, 0, 1)), s((0, 0, 1), (1, 0, 0))}
  let ρ := cube3Placement ![!₂[1, 0], !₂[0, 1], !₂[-1, 2]]
  have hbp : IsBracedPFramework G cube3Graph ρ := by
    refine isBracedPFramework_def G cube3Graph ρ ▸
      ⟨cube3_isPFramework_xy (by norm_num) (by norm_num), le_sup_left,
      ⟨s((1, 0, 0), (0, 1, 0)), G.mem_edgeSet.mpr (Or.inr ⟨Or.inl rfl, by decide⟩),
        fun ⟨i, hi⟩ ↦ by fin_cases i <;> exact absurd hi (by decide)⟩,
      ⟨s((0, 0, 0), (1, 0, 0)), cube3Graph.mem_edgeSet.mpr ⟨0, by decide⟩⟩, ?_⟩
    rintro u v' (h | ⟨h1 | h2 | h3, _⟩) hnot
    · exact (hnot h).elim
    · exact cube3_brace_of_eq h1 (0, 0, 0) (1, 1, 0) 0 1 (by decide)
    · exact cube3_brace_of_eq h2 (0, 0, 0) (0, 1, 1) 1 2 (by decide)
    · exact cube3_brace_of_eq h3 (0, 0, 0) (1, 0, 1) 2 0 (by decide)
  refine ⟨G, cube3Graph, ρ, (1, 0, 0), (0, 1, 0), (0, 0, 1), hbp,
    isThreeCycle_def G _ _ _ ▸ ⟨Or.inr ⟨Or.inl rfl, by decide⟩,
      Or.inr ⟨Or.inr (Or.inl rfl), by decide⟩, Or.inr ⟨Or.inr (Or.inr rfl), by decide⟩⟩, ?_⟩
  rw [isNonDegenerateTriangle_def, not_not, det2_def]; simp [ρ, cube3Placement]; norm_num

end Counterexamples

end Papers.arxiv_2305_01570
