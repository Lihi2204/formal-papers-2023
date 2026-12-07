module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvador Pineda, Juan Miguel Morales,
   Álvaro Porras, Concepción Domínguez, "Tight Big-Ms for Optimal Transmission Switching",
   arXiv:2306.02784, https://arxiv.org/abs/2306.02784v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.Dijkstra
public import Papers.arxiv_2306_02784.Defs

/-!
# DC Optimal Transmission Switching MILP Equivalence, Compactness, and Big-M Bounds

This module proves the Section II structural theorems of Pineda, Morales, Porras, and Domínguez
(`arXiv:2306.02784v2`):

1. **Exact MILP reformulation**: equivalence of `minlpFeasibleSet` and `mipFeasibleSet` under
   valid big-M bounds (`minlpFeasibleSet_eq_mipFeasibleSet`).
2. **Shortest-path bounds**: angle-difference bounds along non-switchable walks
   (`theta_sub_le_shortestPathDist`), validity of `spBounds` (`isValidBigM_spBounds`),
   symmetry (`spBounds_symm`), monotonicity (`spBounds_mono`, `spBounds_mono_of_core`),
   and equivalence of `shortestPathDist` / `spBounds` with `Quiver.shortestPathDist` and
   `Quiver.dijkstraDist` (`coe_shortestPathDist_eq_quiverShortestPathDist`,
   `coe_shortestPathDist_eq_dijkstraDist`, `spBounds_fwd_eq_dijkstraDist`,
   `spBounds_bwd_eq_dijkstraDist`).
3. **Compactness and optimality**: closedness and compactness of `relaxedSet`,
   `mipFeasibleSet`, and `minlpFeasibleSet` (`isCompact_relaxedSet`, `isCompact_minlpFeasibleSet`),
   validity of `optBigM` (`isValidBigM_optBigM`), and minimality (`optBigM_le_of_isValidBigM`).

## Main declarations

- `minlpFeasibleSet_subset_relaxedSet`, `minlpFeasibleSet_eq_mipFeasibleSet`.
- `theta_sub_le_walkCost`, `theta_sub_le_shortestPathDist`, `isValidBigM_spBounds`,
  `spBounds_symm`, `spBounds_mono`, `spBounds_mono_of_core`.
- `NonSwitchableNode`, `NonSwitchableArc`, `nonSwitchableArcCost`,
  `coe_shortestPathDist_eq_quiverShortestPathDist`, `coe_shortestPathDist_eq_dijkstraDist`,
  `spBounds_fwd_eq_dijkstraDist`, `spBounds_bwd_eq_dijkstraDist`.
- `isClosed_relaxedSet`, `isCompact_relaxedSet`, `isCompact_mipFeasibleSet`,
  `isCompact_minlpFeasibleSet`, `isValidBigM_optBigM`, `optBigM_le_spBounds`,
  `optBigM_le_of_isValidBigM`.

## Source correspondence

Compiled source `template.tex` (`arXiv:2306.02784v2`, Section II):
- `\label{eq:linear}` (2a)–(2b) & `\label{eq:ots_mip}` (3a)–(3b):
  `minlpFeasibleSet_eq_mipFeasibleSet`.
- `\label{eq:max}` (4a)–(4b): `isValidBigM_optBigM`, `optBigM_le_of_isValidBigM`.
- `\label{eq: big M Fattahi}` (5a)–(5b): `theta_sub_le_shortestPathDist`, `isValidBigM_spBounds`,
  `spBounds_symm`, `spBounds_mono`, `optBigM_le_spBounds`, `coe_shortestPathDist_eq_dijkstraDist`,
  `spBounds_fwd_eq_dijkstraDist`, `spBounds_bwd_eq_dijkstraDist`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_02784

open scoped BigOperators

section MILPEquivalence

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Under valid big-M bounds, every MINLP feasible point belongs to the LP relaxation. -/
theorem minlpFeasibleSet_subset_relaxedSet {G : PowerGrid V E} {F M : DirectionalCap E}
    (hM : IsValidBigM G F M) :
    minlpFeasibleSet G F ⊆ relaxedSet G F M := by
  rw [isValidBigM_def, isValidBigMOn_def] at hM
  intro pt hpt
  have hpt' := hpt
  rw [mem_minlpFeasibleSet_iff] at hpt
  rw [mem_relaxedSet_iff]
  rcases hpt with ⟨hcore, hflowS, hbin⟩
  refine ⟨hcore, (satisfiesBigM_def G M pt).mpr fun e he ↦ ?_, hbin.toIsRelaxedSwitch⟩
  rw [isBinarySwitch_def] at hbin
  rcases hbin.1 e he with hx0 | hx1
  · have hbound := hM pt hpt' e he hx0
    have hf0 : pt.f e = 0 := by simp [hflowS e he, hx0]
    rw [hx0, hf0]
    constructor <;> linarith [hbound.1, hbound.2]
  · have hf1 : pt.f e = G.susceptance e * (pt.theta (G.src e) - pt.theta (G.dst e)) := by
      simp [hflowS e he, hx1]
    rw [hx1, hf1]
    simp

/-- Theorem (Section II, Eqs. (1)–(3)): under valid big-M constants `M`, the mixed-integer
linear reformulation `mipFeasibleSet G F M` has the exact same feasible set as the nonconvex
MINLP `minlpFeasibleSet G F`. -/
theorem minlpFeasibleSet_eq_mipFeasibleSet {G : PowerGrid V E} {F M : DirectionalCap E}
    (hM : IsValidBigM G F M) :
    minlpFeasibleSet G F = mipFeasibleSet G F M := by
  apply Set.Subset.antisymm
  · intro pt hpt
    rw [mem_mipFeasibleSet_iff]
    refine ⟨minlpFeasibleSet_subset_relaxedSet hM hpt, ?_⟩
    rw [mem_minlpFeasibleSet_iff] at hpt
    exact hpt.2.2
  · intro pt hpt
    rw [mem_mipFeasibleSet_iff, mem_relaxedSet_iff] at hpt
    rw [mem_minlpFeasibleSet_iff]
    rcases hpt with ⟨⟨hcore, hbigM, _⟩, hbin⟩
    refine ⟨hcore, fun e he ↦ ?_, hbin⟩
    rw [isBinarySwitch_def] at hbin
    rw [satisfiesCoreConstraints_def] at hcore
    rw [satisfiesBigM_def] at hbigM
    rcases hbin.1 e he with hx0 | hx1
    · have hfl := hcore.2.2.2.1 e he
      rw [hx0] at hfl ⊢
      have hf0 : pt.f e = 0 := by linarith [hfl.1, hfl.2]
      simp [hf0]
    · have hbm := hbigM e he
      rw [hx1] at hbm ⊢
      have hf1 : pt.f e = G.susceptance e * (pt.theta (G.src e) - pt.theta (G.dst e)) := by
        linarith [hbm.1, hbm.2]
      simp [hf1]

end MILPEquivalence

section ShortestPathAndCompactness

variable {V E : Type*} [Fintype V] [Fintype E]

lemma walkCost_nonneg {G : PowerGrid V E} {F : DirectionalCap E} (hF : 0 ≤ F) :
    ∀ {u v : V} (w : DirectedLineWalk G u v), 0 ≤ walkCost G F w
  | _, _, .nil _ => by simp
  | _, _, .consFwd e _ _ _ tail => by
      simp only [walkCost_consFwd]
      exact add_nonneg (div_nonneg (hF.1 e) (le_of_lt (G.susceptance_pos e)))
        (walkCost_nonneg hF tail)
  | _, _, .consBwd e _ _ _ tail => by
      simp only [walkCost_consBwd]
      exact add_nonneg (div_nonneg (hF.2 e) (le_of_lt (G.susceptance_pos e)))
        (walkCost_nonneg hF tail)

lemma walkCost_append (G : PowerGrid V E) (F : DirectionalCap E) :
    ∀ {u v w : V} (w₁ : DirectedLineWalk G u v) (w₂ : DirectedLineWalk G v w),
      walkCost G F (w₁.append w₂) = walkCost G F w₁ + walkCost G F w₂
  | _, _, _, .nil _, _ => by simp
  | _, _, _, .consFwd e he hs hd tail, w₂ => by
      simp [walkCost_append G F tail w₂, add_assoc]
  | _, _, _, .consBwd e he hd hs tail, w₂ => by
      simp [walkCost_append G F tail w₂, add_assoc]

lemma walkCost_reverse_symm {G : PowerGrid V E} {F : DirectionalCap E} (hsym : F.fwd = F.bwd) :
    ∀ {u v : V} (w : DirectedLineWalk G u v), walkCost G F w.reverse = walkCost G F w
  | _, _, .nil _ => by simp
  | _, _, .consFwd e he hs hd tail => by
      simp [walkCost_append, hsym, walkCost_reverse_symm hsym tail, add_comm]
  | _, _, .consBwd e he hd hs tail => by
      simp [walkCost_append, hsym, walkCost_reverse_symm hsym tail, add_comm]

lemma walkCost_mono {G : PowerGrid V E} {F₁ F₂ : DirectionalCap E} (hF : F₁ ≤ F₂) :
    ∀ {u v : V} (w : DirectedLineWalk G u v), walkCost G F₁ w ≤ walkCost G F₂ w
  | _, _, .nil _ => by simp
  | _, _, .consFwd e _ _ _ tail => by
      simp only [walkCost_consFwd]
      exact add_le_add (div_le_div_of_nonneg_right (hF.1 e) (le_of_lt (G.susceptance_pos e)))
        (walkCost_mono hF tail)
  | _, _, .consBwd e _ _ _ tail => by
      simp only [walkCost_consBwd]
      exact add_le_add (div_le_div_of_nonneg_right (hF.2 e) (le_of_lt (G.susceptance_pos e)))
        (walkCost_mono hF tail)

/-- Every undirected walk in `nonSwitchableGraph` lifts to a `DirectedLineWalk`. -/
noncomputable def directedWalkOfSimpleWalk {G : PowerGrid V E} :
    ∀ {u v : V}, G.nonSwitchableGraph.Walk u v → DirectedLineWalk G u v
  | _, _, .nil => .nil _
  | _, _, @SimpleGraph.Walk.cons _ _ u v _ hadj tail =>
      let hadj' : ∃ e : E, e ∉ G.switchable ∧
          ((G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)) :=
        (nonSwitchableGraph_adj G u v).mp hadj
      let e := Classical.choose hadj'
      let he : e ∉ G.switchable := (Classical.choose_spec hadj').1
      let hend := (Classical.choose_spec hadj').2
      @dite _ (G.src e = u ∧ G.dst e = v) (Classical.propDecidable _)
        (fun h ↦ .consFwd e he h.1 h.2 (directedWalkOfSimpleWalk tail))
        (fun h ↦
          let h' : G.src e = v ∧ G.dst e = u := hend.resolve_left h
          .consBwd e he h'.2 h'.1 (directedWalkOfSimpleWalk tail))

lemma nonempty_directedLineWalk {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (u v : V) : Nonempty (DirectedLineWalk G u v) :=
  let ⟨w⟩ := hconn u v
  ⟨directedWalkOfSimpleWalk w⟩

lemma shortestPathDist_le_walkCost {G : PowerGrid V E} {F : DirectionalCap E} (hF : 0 ≤ F)
    {u v : V} (w : DirectedLineWalk G u v) :
    shortestPathDist G F u v ≤ walkCost G F w := by
  rw [shortestPathDist_def]
  exact csInf_le ⟨0, by rintro _ ⟨w', rfl⟩; exact walkCost_nonneg hF w'⟩ ⟨w, rfl⟩

/-- Along any walk in the non-switchable subgraph, the voltage angle difference `θ_u - θ_v` of
any point satisfying the core constraints is bounded above by the walk cost. -/
theorem theta_sub_le_walkCost [DecidableEq V] {G : PowerGrid V E} {F : DirectionalCap E}
    {pt : SwitchingDispatch V E} (hcore : SatisfiesCoreConstraints G F pt) :
    ∀ {u v : V} (w : DirectedLineWalk G u v), pt.theta u - pt.theta v ≤ walkCost G F w
  | _, _, .nil _ => by simp
  | u, _, .consFwd e he hsrc hdst tail => by
      have hc := (satisfiesCoreConstraints_def G F pt).mp hcore
      have hfl := hc.1 e he
      have hcap := (hc.2.2.2.2.1 e he).2
      have hb := G.susceptance_pos e
      have hstep : pt.theta u - pt.theta (G.dst e) ≤ F.fwd e / G.susceptance e := by
        rw [le_div_iff₀ hb]
        have h1 : G.susceptance e * (pt.theta u - pt.theta (G.dst e)) ≤ F.fwd e := by
          rw [← hsrc, ← hfl]
          exact hcap
        linarith [mul_comm (G.susceptance e) (pt.theta u - pt.theta (G.dst e))]
      have htail := theta_sub_le_walkCost hcore tail
      rw [hdst] at hstep
      simp only [walkCost_consFwd]
      linarith
  | u, _, .consBwd e he hdst hsrc tail => by
      have hc := (satisfiesCoreConstraints_def G F pt).mp hcore
      have hfl := hc.1 e he
      have hcap := (hc.2.2.2.2.1 e he).1
      have hb := G.susceptance_pos e
      have hstep : pt.theta u - pt.theta (G.src e) ≤ F.bwd e / G.susceptance e := by
        rw [le_div_iff₀ hb]
        have h1 : G.susceptance e * (pt.theta u - pt.theta (G.src e)) ≤ F.bwd e := by
          rw [← hdst]
          linarith [hfl, hcap]
        linarith [mul_comm (G.susceptance e) (pt.theta u - pt.theta (G.src e))]
      have htail := theta_sub_le_walkCost hcore tail
      rw [hsrc] at hstep
      simp only [walkCost_consBwd]
      linarith

lemma bddBelow_walkCost_of_core [DecidableEq V] {G : PowerGrid V E} {F : DirectionalCap E}
    {pt : SwitchingDispatch V E} (hcore : SatisfiesCoreConstraints G F pt) (u v : V) :
    BddBelow (Set.range (walkCost G F (u := u) (v := v))) :=
  ⟨pt.theta u - pt.theta v, by rintro _ ⟨w, rfl⟩; exact theta_sub_le_walkCost hcore w⟩

lemma shortestPathDist_le_walkCost_of_core [DecidableEq V] {G : PowerGrid V E}
    {F : DirectionalCap E} {pt : SwitchingDispatch V E} (hcore : SatisfiesCoreConstraints G F pt)
    {u v : V} (w : DirectedLineWalk G u v) :
    shortestPathDist G F u v ≤ walkCost G F w := by
  rw [shortestPathDist_def]
  exact csInf_le (bddBelow_walkCost_of_core hcore u v) ⟨w, rfl⟩

lemma le_shortestPathDist {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F : DirectionalCap E) {u v : V} {r : ℝ}
    (hr : ∀ w : DirectedLineWalk G u v, r ≤ walkCost G F w) :
    r ≤ shortestPathDist G F u v := by
  have : Nonempty (DirectedLineWalk G u v) := nonempty_directedLineWalk hconn u v
  rw [shortestPathDist_def]
  exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨w, rfl⟩; exact hr w)

lemma shortestPathDist_nonneg {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F : DirectionalCap E} (hF : 0 ≤ F) (u v : V) :
    0 ≤ shortestPathDist G F u v :=
  le_shortestPathDist hconn F (fun w ↦ walkCost_nonneg hF w)

/-- Any point satisfying the core constraints obeys `θ_u - θ_v ≤ shortestPathDist G F u v`. -/
theorem theta_sub_le_shortestPathDist [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F : DirectionalCap E}
    {pt : SwitchingDispatch V E} (hcore : SatisfiesCoreConstraints G F pt) (u v : V) :
    pt.theta u - pt.theta v ≤ shortestPathDist G F u v :=
  le_shortestPathDist hconn F (fun w ↦ theta_sub_le_walkCost hcore w)

/-- Fattahi et al.'s shortest-path bounds `𝒮𝒫(F)` are valid big-M constants for every
point in `minlpFeasibleSet G F`. -/
theorem isValidBigM_spBounds [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F : DirectionalCap E) :
    IsValidBigM G F (spBounds G F) := by
  rw [isValidBigM_def, isValidBigMOn_def]
  intro pt hpt e _ _
  rw [mem_minlpFeasibleSet_iff] at hpt
  have hb := le_of_lt (G.susceptance_pos e)
  simp only [spBounds_fwd, spBounds_bwd]
  exact ⟨mul_le_mul_of_nonneg_left (theta_sub_le_shortestPathDist hconn hpt.1 _ _) hb,
    mul_le_mul_of_nonneg_left (theta_sub_le_shortestPathDist hconn hpt.1 _ _) hb⟩

/-- When line capacities are nonnegative and symmetric (`F_{nm} = F_{mn}`), `𝒮𝒫(F)` produces
symmetric big-Ms. -/
theorem spBounds_symm {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F : DirectionalCap E} (hF : 0 ≤ F)
    (hsym : F.fwd = F.bwd) :
    (spBounds G F).fwd = (spBounds G F).bwd := by
  ext e
  simp only [spBounds_fwd, spBounds_bwd]
  congr 1
  apply le_antisymm
  · refine le_shortestPathDist hconn F (fun w ↦ ?_)
    rw [← walkCost_reverse_symm hsym w]
    exact shortestPathDist_le_walkCost hF w.reverse
  · refine le_shortestPathDist hconn F (fun w ↦ ?_)
    rw [← walkCost_reverse_symm hsym w]
    exact shortestPathDist_le_walkCost hF w.reverse

/-- Reducing nonnegative line capacities `F₁ ≤ F₂` monotonically reduces `𝒮𝒫(F)`. -/
theorem spBounds_mono {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F₁ F₂ : DirectionalCap E} (hF₁ : 0 ≤ F₁)
    (hF : F₁ ≤ F₂) :
    spBounds G F₁ ≤ spBounds G F₂ := by
  refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩ <;>
  · simp only [spBounds_fwd, spBounds_bwd]
    exact mul_le_mul_of_nonneg_left
      (le_shortestPathDist hconn F₂ fun w ↦
        (shortestPathDist_le_walkCost hF₁ w).trans (walkCost_mono hF w))
      (le_of_lt (G.susceptance_pos e))

/-- Reducing line capacities `F₁ ≤ F₂` monotonically reduces `𝒮𝒫(F)` whenever `F₁` admits a
core-feasible point (even if some directional tightened bounds are negative). -/
theorem spBounds_mono_of_core [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected)
    {F₁ F₂ : DirectionalCap E} {pt : SwitchingDispatch V E}
    (hcore : SatisfiesCoreConstraints G F₁ pt) (hF : F₁ ≤ F₂) :
    spBounds G F₁ ≤ spBounds G F₂ := by
  refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩ <;>
  · simp only [spBounds_fwd, spBounds_bwd]
    exact mul_le_mul_of_nonneg_left
      (le_shortestPathDist hconn F₂ fun w ↦
        (shortestPathDist_le_walkCost_of_core hcore w).trans (walkCost_mono hF w))
      (le_of_lt (G.susceptance_pos e))

private lemma isClosed_satisfiesCoreConstraints [DecidableEq V] (G : PowerGrid V E)
    (F : DirectionalCap E) :
    IsClosed {pt : SwitchingDispatch V E | SatisfiesCoreConstraints G F pt} := by
  have h1 : IsClosed {pt : SwitchingDispatch V E | ∀ e ∉ G.switchable,
      pt.f e = G.susceptance e * (pt.theta (G.src e) - pt.theta (G.dst e))} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun e ↦ isClosed_iInter fun _ ↦ isClosed_eq
      (SwitchingDispatch.continuous_f e)
      (continuous_const.mul ((SwitchingDispatch.continuous_theta (G.src e)).sub
        (SwitchingDispatch.continuous_theta (G.dst e))))
  have h2 : IsClosed {pt : SwitchingDispatch V E | ∀ n : V,
      (∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = n), pt.f e) -
        (∑ e ∈ Finset.univ.filter (fun e ↦ G.dst e = n), pt.f e) = pt.p n - G.load n} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun n ↦ isClosed_eq
      ((continuous_finsetSum _ fun e _ ↦ SwitchingDispatch.continuous_f e).sub
        (continuous_finsetSum _ fun e _ ↦ SwitchingDispatch.continuous_f e))
      ((SwitchingDispatch.continuous_p n).sub continuous_const)
  have h3 : IsClosed {pt : SwitchingDispatch V E |
      ∀ n : V, G.pMin n ≤ pt.p n ∧ pt.p n ≤ G.pMax n} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun n ↦ IsClosed.and
      (isClosed_le continuous_const (SwitchingDispatch.continuous_p n))
      (isClosed_le (SwitchingDispatch.continuous_p n) continuous_const)
  have h4 : IsClosed {pt : SwitchingDispatch V E |
      ∀ e ∈ G.switchable, -pt.x e * F.bwd e ≤ pt.f e ∧ pt.f e ≤ pt.x e * F.fwd e} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun e ↦ isClosed_iInter fun _ ↦ IsClosed.and
      (isClosed_le ((SwitchingDispatch.continuous_x e).neg.mul continuous_const)
        (SwitchingDispatch.continuous_f e))
      (isClosed_le (SwitchingDispatch.continuous_f e)
        ((SwitchingDispatch.continuous_x e).mul continuous_const))
  have h5 : IsClosed {pt : SwitchingDispatch V E |
      ∀ e ∉ G.switchable, -F.bwd e ≤ pt.f e ∧ pt.f e ≤ F.fwd e} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun e ↦ isClosed_iInter fun _ ↦ IsClosed.and
      (isClosed_le continuous_const (SwitchingDispatch.continuous_f e))
      (isClosed_le (SwitchingDispatch.continuous_f e) continuous_const)
  have h6 : IsClosed {pt : SwitchingDispatch V E | pt.theta G.slack = 0} :=
    isClosed_eq (SwitchingDispatch.continuous_theta G.slack) continuous_const
  simpa only [satisfiesCoreConstraints_def, Set.ofPred_and] using
    h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

/-- Under connected non-switchable lines, the continuous LP relaxation `relaxedSet G F M` is
closed in `SwitchingDispatch V E`. -/
theorem isClosed_relaxedSet [DecidableEq V] (G : PowerGrid V E) (F M : DirectionalCap E) :
    IsClosed (relaxedSet G F M) := by
  have hbm : IsClosed {pt : SwitchingDispatch V E | SatisfiesBigM G M pt} := by
    simp only [satisfiesBigM_def, Set.ofPred_forall]
    exact isClosed_iInter fun e ↦ isClosed_iInter fun _ ↦ IsClosed.and
      (isClosed_le ((continuous_const.mul
        ((SwitchingDispatch.continuous_theta (G.src e)).sub
          (SwitchingDispatch.continuous_theta (G.dst e)))).sub
        (continuous_const.mul (continuous_const.sub (SwitchingDispatch.continuous_x e))))
        (SwitchingDispatch.continuous_f e))
      (isClosed_le (SwitchingDispatch.continuous_f e) ((continuous_const.mul
        ((SwitchingDispatch.continuous_theta (G.src e)).sub
          (SwitchingDispatch.continuous_theta (G.dst e)))).add
        (continuous_const.mul (continuous_const.sub (SwitchingDispatch.continuous_x e)))))
  have hrx : IsClosed {pt : SwitchingDispatch V E | IsRelaxedSwitch G pt.x} := by
    have h1 : IsClosed {pt : SwitchingDispatch V E |
        ∀ e ∈ G.switchable, 0 ≤ pt.x e ∧ pt.x e ≤ 1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun e ↦ isClosed_iInter fun _ ↦ IsClosed.and
        (isClosed_le continuous_const (SwitchingDispatch.continuous_x e))
        (isClosed_le (SwitchingDispatch.continuous_x e) continuous_const)
    have h2 : IsClosed {pt : SwitchingDispatch V E | ∀ e ∉ G.switchable, pt.x e = 1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun e ↦ isClosed_iInter fun _ ↦
        isClosed_eq (SwitchingDispatch.continuous_x e) continuous_const
    simpa only [isRelaxedSwitch_def, Set.ofPred_and] using h1.inter h2
  rw [relaxedSet_eq_inter]
  exact (isClosed_satisfiesCoreConstraints G F).inter (hbm.inter hrx)

/-- Under connected non-switchable lines, the continuous LP relaxation `relaxedSet G F M` is
compact in `SwitchingDispatch V E`. -/
theorem isCompact_relaxedSet [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F M : DirectionalCap E) :
    IsCompact (relaxedSet G F M) := by
  rw [SwitchingDispatch.isInducing_toProd.isCompact_iff]
  set box : Set ((V → ℝ) × (V → ℝ) × (E → ℝ) × (E → ℝ)) :=
    Set.Icc G.pMin G.pMax ×ˢ
    (Set.Icc (fun n ↦ -shortestPathDist G F G.slack n) (fun n ↦ shortestPathDist G F n G.slack) ×ˢ
    (Set.Icc (fun e ↦ min (-F.bwd e) 0) (fun e ↦ max (F.fwd e) 0) ×ˢ
      Set.Icc (0 : E → ℝ) (1 : E → ℝ)))
  have hbox : IsCompact box :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hclosed : IsClosed (SwitchingDispatch.toProd '' relaxedSet G F M) :=
    SwitchingDispatch.isClosedEmbedding_toProd.isClosed_iff_image_isClosed.mp
      (isClosed_relaxedSet G F M)
  refine hbox.of_isClosed_subset hclosed ?_
  rintro _ ⟨pt, hpt, rfl⟩
  rw [mem_relaxedSet_iff] at hpt
  rcases hpt with ⟨hcore, _, hrx⟩
  rw [satisfiesCoreConstraints_def] at hcore
  rw [isRelaxedSwitch_def] at hrx
  simp only [SwitchingDispatch.toProd_def]
  refine ⟨⟨fun n ↦ (hcore.2.2.1 n).1, fun n ↦ (hcore.2.2.1 n).2⟩,
    ⟨fun n ↦ ?_, fun n ↦ ?_⟩, ⟨fun e ↦ ?_, fun e ↦ ?_⟩, ⟨fun e ↦ ?_, fun e ↦ ?_⟩⟩
  · have h := theta_sub_le_shortestPathDist hconn
      (by rw [satisfiesCoreConstraints_def]; exact hcore) G.slack n
    rw [hcore.2.2.2.2.2, zero_sub] at h; linarith
  · have h := theta_sub_le_shortestPathDist hconn
      (by rw [satisfiesCoreConstraints_def]; exact hcore) n G.slack
    rw [hcore.2.2.2.2.2, sub_zero] at h; exact h
  · by_cases he : e ∈ G.switchable
    · have h1 := (hcore.2.2.2.1 e he).1
      have hx := hrx.1 e he
      by_cases hfb : 0 ≤ F.bwd e
      · exact le_trans (min_le_left _ _) (by nlinarith)
      · exact le_trans (min_le_right _ _) (by nlinarith)
    · exact le_trans (min_le_left _ _) (hcore.2.2.2.2.1 e he).1
  · by_cases he : e ∈ G.switchable
    · have h2 := (hcore.2.2.2.1 e he).2
      have hx := hrx.1 e he
      by_cases hff : 0 ≤ F.fwd e
      · exact le_trans (by nlinarith) (le_max_left _ _)
      · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (hcore.2.2.2.2.1 e he).2 (le_max_left _ _)
  · by_cases he : e ∈ G.switchable
    · exact (hrx.1 e he).1
    · simp [hrx.2 e he]
  · by_cases he : e ∈ G.switchable
    · exact (hrx.1 e he).2
    · simp [hrx.2 e he]

/-- Closedness of the binary switch condition `IsBinarySwitch G pt.x`. -/
theorem isClosed_isBinarySwitch (G : PowerGrid V E) :
    IsClosed {pt : SwitchingDispatch V E | IsBinarySwitch G pt.x} := by
  have h1 : IsClosed {pt : SwitchingDispatch V E |
      ∀ e ∈ G.switchable, pt.x e = 0 ∨ pt.x e = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun e ↦ isClosed_iInter fun _ ↦ IsClosed.union
      (isClosed_eq (SwitchingDispatch.continuous_x e) continuous_const)
      (isClosed_eq (SwitchingDispatch.continuous_x e) continuous_const)
  have h2 : IsClosed {pt : SwitchingDispatch V E | ∀ e ∉ G.switchable, pt.x e = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun e ↦ isClosed_iInter fun _ ↦
      isClosed_eq (SwitchingDispatch.continuous_x e) continuous_const
  simpa only [isBinarySwitch_def, Set.ofPred_and] using h1.inter h2

/-- Under connected non-switchable lines, the MILP feasible set `mipFeasibleSet G F M` is
compact. -/
theorem isCompact_mipFeasibleSet [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F M : DirectionalCap E) :
    IsCompact (mipFeasibleSet G F M) := by
  rw [mipFeasibleSet_eq_inter]
  exact (isCompact_relaxedSet hconn F M).inter_right (isClosed_isBinarySwitch G)

/-- Under connected non-switchable lines, the nonconvex MINLP DC-OTS feasible set
`minlpFeasibleSet G F` is compact. -/
theorem isCompact_minlpFeasibleSet [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F : DirectionalCap E) :
    IsCompact (minlpFeasibleSet G F) := by
  rw [minlpFeasibleSet_eq_mipFeasibleSet (isValidBigM_spBounds hconn F)]
  exact isCompact_mipFeasibleSet hconn F (spBounds G F)

/-- Optimal big-M values `M^{OPT}` are valid big-M constants on `minlpFeasibleSet G F` under
connected non-switchable lines. -/
theorem isValidBigM_optBigM [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F : DirectionalCap E) :
    IsValidBigM G F (optBigM G F) := by
  rw [isValidBigM_def, isValidBigMOn_def]
  intro pt hpt e _ hx0
  have hcomp : IsCompact (minlpFeasibleSet G F ∩ switchOffSet G e) :=
    (isCompact_minlpFeasibleSet hconn F).inter_right
      (by rw [switchOffSet_eq]
          exact isClosed_eq (SwitchingDispatch.continuous_x e) continuous_const)
  have hb := le_of_lt (G.susceptance_pos e)
  have hmem : pt ∈ minlpFeasibleSet G F ∩ switchOffSet G e :=
    ⟨hpt, (mem_switchOffSet_iff G e pt).mpr hx0⟩
  have hbdF : BddAbove ((fun p ↦ p.theta (G.src e) - p.theta (G.dst e)) ''
      (minlpFeasibleSet G F ∩ switchOffSet G e)) :=
    (hcomp.image ((SwitchingDispatch.continuous_theta (G.src e)).sub
      (SwitchingDispatch.continuous_theta (G.dst e)))).bddAbove
  have hbdB : BddAbove ((fun p ↦ p.theta (G.dst e) - p.theta (G.src e)) ''
      (minlpFeasibleSet G F ∩ switchOffSet G e)) :=
    (hcomp.image ((SwitchingDispatch.continuous_theta (G.dst e)).sub
      (SwitchingDispatch.continuous_theta (G.src e)))).bddAbove
  simp only [optBigM_fwd, optBigM_bwd]
  exact ⟨mul_le_mul_of_nonneg_left (le_csSup hbdF ⟨pt, hmem, rfl⟩) hb,
    mul_le_mul_of_nonneg_left (le_csSup hbdB ⟨pt, hmem, rfl⟩) hb⟩

/-- Optimal big-M values `M^{OPT}` are always at most Fattahi et al.'s shortest-path bounds
`𝒮𝒫(F)` on every switchable line whose off-state slice is nonempty. -/
theorem optBigM_le_spBounds [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F : DirectionalCap E} (e : E)
    (hne : (minlpFeasibleSet G F ∩ switchOffSet G e).Nonempty) :
    (optBigM G F).fwd e ≤ (spBounds G F).fwd e ∧
    (optBigM G F).bwd e ≤ (spBounds G F).bwd e := by
  have hb := le_of_lt (G.susceptance_pos e)
  simp only [optBigM_fwd, optBigM_bwd, spBounds_fwd, spBounds_bwd]
  refine ⟨mul_le_mul_of_nonneg_left (csSup_le (hne.image _) ?_) hb,
    mul_le_mul_of_nonneg_left (csSup_le (hne.image _) ?_) hb⟩
  · rintro _ ⟨pt, hpt, rfl⟩
    have hpt1 := (mem_minlpFeasibleSet_iff G F pt).mp hpt.1
    exact theta_sub_le_shortestPathDist hconn hpt1.1 _ _
  · rintro _ ⟨pt, hpt, rfl⟩
    have hpt1 := (mem_minlpFeasibleSet_iff G F pt).mp hpt.1
    exact theta_sub_le_shortestPathDist hconn hpt1.1 _ _

/-- Minimality of `M^{OPT}` (Section II, Eq. (4)): every valid big-M vector `M` on
`minlpFeasibleSet G F` satisfies `M^{OPT}_{nm} ≤ M_{nm}` and `M^{OPT}_{mn} ≤ M_{mn}` on every
switchable line with a nonempty off-state slice. -/
theorem optBigM_le_of_isValidBigM [DecidableEq V] {G : PowerGrid V E} {F M : DirectionalCap E}
    (hM : IsValidBigM G F M) {e : E} (he : e ∈ G.switchable)
    (hne : (minlpFeasibleSet G F ∩ switchOffSet G e).Nonempty) :
    (optBigM G F).fwd e ≤ M.fwd e ∧ (optBigM G F).bwd e ≤ M.bwd e := by
  rw [isValidBigM_def, isValidBigMOn_def] at hM
  have hb := G.susceptance_pos e
  simp only [optBigM_fwd, optBigM_bwd]
  refine ⟨?_, ?_⟩
  · rw [mul_comm, ← le_div_iff₀ hb]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨pt, hpt, rfl⟩
    rw [le_div_iff₀ hb, mul_comm]
    exact (hM pt hpt.1 e he ((mem_switchOffSet_iff G e pt).mp hpt.2)).1
  · rw [mul_comm, ← le_div_iff₀ hb]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨pt, hpt, rfl⟩
    rw [le_div_iff₀ hb, mul_comm]
    exact (hM pt hpt.1 e he ((mem_switchOffSet_iff G e pt).mp hpt.2)).2

end ShortestPathAndCompactness

section DijkstraBridge

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Bus carrier for the directed non-switchable quiver of `G`, avoiding orphan `Quiver`
instances on bare `V`. -/
@[expose] def NonSwitchableNode (_G : PowerGrid V E) : Type _ := V

/-- Equivalence between `NonSwitchableNode G` and `V`. -/
@[expose] def nonSwitchableNodeEquiv (G : PowerGrid V E) : NonSwitchableNode G ≃ V :=
  Equiv.refl V

instance (G : PowerGrid V E) : Fintype (NonSwitchableNode G) :=
  inferInstanceAs (Fintype V)

instance [DecidableEq V] (G : PowerGrid V E) : DecidableEq (NonSwitchableNode G) :=
  inferInstanceAs (DecidableEq V)

/-- Directed non-switchable transmission-line arcs from `u` to `v` in `G`, distinguishing
forward and backward traversals so asymmetric capacities `F_{nm}, F_{mn}` are preserved. -/
inductive NonSwitchableArc (G : PowerGrid V E) (u v : NonSwitchableNode G) : Type _
  | fwd (e : E) (he : e ∉ G.switchable) (hsrc : G.src e = u) (hdst : G.dst e = v) :
      NonSwitchableArc G u v
  | bwd (e : E) (he : e ∉ G.switchable) (hdst : G.dst e = u) (hsrc : G.src e = v) :
      NonSwitchableArc G u v

instance instQuiverNonSwitchableNode (G : PowerGrid V E) :
    Quiver (NonSwitchableNode G) where
  Hom u v := NonSwitchableArc G u v

noncomputable instance instFintypeNonSwitchableArc (G : PowerGrid V E)
    (u v : NonSwitchableNode G) : Fintype (u ⟶ v) := by
  classical
  exact Fintype.ofEquiv
    ({e : E // e ∉ G.switchable ∧ G.src e = u ∧ G.dst e = v} ⊕
      {e : E // e ∉ G.switchable ∧ G.dst e = u ∧ G.src e = v})
    ⟨fun
      | Sum.inl ⟨e, he, hs, hd⟩ => NonSwitchableArc.fwd e he hs hd
      | Sum.inr ⟨e, he, hd, hs⟩ => NonSwitchableArc.bwd e he hd hs,
     fun
      | NonSwitchableArc.fwd e he hs hd => Sum.inl ⟨e, he, hs, hd⟩
      | NonSwitchableArc.bwd e he hd hs => Sum.inr ⟨e, he, hd, hs⟩,
     fun x ↦ by rcases x with ⟨e, he, hs, hd⟩ | ⟨e, he, hd, hs⟩ <;> rfl,
     fun x ↦ by rcases x with ⟨e, he, hs, hd⟩ | ⟨e, he, hd, hs⟩ <;> rfl⟩

/-- Non-switchable directed arc weight `F_{ij} / b_{ij}` (forward) or `F_{ji} / b_{ij}`
(backward) matching Eq. (5) of `arXiv:2306.02784v2`. -/
@[expose] noncomputable def nonSwitchableArcCost (G : PowerGrid V E) (F : DirectionalCap E)
    {u v : NonSwitchableNode G} : (u ⟶ v) → ℝ
  | NonSwitchableArc.fwd e _ _ _ => F.fwd e / G.susceptance e
  | NonSwitchableArc.bwd e _ _ _ => F.bwd e / G.susceptance e

@[simp]
lemma nonSwitchableArcCost_fwd (G : PowerGrid V E) (F : DirectionalCap E)
    {u v : NonSwitchableNode G} (e : E) (he : e ∉ G.switchable) (hs : G.src e = u)
    (hd : G.dst e = v) :
    nonSwitchableArcCost G F (NonSwitchableArc.fwd e he hs hd) = F.fwd e / G.susceptance e := rfl

@[simp]
lemma nonSwitchableArcCost_bwd (G : PowerGrid V E) (F : DirectionalCap E)
    {u v : NonSwitchableNode G} (e : E) (he : e ∉ G.switchable) (hd : G.dst e = u)
    (hs : G.src e = v) :
    nonSwitchableArcCost G F (NonSwitchableArc.bwd e he hd hs) = F.bwd e / G.susceptance e := rfl

lemma nonSwitchableArcCost_nonneg {G : PowerGrid V E} {F : DirectionalCap E} (hF : 0 ≤ F) :
    ∀ ⦃u v : NonSwitchableNode G⦄ (e : u ⟶ v), 0 ≤ nonSwitchableArcCost G F e
  | _, _, NonSwitchableArc.fwd e _ _ _ => div_nonneg (hF.1 e) (le_of_lt (G.susceptance_pos e))
  | _, _, NonSwitchableArc.bwd e _ _ _ => div_nonneg (hF.2 e) (le_of_lt (G.susceptance_pos e))

private def quiverPathOfDirectedWalk {G : PowerGrid V E} :
    ∀ {u v : V}, DirectedLineWalk G u v →
      Quiver.Path ((nonSwitchableNodeEquiv G).symm u) ((nonSwitchableNodeEquiv G).symm v)
  | _, _, .nil _ => Quiver.Path.nil
  | u, _, .consFwd (v := v) e he hs hd tail =>
      let arc : (nonSwitchableNodeEquiv G).symm u ⟶ (nonSwitchableNodeEquiv G).symm v :=
        NonSwitchableArc.fwd e he hs hd
      (Quiver.Hom.toPath arc).comp (quiverPathOfDirectedWalk tail)
  | u, _, .consBwd (v := v) e he hd hs tail =>
      let arc : (nonSwitchableNodeEquiv G).symm u ⟶ (nonSwitchableNodeEquiv G).symm v :=
        NonSwitchableArc.bwd e he hd hs
      (Quiver.Hom.toPath arc).comp (quiverPathOfDirectedWalk tail)

private lemma addWeight_quiverPathOfDirectedWalk {G : PowerGrid V E} (F : DirectionalCap E) :
    ∀ {u v : V} (w : DirectedLineWalk G u v),
      (quiverPathOfDirectedWalk w).addWeight (nonSwitchableArcCost G F) = walkCost G F w
  | _, _, .nil _ => by
      simp [quiverPathOfDirectedWalk]
  | _, _, .consFwd _ _ _ _ tail => by
      simp [quiverPathOfDirectedWalk, Quiver.Hom.toPath, addWeight_quiverPathOfDirectedWalk F tail]
      rfl
  | _, _, .consBwd _ _ _ _ tail => by
      simp [quiverPathOfDirectedWalk, Quiver.Hom.toPath, addWeight_quiverPathOfDirectedWalk F tail]
      rfl

private def directedWalkOfQuiverPath {G : PowerGrid V E} :
    ∀ {u v : NonSwitchableNode G}, Quiver.Path u v →
      DirectedLineWalk G (nonSwitchableNodeEquiv G u) (nonSwitchableNodeEquiv G v)
  | _, _, Quiver.Path.nil => .nil _
  | _, v, Quiver.Path.cons (b := b) p a =>
      match a with
      | NonSwitchableArc.fwd e he hs hd =>
          (directedWalkOfQuiverPath p).append
            (.consFwd e he (show G.src e = nonSwitchableNodeEquiv G b from hs)
              (show G.dst e = nonSwitchableNodeEquiv G v from hd) (.nil _))
      | NonSwitchableArc.bwd e he hd hs =>
          (directedWalkOfQuiverPath p).append
            (.consBwd e he (show G.dst e = nonSwitchableNodeEquiv G b from hd)
              (show G.src e = nonSwitchableNodeEquiv G v from hs) (.nil _))

private lemma walkCost_directedWalkOfQuiverPath {G : PowerGrid V E} (F : DirectionalCap E) :
    ∀ {u v : NonSwitchableNode G} (p : Quiver.Path u v),
      walkCost G F (directedWalkOfQuiverPath p) = p.addWeight (nonSwitchableArcCost G F)
  | _, _, Quiver.Path.nil => by
      simp [directedWalkOfQuiverPath]
  | _, _, Quiver.Path.cons p a => by
      cases a with
      | fwd e he hs hd =>
          simp [directedWalkOfQuiverPath, walkCost_append, walkCost_directedWalkOfQuiverPath F p]
      | bwd e he hd hs =>
          simp [directedWalkOfQuiverPath, walkCost_append, walkCost_directedWalkOfQuiverPath F p]

/-- Under connected non-switchable lines and nonnegative capacities `0 ≤ F`, `shortestPathDist`
coincides with `Quiver.shortestPathDist` on the directed non-switchable quiver. -/
theorem coe_shortestPathDist_eq_quiverShortestPathDist {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F : DirectionalCap E} (hF : 0 ≤ F) (u v : V) :
    ((shortestPathDist G F u v : ℝ) : WithTop ℝ) =
      Quiver.shortestPathDist (nonSwitchableArcCost G F) u v := by
  have hc : ∀ ⦃a b : NonSwitchableNode G⦄ (e : a ⟶ b), 0 ≤ nonSwitchableArcCost G F e :=
    nonSwitchableArcCost_nonneg hF
  have hcons : Quiver.IsConservativeWeight (nonSwitchableArcCost G F) :=
    Quiver.isConservativeWeight_of_nonneg hc
  refine le_antisymm ?_ ?_
  · refine hcons.le_shortestPathDist_iff.mpr fun p ↦ ?_
    rw [WithTop.coe_le_coe, ← walkCost_directedWalkOfQuiverPath F p]
    exact shortestPathDist_le_walkCost hF (directedWalkOfQuiverPath p)
  · obtain ⟨w₀⟩ := nonempty_directedLineWalk hconn u v
    have hne : Quiver.shortestPathDist (nonSwitchableArcCost G F) u v ≠ ⊤ :=
      hcons.shortestPathDist_ne_top_iff.mpr ⟨quiverPathOfDirectedWalk w₀⟩
    set d : ℝ := (Quiver.shortestPathDist (nonSwitchableArcCost G F) u v).untop hne
    have hd_coe : (d : WithTop ℝ) = Quiver.shortestPathDist (nonSwitchableArcCost G F) u v :=
      WithTop.coe_untop _ hne
    rw [← hd_coe, WithTop.coe_le_coe]
    refine le_shortestPathDist hconn F fun w ↦ ?_
    rw [← WithTop.coe_le_coe, hd_coe, ← addWeight_quiverPathOfDirectedWalk F w]
    exact hcons.shortestPathDist_le_addWeight (quiverPathOfDirectedWalk w)

/-- Under connected non-switchable lines and nonnegative capacities `0 ≤ F`, `shortestPathDist`
coincides with `Quiver.dijkstraDist` on the directed non-switchable quiver. -/
theorem coe_shortestPathDist_eq_dijkstraDist [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F : DirectionalCap E} (hF : 0 ≤ F) (u v : V) :
    ((shortestPathDist G F u v : ℝ) : WithTop ℝ) =
      Quiver.dijkstraDist (nonSwitchableArcCost G F) u v :=
  (coe_shortestPathDist_eq_quiverShortestPathDist hconn hF u v).trans
    (Quiver.dijkstraDist_eq_shortestPathDist (nonSwitchableArcCost_nonneg hF) u v).symm

/-- Fattahi et al.'s forward shortest-path big-M bound `(spBounds G F).fwd e` equals
`G.susceptance e * Quiver.dijkstraDist (nonSwitchableArcCost G F) (G.src e) (G.dst e)`
in `WithTop ℝ`. -/
theorem spBounds_fwd_eq_dijkstraDist [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F : DirectionalCap E} (hF : 0 ≤ F) (e : E) :
    (((spBounds G F).fwd e : ℝ) : WithTop ℝ) =
      (G.susceptance e : WithTop ℝ) *
        Quiver.dijkstraDist (nonSwitchableArcCost G F) (G.src e) (G.dst e) := by
  rw [spBounds_fwd, WithTop.coe_mul, coe_shortestPathDist_eq_dijkstraDist hconn hF]

/-- Fattahi et al.'s backward shortest-path big-M bound `(spBounds G F).bwd e` equals
`G.susceptance e * Quiver.dijkstraDist (nonSwitchableArcCost G F) (G.dst e) (G.src e)`
in `WithTop ℝ`. -/
theorem spBounds_bwd_eq_dijkstraDist [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F : DirectionalCap E} (hF : 0 ≤ F) (e : E) :
    (((spBounds G F).bwd e : ℝ) : WithTop ℝ) =
      (G.susceptance e : WithTop ℝ) *
        Quiver.dijkstraDist (nonSwitchableArcCost G F) (G.dst e) (G.src e) := by
  rw [spBounds_bwd, WithTop.coe_mul, coe_shortestPathDist_eq_dijkstraDist hconn hF]

end DijkstraBridge

end Papers.arxiv_2306_02784
