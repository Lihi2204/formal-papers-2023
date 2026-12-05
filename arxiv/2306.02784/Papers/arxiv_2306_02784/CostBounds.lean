module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvador Pineda, Juan Miguel Morales,
   Álvaro Porras, Concepción Domínguez, "Tight Big-Ms for Optimal Transmission Switching",
   arXiv:2306.02784, https://arxiv.org/abs/2306.02784v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02784.Model

/-!
# DC-OTS Cost Upper Bounds, Greedy Switching Heuristic, and Relative Tightening Metrics

This module formalizes the cost upper bounds, fixed-topology DC-OPF subproblems, Fuller et al.'s
greedy switching heuristic, and relative tightening metrics from Section III-C of Pineda, Morales,
Porras, and Domínguez (`arXiv:2306.02784v1`).

## Main declarations

- `otsOptCost`, `otsOptimalSet`, `bddBelow_genCost_minlp`, `exists_mem_otsOptimalSet`,
  `otsOptCost_le`, `mem_otsOptimalSet_iff`.
- `sum_p_eq_sum_load`, `naiveCostSet`, `naiveCostBound`, `isCompact_naiveCostSet`,
  `bddAbove_naiveCost`, `genCost_le_naiveCostBound`, `relaxedSet_subset_costSet_naiveCostBound`,
  `relaxedSet_inter_costSet_naiveCostBound`.
- `fixedSwitchVec`, `opfFeasibleSet`, `opfCost`, `allConnectedOPFCost`,
  `improvingEraseCandidates`, `fullerGreedySet`, `fullerGreedySet_eq_self_of_no_improving`,
  `greedyCostBound`, `otsOptCost_le_greedy_le_opf_le_naive`.
- `relBigMRange`, `avgRelBigMRange`, `relCapRange`, `avgRelCapRange` and their baseline and
  monotonicity theorems.

## Source correspondence

Compiled source `template.tex` (`arXiv:2306.02784v1`, Section III-C):
- Naive cost bound `\label{eq:cost_naive}`: `naiveCostSet`, `naiveCostBound`,
  `genCost_le_naiveCostBound`, `relaxedSet_inter_costSet_naiveCostBound`.
- Fixed-topology DC-OPF & Fuller et al. greedy heuristic: `fixedSwitchVec`, `opfFeasibleSet`,
  `opfCost`, `allConnectedOPFCost`, `fullerGreedySet`, `greedyCostBound`,
  `otsOptCost_le_greedy_le_opf_le_naive`.
- Relative big-M range `\delta^M_{nm}`, `\Delta^M` and line capacity range `\delta^L_{nm}`,
  `\Delta^L`: `relBigMRange`, `avgRelBigMRange`, `relCapRange`, `avgRelCapRange`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_02784

open scoped BigOperators

section OptimalObjective

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Optimal generation cost `z^*` of the DC-OTS problem over `minlpFeasibleSet G F`. -/
noncomputable def otsOptCost (G : PowerGrid V E) (F : DirectionalCap E) : ℝ :=
  sInf (genCost G '' minlpFeasibleSet G F)

lemma otsOptCost_def (G : PowerGrid V E) (F : DirectionalCap E) :
    otsOptCost G F = sInf (genCost G '' minlpFeasibleSet G F) := by
  simp only [otsOptCost]

/-- Set of optimal primal solutions achieving `otsOptCost G F` on `minlpFeasibleSet G F`. -/
def otsOptimalSet (G : PowerGrid V E) (F : DirectionalCap E) : Set (SwitchingDispatch V E) :=
  {pt ∈ minlpFeasibleSet G F | genCost G pt = otsOptCost G F}

@[simp]
lemma mem_otsOptimalSet_iff (G : PowerGrid V E) (F : DirectionalCap E)
    (pt : SwitchingDispatch V E) :
    pt ∈ otsOptimalSet G F ↔ pt ∈ minlpFeasibleSet G F ∧ genCost G pt = otsOptCost G F := by
  simp only [otsOptimalSet, Set.mem_ofPred_eq]

lemma otsOptimalSet_subset_minlp (G : PowerGrid V E) (F : DirectionalCap E) :
    otsOptimalSet G F ⊆ minlpFeasibleSet G F := by
  intro pt hpt
  exact ((mem_otsOptimalSet_iff G F pt).mp hpt).1

/-- Under connected non-switchable lines, generation cost is bounded below on the MINLP
DC-OTS feasible set. -/
theorem bddBelow_genCost_minlp {G : PowerGrid V E} (hconn : G.nonSwitchableGraph.Connected)
    (F : DirectionalCap E) :
    BddBelow (genCost G '' minlpFeasibleSet G F) :=
  ((isCompact_minlpFeasibleSet hconn F).image (continuous_genCost G)).bddBelow

/-- Every feasible point of `minlpFeasibleSet G F` has generation cost at least `otsOptCost G F`. -/
theorem otsOptCost_le {G : PowerGrid V E} (hconn : G.nonSwitchableGraph.Connected)
    {F : DirectionalCap E} {pt : SwitchingDispatch V E} (hpt : pt ∈ minlpFeasibleSet G F) :
    otsOptCost G F ≤ genCost G pt := by
  rw [otsOptCost_def]
  exact csInf_le (bddBelow_genCost_minlp hconn F) ⟨pt, hpt, rfl⟩

/-- Whenever `minlpFeasibleSet G F` is nonempty and non-switchable lines form a connected graph,
an optimal DC-OTS dispatch exists. -/
theorem exists_mem_otsOptimalSet {G : PowerGrid V E} (hconn : G.nonSwitchableGraph.Connected)
    {F : DirectionalCap E} (hne : (minlpFeasibleSet G F).Nonempty) :
    (otsOptimalSet G F).Nonempty := by
  obtain ⟨pt, hpt, hmin⟩ :=
    (isCompact_minlpFeasibleSet hconn F).exists_isMinOn hne (continuous_genCost G).continuousOn
  refine ⟨pt, (mem_otsOptimalSet_iff G F pt).mpr ⟨hpt, le_antisymm ?_ (otsOptCost_le hconn hpt)⟩⟩
  rw [otsOptCost_def]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hmin hy

end OptimalObjective

section NaiveCostBound

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Summing nodal power balance across all buses cancels line flows via Kirchhoff conservation,
equating total generation `∑_n p_n` to total demand `∑_n d_n`. -/
theorem sum_p_eq_sum_load [DecidableEq V] {G : PowerGrid V E} {F : DirectionalCap E}
    {pt : SwitchingDispatch V E} (hcore : SatisfiesCoreConstraints G F pt) :
    ∑ n : V, pt.p n = ∑ n : V, G.load n := by
  have hbal := ((satisfiesCoreConstraints_def G F pt).mp hcore).2.1
  have hsum :
      ∑ n : V, ((∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = n), pt.f e) -
        (∑ e ∈ Finset.univ.filter (fun e ↦ G.dst e = n), pt.f e)) =
      ∑ n : V, (pt.p n - G.load n) :=
    Finset.sum_congr rfl fun n _ ↦ hbal n
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_fiberwise Finset.univ G.src pt.f,
    Finset.sum_fiberwise Finset.univ G.dst pt.f, sub_self] at hsum
  exact sub_eq_zero.mp hsum.symm

/-- Feasible generation dispatch set for the naive cost upper bound, retaining standing generator
limits `p̲_n ≤ p_n ≤ p̄_n` and total power balance `∑_n p_n = ∑_n d_n` while disregarding
transmission network constraints. -/
def naiveCostSet (G : PowerGrid V E) : Set (V → ℝ) :=
  {p | (∑ n : V, p n = ∑ n : V, G.load n) ∧ ∀ n : V, G.pMin n ≤ p n ∧ p n ≤ G.pMax n}

lemma naiveCostSet_def (G : PowerGrid V E) :
    naiveCostSet G =
      {p | (∑ n : V, p n = ∑ n : V, G.load n) ∧ ∀ n : V, G.pMin n ≤ p n ∧ p n ≤ G.pMax n} := by
  simp only [naiveCostSet]

@[simp]
lemma mem_naiveCostSet_iff (G : PowerGrid V E) (p : V → ℝ) :
    p ∈ naiveCostSet G ↔
      (∑ n : V, p n = ∑ n : V, G.load n) ∧ ∀ n : V, G.pMin n ≤ p n ∧ p n ≤ G.pMax n := by
  simp only [naiveCostSet, Set.mem_ofPred_eq]

/-- Naive upper bound `\overline{C}^N` on total generation cost, obtained by maximizing
`∑_n c_n p_n` over `naiveCostSet G`. -/
noncomputable def naiveCostBound (G : PowerGrid V E) : ℝ :=
  sSup ((fun p ↦ ∑ n : V, G.cost n * p n) '' naiveCostSet G)

lemma naiveCostBound_def (G : PowerGrid V E) :
    naiveCostBound G = sSup ((fun p ↦ ∑ n : V, G.cost n * p n) '' naiveCostSet G) := by
  simp only [naiveCostBound]

/-- The naive dispatch set `naiveCostSet G` is compact in `V → ℝ`. -/
theorem isCompact_naiveCostSet (G : PowerGrid V E) : IsCompact (naiveCostSet G) := by
  have hclosed_bal : IsClosed {p : V → ℝ | ∑ n : V, p n = ∑ n : V, G.load n} :=
    isClosed_eq (continuous_finsetSum Finset.univ fun n _ ↦ continuous_apply n) continuous_const
  have hclosed_lim : IsClosed {p : V → ℝ | ∀ n : V, G.pMin n ≤ p n ∧ p n ≤ G.pMax n} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun n ↦ IsClosed.and
      (isClosed_le continuous_const (continuous_apply n))
      (isClosed_le (continuous_apply n) continuous_const)
  have hclosed : IsClosed (naiveCostSet G) := by
    have heq : naiveCostSet G =
        {p : V → ℝ | ∑ n : V, p n = ∑ n : V, G.load n} ∩
          {p : V → ℝ | ∀ n : V, G.pMin n ≤ p n ∧ p n ≤ G.pMax n} := by
      ext p
      simp only [mem_naiveCostSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [heq]
    exact hclosed_bal.inter hclosed_lim
  refine (isCompact_Icc (a := G.pMin) (b := G.pMax)).of_isClosed_subset hclosed ?_
  intro p hp
  have hp' := ((mem_naiveCostSet_iff G p).mp hp).2
  exact ⟨fun n ↦ (hp' n).1, fun n ↦ (hp' n).2⟩

/-- Total generation cost is bounded above over `naiveCostSet G`. -/
theorem bddAbove_naiveCost (G : PowerGrid V E) :
    BddAbove ((fun p ↦ ∑ n : V, G.cost n * p n) '' naiveCostSet G) :=
  ((isCompact_naiveCostSet G).image
    (continuous_finsetSum Finset.univ fun n _ ↦
      continuous_const.mul (continuous_apply n))).bddAbove

/-- Every primal point satisfying the core linear network constraints has generation cost at
most `naiveCostBound G`. -/
theorem genCost_le_naiveCostBound [DecidableEq V] {G : PowerGrid V E} {F : DirectionalCap E}
    {pt : SwitchingDispatch V E} (hcore : SatisfiesCoreConstraints G F pt) :
    genCost G pt ≤ naiveCostBound G := by
  have hlim := ((satisfiesCoreConstraints_def G F pt).mp hcore).2.2.1
  have hmem : pt.p ∈ naiveCostSet G :=
    (mem_naiveCostSet_iff G pt.p).mpr ⟨sum_p_eq_sum_load hcore, hlim⟩
  rw [naiveCostBound_def, genCost_def]
  exact le_csSup (bddAbove_naiveCost G) ⟨pt.p, hmem, rfl⟩

/-- Every point of the continuous LP relaxation `relaxedSet G F M` satisfies the naive cost
upper bound. -/
theorem relaxedSet_subset_costSet_naiveCostBound [DecidableEq V] (G : PowerGrid V E)
    (F M : DirectionalCap E) :
    relaxedSet G F M ⊆ costSet G (naiveCostBound G) := by
  intro pt hpt
  rw [mem_costSet_iff]
  exact genCost_le_naiveCostBound ((mem_relaxedSet_iff G F M pt).mp hpt).1

/-- Intersecting `relaxedSet G F M` with the naive cost sublevel set `costSet G (naiveCostBound G)`
leaves the LP relaxation unchanged. -/
theorem relaxedSet_inter_costSet_naiveCostBound [DecidableEq V] (G : PowerGrid V E)
    (F M : DirectionalCap E) :
    relaxedSet G F M ∩ costSet G (naiveCostBound G) = relaxedSet G F M :=
  Set.inter_eq_left.mpr (relaxedSet_subset_costSet_naiveCostBound G F M)

end NaiveCostBound

section OPFAndFullerGreedy

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Fixed binary switching vector `x(S)` connecting all non-switchable lines and the
switchable lines in `S`, while disconnecting `ℒ_S \ S`. -/
noncomputable def fixedSwitchVec (G : PowerGrid V E) (S : Finset E) : E → ℝ :=
  fun e ↦ @ite _ (e ∉ G.switchable ∨ e ∈ S) (Classical.propDecidable _) 1 0

@[simp]
lemma fixedSwitchVec_apply (G : PowerGrid V E) (S : Finset E) (e : E) :
    fixedSwitchVec G S e =
      @ite _ (e ∉ G.switchable ∨ e ∈ S) (Classical.propDecidable _) 1 0 := by
  simp only [fixedSwitchVec]

lemma fixedSwitchVec_def (G : PowerGrid V E) (S : Finset E) :
    fixedSwitchVec G S =
      fun e ↦ @ite _ (e ∉ G.switchable ∨ e ∈ S) (Classical.propDecidable _) 1 0 :=
  funext (fixedSwitchVec_apply G S)

lemma fixedSwitchVec_of_not_mem_switchable (G : PowerGrid V E) (S : Finset E) {e : E}
    (he : e ∉ G.switchable) : fixedSwitchVec G S e = 1 := by
  rw [fixedSwitchVec_apply]
  split_ifs with h
  · rfl
  · exact absurd (Or.inl he) h

lemma fixedSwitchVec_of_mem (G : PowerGrid V E) {S : Finset E} {e : E} (he : e ∈ S) :
    fixedSwitchVec G S e = 1 := by
  rw [fixedSwitchVec_apply]
  split_ifs with h
  · rfl
  · exact absurd (Or.inr he) h

lemma fixedSwitchVec_of_mem_switchable_not_mem (G : PowerGrid V E) {S : Finset E} {e : E}
    (hes : e ∈ G.switchable) (heS : e ∉ S) : fixedSwitchVec G S e = 0 := by
  rw [fixedSwitchVec_apply]
  split_ifs with h
  · exact absurd h (not_or.mpr ⟨not_not.mpr hes, heS⟩)
  · rfl

lemma isBinarySwitch_fixedSwitchVec (G : PowerGrid V E) (S : Finset E) :
    IsBinarySwitch G (fixedSwitchVec G S) := by
  rw [isBinarySwitch_def]
  refine ⟨fun e he ↦ ?_, fun e he ↦ fixedSwitchVec_of_not_mem_switchable G S he⟩
  by_cases heS : e ∈ S
  · exact Or.inr (fixedSwitchVec_of_mem G heS)
  · exact Or.inl (fixedSwitchVec_of_mem_switchable_not_mem G he heS)

/-- Fixed-topology DC-OPF feasible set obtained by fixing the binary switching vector to
`fixedSwitchVec G S`. -/
def opfFeasibleSet [DecidableEq V] (G : PowerGrid V E) (F : DirectionalCap E) (S : Finset E) :
    Set (SwitchingDispatch V E) :=
  {pt ∈ minlpFeasibleSet G F | pt.x = fixedSwitchVec G S}

@[simp]
lemma mem_opfFeasibleSet_iff [DecidableEq V] (G : PowerGrid V E) (F : DirectionalCap E)
    (S : Finset E) (pt : SwitchingDispatch V E) :
    pt ∈ opfFeasibleSet G F S ↔ pt ∈ minlpFeasibleSet G F ∧ pt.x = fixedSwitchVec G S := by
  simp only [opfFeasibleSet, Set.mem_ofPred_eq]

/-- Every feasible point of a fixed-topology DC-OPF subproblem is feasible for the full MINLP
DC-OTS problem. -/
theorem opfFeasibleSet_subset_minlp [DecidableEq V] (G : PowerGrid V E) (F : DirectionalCap E)
    (S : Finset E) :
    opfFeasibleSet G F S ⊆ minlpFeasibleSet G F := by
  intro pt hpt
  exact ((mem_opfFeasibleSet_iff G F S pt).mp hpt).1

/-- Optimal generation cost of the fixed-topology DC-OPF problem with active switchable set `S`. -/
noncomputable def opfCost [DecidableEq V] (G : PowerGrid V E) (F : DirectionalCap E)
    (S : Finset E) : ℝ :=
  sInf (genCost G '' opfFeasibleSet G F S)

lemma opfCost_def [DecidableEq V] (G : PowerGrid V E) (F : DirectionalCap E) (S : Finset E) :
    opfCost G F S = sInf (genCost G '' opfFeasibleSet G F S) := by
  simp only [opfCost]

/-- Optimal generation cost `\overline{C}^O` of the DC-OPF problem with all switchable lines
connected (`S = ℒ_S`). -/
noncomputable def allConnectedOPFCost [DecidableEq V] (G : PowerGrid V E)
    (F : DirectionalCap E) : ℝ :=
  opfCost G F G.switchable

lemma allConnectedOPFCost_def [DecidableEq V] (G : PowerGrid V E) (F : DirectionalCap E) :
    allConnectedOPFCost G F = opfCost G F G.switchable := by
  simp only [allConnectedOPFCost]

private lemma isCompact_opfFeasibleSet [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F : DirectionalCap E) (S : Finset E) :
    IsCompact (opfFeasibleSet G F S) := by
  have hclosed : IsClosed {pt : SwitchingDispatch V E | pt.x = fixedSwitchVec G S} := by
    have heq : {pt : SwitchingDispatch V E | pt.x = fixedSwitchVec G S} =
        {pt : SwitchingDispatch V E | ∀ e : E, pt.x e = fixedSwitchVec G S e} := by
      ext pt
      simp only [Set.mem_ofPred_eq, funext_iff]
    rw [heq]
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun e ↦ isClosed_eq (SwitchingDispatch.continuous_x e) continuous_const
  have hset : opfFeasibleSet G F S =
      minlpFeasibleSet G F ∩ {pt : SwitchingDispatch V E | pt.x = fixedSwitchVec G S} := by
    ext pt
    simp only [mem_opfFeasibleSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [hset]
  exact (isCompact_minlpFeasibleSet hconn F).inter_right hclosed

private lemma bddBelow_genCost_opf [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F : DirectionalCap E) (S : Finset E) :
    BddBelow (genCost G '' opfFeasibleSet G F S) :=
  ((isCompact_opfFeasibleSet hconn F S).image (continuous_genCost G)).bddBelow

private lemma opfCost_le [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F : DirectionalCap E} {S : Finset E}
    {pt : SwitchingDispatch V E} (hpt : pt ∈ opfFeasibleSet G F S) :
    opfCost G F S ≤ genCost G pt := by
  rw [opfCost_def]
  exact csInf_le (bddBelow_genCost_opf hconn F S) ⟨pt, hpt, rfl⟩

/-- Any feasible fixed-topology DC-OPF cost provides an upper bound on the optimal DC-OTS
generation cost. -/
theorem otsOptCost_le_opfCost [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F : DirectionalCap E} {S : Finset E}
    (hne : (opfFeasibleSet G F S).Nonempty) :
    otsOptCost G F ≤ opfCost G F S := by
  rw [opfCost_def]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨pt, hpt, rfl⟩
  exact otsOptCost_le hconn (opfFeasibleSet_subset_minlp G F S hpt)

/-- Any feasible fixed-topology DC-OPF cost is bounded above by the naive generation cost
bound `naiveCostBound G`. -/
theorem opfCost_le_naiveCostBound [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F : DirectionalCap E} {S : Finset E}
    (hne : (opfFeasibleSet G F S).Nonempty) :
    opfCost G F S ≤ naiveCostBound G := by
  obtain ⟨pt, hpt⟩ := hne
  have hminlp := opfFeasibleSet_subset_minlp G F S hpt
  have hcore := ((mem_minlpFeasibleSet_iff G F pt).mp hminlp).1
  exact (opfCost_le hconn hpt).trans (genCost_le_naiveCostBound hcore)

/-- Candidate lines in `S` whose disconnection preserves fixed-topology DC-OPF feasibility and
strictly decreases the optimal generation cost. -/
noncomputable def improvingEraseCandidates [DecidableEq V] (G : PowerGrid V E)
    (F : DirectionalCap E) (S : Finset E) : Finset E :=
  let _ : DecidableEq E := Classical.decEq E
  @Finset.filter E
    (fun e ↦ (opfFeasibleSet G F (S.erase e)).Nonempty ∧ opfCost G F (S.erase e) < opfCost G F S)
    (fun _ ↦ Classical.propDecidable _) S

private lemma mem_improvingEraseCandidates_iff [DecidableEq V] (G : PowerGrid V E)
    (F : DirectionalCap E) (S : Finset E) (e : E) :
    e ∈ improvingEraseCandidates G F S ↔
      e ∈ S ∧ (opfFeasibleSet G F (@Finset.erase E (Classical.decEq E) S e)).Nonempty ∧
        opfCost G F (@Finset.erase E (Classical.decEq E) S e) < opfCost G F S := by
  rw [improvingEraseCandidates]
  exact @Finset.mem_filter E
    (fun e' ↦
      (opfFeasibleSet G F (@Finset.erase E (Classical.decEq E) S e')).Nonempty ∧
      opfCost G F (@Finset.erase E (Classical.decEq E) S e') < opfCost G F S)
    (fun _ ↦ Classical.propDecidable _) S e

/-- Greedy switching heuristic of Fuller et al. (2012): starting from active switchable set `S`,
iteratively disconnects a switchable line `e ∈ S` whose removal yields the lowest feasible DC-OPF
cost, terminating when no single-line disconnection strictly improves cost. -/
noncomputable def fullerGreedySet [DecidableEq V] (G : PowerGrid V E) (F : DirectionalCap E)
    (S : Finset E) : Finset E :=
  let _ : DecidableEq E := Classical.decEq E
  let cand := improvingEraseCandidates G F S
  @dite _ cand.Nonempty (Classical.propDecidable _)
    (fun hcand ↦
      let hex := Finset.exists_min_image cand (fun e ↦ opfCost G F (S.erase e)) hcand
      let eStar := Classical.choose hex
      have heStar_mem : eStar ∈ S :=
        ((mem_improvingEraseCandidates_iff G F S eStar).mp (Classical.choose_spec hex).1).1
      have _hcard : (S.erase eStar).card < S.card := Finset.card_erase_lt_of_mem heStar_mem
      fullerGreedySet G F (S.erase eStar))
    (fun _ ↦ S)
termination_by S.card

/-- Heuristic upper bound `\overline{C}^H` on total generation cost produced by Fuller et al.'s
greedy switching algorithm starting from all switchable lines connected (`S = ℒ_S`). -/
noncomputable def greedyCostBound [DecidableEq V] (G : PowerGrid V E)
    (F : DirectionalCap E) : ℝ :=
  opfCost G F (fullerGreedySet G F G.switchable)

lemma greedyCostBound_def [DecidableEq V] (G : PowerGrid V E) (F : DirectionalCap E) :
    greedyCostBound G F = opfCost G F (fullerGreedySet G F G.switchable) := by
  simp only [greedyCostBound]

private lemma fullerGreedySet_step_eq [DecidableEq V] (G : PowerGrid V E) (F : DirectionalCap E)
    (S : Finset E) :
    fullerGreedySet G F S =
      @dite _ (improvingEraseCandidates G F S).Nonempty (Classical.propDecidable _)
        (fun hcand ↦
          let eStar := Classical.choose
            (Finset.exists_min_image (improvingEraseCandidates G F S)
              (fun e ↦ opfCost G F (@Finset.erase E (Classical.decEq E) S e)) hcand)
          fullerGreedySet G F (@Finset.erase E (Classical.decEq E) S eStar))
        (fun _ ↦ S) := by
  conv_lhs => rw [fullerGreedySet]

/-- Fuller's greedy switching heuristic only removes lines from the initial active set `S`. -/
theorem fullerGreedySet_subset [DecidableEq V] (G : PowerGrid V E) (F : DirectionalCap E)
    (S : Finset E) :
    fullerGreedySet G F S ⊆ S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    subst hn
    rw [fullerGreedySet_step_eq]
    split_ifs with hcand
    · let eStar := Classical.choose
        (Finset.exists_min_image (improvingEraseCandidates G F S)
          (fun e ↦ opfCost G F (@Finset.erase E (Classical.decEq E) S e)) hcand)
      have heStar_mem : eStar ∈ S :=
        ((mem_improvingEraseCandidates_iff G F S eStar).mp
          (Classical.choose_spec
            (Finset.exists_min_image (improvingEraseCandidates G F S)
              (fun e ↦ opfCost G F (@Finset.erase E (Classical.decEq E) S e)) hcand)).1).1
      exact (ih (@Finset.erase E (Classical.decEq E) S eStar).card
        (@Finset.card_erase_lt_of_mem E S eStar (Classical.decEq E) heStar_mem)
        (@Finset.erase E (Classical.decEq E) S eStar) rfl).trans
        (@Finset.erase_subset E (Classical.decEq E) eStar S)
    · exact Finset.Subset.refl S

private lemma fullerGreedySet_feasible_and_cost [DecidableEq V] (G : PowerGrid V E)
    (F : DirectionalCap E) (S : Finset E) (hne : (opfFeasibleSet G F S).Nonempty) :
    (opfFeasibleSet G F (fullerGreedySet G F S)).Nonempty ∧
    opfCost G F (fullerGreedySet G F S) ≤ opfCost G F S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    subst hn
    rw [fullerGreedySet_step_eq]
    split_ifs with hcand
    · let hex := Finset.exists_min_image (improvingEraseCandidates G F S)
        (fun e ↦ opfCost G F (@Finset.erase E (Classical.decEq E) S e)) hcand
      let eStar := Classical.choose hex
      have heStar_cand :=
        (mem_improvingEraseCandidates_iff G F S eStar).mp (Classical.choose_spec hex).1
      obtain ⟨hne', hle'⟩ := ih (@Finset.erase E (Classical.decEq E) S eStar).card
        (@Finset.card_erase_lt_of_mem E S eStar (Classical.decEq E) heStar_cand.1)
        (@Finset.erase E (Classical.decEq E) S eStar) heStar_cand.2.1 rfl
      exact ⟨hne', hle'.trans (le_of_lt heStar_cand.2.2)⟩
    · exact ⟨hne, le_rfl⟩

/-- Whenever the initial topology `S` is OPF-feasible, the greedy topology returned by
`fullerGreedySet G F S` remains OPF-feasible. -/
theorem opfFeasibleSet_fullerGreedySet_nonempty [DecidableEq V] (G : PowerGrid V E)
    (F : DirectionalCap E) (S : Finset E) (hne : (opfFeasibleSet G F S).Nonempty) :
    (opfFeasibleSet G F (fullerGreedySet G F S)).Nonempty :=
  (fullerGreedySet_feasible_and_cost G F S hne).1

/-- Whenever the initial topology `S` is OPF-feasible, Fuller's greedy switching heuristic
produces a cost no higher than the initial fixed-topology OPF cost. -/
theorem opfCost_fullerGreedySet_le [DecidableEq V] (G : PowerGrid V E) (F : DirectionalCap E)
    (S : Finset E) (hne : (opfFeasibleSet G F S).Nonempty) :
    opfCost G F (fullerGreedySet G F S) ≤ opfCost G F S :=
  (fullerGreedySet_feasible_and_cost G F S hne).2

/-- If no single-line disconnection in `S` strictly improves the feasible DC-OPF objective,
`fullerGreedySet G F S` terminates immediately and returns `S`. -/
theorem fullerGreedySet_eq_self_of_no_improving [DecidableEq V] [hdecE : DecidableEq E]
    (G : PowerGrid V E) (F : DirectionalCap E) (S : Finset E)
    (hno : ∀ e ∈ S, (opfFeasibleSet G F (S.erase e)).Nonempty →
      opfCost G F S ≤ opfCost G F (S.erase e)) :
    fullerGreedySet G F S = S := by
  rw [fullerGreedySet_step_eq]
  split_ifs with hcand
  · obtain ⟨e, he⟩ := hcand
    rw [mem_improvingEraseCandidates_iff] at he
    have hsub : Classical.decEq E = hdecE := Subsingleton.elim _ _
    rw [hsub] at he
    exact absurd he.2.2 (not_lt_of_ge (hno e he.1 he.2.1))
  · rfl

/-- At termination of Fuller's greedy switching heuristic, disconnecting any single remaining
line `e ∈ fullerGreedySet G F S` cannot strictly improve the feasible DC-OPF cost. -/
theorem fullerGreedySet_no_improving_erase [DecidableEq V] [hdecE : DecidableEq E]
    (G : PowerGrid V E) (F : DirectionalCap E) (S : Finset E)
    {e : E} (he : e ∈ fullerGreedySet G F S)
    (hne : (opfFeasibleSet G F ((fullerGreedySet G F S).erase e)).Nonempty) :
    opfCost G F (fullerGreedySet G F S) ≤
      opfCost G F ((fullerGreedySet G F S).erase e) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    subst hn
    rw [fullerGreedySet_step_eq] at he hne ⊢
    split_ifs at he hne ⊢ with hcand
    · let hex := Finset.exists_min_image (improvingEraseCandidates G F S)
        (fun e' ↦ opfCost G F (@Finset.erase E (Classical.decEq E) S e')) hcand
      let eStar := Classical.choose hex
      have heStar_mem : eStar ∈ S :=
        ((mem_improvingEraseCandidates_iff G F S eStar).mp (Classical.choose_spec hex).1).1
      exact ih (@Finset.erase E (Classical.decEq E) S eStar).card
        (@Finset.card_erase_lt_of_mem E S eStar (Classical.decEq E) heStar_mem)
        (@Finset.erase E (Classical.decEq E) S eStar) he hne rfl
    · refine le_of_not_gt fun hlt ↦ hcand ⟨e, ?_⟩
      rw [mem_improvingEraseCandidates_iff]
      have hsub : Classical.decEq E = hdecE := Subsingleton.elim _ _
      rw [hsub]
      exact ⟨he, hne, hlt⟩

/-- Cost upper-bound sandwich (Section III-C): whenever the all-connected DC-OPF problem is
feasible under baseline capacities `F^0 = G.cap` and non-switchable lines are connected,
`z^* ≤ \overline{C}^H ≤ \overline{C}^O ≤ \overline{C}^N`. -/
theorem otsOptCost_le_greedy_le_opf_le_naive [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected)
    (hne : (opfFeasibleSet G G.cap G.switchable).Nonempty) :
    otsOptCost G G.cap ≤ greedyCostBound G G.cap ∧
    greedyCostBound G G.cap ≤ allConnectedOPFCost G G.cap ∧
    allConnectedOPFCost G G.cap ≤ naiveCostBound G := by
  refine ⟨?_, ?_, ?_⟩
  · rw [greedyCostBound_def]
    exact otsOptCost_le_opfCost hconn
      (opfFeasibleSet_fullerGreedySet_nonempty G G.cap G.switchable hne)
  · rw [greedyCostBound_def, allConnectedOPFCost_def]
    exact opfCost_fullerGreedySet_le G G.cap G.switchable hne
  · rw [allConnectedOPFCost_def]
    exact opfCost_le_naiveCostBound hconn hne

end OPFAndFullerGreedy

section RelativeMetrics

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Relative big-M range `\delta^M_{nm} = 100 (M_{nm} + M_{mn}) / (2 M^0_{nm})` (in percent)
of a switchable line relative to Fattahi et al.'s baseline `M^0 = 𝒮𝒫(F^0)`. -/
noncomputable def relBigMRange (G : PowerGrid V E) (M : DirectionalCap E) (e : E) : ℝ :=
  100 * ((M.fwd e + M.bwd e) / (2 * (spBounds G G.cap).fwd e))

@[simp]
lemma relBigMRange_apply (G : PowerGrid V E) (M : DirectionalCap E) (e : E) :
    relBigMRange G M e = 100 * ((M.fwd e + M.bwd e) / (2 * (spBounds G G.cap).fwd e)) := by
  simp only [relBigMRange]

lemma relBigMRange_def (G : PowerGrid V E) (M : DirectionalCap E) :
    relBigMRange G M = fun e ↦ 100 * ((M.fwd e + M.bwd e) / (2 * (spBounds G G.cap).fwd e)) :=
  funext (relBigMRange_apply G M)

/-- Average relative big-M range `\Delta^M = (\sum_{nm \in \mathcal{L}_S} \delta^M_{nm}) /
|\mathcal{L}_S|` across switchable transmission lines. -/
noncomputable def avgRelBigMRange (G : PowerGrid V E) (M : DirectionalCap E) : ℝ :=
  (∑ e ∈ G.switchable, relBigMRange G M e) / (G.switchable.card : ℝ)

lemma avgRelBigMRange_def (G : PowerGrid V E) (M : DirectionalCap E) :
    avgRelBigMRange G M = (∑ e ∈ G.switchable, relBigMRange G M e) / (G.switchable.card : ℝ) := by
  simp only [avgRelBigMRange]

/-- Relative transmission line flow range `\delta^L_{nm} = 100 (F_{nm} + F_{mn}) / (2 F^0_{nm})`
(in percent) relative to baseline capacities `F^0 = G.cap`. -/
noncomputable def relCapRange (G : PowerGrid V E) (F : DirectionalCap E) (e : E) : ℝ :=
  100 * ((F.fwd e + F.bwd e) / (2 * G.cap.fwd e))

@[simp]
lemma relCapRange_apply (G : PowerGrid V E) (F : DirectionalCap E) (e : E) :
    relCapRange G F e = 100 * ((F.fwd e + F.bwd e) / (2 * G.cap.fwd e)) := by
  simp only [relCapRange]

lemma relCapRange_def (G : PowerGrid V E) (F : DirectionalCap E) :
    relCapRange G F = fun e ↦ 100 * ((F.fwd e + F.bwd e) / (2 * G.cap.fwd e)) :=
  funext (relCapRange_apply G F)

/-- Average relative transmission line flow range `\Delta^L = (\sum_{nm \in \mathcal{L}}
\delta^L_{nm}) / |\mathcal{L}|` across all transmission lines. -/
noncomputable def avgRelCapRange (G : PowerGrid V E) (F : DirectionalCap E) : ℝ :=
  (∑ e : E, relCapRange G F e) / (Fintype.card E : ℝ)

lemma avgRelCapRange_def (G : PowerGrid V E) (F : DirectionalCap E) :
    avgRelCapRange G F = (∑ e : E, relCapRange G F e) / (Fintype.card E : ℝ) := by
  simp only [avgRelCapRange]

/-- Under symmetric baseline capacities and strictly positive shortest-path big-M denominator,
Fattahi et al.'s baseline `M^0 = 𝒮𝒫(F^0)` has relative big-M range `\delta^M_{nm} = 100%`. -/
theorem relBigMRange_spBounds_eq_hundred {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (hsym : G.cap.fwd = G.cap.bwd) {e : E}
    (hpos : 0 < (spBounds G G.cap).fwd e) :
    relBigMRange G (spBounds G G.cap) e = 100 := by
  have hsp_sym : (spBounds G G.cap).bwd e = (spBounds G G.cap).fwd e :=
    (congrFun (spBounds_symm hconn G.cap_nonneg hsym) e).symm
  rw [relBigMRange_apply, hsp_sym, ← two_mul, div_self (by linarith), mul_one]

/-- Under symmetric baseline capacities, nonempty switchable line set, and strictly positive
shortest-path denominators, `M^0 = 𝒮𝒫(F^0)` has average relative big-M range `\Delta^M = 100%`. -/
theorem avgRelBigMRange_spBounds_eq_hundred {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (hsym : G.cap.fwd = G.cap.bwd)
    (hne : G.switchable.Nonempty) (hpos : ∀ e ∈ G.switchable, 0 < (spBounds G G.cap).fwd e) :
    avgRelBigMRange G (spBounds G G.cap) = 100 := by
  rw [avgRelBigMRange_def]
  have hsum : ∑ e ∈ G.switchable, relBigMRange G (spBounds G G.cap) e =
      (G.switchable.card : ℝ) * 100 := by
    rw [Finset.sum_congr rfl fun e he ↦ relBigMRange_spBounds_eq_hundred hconn hsym (hpos e he),
      Finset.sum_const, nsmul_eq_mul]
  have hcard : (G.switchable.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)
  rw [hsum, mul_div_cancel_left₀ _ hcard]

/-- Under symmetric strictly positive baseline capacities, the unreduced capacities `F^0` have
relative line flow range `\delta^L_{nm} = 100%`. -/
theorem relCapRange_cap_eq_hundred {G : PowerGrid V E} (hsym : G.cap.fwd = G.cap.bwd) {e : E}
    (hpos : 0 < G.cap.fwd e) :
    relCapRange G G.cap e = 100 := by
  have hbwd : G.cap.bwd e = G.cap.fwd e := (congrFun hsym e).symm
  rw [relCapRange_apply, hbwd, ← two_mul, div_self (by linarith), mul_one]

/-- Under symmetric strictly positive baseline capacities and a nonempty line set, the unreduced
capacities `F^0` have average relative line flow range `\Delta^L = 100%`. -/
theorem avgRelCapRange_cap_eq_hundred {G : PowerGrid V E} [Nonempty E]
    (hsym : G.cap.fwd = G.cap.bwd) (hpos : ∀ e : E, 0 < G.cap.fwd e) :
    avgRelCapRange G G.cap = 100 := by
  rw [avgRelCapRange_def]
  have hsum : ∑ e : E, relCapRange G G.cap e = (Fintype.card E : ℝ) * 100 := by
    rw [Finset.sum_congr rfl fun e _ ↦ relCapRange_cap_eq_hundred hsym (hpos e),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hsum, mul_div_cancel_left₀ _ hcard]

/-- Tighter big-M constants `M₁ ≤ M₂` monotonically reduce `\delta^M_{nm}`. -/
theorem relBigMRange_mono {G : PowerGrid V E} (hconn : G.nonSwitchableGraph.Connected)
    {M₁ M₂ : DirectionalCap E} (hM : M₁ ≤ M₂) (e : E) :
    relBigMRange G M₁ e ≤ relBigMRange G M₂ e := by
  rw [relBigMRange_apply, relBigMRange_apply]
  have hden : 0 ≤ 2 * (spBounds G G.cap).fwd e := by
    rw [spBounds_fwd]
    exact mul_nonneg (by norm_num) (mul_nonneg (le_of_lt (G.susceptance_pos e))
      (shortestPathDist_nonneg hconn G.cap_nonneg _ _))
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add (hM.1 e) (hM.2 e)) hden) (by norm_num)

/-- Tighter big-M constants `M₁ ≤ M₂` monotonically reduce the average relative big-M range
`\Delta^M`. -/
theorem avgRelBigMRange_mono {G : PowerGrid V E} (hconn : G.nonSwitchableGraph.Connected)
    {M₁ M₂ : DirectionalCap E} (hM : M₁ ≤ M₂) :
    avgRelBigMRange G M₁ ≤ avgRelBigMRange G M₂ := by
  rw [avgRelBigMRange_def, avgRelBigMRange_def]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun e _ ↦ relBigMRange_mono hconn hM e) (Nat.cast_nonneg _)

/-- Tighter line capacities `F₁ ≤ F₂` monotonically reduce `\delta^L_{nm}`. -/
theorem relCapRange_mono (G : PowerGrid V E) {F₁ F₂ : DirectionalCap E} (hF : F₁ ≤ F₂) (e : E) :
    relCapRange G F₁ e ≤ relCapRange G F₂ e := by
  rw [relCapRange_apply, relCapRange_apply]
  have hden : 0 ≤ 2 * G.cap.fwd e := mul_nonneg (by norm_num) (G.cap_nonneg.1 e)
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add (hF.1 e) (hF.2 e)) hden) (by norm_num)

/-- Tighter line capacities `F₁ ≤ F₂` monotonically reduce the average relative line flow range
`\Delta^L`. -/
theorem avgRelCapRange_mono (G : PowerGrid V E) {F₁ F₂ : DirectionalCap E} (hF : F₁ ≤ F₂) :
    avgRelCapRange G F₁ ≤ avgRelCapRange G F₂ := by
  rw [avgRelCapRange_def, avgRelCapRange_def]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun e _ ↦ relCapRange_mono G hF e) (Nat.cast_nonneg _)

end RelativeMetrics

end Papers.arxiv_2306_02784
