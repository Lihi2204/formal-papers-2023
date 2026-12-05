module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Paul, Susan Martonosi, "The All-Pairs
   Vitality-Maximization (VIMAX) Problem", arXiv:2302.01227, https://arxiv.org/abs/2302.01227v1,
   DOI: https://doi.org/10.1007/s10479-024-06022-4. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01227.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Mathematical Programming Formulations for All-Pairs Vitality and VIMAX

Formalization of the linear program, mixed-integer linear program, reduced constraints, and Benders
decomposition for the All-Pairs Vitality-Maximization (VIMAX) problem (`arXiv:2302.01227v1`,
Section 3.2, Section 6.1, and Appendix C):

1. **Vitality LP (`VitalityLPFeasible`, `vitalityLPObj`)**: Section 3.2.1 (`Networks.tex`,
   , lines 275–291), combining primal `s`–`t` maximum flow
   variables `(v, x)` on $G$ with dual minimum `s`–`t` cut potentials `(yPot, yEdge)` on
   $G \setminus \{k\}$, together with weak duality (`vitalityLPObj_le_allPairsVitality`) and exact
   attainment (`exists_vitalityLP_eq_allPairsVitality`).
2. **VIMAX MILP (`VimaxMILPFeasible`, `vimaxMILPObj`)**: Section 3.2.2 (`Networks.tex`,
   , lines 308–337), introducing binary vertex-retention
   variables $z_i$ and edge-retention variables $w_{i,j}$, with edge-indicator characterization
   (`vimaxMILP_w_eq`), upper bound (`vimaxMILP_le_vimaxCardValue`), and exact attainment of
   `vimaxCardValue` (`exists_vimaxMILP_eq_vimaxCardValue`).
3. **Reduced MILP Constraints (`VimaxReducedConstraints`)**: Section 6.1 (`Networks.tex`,
   , lines 583–590), characterizing $z_i = 1$ on $Q$ and
   $\sum_{i \in N(k)} z_i \ge 2$ in terms of the removed vertex subset $S$.
4. **Benders Decomposition (`BendersMasterFeasible`, `BendersPrimalSubFeasible`,
   `BendersDualSubFeasible`, `bendersDualObj`)**: Appendix C (`Networks.tex`,
    and , lines 826–877), proving subproblem weak
   duality (`bendersWeakDuality`) and validity of the Benders optimality cut
   (`bendersOptimalityCut_valid`).

## Main declarations

- **Vitality LP**: `VitalityLPFeasible`, `vitalityLPObj`, `vitalityLPObj_le_allPairsVitality`,
  `exists_vitalityLP_eq_allPairsVitality`.
- **VIMAX MILP**: `VimaxMILPFeasible`, `vimaxMILPObj`, `vimaxMILP_w_eq`,
  `VimaxMILPFeasible.removalSet`, `vimaxMILP_le_vimaxCardValue`, `exists_vimaxMILP_eq_of_set`,
  `exists_vimaxMILP_eq_vimaxCardValue`.
- **Reduced MILP constraints**: `VimaxReducedConstraints`,
  `vimaxReducedConstraints_iff_of_binary`, `vimaxReducedConstraints_indicator_iff`.
- **Benders decomposition**: `BendersMasterFeasible`, `BendersPrimalSubFeasible`,
  `bendersPrimalSubObj`, `BendersDualSubFeasible`, `bendersDualObj`, `bendersWeakDuality`,
  `bendersOptimalityCut_valid`, `bendersOptimalityCut_valid_of_master`,
  `bendersMasterFeasible_of_set`, `exists_bendersPrimalSubFeasible_of_set`,
  `exists_bendersDualSubFeasible`.

## Source correspondence

- `Networks.tex` (`arXiv:2302.01227v1`):
  -  (Section 3.2.1, lines 275–291): `VitalityLPFeasible`,
    `vitalityLPObj`, `vitalityLPObj_le_allPairsVitality`, `exists_vitalityLP_eq_allPairsVitality`.
  -  (Section 3.2.2, lines 308–337): `VimaxMILPFeasible`,
    `vimaxMILPObj`, `vimaxMILP_w_eq`, `vimaxMILP_le_vimaxCardValue`, `exists_vimaxMILP_eq_of_set`,
    `exists_vimaxMILP_eq_vimaxCardValue`.
  -  (Section 6.1, lines 583–590):
    `VimaxReducedConstraints`, `vimaxReducedConstraints_iff_of_binary`,
    `vimaxReducedConstraints_indicator_iff`.
  -  &  (Appendix C, lines 826–877):
    `BendersMasterFeasible`, `BendersPrimalSubFeasible`, `bendersPrimalSubObj`,
    `BendersDualSubFeasible`, `bendersDualObj`, `bendersWeakDuality`,
    `bendersOptimalityCut_valid`, `bendersMasterFeasible_of_set`,
    `exists_bendersPrimalSubFeasible_of_set`, `exists_bendersDualSubFeasible`.

## Formalization Notes

None in the algebraic formulations of Sections 3.2, 6.1, and Appendix C (terminal pairs `(s, t)` in
`V' = V \ {k}` are restricted to distinct `s ≠ t` as in the objective summations).
-/

public section

namespace Papers.arxiv_2302_01227

open TauCeti Finset

universe u v w

/-! ### Helper Identities for Flow Conservation and Telescoping Potentials -/

section Helpers

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [∀ a b, Fintype (Q a b)] [CommRing K]

/-- Build a `TauCeti.Flow` from an edge vector satisfying outflow-minus-inflow conservation. -/
private def mkFlowOfConserve [Fintype V] [DecidableEq V] [LinearOrder K]
    {cap : Assignment Q K} {s t : V} (hst : s ≠ t)
    (x : ∀ a b, Q a b → K) (hx0 : ∀ a b (e : Q a b), 0 ≤ x a b e)
    (hxCap : ∀ a b (e : Q a b), x a b e ≤ cap e) (val : K) (hval0 : 0 ≤ val)
    (hcons : ∀ i : V,
      (∑ j : V, ∑ e : Q i j, x i j e) - (∑ j : V, ∑ e : Q j i, x j i e) =
        if i = s then val else if i = t then -val else 0) :
    Flow cap s t where
  toFun a b e := x a b e
  mem_Icc := ⟨hx0, hxCap⟩
  conserve i his hit := by
    rw [excessAt_def]
    have h := hcons i
    simp only [his, hit, ↓reduceIte] at h
    calc
      (∑ j : V, ∑ e : Q j i, x j i e) - (∑ j : V, ∑ e : Q i j, x i j e)
          = -((∑ j : V, ∑ e : Q i j, x i j e) - (∑ j : V, ∑ e : Q j i, x j i e)) := by ring
      _ = -0 := by rw [h]
      _ = 0 := neg_zero
  excessAt_sink_nonneg := by
    rw [excessAt_def]
    have h := hcons t
    simp only [hst.symm, ↓reduceIte] at h
    have hEq : (∑ j : V, ∑ e : Q j t, x j t e) - (∑ j : V, ∑ e : Q t j, x t j e) = val := by
      calc
        (∑ j : V, ∑ e : Q j t, x j t e) - (∑ j : V, ∑ e : Q t j, x t j e)
            = -((∑ j : V, ∑ e : Q t j, x t j e) - (∑ j : V, ∑ e : Q j t, x j t e)) := by ring
        _ = -(-val) := by rw [h]
        _ = val := neg_neg val
    simpa [hEq] using hval0

private theorem mkFlowOfConserve_val [Fintype V] [DecidableEq V] [LinearOrder K]
    {cap : Assignment Q K} {s t : V} (hst : s ≠ t)
    (x : ∀ a b, Q a b → K) (hx0 : ∀ a b (e : Q a b), 0 ≤ x a b e)
    (hxCap : ∀ a b (e : Q a b), x a b e ≤ cap e) (val : K) (hval0 : 0 ≤ val)
    (hcons : ∀ i : V,
      (∑ j : V, ∑ e : Q i j, x i j e) - (∑ j : V, ∑ e : Q j i, x j i e) =
        if i = s then val else if i = t then -val else 0) :
    (mkFlowOfConserve hst x hx0 hxCap val hval0 hcons).val = val := by
  rw [BoundedFlow.val_def, excessAt_def]
  have h := hcons t
  simp only [hst.symm, ↓reduceIte] at h
  calc
    (∑ j : V, ∑ e : Q j t, x j t e) - (∑ j : V, ∑ e : Q t j, x t j e)
        = -((∑ j : V, ∑ e : Q t j, x t j e) - (∑ j : V, ∑ e : Q j t, x j t e)) := by ring
    _ = -(-val) := by rw [h]
    _ = val := neg_neg val

/-- Outflow-minus-inflow balance for any `TauCeti.Flow` between distinct terminals `s ≠ t`. -/
private lemma flow_out_sub_in_eq [Fintype V] [DecidableEq V] [LinearOrder K]
    {cap : Assignment Q K} {s t : V} (hst : s ≠ t) (f : Flow cap s t) (i : V) :
    (∑ j : V, ∑ e : Q i j, f.toFun e) - (∑ j : V, ∑ e : Q j i, f.toFun e) =
      if i = s then f.val else if i = t then -f.val else 0 := by
  by_cases his : i = s
  · subst his
    simp only [↓reduceIte]
    have h := f.excessAt_source
    rw [excessAt_def] at h
    calc
      (∑ j : V, ∑ e : Q i j, f.toFun e) - (∑ j : V, ∑ e : Q j i, f.toFun e)
          = -((∑ j : V, ∑ e : Q j i, f.toFun e) - (∑ j : V, ∑ e : Q i j, f.toFun e)) := by ring
      _ = -(-f.val) := by rw [h]
      _ = f.val := neg_neg _
  · by_cases hit : i = t
    · subst hit
      simp only [his, ↓reduceIte]
      have h := f.val_def
      rw [excessAt_def] at h
      calc
        (∑ j : V, ∑ e : Q i j, f.toFun e) - (∑ j : V, ∑ e : Q j i, f.toFun e)
            = -((∑ j : V, ∑ e : Q j i, f.toFun e) - (∑ j : V, ∑ e : Q i j, f.toFun e)) := by ring
        _ = -f.val := by rw [← h]
    · simp only [his, hit, ↓reduceIte]
      have h := f.conserve i his hit
      rw [excessAt_def] at h
      calc
        (∑ j : V, ∑ e : Q i j, f.toFun e) - (∑ j : V, ∑ e : Q j i, f.toFun e)
            = -((∑ j : V, ∑ e : Q j i, f.toFun e) - (∑ j : V, ∑ e : Q i j, f.toFun e)) := by ring
        _ = -0 := by rw [h]
        _ = 0 := neg_zero

/-- Telescoping identity over a vertex subset `U : Finset V` when edge weights vanish outside
`U`. -/
private lemma sum_sub_mul_eq_sum_excessAt_of_support [Fintype V] {U : Finset V} (y : V → K)
    (g : Assignment Q K) (hg : ∀ a b (e : Q a b), a ∉ U ∨ b ∉ U → g e = 0) :
    ∑ a ∈ U, ∑ b ∈ U, ∑ e : Q a b, (y b - y a) * g e =
      ∑ i ∈ U, y i * excessAt g i := by
  have h1 :
      ∑ a ∈ U, ∑ b ∈ U, ∑ e : Q a b, (y b - y a) * g e =
        (∑ a ∈ U, ∑ b ∈ U, ∑ e : Q a b, y b * g e) -
          (∑ a ∈ U, ∑ b ∈ U, ∑ e : Q a b, y a * g e) := by
    simp only [sub_mul, sum_sub_distrib]
  have hIn :
      ∑ a ∈ U, ∑ b ∈ U, ∑ e : Q a b, y b * g e =
        ∑ b ∈ U, y b * ∑ a : V, ∑ e : Q a b, g e := by
    rw [sum_comm]
    refine sum_congr rfl fun b _ ↦ ?_
    simp_rw [← mul_sum]
    congr 1
    refine sum_subset (subset_univ U) fun a _ haU ↦ ?_
    exact sum_eq_zero fun e _ ↦ by simp [hg a b e (Or.inl haU)]
  have hOut :
      ∑ a ∈ U, ∑ b ∈ U, ∑ e : Q a b, y a * g e =
        ∑ a ∈ U, y a * ∑ b : V, ∑ e : Q a b, g e := by
    refine sum_congr rfl fun a _ ↦ ?_
    simp_rw [← mul_sum]
    congr 1
    refine sum_subset (subset_univ U) fun b _ hbU ↦ ?_
    exact sum_eq_zero fun e _ ↦ by simp [hg a b e (Or.inr hbU)]
  rw [h1, hIn, hOut, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [excessAt_def, mul_sub]

/-- General telescoping identity over `U : Finset V` for node potentials `y` and edge weights
`g`. -/
private lemma sum_potential_diff_mul_eq {U : Finset V} (y : V → K)
    (g : ∀ a b, Q a b → K) :
    ∑ a ∈ U, ∑ b ∈ U, ∑ e : Q a b, (y a - y b) * g a b e =
      ∑ i ∈ U, y i *
        ((∑ j ∈ U, ∑ e : Q i j, g i j e) - (∑ r ∈ U, ∑ e : Q r i, g r i e)) := by
  have h1 :
      ∑ a ∈ U, ∑ b ∈ U, ∑ e : Q a b, (y a - y b) * g a b e =
        (∑ a ∈ U, ∑ b ∈ U, ∑ e : Q a b, y a * g a b e) -
          (∑ a ∈ U, ∑ b ∈ U, ∑ e : Q a b, y b * g a b e) := by
    simp only [sub_mul, sum_sub_distrib]
  have hOut :
      ∑ a ∈ U, ∑ b ∈ U, ∑ e : Q a b, y a * g a b e =
        ∑ i ∈ U, y i * ∑ j ∈ U, ∑ e : Q i j, g i j e := by
    refine sum_congr rfl fun i _ ↦ ?_
    simp_rw [← mul_sum]
  have hIn :
      ∑ a ∈ U, ∑ b ∈ U, ∑ e : Q a b, y b * g a b e =
        ∑ i ∈ U, y i * ∑ r ∈ U, ∑ e : Q r i, g r i e := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    simp_rw [← mul_sum]
  rw [h1, hOut, hIn, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sub]

/-- Cut upper bound from dual potentials on `U : Finset V` supported on `U`-internal edges. -/
private lemma maxFlowVal_le_sum_yEdge_of_support [Fintype V] [LinearOrder K] [IsStrictOrderedRing K]
    {cap : Assignment Q K} (hcap : 0 ≤ cap) {U : Finset V} {s t : V} (hsU : s ∈ U) (htU : t ∈ U)
    (yPot : V → K) (yEdge : ∀ a b, Q a b → K)
    (hyEdge0 : ∀ a ∈ U, ∀ b ∈ U, ∀ e : Q a b, 0 ≤ yEdge a b e)
    (hEdge : ∀ a ∈ U, ∀ b ∈ U, ∀ e : Q a b, 0 ≤ yPot a - yPot b + yEdge a b e)
    (hSt : 1 ≤ -yPot s + yPot t) :
    maxFlowVal (deleteVertsCap cap (Uᶜ : Set V)) s t ≤
      ∑ a ∈ U, ∑ b ∈ U, ∑ e : Q a b, cap e * yEdge a b e := by
  classical
  have hcapU : 0 ≤ deleteVertsCap cap (Uᶜ : Set V) := deleteVertsCap_nonneg hcap (Uᶜ : Set V)
  obtain ⟨g, _, hval⟩ := exists_isMaximum_val_eq_maxFlowVal hcapU s t
  have hgSupp : ∀ a b (e : Q a b), a ∉ U ∨ b ∉ U → g.toFun e = 0 := by
    intro a b e hab
    have h0 : deleteVertsCap cap (Uᶜ : Set V) e = 0 := by
      rcases hab with ha | hb
      · exact deleteVertsCap_apply_of_mem_left cap (by simpa using ha) e
      · exact deleteVertsCap_apply_of_mem_right cap (by simpa using hb) e
    exact le_antisymm (h0 ▸ g.le_upper e) (g.nonneg e)
  have hTele :
      ∑ a ∈ U, ∑ b ∈ U, ∑ e : Q a b, (yPot b - yPot a) * g.toFun e =
        (-yPot s + yPot t) * g.val := by
    rw [sum_sub_mul_eq_sum_excessAt_of_support yPot g.toFun hgSupp]
    have hex :
        ∑ i ∈ U, yPot i * excessAt g.toFun i =
          yPot t * g.val - yPot s * g.val := by
      have hSingle :
          ∑ i ∈ U, yPot i * excessAt g.toFun i =
            ∑ i ∈ U, (if i = t then yPot t * g.val else 0) -
              ∑ i ∈ U, (if i = s then yPot s * g.val else 0) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [g.excessAt_eq_single_sub_single]
        simp only [Pi.sub_apply, Pi.single_apply, mul_sub]
        by_cases hit : i = t
        · subst hit
          by_cases his : i = s
          · subst his
            simp
          · simp [his]
        · by_cases his : i = s
          · subst his
            simp [hit]
          · simp [hit, his]
      rw [hSingle, sum_ite_eq' U t (fun _ ↦ yPot t * g.val),
        sum_ite_eq' U s (fun _ ↦ yPot s * g.val)]
      simp [htU, hsU]
    rw [hex]
    ring
  calc
    maxFlowVal (deleteVertsCap cap (Uᶜ : Set V)) s t
        = g.val := hval.symm
    _ = 1 * g.val := (one_mul g.val).symm
    _ ≤ (-yPot s + yPot t) * g.val := mul_le_mul_of_nonneg_right hSt g.val_nonneg
    _ = ∑ a ∈ U, ∑ b ∈ U, ∑ e : Q a b, (yPot b - yPot a) * g.toFun e := hTele.symm
    _ ≤ ∑ a ∈ U, ∑ b ∈ U, ∑ e : Q a b, yEdge a b e * g.toFun e := by
        refine sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ sum_le_sum fun e _ ↦ ?_
        have hdiff : yPot b - yPot a ≤ yEdge a b e := by
          have h := hEdge a ha b hb e
          linarith
        exact mul_le_mul_of_nonneg_right hdiff (g.nonneg e)
    _ ≤ ∑ a ∈ U, ∑ b ∈ U, ∑ e : Q a b, cap e * yEdge a b e := by
        refine sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ sum_le_sum fun e _ ↦ ?_
        have hgCap : g.toFun e ≤ cap e :=
          (g.le_upper e).trans (deleteVertsCap_le hcap (Uᶜ : Set V) a b e)
        rw [mul_comm (cap e)]
        exact mul_le_mul_of_nonneg_left hgCap (hyEdge0 a ha b hb e)

/-- Binary linearization characterization $w = z_a z_b$ for $z_a, z_b \in \{0, 1\}$. -/
private lemma w_eq_ite_of_binary [LinearOrder K] [IsStrictOrderedRing K]
    {za zb wab : K} (hza : za = 0 ∨ za = 1) (hzb : zb = 0 ∨ zb = 1)
    (hw0 : 0 ≤ wab) (hwl : wab ≤ za) (hwr : wab ≤ zb) (hwg : za + zb - 1 ≤ wab) :
    wab = if za = 1 ∧ zb = 1 then 1 else 0 := by
  rcases hza with ha | ha <;> rcases hzb with hb | hb
  · have h0 : wab ≤ 0 := ha ▸ hwl
    simp [ha, le_antisymm h0 hw0]
  · have h0 : wab ≤ 0 := ha ▸ hwl
    simp [ha, le_antisymm h0 hw0]
  · have h0 : wab ≤ 0 := hb ▸ hwr
    simp [hb, le_antisymm h0 hw0]
  · have h1 : wab ≤ 1 := ha ▸ hwl
    have h2 : 1 ≤ wab := by
      rw [ha, hb] at hwg
      linarith
    simp [ha, hb, le_antisymm h1 h2]

/-- Construct optimal primal flows on $G \setminus S$ and dual minimum `s`–`t` cuts on
$G \setminus (S \cup \{k\})$ attaining `allPairsVitality (deleteVertsCap cap (S : Set V)) k`. -/
private theorem exists_optimal_primal_sub [Fintype V] [DecidableEq V]
    [LinearOrder K] [IsStrictOrderedRing K]
    {cap : Assignment Q K} (hcap : 0 ≤ cap) (k : V) (S : Finset V) :
    let w0 : ∀ a b, Q a b → K := fun a b _ ↦ if a ∉ S ∧ b ∉ S then 1 else 0
    ∃ (v : V → V → K) (x : ∀ a b, Q a b → V → V → K)
      (yPot : V → V → V → K) (yEdge : ∀ a b, Q a b → V → V → K),
      (∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s, ∀ i : V,
        (∑ j : V, ∑ e : Q i j, x i j e s t) - (∑ j : V, ∑ e : Q j i, x j i e s t) =
          if i = s then v s t else if i = t then -v s t else 0) ∧
      (∀ a b (e : Q a b), ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
        x a b e s t ≤ cap e * w0 a b e) ∧
      (∀ a ∈ univ.erase k, ∀ b ∈ univ.erase k, ∀ (e : Q a b),
        ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
        -(1 - w0 a b e) ≤ yPot a s t - yPot b s t + yEdge a b e s t) ∧
      (∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
        1 ≤ -yPot s s t + yPot t s t) ∧
      (∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s, 0 ≤ v s t) ∧
      (∀ a b (e : Q a b), ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
        0 ≤ x a b e s t) ∧
      (∀ a ∈ univ.erase k, ∀ b ∈ univ.erase k, ∀ (e : Q a b),
        ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
        0 ≤ yEdge a b e s t) ∧
      (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s, v s t) -
        (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s,
          ∑ a ∈ univ.erase k, ∑ b ∈ univ.erase k, ∑ e : Q a b, cap e * yEdge a b e s t) =
        allPairsVitality (deleteVertsCap cap (S : Set V)) k := by
  classical
  dsimp only
  let capS : Assignment Q K := deleteVertsCap cap (S : Set V)
  have hcapS : 0 ≤ capS := deleteVertsCap_nonneg hcap (S : Set V)
  let fChoice : ∀ s t : V, Flow capS s t := fun s t ↦
    (exists_isMaximum_val_eq_maxFlowVal hcapS s t).choose
  have hfVal : ∀ s t : V, (fChoice s t).val = maxFlowVal capS s t := fun s t ↦
    (exists_isMaximum_val_eq_maxFlowVal hcapS s t).choose_spec.2
  have hcapSK : 0 ≤ deleteVertsCap capS {k} := deleteVertsCap_nonneg hcapS {k}
  let cutChoice : ∀ s t : V, Finset V := fun s t ↦
    if h : s ≠ t then (exists_cut_arrowSum_eq_maxFlowVal h hcapSK).choose else ∅
  have hcutS : ∀ {s t : V}, s ≠ t → s ∈ cutChoice s t := fun hst ↦ by
    dsimp only [cutChoice]
    split_ifs
    exact (exists_cut_arrowSum_eq_maxFlowVal hst hcapSK).choose_spec.1
  have hcutT : ∀ {s t : V}, s ≠ t → t ∉ cutChoice s t := fun hst ↦ by
    dsimp only [cutChoice]
    split_ifs
    exact (exists_cut_arrowSum_eq_maxFlowVal hst hcapSK).choose_spec.2.1
  have hcutEq : ∀ {s t : V}, s ≠ t →
      maxFlowVal (deleteVertsCap capS {k}) s t =
        arrowSum (deleteVertsCap capS {k}) (cutChoice s t) (cutChoice s t)ᶜ := fun hst ↦ by
    dsimp only [cutChoice]
    split_ifs
    exact (exists_cut_arrowSum_eq_maxFlowVal hst hcapSK).choose_spec.2.2
  let w0 : ∀ a b, Q a b → K := fun a b _ ↦ if a ∉ S ∧ b ∉ S then 1 else 0
  have hwCap : ∀ a b (e : Q a b), cap e * w0 a b e = capS e := fun a b e ↦ by
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp [w0, capS, ha, hb, deleteVertsCap_apply_of_mem_left]
    · simp [w0, capS, ha, hb, deleteVertsCap_apply_of_mem_left]
    · simp [w0, capS, ha, hb, deleteVertsCap_apply_of_mem_right]
    · simp [w0, capS, ha, hb, deleteVertsCap_apply_of_notMem]
  let v0 : V → V → K := fun s t ↦ if s ≠ t then (fChoice s t).val else 0
  let x0 : ∀ a b, Q a b → V → V → K := fun a b e s t ↦ if s ≠ t then (fChoice s t).toFun e else 0
  let yPot0 : V → V → V → K := fun i s t ↦ if i ∈ cutChoice s t then 0 else 1
  let yEdge0 : ∀ a b, Q a b → V → V → K := fun a b _ s t ↦
    if (a ∉ S ∧ b ∉ S) ∧ a ∈ cutChoice s t ∧ b ∉ cutChoice s t then 1 else 0
  refine ⟨v0, x0, yPot0, yEdge0,
    fun s _ t ht i ↦ ?_,
    fun a b e s _ t ht ↦ ?_,
    fun a _ b _ _ s _ t _ ↦ ?_,
    fun s _ t ht ↦ ?_,
    fun s _ t ht ↦ ?_,
    fun a b e s _ t ht ↦ ?_,
    fun a _ b _ _ s _ t _ ↦ ?_,
    ?_⟩
  · have hst : s ≠ t := (mem_erase.mp ht).1.symm
    dsimp only [v0, x0]
    simp only [hst, ne_eq, not_false_eq_true, ↓reduceIte]
    exact flow_out_sub_in_eq hst (fChoice s t) i
  · have hst : s ≠ t := (mem_erase.mp ht).1.symm
    dsimp only [x0]
    simp only [hst, ne_eq, not_false_eq_true, ↓reduceIte]
    exact ((fChoice s t).le_upper e).trans_eq (hwCap a b e).symm
  · dsimp only [yPot0, yEdge0]
    by_cases hS : a ∉ S ∧ b ∉ S <;>
      by_cases ha : a ∈ cutChoice s t <;> by_cases hb : b ∈ cutChoice s t <;>
        simp [hS, ha, hb]
  · have hst : s ≠ t := (mem_erase.mp ht).1.symm
    dsimp only [yPot0]
    simp [hcutS hst, hcutT hst]
  · have hst : s ≠ t := (mem_erase.mp ht).1.symm
    dsimp only [v0]
    simp only [hst, ne_eq, not_false_eq_true, ↓reduceIte]
    exact (fChoice s t).val_nonneg
  · have hst : s ≠ t := (mem_erase.mp ht).1.symm
    dsimp only [x0]
    simp only [hst, ne_eq, not_false_eq_true, ↓reduceIte]
    exact (fChoice s t).nonneg e
  · dsimp only [yEdge0]
    split_ifs <;> simp
  · rw [allPairsVitality_eq_sum_pairVitality, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun t ht ↦ ?_
    have hst : s ≠ t := (mem_erase.mp ht).1.symm
    dsimp only [v0, yEdge0]
    simp only [hst, ne_eq, not_false_eq_true, ↓reduceIte, hfVal, pairVitality_def]
    congr 1
    rw [hcutEq hst, arrowSum_eq_sum_ite]
    have hIn :
        (∑ a ∈ univ.erase k, ∑ b ∈ univ.erase k, ∑ e : Q a b,
            cap e *
              (if (a ∉ S ∧ b ∉ S) ∧ a ∈ cutChoice s t ∧ b ∉ cutChoice s t then (1 : K) else 0)) =
          ∑ a ∈ univ.erase k, ∑ b : V, ∑ e : Q a b,
            if a ∈ cutChoice s t ∧ b ∈ (cutChoice s t)ᶜ then deleteVertsCap capS {k} e else 0 := by
      refine sum_congr rfl fun a ha ↦ ?_
      have hak : a ≠ k := (mem_erase.mp ha).1
      rw [← sum_erase_add (s := univ) (a := k) (h := mem_univ k)]
      have hkZero :
          (∑ e : Q a k,
            if a ∈ cutChoice s t ∧ k ∈ (cutChoice s t)ᶜ then deleteVertsCap capS {k} e else 0) =
              0 := by
        refine sum_eq_zero fun e _ ↦ ?_
        simp [deleteVertsCap_apply_of_mem_right]
      rw [hkZero, add_zero]
      refine sum_congr rfl fun b hb ↦ sum_congr rfl fun e _ ↦ ?_
      have hbk : b ≠ k := (mem_erase.mp hb).1
      rw [deleteVertsCap_apply_of_notMem capS (by simp [hak]) (by simp [hbk]) e]
      simp only [mem_compl]
      by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
      · simp [capS, haS, deleteVertsCap_apply_of_mem_left]
      · simp [capS, haS, deleteVertsCap_apply_of_mem_left]
      · simp [capS, hbS, deleteVertsCap_apply_of_mem_right]
      · dsimp only [capS]
        rw [deleteVertsCap_apply_of_notMem cap haS hbS e]
        simp only [haS, hbS, not_false_eq_true, and_self, true_and]
        split_ifs <;> ring
    rw [hIn, ← sum_erase_add (s := univ) (a := k) (h := mem_univ k)]
    have hkOut :
        (∑ b : V, ∑ e : Q k b,
          if k ∈ cutChoice s t ∧ b ∈ (cutChoice s t)ᶜ then deleteVertsCap capS {k} e else 0) =
            0 := by
      refine sum_eq_zero fun b _ ↦ sum_eq_zero fun e _ ↦ ?_
      simp [deleteVertsCap_apply_of_mem_left]
    rw [hkOut, add_zero]

end Helpers

/-! ### 1. Section 3.2.1 — Vitality Linear Program -/

section VitalityLP

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [DecidableEq V] [∀ a b, Fintype (Q a b)]

/-- Feasible solution to the all-pairs vitality linear program
(`arXiv:2302.01227v1`, Section 3.2.1, , lines 275–291),
combining primal `s`–`t` flow variables `(v, x)` on $G$ with dual `s`–`t` cut variables
`(yPot, yEdge)` on $G \setminus \{k\}$ for all distinct pairs `s, t ∈ V \ {k}`. -/
structure VitalityLPFeasible [CommRing K] [LinearOrder K] (cap : Assignment Q K) (k : V) where
  /-- Primal `s`–`t` flow value variables $v_{s,t}$. -/
  v : V → V → K
  /-- Primal `s`–`t` edge flow variables $x_{i,j,s,t}$. -/
  x : ∀ a b, Q a b → V → V → K
  /-- Dual vertex potential variables $y_{i,s,t}$. -/
  yPot : V → V → V → K
  /-- Dual edge cut indicator variables $y_{i,j,s,t}$ on $G \setminus \{k\}$. -/
  yEdge : ∀ a b, Q a b → V → V → K
  /-- Primal flow conservation at every vertex $i \in V$ for each distinct pair $s, t \in V'$. -/
  conserve : ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s, ∀ i : V,
    (∑ j : V, ∑ e : Q i j, x i j e s t) - (∑ j : V, ∑ e : Q j i, x j i e s t) =
      if i = s then v s t else if i = t then -v s t else 0
  /-- Primal capacity constraints $x_{i,j,s,t} \le u_{i,j}$ on $E$. -/
  x_le_cap : ∀ a b (e : Q a b), ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
    x a b e s t ≤ cap e
  /-- Dual edge constraints $y_{i,s,t} - y_{j,s,t} + y_{i,j,s,t} \ge 0$ on $E'$. -/
  dual_edge : ∀ a ∈ univ.erase k, ∀ b ∈ univ.erase k, ∀ (e : Q a b),
    ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
    0 ≤ yPot a s t - yPot b s t + yEdge a b e s t
  /-- Dual terminal separation $-y_{s,s,t} + y_{t,s,t} \ge 1$ for distinct $s, t \in V'$. -/
  dual_st : ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
    1 ≤ -yPot s s t + yPot t s t
  /-- Nonnegativity $v_{s,t} \ge 0$. -/
  v_nonneg : ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s, 0 ≤ v s t
  /-- Nonnegativity $x_{i,j,s,t} \ge 0$. -/
  x_nonneg : ∀ a b (e : Q a b), ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
    0 ≤ x a b e s t
  /-- Nonnegativity $y_{i,j,s,t} \ge 0$ on $E'$. -/
  yEdge_nonneg : ∀ a ∈ univ.erase k, ∀ b ∈ univ.erase k, ∀ (e : Q a b),
    ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
    0 ≤ yEdge a b e s t

/-- Objective function of the vitality linear program (`arXiv:2302.01227v1`, line 277):
$$\sum_{s,t \in V',\, s \neq t} v_{s,t} -
  \sum_{s,t \in V',\, s \neq t} \sum_{(i,j) \in E'} u_{i,j} y_{i,j,s,t}.$$ -/
def vitalityLPObj [CommRing K] [LinearOrder K] (cap : Assignment Q K) (k : V)
    (sol : VitalityLPFeasible cap k) : K :=
  (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s, sol.v s t) -
    (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s,
      ∑ a ∈ univ.erase k, ∑ b ∈ univ.erase k, ∑ e : Q a b, cap e * sol.yEdge a b e s t)

theorem vitalityLPObj_def [CommRing K] [LinearOrder K] (cap : Assignment Q K) (k : V)
    (sol : VitalityLPFeasible cap k) :
    vitalityLPObj cap k sol =
      (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s, sol.v s t) -
        (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s,
          ∑ a ∈ univ.erase k, ∑ b ∈ univ.erase k, ∑ e : Q a b, cap e * sol.yEdge a b e s t) := by
  rw [vitalityLPObj]

section OrderedVitalityLP

variable [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Weak Duality for the Vitality LP** (`arXiv:2302.01227v1`, Section 3.2.1): every feasible
solution of the vitality linear program has objective value at most $\mathcal{L}_k(G)$. -/
theorem vitalityLPObj_le_allPairsVitality {cap : Assignment Q K} (hcap : 0 ≤ cap) (k : V)
    (sol : VitalityLPFeasible cap k) :
    vitalityLPObj cap k sol ≤ allPairsVitality cap k := by
  rw [vitalityLPObj_def, allPairsVitality_eq_sum_pairVitality, ← sum_sub_distrib]
  refine sum_le_sum fun s hs ↦ ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t ht ↦ ?_
  have hst : s ≠ t := (mem_erase.mp ht).1.symm
  let f : Flow cap s t :=
    mkFlowOfConserve hst (fun a b e ↦ sol.x a b e s t)
      (fun a b e ↦ sol.x_nonneg a b e s hs t ht)
      (fun a b e ↦ sol.x_le_cap a b e s hs t ht)
      (sol.v s t) (sol.v_nonneg s hs t ht) (sol.conserve s hs t ht)
  have hvLe : sol.v s t ≤ maxFlowVal cap s t := by
    rw [← mkFlowOfConserve_val hst (fun a b e ↦ sol.x a b e s t)
      (fun a b e ↦ sol.x_nonneg a b e s hs t ht)
      (fun a b e ↦ sol.x_le_cap a b e s hs t ht)
      (sol.v s t) (sol.v_nonneg s hs t ht) (sol.conserve s hs t ht)]
    exact le_maxFlowVal_of_flow hcap f
  have hCompl : ((univ.erase k : Finset V)ᶜ : Set V) = ({k} : Set V) := by
    ext x
    simp
  have hyLe :
      maxFlowVal (deleteVertsCap cap {k}) s t ≤
        ∑ a ∈ univ.erase k, ∑ b ∈ univ.erase k, ∑ e : Q a b, cap e * sol.yEdge a b e s t := by
    rw [← hCompl]
    exact maxFlowVal_le_sum_yEdge_of_support hcap hs ((mem_erase.mp ht).2)
      (fun i ↦ sol.yPot i s t) (fun a b e ↦ sol.yEdge a b e s t)
      (fun a ha b hb e ↦ sol.yEdge_nonneg a ha b hb e s hs t ht)
      (fun a ha b hb e ↦ sol.dual_edge a ha b hb e s hs t ht)
      (sol.dual_st s hs t ht)
  rw [pairVitality_def]
  exact sub_le_sub hvLe hyLe

/-- **Strong Duality / Exact Attainment for the Vitality LP** (`arXiv:2302.01227v1`,
Section 3.2.1): whenever `0 ≤ cap`, there exists a feasible solution to the vitality linear
program whose objective equals $\mathcal{L}_k(G)$. -/
theorem exists_vitalityLP_eq_allPairsVitality {cap : Assignment Q K} (hcap : 0 ≤ cap) (k : V) :
    ∃ sol : VitalityLPFeasible cap k, vitalityLPObj cap k sol = allPairsVitality cap k := by
  obtain ⟨v, x, yPot, yEdge, hcons, hxCap, hdualEdge, hdualSt, hv0, hx0, hy0, hObjEq⟩ :=
    exists_optimal_primal_sub hcap k (∅ : Finset V)
  have hCapEmpty : deleteVertsCap cap ((∅ : Finset V) : Set V) = cap := by
    funext a b e
    simp only [coe_empty]
    exact deleteVertsCap_apply_of_notMem cap (Set.notMem_empty a) (Set.notMem_empty b) e
  refine ⟨
    { v := v, x := x, yPot := yPot, yEdge := yEdge
      conserve := hcons
      x_le_cap := fun a b e s hs t ht ↦ by simpa using hxCap a b e s hs t ht
      dual_edge := fun a ha b hb e s hs t ht ↦ by simpa using hdualEdge a ha b hb e s hs t ht
      dual_st := hdualSt
      v_nonneg := hv0
      x_nonneg := hx0
      yEdge_nonneg := hy0 }, ?_⟩
  rw [vitalityLPObj_def, hObjEq, hCapEmpty]

end OrderedVitalityLP

end VitalityLP

/-! ### 2. Section 3.2.2 — VIMAX Mixed-Integer Linear Program -/

section VimaxMILP

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [DecidableEq V] [∀ a b, Fintype (Q a b)]

/-- Feasible solution to the VIMAX mixed-integer linear program
(`arXiv:2302.01227v1`, Section 3.2.2, , lines 308–337),
choosing binary vertex-retention indicators $z_i \in \{0, 1\}$ (with $z_k = 1$ and at most $m$
vertices removed) and edge-retention indicators $w_{i,j} = z_i z_j$. -/
structure VimaxMILPFeasible [CommRing K] [LinearOrder K] (cap : Assignment Q K) (k : V)
    (m : ℕ) where
  /-- Binary vertex-retention variables $z_i \in \{0, 1\}$ ($1$ if retained, $0$ if removed). -/
  z : V → K
  /-- Edge-retention variables $w_{i,j} \in [0, 1]$. -/
  w : ∀ a b, Q a b → K
  /-- Primal `s`–`t` flow value variables $v_{s,t}$. -/
  v : V → V → K
  /-- Primal `s`–`t` edge flow variables $x_{i,j,s,t}$. -/
  x : ∀ a b, Q a b → V → V → K
  /-- Dual vertex potential variables $y_{i,s,t}$. -/
  yPot : V → V → V → K
  /-- Dual edge cut variables $y_{i,j,s,t}$ on $E'$. -/
  yEdge : ∀ a b, Q a b → V → V → K
  /-- Cardinality budget $\sum_{i \in V} z_i \ge n - m$. -/
  card_bound : (Fintype.card V : K) - (m : K) ≤ ∑ i : V, z i
  /-- Key vertex $k$ is retained ($z_k = 1$). -/
  z_key : z k = 1
  /-- Edge retention bound $w_{i,j} \le z_i$. -/
  w_le_left : ∀ a b (e : Q a b), w a b e ≤ z a
  /-- Edge retention bound $w_{i,j} \le z_j$. -/
  w_le_right : ∀ a b (e : Q a b), w a b e ≤ z b
  /-- Edge retention linearization $w_{i,j} \ge z_i + z_j - 1$. -/
  w_ge_sub : ∀ a b (e : Q a b), z a + z b - 1 ≤ w a b e
  /-- Primal flow conservation at every vertex $i \in V$. -/
  conserve : ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s, ∀ i : V,
    (∑ j : V, ∑ e : Q i j, x i j e s t) - (∑ j : V, ∑ e : Q j i, x j i e s t) =
      if i = s then v s t else if i = t then -v s t else 0
  /-- Capacity coupling $x_{i,j,s,t} \le u_{i,j} w_{i,j}$. -/
  x_le_cap : ∀ a b (e : Q a b), ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
    x a b e s t ≤ cap e * w a b e
  /-- Relaxed dual edge inequality $y_{i,s,t} - y_{j,s,t} + y_{i,j,s,t} \ge -(1 - w_{i,j})$. -/
  dual_edge : ∀ a ∈ univ.erase k, ∀ b ∈ univ.erase k, ∀ (e : Q a b),
    ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
    -(1 - w a b e) ≤ yPot a s t - yPot b s t + yEdge a b e s t
  /-- Dual terminal separation $-y_{s,s,t} + y_{t,s,t} \ge 1$. -/
  dual_st : ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
    1 ≤ -yPot s s t + yPot t s t
  /-- Integrality $z_i \in \{0, 1\}$. -/
  z_binary : ∀ i : V, z i = 0 ∨ z i = 1
  /-- Nonnegativity $w_{i,j} \ge 0$. -/
  w_nonneg : ∀ a b (e : Q a b), 0 ≤ w a b e
  /-- Nonnegativity $v_{s,t} \ge 0$. -/
  v_nonneg : ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s, 0 ≤ v s t
  /-- Nonnegativity $x_{i,j,s,t} \ge 0$. -/
  x_nonneg : ∀ a b (e : Q a b), ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
    0 ≤ x a b e s t
  /-- Nonnegativity $y_{i,j,s,t} \ge 0$ on $E'$. -/
  yEdge_nonneg : ∀ a ∈ univ.erase k, ∀ b ∈ univ.erase k, ∀ (e : Q a b),
    ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
    0 ≤ yEdge a b e s t

/-- Objective function of the VIMAX MILP (`arXiv:2302.01227v1`, line 310). -/
def vimaxMILPObj [CommRing K] [LinearOrder K] (cap : Assignment Q K) (k : V) {m : ℕ}
    (sol : VimaxMILPFeasible cap k m) : K :=
  (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s, sol.v s t) -
    (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s,
      ∑ a ∈ univ.erase k, ∑ b ∈ univ.erase k, ∑ e : Q a b, cap e * sol.yEdge a b e s t)

theorem vimaxMILPObj_def [CommRing K] [LinearOrder K] (cap : Assignment Q K) (k : V) {m : ℕ}
    (sol : VimaxMILPFeasible cap k m) :
    vimaxMILPObj cap k sol =
      (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s, sol.v s t) -
        (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s,
          ∑ a ∈ univ.erase k, ∑ b ∈ univ.erase k, ∑ e : Q a b, cap e * sol.yEdge a b e s t) := by
  rw [vimaxMILPObj]

/-- The vertex removal subset $S = \{i \in V \mid z_i = 0\}$ encoded by a VIMAX MILP feasible
point. -/
def VimaxMILPFeasible.removalSet [CommRing K] [LinearOrder K] {cap : Assignment Q K} {k : V}
    {m : ℕ} (sol : VimaxMILPFeasible cap k m) : Finset V :=
  univ.filter fun i ↦ sol.z i = 0

@[simp]
theorem VimaxMILPFeasible.mem_removalSet [CommRing K] [LinearOrder K] {cap : Assignment Q K}
    {k : V} {m : ℕ} (sol : VimaxMILPFeasible cap k m) {i : V} :
    i ∈ sol.removalSet ↔ sol.z i = 0 := by
  simp [VimaxMILPFeasible.removalSet]

section OrderedVimaxMILP

variable [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Linking inequalities force $w_{i,j} = 1$ iff $z_i = 1 \wedge z_j = 1$, and $w_{i,j} = 0$
otherwise (`arXiv:2302.01227v1`, lines 301–302). -/
theorem vimaxMILP_w_eq {cap : Assignment Q K} {k : V} {m : ℕ}
    (sol : VimaxMILPFeasible cap k m) {a b : V} (e : Q a b) :
    sol.w a b e = if sol.z a = 1 ∧ sol.z b = 1 then 1 else 0 :=
  w_eq_ite_of_binary (sol.z_binary a) (sol.z_binary b) (sol.w_nonneg a b e)
    (sol.w_le_left a b e) (sol.w_le_right a b e) (sol.w_ge_sub a b e)

theorem VimaxMILPFeasible.key_notMem_removalSet {cap : Assignment Q K} {k : V} {m : ℕ}
    (sol : VimaxMILPFeasible cap k m) :
    k ∉ sol.removalSet := by
  simp [sol.z_key]

theorem VimaxMILPFeasible.removalSet_card_le {cap : Assignment Q K} {k : V} {m : ℕ}
    (sol : VimaxMILPFeasible cap k m) :
    sol.removalSet.card ≤ m := by
  let Skeep : Finset V := univ.filter fun i ↦ sol.z i = 1
  have hDisj : Disjoint sol.removalSet Skeep :=
    disjoint_filter.mpr fun i _ h0 h1 ↦ zero_ne_one (h0.symm.trans h1)
  have hUnion : sol.removalSet ∪ Skeep = univ := by
    ext i
    simp [Skeep, sol.z_binary i]
  have hPart : sol.removalSet.card + Skeep.card = Fintype.card V := by
    rw [← card_union_of_disjoint hDisj, hUnion, card_univ]
  have hSum : ∑ i : V, sol.z i = (Skeep.card : K) := by
    have hEq : ∑ i : V, sol.z i = ∑ i : V, if i ∈ Skeep then (1 : K) else 0 := by
      refine sum_congr rfl fun i _ ↦ ?_
      rcases sol.z_binary i with h0 | h1
      · simp [Skeep, h0]
      · simp [Skeep, h1]
    rw [hEq, sum_boole]
    simp
  have hBound : (Fintype.card V : K) - (m : K) ≤ (Skeep.card : K) := hSum ▸ sol.card_bound
  have hCardK : ((sol.removalSet.card : ℕ) : K) ≤ (m : K) := by
    have hPartK : (sol.removalSet.card : K) + (Skeep.card : K) = (Fintype.card V : K) := by
      exact_mod_cast hPart
    linarith
  exact (Nat.cast_le (α := K)).mp hCardK

private lemma cap_mul_w_eq_deleteVertsCap {cap : Assignment Q K} {k : V} {m : ℕ}
    (sol : VimaxMILPFeasible cap k m) {a b : V} (e : Q a b) :
    cap e * sol.w a b e = deleteVertsCap cap (sol.removalSet : Set V) e := by
  rw [vimaxMILP_w_eq sol e]
  by_cases ha : a ∈ sol.removalSet <;> by_cases hb : b ∈ sol.removalSet
  · rw [VimaxMILPFeasible.mem_removalSet] at ha hb
    simp [ha, hb, deleteVertsCap_apply_of_mem_left]
  · rw [VimaxMILPFeasible.mem_removalSet] at ha hb
    simp [ha, deleteVertsCap_apply_of_mem_left]
  · rw [VimaxMILPFeasible.mem_removalSet] at ha hb
    simp [hb, deleteVertsCap_apply_of_mem_right]
  · have ha1 : sol.z a = 1 := by
      rcases sol.z_binary a with h0 | h1
      · exact False.elim (ha ((VimaxMILPFeasible.mem_removalSet sol).2 h0))
      · exact h1
    have hb1 : sol.z b = 1 := by
      rcases sol.z_binary b with h0 | h1
      · exact False.elim (hb ((VimaxMILPFeasible.mem_removalSet sol).2 h0))
      · exact h1
    simp [ha, hb, ha1, hb1, deleteVertsCap_apply_of_notMem]

/-- **VIMAX MILP Upper Bound** (`arXiv:2302.01227v1`, Section 3.2.2): every feasible MILP
solution encodes an admissible removal set $S \subseteq V \setminus \{k\}$ of size at most $m$
and achieves objective at most `vimaxCardValue cap k m`. -/
theorem vimaxMILP_le_vimaxCardValue {cap : Assignment Q K} (hcap : 0 ≤ cap) (k : V) {m : ℕ}
    (sol : VimaxMILPFeasible cap k m) :
    vimaxMILPObj cap k sol ≤ vimaxCardValue cap k m := by
  let S : Finset V := sol.removalSet
  let capS : Assignment Q K := deleteVertsCap cap (S : Set V)
  have hcapS : 0 ≤ capS := deleteVertsCap_nonneg hcap (S : Set V)
  have hObjLe : vimaxMILPObj cap k sol ≤ allPairsVitality capS k := by
    rw [vimaxMILPObj_def, allPairsVitality_eq_sum_pairVitality, ← sum_sub_distrib]
    refine sum_le_sum fun s hs ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun t ht ↦ ?_
    have hst : s ≠ t := (mem_erase.mp ht).1.symm
    let f : Flow capS s t :=
      mkFlowOfConserve hst (fun a b e ↦ sol.x a b e s t)
        (fun a b e ↦ sol.x_nonneg a b e s hs t ht)
        (fun a b e ↦ (sol.x_le_cap a b e s hs t ht).trans_eq (cap_mul_w_eq_deleteVertsCap sol e))
        (sol.v s t) (sol.v_nonneg s hs t ht) (sol.conserve s hs t ht)
    have hvLe : sol.v s t ≤ maxFlowVal capS s t := by
      rw [← mkFlowOfConserve_val hst (fun a b e ↦ sol.x a b e s t)
        (fun a b e ↦ sol.x_nonneg a b e s hs t ht)
        (fun a b e ↦ (sol.x_le_cap a b e s hs t ht).trans_eq (cap_mul_w_eq_deleteVertsCap sol e))
        (sol.v s t) (sol.v_nonneg s hs t ht) (sol.conserve s hs t ht)]
      exact le_maxFlowVal_of_flow hcapS f
    by_cases hST : s ∈ S ∨ t ∈ S
    · have hvZero : sol.v s t ≤ 0 := by
        rcases hST with hsS | htS
        · exact hvLe.trans_eq (maxFlowVal_deleteVertsCap_of_mem_left hcap hsS t)
        · exact hvLe.trans_eq (maxFlowVal_deleteVertsCap_of_mem_right hcap s htS)
      have hyNonneg :
          0 ≤ ∑ a ∈ univ.erase k, ∑ b ∈ univ.erase k, ∑ e : Q a b,
            cap e * sol.yEdge a b e s t :=
        sum_nonneg fun a ha ↦ sum_nonneg fun b hb ↦ sum_nonneg fun e _ ↦
          mul_nonneg (hcap a b e) (sol.yEdge_nonneg a ha b hb e s hs t ht)
      have hpZero : pairVitality capS k s t = 0 := by
        rcases hST with hsS | htS
        · exact pairVitality_deleteVertsCap_of_mem_left hcap k hsS t
        · exact pairVitality_deleteVertsCap_of_mem_right hcap k s htS
      rw [hpZero]
      linarith
    · push Not at hST
      let U : Finset V := univ \ insert k S
      have hSub : U ⊆ univ.erase k := fun x hx ↦ by
        simp only [U, mem_sdiff, mem_univ, true_and, mem_insert, not_or] at hx
        exact mem_erase.mpr ⟨hx.1, mem_univ x⟩
      have hsU : s ∈ U := by
        simp only [U, mem_sdiff, mem_univ, true_and, mem_insert, not_or]
        exact ⟨(mem_erase.mp hs).1, hST.1⟩
      have htU : t ∈ U := by
        simp only [U, mem_sdiff, mem_univ, true_and, mem_insert, not_or]
        exact ⟨(mem_erase.mp ht).2 |> mem_erase.mp |>.1, hST.2⟩
      have hCompl : (Uᶜ : Set V) = (S : Set V) ∪ {k} := by
        ext x
        simp only [Set.mem_compl_iff, mem_coe, U, mem_sdiff, mem_univ, true_and, mem_insert,
          Set.mem_union, Set.mem_singleton_iff]
        tauto
      have hyLe :
          maxFlowVal (deleteVertsCap capS {k}) s t ≤
            ∑ a ∈ univ.erase k, ∑ b ∈ univ.erase k, ∑ e : Q a b, cap e * sol.yEdge a b e s t := by
        have hCapEq : deleteVertsCap capS {k} = deleteVertsCap cap (Uᶜ : Set V) := by
          rw [hCompl, deleteVertsCap_deleteVertsCap]
        rw [hCapEq]
        refine (maxFlowVal_le_sum_yEdge_of_support hcap hsU htU
          (fun i ↦ sol.yPot i s t) (fun a b e ↦ sol.yEdge a b e s t)
          (fun a ha b hb e ↦ sol.yEdge_nonneg a (hSub ha) b (hSub hb) e s hs t ht)
          (fun a ha b hb e ↦ ?_) (sol.dual_st s hs t ht)).trans ?_
        · have haNotS : a ∉ S := by
            simp only [U, mem_sdiff, mem_univ, true_and, mem_insert, not_or] at ha
            exact ha.2
          have hbNotS : b ∉ S := by
            simp only [U, mem_sdiff, mem_univ, true_and, mem_insert, not_or] at hb
            exact hb.2
          have ha1 : sol.z a = 1 := by
            rcases sol.z_binary a with h0 | h1
            · exact False.elim (haNotS ((VimaxMILPFeasible.mem_removalSet sol).2 h0))
            · exact h1
          have hb1 : sol.z b = 1 := by
            rcases sol.z_binary b with h0 | h1
            · exact False.elim (hbNotS ((VimaxMILPFeasible.mem_removalSet sol).2 h0))
            · exact h1
          have hw1 : sol.w a b e = 1 := by
            rw [vimaxMILP_w_eq sol e]
            simp [ha1, hb1]
          have hde := sol.dual_edge a (hSub ha) b (hSub hb) e s hs t ht
          rw [hw1] at hde
          simpa using hde
        · have hInner :
              ∑ a ∈ U, ∑ b ∈ U, ∑ e : Q a b, cap e * sol.yEdge a b e s t ≤
                ∑ a ∈ U, ∑ b ∈ univ.erase k, ∑ e : Q a b, cap e * sol.yEdge a b e s t :=
            sum_le_sum fun a ha ↦
              sum_le_sum_of_subset_of_nonneg hSub fun b hb _ ↦
                sum_nonneg fun e _ ↦
                  mul_nonneg (hcap a b e) (sol.yEdge_nonneg a (hSub ha) b hb e s hs t ht)
          exact hInner.trans
            (sum_le_sum_of_subset_of_nonneg hSub fun a ha _ ↦
              sum_nonneg fun b hb ↦ sum_nonneg fun e _ ↦
                mul_nonneg (hcap a b e) (sol.yEdge_nonneg a ha b hb e s hs t ht))
      rw [pairVitality_def]
      exact sub_le_sub hvLe hyLe
  exact hObjLe.trans (le_vimaxCardValue cap sol.key_notMem_removalSet sol.removalSet_card_le)

/-- Any admissible removal subset `S : Finset V` with `k ∉ S` and `S.card ≤ m` yields a feasible
VIMAX MILP solution with vertex indicators `z i = if i ∈ S then 0 else 1` and objective equal to
`allPairsVitality (deleteVertsCap cap (S : Set V)) k`. -/
theorem exists_vimaxMILP_eq_of_set {cap : Assignment Q K} (hcap : 0 ≤ cap) (k : V)
    {m : ℕ} {S : Finset V} (hk : k ∉ S) (hm : S.card ≤ m) :
    ∃ sol : VimaxMILPFeasible cap k m,
      sol.z = (fun i ↦ if i ∈ S then (0 : K) else 1) ∧
      vimaxMILPObj cap k sol = allPairsVitality (deleteVertsCap cap (S : Set V)) k := by
  classical
  obtain ⟨v, x, yPot, yEdge, hcons, hxCap, hdualEdge, hdualSt, hv0, hx0, hy0, hObjEq⟩ :=
    exists_optimal_primal_sub hcap k S
  let z0 : V → K := fun i ↦ if i ∈ S then 0 else 1
  let w0 : ∀ a b, Q a b → K := fun a b _ ↦ if a ∉ S ∧ b ∉ S then 1 else 0
  refine ⟨
    { z := z0, w := w0, v := v, x := x, yPot := yPot, yEdge := yEdge
      card_bound := by
        have hSum : ∑ i : V, z0 i = ((univ \ S).card : K) := by
          have hEq : ∑ i : V, z0 i = ∑ i : V, if i ∈ univ \ S then (1 : K) else 0 := by
            refine sum_congr rfl fun i _ ↦ ?_
            simp [z0]
          rw [hEq, sum_boole]
          congr 2
          ext x
          simp
        have hCard : S.card + (univ \ S).card = Fintype.card V := by
          rw [add_comm, card_sdiff_add_card_eq_card (subset_univ S), card_univ]
        have hCardK : (S.card : K) + ((univ \ S).card : K) = (Fintype.card V : K) := by
          exact_mod_cast hCard
        have hmK : (S.card : K) ≤ (m : K) := (Nat.cast_le (α := K)).mpr hm
        rw [hSum]
        linarith
      z_key := by simp [z0, hk]
      w_le_left := fun a b _ ↦ by
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [z0, w0, ha, hb]
      w_le_right := fun a b _ ↦ by
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [z0, w0, ha, hb]
      w_ge_sub := fun a b _ ↦ by
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [z0, w0, ha, hb]
      conserve := hcons
      x_le_cap := hxCap
      dual_edge := hdualEdge
      dual_st := hdualSt
      z_binary := fun i ↦ by by_cases hi : i ∈ S <;> simp [z0, hi]
      w_nonneg := fun a b _ ↦ by dsimp only [w0]; split_ifs <;> simp
      v_nonneg := hv0
      x_nonneg := hx0
      yEdge_nonneg := hy0 }, rfl, ?_⟩
  rw [vimaxMILPObj_def, hObjEq]

/-- **VIMAX MILP Exact Attainment** (`arXiv:2302.01227v1`, Section 3.2.2): whenever `0 ≤ cap`,
there exists a feasible MILP solution attaining `vimaxCardValue cap k m`. -/
theorem exists_vimaxMILP_eq_vimaxCardValue {cap : Assignment Q K} (hcap : 0 ≤ cap) (k : V)
    (m : ℕ) :
    ∃ sol : VimaxMILPFeasible cap k m, vimaxMILPObj cap k sol = vimaxCardValue cap k m := by
  obtain ⟨S, hk, hm, hOpt⟩ := exists_eq_vimaxCardValue cap k m
  obtain ⟨sol, -, hObj⟩ := exists_vimaxMILP_eq_of_set hcap k hk hm
  exact ⟨sol, hObj.trans hOpt⟩

end OrderedVimaxMILP

end VimaxMILP

/-! ### 3. Section 6.1 — Reduced MILP Constraints -/

section ReducedMILP

variable {V : Type u} {K : Type w}

/-- Reduced MILP constraints (`arXiv:2302.01227v1`, Section 6.1,
, lines 583–590): vertices in $Q$ (having fewer than
two vertex-disjoint paths to $k$) must be retained ($z_i = 1$), and at least two neighbors of $k$
in $N(k)$ must be retained ($\sum_{i \in N(k)} z_i \ge 2$). -/
def VimaxReducedConstraints [CommRing K] [LinearOrder K] (Q_set N_k : Finset V)
    (z : V → K) : Prop :=
  (∀ i ∈ Q_set, z i = 1) ∧ (2 : K) ≤ ∑ i ∈ N_k, z i

theorem vimaxReducedConstraints_def [CommRing K] [LinearOrder K] (Q_set N_k : Finset V)
    (z : V → K) :
    VimaxReducedConstraints Q_set N_k z ↔
      (∀ i ∈ Q_set, z i = 1) ∧ (2 : K) ≤ ∑ i ∈ N_k, z i := by
  rw [VimaxReducedConstraints]

/-- For any binary vector $z : V \to \{0, 1\}$ with removal set $S = \{i \in V \mid z_i = 0\}$,
the reduced MILP constraints hold iff $S \cap Q = \emptyset$ and $|N(k) \setminus S| \ge 2$. -/
theorem vimaxReducedConstraints_iff_of_binary [Fintype V] [DecidableEq V]
    [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (Q_set N_k : Finset V) {z : V → K} (hz : ∀ i : V, z i = 0 ∨ z i = 1) :
    VimaxReducedConstraints Q_set N_k z ↔
      (univ.filter fun i ↦ z i = 0) ∩ Q_set = ∅ ∧
        2 ≤ (N_k \ univ.filter fun i ↦ z i = 0).card := by
  let S : Finset V := univ.filter fun i ↦ z i = 0
  rw [vimaxReducedConstraints_def]
  refine and_congr ?_ ?_
  · constructor
    · intro hQ
      ext x
      simp only [mem_inter, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
      intro hx0 hxQ
      exact zero_ne_one (hx0.symm.trans (hQ x hxQ))
    · intro hDisj i hiQ
      have hiNotS : i ∉ S := by
        intro hiS
        have hMem : i ∈ S ∩ Q_set := mem_inter.mpr ⟨hiS, hiQ⟩
        rw [hDisj] at hMem
        exact notMem_empty i hMem
      have hne0 : z i ≠ 0 := by
        simpa [S] using hiNotS
      rcases hz i with h0 | h1
      · exact False.elim (hne0 h0)
      · exact h1
  · have hSum : ∑ i ∈ N_k, z i = ((N_k \ S).card : K) := by
      have hEq : ∑ i ∈ N_k, z i = ∑ i ∈ N_k, if i ∈ N_k \ S then (1 : K) else 0 := by
        refine sum_congr rfl fun i hiN ↦ ?_
        by_cases hiS : i ∈ S
        · have hz0 : z i = 0 := by simpa [S] using hiS
          simp [hz0, hiS]
        · have hne0 : z i ≠ 0 := by simpa [S] using hiS
          have hz1 : z i = 1 := (hz i).resolve_left hne0
          simp [hz1, hiN, hiS]
      rw [hEq, sum_boole]
      have hFilt : N_k.filter (· ∈ N_k \ S) = N_k \ S := by
        ext x
        simp only [mem_filter, mem_sdiff, and_iff_right_iff_imp]
        exact fun h ↦ h.1
      rw [hFilt]
    rw [hSum]
    exact ⟨fun h ↦ (Nat.cast_le (α := K)).mp h, fun h ↦ (Nat.cast_le (α := K)).mpr h⟩

/-- Indicator form of `vimaxReducedConstraints_iff_of_binary` for
$z_i = \mathbf{1}_{i \notin S}$. -/
theorem vimaxReducedConstraints_indicator_iff [DecidableEq V]
    [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (Q_set N_k S : Finset V) :
    VimaxReducedConstraints Q_set N_k (fun i : V ↦ if i ∈ S then (0 : K) else 1) ↔
      S ∩ Q_set = ∅ ∧ 2 ≤ (N_k \ S).card := by
  rw [vimaxReducedConstraints_def]
  refine and_congr ?_ ?_
  · constructor
    · intro hQ
      ext x
      simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro hxS hxQ
      have h1 := hQ x hxQ
      simp [hxS] at h1
    · intro hDisj i hiQ
      have hiNotS : i ∉ S := by
        intro hiS
        have hMem : i ∈ S ∩ Q_set := mem_inter.mpr ⟨hiS, hiQ⟩
        rw [hDisj] at hMem
        exact notMem_empty i hMem
      simp [hiNotS]
  · have hSum : ∑ i ∈ N_k, (if i ∈ S then (0 : K) else 1) = ((N_k \ S).card : K) := by
      have hEq :
          ∑ i ∈ N_k, (if i ∈ S then (0 : K) else 1) =
            ∑ i ∈ N_k, if i ∈ N_k \ S then (1 : K) else 0 := by
        refine sum_congr rfl fun i hiN ↦ ?_
        by_cases hiS : i ∈ S <;> simp [hiN, hiS]
      rw [hEq, sum_boole]
      have hFilt : N_k.filter (· ∈ N_k \ S) = N_k \ S := by
        ext x
        simp only [mem_filter, mem_sdiff, and_iff_right_iff_imp]
        exact fun h ↦ h.1
      rw [hFilt]
    rw [hSum]
    exact ⟨fun h ↦ (Nat.cast_le (α := K)).mp h, fun h ↦ (Nat.cast_le (α := K)).mpr h⟩

end ReducedMILP

/-! ### 4. Appendix C — Benders Decomposition Master and Dual Subproblem -/

section Benders

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [DecidableEq V] [∀ a b, Fintype (Q a b)]

/-- Feasible solution to the Benders integer master problem (`arXiv:2302.01227v1`, Appendix C,
, lines 826–843), selecting vertex-retention variables $z_i$,
edge-retention variables $w_{i,j}$, and an incumbent upper bound variable $\eta = \mathcal{L}_k$. -/
structure BendersMasterFeasible [CommRing K] [LinearOrder K] (k : V) (m : ℕ) (z : V → K)
    (w : ∀ a b, Q a b → K) (eta : K) : Prop where
  /-- Cardinality budget $\sum_{i \in V} z_i \ge n - m$. -/
  card_bound : (Fintype.card V : K) - (m : K) ≤ ∑ i : V, z i
  /-- Key vertex $k$ is retained ($z_k = 1$). -/
  z_key : z k = 1
  /-- Edge retention bound $w_{i,j} \le z_i$. -/
  w_le_left : ∀ a b (e : Q a b), w a b e ≤ z a
  /-- Edge retention bound $w_{i,j} \le z_j$. -/
  w_le_right : ∀ a b (e : Q a b), w a b e ≤ z b
  /-- Edge retention linearization $w_{i,j} \ge z_i + z_j - 1$. -/
  w_ge_sub : ∀ a b (e : Q a b), z a + z b - 1 ≤ w a b e
  /-- Integrality $z_i \in \{0, 1\}$. -/
  z_binary : ∀ i : V, z i = 0 ∨ z i = 1
  /-- Nonnegativity $w_{i,j} \ge 0$. -/
  w_nonneg : ∀ a b (e : Q a b), 0 ≤ w a b e
  /-- Nonnegativity $\mathcal{L}_k \ge 0$. -/
  eta_nonneg : 0 ≤ eta

/-- Feasible solution to the primal Benders subproblem for fixed edge-retention variables
$w_{i,j}$ (`arXiv:2302.01227v1`, Section 3.2.2 & Appendix C, lines 321–334 & 847). -/
structure BendersPrimalSubFeasible [CommRing K] [LinearOrder K] (cap : Assignment Q K) (k : V)
    (w : ∀ a b, Q a b → K) where
  /-- Primal `s`–`t` flow value variables $v_{s,t}$. -/
  v : V → V → K
  /-- Primal `s`–`t` edge flow variables $x_{i,j,s,t}$. -/
  x : ∀ a b, Q a b → V → V → K
  /-- Dual vertex potential variables $y_{i,s,t}$. -/
  yPot : V → V → V → K
  /-- Dual edge cut variables $y_{i,j,s,t}$ on $E'$. -/
  yEdge : ∀ a b, Q a b → V → V → K
  /-- Primal flow conservation at every vertex $i \in V$. -/
  conserve : ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s, ∀ i : V,
    (∑ j : V, ∑ e : Q i j, x i j e s t) - (∑ j : V, ∑ e : Q j i, x j i e s t) =
      if i = s then v s t else if i = t then -v s t else 0
  /-- Capacity coupling $x_{i,j,s,t} \le u_{i,j} w_{i,j}$. -/
  x_le_cap : ∀ a b (e : Q a b), ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
    x a b e s t ≤ cap e * w a b e
  /-- Relaxed dual edge inequality $y_{i,s,t} - y_{j,s,t} + y_{i,j,s,t} \ge -(1 - w_{i,j})$. -/
  dual_edge : ∀ a ∈ univ.erase k, ∀ b ∈ univ.erase k, ∀ (e : Q a b),
    ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
    -(1 - w a b e) ≤ yPot a s t - yPot b s t + yEdge a b e s t
  /-- Dual terminal separation $-y_{s,s,t} + y_{t,s,t} \ge 1$. -/
  dual_st : ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
    1 ≤ -yPot s s t + yPot t s t
  /-- Nonnegativity $v_{s,t} \ge 0$. -/
  v_nonneg : ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s, 0 ≤ v s t
  /-- Nonnegativity $x_{i,j,s,t} \ge 0$. -/
  x_nonneg : ∀ a b (e : Q a b), ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
    0 ≤ x a b e s t
  /-- Nonnegativity $y_{i,j,s,t} \ge 0$ on $E'$. -/
  yEdge_nonneg : ∀ a ∈ univ.erase k, ∀ b ∈ univ.erase k, ∀ (e : Q a b),
    ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
    0 ≤ yEdge a b e s t

/-- Objective function of the primal Benders subproblem for fixed $w$. -/
def bendersPrimalSubObj [CommRing K] [LinearOrder K] (cap : Assignment Q K) (k : V)
    {w : ∀ a b, Q a b → K} (psol : BendersPrimalSubFeasible cap k w) : K :=
  (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s, psol.v s t) -
    (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s,
      ∑ a ∈ univ.erase k, ∑ b ∈ univ.erase k, ∑ e : Q a b, cap e * psol.yEdge a b e s t)

/-- Feasible solution to the Benders dual linear subproblem (`arXiv:2302.01227v1`, Appendix C,
, lines 849–866). -/
structure BendersDualSubFeasible [CommRing K] [LinearOrder K] (cap : Assignment Q K)
    (k : V) where
  /-- Dual variables $x'_{i,s,t}$ for flow balance constraints on $V$. -/
  xPot : V → V → V → K
  /-- Dual variables $x'_{i,j,s,t} \ge 0$ for edge capacity constraints on $E$. -/
  xEdge : ∀ a b, Q a b → V → V → K
  /-- Dual variables $y'_{s,t} \le 0$ for terminal potential separation constraints. -/
  ySt : V → V → K
  /-- Dual variables $y'_{i,j,s,t} \le 0$ on $E'$ for relaxed cut-edge constraints. -/
  yEdge : ∀ a b, Q a b → V → V → K
  /-- Dual edge inequality $x'_{i,s,t} - x'_{j,s,t} + x'_{i,j,s,t} \ge 0$ on $E$. -/
  x_dual_edge : ∀ a b (e : Q a b), ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
    0 ≤ xPot a s t - xPot b s t + xEdge a b e s t
  /-- Dual terminal separation $-x'_{s,s,t} + x'_{t,s,t} \ge 1$. -/
  x_dual_st : ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
    1 ≤ -xPot s s t + xPot t s t
  /-- Dual flow conservation for $y'_{i,j,s,t}$ on $G \setminus \{k\}$. -/
  y_conserve : ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s, ∀ i ∈ univ.erase k,
    (∑ j ∈ univ.erase k, ∑ e : Q i j, yEdge i j e s t) -
        (∑ r ∈ univ.erase k, ∑ e : Q r i, yEdge r i e s t) =
      if i = s then ySt s t else if i = t then -ySt s t else 0
  /-- Lower bound $y'_{i,j,s,t} \ge -u_{i,j}$ on $E'$. -/
  y_ge_neg_cap : ∀ a ∈ univ.erase k, ∀ b ∈ univ.erase k, ∀ (e : Q a b),
    ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
    -cap e ≤ yEdge a b e s t
  /-- Nonnegativity $x'_{i,j,s,t} \ge 0$ on $E$. -/
  xEdge_nonneg : ∀ a b (e : Q a b), ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
    0 ≤ xEdge a b e s t
  /-- Nonpositivity $y'_{s,t} \le 0$. -/
  ySt_nonpos : ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s, ySt s t ≤ 0
  /-- Nonpositivity $y'_{i,j,s,t} \le 0$ on $E'$. -/
  yEdge_nonpos : ∀ a ∈ univ.erase k, ∀ b ∈ univ.erase k, ∀ (e : Q a b),
    ∀ s ∈ univ.erase k, ∀ t ∈ (univ.erase k).erase s,
    yEdge a b e s t ≤ 0

/-- Objective function of the Benders dual subproblem (`arXiv:2302.01227v1`, line 851):
$$\sum_{s,t \in V',\, s \neq t} \sum_{(i,j) \in E} u_{i,j} w_{i,j} x'_{i,j,s,t} +
  \sum_{s,t \in V',\, s \neq t} y'_{s,t} -
  \sum_{s,t \in V',\, s \neq t} \sum_{(i,j) \in E'} (1 - w_{i,j}) y'_{i,j,s,t}.$$ -/
def bendersDualObj [CommRing K] [LinearOrder K] (cap : Assignment Q K) (k : V)
    (w : ∀ a b, Q a b → K) (dsol : BendersDualSubFeasible cap k) : K :=
  (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s,
      ∑ a : V, ∑ b : V, ∑ e : Q a b, cap e * w a b e * dsol.xEdge a b e s t) +
    (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s, dsol.ySt s t) -
    (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s,
      ∑ a ∈ univ.erase k, ∑ b ∈ univ.erase k, ∑ e : Q a b,
        (1 - w a b e) * dsol.yEdge a b e s t)

theorem bendersDualObj_def [CommRing K] [LinearOrder K] (cap : Assignment Q K) (k : V)
    (w : ∀ a b, Q a b → K) (dsol : BendersDualSubFeasible cap k) :
    bendersDualObj cap k w dsol =
      (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s,
          ∑ a : V, ∑ b : V, ∑ e : Q a b, cap e * w a b e * dsol.xEdge a b e s t) +
        (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s, dsol.ySt s t) -
        (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s,
          ∑ a ∈ univ.erase k, ∑ b ∈ univ.erase k, ∑ e : Q a b,
            (1 - w a b e) * dsol.yEdge a b e s t) := by
  rw [bendersDualObj]

section OrderedBenders

variable [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Benders Subproblem Weak Duality** (`arXiv:2302.01227v1`, Appendix C, lines 849–866): for any
fixed edge-retention vector $w$, every primal subproblem feasible solution has objective at most
`bendersDualObj cap k w dsol`. -/
theorem bendersWeakDuality {cap : Assignment Q K} {k : V} {w : ∀ a b, Q a b → K}
    (psol : BendersPrimalSubFeasible cap k w) (dsol : BendersDualSubFeasible cap k) :
    bendersPrimalSubObj cap k psol ≤ bendersDualObj cap k w dsol := by
  rw [bendersPrimalSubObj, bendersDualObj_def]
  have hSumForm :
      (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s,
          ∑ a : V, ∑ b : V, ∑ e : Q a b, cap e * w a b e * dsol.xEdge a b e s t) +
        (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s, dsol.ySt s t) -
        (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s,
          ∑ a ∈ univ.erase k, ∑ b ∈ univ.erase k, ∑ e : Q a b,
            (1 - w a b e) * dsol.yEdge a b e s t) =
      ∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s,
        ((∑ a : V, ∑ b : V, ∑ e : Q a b, cap e * w a b e * dsol.xEdge a b e s t) +
          dsol.ySt s t -
          ∑ a ∈ univ.erase k, ∑ b ∈ univ.erase k, ∑ e : Q a b,
            (1 - w a b e) * dsol.yEdge a b e s t) := by
    simp only [sum_add_distrib, sum_sub_distrib]
  rw [hSumForm, ← sum_sub_distrib]
  refine sum_le_sum fun s hs ↦ ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t ht ↦ ?_
  have hst : s ≠ t := (mem_erase.mp ht).1.symm
  have hxBound :
      psol.v s t ≤ ∑ a : V, ∑ b : V, ∑ e : Q a b, cap e * w a b e * dsol.xEdge a b e s t := by
    have hTeleX :
        ∑ a : V, ∑ b : V, ∑ e : Q a b,
            (dsol.xPot b s t - dsol.xPot a s t) * psol.x a b e s t =
          (-dsol.xPot s s t + dsol.xPot t s t) * psol.v s t := by
      have hNeg :
          (∑ a : V, ∑ b : V, ∑ e : Q a b,
              (dsol.xPot b s t - dsol.xPot a s t) * psol.x a b e s t) =
            -(∑ a ∈ univ, ∑ b ∈ univ, ∑ e : Q a b,
              (dsol.xPot a s t - dsol.xPot b s t) * psol.x a b e s t) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun a _ ↦ ?_
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun b _ ↦ ?_
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun e _ ↦ by ring
      rw [hNeg, sum_potential_diff_mul_eq (fun i ↦ dsol.xPot i s t) (fun a b e ↦ psol.x a b e s t)]
      have hConsSum :
          (∑ i ∈ univ, dsol.xPot i s t *
              ((∑ j ∈ univ, ∑ e : Q i j, psol.x i j e s t) -
                (∑ r ∈ univ, ∑ e : Q r i, psol.x r i e s t))) =
            ∑ i ∈ univ,
              ((if i = s then dsol.xPot s s t * psol.v s t else 0) -
                (if i = t then dsol.xPot t s t * psol.v s t else 0)) := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [psol.conserve s hs t ht i]
        by_cases his : i = s
        · subst his
          simp [hst]
        · by_cases hit : i = t
          · subst hit
            simp [his]
          · simp [his, hit]
      rw [hConsSum, sum_sub_distrib]
      simp only [sum_ite_eq', mem_univ, ↓reduceIte]
      ring
    calc
      psol.v s t = 1 * psol.v s t := (one_mul _).symm
      _ ≤ (-dsol.xPot s s t + dsol.xPot t s t) * psol.v s t :=
        mul_le_mul_of_nonneg_right (dsol.x_dual_st s hs t ht) (psol.v_nonneg s hs t ht)
      _ = ∑ a : V, ∑ b : V, ∑ e : Q a b,
            (dsol.xPot b s t - dsol.xPot a s t) * psol.x a b e s t := hTeleX.symm
      _ ≤ ∑ a : V, ∑ b : V, ∑ e : Q a b, dsol.xEdge a b e s t * psol.x a b e s t := by
          refine sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ sum_le_sum fun e _ ↦ ?_
          have hdiff : dsol.xPot b s t - dsol.xPot a s t ≤ dsol.xEdge a b e s t := by
            have h := dsol.x_dual_edge a b e s hs t ht
            linarith
          exact mul_le_mul_of_nonneg_right hdiff (psol.x_nonneg a b e s hs t ht)
      _ ≤ ∑ a : V, ∑ b : V, ∑ e : Q a b, cap e * w a b e * dsol.xEdge a b e s t := by
          refine sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ sum_le_sum fun e _ ↦ ?_
          rw [mul_comm (cap e * w a b e)]
          exact mul_le_mul_of_nonneg_left (psol.x_le_cap a b e s hs t ht)
            (dsol.xEdge_nonneg a b e s hs t ht)
  have hyBound :
      -(∑ a ∈ univ.erase k, ∑ b ∈ univ.erase k, ∑ e : Q a b, cap e * psol.yEdge a b e s t) ≤
        dsol.ySt s t -
          ∑ a ∈ univ.erase k, ∑ b ∈ univ.erase k, ∑ e : Q a b,
            (1 - w a b e) * dsol.yEdge a b e s t := by
    let V' : Finset V := univ.erase k
    have hsV' : s ∈ V' := hs
    have htV' : t ∈ V' := (mem_erase.mp ht).2
    have hTeleY :
        ∑ a ∈ V', ∑ b ∈ V', ∑ e : Q a b,
            (psol.yPot a s t - psol.yPot b s t) * dsol.yEdge a b e s t =
          (-psol.yPot s s t + psol.yPot t s t) * (-dsol.ySt s t) := by
      rw [sum_potential_diff_mul_eq (fun i ↦ psol.yPot i s t) (fun a b e ↦ dsol.yEdge a b e s t)]
      have hConsSum :
          (∑ i ∈ V', psol.yPot i s t *
              ((∑ j ∈ V', ∑ e : Q i j, dsol.yEdge i j e s t) -
                (∑ r ∈ V', ∑ e : Q r i, dsol.yEdge r i e s t))) =
            ∑ i ∈ V',
              ((if i = s then psol.yPot s s t * dsol.ySt s t else 0) -
                (if i = t then psol.yPot t s t * dsol.ySt s t else 0)) := by
        refine sum_congr rfl fun i hi ↦ ?_
        rw [dsol.y_conserve s hs t ht i hi]
        by_cases his : i = s
        · subst his
          simp [hst]
        · by_cases hit : i = t
          · subst hit
            simp [his]
          · simp [his, hit]
      rw [hConsSum, sum_sub_distrib,
        sum_ite_eq' V' s (fun _ ↦ psol.yPot s s t * dsol.ySt s t),
        sum_ite_eq' V' t (fun _ ↦ psol.yPot t s t * dsol.ySt s t)]
      simp only [hsV', htV', ↓reduceIte]
      ring
    have hYStLe : -dsol.ySt s t ≤ (-psol.yPot s s t + psol.yPot t s t) * (-dsol.ySt s t) := by
      have hNonneg : 0 ≤ -dsol.ySt s t := neg_nonneg.mpr (dsol.ySt_nonpos s hs t ht)
      calc
        -dsol.ySt s t = 1 * (-dsol.ySt s t) := (one_mul _).symm
        _ ≤ (-psol.yPot s s t + psol.yPot t s t) * (-dsol.ySt s t) :=
          mul_le_mul_of_nonneg_right (psol.dual_st s hs t ht) hNonneg
    have hCombined :
        (-dsol.ySt s t) +
            ∑ a ∈ V', ∑ b ∈ V', ∑ e : Q a b, (-cap e) * psol.yEdge a b e s t ≤
          ∑ a ∈ V', ∑ b ∈ V', ∑ e : Q a b, -(1 - w a b e) * dsol.yEdge a b e s t := by
      calc
        (-dsol.ySt s t) +
            ∑ a ∈ V', ∑ b ∈ V', ∑ e : Q a b, (-cap e) * psol.yEdge a b e s t
            ≤ (∑ a ∈ V', ∑ b ∈ V', ∑ e : Q a b,
                (psol.yPot a s t - psol.yPot b s t) * dsol.yEdge a b e s t) +
              ∑ a ∈ V', ∑ b ∈ V', ∑ e : Q a b, psol.yEdge a b e s t * dsol.yEdge a b e s t := by
              refine add_le_add (hYStLe.trans_eq hTeleY.symm) ?_
              refine sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ sum_le_sum fun e _ ↦ ?_
              rw [mul_comm (psol.yEdge a b e s t)]
              exact mul_le_mul_of_nonneg_right (dsol.y_ge_neg_cap a ha b hb e s hs t ht)
                (psol.yEdge_nonneg a ha b hb e s hs t ht)
        _ = ∑ a ∈ V', ∑ b ∈ V', ∑ e : Q a b,
              (psol.yPot a s t - psol.yPot b s t + psol.yEdge a b e s t) *
                dsol.yEdge a b e s t := by
              simp only [← sum_add_distrib, ← add_mul]
        _ ≤ ∑ a ∈ V', ∑ b ∈ V', ∑ e : Q a b, -(1 - w a b e) * dsol.yEdge a b e s t := by
              refine sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ sum_le_sum fun e _ ↦ ?_
              exact mul_le_mul_of_nonpos_right
                (psol.dual_edge a ha b hb e s hs t ht)
                (dsol.yEdge_nonpos a ha b hb e s hs t ht)
    have hNegCap :
        (∑ a ∈ V', ∑ b ∈ V', ∑ e : Q a b, (-cap e) * psol.yEdge a b e s t) =
          -(∑ a ∈ V', ∑ b ∈ V', ∑ e : Q a b, cap e * psol.yEdge a b e s t) := by
      simp only [neg_mul, sum_neg_distrib]
    have hNegW :
        (∑ a ∈ V', ∑ b ∈ V', ∑ e : Q a b, -(1 - w a b e) * dsol.yEdge a b e s t) =
          -(∑ a ∈ V', ∑ b ∈ V', ∑ e : Q a b, (1 - w a b e) * dsol.yEdge a b e s t) := by
      simp only [neg_mul, sum_neg_distrib]
    rw [hNegCap, hNegW] at hCombined
    linarith
  linarith

/-- **Validity of the Benders Optimality Cut** (`arXiv:2302.01227v1`, Appendix C, line 876):
for any vertex subset $S \subseteq V$ with edge-retention vector
$w_{i,j} = \mathbf{1}_{i \notin S \wedge j \notin S}$ and any dual-feasible subproblem vector
`(x', y')`, the Benders optimality cut expression bounds $\mathcal{L}_k(G \setminus S)$ from
above. -/
theorem bendersOptimalityCut_valid {cap : Assignment Q K} (hcap : 0 ≤ cap) (k : V)
    (S : Finset V) (dsol : BendersDualSubFeasible cap k) :
    allPairsVitality (deleteVertsCap cap (S : Set V)) k ≤
      bendersDualObj cap k
        (fun a b (_ : Q a b) ↦ if a ∉ S ∧ b ∉ S then (1 : K) else 0) dsol := by
  obtain ⟨v, x, yPot, yEdge, hcons, hxCap, hdualEdge, hdualSt, hv0, hx0, hy0, hObjEq⟩ :=
    exists_optimal_primal_sub hcap k S
  let psol : BendersPrimalSubFeasible cap k
      (fun a b (_ : Q a b) ↦ if a ∉ S ∧ b ∉ S then (1 : K) else 0) :=
    { v := v, x := x, yPot := yPot, yEdge := yEdge
      conserve := hcons, x_le_cap := hxCap, dual_edge := hdualEdge
      dual_st := hdualSt, v_nonneg := hv0, x_nonneg := hx0, yEdge_nonneg := hy0 }
  have hPsolObj : bendersPrimalSubObj cap k psol =
      allPairsVitality (deleteVertsCap cap (S : Set V)) k := by
    rw [bendersPrimalSubObj]
    exact hObjEq
  exact hPsolObj.symm.trans_le (bendersWeakDuality psol dsol)

/-- Master-variable form of `bendersOptimalityCut_valid`: for any Benders master feasible `(z, w)`
with removal set $S = \{i \in V \mid z_i = 0\}$, the optimality cut holds at
$\mathcal{L}_k(G \setminus S)$. -/
theorem bendersOptimalityCut_valid_of_master {cap : Assignment Q K} (hcap : 0 ≤ cap) {k : V}
    {m : ℕ} {z : V → K} {w : ∀ a b, Q a b → K} {eta : K}
    (hMaster : BendersMasterFeasible k m z w eta) (dsol : BendersDualSubFeasible cap k) :
    allPairsVitality (deleteVertsCap cap ((univ.filter fun i ↦ z i = 0 : Finset V) : Set V)) k ≤
      bendersDualObj cap k w dsol := by
  let S : Finset V := univ.filter fun i ↦ z i = 0
  have hwEq : w = fun a b (_ : Q a b) ↦ if a ∉ S ∧ b ∉ S then (1 : K) else 0 := by
    funext a b e
    rw [w_eq_ite_of_binary (hMaster.z_binary a) (hMaster.z_binary b) (hMaster.w_nonneg a b e)
      (hMaster.w_le_left a b e) (hMaster.w_le_right a b e) (hMaster.w_ge_sub a b e)]
    have haIff : a ∉ S ↔ z a = 1 := by
      simp only [S, mem_filter, mem_univ, true_and]
      rcases hMaster.z_binary a with h | h <;> simp [h]
    have hbIff : b ∉ S ↔ z b = 1 := by
      simp only [S, mem_filter, mem_univ, true_and]
      rcases hMaster.z_binary b with h | h <;> simp [h]
    simp [haIff, hbIff]
  rw [hwEq]
  exact bendersOptimalityCut_valid hcap k S dsol

omit [∀ a b, Fintype (Q a b)] in
/-- Any admissible removal subset `S : Finset V` with `k ∉ S` and `S.card ≤ m` and any
`0 ≤ eta` yields a feasible solution to the Benders integer master problem.
-/
theorem bendersMasterFeasible_of_set (k : V) {m : ℕ} {S : Finset V}
    (hk : k ∉ S) (hm : S.card ≤ m) {eta : K} (heta : 0 ≤ eta) :
    BendersMasterFeasible (Q := Q) k m
      (fun i ↦ if i ∈ S then (0 : K) else 1)
      (fun a b _ ↦ if a ∉ S ∧ b ∉ S then (1 : K) else 0) eta where
  card_bound := by
    have hSum :
        (∑ i : V, if i ∈ S then (0 : K) else 1) = ((univ \ S).card : K) := by
      have hEq :
          (∑ i : V, if i ∈ S then (0 : K) else 1) =
            ∑ i : V, if i ∈ univ \ S then (1 : K) else 0 := by
        refine sum_congr rfl fun i _ ↦ ?_
        simp
      rw [hEq, sum_boole]
      congr 2
      ext x
      simp
    have hCard : S.card + (univ \ S).card = Fintype.card V := by
      rw [add_comm, card_sdiff_add_card_eq_card (subset_univ S), card_univ]
    have hCardK : (S.card : K) + ((univ \ S).card : K) = (Fintype.card V : K) := by
      exact_mod_cast hCard
    have hmK : (S.card : K) ≤ (m : K) := (Nat.cast_le (α := K)).mpr hm
    rw [hSum]
    linarith
  z_key := by simp [hk]
  w_le_left := fun a b _ ↦ by
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]
  w_le_right := fun a b _ ↦ by
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]
  w_ge_sub := fun a b _ ↦ by
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]
  z_binary := fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]
  w_nonneg := fun a b _ ↦ by split_ifs <;> simp
  eta_nonneg := heta

/-- For any nonnegative capacity assignment `cap` and removal subset `S : Finset V`, there exists
a feasible Benders primal subproblem solution at $w_{i,j} = \mathbf{1}_{i,j \notin S}$ with
objective $\mathcal{L}_k(G \setminus S)$. -/
theorem exists_bendersPrimalSubFeasible_of_set {cap : Assignment Q K} (hcap : 0 ≤ cap)
    (k : V) (S : Finset V) :
    ∃ psol : BendersPrimalSubFeasible cap k
        (fun a b (_ : Q a b) ↦ if a ∉ S ∧ b ∉ S then (1 : K) else 0),
      bendersPrimalSubObj cap k psol = allPairsVitality (deleteVertsCap cap (S : Set V)) k := by
  obtain ⟨v, x, yPot, yEdge, hcons, hxCap, hdualEdge, hdualSt, hv0, hx0, hy0, hObjEq⟩ :=
    exists_optimal_primal_sub hcap k S
  refine ⟨{
    v := v, x := x, yPot := yPot, yEdge := yEdge
    conserve := hcons, x_le_cap := hxCap, dual_edge := hdualEdge
    dual_st := hdualSt, v_nonneg := hv0, x_nonneg := hx0, yEdge_nonneg := hy0 }, ?_⟩
  rw [bendersPrimalSubObj]
  exact hObjEq

/-- For any nonnegative capacity assignment `cap` and key vertex `k`, the Benders dual
subproblem is nonempty. -/
theorem exists_bendersDualSubFeasible {cap : Assignment Q K} (hcap : 0 ≤ cap) (k : V) :
    Nonempty (BendersDualSubFeasible cap k) := by
  refine ⟨{
    xPot := fun i _ t ↦ if i = t then 1 else 0
    xEdge := fun _ _ _ _ _ ↦ 1
    ySt := fun _ _ ↦ 0
    yEdge := fun _ _ _ _ _ ↦ 0
    x_dual_edge := fun a b _ _ _ t _ ↦ by
      by_cases ha : a = t <;> by_cases hb : b = t <;> simp [ha, hb]
    x_dual_st := fun s _ t ht ↦ by
      have hst : s ≠ t := (mem_erase.mp ht).1.symm
      simp [hst]
    y_conserve := fun _ _ _ _ _ _ ↦ by simp
    y_ge_neg_cap := fun a _ b _ e _ _ _ _ ↦ neg_nonpos.mpr (hcap a b e)
    xEdge_nonneg := fun _ _ _ _ _ _ _ ↦ zero_le_one
    ySt_nonpos := fun _ _ _ _ ↦ le_rfl
    yEdge_nonpos := fun _ _ _ _ _ _ _ _ _ ↦ le_rfl }⟩

end OrderedBenders

end Benders

end Papers.arxiv_2302_01227
