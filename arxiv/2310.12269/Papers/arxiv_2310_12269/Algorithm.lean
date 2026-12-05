module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, Frederik Glitzner,
   "Weakly-Popular and Super-Popular Matchings with Ties and Their Connection to Stable
   Matchings", arXiv:2310.12269, https://arxiv.org/abs/2310.12269. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12269.GaleShapley
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Approximation Guarantees and Theorem 3 for $\textsc{max-}\gamma\textsc{-PM}$

Formalization of Claims 4–7 and Theorem 3 (`main.tex:330-441`) of Gergely Csáji and Frederik
Glitzner, "Weakly-Popular and Super-Popular Matchings with Ties and Their Connection to Stable
Matchings" (`arXiv:2310.12269`).

## Main definitions

* `Papers.arxiv_2310_12269.approxAlgorithm`: runs Gale–Shapley on the six-copy duplicated
  instance $I'$ and projects the resulting stable matching back to $G$ (`main.tex:302-306`).

## Main results

* `Papers.arxiv_2310_12269.approx_isGammaPopular`: Claim 4 (`main.tex:377-379`), proving $M$
  is $\gamma$-popular.
* `Papers.arxiv_2310_12269.approx_two_thirds`: Claim 5 (`main.tex:399-401`), proving
  $2|N| \le 3|M|$ for any matching $N$.
* `Papers.arxiv_2310_12269.approx_three_fourths`: Claim 6 (`main.tex:408-410`), proving
  $3|N| \le 4|M|$ for any $\gamma$-popular matching $N$.
* `Papers.arxiv_2310_12269.approx_four_fifths`: Claim 7 (`main.tex:425-427`), proving
  $4|N| \le 5|M|$ for any $\gamma$-min stable matching $N$.
* `Papers.arxiv_2310_12269.theorem_approx_algorithm`: Theorem 3 (`main.tex:330-338`).
* `Papers.arxiv_2310_12269.exists_isGammaPopular` and `theorem_approx_weak_popularity`:
  existence and weak-popularity / weak-stability approximation corollaries.
-/

public section

namespace Papers.arxiv_2310_12269

open Finset

section Analysis

variable {U W E : Type*}
variable {I : GammaInstance U W E}
variable {tieU tieW : E → ℕ} {htieU : Function.Injective tieU} {htieW : Function.Injective tieW}
variable {M' : Finset (DupEdge E)}

/-! ### Claim 4: $M$ is $\gamma$-popular (`main.tex:377-395`) -/

private noncomputable def phiU (G : BipartiteGraph U W E) (M' : Finset (DupEdge E)) (u : U) : ℤ :=
  match (dupGraph G).partnerU M' u with
  | none => 0
  | some d => if d.copy.isABC then -1 else 1

private noncomputable def phiW (G : BipartiteGraph U W E) (M' : Finset (DupEdge E)) (w : W) : ℤ :=
  match (dupGraph G).partnerW M' w with
  | none => 0
  | some d => if d.copy.isABC then 1 else -1

/-- **Claim 4** (`main.tex:377-379`): For any stable matching $M'$ in $I'$, its projection
$M = \mathrm{projectMatching}(M')$ is $\gamma$-popular in $I$. -/
theorem approx_isGammaPopular [Fintype U] [Fintype W]
    (hStab : (dupStrictPref I tieU tieW htieU htieW).IsStrictStable M') :
    I.IsGammaPopular (projectMatching M') := by
  classical
  have hM := isMatching_projectMatching hStab.isMatching
  refine ⟨hM, fun N hN => ?_⟩
  have hSumZero : (∑ u : U, phiU I.graph M' u) + (∑ w : W, phiW I.graph M' w) = 0 := by
    rw [(dupGraph I.graph).sum_u_eq_sum_matching_add_unmatched hStab.isMatching (phiU I.graph M'),
        (dupGraph I.graph).sum_w_eq_sum_matching_add_unmatched hStab.isMatching (phiW I.graph M')]
    have hU0 : ∑ u ∈ (dupGraph I.graph).unmatchedU M', phiU I.graph M' u = 0 := by
      apply Finset.sum_eq_zero; intro u hu
      unfold phiU; rw [(dupGraph I.graph).mem_unmatchedU_iff.1 hu]
    have hW0 : ∑ w ∈ (dupGraph I.graph).unmatchedW M', phiW I.graph M' w = 0 := by
      apply Finset.sum_eq_zero; intro w hw
      unfold phiW; rw [(dupGraph I.graph).mem_unmatchedW_iff.1 hw]
    rw [hU0, hW0, add_zero, add_zero, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro d hdM'
    unfold phiU phiW
    rw [(dupGraph I.graph).partnerU_of_mem hStab.isMatching hdM',
        (dupGraph I.graph).partnerW_of_mem hStab.isMatching hdM']
    dsimp only; split_ifs <;> omega
  suffices hge : (∑ u : U, phiU I.graph M' u) + (∑ w : W, phiW I.graph M' w) ≤
      I.deltaVoteGamma (projectMatching M') N by
    linarith
  rw [I.deltaVoteGamma_eq_sum_add,
      I.graph.sum_u_eq_sum_matching_add_unmatched hN (phiU I.graph M'),
      I.graph.sum_w_eq_sum_matching_add_unmatched hN (phiW I.graph M'),
      I.graph.sum_u_eq_sum_matching_add_unmatched hN (I.voteGammaU (projectMatching M') N),
      I.graph.sum_w_eq_sum_matching_add_unmatched hN (I.voteGammaW (projectMatching M') N)]
  have hEdges : ∑ e ∈ N, (phiU I.graph M' (I.graph.uEnd e) + phiW I.graph M' (I.graph.wEnd e)) ≤
      ∑ e ∈ N, (I.voteGammaU (projectMatching M') N (I.graph.uEnd e) +
        I.voteGammaW (projectMatching M') N (I.graph.wEnd e)) := by
    apply Finset.sum_le_sum; intro e heN
    cases hdu : (dupGraph I.graph).partnerU M' (I.graph.uEnd e) with
    | none =>
      obtain ⟨⟨dw, hdw, hYZ⟩, _, hsum⟩ := claim_key_2_u_unmatched hStab hN heN hdu
      unfold phiU phiW; rw [hdu, hdw]
      have hnotABC : dw.copy.isABC = false := by
        cases hc : dw.copy <;> simp [hc] at hYZ ⊢
      simp only [hnotABC, Bool.false_eq_true, ↓reduceIte]; omega
    | some du =>
      cases hdw : (dupGraph I.graph).partnerW M' (I.graph.wEnd e) with
      | none =>
        obtain ⟨⟨du', hdu', hAB⟩, _, hsum⟩ := claim_key_2_w_unmatched hStab hN heN hdw
        have hEq : du = du' := Option.some.inj (hdu.symm.trans hdu')
        subst hEq
        unfold phiU phiW; rw [hdu, hdw]
        have hisABC : du.copy.isABC = true := by
          cases hc : du.copy <;> simp [hc] at hAB ⊢
        simp only [hisABC, ↓reduceIte]; omega
      | some dw =>
        unfold phiU phiW; rw [hdu, hdw]
        dsimp only
        cases hcu : du.copy.isABC <;> cases hcw : dw.copy.isABC
        · have huXYZ : du.copy.isXYZ = true := by
            cases hc : du.copy <;> simp [hc] at hcu ⊢
          have hwXYZ : dw.copy.isXYZ = true := by
            cases hc : dw.copy <;> simp [hc] at hcw ⊢
          have := claim_key_6 hStab hN heN hdu hdw huXYZ hwXYZ
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · have huXYZ : du.copy.isXYZ = true := by
            cases hc : du.copy <;> simp [hc] at hcu ⊢
          have := claim_key_5 hStab hN heN hdu hdw huXYZ hcw
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · have := claim_key_4 (I := I) (projectMatching M') N e
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · have := claim_key_3 hStab hN heN hdu hdw hcu hcw
          simp only [↓reduceIte]; omega
  have hUnmU : ∑ u ∈ I.graph.unmatchedU N, phiU I.graph M' u ≤
      ∑ u ∈ I.graph.unmatchedU N, I.voteGammaU (projectMatching M') N u := by
    apply Finset.sum_le_sum; intro u hu
    have hnu := I.graph.mem_unmatchedU_iff.1 hu
    unfold phiU
    cases hdu : (dupGraph I.graph).partnerU M' u with
    | none =>
      have hmu : I.graph.partnerU (projectMatching M') u = none := by
        rw [partnerU_projectMatching hStab.isMatching, hdu]; rfl
      rw [I.voteGammaU_of_none_none hmu hnu]
    | some du =>
      have hmu : I.graph.partnerU (projectMatching M') u = some du.edge := by
        rw [partnerU_projectMatching hStab.isMatching, hdu]; rfl
      rw [I.voteGammaU_of_some_none hmu hnu]
      dsimp only; split_ifs <;> omega
  have hUnmW : ∑ w ∈ I.graph.unmatchedW N, phiW I.graph M' w ≤
      ∑ w ∈ I.graph.unmatchedW N, I.voteGammaW (projectMatching M') N w := by
    apply Finset.sum_le_sum; intro w hw
    have hnw := I.graph.mem_unmatchedW_iff.1 hw
    unfold phiW
    cases hdw : (dupGraph I.graph).partnerW M' w with
    | none =>
      have hmw : I.graph.partnerW (projectMatching M') w = none := by
        rw [partnerW_projectMatching hStab.isMatching, hdw]; rfl
      rw [I.voteGammaW_of_none_none hmw hnw]
    | some dw =>
      have hmw : I.graph.partnerW (projectMatching M') w = some dw.edge := by
        rw [partnerW_projectMatching hStab.isMatching, hdw]; rfl
      rw [I.voteGammaW_of_some_none hmw hnw]
      dsimp only; split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hEdges
  linarith

/-! ### Local structural lemmas for Claims 5, 6, 7 -/

private def hasUnmWNbr (G : BipartiteGraph U W E) (M N : Finset E) (f : E) : Prop :=
  ∃ e₁ ∈ N, G.uEnd e₁ = G.uEnd f ∧ G.partnerW M (G.wEnd e₁) = none

private def hasUnmUNbr (G : BipartiteGraph U W E) (M N : Finset E) (f : E) : Prop :=
  ∃ e₃ ∈ N, G.wEnd e₃ = G.wEnd f ∧ G.partnerU M (G.uEnd e₃) = none

private theorem copy_isAB_of_hasUnmWNbr
    (hStab : (dupStrictPref I tieU tieW htieU htieW).IsStrictStable M')
    {N : Finset E} (hN : I.graph.IsMatching N)
    {d : DupEdge E} (hdM' : d ∈ M')
    (h : hasUnmWNbr I.graph (projectMatching M') N d.edge) :
    d.copy.isAB = true := by
  obtain ⟨e₁, he₁N, huEq, hwNone⟩ := h
  have hwNone' : (dupGraph I.graph).partnerW M' (I.graph.wEnd e₁) = none := by
    cases h1 : (dupGraph I.graph).partnerW M' (I.graph.wEnd e₁) with
    | none => rfl
    | some d' =>
      rw [partnerW_projectMatching hStab.isMatching, h1] at hwNone; cases hwNone
  obtain ⟨⟨du, hdu, hAB⟩, _, _⟩ := claim_key_2_w_unmatched hStab hN he₁N hwNone'
  have hd_eq : du = d := by
    have h2 : (dupGraph I.graph).partnerU M' (I.graph.uEnd e₁) = some d := by
      rw [huEq]; exact (dupGraph I.graph).partnerU_of_mem hStab.isMatching hdM'
    exact Option.some.inj (hdu.symm.trans h2)
  rwa [← hd_eq]

private theorem copy_isYZ_of_hasUnmUNbr
    (hStab : (dupStrictPref I tieU tieW htieU htieW).IsStrictStable M')
    {N : Finset E} (hN : I.graph.IsMatching N)
    {d : DupEdge E} (hdM' : d ∈ M')
    (h : hasUnmUNbr I.graph (projectMatching M') N d.edge) :
    d.copy.isYZ = true := by
  obtain ⟨e₃, he₃N, hwEq, huNone⟩ := h
  have huNone' : (dupGraph I.graph).partnerU M' (I.graph.uEnd e₃) = none := by
    cases h1 : (dupGraph I.graph).partnerU M' (I.graph.uEnd e₃) with
    | none => rfl
    | some d' =>
      rw [partnerU_projectMatching hStab.isMatching, h1] at huNone; cases huNone
  obtain ⟨⟨dw, hdw, hYZ⟩, _, _⟩ := claim_key_2_u_unmatched hStab hN he₃N huNone'
  have hd_eq : dw = d := by
    have h2 : (dupGraph I.graph).partnerW M' (I.graph.wEnd e₃) = some d := by
      rw [hwEq]; exact (dupGraph I.graph).partnerW_of_mem hStab.isMatching hdM'
    exact Option.some.inj (hdw.symm.trans h2)
  rwa [← hd_eq]

private theorem not_both_unmNbr
    (hStab : (dupStrictPref I tieU tieW htieU htieW).IsStrictStable M')
    {N : Finset E} (hN : I.graph.IsMatching N)
    {f : E} (hfM : f ∈ projectMatching M') :
    ¬ (hasUnmWNbr I.graph (projectMatching M') N f ∧
       hasUnmUNbr I.graph (projectMatching M') N f) := by
  rintro ⟨h1, h2⟩
  obtain ⟨cp, hcpM'⟩ := mem_projectMatching_iff.1 hfM
  have hAB := copy_isAB_of_hasUnmWNbr hStab hN hcpM' h1
  have hYZ := copy_isYZ_of_hasUnmUNbr hStab hN hcpM' h2
  cases cp <;> simp at hAB hYZ

/-! ### Claim 5: $3 |M| \ge 2 |N|$ (`main.tex:399-406`) -/

private lemma sum_charge_row_eq [DecidableEq E]
    (hStab : (dupStrictPref I tieU tieW htieU htieW).IsStrictStable M')
    {N : Finset E} (hN : I.graph.IsMatching N) {e : E} (heN : e ∈ N)
    (c : ℕ) (wU wW : E → ℕ)
    (hUnone : I.graph.partnerU (projectMatching M') (I.graph.uEnd e) = none →
      ∀ fw, I.graph.partnerW (projectMatching M') (I.graph.wEnd e) = some fw → wW fw = c)
    (hWnone : ∀ fu, I.graph.partnerU (projectMatching M') (I.graph.uEnd e) = some fu →
      I.graph.partnerW (projectMatching M') (I.graph.wEnd e) = none → wU fu = c)
    (hBoth : ∀ fu fw, I.graph.partnerU (projectMatching M') (I.graph.uEnd e) = some fu →
      I.graph.partnerW (projectMatching M') (I.graph.wEnd e) = some fw → wU fu + wW fw = c) :
    ∑ f ∈ projectMatching M', (if e = f then c
      else (if I.graph.partnerU (projectMatching M') (I.graph.uEnd e) = some f then wU f else 0) +
           (if I.graph.partnerW (projectMatching M') (I.graph.wEnd e) = some f then wW f else 0)) =
      c := by
  let M := projectMatching M'
  have hM := isMatching_projectMatching hStab.isMatching
  by_cases heM : e ∈ M
  · rw [Finset.sum_eq_single e]
    · simp
    · intro f _ hfe
      rw [I.graph.partnerU_of_mem hM heM, I.graph.partnerW_of_mem hM heM]
      simp [hfe.symm]
    · intro h; exact absurd heM h
  · cases hpu : I.graph.partnerU M (I.graph.uEnd e) with
    | none =>
      have huNone' : (dupGraph I.graph).partnerU M' (I.graph.uEnd e) = none := by
        cases h1 : (dupGraph I.graph).partnerU M' (I.graph.uEnd e) with
        | none => rfl
        | some d => rw [partnerU_projectMatching hStab.isMatching, h1] at hpu; cases hpu
      obtain ⟨⟨dw, hdw, _⟩, _, _⟩ := claim_key_2_u_unmatched hStab hN heN huNone'
      have hpw : I.graph.partnerW M (I.graph.wEnd e) = some dw.edge := by
        rw [partnerW_projectMatching hStab.isMatching, hdw]; rfl
      have hdwM : dw.edge ∈ M := ((I.graph.partnerW_eq_some_iff hM).1 hpw).1
      rw [Finset.sum_eq_single dw.edge]
      · have hne : e ≠ dw.edge := fun h => heM (h ▸ hdwM)
        simpa [M, hne, hpu, hpw] using hUnone hpu dw.edge hpw
      · intro f hfM hne'
        have hne : e ≠ f := fun h => heM (h ▸ hfM)
        simp [M, hne, hpw, Ne.symm hne']
      · intro h; exact absurd hdwM h
    | some fu =>
      have hfuM : fu ∈ M := ((I.graph.partnerU_eq_some_iff hM).1 hpu).1
      cases hpw : I.graph.partnerW M (I.graph.wEnd e) with
      | none =>
        rw [Finset.sum_eq_single fu]
        · have hne : e ≠ fu := fun h => heM (h ▸ hfuM)
          simpa [M, hne, hpu, hpw] using hWnone fu hpu hpw
        · intro f hfM hne'
          have hne : e ≠ f := fun h => heM (h ▸ hfM)
          simp [hne, Ne.symm hne']
        · intro h; exact absurd hfuM h
      | some fw =>
        have hfwM : fw ∈ M := ((I.graph.partnerW_eq_some_iff hM).1 hpw).1
        by_cases hEq : fu = fw
        · subst hEq
          rw [Finset.sum_eq_single fu]
          · have hne : e ≠ fu := fun h => heM (h ▸ hfuM)
            simpa [M, hne, hpu, hpw] using hBoth fu fu hpu hpw
          · intro f hfM hne'
            have hne : e ≠ f := fun h => heM (h ▸ hfM)
            simp [hne, Ne.symm hne']
          · intro h; exact absurd hfuM h
        · rw [Finset.sum_eq_add fu fw hEq]
          · have hne1 : e ≠ fu := fun h => heM (h ▸ hfuM)
            have hne2 : e ≠ fw := fun h => heM (h ▸ hfwM)
            simpa [M, hne1, hne2, hpu, hpw, hEq, Ne.symm hEq] using hBoth fu fw hpu hpw
          · rintro f hfM ⟨hne1, hne2⟩
            have hne : e ≠ f := fun h => heM (h ▸ hfM)
            simp [hne, Ne.symm hne1, Ne.symm hne2]
          · intro h; exact absurd hfuM h
          · intro h; exact absurd hfwM h

private lemma sum_charge_col_le_of_mem {U W E : Type*} [DecidableEq E]
    {G : BipartiteGraph U W E} {M N : Finset E} (hM : G.IsMatching M)
    (hN : G.IsMatching N) {f : E} (hfN : f ∈ N) (c cap : ℕ) (hle : c ≤ cap)
    (wU wW : E → ℕ) :
    ∑ e ∈ N, (if e = f then c
      else (if G.partnerU M (G.uEnd e) = some f then wU e else 0) +
           (if G.partnerW M (G.wEnd e) = some f then wW e else 0)) ≤ cap := by
  rw [Finset.sum_eq_single f]
  · simpa using hle
  · intro e heN hef
    have hpu : G.partnerU M (G.uEnd e) ≠ some f := fun h =>
      hef (hN.uEnd_inj e heN f hfN ((G.partnerU_eq_some_iff hM).1 h).2.symm)
    have hpw : G.partnerW M (G.wEnd e) ≠ some f := fun h =>
      hef (hN.wEnd_inj e heN f hfN ((G.partnerW_eq_some_iff hM).1 h).2.symm)
    simp [hef, hpu, hpw]
  · intro h; exact absurd hfN h

private lemma sum_charge_col_notMem_eq {E : Type*} [DecidableEq E]
    {N : Finset E} {f : E} (hfN : f ∉ N) (c : ℕ) (a b : E → ℕ) :
    ∑ e ∈ N, (if e = f then c else a e + b e) = (∑ e ∈ N, a e) + (∑ e ∈ N, b e) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e heN => ?_
  have hef : e ≠ f := fun h => hfN (h ▸ heN)
  simp [hef]

private lemma sum_partnerU_eq_le {U W E : Type*} [DecidableEq E]
    {G : BipartiteGraph U W E} {M N : Finset E} (hM : G.IsMatching M) (hN : G.IsMatching N)
    {f : E} (hfM : f ∈ M) (w : E → ℕ) (B : ℕ)
    (h : ∀ e₁ ∈ N, G.uEnd e₁ = G.uEnd f → G.partnerU M (G.uEnd e₁) = some f → w e₁ ≤ B) :
    ∑ e ∈ N, (if G.partnerU M (G.uEnd e) = some f then w e else 0) ≤ B := by
  cases hnu : G.partnerU N (G.uEnd f) with
  | none =>
    have h0 : ∑ e ∈ N, (if G.partnerU M (G.uEnd e) = some f then w e else 0) = 0 := by
      apply Finset.sum_eq_zero; intro e heN
      have hne : G.partnerU M (G.uEnd e) ≠ some f := fun hEq =>
        (G.partnerU_eq_none_iff.1 hnu)
          (BipartiteGraph.matchedU_iff.2 ⟨e, heN, ((G.partnerU_eq_some_iff hM).1 hEq).2.symm⟩)
      simp [hne]
    rw [h0]; exact Nat.zero_le _
  | some e₁ =>
    have ⟨he₁N, he₁u⟩ := (G.partnerU_eq_some_iff hN).1 hnu
    rw [Finset.sum_eq_single e₁]
    · have hpu₁ : G.partnerU M (G.uEnd e₁) = some f :=
        (G.partnerU_eq_some_iff hM).2 ⟨hfM, he₁u.symm⟩
      simp only [hpu₁, ↓reduceIte]
      exact h e₁ he₁N he₁u hpu₁
    · intro e heN hee₁
      have hne : G.partnerU M (G.uEnd e) ≠ some f := fun hEq =>
        hee₁ (hN.uEnd_inj e heN e₁ he₁N
          (((G.partnerU_eq_some_iff hM).1 hEq).2.symm.trans he₁u.symm))
      simp [hne]
    · intro hAbs; exact absurd he₁N hAbs

private lemma sum_partnerW_eq_le {U W E : Type*} [DecidableEq E]
    {G : BipartiteGraph U W E} {M N : Finset E} (hM : G.IsMatching M) (hN : G.IsMatching N)
    {f : E} (hfM : f ∈ M) (w : E → ℕ) (B : ℕ)
    (h : ∀ e₃ ∈ N, G.wEnd e₃ = G.wEnd f → G.partnerW M (G.wEnd e₃) = some f → w e₃ ≤ B) :
    ∑ e ∈ N, (if G.partnerW M (G.wEnd e) = some f then w e else 0) ≤ B := by
  cases hnw : G.partnerW N (G.wEnd f) with
  | none =>
    have h0 : ∑ e ∈ N, (if G.partnerW M (G.wEnd e) = some f then w e else 0) = 0 := by
      apply Finset.sum_eq_zero; intro e heN
      have hne : G.partnerW M (G.wEnd e) ≠ some f := fun hEq =>
        (G.partnerW_eq_none_iff.1 hnw)
          (BipartiteGraph.matchedW_iff.2 ⟨e, heN, ((G.partnerW_eq_some_iff hM).1 hEq).2.symm⟩)
      simp [hne]
    rw [h0]; exact Nat.zero_le _
  | some e₃ =>
    have ⟨he₃N, he₃w⟩ := (G.partnerW_eq_some_iff hN).1 hnw
    rw [Finset.sum_eq_single e₃]
    · have hpw₃ : G.partnerW M (G.wEnd e₃) = some f :=
        (G.partnerW_eq_some_iff hM).2 ⟨hfM, he₃w.symm⟩
      simp only [hpw₃, ↓reduceIte]
      exact h e₃ he₃N he₃w hpw₃
    · intro e heN hee₃
      have hne : G.partnerW M (G.wEnd e) ≠ some f := fun hEq =>
        hee₃ (hN.wEnd_inj e heN e₃ he₃N
          (((G.partnerW_eq_some_iff hM).1 hEq).2.symm.trans he₃w.symm))
      simp [hne]
    · intro hAbs; exact absurd he₃N hAbs

/-- **Claim 5** (`main.tex:399-401`): For any matching $N$ in $G$, $2|N| \le 3|M|$. -/
theorem approx_two_thirds
    (hStab : (dupStrictPref I tieU tieW htieU htieW).IsStrictStable M')
    {N : Finset E} (hN : I.graph.IsMatching N) :
    2 * N.card ≤ 3 * (projectMatching M').card := by
  classical
  let M := projectMatching M'
  have hM := isMatching_projectMatching hStab.isMatching
  let charge : E → E → ℕ := fun e f =>
    if e = f then 2
    else
      (if I.graph.partnerU M (I.graph.uEnd e) = some f then
        if I.graph.partnerW M (I.graph.wEnd e) = none then 2 else 1
      else 0) +
      (if I.graph.partnerW M (I.graph.wEnd e) = some f then
        if I.graph.partnerU M (I.graph.uEnd e) = none then 2 else 1
      else 0)
  have hRow : ∀ e ∈ N, ∑ f ∈ M, charge e f = 2 := fun e heN =>
    sum_charge_row_eq hStab hN heN 2 _ _
      (fun hpu _ _ => by simp [M, hpu])
      (fun _ _ hpw => by simp [M, hpw])
      (fun _ _ hpu hpw => by simp [M, hpu, hpw])
  have hCol : ∀ f ∈ M, ∑ e ∈ N, charge e f ≤ 3 := by
    intro f hfM
    by_cases hfN : f ∈ N
    · dsimp only [charge]; exact sum_charge_col_le_of_mem hM hN hfN 2 3 (by omega) _ _
    · rw [sum_charge_col_notMem_eq hfN 2]
      have hU_bound : ∑ e ∈ N, (if I.graph.partnerU M (I.graph.uEnd e) = some f then
          if I.graph.partnerW M (I.graph.wEnd e) = none then 2 else 1 else 0) ≤
          if hasUnmWNbr I.graph M N f then 2 else 1 := by
        refine sum_partnerU_eq_le hM hN hfM _ _ fun e₁ he₁N he₁u _ => ?_
        by_cases hw : I.graph.partnerW M (I.graph.wEnd e₁) = none
        · have hh : hasUnmWNbr I.graph M N f := ⟨e₁, he₁N, he₁u, hw⟩
          simp [hw, hh]
        · split_ifs <;> omega
      have hW_bound : ∑ e ∈ N, (if I.graph.partnerW M (I.graph.wEnd e) = some f then
          if I.graph.partnerU M (I.graph.uEnd e) = none then 2 else 1 else 0) ≤
          if hasUnmUNbr I.graph M N f then 2 else 1 := by
        refine sum_partnerW_eq_le hM hN hfM _ _ fun e₃ he₃N he₃w _ => ?_
        by_cases hu : I.graph.partnerU M (I.graph.uEnd e₃) = none
        · have hh : hasUnmUNbr I.graph M N f := ⟨e₃, he₃N, he₃w, hu⟩
          simp [hu, hh]
        · split_ifs <;> omega
      have hNotBoth := not_both_unmNbr hStab hN hfM
      split_ifs at hU_bound hW_bound with h1 h2 h2
      · exact absurd ⟨h1, h2⟩ hNotBoth
      · omega
      · omega
      · omega
  calc 2 * N.card
      = ∑ _e ∈ N, 2 := by simp [mul_comm]
    _ = ∑ e ∈ N, ∑ f ∈ M, charge e f := Finset.sum_congr rfl (fun e he => (hRow e he).symm)
    _ = ∑ f ∈ M, ∑ e ∈ N, charge e f := Finset.sum_comm
    _ ≤ ∑ _f ∈ M, 3 := Finset.sum_le_sum hCol
    _ = 3 * M.card := by simp [mul_comm]

/-! ### Claim 6: $4 |M| \ge 3 |N|$ for any $\gamma$-popular matching $N$ (`main.tex:408-423`) -/

private theorem not_length5_path_of_isGammaPopular [Fintype U] [Fintype W]
    (hStab : (dupStrictPref I tieU tieW htieU htieW).IsStrictStable M')
    {N : Finset E} (hNpop : I.IsGammaPopular N)
    {e₂ f₁ f₂ : E} (he₂N : e₂ ∈ N) (he₂NotM : e₂ ∉ projectMatching M')
    (hpu : I.graph.partnerU (projectMatching M') (I.graph.uEnd e₂) = some f₂)
    (hpw : I.graph.partnerW (projectMatching M') (I.graph.wEnd e₂) = some f₁)
    (h1 : hasUnmWNbr I.graph (projectMatching M') N f₁)
    (h2 : hasUnmUNbr I.graph (projectMatching M') N f₂) : False := by
  classical
  let M := projectMatching M'
  have hM := isMatching_projectMatching hStab.isMatching
  have hN := hNpop.isMatching
  have hf₁M : f₁ ∈ M := ((I.graph.partnerW_eq_some_iff hM).1 hpw).1
  have hf₂M : f₂ ∈ M := ((I.graph.partnerU_eq_some_iff hM).1 hpu).1
  have hw₂Eq : I.graph.wEnd f₁ = I.graph.wEnd e₂ := ((I.graph.partnerW_eq_some_iff hM).1 hpw).2
  have hu₂Eq : I.graph.uEnd f₂ = I.graph.uEnd e₂ := ((I.graph.partnerU_eq_some_iff hM).1 hpu).2
  obtain ⟨c₁, hc₁M'⟩ := mem_projectMatching_iff.1 hf₁M
  obtain ⟨c₂, hc₂M'⟩ := mem_projectMatching_iff.1 hf₂M
  have hc₁AB : c₁.isAB = true := copy_isAB_of_hasUnmWNbr hStab hN hc₁M' h1
  have hc₂YZ : c₂.isYZ = true := copy_isYZ_of_hasUnmUNbr hStab hN hc₂M' h2
  obtain ⟨e₁, he₁N, hu₁Eq, hw₁None⟩ := h1
  obtain ⟨e₃, he₃N, hw₃Eq, hu₃None⟩ := h2
  have hdu₂ : (dupGraph I.graph).partnerU M' (I.graph.uEnd e₂) = some ⟨c₂, f₂⟩ := by
    rw [← hu₂Eq]; exact (dupGraph I.graph).partnerU_of_mem hStab.isMatching hc₂M'
  have hdw₂ : (dupGraph I.graph).partnerW M' (I.graph.wEnd e₂) = some ⟨c₁, f₁⟩ := by
    rw [← hw₂Eq]; exact (dupGraph I.graph).partnerW_of_mem hStab.isMatching hc₁M'
  have hc₁_eq_b : c₁ = .b := by
    cases hc₁ : c₁ <;> simp [hc₁] at hc₁AB
    · exfalso
      have huLT : dupUKey I tieU ⟨c₂, f₂⟩ < dupUKey I tieU ⟨.b, e₂⟩ := by
        apply dupUKey_lt_of_tier_lt
        cases hc₂ : c₂ <;> simp [hc₂] at hc₂YZ <;> simp
      have hwLT : dupWKey I tieW ⟨.a, f₁⟩ < dupWKey I tieW ⟨.b, e₂⟩ :=
        dupWKey_lt_of_tier_lt I tieW (by simp)
      exact not_strictBlocking_copy hStab .b e₂ (copy_notMem_of_notMem_project he₂NotM .b)
        (by rw [hdu₂]; exact huLT) (by rw [hdw₂, hc₁]; exact hwLT)
    · rfl
  have hc₂_eq_y : c₂ = .y := by
    cases hc₂ : c₂ <;> simp [hc₂] at hc₂YZ
    · rfl
    · exfalso
      have huLT : dupUKey I tieU ⟨.z, f₂⟩ < dupUKey I tieU ⟨.y, e₂⟩ :=
        dupUKey_lt_of_tier_lt I tieU (by simp)
      have hwLT : dupWKey I tieW ⟨c₁, f₁⟩ < dupWKey I tieW ⟨.y, e₂⟩ := by
        apply dupWKey_lt_of_tier_lt; rw [hc₁_eq_b]; simp
      exact not_strictBlocking_copy hStab .y e₂ (copy_notMem_of_notMem_project he₂NotM .y)
        (by rw [hdu₂, hc₂]; exact huLT) (by rw [hdw₂]; exact hwLT)
  subst hc₁_eq_b; subst hc₂_eq_y
  have hw₁None' : (dupGraph I.graph).partnerW M' (I.graph.wEnd e₁) = none := by
    cases h : (dupGraph I.graph).partnerW M' (I.graph.wEnd e₁) with
    | none => rfl
    | some d => rw [partnerW_projectMatching hStab.isMatching, h] at hw₁None; cases hw₁None
  have hu₃None' : (dupGraph I.graph).partnerU M' (I.graph.uEnd e₃) = none := by
    cases h : (dupGraph I.graph).partnerU M' (I.graph.uEnd e₃) with
    | none => rfl
    | some d => rw [partnerU_projectMatching hStab.isMatching, h] at hu₃None; cases hu₃None
  have he₁NotM : e₁ ∉ M := by
    intro h; have := I.graph.partnerW_of_mem hM h; rw [hw₁None] at this; cases this
  have he₃NotM : e₃ ∉ M := by
    intro h; have := I.graph.partnerU_of_mem hM h; rw [hu₃None] at this; cases this
  have himp_u₁ : I.valU e₁ + I.gammaU f₁ ≤ I.valU f₁ := by
    rw [← dupUKey_a_lt_b_iff I tieU e₁ f₁]
    by_contra hge
    have hlt : dupUKey I tieU ⟨.b, f₁⟩ < dupUKey I tieU ⟨.a, e₁⟩ := by
      refine lt_of_le_of_ne (le_of_not_gt hge) fun heq => ?_
      cases (dupStrictPref I tieU tieW htieU htieW).uKey_inj ⟨.b, f₁⟩ ⟨.a, e₁⟩ hu₁Eq.symm heq
    have hdu₁ : (dupGraph I.graph).partnerU M' (I.graph.uEnd e₁) = some ⟨.b, f₁⟩ := by
      rw [hu₁Eq]; exact (dupGraph I.graph).partnerU_of_mem hStab.isMatching hc₁M'
    exact not_strictBlocking_copy hStab .a e₁ (copy_notMem_of_notMem_project he₁NotM .a)
      (by rw [hdu₁]; exact hlt) (by rw [hw₁None']; trivial)
  have himp_w₃ : I.valW e₃ + I.gammaW f₂ ≤ I.valW f₂ := by
    rw [← dupWKey_z_lt_y_iff I tieW e₃ f₂]
    by_contra hge
    have hlt : dupWKey I tieW ⟨.y, f₂⟩ < dupWKey I tieW ⟨.z, e₃⟩ := by
      refine lt_of_le_of_ne (le_of_not_gt hge) fun heq => ?_
      cases (dupStrictPref I tieU tieW htieU htieW).wKey_inj ⟨.y, f₂⟩ ⟨.z, e₃⟩ hw₃Eq.symm heq
    have hdw₃ : (dupGraph I.graph).partnerW M' (I.graph.wEnd e₃) = some ⟨.y, f₂⟩ := by
      rw [hw₃Eq]; exact (dupGraph I.graph).partnerW_of_mem hStab.isMatching hc₂M'
    exact not_strictBlocking_copy hStab .z e₃ (copy_notMem_of_notMem_project he₃NotM .z)
      (by rw [hu₃None']; trivial) (by rw [hdw₃]; exact hlt)
  have himp_u₂ : I.valU e₂ + I.gammaU f₂ ≤ I.valU f₂ := by
    rw [← dupUKey_x_lt_y_iff I tieU e₂ f₂]
    by_contra hge
    have hlt : dupUKey I tieU ⟨.y, f₂⟩ < dupUKey I tieU ⟨.x, e₂⟩ := by
      refine lt_of_le_of_ne (le_of_not_gt hge) fun heq => ?_
      cases (dupStrictPref I tieU tieW htieU htieW).uKey_inj ⟨.y, f₂⟩ ⟨.x, e₂⟩ hu₂Eq heq
    have hwLT : dupWKey I tieW ⟨.b, f₁⟩ < dupWKey I tieW ⟨.x, e₂⟩ :=
      dupWKey_lt_of_tier_lt I tieW (by simp)
    exact not_strictBlocking_copy hStab .x e₂ (copy_notMem_of_notMem_project he₂NotM .x)
      (by rw [hdu₂]; exact hlt) (by rw [hdw₂]; exact hwLT)
  have himp_w₂ : I.valW e₂ + I.gammaW f₁ ≤ I.valW f₁ := by
    rw [← dupWKey_c_lt_b_iff I tieW e₂ f₁]
    by_contra hge
    have hlt : dupWKey I tieW ⟨.b, f₁⟩ < dupWKey I tieW ⟨.c, e₂⟩ := by
      refine lt_of_le_of_ne (le_of_not_gt hge) fun heq => ?_
      cases (dupStrictPref I tieU tieW htieU htieW).wKey_inj ⟨.b, f₁⟩ ⟨.c, e₂⟩ hw₂Eq heq
    have huLT : dupUKey I tieU ⟨.y, f₂⟩ < dupUKey I tieU ⟨.c, e₂⟩ :=
      dupUKey_lt_of_tier_lt I tieU (by simp)
    exact not_strictBlocking_copy hStab .c e₂ (copy_notMem_of_notMem_project he₂NotM .c)
      (by rw [hdu₂]; exact huLT) (by rw [hdw₂]; exact hlt)
  have hf₁_ne_f₂ : f₁ ≠ f₂ := fun hEq => by
    cases dupEdge_injOn_matching hStab.isMatching hc₁M' hc₂M' hEq
  have hu₁_ne_u₂ : I.graph.uEnd f₁ ≠ I.graph.uEnd f₂ :=
    fun h => hf₁_ne_f₂ (hM.uEnd_inj f₁ hf₁M f₂ hf₂M h)
  have hw₂_ne_w₃ : I.graph.wEnd f₁ ≠ I.graph.wEnd f₂ :=
    fun h => hf₁_ne_f₂ (hM.wEnd_inj f₁ hf₁M f₂ hf₂M h)
  have hu₁_ne_u₃ : I.graph.uEnd f₁ ≠ I.graph.uEnd e₃ := fun h => by
    have := I.graph.partnerU_of_mem hM hf₁M; rw [h, hu₃None] at this; cases this
  have hu₂_ne_u₃ : I.graph.uEnd f₂ ≠ I.graph.uEnd e₃ := fun h => by
    have := I.graph.partnerU_of_mem hM hf₂M; rw [h, hu₃None] at this; cases this
  have hw₁_ne_w₂ : I.graph.wEnd e₁ ≠ I.graph.wEnd f₁ := fun h => by
    have := I.graph.partnerW_of_mem hM hf₁M; rw [← h, hw₁None] at this; cases this
  have hw₁_ne_w₃ : I.graph.wEnd e₁ ≠ I.graph.wEnd f₂ := fun h => by
    have := I.graph.partnerW_of_mem hM hf₂M; rw [← h, hw₁None] at this; cases this
  let Nhat : Finset E := insert f₁ (insert f₂ (((N.erase e₁).erase e₂).erase e₃))
  have hNotU_rest : ∀ e ∈ ((N.erase e₁).erase e₂).erase e₃,
      I.graph.uEnd e ≠ I.graph.uEnd f₁ ∧ I.graph.uEnd e ≠ I.graph.uEnd f₂ := by
    intro e he
    have he3 := mem_erase.mp he; have he2 := mem_erase.mp he3.2; have he1 := mem_erase.mp he2.2
    exact ⟨fun hu => he1.1 (hN.uEnd_inj e he1.2 e₁ he₁N (hu.trans hu₁Eq.symm)),
           fun hu => he2.1 (hN.uEnd_inj e he1.2 e₂ he₂N (hu.trans hu₂Eq))⟩
  have hNotW_rest : ∀ e ∈ ((N.erase e₁).erase e₂).erase e₃,
      I.graph.wEnd e ≠ I.graph.wEnd f₁ ∧ I.graph.wEnd e ≠ I.graph.wEnd f₂ := by
    intro e he
    have he3 := mem_erase.mp he; have he2 := mem_erase.mp he3.2; have he1 := mem_erase.mp he2.2
    exact ⟨fun hw => he2.1 (hN.wEnd_inj e he1.2 e₂ he₂N (hw.trans hw₂Eq)),
           fun hw => he3.1 (hN.wEnd_inj e he1.2 e₃ he₃N (hw.trans hw₃Eq.symm))⟩
  have hNhat : I.graph.IsMatching Nhat := by
    have hsub : ((N.erase e₁).erase e₂).erase e₃ ⊆ N :=
      Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _) (erase_subset _ _))
    constructor
    · intro a ha b hb hu
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · rfl
      · rcases mem_insert.mp hb' with rfl | hb''
        · exact absurd hu hu₁_ne_u₂
        · exact absurd hu.symm (hNotU_rest b hb'').1
      · rcases mem_insert.mp ha' with rfl | ha''
        · exact absurd hu.symm hu₁_ne_u₂
        · exact absurd hu (hNotU_rest a ha'').1
      · rcases mem_insert.mp ha' with rfl | ha'' <;> rcases mem_insert.mp hb' with rfl | hb''
        · rfl
        · exact absurd hu.symm (hNotU_rest b hb'').2
        · exact absurd hu (hNotU_rest a ha'').2
        · exact hN.uEnd_inj a (hsub ha'') b (hsub hb'') hu
    · intro a ha b hb hw
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · rfl
      · rcases mem_insert.mp hb' with rfl | hb''
        · exact absurd hw hw₂_ne_w₃
        · exact absurd hw.symm (hNotW_rest b hb'').1
      · rcases mem_insert.mp ha' with rfl | ha''
        · exact absurd hw.symm hw₂_ne_w₃
        · exact absurd hw (hNotW_rest a ha'').1
      · rcases mem_insert.mp ha' with rfl | ha'' <;> rcases mem_insert.mp hb' with rfl | hb''
        · rfl
        · exact absurd hw.symm (hNotW_rest b hb'').2
        · exact absurd hw (hNotW_rest a ha'').2
        · exact hN.wEnd_inj a (hsub ha'') b (hsub hb'') hw
  have hf₁_ne_e₁ : f₁ ≠ e₁ := fun h => he₁NotM (h ▸ hf₁M)
  have hf₂_ne_e₂ : f₂ ≠ e₂ := fun h => he₂NotM (h ▸ hf₂M)
  have hf₁_ne_e₂ : f₁ ≠ e₂ := fun h => he₂NotM (h ▸ hf₁M)
  have hf₂_ne_e₃ : f₂ ≠ e₃ := fun h => he₃NotM (h ▸ hf₂M)
  have hpU_N_u₁ : I.graph.partnerU N (I.graph.uEnd f₁) = some e₁ := by
    rw [← hu₁Eq]; exact I.graph.partnerU_of_mem hN he₁N
  have hpU_N_u₂ : I.graph.partnerU N (I.graph.uEnd f₂) = some e₂ := by
    rw [hu₂Eq]; exact I.graph.partnerU_of_mem hN he₂N
  have hpU_N_u₃ : I.graph.partnerU N (I.graph.uEnd e₃) = some e₃ :=
    I.graph.partnerU_of_mem hN he₃N
  have hpU_Nh_u₁ : I.graph.partnerU Nhat (I.graph.uEnd f₁) = some f₁ :=
    I.graph.partnerU_of_mem hNhat (mem_insert_self _ _)
  have hpU_Nh_u₂ : I.graph.partnerU Nhat (I.graph.uEnd f₂) = some f₂ :=
    I.graph.partnerU_of_mem hNhat (mem_insert_of_mem (mem_insert_self _ _))
  have hpU_Nh_u₃ : I.graph.partnerU Nhat (I.graph.uEnd e₃) = none := by
    rw [I.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
    rintro ⟨e, heNh, heu⟩
    rcases mem_insert.mp heNh with rfl | he'
    · exact hu₁_ne_u₃ heu
    · rcases mem_insert.mp he' with rfl | he''
      · exact hu₂_ne_u₃ heu
      · have he3 := mem_erase.mp he''
        have he2 := mem_erase.mp he3.2
        have he1 := mem_erase.mp he2.2
        exact he3.1 (hN.uEnd_inj e he1.2 e₃ he₃N heu)
  have hpW_N_w₁ : I.graph.partnerW N (I.graph.wEnd e₁) = some e₁ :=
    I.graph.partnerW_of_mem hN he₁N
  have hpW_N_w₂ : I.graph.partnerW N (I.graph.wEnd f₁) = some e₂ := by
    rw [hw₂Eq]; exact I.graph.partnerW_of_mem hN he₂N
  have hpW_N_w₃ : I.graph.partnerW N (I.graph.wEnd f₂) = some e₃ := by
    rw [← hw₃Eq]; exact I.graph.partnerW_of_mem hN he₃N
  have hpW_Nh_w₁ : I.graph.partnerW Nhat (I.graph.wEnd e₁) = none := by
    rw [I.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
    rintro ⟨e, heNh, hew⟩
    rcases mem_insert.mp heNh with rfl | he'
    · exact hw₁_ne_w₂ hew.symm
    · rcases mem_insert.mp he' with rfl | he''
      · exact hw₁_ne_w₃ hew.symm
      · have he3 := mem_erase.mp he''
        have he2 := mem_erase.mp he3.2
        have he1 := mem_erase.mp he2.2
        exact he1.1 (hN.wEnd_inj e he1.2 e₁ he₁N hew)
  have hpW_Nh_w₂ : I.graph.partnerW Nhat (I.graph.wEnd f₁) = some f₁ :=
    I.graph.partnerW_of_mem hNhat (mem_insert_self _ _)
  have hpW_Nh_w₃ : I.graph.partnerW Nhat (I.graph.wEnd f₂) = some f₂ :=
    I.graph.partnerW_of_mem hNhat (mem_insert_of_mem (mem_insert_self _ _))
  have hU_other : ∀ u : U, u ≠ I.graph.uEnd f₁ → u ≠ I.graph.uEnd f₂ → u ≠ I.graph.uEnd e₃ →
      I.voteGammaU N Nhat u = 0 := by
    intro u h1' h2' h3'
    apply I.voteGammaU_eq_zero_of_eq
    cases h : I.graph.partnerU N u with
    | none =>
      symm; rw [I.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
      rintro ⟨e, heNh, rfl⟩
      rcases mem_insert.mp heNh with rfl | he'
      · exact h1' rfl
      · rcases mem_insert.mp he' with rfl | he''
        · exact h2' rfl
        · have hsub : ((N.erase e₁).erase e₂).erase e₃ ⊆ N :=
            Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _) (erase_subset _ _))
          exact (I.graph.partnerU_eq_none_iff.1 h)
            (BipartiteGraph.matchedU_iff.2 ⟨e, hsub he'', rfl⟩)
    | some e =>
      have ⟨heN, heu⟩ := (I.graph.partnerU_eq_some_iff hN).1 h
      have hne1 : e ≠ e₁ := fun heq => h1' (heu.symm.trans (by rw [heq, hu₁Eq]))
      have hne2 : e ≠ e₂ := fun heq => h2' (heu.symm.trans (by rw [heq, ← hu₂Eq]))
      have hne3 : e ≠ e₃ := fun heq => h3' (heu.symm.trans (by rw [heq]))
      symm; exact (I.graph.partnerU_eq_some_iff hNhat).2
        ⟨mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hne3,
          mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨hne1, heN⟩⟩⟩)), heu⟩
  have hW_other : ∀ w : W, w ≠ I.graph.wEnd e₁ → w ≠ I.graph.wEnd f₁ → w ≠ I.graph.wEnd f₂ →
      I.voteGammaW N Nhat w = 0 := by
    intro w h1' h2' h3'
    apply I.voteGammaW_eq_zero_of_eq
    cases h : I.graph.partnerW N w with
    | none =>
      symm; rw [I.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
      rintro ⟨e, heNh, rfl⟩
      rcases mem_insert.mp heNh with rfl | he'
      · exact h2' rfl
      · rcases mem_insert.mp he' with rfl | he''
        · exact h3' rfl
        · have hsub : ((N.erase e₁).erase e₂).erase e₃ ⊆ N :=
            Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _) (erase_subset _ _))
          exact (I.graph.partnerW_eq_none_iff.1 h)
            (BipartiteGraph.matchedW_iff.2 ⟨e, hsub he'', rfl⟩)
    | some e =>
      have ⟨heN, hew⟩ := (I.graph.partnerW_eq_some_iff hN).1 h
      have hne1 : e ≠ e₁ := fun heq => h1' (hew.symm.trans (by rw [heq]))
      have hne2 : e ≠ e₂ := fun heq => h2' (hew.symm.trans (by rw [heq, ← hw₂Eq]))
      have hne3 : e ≠ e₃ := fun heq => h3' (hew.symm.trans (by rw [heq, hw₃Eq]))
      symm; exact (I.graph.partnerW_eq_some_iff hNhat).2
        ⟨mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hne3,
          mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨hne1, heN⟩⟩⟩)), hew⟩
  have hsumU : ∑ u : U, I.voteGammaU N Nhat u = -1 := by
    let S : Finset U := {I.graph.uEnd f₁, I.graph.uEnd f₂, I.graph.uEnd e₃}
    rw [← Finset.sum_subset (subset_univ S)]
    · rw [Finset.sum_insert (by simp [hu₁_ne_u₂, hu₁_ne_u₃]),
          Finset.sum_insert (by simp [hu₂_ne_u₃]), Finset.sum_singleton]
      rw [I.voteGammaU_eq_neg_one (by rw [hpU_N_u₁]; simp [Ne.symm hf₁_ne_e₁]) hpU_Nh_u₁
            (by rw [hpU_N_u₁, PrefInstance.valOptU_some]; exact himp_u₁),
          I.voteGammaU_eq_neg_one (by rw [hpU_N_u₂]; simp [Ne.symm hf₂_ne_e₂]) hpU_Nh_u₂
            (by rw [hpU_N_u₂, PrefInstance.valOptU_some]; exact himp_u₂),
          I.voteGammaU_of_some_none hpU_N_u₃ hpU_Nh_u₃]
      omega
    · intro u _ huS
      simp only [S, mem_insert, mem_singleton, not_or] at huS
      exact hU_other u huS.1 huS.2.1 huS.2.2
  have hsumW : ∑ w : W, I.voteGammaW N Nhat w = -1 := by
    let S : Finset W := {I.graph.wEnd e₁, I.graph.wEnd f₁, I.graph.wEnd f₂}
    rw [← Finset.sum_subset (subset_univ S)]
    · rw [Finset.sum_insert (by simp [hw₁_ne_w₂, hw₁_ne_w₃]),
          Finset.sum_insert (by simp [hw₂_ne_w₃]), Finset.sum_singleton]
      rw [I.voteGammaW_of_some_none hpW_N_w₁ hpW_Nh_w₁,
          I.voteGammaW_eq_neg_one (by rw [hpW_N_w₂]; simp [Ne.symm hf₁_ne_e₂]) hpW_Nh_w₂
            (by rw [hpW_N_w₂, PrefInstance.valOptW_some]; exact himp_w₂),
          I.voteGammaW_eq_neg_one (by rw [hpW_N_w₃]; simp [Ne.symm hf₂_ne_e₃]) hpW_Nh_w₃
            (by rw [hpW_N_w₃, PrefInstance.valOptW_some]; exact himp_w₃)]
      omega
    · intro w _ hwS
      simp only [S, mem_insert, mem_singleton, not_or] at hwS
      exact hW_other w hwS.1 hwS.2.1 hwS.2.2
  have hge := hNpop.delta_nonneg Nhat hNhat
  rw [I.deltaVoteGamma_eq_sum_add] at hge
  omega

/-- **Claim 6** (`main.tex:408-410`): For any $\gamma$-popular matching $N$, $3|N| \le 4|M|$. -/
theorem approx_three_fourths [Fintype U] [Fintype W]
    (hStab : (dupStrictPref I tieU tieW htieU htieW).IsStrictStable M')
    {N : Finset E} (hNpop : I.IsGammaPopular N) :
    3 * N.card ≤ 4 * (projectMatching M').card := by
  classical
  let M := projectMatching M'
  have hM := isMatching_projectMatching hStab.isMatching
  have hN := hNpop.isMatching
  let charge : E → E → ℕ := fun e f =>
    if e = f then 3
    else
      (if I.graph.partnerU M (I.graph.uEnd e) = some f then
        match I.graph.partnerW M (I.graph.wEnd e) with
        | none => 3
        | some fw => if hasUnmWNbr I.graph M N fw then 2 else 1
      else 0) +
      (if I.graph.partnerW M (I.graph.wEnd e) = some f then
        match I.graph.partnerU M (I.graph.uEnd e) with
        | none => 3
        | some _ => if hasUnmWNbr I.graph M N f then 1 else 2
      else 0)
  have hRow : ∀ e ∈ N, ∑ f ∈ M, charge e f = 3 := fun e heN =>
    sum_charge_row_eq hStab hN heN 3 _ _
      (fun hpu _ _ => by simp [M, hpu])
      (fun _ _ hpw => by simp [M, hpw])
      (fun _ _ hpu hpw => by simp only [M, hpu, hpw]; split_ifs <;> omega)
  have hCol : ∀ f ∈ M, ∑ e ∈ N, charge e f ≤ 4 := by
    intro f hfM
    by_cases hfN : f ∈ N
    · dsimp only [charge]; exact sum_charge_col_le_of_mem hM hN hfN 3 4 (by omega) _ _
    · rw [sum_charge_col_notMem_eq hfN 3]
      have hU_bound : ∑ e ∈ N, (if I.graph.partnerU M (I.graph.uEnd e) = some f then
          match I.graph.partnerW M (I.graph.wEnd e) with
          | none => 3
          | some fw => if hasUnmWNbr I.graph M N fw then 2 else 1 else 0) ≤
          if hasUnmWNbr I.graph M N f then 3
          else if hasUnmUNbr I.graph M N f then 1 else 2 := by
        refine sum_partnerU_eq_le hM hN hfM _ _ fun e₁ he₁N he₁u hpu₁ => ?_
        cases hpw₁ : I.graph.partnerW M (I.graph.wEnd e₁) with
        | none =>
          have hh : hasUnmWNbr I.graph M N f := ⟨e₁, he₁N, he₁u, hpw₁⟩
          simp [hh]
        | some fw =>
          dsimp only
          by_cases hfw : hasUnmWNbr I.graph M N fw
          · simp only [hfw, ↓reduceIte]
            by_cases hfU : hasUnmWNbr I.graph M N f
            · simp [hfU]
            · by_cases hfW : hasUnmUNbr I.graph M N f
              · exfalso
                have he₁NotM : e₁ ∉ M := fun h => hfN ((hM.uEnd_inj e₁ h f hfM he₁u) ▸ he₁N)
                exact not_length5_path_of_isGammaPopular hStab hNpop he₁N he₁NotM hpu₁ hpw₁
                  hfw hfW
              · simp [hfU, hfW]
          · simp only [hfw, ↓reduceIte]
            split_ifs <;> omega
      have hW_bound : ∑ e ∈ N, (if I.graph.partnerW M (I.graph.wEnd e) = some f then
          match I.graph.partnerU M (I.graph.uEnd e) with
          | none => 3
          | some _ => if hasUnmWNbr I.graph M N f then 1 else 2 else 0) ≤
          if hasUnmUNbr I.graph M N f then 3
          else if hasUnmWNbr I.graph M N f then 1 else 2 := by
        refine sum_partnerW_eq_le hM hN hfM _ _ fun e₃ he₃N he₃w _ => ?_
        cases hpu₃ : I.graph.partnerU M (I.graph.uEnd e₃) with
        | none =>
          have hh : hasUnmUNbr I.graph M N f := ⟨e₃, he₃N, he₃w, hpu₃⟩
          simp [hh]
        | some _ =>
          dsimp only
          split_ifs <;> omega
      have hNotBoth := not_both_unmNbr hStab hN hfM
      by_cases h1 : hasUnmWNbr I.graph M N f <;> by_cases h2 : hasUnmUNbr I.graph M N f
      · exact absurd ⟨h1, h2⟩ hNotBoth
      · simp only [h1, h2, ↓reduceIte] at hU_bound hW_bound ⊢; omega
      · simp only [h1, h2, ↓reduceIte] at hU_bound hW_bound ⊢; omega
      · simp only [h1, h2, ↓reduceIte] at hU_bound hW_bound ⊢; omega
  calc 3 * N.card
      = ∑ _e ∈ N, 3 := by simp [mul_comm]
    _ = ∑ e ∈ N, ∑ f ∈ M, charge e f := Finset.sum_congr rfl (fun e he => (hRow e he).symm)
    _ = ∑ f ∈ M, ∑ e ∈ N, charge e f := Finset.sum_comm
    _ ≤ ∑ _f ∈ M, 4 := Finset.sum_le_sum hCol
    _ = 4 * M.card := by simp [mul_comm]

/-! ### Claim 7: $5 |M| \ge 4 |N|$ for any $\gamma$-min stable matching $N$ (`main.tex:425-437`) -/

private theorem not_abc_to_unmU_of_isGammaMinStable
    (hStab : (dupStrictPref I tieU tieW htieU htieW).IsStrictStable M')
    {N : Finset E} (hNstab : I.IsGammaMinStable N)
    {e : E} (heN : e ∈ N) (heNotM : e ∉ projectMatching M')
    {du dw : DupEdge E}
    (hdu : (dupGraph I.graph).partnerU M' (I.graph.uEnd e) = some du)
    (hdw : (dupGraph I.graph).partnerW M' (I.graph.wEnd e) = some dw)
    (hwABC : dw.copy.isABC = true)
    (huUnm : hasUnmUNbr I.graph (projectMatching M') N du.edge) : False := by
  have hM := isMatching_projectMatching hStab.isMatching
  have hN := hNstab.isMatching
  have hduM' : du ∈ M' := (((dupGraph I.graph).partnerU_eq_some_iff hStab.isMatching).1 hdu).1
  have hduEnd : I.graph.uEnd du.edge = I.graph.uEnd e :=
    (((dupGraph I.graph).partnerU_eq_some_iff hStab.isMatching).1 hdu).2
  have hduYZ : du.copy.isYZ = true := copy_isYZ_of_hasUnmUNbr hStab hN hduM' huUnm
  obtain ⟨e₄, he₄N, hw₄Eq, hu₄None⟩ := huUnm
  have hu₄None' : (dupGraph I.graph).partnerU M' (I.graph.uEnd e₄) = none := by
    cases h : (dupGraph I.graph).partnerU M' (I.graph.uEnd e₄) with
    | none => rfl
    | some d => rw [partnerU_projectMatching hStab.isMatching, h] at hu₄None; cases hu₄None
  have he₄NotM : e₄ ∉ projectMatching M' := by
    intro h; have := I.graph.partnerU_of_mem hM h; rw [hu₄None] at this; cases this
  have hwLT : dupWKey I tieW dw < dupWKey I tieW ⟨.x, e⟩ := by
    apply dupWKey_lt_of_tier_lt
    cases hc : dw.copy <;> simp [hc] at hwABC <;> simp
  have huGE : dupUKey I tieU ⟨.x, e⟩ ≤ dupUKey I tieU du := by
    by_contra hlt
    push Not at hlt
    exact not_strictBlocking_copy hStab .x e (copy_notMem_of_notMem_project heNotM .x)
      (by rw [hdu]; exact hlt) (by rw [hdw]; exact hwLT)
  have huNE : dupUKey I tieU ⟨.x, e⟩ ≠ dupUKey I tieU du := fun heq => by
    have hdeq := (dupStrictPref I tieU tieW htieU htieW).uKey_inj ⟨.x, e⟩ du hduEnd.symm heq
    exact copy_notMem_of_notMem_project heNotM .x (hdeq ▸ hduM')
  have huLT : dupUKey I tieU ⟨.x, e⟩ < dupUKey I tieU du := lt_of_le_of_ne huGE huNE
  have hduY : du.copy = .y := by
    have ht := uTier_le_of_dupUKey_lt I tieU huLT
    cases hc : du.copy <;> simp [hc] at hduYZ <;> simp [hc] at ht ⊢
  have himpU : I.valU e + I.gammaU du.edge ≤ I.valU du.edge := by
    rw [← dupUKey_x_lt_y_iff I tieU e du.edge]
    have : du = ⟨.y, du.edge⟩ := DupEdge.ext hduY rfl
    rwa [← this]
  have himpW : I.valW e₄ + I.gammaW du.edge ≤ I.valW du.edge := by
    rw [← dupWKey_z_lt_y_iff I tieW e₄ du.edge]
    by_contra hge
    have hlt : dupWKey I tieW ⟨.y, du.edge⟩ < dupWKey I tieW ⟨.z, e₄⟩ := by
      refine lt_of_le_of_ne (le_of_not_gt hge) fun heq => ?_
      cases (dupStrictPref I tieU tieW htieU htieW).wKey_inj ⟨.y, du.edge⟩ ⟨.z, e₄⟩ hw₄Eq.symm heq
    have hdw₄ : (dupGraph I.graph).partnerW M' (I.graph.wEnd e₄) = some ⟨.y, du.edge⟩ := by
      rw [hw₄Eq]
      have : du = ⟨.y, du.edge⟩ := DupEdge.ext hduY rfl
      rw [← this]
      exact (dupGraph I.graph).partnerW_of_mem hStab.isMatching hduM'
    exact not_strictBlocking_copy hStab .z e₄ (copy_notMem_of_notMem_project he₄NotM .z)
      (by rw [hu₄None']; trivial) (by rw [hdw₄]; exact hlt)
  have hduNotN : du.edge ∉ N := fun hmem => by
    have hEq : du.edge = e := hN.uEnd_inj du.edge hmem e heN hduEnd
    exact heNotM (hEq ▸ mem_projectMatching_iff.2 ⟨du.copy, hduM'⟩)
  have hpUN : I.graph.partnerU N (I.graph.uEnd du.edge) = some e := by
    rw [hduEnd]; exact I.graph.partnerU_of_mem hN heN
  have hpWN : I.graph.partnerW N (I.graph.wEnd du.edge) = some e₄ := by
    rw [← hw₄Eq]; exact I.graph.partnerW_of_mem hN he₄N
  exact hNstab.no_blocking du.edge
    ⟨hduNotN, by rw [hpUN, PrefInstance.valOptU_some]; exact himpU,
      by rw [hpWN, PrefInstance.valOptW_some]; exact himpW⟩

private theorem not_unmW_to_xyz_of_isGammaMinStable
    (hStab : (dupStrictPref I tieU tieW htieU htieW).IsStrictStable M')
    {N : Finset E} (hNstab : I.IsGammaMinStable N)
    {e : E} (heN : e ∈ N) (heNotM : e ∉ projectMatching M')
    {du dw : DupEdge E}
    (hdu : (dupGraph I.graph).partnerU M' (I.graph.uEnd e) = some du)
    (hdw : (dupGraph I.graph).partnerW M' (I.graph.wEnd e) = some dw)
    (huXYZ : du.copy.isXYZ = true)
    (hwUnm : hasUnmWNbr I.graph (projectMatching M') N dw.edge) : False := by
  have hM := isMatching_projectMatching hStab.isMatching
  have hN := hNstab.isMatching
  have hdwM' : dw ∈ M' := (((dupGraph I.graph).partnerW_eq_some_iff hStab.isMatching).1 hdw).1
  have hdwEnd : I.graph.wEnd dw.edge = I.graph.wEnd e :=
    (((dupGraph I.graph).partnerW_eq_some_iff hStab.isMatching).1 hdw).2
  have hdwAB : dw.copy.isAB = true := copy_isAB_of_hasUnmWNbr hStab hN hdwM' hwUnm
  obtain ⟨e₁, he₁N, hu₁Eq, hw₁None⟩ := hwUnm
  have hw₁None' : (dupGraph I.graph).partnerW M' (I.graph.wEnd e₁) = none := by
    cases h : (dupGraph I.graph).partnerW M' (I.graph.wEnd e₁) with
    | none => rfl
    | some d => rw [partnerW_projectMatching hStab.isMatching, h] at hw₁None; cases hw₁None
  have he₁NotM : e₁ ∉ projectMatching M' := by
    intro h; have := I.graph.partnerW_of_mem hM h; rw [hw₁None] at this; cases this
  have huLT : dupUKey I tieU du < dupUKey I tieU ⟨.c, e⟩ := by
    apply dupUKey_lt_of_tier_lt
    cases hc : du.copy <;> simp [hc] at huXYZ <;> simp
  have hwGE : dupWKey I tieW ⟨.c, e⟩ ≤ dupWKey I tieW dw := by
    by_contra hlt
    push Not at hlt
    exact not_strictBlocking_copy hStab .c e (copy_notMem_of_notMem_project heNotM .c)
      (by rw [hdu]; exact huLT) (by rw [hdw]; exact hlt)
  have hwNE : dupWKey I tieW ⟨.c, e⟩ ≠ dupWKey I tieW dw := fun heq => by
    have hdeq := (dupStrictPref I tieU tieW htieU htieW).wKey_inj ⟨.c, e⟩ dw hdwEnd.symm heq
    exact copy_notMem_of_notMem_project heNotM .c (hdeq ▸ hdwM')
  have hwLT : dupWKey I tieW ⟨.c, e⟩ < dupWKey I tieW dw := lt_of_le_of_ne hwGE hwNE
  have hdwB : dw.copy = .b := by
    have ht := wTier_le_of_dupWKey_lt I tieW hwLT
    cases hc : dw.copy <;> simp [hc] at hdwAB <;> simp [hc] at ht ⊢
  have himpW : I.valW e + I.gammaW dw.edge ≤ I.valW dw.edge := by
    rw [← dupWKey_c_lt_b_iff I tieW e dw.edge]
    have : dw = ⟨.b, dw.edge⟩ := DupEdge.ext hdwB rfl
    rwa [← this]
  have himpU : I.valU e₁ + I.gammaU dw.edge ≤ I.valU dw.edge := by
    rw [← dupUKey_a_lt_b_iff I tieU e₁ dw.edge]
    by_contra hge
    have hlt : dupUKey I tieU ⟨.b, dw.edge⟩ < dupUKey I tieU ⟨.a, e₁⟩ := by
      refine lt_of_le_of_ne (le_of_not_gt hge) fun heq => ?_
      cases (dupStrictPref I tieU tieW htieU htieW).uKey_inj ⟨.b, dw.edge⟩ ⟨.a, e₁⟩ hu₁Eq.symm heq
    have hdu₁ : (dupGraph I.graph).partnerU M' (I.graph.uEnd e₁) = some ⟨.b, dw.edge⟩ := by
      rw [hu₁Eq]
      have : dw = ⟨.b, dw.edge⟩ := DupEdge.ext hdwB rfl
      rw [← this]
      exact (dupGraph I.graph).partnerU_of_mem hStab.isMatching hdwM'
    exact not_strictBlocking_copy hStab .a e₁ (copy_notMem_of_notMem_project he₁NotM .a)
      (by rw [hdu₁]; exact hlt) (by rw [hw₁None']; trivial)
  have hdwNotN : dw.edge ∉ N := fun hmem => by
    have hEq : dw.edge = e := hN.wEnd_inj dw.edge hmem e heN hdwEnd
    exact heNotM (hEq ▸ mem_projectMatching_iff.2 ⟨dw.copy, hdwM'⟩)
  have hpUN : I.graph.partnerU N (I.graph.uEnd dw.edge) = some e₁ := by
    rw [← hu₁Eq]; exact I.graph.partnerU_of_mem hN he₁N
  have hpWN : I.graph.partnerW N (I.graph.wEnd dw.edge) = some e := by
    rw [hdwEnd]; exact I.graph.partnerW_of_mem hN heN
  exact hNstab.no_blocking dw.edge
    ⟨hdwNotN, by rw [hpUN, PrefInstance.valOptU_some]; exact himpU,
      by rw [hpWN, PrefInstance.valOptW_some]; exact himpW⟩

/-- **Claim 7** (`main.tex:425-427`): For any $\gamma$-min stable matching $N$,
$4|N| \le 5|M|$. -/
theorem approx_four_fifths [Finite U] [Finite W]
    (hStab : (dupStrictPref I tieU tieW htieU htieW).IsStrictStable M')
    {N : Finset E} (hNstab : I.IsGammaMinStable N) :
    4 * N.card ≤ 5 * (projectMatching M').card := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype W := Fintype.ofFinite W
  let M := projectMatching M'
  have hM := isMatching_projectMatching hStab.isMatching
  have hN := hNstab.isMatching
  have hNpop : I.IsGammaPopular N := hNstab.isGammaPopular
  let charge : E → E → ℕ := fun e f =>
    if e = f then 4
    else
      (if I.graph.partnerU M (I.graph.uEnd e) = some f then
        match I.graph.partnerW M (I.graph.wEnd e) with
        | none => 4
        | some fw =>
          if hasUnmWNbr I.graph M N fw then 3
          else if hasUnmUNbr I.graph M N f then 1 else 2
      else 0) +
      (if I.graph.partnerW M (I.graph.wEnd e) = some f then
        match I.graph.partnerU M (I.graph.uEnd e) with
        | none => 4
        | some fu =>
          if hasUnmWNbr I.graph M N f then 1
          else if hasUnmUNbr I.graph M N fu then 3 else 2
      else 0)
  have hRow : ∀ e ∈ N, ∑ f ∈ M, charge e f = 4 := fun e heN =>
    sum_charge_row_eq hStab hN heN 4 _ _
      (fun hpu _ _ => by simp [M, hpu])
      (fun _ _ hpw => by simp [M, hpw])
      (fun _ _ hpu hpw => by simp only [M, hpu, hpw]; split_ifs <;> omega)
  have hCol : ∀ f ∈ M, ∑ e ∈ N, charge e f ≤ 5 := by
    intro f hfM
    obtain ⟨cf, hcfM'⟩ := mem_projectMatching_iff.1 hfM
    by_cases hfN : f ∈ N
    · dsimp only [charge]; exact sum_charge_col_le_of_mem hM hN hfN 4 5 (by omega) _ _
    · rw [sum_charge_col_notMem_eq hfN 4]
      have hU_bound : ∑ e ∈ N, (if I.graph.partnerU M (I.graph.uEnd e) = some f then
          match I.graph.partnerW M (I.graph.wEnd e) with
          | none => 4
          | some fw =>
            if hasUnmWNbr I.graph M N fw then 3
            else if hasUnmUNbr I.graph M N f then 1 else 2 else 0) ≤
          if hasUnmWNbr I.graph M N f then 4
          else if hasUnmUNbr I.graph M N f then 1
          else if cf.isABC then 3 else 2 := by
        refine sum_partnerU_eq_le hM hN hfM _ _ fun e₁ he₁N he₁u hpu₁ => ?_
        cases hpw₁ : I.graph.partnerW M (I.graph.wEnd e₁) with
        | none =>
          have hh : hasUnmWNbr I.graph M N f := ⟨e₁, he₁N, he₁u, hpw₁⟩
          simp [hh]
        | some fw =>
          dsimp only
          have he₁NotM : e₁ ∉ M := fun h => hfN ((hM.uEnd_inj e₁ h f hfM he₁u) ▸ he₁N)
          by_cases hfw : hasUnmWNbr I.graph M N fw
          · simp only [hfw, ↓reduceIte]
            by_cases hfU : hasUnmWNbr I.graph M N f
            · simp [hfU]
            · by_cases hfW : hasUnmUNbr I.graph M N f
              · exfalso
                exact not_length5_path_of_isGammaPopular hStab hNpop he₁N he₁NotM hpu₁ hpw₁
                  hfw hfW
              · by_cases hcf : cf.isABC = true
                · simp [hfU, hfW, hcf]
                · exfalso
                  have hcfXYZ : cf.isXYZ = true := by
                    cases cf <;> simp at hcf ⊢
                  have hdu₁ : (dupGraph I.graph).partnerU M' (I.graph.uEnd e₁) =
                      some ⟨cf, f⟩ := by
                    rw [he₁u]
                    exact (dupGraph I.graph).partnerU_of_mem hStab.isMatching hcfM'
                  have hfwM : fw ∈ M := ((I.graph.partnerW_eq_some_iff hM).1 hpw₁).1
                  obtain ⟨cfw, hcfwM'⟩ := mem_projectMatching_iff.1 hfwM
                  have hdw₁ : (dupGraph I.graph).partnerW M' (I.graph.wEnd e₁) =
                      some ⟨cfw, fw⟩ := by
                    have hwEq := ((I.graph.partnerW_eq_some_iff hM).1 hpw₁).2
                    rw [← hwEq]
                    exact (dupGraph I.graph).partnerW_of_mem hStab.isMatching hcfwM'
                  exact not_unmW_to_xyz_of_isGammaMinStable hStab hNstab he₁N he₁NotM hdu₁ hdw₁
                    hcfXYZ hfw
          · simp only [hfw, ↓reduceIte]
            split_ifs <;> omega
      have hW_bound : ∑ e ∈ N, (if I.graph.partnerW M (I.graph.wEnd e) = some f then
          match I.graph.partnerU M (I.graph.uEnd e) with
          | none => 4
          | some fu =>
            if hasUnmWNbr I.graph M N f then 1
            else if hasUnmUNbr I.graph M N fu then 3 else 2 else 0) ≤
          if hasUnmUNbr I.graph M N f then 4
          else if hasUnmWNbr I.graph M N f then 1
          else if cf.isABC then 2 else 3 := by
        refine sum_partnerW_eq_le hM hN hfM _ _ fun e₃ he₃N he₃w _ => ?_
        cases hpu₃ : I.graph.partnerU M (I.graph.uEnd e₃) with
        | none =>
          have hh : hasUnmUNbr I.graph M N f := ⟨e₃, he₃N, he₃w, hpu₃⟩
          simp [hh]
        | some fu =>
          dsimp only
          have he₃NotM : e₃ ∉ M := fun h => hfN ((hM.wEnd_inj e₃ h f hfM he₃w) ▸ he₃N)
          by_cases hfU : hasUnmWNbr I.graph M N f
          · simp only [hfU, ↓reduceIte]
            split_ifs <;> omega
          · simp only [hfU, ↓reduceIte]
            by_cases hfu : hasUnmUNbr I.graph M N fu
            · simp only [hfu, ↓reduceIte]
              by_cases hfW : hasUnmUNbr I.graph M N f
              · simp [hfW]
              · by_cases hcf : cf.isABC = true
                · exfalso
                  have hdw₃ : (dupGraph I.graph).partnerW M' (I.graph.wEnd e₃) =
                      some ⟨cf, f⟩ := by
                    rw [he₃w]
                    exact (dupGraph I.graph).partnerW_of_mem hStab.isMatching hcfM'
                  have hfuM : fu ∈ M := ((I.graph.partnerU_eq_some_iff hM).1 hpu₃).1
                  obtain ⟨cfu, hcfuM'⟩ := mem_projectMatching_iff.1 hfuM
                  have hdu₃ : (dupGraph I.graph).partnerU M' (I.graph.uEnd e₃) =
                      some ⟨cfu, fu⟩ := by
                    have huEq := ((I.graph.partnerU_eq_some_iff hM).1 hpu₃).2
                    rw [← huEq]
                    exact (dupGraph I.graph).partnerU_of_mem hStab.isMatching hcfuM'
                  exact not_abc_to_unmU_of_isGammaMinStable hStab hNstab he₃N he₃NotM hdu₃ hdw₃
                    hcf hfu
                · simp [hfW, hcf]
            · simp only [hfu, ↓reduceIte]
              split_ifs <;> omega
      have hNotBoth := not_both_unmNbr hStab hN hfM
      by_cases h1 : hasUnmWNbr I.graph M N f <;> by_cases h2 : hasUnmUNbr I.graph M N f
      · exact absurd ⟨h1, h2⟩ hNotBoth
      · simp only [h1, h2, ↓reduceIte] at hU_bound hW_bound ⊢; omega
      · simp only [h1, h2, ↓reduceIte] at hU_bound hW_bound ⊢; omega
      · by_cases hcf : cf.isABC = true <;>
          simp only [h1, h2, hcf, ↓reduceIte, Bool.false_eq_true] at hU_bound hW_bound ⊢ <;> omega
  calc 4 * N.card
      = ∑ _e ∈ N, 4 := by simp [mul_comm]
    _ = ∑ e ∈ N, ∑ f ∈ M, charge e f := Finset.sum_congr rfl (fun e he => (hRow e he).symm)
    _ = ∑ f ∈ M, ∑ e ∈ N, charge e f := Finset.sum_comm
    _ ≤ ∑ _f ∈ M, 5 := Finset.sum_le_sum hCol
    _ = 5 * M.card := by simp [mul_comm]

end Analysis

/-! ### Theorem 3 (`main.tex:330-338`) and weak-popularity corollary -/

/-- Canonical edge-duplication Gale–Shapley algorithm (`main.tex:302-306`) on any finite
`GammaInstance`: duplicates every edge into 6 copies, runs Gale–Shapley with canonical
tie-breaking `Fintype.equivFin E`, and projects the resulting stable matching back to $G$. -/
noncomputable def approxAlgorithm {U W E : Type*} [Fintype E]
    (I : GammaInstance U W E) : Finset E :=
  let eFin := Fintype.equivFin E
  let tie : E → ℕ := fun e => (eFin e).val
  have htie : Function.Injective tie := fun _ _ h => eFin.injective (Fin.ext h)
  projectMatching (dupStrictPref I tie tie htie htie).galeShapley

/-- **Theorem 3** (`main.tex:330-338`): Let $M$ be the output of `approxAlgorithm I`. Then:
1. $M$ is $\gamma$-popular;
2. for any matching $N$, $|M| \ge \frac{2}{3} |N|$;
3. for any $\gamma$-popular matching $N$, $|M| \ge \frac{3}{4} |N|$;
4. for any $\gamma$-min stable matching $N$, $|M| \ge \frac{4}{5} |N|$. -/
theorem theorem_approx_algorithm {U W E : Type*} [Fintype U] [Fintype W] [Fintype E]
    (I : GammaInstance U W E) :
    let M := approxAlgorithm I
    I.IsGammaPopular M ∧
    (∀ N : Finset E, I.graph.IsMatching N → ((2 : ℝ) / 3) * (N.card : ℝ) ≤ (M.card : ℝ)) ∧
    (∀ N : Finset E, I.IsGammaPopular N → ((3 : ℝ) / 4) * (N.card : ℝ) ≤ (M.card : ℝ)) ∧
    (∀ N : Finset E, I.IsGammaMinStable N → ((4 : ℝ) / 5) * (N.card : ℝ) ≤ (M.card : ℝ)) := by
  let eFin := Fintype.equivFin E
  let tie : E → ℕ := fun e => (eFin e).val
  have htie : Function.Injective tie := fun _ _ h => eFin.injective (Fin.ext h)
  have hStab := (dupStrictPref I tie tie htie htie).isStrictStable_galeShapley
  refine ⟨approx_isGammaPopular hStab, fun N hN => ?_, fun N hN => ?_, fun N hN => ?_⟩
  · have h : (2 * N.card : ℕ) ≤ 3 * (approxAlgorithm I).card := approx_two_thirds hStab hN
    have hR : (2 : ℝ) * (N.card : ℝ) ≤ 3 * ((approxAlgorithm I).card : ℝ) := by exact_mod_cast h
    linarith
  · have h : (3 * N.card : ℕ) ≤ 4 * (approxAlgorithm I).card := approx_three_fourths hStab hN
    have hR : (3 : ℝ) * (N.card : ℝ) ≤ 4 * ((approxAlgorithm I).card : ℝ) := by exact_mod_cast h
    linarith
  · have h : (4 * N.card : ℕ) ≤ 5 * (approxAlgorithm I).card := approx_four_fifths hStab hN
    have hR : (4 : ℝ) * (N.card : ℝ) ≤ 5 * ((approxAlgorithm I).card : ℝ) := by exact_mod_cast h
    linarith

/-- Existence corollary (`main.tex:104, 148`): every finite `GammaInstance` admits a
$\gamma$-popular matching. -/
theorem exists_isGammaPopular {U W E : Type*} [Fintype U] [Fintype W] [Finite E]
    (I : GammaInstance U W E) :
    ∃ M : Finset E, I.IsGammaPopular M := by
  let _ : Fintype E := Fintype.ofFinite E
  exact ⟨approxAlgorithm I, (theorem_approx_algorithm I).1⟩

/-- Weak-popularity specialization of Theorem 3 (`main.tex:102, 148`): every finite `PrefInstance`
admits a weakly-popular matching $M$ with $|M| \ge \frac{2}{3}|N|$ for any matching $N$,
$|M| \ge \frac{3}{4}|N|$ for any weakly-popular matching $N$, and $|M| \ge \frac{4}{5}|N|$ for
any weakly stable matching $N$. -/
theorem theorem_approx_weak_popularity {U W E : Type*} [Fintype U] [Fintype W] [Finite E]
    (I : PrefInstance U W E) :
    ∃ M : Finset E, I.IsWeaklyPopular M ∧
      (∀ N : Finset E, I.graph.IsMatching N → ((2 : ℝ) / 3) * (N.card : ℝ) ≤ (M.card : ℝ)) ∧
      (∀ N : Finset E, I.IsWeaklyPopular N → ((3 : ℝ) / 4) * (N.card : ℝ) ≤ (M.card : ℝ)) ∧
      (∀ N : Finset E, I.IsWeaklyStable N → ((4 : ℝ) / 5) * (N.card : ℝ) ≤ (M.card : ℝ)) := by
  let _ : Fintype E := Fintype.ofFinite E
  obtain ⟨γ₀, hγ₀, hStabEq, _, hPopEq⟩ := I.exists_small_gamma_equiv
  let Iγ : GammaInstance U W E :=
    { toPrefInstance := I
      gammaU := fun _ => γ₀
      gammaW := fun _ => γ₀
      gammaU_pos := fun _ => hγ₀
      gammaW_pos := fun _ => hγ₀ }
  obtain ⟨hPop, h23, h34, h45⟩ := theorem_approx_algorithm Iγ
  refine ⟨approxAlgorithm Iγ, (hPopEq _).1 hPop, h23,
    fun N hN => h34 N ((hPopEq N).2 hN),
    fun N hN => h45 N ((hStabEq N).2 hN)⟩

end Papers.arxiv_2310_12269
