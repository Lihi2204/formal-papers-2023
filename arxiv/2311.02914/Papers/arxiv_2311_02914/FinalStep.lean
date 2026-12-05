module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seog-Jin Kim, Xiaopan Lian, "Tight Upper
   Bound on the Clique Size in the Square of 2-Degenerate Graphs", arXiv:2311.02914,
   https://arxiv.org/abs/2311.02914, DOI: https://doi.org/10.1002/jgt.23201. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02914.Defs
public import Papers.arxiv_2311_02914.Multigraph
public import Papers.arxiv_2311_02914.NiceBound
public import Papers.arxiv_2311_02914.BasicFramework
public import Papers.arxiv_2311_02914.JStar

import Papers.arxiv_2311_02914.Discharging
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Final Step of the Proof of Theorem `\label{thm:Main}`

Section 3.3 of the paper: degree and multiplicity balance in `H*` when its underlying graph is
`K_6`, the sets `W, U, D_{u,v}, S_{u,v}, V_{u,v}, R_v`, the double-counting bounds on `d_{u,v}`
and `s_{u,v}`, Eq. `\eqref{counting}`, Counting `\label{count-spade}`, Eq. `\eqref{equa:mainineq}`,
and the final contradiction against `JStar` proving that no counterexample exists for
`D ≥ squareCliqueThreshold`.

## Main declarations

- `deg_bounds_of_underlying_eq_top`: Claim `\label{claim:degH^*_0complete}`.
- `mult_lower_bound_of_underlying_eq_top`, `lt_six_mul_mult_add_of_underlying_eq_top`:
  Claim `\label{claim:sizeofVij}`.
- `wSet`, `uSet`, `card_neighborFinset_inter_tstar_bounds_of_mem_uSet`,
  `card_neighborFinset_inter_tstar_bounds_of_mem_wSet`: sets `W, U` and Claim `\label{claim:UW}`.
- `dPair`, `sPair`, `vPair`, `rvSet`, `sum_card_dPair_eq_twelve_mul`, `card_dPair_add_two_le`,
  `card_dPair_lower_bound`, `card_dPair_le_card_rvSet`, `card_sPair_add_card_dPair_add_two_le`:
  Definition `\label{def-DSV}`, Claim `\label{lower-D(ij)}`, unnamed `R_v` claim, and
  Claim `\label{size of S(ij)}`.
- `alphaCount`, `betaCount`, `alphaCount_one_eq_zero`, `sum_card_sPair_eq`,
  `weighted_count_gt_thirty`: Eq. `\eqref{counting}`, Counting `\label{count-spade}`, and
  Eq. `\eqref{equa:mainineq}`.
- `weighted_count_le_thirty`, `not_exists_counterexample_ge_threshold`: contradiction via `JStar`
  and non-existence of counterexamples for `D ≥ D_0`.

## Source correspondence

Corresponds to `Clique-bound-2-generate-graph-Nov6.tex`,
Section 3.3 (`\label{subsection-three}`, lines 1428–1790):
- Claim `\label{claim:degH^*_0complete}` (lines 1437–1457): `deg_bounds_of_underlying_eq_top`.
- Claim `\label{claim:UW}` (lines 1479–1489): `wSet`, `uSet`,
  `card_neighborFinset_inter_tstar_bounds_of_mem_uSet`,
  `card_neighborFinset_inter_tstar_bounds_of_mem_wSet`.
- Definition `\label{def-DSV}` (lines 1501–1514): `dPair`, `sPair`, `vPair`.
- Claim `\label{claim:sizeofVij}` (lines 1521–1538): `mult_lower_bound_of_underlying_eq_top`,
  `lt_six_mul_mult_add_of_underlying_eq_top`.
- Claim `\label{lower-D(ij)}` (lines 1541–1548): `sum_card_dPair_eq_twelve_mul`,
  `card_dPair_add_two_le`, `card_dPair_lower_bound`.
- Unnamed `R_v` claim (lines 1555–1561): `rvSet`, `card_dPair_le_card_rvSet`.
- Claim `\label{size of S(ij)}` (lines 1574–1619): `card_sPair_add_card_dPair_add_two_le`.
- Eq. `\eqref{counting}`, Counting `\label{count-spade}`, Eq. `\eqref{equa:mainineq}`
  (lines 1623–1660): `alphaCount`, `betaCount`, `alphaCount_one_eq_zero`, `sum_card_sPair_eq`,
  `weighted_count_gt_thirty`.
- Final contradiction (lines 1741–1789): `weighted_count_le_thirty`,
  `not_exists_counterexample_ge_threshold`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2311_02914/Errata.lean` for two
discrepancies repaired in this module:
- In the proof of Claim `\label{size of S(ij)}` (line 1585), Remark `\label{rem:ScapV}`
  (`|N_G(w) ∩ S*| ≤ 2`) does not by itself exclude a common neighbor `w ∈ R_v` of `v ∈ V_{i,j}`
  and `u ∈ Z ⊆ S \ S*`; here `card_sPair_add_card_dPair_add_two_le` repairs this step using the
  set `Wcy` (`|Wcy| ≤ 60`, `laterOfNonbasic` from Construction `\label{con:CY}`) and excluding
  the at most `120` vertices `V₁` adjacent to `Wcy ∩ R*`, preserving the exact threshold `D₀`.
- For the $J^*$ $2$-degeneracy claim when $U \neq \emptyset$ (lines 1717–1760),
  `weighted_count_le_thirty` invokes the unconditional bound
  `three_mul_jStarX_add_five_mul_jStarY_add_six_mul_jStarZ_le_thirty` proved in `JStar`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2311_02914

open SimpleGraph

/-! ### Part A: Degree and Multiplicity Balance in `H*` -/

section Balance

private lemma pos_mult_of_underlying_eq_top {T : Type*} {H : EdgeMultigraph T}
    (htop : H.underlying = ⊤) {u v : T} (huv : u ≠ v) : 0 < H.mult u v := by
  have hadj : (⊤ : SimpleGraph T).Adj u v := by simp [huv]
  rwa [← htop, EdgeMultigraph.underlying_adj] at hadj

/-- Claim `\label{claim:degH^*_0complete}`: when `H` has `6` vertices and complete underlying
simple graph, every vertex `v` satisfies `3 * H.edgeCount + 10 ≤ 3 * H.deg v + 5 * D` and
`3 * H.deg v + 9 * H.edgeCount + 50 ≤ 25 * D`. -/
theorem deg_bounds_of_underlying_eq_top {T : Type*} [Fintype T] {H : EdgeMultigraph T} {D : ℕ}
    (hH : H.IsSquareAuxMultigraph D) (hcard : Fintype.card T = 6) (htop : H.underlying = ⊤)
    (v : T) :
    3 * H.edgeCount + 10 ≤ 3 * H.deg v + 5 * D ∧
      3 * H.deg v + 9 * H.edgeCount + 50 ≤ 25 * D := by
  classical
  have hlow : ∀ w : T, 3 * H.edgeCount + 10 ≤ 3 * H.deg w + 5 * D := fun w ↦ by
    have hcard_er : #(Finset.univ.erase w) = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hcard]
    have hsum : ∑ u ∈ Finset.univ.erase w, (H.edgeCount + H.mult w u + 2) ≤
        ∑ u ∈ Finset.univ.erase w, (H.deg w + H.deg u + D) :=
      Finset.sum_le_sum fun u hu ↦
        hH.edge_inc w u (pos_mult_of_underlying_eq_top htop (Finset.mem_erase.mp hu).1.symm)
    have hmult_er : ∑ u ∈ Finset.univ.erase w, H.mult w u = H.deg w := by
      have h := Finset.add_sum_erase Finset.univ (H.mult w) (Finset.mem_univ w)
      rwa [H.loopless w, zero_add, ← EdgeMultigraph.deg_def] at h
    have hdeg_er : H.deg w + ∑ u ∈ Finset.univ.erase w, H.deg u = 2 * H.edgeCount := by
      rw [Finset.add_sum_erase Finset.univ H.deg (Finset.mem_univ w),
        H.sum_deg_eq_two_mul_edgeCount]
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard_er, hmult_er] at hsum
    omega
  refine ⟨hlow v, ?_⟩
  have hcard_er : #(Finset.univ.erase v) = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
  have hsum : ∑ _u ∈ Finset.univ.erase v, (3 * H.edgeCount + 10) ≤
      ∑ u ∈ Finset.univ.erase v, (3 * H.deg u + 5 * D) :=
    Finset.sum_le_sum fun u _ ↦ hlow u
  have hdeg_er : H.deg v + ∑ u ∈ Finset.univ.erase v, H.deg u = 2 * H.edgeCount := by
    rw [Finset.add_sum_erase Finset.univ H.deg (Finset.mem_univ v), H.sum_deg_eq_two_mul_edgeCount]
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard_er,
    ← Finset.mul_sum] at hsum
  omega

/-- Claim `\label{claim:sizeofVij}` (first bound): when `H` has `6` vertices, complete underlying
graph, and `2 * H.edgeCount ≤ 5 * D`, distinct `u, v` satisfy
`87 * H.edgeCount + 374 ≤ 3 * H.mult u v + 217 * D`. -/
theorem mult_lower_bound_of_underlying_eq_top {T : Type*} [Fintype T] {H : EdgeMultigraph T}
    {D : ℕ} (hH : H.IsSquareAuxMultigraph D) (hcard : Fintype.card T = 6)
    (htop : H.underlying = ⊤) (hupper : 2 * H.edgeCount ≤ 5 * D) {u v : T} (huv : u ≠ v) :
    87 * H.edgeCount + 374 ≤ 3 * H.mult u v + 217 * D := by
  classical
  let R : Finset T := (Finset.univ.erase u).erase v
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  have hRcard : #R = 4 := by
    rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, hcard]
  obtain ⟨w, hwR, hwmax⟩ := Finset.exists_max_image R (H.mult u) (Finset.card_pos.mp (by omega))
  have hwu : u ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp hwR).2).1.symm
  have hdegu : H.deg u = H.mult u v + ∑ x ∈ R, H.mult u x := by
    rw [EdgeMultigraph.deg_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), H.loopless u,
      zero_add, ← Finset.add_sum_erase _ _ hv_mem]
  have hsum_le : ∑ x ∈ R, H.mult u x ≤ 4 * H.mult u w :=
    (Finset.sum_le_sum fun x hx ↦ hwmax x hx).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, hRcard])
  have hinc := hH.edge_inc u w (pos_mult_of_underlying_eq_top htop hwu)
  have hbu := (deg_bounds_of_underlying_eq_top hH hcard htop u).2
  have hbw := (deg_bounds_of_underlying_eq_top hH hcard htop w).2
  omega

/-- Claim `\label{claim:sizeofVij}` (second bound): when additionally
`5 * D - 120 < 2 * H.edgeCount`, distinct `u, v` satisfy `D < 6 * H.mult u v + 12000`. -/
theorem lt_six_mul_mult_add_of_underlying_eq_top {T : Type*} [Fintype T] {H : EdgeMultigraph T}
    {D : ℕ} (hH : H.IsSquareAuxMultigraph D) (hcard : Fintype.card T = 6)
    (htop : H.underlying = ⊤) (hlower : 5 * D - 120 < 2 * H.edgeCount)
    (hupper : 2 * H.edgeCount ≤ 5 * D) {u v : T} (huv : u ≠ v) :
    D < 6 * H.mult u v + 12000 := by
  have h := mult_lower_bound_of_underlying_eq_top hH hcard htop hupper huv
  omega

end Balance

/-! ### Part B: Sets `W, U, D_{u,v}, S_{u,v}, V_{u,v}, R_v` and Claim `size of S(ij)` -/

section SetsAndBounds

variable {V : Type*}

/-- The set $W = S \cap R^*$ of clique vertices lying in $R^*$. -/
def wSet [DecidableEq V] (S Rstar : Finset V) : Finset V := S ∩ Rstar
/-- Unfolding equation for `wSet`. -/
theorem wSet_def [DecidableEq V] (S Rstar : Finset V) : wSet S Rstar = S ∩ Rstar := by rfl
/-- Membership characterization for `wSet`. -/
@[simp, grind =] theorem mem_wSet [DecidableEq V] {S Rstar : Finset V} {v : V} :
    v ∈ wSet S Rstar ↔ v ∈ S ∧ v ∈ Rstar := by simp [wSet]

/-- The set $U = S \cap T^*$ of clique vertices lying in $T^*$. -/
def uSet [DecidableEq V] (S Tstar : Finset V) : Finset V := S ∩ Tstar
/-- Unfolding equation for `uSet`. -/
theorem uSet_def [DecidableEq V] (S Tstar : Finset V) : uSet S Tstar = S ∩ Tstar := by rfl
/-- Membership characterization for `uSet`. -/
@[simp, grind =] theorem mem_uSet [DecidableEq V] {S Tstar : Finset V} {v : V} :
    v ∈ uSet S Tstar ↔ v ∈ S ∧ v ∈ Tstar := by simp [uSet]

/-- Definition `\label{def-DSV}` (1): $D_{u,v} = \{s \in S^* : N_{G^*}(s) \cap \{u, v\} =
\emptyset\}$. -/
def dPair (Gstar : SimpleGraph V) [DecidableRel Gstar.Adj] (Sstar : Finset V) (u v : V) :
    Finset V :=
  Sstar.filter fun s ↦ ¬ Gstar.Adj s u ∧ ¬ Gstar.Adj s v
/-- Unfolding equation for `dPair`. -/
theorem dPair_def (Gstar : SimpleGraph V) [DecidableRel Gstar.Adj] (Sstar : Finset V) (u v : V) :
    dPair Gstar Sstar u v = Sstar.filter fun s ↦ ¬ Gstar.Adj s u ∧ ¬ Gstar.Adj s v := by rfl
/-- Membership characterization for `dPair`. -/
@[simp, grind =] theorem mem_dPair {Gstar : SimpleGraph V} [DecidableRel Gstar.Adj]
    {Sstar : Finset V} {u v s : V} :
    s ∈ dPair Gstar Sstar u v ↔ s ∈ Sstar ∧ ¬ Gstar.Adj s u ∧ ¬ Gstar.Adj s v := by simp [dPair]

/-- Definition `\label{def-DSV}` (2): $S_{u,v} = \{s \in S \setminus (S^* \cup \{u, v\}) :
N_G(s) \cap \{u, v\} = \emptyset\}$. -/
def sPair [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S Sstar : Finset V)
    (u v : V) : Finset V :=
  (S \ (Sstar ∪ {u, v})).filter fun s ↦ ¬ G.Adj s u ∧ ¬ G.Adj s v
/-- Unfolding equation for `sPair`. -/
theorem sPair_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S Sstar : Finset V)
    (u v : V) :
    sPair G S Sstar u v = (S \ (Sstar ∪ {u, v})).filter fun s ↦ ¬ G.Adj s u ∧ ¬ G.Adj s v := by
  rfl
/-- Membership characterization for `sPair`. -/
@[simp, grind =] theorem mem_sPair [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S Sstar : Finset V} {u v s : V} :
    s ∈ sPair G S Sstar u v ↔
      s ∈ S ∧ s ∉ Sstar ∧ s ≠ u ∧ s ≠ v ∧ ¬ G.Adj s u ∧ ¬ G.Adj s v := by
  simp only [sPair, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, not_or]; tauto

/-- Definition `\label{def-DSV}` (3): $V_{u,v} = \{s \in S^* : su, sv \in E(G^*)\}$. -/
def vPair (Gstar : SimpleGraph V) [DecidableRel Gstar.Adj] (Sstar : Finset V) (u v : V) :
    Finset V :=
  Sstar.filter fun s ↦ Gstar.Adj s u ∧ Gstar.Adj s v
/-- Unfolding equation for `vPair`. -/
theorem vPair_def (Gstar : SimpleGraph V) [DecidableRel Gstar.Adj] (Sstar : Finset V) (u v : V) :
    vPair Gstar Sstar u v = Sstar.filter fun s ↦ Gstar.Adj s u ∧ Gstar.Adj s v := by rfl
/-- Membership characterization for `vPair`. -/
@[simp, grind =] theorem mem_vPair {Gstar : SimpleGraph V} [DecidableRel Gstar.Adj]
    {Sstar : Finset V} {u v s : V} :
    s ∈ vPair Gstar Sstar u v ↔ s ∈ Sstar ∧ Gstar.Adj s u ∧ Gstar.Adj s v := by simp [vPair]

/-- The set $R_s = \{w \in R^* \cap N_{G^*}(s) : N_{G^*}(w) \cap D \neq \emptyset\}$. -/
def rvSet [Fintype V] [DecidableEq V] (Gstar : SimpleGraph V) [DecidableRel Gstar.Adj]
    (Rstar dSet : Finset V) (s : V) : Finset V :=
  (Rstar ∩ Gstar.neighborFinset s).filter fun w ↦ (Gstar.neighborFinset w ∩ dSet).Nonempty
/-- Unfolding equation for `rvSet`. -/
theorem rvSet_def [Fintype V] [DecidableEq V] (Gstar : SimpleGraph V) [DecidableRel Gstar.Adj]
    (Rstar dSet : Finset V) (s : V) :
    rvSet Gstar Rstar dSet s =
      (Rstar ∩ Gstar.neighborFinset s).filter fun w ↦
        (Gstar.neighborFinset w ∩ dSet).Nonempty := by rfl
/-- Membership characterization for `rvSet`. -/
@[simp, grind =] theorem mem_rvSet [Fintype V] [DecidableEq V] {Gstar : SimpleGraph V}
    [DecidableRel Gstar.Adj] {Rstar dSet : Finset V} {s w : V} :
    w ∈ rvSet Gstar Rstar dSet s ↔
      w ∈ Rstar ∧ Gstar.Adj s w ∧ ∃ x ∈ dSet, Gstar.Adj w x := by
  simp only [rvSet, Finset.mem_filter, Finset.mem_inter, mem_neighborFinset, Finset.Nonempty]
  exact ⟨fun ⟨⟨hwR, hsw⟩, ⟨x, hwx, hxD⟩⟩ ↦ ⟨hwR, hsw, x, hxD, hwx⟩,
    fun ⟨hwR, hsw, x, hxD, hwx⟩ ↦ ⟨⟨hwR, hsw⟩, ⟨x, hwx, hxD⟩⟩⟩

private lemma sum_offDiag_eq {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α → ℕ) :
    ∑ p ∈ s.offDiag, f p.1 p.2 = ∑ u ∈ s, ∑ v ∈ s.erase u, f u v := by
  have hoff : s.offDiag = (s ×ˢ s).filter fun p ↦ p.1 ≠ p.2 := by
    ext ⟨a, b⟩; simp [Finset.mem_offDiag, and_assoc]
  rw [hoff, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_filter]; congr 1; ext v; simp [Finset.mem_erase, eq_comm, and_comm]

private lemma dPair_comm {Gstar : SimpleGraph V} [DecidableRel Gstar.Adj] (Sstar : Finset V)
    (u v : V) : dPair Gstar Sstar v u = dPair Gstar Sstar u v := by
  ext s; simp only [mem_dPair]; tauto

private lemma two_le_card_of_mem {A : Finset V} (a b : V)
    (hab : a ≠ b) (ha : a ∈ A) (hb : b ∈ A) : 2 ≤ #A := by
  classical
  have hsub : ({a, b} : Finset V) ⊆ A := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ha
    · exact (Finset.mem_singleton.mp hz) ▸ hb
  exact (Finset.card_pair hab) ▸ Finset.card_le_card hsub

private lemma three_le_card_of_mem {A : Finset V} (a b c : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) : 3 ≤ #A := by
  classical
  have hsub : ({a, b, c} : Finset V) ⊆ A := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ha
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hb
      · exact (Finset.mem_singleton.mp hz) ▸ hc
  have h3 : #({a, b, c} : Finset V) = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  exact h3 ▸ Finset.card_le_card hsub

private lemma neighborFinset_inter_tstar_eq_pair [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Tstar : Finset V} {s u v : V} (hu : u ∈ Tstar) (hv : v ∈ Tstar)
    (huv : u ≠ v) (hsu : G.Adj s u) (hsv : G.Adj s v)
    (hcard : #(G.neighborFinset s ∩ Tstar) = 2) :
    G.neighborFinset s ∩ Tstar = {u, v} := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [Finset.card_pair huv, hcard])
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s x).mpr hsu, hu⟩
  · exact (Finset.mem_singleton.mp hx) ▸
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr hsv, hv⟩

/-- Claim `\label{claim:UW}` (1): every `v ∈ U = S ∩ T*` has `2 ≤ |N_G(v) ∩ T*| ≤ 5`. -/
theorem card_neighborFinset_inter_tstar_bounds_of_mem_uSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D n m : ℕ} (hD : 14318 ≤ D) (hΔ : G.maxDegree ≤ D)
    {ord : Fin n ≃ V} (hord : IsLaterDegeneracyOrdering G 2 ord) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hS : (G.graphPower 2).IsClique (S : Set V)) (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60)
    (hgt : 5 * D < 2 * #S) {ordStar : Fin m ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar)
    {v : V} (hv : v ∈ uSet S (afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar)) :
    2 ≤ #(G.neighborFinset v ∩ afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar) ∧
      #(G.neighborFinset v ∩ afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar) ≤
        5 := by
  rcases mem_uSet.mp hv with ⟨hvS, hvT⟩
  have hT6 := (hstar_connected_and_card_eq_six hD hΔ hord hS hSsub hsdiff hgt hNice).2
  refine ⟨two_le_card_neighborFinset_inter_tstar_of_mem_sdiff hD hΔ hord hS hSsub hsdiff hgt hNice
    (Finset.mem_sdiff.mpr ⟨hvS, Finset.disjoint_right.mp disjoint_afterSet_self hvT⟩), ?_⟩
  have hsub : G.neighborFinset v ∩ afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar ⊆
      (afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar).erase v := fun x hx ↦
    Finset.mem_erase.mpr
      ⟨((G.mem_neighborFinset v x).mp (Finset.mem_inter.mp hx).1).ne.symm,
        (Finset.mem_inter.mp hx).2⟩
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hvT, hT6])

/-- Claim `\label{claim:UW}` (2): every `v ∈ W = S ∩ R*` has `2 ≤ |N_G(v) ∩ T*| ≤ 6`. -/
theorem card_neighborFinset_inter_tstar_bounds_of_mem_wSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D n m : ℕ} (hD : 14318 ≤ D) (hΔ : G.maxDegree ≤ D)
    {ord : Fin n ≃ V} (hord : IsLaterDegeneracyOrdering G 2 ord) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hS : (G.graphPower 2).IsClique (S : Set V)) (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60)
    (hgt : 5 * D < 2 * #S) {ordStar : Fin m ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar)
    {v : V} (hv : v ∈ wSet S (restSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar)) :
    2 ≤ #(G.neighborFinset v ∩ afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar) ∧
      #(G.neighborFinset v ∩ afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar) ≤
        6 := by
  rcases mem_wSet.mp hv with ⟨hvS, hvR⟩
  have hT6 := (hstar_connected_and_card_eq_six hD hΔ hord hS hSsub hsdiff hgt hNice).2
  exact ⟨two_le_card_neighborFinset_inter_tstar_of_mem_sdiff hD hΔ hord hS hSsub hsdiff hgt hNice
      (Finset.mem_sdiff.mpr ⟨hvS, Finset.disjoint_right.mp disjoint_restSet_self hvR⟩),
    (Finset.card_le_card Finset.inter_subset_right).trans hT6.le⟩

/-- Ordered double-counting identity for `dPair`: summing `#(dPair G* S* u v)` over all ordered
distinct pairs `(u, v)` in `T*` gives `12 * #S*`. -/
theorem sum_card_dPair_eq_twelve_mul [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D n m : ℕ} (hD : 14318 ≤ D) (hΔ : G.maxDegree ≤ D) {ord : Fin n ≃ V}
    (hord : IsLaterDegeneracyOrdering G 2 ord) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hS : (G.graphPower 2).IsClique (S : Set V)) (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60)
    (hgt : 5 * D < 2 * #S) {ordStar : Fin m ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar) :
    ∑ u ∈ afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar,
      ∑ v ∈ (afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar).erase u,
        #(dPair (deleteEdgesOutside G (Sstar : Set V)) Sstar u v) = 12 * #Sstar := by
  let Gstar := deleteEdgesOutside G (Sstar : Set V)
  let Tstar := afterSet Gstar Sstar ordStar
  have hT6 : #Tstar = 6 :=
    (hstar_connected_and_card_eq_six hD hΔ hord hS hSsub hsdiff hgt hNice).2
  change ∑ u ∈ Tstar, ∑ v ∈ Tstar.erase u, #(dPair Gstar Sstar u v) = 12 * #Sstar
  rw [← sum_offDiag_eq Tstar (fun u v ↦ #(dPair Gstar Sstar u v))]
  calc ∑ p ∈ Tstar.offDiag, #(dPair Gstar Sstar p.1 p.2)
      = ∑ p ∈ Tstar.offDiag, ∑ s ∈ Sstar,
          if ¬ Gstar.Adj s p.1 ∧ ¬ Gstar.Adj s p.2 then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [dPair_def, Finset.sum_boole, Nat.cast_id]
    _ = ∑ s ∈ Sstar, ∑ p ∈ Tstar.offDiag,
          if ¬ Gstar.Adj s p.1 ∧ ¬ Gstar.Adj s p.2 then 1 else 0 := Finset.sum_comm
    _ = ∑ _s ∈ Sstar, 12 := Finset.sum_congr rfl fun s hs ↦ by
        let M : Finset V := Tstar.filter fun t ↦ ¬ Gstar.Adj s t
        have hM_card : #M = 4 := by
          have hdeg2 : #(Gstar.neighborFinset s ∩ Tstar) = 2 :=
            card_neighborFinset_inter_tstar_eq_two (by omega) hΔ hSsub hsdiff hgt hNice hs
          have hpart : #(Tstar.filter fun t ↦ Gstar.Adj s t) + #M = #Tstar :=
            Finset.card_filter_add_card_filter_not (s := Tstar) (p := fun t ↦ Gstar.Adj s t)
          have heq : Tstar.filter (fun t ↦ Gstar.Adj s t) = Gstar.neighborFinset s ∩ Tstar := by
            ext t; simp [mem_neighborFinset, and_comm]
          rw [heq, hdeg2, hT6] at hpart; omega
        rw [Finset.sum_boole, Nat.cast_id]
        have hfilt : Tstar.offDiag.filter (fun p ↦ ¬ Gstar.Adj s p.1 ∧ ¬ Gstar.Adj s p.2) =
            M.offDiag := by ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_offDiag, M]; tauto
        rw [hfilt, Finset.offDiag_card, hM_card]
    _ = 12 * #Sstar := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- For distinct `u, v ∈ T*`, `#(dPair G* S* u v) + 2 ≤ D`. -/
theorem card_dPair_add_two_le [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D n m : ℕ} (hD : 14318 ≤ D) (hΔ : G.maxDegree ≤ D) {ord : Fin n ≃ V}
    (hord : IsLaterDegeneracyOrdering G 2 ord) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hS : (G.graphPower 2).IsClique (S : Set V)) (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60)
    (hgt : 5 * D < 2 * #S) {ordStar : Fin m ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar)
    {u v : V} (hu : u ∈ afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar)
    (hv : v ∈ afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar) (huv : u ≠ v) :
    #(dPair (deleteEdgesOutside G (Sstar : Set V)) Sstar u v) + 2 ≤ D := by
  let Gstar := deleteEdgesOutside G (Sstar : Set V)
  let Tstar := afterSet Gstar Sstar ordStar
  change #(dPair Gstar Sstar u v) + 2 ≤ D
  let u' : {x // x ∈ Tstar} := ⟨u, hu⟩
  let v' : {x // x ∈ Tstar} := ⟨v, hv⟩
  have huv' : u' ≠ v' := fun h ↦ huv (congrArg Subtype.val h)
  have hAux := hstar_isSquareAuxMultigraph (by omega) hΔ hSsub hsdiff hgt hNice
  have htop := hstar_underlying_eq_top hD hΔ hord hS hSsub hsdiff hgt hNice
  have hinc := hAux.edge_inc u' v' (pos_mult_of_underlying_eq_top htop huv')
  rw [hstar_edgeCount (by omega) hΔ hSsub hsdiff hgt hNice, auxMultigraph_mult_eq huv',
    hstar_deg (by omega) hΔ hSsub hsdiff hgt hNice u',
    hstar_deg (by omega) hΔ hSsub hsdiff hgt hNice v'] at hinc
  let A : Finset V := Gstar.neighborFinset u ∩ Sstar
  let B : Finset V := Gstar.neighborFinset v ∩ Sstar
  have hAB_inter : A ∩ B = Sstar.filter fun s ↦ Gstar.Adj s u ∧ Gstar.Adj s v := by
    ext s; simp only [A, B, Finset.mem_inter, mem_neighborFinset, Finset.mem_filter]
    exact ⟨fun ⟨⟨hus, hsS⟩, ⟨hvs, _⟩⟩ ↦ ⟨hsS, hus.symm, hvs.symm⟩,
      fun ⟨hsS, hsu, hsv⟩ ↦ ⟨⟨hsu.symm, hsS⟩, ⟨hsv.symm, hsS⟩⟩⟩
  have hsdiff_eq : Sstar \ (A ∪ B) = dPair Gstar Sstar u v := by
    ext s; simp only [A, B, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter,
      mem_neighborFinset, mem_dPair]
    exact ⟨fun ⟨hsS, hnot⟩ ↦ ⟨hsS, fun hsu ↦ hnot (Or.inl ⟨hsu.symm, hsS⟩),
        fun hsv ↦ hnot (Or.inr ⟨hsv.symm, hsS⟩)⟩,
      fun ⟨hsS, hnu, hnv⟩ ↦ ⟨hsS, fun h ↦ h.elim (fun h1 ↦ hnu h1.1.symm)
        (fun h2 ↦ hnv h2.1.symm)⟩⟩
  have hpart := Finset.card_sdiff_add_card_eq_card
    (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right : A ∪ B ⊆ Sstar)
  have hui := Finset.card_union_add_card_inter A B
  rw [hsdiff_eq] at hpart; rw [hAB_inter] at hui
  change #Sstar + #(Sstar.filter fun s ↦ Gstar.Adj s u ∧ Gstar.Adj s v) + 2 ≤ #A + #B + D at hinc
  omega

/-- Claim `\label{lower-D(ij)}`: for distinct `u, v ∈ T*`,
`6 * #S* + 28 ≤ #(dPair G* S* u v) + 14 * D`. -/
theorem card_dPair_lower_bound [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D n m : ℕ} (hD : 14318 ≤ D) (hΔ : G.maxDegree ≤ D) {ord : Fin n ≃ V}
    (hord : IsLaterDegeneracyOrdering G 2 ord) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hS : (G.graphPower 2).IsClique (S : Set V)) (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60)
    (hgt : 5 * D < 2 * #S) {ordStar : Fin m ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar)
    {u v : V} (hu : u ∈ afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar)
    (hv : v ∈ afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar) (huv : u ≠ v) :
    6 * #Sstar + 28 ≤ #(dPair (deleteEdgesOutside G (Sstar : Set V)) Sstar u v) + 14 * D := by
  let Gstar := deleteEdgesOutside G (Sstar : Set V)
  let Tstar := afterSet Gstar Sstar ordStar
  change 6 * #Sstar + 28 ≤ #(dPair Gstar Sstar u v) + 14 * D
  have hT6 : #Tstar = 6 :=
    (hstar_connected_and_card_eq_six hD hΔ hord hS hSsub hsdiff hgt hNice).2
  have htot : ∑ u ∈ Tstar, ∑ v ∈ Tstar.erase u, #(dPair Gstar Sstar u v) = 12 * #Sstar :=
    sum_card_dPair_eq_twelve_mul hD hΔ hord hS hSsub hsdiff hgt hNice
  rw [← sum_offDiag_eq Tstar (fun x y ↦ #(dPair Gstar Sstar x y))] at htot
  have huv_mem : (u, v) ∈ Tstar.offDiag := Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩
  have hvu_mem : (v, u) ∈ Tstar.offDiag.erase (u, v) := Finset.mem_erase.mpr
    ⟨fun h ↦ huv (Prod.mk.inj h).2, Finset.mem_offDiag.mpr ⟨hv, hu, huv.symm⟩⟩
  let R : Finset (V × V) := (Tstar.offDiag.erase (u, v)).erase (v, u)
  have hRcard : #R = 28 := by
    rw [Finset.card_erase_of_mem hvu_mem, Finset.card_erase_of_mem huv_mem,
      Finset.offDiag_card, hT6]
  have hsplit : #(dPair Gstar Sstar u v) + #(dPair Gstar Sstar v u) +
      ∑ p ∈ R, #(dPair Gstar Sstar p.1 p.2) = 12 * #Sstar := by
    let f : V × V → ℕ := fun p ↦ #(dPair Gstar Sstar p.1 p.2)
    change f (u, v) + f (v, u) + ∑ p ∈ R, f p = 12 * #Sstar
    rw [add_assoc, Finset.add_sum_erase _ f hvu_mem, Finset.add_sum_erase _ f huv_mem, htot]
  have hRle : ∑ p ∈ R, (#(dPair Gstar Sstar p.1 p.2) + 2) ≤ ∑ _p ∈ R, D :=
    Finset.sum_le_sum fun p hp ↦ by
      have hp' := Finset.mem_offDiag.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
      exact card_dPair_add_two_le hD hΔ hord hS hSsub hsdiff hgt hNice hp'.1 hp'.2.1 hp'.2.2
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
    hRcard] at hRle
  rw [dPair_comm Sstar u v] at hsplit
  omega

/-- Unnamed claim (Section 3.3, line 1555): for distinct `u, v ∈ T*` and `s ∈ vPair G* S* u v`,
`#(dPair G* S* u v) ≤ #(rvSet G* R* (dPair G* S* u v) s)`. -/
theorem card_dPair_le_card_rvSet [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D m : ℕ} (hD : 118 ≤ D) (hΔ : G.maxDegree ≤ D) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60) (hgt : 5 * D < 2 * #S) {ordStar : Fin m ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar)
    {u v s : V} (hu : u ∈ afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar)
    (hv : v ∈ afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar) (huv : u ≠ v)
    (hs : s ∈ vPair (deleteEdgesOutside G (Sstar : Set V)) Sstar u v) :
    #(dPair (deleteEdgesOutside G (Sstar : Set V)) Sstar u v) ≤
      #(rvSet (deleteEdgesOutside G (Sstar : Set V))
        (restSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar)
        (dPair (deleteEdgesOutside G (Sstar : Set V)) Sstar u v) s) := by
  let Gstar := deleteEdgesOutside G (Sstar : Set V)
  let Tstar := afterSet Gstar Sstar ordStar
  let Rstar := restSet Gstar Sstar ordStar
  let Dset := dPair Gstar Sstar u v
  change #Dset ≤ #(rvSet Gstar Rstar Dset s)
  rcases mem_vPair.mp hs with ⟨hsS, hsu, hsv⟩
  rcases isNiceWithOrder_iff.mp hNice with ⟨hcl, hInd, hdeg, hcon⟩
  have hsT : Gstar.neighborFinset s ∩ Tstar = {u, v} :=
    neighborFinset_inter_tstar_eq_pair hu hv huv hsu hsv
      (card_neighborFinset_inter_tstar_eq_two hD hΔ hSsub hsdiff hgt hNice hsS)
  have hex : ∀ x ∈ Dset, ∃ w ∈ rvSet Gstar Rstar Dset s, Gstar.Adj w x := fun x hx ↦ by
    rcases mem_dPair.mp hx with ⟨hxS, hnxu, hnxv⟩
    obtain ⟨w, hsw, hwx⟩ := (isClique_graphPower_two_of_isIndepSet_iff hInd).mp hcl hsS hxS
      (fun h ↦ hnxu (h ▸ hsu))
    have hwNotS : w ∉ Sstar := fun hwS ↦ hInd hsS hwS hsw.ne hsw
    have hwNotT : w ∉ Tstar := fun hwT ↦ by
      have hw_in : w ∈ ({u, v} : Finset V) :=
        hsT ▸ Finset.mem_inter.mpr ⟨(Gstar.mem_neighborFinset s w).mpr hsw, hwT⟩
      rcases Finset.mem_insert.mp hw_in with rfl | hwv
      · exact hnxu hwx.symm
      · exact hnxv ((Finset.mem_singleton.mp hwv) ▸ hwx.symm)
    exact ⟨w, mem_rvSet.mpr ⟨mem_restSet.mpr ⟨hwNotS, hwNotT⟩, hsw, x, hx, hwx⟩, hwx⟩
  classical
  let f : V → V := fun x ↦ if hx : x ∈ Dset then (hex x hx).choose else s
  refine Finset.card_le_card_of_injOn f (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
  · have hx' : x ∈ Dset := Finset.mem_coe.mp hx
    exact Finset.mem_coe.mpr (by simpa [f, hx'] using (hex x hx').choose_spec.1)
  · have hx₁' : x₁ ∈ Dset := Finset.mem_coe.mp hx₁
    have hx₂' : x₂ ∈ Dset := Finset.mem_coe.mp hx₂
    simp only [f, hx₁', hx₂', ↓reduceDIte] at heq
    set w := (hex x₁ hx₁').choose
    have hwR : w ∈ Rstar := (mem_rvSet.mp (hex x₁ hx₁').choose_spec.1).1
    have hsw : Gstar.Adj s w := (mem_rvSet.mp (hex x₁ hx₁').choose_spec.1).2.1
    have hwx₁ : Gstar.Adj w x₁ := (hex x₁ hx₁').choose_spec.2
    have hwx₂ : Gstar.Adj w x₂ := heq ▸ (hex x₂ hx₂').choose_spec.2
    by_contra hne
    have hle2 : #(Gstar.neighborFinset w ∩ Sstar) ≤ 2 :=
      card_neighborFinset_inter_le_two_of_mem_restSet hdeg hcon hwR
    have h3le := three_le_card_of_mem (A := Gstar.neighborFinset w ∩ Sstar) s x₁ x₂
      (fun h ↦ (mem_dPair.mp hx₁').2.1 (h ▸ hsu)) (fun h ↦ (mem_dPair.mp hx₂').2.1 (h ▸ hsu)) hne
      (Finset.mem_inter.mpr ⟨(Gstar.mem_neighborFinset w s).mpr hsw.symm, hsS⟩)
      (Finset.mem_inter.mpr ⟨(Gstar.mem_neighborFinset w x₁).mpr hwx₁, (mem_dPair.mp hx₁').1⟩)
      (Finset.mem_inter.mpr ⟨(Gstar.mem_neighborFinset w x₂).mpr hwx₂, (mem_dPair.mp hx₂').1⟩)
    omega

private lemma card_Wxy_le_five [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Sstar Tstar Rstar Vuv V₀ : Finset V} (hGsub : G.IsSubgraphDegenerate 2)
    (hIndG : G.IsIndepSet (Sstar : Set V)) (hdisjRT : Disjoint Rstar Tstar) (hVuvS : Vuv ⊆ Sstar)
    {u v x y : V} (hu : u ∈ Tstar) (hv : v ∈ Tstar) (huv : u ≠ v) (hxy : x ≠ y)
    (hxS : x ∉ Sstar) (hyS : y ∉ Sstar) (hnxu : ¬ G.Adj x u) (hnxv : ¬ G.Adj x v)
    (hVuv_adj : ∀ s ∈ Vuv, G.Adj s u ∧ G.Adj s v ∧ G.neighborFinset s ∩ Tstar = {u, v})
    (hpart : ∀ w : V, w ∉ Sstar → w ∉ Tstar → w ∈ Rstar) :
    let Wxy := Finset.univ.filter fun w ↦
      G.Adj w x ∧ G.Adj w y ∧ (G.neighborFinset w ∩ (Vuv \ V₀)).Nonempty
    Wxy ⊆ Rstar ∧ #Wxy ≤ 5 := by
  intro Wxy
  have hWxyR : Wxy ⊆ Rstar := fun w hw ↦ by
    rcases (Finset.mem_filter.mp hw).2 with ⟨hwx, _, ⟨s, hs⟩⟩
    rcases Finset.mem_inter.mp hs with ⟨hws, hsV⟩
    have hsVuv : s ∈ Vuv := (Finset.mem_sdiff.mp hsV).1
    have hws' : G.Adj w s := (G.mem_neighborFinset w s).mp hws
    have hwNotS : w ∉ Sstar := fun hwS ↦ hIndG hwS (hVuvS hsVuv) hws'.ne hws'
    have hwNotT : w ∉ Tstar := fun hwT ↦ by
      have hw_in : w ∈ ({u, v} : Finset V) := (hVuv_adj s hsVuv).2.2 ▸
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s w).mpr hws'.symm, hwT⟩
      rcases Finset.mem_insert.mp hw_in with rfl | hwv
      · exact hnxu hwx.symm
      · exact hnxv ((Finset.mem_singleton.mp hwv) ▸ hwx.symm)
    exact hpart w hwNotS hwNotT
  refine ⟨hWxyR, ?_⟩
  by_contra! hgt5
  let B : Finset V := (Vuv \ V₀).filter fun b ↦ (G.neighborFinset b ∩ Wxy).Nonempty
  have hBS : B ⊆ Sstar := fun b hb ↦ hVuvS (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1
  have hdisjBW : Disjoint B Wxy := Finset.disjoint_left.mpr fun b hbB hbW ↦ by
    rcases (Finset.mem_filter.mp hbW).2 with ⟨_, _, ⟨s, hs⟩⟩
    have hadj := (G.mem_neighborFinset b s).mp (Finset.mem_inter.mp hs).1
    exact hIndG (hBS hbB) (hVuvS (Finset.mem_sdiff.mp (Finset.mem_inter.mp hs).2).1) hadj.ne hadj
  have hdisjBxy : Disjoint B ({x, y} : Finset V) := Finset.disjoint_right.mpr fun a ha haB ↦ by
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hxS (hBS haB)
    · exact hyS (hBS ((Finset.mem_singleton.mp ha) ▸ haB))
  have hdisjWxy : Disjoint Wxy ({x, y} : Finset V) := Finset.disjoint_right.mpr fun a ha haW ↦ by
    rcases (Finset.mem_filter.mp haW).2 with ⟨hax, hay, _⟩
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hax.ne rfl
    · exact ((Finset.mem_singleton.mp ha) ▸ hay).ne rfl
  by_cases hB2 : #B ≤ 2
  · classical
    let A : Finset V := B ∪ Wxy ∪ {x, y}
    have hAcard : #A = #B + #Wxy + 2 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjBxy, hdisjWxy⟩),
        Finset.card_union_of_disjoint hdisjBW, Finset.card_pair hxy]
    have hAedge := card_edgeFinset_induce_le_two_mul_sub_three hGsub A (by omega)
    have hexB : ∀ w ∈ Wxy, ∃ b ∈ B, G.Adj w b := fun w hw ↦ by
      rcases (Finset.mem_filter.mp hw).2 with ⟨_, _, ⟨b, hb⟩⟩
      rcases Finset.mem_inter.mp hb with ⟨hwb, hbV⟩
      have hwb' : G.Adj w b := (G.mem_neighborFinset w b).mp hwb
      exact ⟨b, Finset.mem_filter.mpr
        ⟨hbV, ⟨w, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b w).mpr hwb'.symm, hw⟩⟩⟩, hwb'⟩
    let nbr : V → Fin 3 → V := fun w i ↦
      if i = 0 then x else if i = 1 then y
      else if hw : w ∈ Wxy then (hexB w hw).choose else x
    have hnbr_adj : ∀ w ∈ Wxy, ∀ i : Fin 3, G.Adj w (nbr w i) := fun w hw i ↦ by
      fin_cases i
      · exact (Finset.mem_filter.mp hw).2.1
      · exact (Finset.mem_filter.mp hw).2.2.1
      · simpa [nbr, hw] using (hexB w hw).choose_spec.2
    have hnbr_mem : ∀ w ∈ Wxy, ∀ i : Fin 3, nbr w i ∈ A ∧ nbr w i ∉ Wxy := fun w hw i ↦ by
      fin_cases i
      · exact ⟨Finset.mem_union_right _ (Finset.mem_insert_self x {y}),
          Finset.disjoint_right.mp hdisjWxy (Finset.mem_insert_self x {y})⟩
      · exact ⟨Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)),
          Finset.disjoint_right.mp hdisjWxy
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))⟩
      · have hbB := (hexB w hw).choose_spec.1
        simpa [nbr, hw] using ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hbB),
          Finset.disjoint_left.mp hdisjBW hbB⟩
    have hnbr_inj : ∀ w ∈ Wxy, ∀ i j : Fin 3, nbr w i = nbr w j → i = j := fun w hw i j h ↦ by
      have hbB := (hexB w hw).choose_spec.1
      have h0 : nbr w 0 = x := rfl
      have h1 : nbr w 1 = y := rfl
      have h2 : nbr w 2 = (hexB w hw).choose := by simp [nbr, hw]
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hxy (h0.symm.trans (h.trans h1))).elim
      · exact (hxS (hBS ((h0.symm.trans (h.trans h2)).symm ▸ hbB))).elim
      · exact (hxy (h1.symm.trans (h.trans h0)).symm).elim
      · rfl
      · exact (hyS (hBS ((h1.symm.trans (h.trans h2)).symm ▸ hbB))).elim
      · exact (hxS (hBS ((h2.symm.trans (h.trans h0)) ▸ hbB))).elim
      · exact (hyS (hBS ((h2.symm.trans (h.trans h1)) ▸ hbB))).elim
      · rfl
    have h3W : 3 * #Wxy ≤ #(G.induce (A : Set V)).edgeFinset := by
      let P : Finset (V × Fin 3) := Wxy ×ˢ Finset.univ
      rw [show 3 * #Wxy = #P by simp [P, mul_comm]]
      refine Finset.card_le_card_of_injOn
        (fun p ↦ if hp : p.1 ∈ Wxy then
            s(⟨p.1, Finset.mem_union_left _ (Finset.mem_union_right _ hp)⟩,
              ⟨nbr p.1 p.2, (hnbr_mem p.1 hp p.2).1⟩)
          else s(⟨x, Finset.mem_union_right _ (Finset.mem_insert_self x {y})⟩,
              ⟨x, Finset.mem_union_right _ (Finset.mem_insert_self x {y})⟩))
        (fun p hp ↦ ?_) (fun p hp q hq heq ↦ ?_)
      · have hw : p.1 ∈ Wxy := (Finset.mem_product.mp (Finset.mem_coe.mp hp)).1
        exact Finset.mem_coe.mpr (by simpa [hw] using hnbr_adj p.1 hw p.2)
      · have hpw : p.1 ∈ Wxy := (Finset.mem_product.mp (Finset.mem_coe.mp hp)).1
        have hqw : q.1 ∈ Wxy := (Finset.mem_product.mp (Finset.mem_coe.mp hq)).1
        simp only [hpw, hqw, ↓reduceDIte] at heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · have h1' : p.1 = q.1 := Subtype.mk.inj h1
          have h2' : nbr p.1 p.2 = nbr q.1 q.2 := Subtype.mk.inj h2
          rw [← h1'] at h2'
          exact Prod.ext h1' (hnbr_inj p.1 hpw p.2 q.2 h2')
        · exact ((hnbr_mem q.1 hqw q.2).2 (Subtype.mk.inj h1 ▸ hpw)).elim
    omega
  · have hB3 : 3 ≤ #B := by omega
    let K : Finset V := ({x, y} ∪ {u, v}) ∪ (B ∪ Wxy)
    obtain ⟨a, ha_deg⟩ := (isSubgraphDegenerate_iff_forall_induce.mp hGsub) K
      ⟨x, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self x {y}))⟩
    have hdeg_eq : (G.induce (K : Set V)).degree a = #(G.neighborFinset a.1 ∩ K) := by
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun b _ ↦ b.1)
        (fun b hb ↦ Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset a.1 b.1).mpr (((G.induce _).mem_neighborFinset a b).mp hb), b.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun b hb ↦
          ⟨⟨b, (Finset.mem_inter.mp hb).2⟩,
            ((G.induce _).mem_neighborFinset a ⟨b, (Finset.mem_inter.mp hb).2⟩).mpr
              ((G.mem_neighborFinset a.1 b).mp (Finset.mem_inter.mp hb).1), rfl⟩
    have hge3 : 3 ≤ #(G.neighborFinset a.1 ∩ K) := by
      have haK : a.1 ∈ K := Finset.mem_coe.mp a.2
      simp only [K, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at haK
      rcases haK with ((hax | hay) | (hau | hav)) | (haB | haW)
      · exact (by omega : 3 ≤ #Wxy).trans (Finset.card_le_card fun w hw ↦ Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset a.1 w).mpr (hax ▸ (Finset.mem_filter.mp hw).2.1.symm),
            Finset.mem_union_right _ (Finset.mem_union_right _ hw)⟩)
      · exact (by omega : 3 ≤ #Wxy).trans (Finset.card_le_card fun w hw ↦ Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset a.1 w).mpr (hay ▸ (Finset.mem_filter.mp hw).2.2.1.symm),
            Finset.mem_union_right _ (Finset.mem_union_right _ hw)⟩)
      · exact hB3.trans (Finset.card_le_card fun b hb ↦ Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset a.1 b).mpr
              (hau ▸ (hVuv_adj b (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1).1.symm),
            Finset.mem_union_right _ (Finset.mem_union_left _ hb)⟩)
      · exact hB3.trans (Finset.card_le_card fun b hb ↦ Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset a.1 b).mpr
              (hav ▸ (hVuv_adj b (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1).2.1.symm),
            Finset.mem_union_right _ (Finset.mem_union_left _ hb)⟩)
      · obtain ⟨w, hw⟩ := (Finset.mem_filter.mp haB).2
        rcases Finset.mem_inter.mp hw with ⟨haw, hwW⟩
        have haVuv : a.1 ∈ Vuv := (Finset.mem_sdiff.mp (Finset.mem_filter.mp haB).1).1
        exact three_le_card_of_mem w u v
          (fun h ↦ Finset.disjoint_left.mp hdisjRT (hWxyR hwW) (h ▸ hu))
          (fun h ↦ Finset.disjoint_left.mp hdisjRT (hWxyR hwW) (h ▸ hv)) huv
          (Finset.mem_inter.mpr ⟨haw, Finset.mem_union_right _ (Finset.mem_union_right _ hwW)⟩)
          (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a.1 u).mpr (hVuv_adj a.1 haVuv).1,
            Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self u {v}))⟩)
          (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a.1 v).mpr (hVuv_adj a.1 haVuv).2.1,
            Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))⟩)
      · rcases (Finset.mem_filter.mp haW).2 with ⟨hax, hay, ⟨b, hb⟩⟩
        rcases Finset.mem_inter.mp hb with ⟨hab, hbV⟩
        have hab' : G.Adj a.1 b := (G.mem_neighborFinset a.1 b).mp hab
        have hbB : b ∈ B := Finset.mem_filter.mpr
          ⟨hbV, ⟨a.1, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b a.1).mpr hab'.symm, haW⟩⟩⟩
        exact three_le_card_of_mem b x y
          (fun h ↦ hxS (hBS (h ▸ hbB))) (fun h ↦ hyS (hBS (h ▸ hbB))) hxy
          (Finset.mem_inter.mpr ⟨hab, Finset.mem_union_right _ (Finset.mem_union_left _ hbB)⟩)
          (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a.1 x).mpr hax,
            Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self x {y}))⟩)
          (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a.1 y).mpr hay,
            Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))⟩)
    omega

/-- Claim `\label{size of S(ij)}`: for `D ≥ squareCliqueThreshold` and distinct `u, v ∈ T*`,
`#(sPair G S S* u v) + #(dPair G* S* u v) + 2 ≤ D`. -/
theorem card_sPair_add_card_dPair_add_two_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D n m : ℕ} (hD : squareCliqueThreshold ≤ D) (hΔ : G.maxDegree ≤ D)
    {ord : Fin n ≃ V} (hord : IsLaterDegeneracyOrdering G 2 ord) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hS : (G.graphPower 2).IsClique (S : Set V)) (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60)
    (hgt : 5 * D < 2 * #S) {ordStar : Fin m ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar)
    {Wcy : Finset V} (hWcy_card : #Wcy ≤ 60)
    (hWcy : ∀ w ∈ restSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar,
      ∀ v₁ ∈ Sstar, ∀ v₂ ∈ Sstar, v₁ ≠ v₂ → G.Adj w v₁ → G.Adj w v₂ →
        ∀ z ∈ S \ Sstar, G.Adj w z → w ∈ Wcy)
    {u v : V} (hu : u ∈ afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar)
    (hv : v ∈ afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar) (huv : u ≠ v) :
    #(sPair G S Sstar u v) + #(dPair (deleteEdgesOutside G (Sstar : Set V)) Sstar u v) + 2 ≤ D := by
  let Gstar := deleteEdgesOutside G (Sstar : Set V)
  let Tstar := afterSet Gstar Sstar ordStar
  let Rstar := restSet Gstar Sstar ordStar
  let Dset := dPair Gstar Sstar u v
  let Vuv := vPair Gstar Sstar u v
  change #(sPair G S Sstar u v) + #Dset + 2 ≤ D
  have hD_val : 3292872 ≤ D := squareCliqueThreshold_eq ▸ hD
  have hD14 : 14318 ≤ D := by omega
  have hSstar_bds := two_mul_card_Sstar_bounds (by omega) hΔ hSsub hsdiff hgt hNice
  have hT6 : #Tstar = 6 :=
    (hstar_connected_and_card_eq_six hD14 hΔ hord hS hSsub hsdiff hgt hNice).2
  have hd_le : #Dset + 2 ≤ D :=
    card_dPair_add_two_le hD14 hΔ hord hS hSsub hsdiff hgt hNice hu hv huv
  have hd_ge : 6 * #Sstar + 28 ≤ #Dset + 14 * D :=
    card_dPair_lower_bound hD14 hΔ hord hS hSsub hsdiff hgt hNice hu hv huv
  by_contra! hgt_D
  obtain ⟨Z, hZsub, hZcard⟩ := Finset.exists_subset_card_eq (s := sPair G S Sstar u v)
    (n := D - 1 - #Dset) (by omega)
  have hZle : #Z ≤ 328 := by omega
  rcases isNiceWithOrder_iff.mp hNice with ⟨_, hIndStar, hdegStar, hconStar⟩
  have hIndG : G.IsIndepSet (Sstar : Set V) := fun _ ha _ hb hne hadj ↦
    hIndStar ha hb hne (deleteEdgesOutside_adj.mpr ⟨hadj, Or.inl ha⟩)
  have hRstar_deg2 : ∀ w ∈ Rstar, #(G.neighborFinset w ∩ Sstar) ≤ 2 := fun w hw ↦ by
    rw [← neighborFinset_deleteEdgesOutside_inter_eq G Sstar w]
    exact card_neighborFinset_inter_le_two_of_mem_restSet hdegStar hconStar hw
  have hVuv_adj : ∀ s ∈ Vuv, G.Adj s u ∧ G.Adj s v ∧ G.neighborFinset s ∩ Tstar = {u, v} := by
    intro s hs; rcases mem_vPair.mp hs with ⟨hsS, hsu, hsv⟩
    have hsuG := deleteEdgesOutside_le hsu; have hsvG := deleteEdgesOutside_le hsv
    exact ⟨hsuG, hsvG, neighborFinset_inter_tstar_eq_pair hu hv huv hsuG hsvG
      (card_G_neighborFinset_inter_tstar_eq_two (by omega) hΔ hSsub hsdiff hgt hNice hsS)⟩
  let V₀ : Finset V := Vuv.filter fun s ↦ (G.neighborFinset s ∩ Z).Nonempty
  have hV₀_le : #V₀ ≤ 2 * #Z := by
    have hcov : V₀ ⊆ Z.biUnion fun z ↦ G.neighborFinset z ∩ Vuv := fun s hs ↦ by
      rcases Finset.mem_filter.mp hs with ⟨hsV, ⟨z, hz⟩⟩
      rcases Finset.mem_inter.mp hz with ⟨hsz, hzZ⟩
      exact Finset.mem_biUnion.mpr ⟨z, hzZ, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset z s).mpr ((G.mem_neighborFinset s z).mp hsz).symm, hsV⟩⟩
    refine (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ z ∈ Z, #(G.neighborFinset z ∩ Vuv)
        ≤ ∑ _z ∈ Z, 2 := Finset.sum_le_sum fun z hz ↦ by
          rcases mem_sPair.mp (hZsub hz) with ⟨_, hzNotS, hzu, hzv, _, _⟩
          by_cases hzT : z ∈ Tstar
          · have hemp : G.neighborFinset z ∩ Vuv = ∅ :=
              Finset.eq_empty_iff_forall_notMem.mpr fun s hs ↦ by
                rcases Finset.mem_inter.mp hs with ⟨hzs, hsV⟩
                have hz_in : z ∈ ({u, v} : Finset V) := (hVuv_adj s hsV).2.2 ▸
                  Finset.mem_inter.mpr
                    ⟨(G.mem_neighborFinset s z).mpr ((G.mem_neighborFinset z s).mp hzs).symm, hzT⟩
                rcases Finset.mem_insert.mp hz_in with rfl | hzv'
                · exact hzu rfl
                · exact hzv (Finset.mem_singleton.mp hzv')
            simp [hemp]
          · exact (Finset.card_le_card (Finset.inter_subset_inter_left fun s hs ↦
              (mem_vPair.mp hs).1)).trans (hRstar_deg2 z (mem_restSet.mpr ⟨hzNotS, hzT⟩))
      _ = 2 * #Z := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  let V₁ : Finset V := Vuv.filter fun s ↦ (G.neighborFinset s ∩ (Wcy ∩ Rstar)).Nonempty
  have hV₁_le : #V₁ ≤ 2 * #Wcy := by
    have hcov : V₁ ⊆ (Wcy ∩ Rstar).biUnion fun w ↦ G.neighborFinset w ∩ Sstar := fun s hs ↦ by
      rcases Finset.mem_filter.mp hs with ⟨hsV, ⟨w, hw⟩⟩
      rcases Finset.mem_inter.mp hw with ⟨hsw, hwWR⟩
      exact Finset.mem_biUnion.mpr ⟨w, hwWR, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset w s).mpr ((G.mem_neighborFinset s w).mp hsw).symm,
          (mem_vPair.mp hsV).1⟩⟩
    refine (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ w ∈ Wcy ∩ Rstar, #(G.neighborFinset w ∩ Sstar)
        ≤ ∑ _w ∈ Wcy ∩ Rstar, 2 := Finset.sum_le_sum fun w hw ↦
          hRstar_deg2 w (Finset.mem_inter.mp hw).2
      _ = 2 * #(Wcy ∩ Rstar) := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ 2 * #Wcy := Nat.mul_le_mul_left 2 (Finset.card_le_card Finset.inter_subset_left)
  let Wpair : Finset V → Finset V := fun p ↦
    Finset.univ.filter fun w ↦ (∀ z ∈ p, G.Adj w z) ∧ (G.neighborFinset w ∩ (Vuv \ V₀)).Nonempty
  have hWpair : ∀ p ∈ Z.powersetCard 2, Wpair p ⊆ Rstar ∧ #(Wpair p) ≤ 5 := fun p hp ↦ by
    rcases Finset.mem_powersetCard.mp hp with ⟨hpZ, hp2⟩
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hp2
    rcases mem_sPair.mp (hZsub (hpZ (Finset.mem_insert_self x {y}))) with
      ⟨_, hxNotS, _, _, hnxu, hnxv⟩
    rcases mem_sPair.mp (hZsub (hpZ (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))) with
      ⟨_, hyNotS, _, _, _, _⟩
    have heq : Wpair {x, y} = Finset.univ.filter fun w ↦
        G.Adj w x ∧ G.Adj w y ∧ (G.neighborFinset w ∩ (Vuv \ V₀)).Nonempty := by
      ext w; simp [Wpair, and_assoc]
    rw [heq]
    exact card_Wxy_le_five hord.isDegenerate.isSubgraphDegenerate hIndG disjoint_restSet_afterSet
      (fun s hs ↦ (mem_vPair.mp hs).1) hu hv huv hxy hxNotS hyNotS hnxu hnxv hVuv_adj
      (fun w h1 h2 ↦ mem_restSet.mpr ⟨h1, h2⟩)
  let Wall : Finset V := (Z.powersetCard 2).biUnion Wpair
  have hWall_sub : Wall ⊆ Rstar := Finset.biUnion_subset.mpr fun p hp ↦ (hWpair p hp).1
  have hWall_le : #Wall ≤ 5 * Nat.choose (#Z) 2 := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ p ∈ Z.powersetCard 2, #(Wpair p)
        ≤ ∑ _p ∈ Z.powersetCard 2, 5 := Finset.sum_le_sum fun p hp ↦ (hWpair p hp).2
      _ = 5 * #(Z.powersetCard 2) := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ = 5 * Nat.choose (#Z) 2 := by rw [Finset.card_powersetCard]
  let Q : Finset V := (Vuv \ V₀).filter fun s ↦
    ∃ w ∈ G.neighborFinset s \ {u, v}, 2 ≤ #(G.neighborFinset w ∩ Z)
  have hQ_le : #Q ≤ 10 * Nat.choose (#Z) 2 := by
    have hcov : Q ⊆ Wall.biUnion fun w ↦ G.neighborFinset w ∩ Sstar := fun s hs ↦ by
      rcases Finset.mem_filter.mp hs with ⟨hsV0, ⟨w, hwN, hwZ2⟩⟩
      obtain ⟨p, hpSub, hp2⟩ := Finset.exists_subset_card_eq hwZ2
      have hsw : G.Adj s w := (G.mem_neighborFinset s w).mp (Finset.mem_sdiff.mp hwN).1
      have hwWall : w ∈ Wall := Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_powersetCard.mpr ⟨hpSub.trans Finset.inter_subset_right, hp2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ w,
          fun z hz ↦ (G.mem_neighborFinset w z).mp (Finset.mem_inter.mp (hpSub hz)).1,
          ⟨s, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w s).mpr hsw.symm, hsV0⟩⟩⟩⟩
      exact Finset.mem_biUnion.mpr ⟨w, hwWall, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset w s).mpr hsw.symm, (mem_vPair.mp (Finset.mem_sdiff.mp hsV0).1).1⟩⟩
    refine (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ w ∈ Wall, #(G.neighborFinset w ∩ Sstar)
        ≤ ∑ _w ∈ Wall, 2 := Finset.sum_le_sum fun w hw ↦ hRstar_deg2 w (hWall_sub hw)
      _ = 2 * #Wall := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ 10 * Nat.choose (#Z) 2 := by omega
  have hVuv_gt : D < 6 * #Vuv + 12000 := by
    let u' : {x // x ∈ Tstar} := ⟨u, hu⟩
    let v' : {x // x ∈ Tstar} := ⟨v, hv⟩
    have huv' : u' ≠ v' := fun h ↦ huv (congrArg Subtype.val h)
    have hAux := hstar_isSquareAuxMultigraph (by omega) hΔ hSsub hsdiff hgt hNice
    have hedge := hstar_edgeCount (by omega) hΔ hSsub hsdiff hgt hNice
    have htop := hstar_underlying_eq_top hD14 hΔ hord hS hSsub hsdiff hgt hNice
    have h := lt_six_mul_mult_add_of_underlying_eq_top hAux ((Fintype.card_coe _).trans hT6) htop
      (by omega) (by omega) huv'
    rwa [auxMultigraph_mult_eq huv'] at h
  have hchoose_le : Nat.choose (#Z) 2 ≤ 53628 :=
    (Nat.choose_le_choose 2 hZle).trans (by rw [Nat.choose_two_right])
  have hrem_ne : (Vuv \ (V₀ ∪ V₁ ∪ Q)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hle := (Finset.card_le_card hemp).trans <|
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    omega
  obtain ⟨s, hsRem⟩ := hrem_ne
  rcases Finset.mem_sdiff.mp hsRem with ⟨hsVuv, hsNotBad⟩
  have hsNotV₀ : s ∉ V₀ := fun h ↦ hsNotBad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hsNotV₁ : s ∉ V₁ := fun h ↦ hsNotBad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hsNotQ : s ∉ Q := fun h ↦ hsNotBad (Finset.mem_union_right _ h)
  have hsS : s ∈ Sstar := (mem_vPair.mp hsVuv).1
  let Rv : Finset V := rvSet Gstar Rstar Dset s
  have hRv_ge : #Dset ≤ #Rv :=
    card_dPair_le_card_rvSet (by omega) hΔ hSsub hsdiff hgt hNice hu hv huv hsVuv
  let Wz : Finset V := G.neighborFinset s \ (Rv ∪ {u, v})
  have hexW : ∀ z ∈ Z, ∃ w ∈ Wz, G.Adj w z := fun z hz ↦ by
    rcases mem_sPair.mp (hZsub hz) with ⟨hzS, hzNotS, _, _, hnzu, hnzv⟩
    have hnsz : ¬ G.Adj s z := fun hadj ↦ hsNotV₀ <| Finset.mem_filter.mpr
      ⟨hsVuv, ⟨z, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s z).mpr hadj, hz⟩⟩⟩
    obtain ⟨w, hsw, hwz⟩ := (graphPower_two_adj_iff.mp
      (hS (hSsub hsS) hzS (fun h ↦ hzNotS (h ▸ hsS)))).2.resolve_left hnsz
    have hwu : w ≠ u := fun h ↦ hnzu (h ▸ hwz.symm)
    have hwv : w ≠ v := fun h ↦ hnzv (h ▸ hwz.symm)
    have hwNotS : w ∉ Sstar := fun hwS ↦ hIndG hsS hwS hsw.ne hsw
    have hwNotT : w ∉ Tstar := fun hwT ↦ by
      have hw_in : w ∈ ({u, v} : Finset V) := (hVuv_adj s hsVuv).2.2 ▸
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s w).mpr hsw, hwT⟩
      rcases Finset.mem_insert.mp hw_in with rfl | hwv'
      · exact hwu rfl
      · exact hwv (Finset.mem_singleton.mp hwv')
    have hwR : w ∈ Rstar := mem_restSet.mpr ⟨hwNotS, hwNotT⟩
    have hwNotRv : w ∉ Rv := fun hwRv ↦ by
      rcases (mem_rvSet.mp hwRv).2.2 with ⟨s', hs'D, hws'⟩
      have hwWcy : w ∈ Wcy := hWcy w hwR s hsS s' (mem_dPair.mp hs'D).1
        (fun h ↦ (mem_dPair.mp hs'D).2.1 (h ▸ (mem_vPair.mp hsVuv).2.1))
        hsw.symm (deleteEdgesOutside_le hws') z (Finset.mem_sdiff.mpr ⟨hzS, hzNotS⟩) hwz
      exact hsNotV₁ (Finset.mem_filter.mpr ⟨hsVuv, ⟨w, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset s w).mpr hsw, Finset.mem_inter.mpr ⟨hwWcy, hwR⟩⟩⟩⟩)
    exact ⟨w, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset s w).mpr hsw,
      fun hm ↦ (Finset.mem_union.mp hm).elim hwNotRv (by simp [hwu, hwv])⟩, hwz⟩
  classical
  let f : V → V := fun z ↦ if hz : z ∈ Z then (hexW z hz).choose else s
  have hZ_le_Wz : #Z ≤ #Wz := by
    refine Finset.card_le_card_of_injOn f (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ heq ↦ ?_)
    · have hz' : z ∈ Z := Finset.mem_coe.mp hz
      exact Finset.mem_coe.mpr (by simpa [f, hz'] using (hexW z hz').choose_spec.1)
    · have hz₁' : z₁ ∈ Z := Finset.mem_coe.mp hz₁
      have hz₂' : z₂ ∈ Z := Finset.mem_coe.mp hz₂
      simp only [f, hz₁', hz₂', ↓reduceDIte] at heq
      by_contra hne
      set w := (hexW z₁ hz₁').choose
      have hwWz : w ∈ Wz := (hexW z₁ hz₁').choose_spec.1
      have hwN : w ∈ G.neighborFinset s \ {u, v} := Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hwWz).1,
          fun hm ↦ (Finset.mem_sdiff.mp hwWz).2 (Finset.mem_union_right Rv hm)⟩
      have h2le := two_le_card_of_mem (A := G.neighborFinset w ∩ Z) z₁ z₂ hne
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w z₁).mpr (hexW z₁ hz₁').choose_spec.2, hz₁'⟩)
        (Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset w z₂).mpr (heq ▸ (hexW z₂ hz₂').choose_spec.2), hz₂'⟩)
      exact hsNotQ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hsVuv, hsNotV₀⟩, w, hwN, h2le⟩)
  have hsubN : Rv ∪ {u, v} ⊆ G.neighborFinset s := Finset.union_subset
    (fun w hw ↦ (G.mem_neighborFinset s w).mpr (deleteEdgesOutside_le (mem_rvSet.mp hw).2.1))
    (fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact (G.mem_neighborFinset s w).mpr (hVuv_adj s hsVuv).1
      · exact (Finset.mem_singleton.mp hw) ▸ (G.mem_neighborFinset s v).mpr (hVuv_adj s hsVuv).2.1)
  have hdisjRv : Disjoint Rv ({u, v} : Finset V) := Finset.disjoint_right.mpr fun w hw hwRv ↦ by
    have hwR : w ∈ Rstar := (mem_rvSet.mp hwRv).1
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Finset.disjoint_left.mp disjoint_restSet_afterSet hwR hu
    · exact Finset.disjoint_left.mp disjoint_restSet_afterSet hwR
        ((Finset.mem_singleton.mp hw) ▸ hv)
  have hpartN := Finset.card_sdiff_add_card_eq_card hsubN
  rw [Finset.card_union_of_disjoint hdisjRv, Finset.card_pair huv,
    card_neighborFinset_eq_degree] at hpartN
  have hds : G.degree s ≤ D := (G.degree_le_maxDegree s).trans hΔ
  change #Wz + (#Rv + 2) = G.degree s at hpartN
  omega

end SetsAndBounds

/-! ### Part C: Counting Identity, Eq. `\eqref{counting}`, and Eq. `\eqref{equa:mainineq}` -/

section CountingInequality

variable {V : Type*}

/-- The count $\alpha_i = |\{u \in U : |N_G(u) \cap T^*| = i\}|$. -/
def alphaCount [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S Tstar : Finset V) (i : ℕ) : ℕ :=
  #((uSet S Tstar).filter fun u ↦ #(G.neighborFinset u ∩ Tstar) = i)
/-- Unfolding equation for `alphaCount`. -/
theorem alphaCount_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S Tstar : Finset V) (i : ℕ) :
    alphaCount G S Tstar i = #((uSet S Tstar).filter fun u ↦ #(G.neighborFinset u ∩ Tstar) = i) :=
  by rfl

/-- The count $\beta_i = |\{w \in W : |N_G(w) \cap T^*| = i + 1\}|$. -/
def betaCount [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S Rstar Tstar : Finset V) (i : ℕ) : ℕ :=
  #((wSet S Rstar).filter fun w ↦ #(G.neighborFinset w ∩ Tstar) = i + 1)
/-- Unfolding equation for `betaCount`. -/
theorem betaCount_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S Rstar Tstar : Finset V) (i : ℕ) :
    betaCount G S Rstar Tstar i =
      #((wSet S Rstar).filter fun w ↦ #(G.neighborFinset w ∩ Tstar) = i + 1) := by rfl

/-- By Claim `\label{claim:UW}`, no vertex of `U = S ∩ T*` has degree `1` in `T*`, so `α₁ = 0`. -/
theorem alphaCount_one_eq_zero [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D n m : ℕ} (hD : 14318 ≤ D) (hΔ : G.maxDegree ≤ D) {ord : Fin n ≃ V}
    (hord : IsLaterDegeneracyOrdering G 2 ord) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hS : (G.graphPower 2).IsClique (S : Set V)) (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60)
    (hgt : 5 * D < 2 * #S) {ordStar : Fin m ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar) :
    alphaCount G S (afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar) 1 = 0 := by
  rw [alphaCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u hu h1
  have hge := (card_neighborFinset_inter_tstar_bounds_of_mem_uSet hD hΔ hord hS hSsub hsdiff hgt
    hNice hu).1
  omega

private lemma sum_fiber_Icc_five {α : Type*} (A : Finset α) (idx : α → ℕ)
    (hmap : ∀ a ∈ A, idx a ∈ Finset.Icc 1 5) (wt : ℕ → ℕ) :
    ∑ a ∈ A, wt (idx a) =
      #(A.filter fun a ↦ idx a = 1) * wt 1 + #(A.filter fun a ↦ idx a = 2) * wt 2 +
      #(A.filter fun a ↦ idx a = 3) * wt 3 + #(A.filter fun a ↦ idx a = 4) * wt 4 +
      #(A.filter fun a ↦ idx a = 5) * wt 5 := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := A) (t := Finset.Icc 1 5) (g := idx)
    (f := fun a ↦ wt (idx a)) hmap]
  have hterm : ∀ i ∈ Finset.Icc 1 5,
      ∑ a ∈ A.filter (fun a ↦ idx a = i), wt (idx a) = #(A.filter fun a ↦ idx a = i) * wt i := by
    intro i _
    calc ∑ a ∈ A.filter (fun a ↦ idx a = i), wt (idx a)
        = ∑ _a ∈ A.filter (fun a ↦ idx a = i), wt i :=
          Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
      _ = #(A.filter fun a ↦ idx a = i) * wt i := by rw [Finset.sum_const, smul_eq_mul]
  rw [Finset.sum_congr rfl hterm, show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  omega

private lemma betaCount_eq_filter_sub [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S Rstar Tstar : Finset V) {i : ℕ} (hi : 1 ≤ i) :
    #((wSet S Rstar).filter fun w ↦ #(G.neighborFinset w ∩ Tstar) - 1 = i) =
      betaCount G S Rstar Tstar i := by
  rw [betaCount_def]; congr 1; ext w; simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦ by omega

private lemma sdiff_eq_uSet_union_wSet [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {S Sstar : Finset V} [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj] {m : ℕ}
    (ordStar : Fin m ≃ V) :
    let Gstar := deleteEdgesOutside G (Sstar : Set V)
    S \ Sstar = uSet S (afterSet Gstar Sstar ordStar) ∪ wSet S (restSet Gstar Sstar ordStar) := by
  intro Gstar; ext v
  simp only [Finset.mem_sdiff, Finset.mem_union, mem_uSet, mem_wSet, mem_restSet]
  refine ⟨fun ⟨hvS, hvNotS⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨hvS, hvT⟩ ↦
      ⟨hvS, Finset.disjoint_right.mp disjoint_afterSet_self hvT⟩)
    (fun ⟨hvS, hvNotS, _⟩ ↦ ⟨hvS, hvNotS⟩)⟩
  by_cases hvT : v ∈ afterSet Gstar Sstar ordStar
  · exact Or.inl ⟨hvS, hvT⟩
  · exact Or.inr ⟨hvS, hvNotS, hvT⟩

/-- Counting `\label{count-spade}`: the ordered double sum of `#(sPair G S S* u v)` over distinct
`u, v ∈ T*` equals `2 * (6 * (α₁ + β₁) + 3 * (α₂ + β₂) + (α₃ + β₃))`. -/
theorem sum_card_sPair_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D n m : ℕ} (hD : 14318 ≤ D) (hΔ : G.maxDegree ≤ D) {ord : Fin n ≃ V}
    (hord : IsLaterDegeneracyOrdering G 2 ord) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hS : (G.graphPower 2).IsClique (S : Set V)) (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60)
    (hgt : 5 * D < 2 * #S) {ordStar : Fin m ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar) :
    let Gstar := deleteEdgesOutside G (Sstar : Set V)
    let Tstar := afterSet Gstar Sstar ordStar
    let Rstar := restSet Gstar Sstar ordStar
    ∑ u ∈ Tstar, ∑ v ∈ Tstar.erase u, #(sPair G S Sstar u v) =
      2 * (6 * (alphaCount G S Tstar 1 + betaCount G S Rstar Tstar 1) +
        3 * (alphaCount G S Tstar 2 + betaCount G S Rstar Tstar 2) +
        (alphaCount G S Tstar 3 + betaCount G S Rstar Tstar 3)) := by
  intro Gstar Tstar Rstar
  have hT6 : #Tstar = 6 :=
    (hstar_connected_and_card_eq_six hD hΔ hord hS hSsub hsdiff hgt hNice).2
  let wt : ℕ → ℕ := fun i ↦ (5 - i) * (5 - i) - (5 - i)
  have hstep1 : ∑ u ∈ Tstar, ∑ v ∈ Tstar.erase u, #(sPair G S Sstar u v) =
      ∑ s ∈ S \ Sstar, #((Tstar.filter fun t ↦ t ≠ s ∧ ¬ G.Adj s t).offDiag) := by
    rw [← sum_offDiag_eq Tstar (fun u v ↦ #(sPair G S Sstar u v))]
    calc ∑ p ∈ Tstar.offDiag, #(sPair G S Sstar p.1 p.2)
        = ∑ p ∈ Tstar.offDiag, ∑ s ∈ S \ Sstar,
            if s ≠ p.1 ∧ s ≠ p.2 ∧ ¬ G.Adj s p.1 ∧ ¬ G.Adj s p.2 then 1 else 0 :=
          Finset.sum_congr rfl fun p _ ↦ by
            rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext s
            simp only [mem_sPair, Finset.mem_filter, Finset.mem_sdiff]; tauto
      _ = ∑ s ∈ S \ Sstar, ∑ p ∈ Tstar.offDiag,
            if s ≠ p.1 ∧ s ≠ p.2 ∧ ¬ G.Adj s p.1 ∧ ¬ G.Adj s p.2 then 1 else 0 := Finset.sum_comm
      _ = ∑ s ∈ S \ Sstar, #((Tstar.filter fun t ↦ t ≠ s ∧ ¬ G.Adj s t).offDiag) :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_offDiag]
            exact ⟨fun ⟨⟨ha, hb, hab⟩, hsa, hsb, hna, hnb⟩ ↦
                ⟨⟨ha, hsa.symm, hna⟩, ⟨hb, hsb.symm, hnb⟩, hab⟩,
              fun ⟨⟨ha, has, hna⟩, ⟨hb, hbs, hnb⟩, hab⟩ ↦
                ⟨⟨ha, hb, hab⟩, has.symm, hbs.symm, hna, hnb⟩⟩
  have hdisjUW : Disjoint (uSet S Tstar) (wSet S Rstar) :=
    disjoint_restSet_afterSet.symm.mono Finset.inter_subset_right Finset.inter_subset_right
  rw [hstep1, sdiff_eq_uSet_union_wSet G ordStar, Finset.sum_union hdisjUW]
  have hUsum : ∑ u ∈ uSet S Tstar, #((Tstar.filter fun t ↦ t ≠ u ∧ ¬ G.Adj u t).offDiag) =
      ∑ u ∈ uSet S Tstar, wt (#(G.neighborFinset u ∩ Tstar)) :=
    Finset.sum_congr rfl fun u hu ↦ by
      rw [Finset.offDiag_card]
      have hpart := Finset.card_filter_add_card_filter_not (s := Tstar.erase u)
        (p := fun t ↦ G.Adj u t)
      have h1 : (Tstar.erase u).filter (fun t ↦ G.Adj u t) = G.neighborFinset u ∩ Tstar := by
        ext t; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, mem_neighborFinset]
        exact ⟨fun ⟨⟨_, htT⟩, hut⟩ ↦ ⟨hut, htT⟩, fun ⟨hut, htT⟩ ↦ ⟨⟨hut.ne.symm, htT⟩, hut⟩⟩
      have h2 : (Tstar.erase u).filter (fun t ↦ ¬ G.Adj u t) =
          Tstar.filter fun t ↦ t ≠ u ∧ ¬ G.Adj u t := by
        ext t; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [h1, h2, Finset.card_erase_of_mem (mem_uSet.mp hu).2, hT6] at hpart
      rw [show #(Tstar.filter fun t ↦ t ≠ u ∧ ¬ G.Adj u t) =
        5 - #(G.neighborFinset u ∩ Tstar) by omega]
  have hWsum : ∑ w ∈ wSet S Rstar, #((Tstar.filter fun t ↦ t ≠ w ∧ ¬ G.Adj w t).offDiag) =
      ∑ w ∈ wSet S Rstar, wt (#(G.neighborFinset w ∩ Tstar) - 1) :=
    Finset.sum_congr rfl fun w hw ↦ by
      rw [Finset.offDiag_card]
      have hwNotT : w ∉ Tstar :=
        Finset.disjoint_left.mp disjoint_restSet_afterSet (mem_wSet.mp hw).2
      have hge2 : 2 ≤ #(G.neighborFinset w ∩ Tstar) :=
        (card_neighborFinset_inter_tstar_bounds_of_mem_wSet hD hΔ hord hS hSsub hsdiff hgt
          hNice hw).1
      have hpart := Finset.card_filter_add_card_filter_not (s := Tstar) (p := fun t ↦ G.Adj w t)
      have h1 : Tstar.filter (fun t ↦ G.Adj w t) = G.neighborFinset w ∩ Tstar := by
        ext t; simp [mem_neighborFinset, and_comm]
      have h2 : Tstar.filter (fun t ↦ ¬ G.Adj w t) =
          Tstar.filter fun t ↦ t ≠ w ∧ ¬ G.Adj w t := by
        ext t; simp only [Finset.mem_filter]
        exact ⟨fun ⟨htT, hnt⟩ ↦ ⟨htT, fun h ↦ hwNotT (h ▸ htT), hnt⟩,
          fun ⟨htT, _, hnt⟩ ↦ ⟨htT, hnt⟩⟩
      rw [h1, h2, hT6] at hpart
      rw [show #(Tstar.filter fun t ↦ t ≠ w ∧ ¬ G.Adj w t) =
        5 - (#(G.neighborFinset w ∩ Tstar) - 1) by omega]
  rw [hUsum, hWsum,
    sum_fiber_Icc_five (uSet S Tstar) (fun u ↦ #(G.neighborFinset u ∩ Tstar)) (fun u hu ↦ by
      have hb : 2 ≤ #(G.neighborFinset u ∩ Tstar) ∧ #(G.neighborFinset u ∩ Tstar) ≤ 5 :=
        card_neighborFinset_inter_tstar_bounds_of_mem_uSet hD hΔ hord hS hSsub hsdiff hgt hNice hu
      exact Finset.mem_Icc.mpr ⟨by omega, hb.2⟩) wt,
    sum_fiber_Icc_five (wSet S Rstar) (fun w ↦ #(G.neighborFinset w ∩ Tstar) - 1) (fun w hw ↦ by
      have hb : 2 ≤ #(G.neighborFinset w ∩ Tstar) ∧ #(G.neighborFinset w ∩ Tstar) ≤ 6 :=
        card_neighborFinset_inter_tstar_bounds_of_mem_wSet hD hΔ hord hS hSsub hsdiff hgt hNice hw
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩) wt]
  simp only [betaCount_eq_filter_sub G S Rstar Tstar (i := 1) (by omega),
    betaCount_eq_filter_sub G S Rstar Tstar (i := 2) (by omega),
    betaCount_eq_filter_sub G S Rstar Tstar (i := 3) (by omega),
    betaCount_eq_filter_sub G S Rstar Tstar (i := 4) (by omega),
    betaCount_eq_filter_sub G S Rstar Tstar (i := 5) (by omega), ← alphaCount_def, wt]
  omega

/-- Equations `\eqref{counting}` and `\eqref{equa:mainineq}`: for `D ≥ squareCliqueThreshold`,
`30 < 3 * (α₂ + β₂) + 5 * (α₃ + β₃) + 6 * (α₄ + β₄ + α₅ + β₅)`. -/
theorem weighted_count_gt_thirty [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D n m : ℕ} (hD : squareCliqueThreshold ≤ D) (hΔ : G.maxDegree ≤ D)
    {ord : Fin n ≃ V} (hord : IsLaterDegeneracyOrdering G 2 ord) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hS : (G.graphPower 2).IsClique (S : Set V)) (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60)
    (hgt : 5 * D < 2 * #S) {ordStar : Fin m ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar)
    {Wcy : Finset V} (hWcy_card : #Wcy ≤ 60)
    (hWcy : ∀ w ∈ restSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar,
      ∀ v₁ ∈ Sstar, ∀ v₂ ∈ Sstar, v₁ ≠ v₂ → G.Adj w v₁ → G.Adj w v₂ →
        ∀ z ∈ S \ Sstar, G.Adj w z → w ∈ Wcy) :
    let Gstar := deleteEdgesOutside G (Sstar : Set V)
    let Tstar := afterSet Gstar Sstar ordStar
    let Rstar := restSet Gstar Sstar ordStar
    30 < 3 * (alphaCount G S Tstar 2 + betaCount G S Rstar Tstar 2) +
      5 * (alphaCount G S Tstar 3 + betaCount G S Rstar Tstar 3) +
      6 * (alphaCount G S Tstar 4 + betaCount G S Rstar Tstar 4 +
        alphaCount G S Tstar 5 + betaCount G S Rstar Tstar 5) := by
  intro Gstar Tstar Rstar
  have hD_val : 3292872 ≤ D := squareCliqueThreshold_eq ▸ hD
  have hD14 : 14318 ≤ D := by omega
  have hT6 : #Tstar = 6 :=
    (hstar_connected_and_card_eq_six hD14 hΔ hord hS hSsub hsdiff hgt hNice).2
  have hsum_le : ∑ p ∈ Tstar.offDiag, (#(sPair G S Sstar p.1 p.2) +
      #(dPair Gstar Sstar p.1 p.2) + 2) ≤ ∑ _p ∈ Tstar.offDiag, D :=
    Finset.sum_le_sum fun p hp ↦ by
      rcases Finset.mem_offDiag.mp hp with ⟨hu, hv, huv⟩
      exact card_sPair_add_card_dPair_add_two_le hD hΔ hord hS hSsub hsdiff hgt hNice hWcy_card
        hWcy hu hv huv
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul, Finset.offDiag_card, hT6,
    sum_offDiag_eq Tstar (fun u v ↦ #(sPair G S Sstar u v)),
    sum_offDiag_eq Tstar (fun u v ↦ #(dPair Gstar Sstar u v))] at hsum_le
  have hs_eq : ∑ u ∈ Tstar, ∑ v ∈ Tstar.erase u, #(sPair G S Sstar u v) =
      2 * (6 * (alphaCount G S Tstar 1 + betaCount G S Rstar Tstar 1) +
        3 * (alphaCount G S Tstar 2 + betaCount G S Rstar Tstar 2) +
        (alphaCount G S Tstar 3 + betaCount G S Rstar Tstar 3)) :=
    sum_card_sPair_eq hD14 hΔ hord hS hSsub hsdiff hgt hNice
  have hd_eq : ∑ u ∈ Tstar, ∑ v ∈ Tstar.erase u, #(dPair Gstar Sstar u v) = 12 * #Sstar :=
    sum_card_dPair_eq_twelve_mul hD14 hΔ hord hS hSsub hsdiff hgt hNice
  have hdisjUW : Disjoint (uSet S Tstar) (wSet S Rstar) :=
    disjoint_restSet_afterSet.symm.mono Finset.inter_subset_right Finset.inter_subset_right
  have hUcard : #(uSet S Tstar) =
      alphaCount G S Tstar 1 + alphaCount G S Tstar 2 + alphaCount G S Tstar 3 +
      alphaCount G S Tstar 4 + alphaCount G S Tstar 5 := by
    have h := sum_fiber_Icc_five (uSet S Tstar) (fun u ↦ #(G.neighborFinset u ∩ Tstar))
      (fun u hu ↦ by
        have hb : 2 ≤ #(G.neighborFinset u ∩ Tstar) ∧ #(G.neighborFinset u ∩ Tstar) ≤ 5 :=
          card_neighborFinset_inter_tstar_bounds_of_mem_uSet hD14 hΔ hord hS hSsub hsdiff hgt
            hNice hu
        exact Finset.mem_Icc.mpr ⟨by omega, hb.2⟩) (fun _ ↦ 1)
    simpa only [Finset.sum_const, smul_eq_mul, mul_one, ← alphaCount_def] using h
  have hWcard : #(wSet S Rstar) =
      betaCount G S Rstar Tstar 1 + betaCount G S Rstar Tstar 2 + betaCount G S Rstar Tstar 3 +
      betaCount G S Rstar Tstar 4 + betaCount G S Rstar Tstar 5 := by
    have h := sum_fiber_Icc_five (wSet S Rstar) (fun w ↦ #(G.neighborFinset w ∩ Tstar) - 1)
      (fun w hw ↦ by
        have hb : 2 ≤ #(G.neighborFinset w ∩ Tstar) ∧ #(G.neighborFinset w ∩ Tstar) ≤ 6 :=
          card_neighborFinset_inter_tstar_bounds_of_mem_wSet hD14 hΔ hord hS hSsub hsdiff hgt
            hNice hw
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ ↦ 1)
    simpa only [Finset.sum_const, smul_eq_mul, mul_one,
      betaCount_eq_filter_sub G S Rstar Tstar (i := 1) (by omega),
      betaCount_eq_filter_sub G S Rstar Tstar (i := 2) (by omega),
      betaCount_eq_filter_sub G S Rstar Tstar (i := 3) (by omega),
      betaCount_eq_filter_sub G S Rstar Tstar (i := 4) (by omega),
      betaCount_eq_filter_sub G S Rstar Tstar (i := 5) (by omega)] using h
  have hScard : #S = #Sstar + (#(uSet S Tstar) + #(wSet S Rstar)) := by
    have hpart := Finset.card_sdiff_add_card_eq_card hSsub
    rw [sdiff_eq_uSet_union_wSet G ordStar, Finset.card_union_of_disjoint hdisjUW] at hpart
    omega
  omega

end CountingInequality

/-! ### Part D: Connection to `JStar` and Final Contradiction -/

section FinalContradiction

variable {V : Type*}

/-- Unconditional upper bound `3*(α₂+β₂) + 5*(α₃+β₃) + 6*(α₄+β₄+α₅+β₅) ≤ 30`, deduced directly
from `JStar.three_mul_jStarX_add_five_mul_jStarY_add_six_mul_jStarZ_le_thirty`. -/
theorem weighted_count_le_thirty [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S Rstar Tstar : Finset V} (hG : G.IsSubgraphDegenerate 2)
    (hdisj : Disjoint Rstar Tstar) (hTcard : #Tstar = 6) :
    3 * (alphaCount G S Tstar 2 + betaCount G S Rstar Tstar 2) +
      5 * (alphaCount G S Tstar 3 + betaCount G S Rstar Tstar 3) +
      6 * (alphaCount G S Tstar 4 + betaCount G S Rstar Tstar 4 +
        alphaCount G S Tstar 5 + betaCount G S Rstar Tstar 5) ≤ 30 := by
  let W : Finset V := wSet S Rstar
  let U : Finset V := uSet S Tstar
  have hUT : U ⊆ Tstar := Finset.inter_subset_right
  have hWT : Disjoint W Tstar := hdisj.mono_left Finset.inter_subset_right
  have hX : jStarX G W U Tstar = alphaCount G S Tstar 2 + betaCount G S Rstar Tstar 2 := by
    rw [jStarX_eq hUT, alphaCount_def, betaCount_def]
  have hY : jStarY G W U Tstar = alphaCount G S Tstar 3 + betaCount G S Rstar Tstar 3 := by
    rw [jStarY_eq hUT, alphaCount_def, betaCount_def]
  have hU45 : #(U.filter fun u ↦ 4 ≤ #(G.neighborFinset u ∩ Tstar)) =
      alphaCount G S Tstar 4 + alphaCount G S Tstar 5 := by
    rw [alphaCount_def, alphaCount_def,
      ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h4 h5 ↦ by omega)]
    congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨hu, h4⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨hu, h4⟩ ↦ ⟨hu, by omega⟩)
      (fun ⟨hu, h5⟩ ↦ ⟨hu, by omega⟩)⟩
    have hsub : G.neighborFinset u ∩ Tstar ⊆ Tstar.erase u := fun x hx ↦
      Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u x).mp (Finset.mem_inter.mp hx).1).ne.symm,
        (Finset.mem_inter.mp hx).2⟩
    have hle5 : #(G.neighborFinset u ∩ Tstar) ≤ 5 :=
      (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem (hUT hu), hTcard])
    rcases (by omega : #(G.neighborFinset u ∩ Tstar) = 4 ∨
      #(G.neighborFinset u ∩ Tstar) = 5) with h | h
    · exact Or.inl ⟨hu, h⟩
    · exact Or.inr ⟨hu, h⟩
  have hW56 : #(W.filter fun w ↦ 5 ≤ #(G.neighborFinset w ∩ Tstar)) =
      betaCount G S Rstar Tstar 4 + betaCount G S Rstar Tstar 5 := by
    rw [betaCount_def, betaCount_def,
      ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h5 h6 ↦ by omega)]
    congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨hw, h5⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨hw, h5⟩ ↦ ⟨hw, by omega⟩)
      (fun ⟨hw, h6⟩ ↦ ⟨hw, by omega⟩)⟩
    have hle6 : #(G.neighborFinset w ∩ Tstar) ≤ 6 :=
      (Finset.card_le_card Finset.inter_subset_right).trans hTcard.le
    rcases (by omega : #(G.neighborFinset w ∩ Tstar) = 5 ∨
      #(G.neighborFinset w ∩ Tstar) = 6) with h | h
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr ⟨hw, h⟩
  have hZ : jStarZ G W U Tstar =
      alphaCount G S Tstar 4 + betaCount G S Rstar Tstar 4 +
      alphaCount G S Tstar 5 + betaCount G S Rstar Tstar 5 := by
    rw [jStarZ_eq hUT, hU45, hW56]; omega
  have h30 := three_mul_jStarX_add_five_mul_jStarY_add_six_mul_jStarZ_le_thirty hG hWT hUT hTcard
  omega

/-- Final contradiction of Section 3.3: for `D ≥ squareCliqueThreshold`, no finite `2`-degenerate
graph `G` with `G.maxDegree ≤ D` satisfies `5 * D < 2 * (G.graphPower 2).cliqueNum`. -/
theorem not_exists_counterexample_ge_threshold [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (hD : squareCliqueThreshold ≤ D) (hG : G.IsDegenerate 2) (hΔ : G.maxDegree ≤ D)
    (hgt : 5 * D < 2 * (G.graphPower 2).cliqueNum) : False := by
  classical
  obtain ⟨S, hS⟩ := (G.graphPower 2).exists_isNClique_cliqueNum
  have hSgt : 5 * D < 2 * #S := hS.card_eq.symm ▸ hgt
  let G' : SimpleGraph V := deleteEdgesOutside G (S : Set V)
  have hG' : G'.IsDegenerate 2 := hG.mono_graph deleteEdgesOutside_le
  have hΔ' : G'.maxDegree ≤ D := deleteEdgesOutside_maxDegree_le.trans hΔ
  have hS' : (G'.graphPower 2).IsClique (S : Set V) :=
    isClique_graphPower_two_deleteEdgesOutside_iff.mpr hS.isClique
  have hedge : ∀ u v, G'.Adj u v → u ∈ S ∨ v ∈ S := fun _ _ h ↦ (deleteEdgesOutside_adj.mp h).2
  have hD_val : 3292872 ≤ D := squareCliqueThreshold_eq ▸ hD
  obtain ⟨ord, Sstar, ordStar, Wcy, hord, hSsub, hsdiff, hNice, hWcy_card, hWcy⟩ :=
    exists_nice_decomp_of_gt_five_halves (by omega) hG' hΔ' hS' hSgt hedge
  have hT6 := (hstar_connected_and_card_eq_six (by omega) hΔ' hord hS' hSsub hsdiff hSgt hNice).2
  have hlt := weighted_count_gt_thirty hD hΔ' hord hS' hSsub hsdiff hSgt hNice hWcy_card hWcy
  have hle := weighted_count_le_thirty (G := G') (S := S) hG'.isSubgraphDegenerate
    disjoint_restSet_afterSet hT6
  omega

end FinalContradiction

end Papers.arxiv_2311_02914
