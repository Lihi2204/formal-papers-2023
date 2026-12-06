module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Frieze, Aditya Raut, "A note on the
   chromatic number of the square of a sparse random graph", arXiv:2312.03563,
   https://arxiv.org/abs/2312.03563. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03563.Defs
public import Papers.arxiv_2312_03563.MaxDegree
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum

/-!
# High-Degree Vertex Separation and Square-Neighborhood Degree Bounds

This module formalizes the structural high-probability bounds on the high-degree vertex locus
$V_\varepsilon(G)$ and its closed neighborhood $W_\varepsilon(G)$ in the sparse random graph
$G_{n, c/n}$ (`Papers.arxiv_2312_03563.Defs`) in Lean with standard axioms.

## Main declarations

- `holdsWhp_highDegTwoThirds_edist_ge_ten`: w.h.p. distinct vertices in $V_{2/3}(G)$ have graph
  distance at least $10$ in $G$.
- `holdsWhp_no_small_connected_goodTuple_of_slack`, `holdsWhp_no_small_connected_goodTuple`:
  w.h.p. no connected vertex subset $S$ of size at most $3m + \mathrm{slack}$ (resp. $3m$) with
  $m \le 2 / \varepsilon(n)$ contains $m$ distinct vertices whose degrees form a good degree tuple
  $L_m(G)$.
- `holdsWhp_squareNbrCountIn_vEpsSet_le`: w.h.p. every vertex $v \in \mathrm{Fin}\,n$ has at most
  $\Delta_1 = (1 + 2\theta^{1/3})\Delta$ $G^2$-neighbors in $V_\varepsilon(G)$.
- `holdsWhp_squareNbrCountIn_wEpsSet_le`: w.h.p. every vertex $v \notin V_\varepsilon(G)$ has at
  most $\Delta_1 = (1 + 2\theta^{1/3})\Delta$ $G^2$-neighbors in $W_\varepsilon(G)$.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.1 (Lemma 2, Lemma 3, Corollaries 4–5, Figures 2a–2b,
  lines 348–474) and Section 3.1–3.2 (lines 636–656).
-/

public section

namespace Papers.arxiv_2312_03563

open Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Combinatorial, Asymptotic, Probability, and Connectivity Helpers -/

private lemma choose_le_exp_mul_div_pow (m k : ℕ) (hk : 1 ≤ k) :
    (m.choose k : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdesc : (m.choose k : ℝ) * (Nat.factorial k : ℝ) ≤ (m : ℝ) ^ k := by
    exact_mod_cast (by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow m k)
  have hpow_fac : ((k : ℝ) / Real.exp 1) ^ k ≤ (Nat.factorial k : ℝ) := by
    have hterm : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (k : ℝ) :=
      (Finset.single_le_sum (fun _ _ ↦ by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
        (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1))
    have hexp_eq : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]
    rw [hexp_eq, div_le_iff₀ hfac_pos] at hterm
    rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) k)]; linarith
  calc (m.choose k : ℝ) ≤ (m : ℝ) ^ k / (Nat.factorial k : ℝ) := (le_div_iff₀ hfac_pos).mpr hdesc
    _ ≤ (m : ℝ) ^ k / ((k : ℝ) / Real.exp 1) ^ k :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_fac
    _ = (Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k := by
        rw [div_pow, div_pow, mul_pow]; field_simp [hkpos.ne', (Real.exp_pos 1).ne']

private lemma choose_mul_pred_le (s : ℕ) (hs : 2 ≤ s) :
    ((s * (s - 1)).choose (s - 1) : ℝ) ≤ (Real.exp 1 * (s : ℝ)) ^ (s - 1) := by
  have hs1 : 1 ≤ s - 1 := by omega
  have hsm : ((s * (s - 1) : ℕ) : ℝ) / ((s - 1 : ℕ) : ℝ) = (s : ℝ) := by
    have hpos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hs1
    push_cast; field_simp [hpos.ne']
  refine (choose_le_exp_mul_div_pow (s * (s - 1)) (s - 1) hs1).trans_eq ?_
  rw [mul_div_assoc, hsm]

private lemma tendsto_log_div_log_log_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) atTop atTop := by
  have hdiv : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hinv : Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop := by
    refine Tendsto.congr' (f₁ := fun x : ℝ ↦ (Real.log x / x)⁻¹) ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _; rw [inv_div]
    · refine tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv ?_)
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (Real.log_pos hx) (zero_lt_one.trans hx)
  exact hinv.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_log_log_cube_div_log_zero :
    Tendsto (fun n : ℕ ↦ (Real.log (Real.log (n : ℝ))) ^ 3 / Real.log (n : ℝ)) atTop (nhds 0) :=
  (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero :
    Tendsto (fun x : ℝ ↦ Real.log x ^ 3 / x) atTop (nhds 0)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_thetaParam_rpow_one_third_zero :
    Tendsto (fun n : ℕ ↦ (thetaParam n) ^ ((1 : ℝ) / 3)) atTop (nhds 0) :=
  tendsto_thetaParam_zero.rpow_const_nhds_zero (by norm_num)

private lemma prob_edgeFinset_subset_eq {n : ℕ} (c : ℝ) (E : Finset (Sym2 (Fin n)))
    (hdiag : ∀ e ∈ E, ¬e.IsDiag) :
    (sparseGnp c n).real {G : SimpleGraph (Fin n) | ∀ e ∈ E, e ∈ G.edgeSet} =
      (sparseProb c n : ℝ) ^ E.card := by
  classical
  let H : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))
  have hHE : H.edgeSet = (E : Set (Sym2 (Fin n))) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact (Set.disjoint_left.mpr fun e he ↦ hdiag e (Finset.mem_coe.mp he)).sdiff_eq_left
  have hset : {G : SimpleGraph (Fin n) | ∀ e ∈ E, e ∈ G.edgeSet} =
      {G : SimpleGraph (Fin n) | H ≤ G} := by
    ext G
    simp only [Set.mem_ofPred_eq, ← SimpleGraph.edgeSet_subset_edgeSet, hHE,
      Set.subset_def, Finset.mem_coe]
  rw [hset, sparseGnp_def, SimpleGraph.binomialRandom_real_le (sparseProb c n)
    (hHE ▸ E.finite_toSet), hHE, Set.ncard_coe_finset]

private lemma holdsWhp_of_good_and_bad_tendsto {c : ℝ}
    {Good Q : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} (hGood : HoldsWhp c Good)
    (hBad : Tendsto (fun n : ℕ ↦
        (sparseGnp c n).real {G : SimpleGraph (Fin n) | Good n G ∧ ¬ Q n G})
      atTop (nhds 0)) :
    HoldsWhp c Q := by
  have hImp : HoldsWhp c (fun n G ↦ Good n G → Q n G) := by
    rw [holdsWhp_iff_tendsto_compl_zero]
    refine hBad.congr fun n ↦ ?_
    congr 1; ext G; simp only [Set.mem_ofPred_eq, not_imp]
  exact (hGood.and hImp).mono fun _ _ ⟨h1, h2⟩ ↦ h2 h1

private lemma exists_edge_between_finset_and_compl {V : Type*} (G : SimpleGraph V)
    (hconn : G.Connected) {A : Finset V} (hAne : A.Nonempty) (hAuniv : ∃ b : V, b ∉ A) :
    ∃ a ∈ A, ∃ b ∉ A, G.Adj a b := by
  obtain ⟨a₀, ha₀⟩ := hAne; obtain ⟨b₀, hb₀⟩ := hAuniv; obtain ⟨p⟩ := hconn a₀ b₀
  induction p with
  | nil => exact (hb₀ ha₀).elim
  | @cons u v _ hadj _ ih =>
    by_cases hv : v ∈ A; · exact ih hv hb₀
    · exact ⟨u, ha₀, v, hv, hadj⟩

private lemma card_sub_one_le_card_edgeFinset_of_connected {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) :
    Fintype.card V - 1 ≤ (by classical exact G.edgeFinset.card) := by
  classical
  suffices h : ∀ k : ℕ, ∀ A : Finset V, Fintype.card V - A.card ≤ k → A.Nonempty →
      ∀ E : Finset (Sym2 V), E ⊆ G.edgeFinset → E.card = A.card - 1 →
        (∀ e ∈ E, ∀ x ∈ e, x ∈ A) →
        ∃ E' : Finset (Sym2 V), E' ⊆ G.edgeFinset ∧ E'.card = Fintype.card V - 1 by
    obtain ⟨v₀⟩ := hconn.nonempty
    exact (h (Fintype.card V) {v₀} (by omega) ⟨v₀, Finset.mem_singleton_self v₀⟩ ∅
      (Finset.empty_subset _) (by simp) (fun _ h _ _ ↦ (Finset.notMem_empty _ h).elim)).elim
      fun E' ⟨hsub, hcard⟩ ↦ hcard ▸ Finset.card_le_card hsub
  intro k
  induction k with
  | zero =>
    intro A hk _ E hEG hEcard _
    have hAuniv := Finset.eq_univ_of_card A (le_antisymm (Finset.card_le_univ A) (by omega))
    exact ⟨E, hEG, hEcard.trans (congrArg (· - 1) (hAuniv ▸ Finset.card_univ))⟩
  | succ k ih =>
    intro A hk hAne E hEG hEcard hEA
    by_cases hAuniv : A = Finset.univ
    · exact ⟨E, hEG, hEcard.trans (congrArg (· - 1) (hAuniv ▸ Finset.card_univ))⟩
    · have hex : ∃ b : V, b ∉ A := by
        by_contra! hall; exact hAuniv (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨a, haA, b, hbA, hadj⟩ := exists_edge_between_finset_and_compl G hconn hAne hex
      have hnotmem : s(a, b) ∉ E := fun hmem ↦ hbA (hEA s(a, b) hmem b (Sym2.mem_mk_right a b))
      refine ih (insert b A) ?_ ⟨b, Finset.mem_insert_self b A⟩ (insert s(a, b) E) ?_ ?_ ?_
      · rw [Finset.card_insert_of_notMem hbA]; omega
      · exact Finset.insert_subset_iff.mpr ⟨(mem_edgeFinset).mpr hadj, hEG⟩
      · rw [Finset.card_insert_of_notMem hnotmem, Finset.card_insert_of_notMem hbA, hEcard]
        have hpos : 1 ≤ A.card := hAne.card_pos; omega
      · intro e he x hx
        rcases Finset.mem_insert.mp he with rfl | heE
        · rcases Sym2.mem_iff.mp hx with rfl | hxb
          · exact Finset.mem_insert_of_mem haA
          · subst hxb; exact Finset.mem_insert_self x A
        · exact Finset.mem_insert_of_mem (hEA e heE x hx)

private lemma walk_induce_reachable {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {a b : V} (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∈ S)
    {x : V} (hx : x ∈ p.support) :
    (G.induce (S : Set V)).Reachable ⟨a, hp a p.start_mem_support⟩ ⟨x, hp x hx⟩ := by
  induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hx; subst hx; exact Reachable.refl _
  | @cons u v _ hadj q ih =>
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxq
    · exact Reachable.refl _
    · have hpq : ∀ z ∈ q.support, z ∈ S := fun z hz ↦
        hp z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem u hz)
      exact (show (G.induce (S : Set V)).Adj ⟨u, hp u (Walk.start_mem_support _)⟩
        ⟨v, hpq v q.start_mem_support⟩ from hadj).reachable.trans (ih hpq hxq)

private lemma exists_connected_superset_of_edist_le {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) (W : Finset (Fin n)) (d : ℕ) (hd : ∀ w ∈ W, G.edist v w ≤ d) :
    ∃ S : Finset (Fin n), v ∈ S ∧ W ⊆ S ∧ S.card ≤ 1 + d * W.card ∧
      (G.induce (S : Set (Fin n))).Connected := by
  classical
  have hwalk : ∀ w : W, ∃ p : G.Walk v w.1, p.length ≤ d := fun w ↦ by
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top d) (hd w.1 w.2))
    exact ⟨p, Nat.cast_le.mp (hp ▸ hd w.1 w.2)⟩
  choose p hp_len using hwalk
  let S : Finset (Fin n) := insert v (W.attach.biUnion fun w ↦ (p w).support.toFinset.erase v)
  have hvS : v ∈ S := Finset.mem_insert_self v _
  have hWS : W ⊆ S := fun w hw ↦ by
    by_cases hwv : w = v
    · exact hwv ▸ hvS
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _,
        Finset.mem_erase.mpr ⟨hwv, List.mem_toFinset.mpr (Walk.end_mem_support _)⟩⟩)
  have hScard : S.card ≤ 1 + d * W.card := by
    refine (Finset.card_insert_le v _).trans ?_
    rw [add_comm 1 (d * W.card)]
    refine Nat.add_le_add_right (Finset.card_biUnion_le.trans ?_) 1
    calc ∑ w ∈ W.attach, ((p w).support.toFinset.erase v).card
        ≤ ∑ _w ∈ W.attach, d := Finset.sum_le_sum fun w _ ↦ by
          have hv_mem := List.mem_toFinset.mpr (Walk.start_mem_support (p w))
          have hcard_eq := Finset.card_erase_add_one hv_mem
          have hlen : (p w).support.toFinset.card ≤ d + 1 := (List.toFinset_card_le _).trans
            (by rw [Walk.length_support]; exact Nat.add_le_add_right (hp_len w) 1)
          omega
      _ = d * W.card := by rw [Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]
  have hconn : (G.induce (S : Set (Fin n))).Connected := by
    have hreach_v : ∀ x : (S : Set (Fin n)), (G.induce (S : Set (Fin n))).Reachable ⟨v, hvS⟩ x := by
      rintro ⟨x, hxS⟩
      rcases Finset.mem_insert.mp hxS with rfl | hxU
      · exact Reachable.refl _
      · obtain ⟨w, _, hx_br⟩ := Finset.mem_biUnion.mp hxU
        rw [Finset.mem_erase, List.mem_toFinset] at hx_br
        have hp_mem : ∀ z ∈ (p w).support, z ∈ S := fun z hz ↦ by
          by_cases hzv : z = v; · exact hzv ▸ hvS
          · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨w, Finset.mem_attach _ _,
              Finset.mem_erase.mpr ⟨hzv, List.mem_toFinset.mpr hz⟩⟩)
        exact walk_induce_reachable (p w) hp_mem hx_br.2
    exact ⟨fun x y ↦ (hreach_v x).symm.trans (hreach_v y)⟩
  exact ⟨S, hvS, hWS, hScard, hconn⟩

/-! ### 2. Distance Separation of $V_{2/3}(G)$ -/

private lemma path_to_embedding {n : ℕ} {G : SimpleGraph (Fin n)} {v w : Fin n}
    (p : G.Path v w) :
    ∃ u : Fin (p.1.length + 1) ↪ Fin n,
      u 0 = v ∧ u (Fin.last p.1.length) = w ∧
        ∀ i : Fin p.1.length, G.Adj (u i.castSucc) (u i.succ) := by
  refine ⟨⟨fun i ↦ p.1.getVert i.1, fun i j hij ↦ Fin.ext ?_⟩,
    p.1.getVert_zero, p.1.getVert_length, fun i ↦ p.1.adj_getVert_succ i.2⟩
  exact p.2.getVert_injOn (Set.mem_Iic.mpr (Nat.le_of_lt_succ i.2))
    (Set.mem_Iic.mpr (Nat.le_of_lt_succ j.2)) hij

private lemma highDegTwoThirds_bad_event_subset (n ℓ₀ : ℕ)
    (hℓ₀_le : (ℓ₀ : ℝ) + 10 ≤ (2 / 3 : ℝ) * friezeKaronskiLower n)
    (G : SimpleGraph (Fin n)) (hlow : friezeKaronskiLower n ≤ (maxDeg G : ℝ))
    (hbad : ¬ (∀ v ∈ highDegSet G (2 / 3), ∀ w ∈ highDegSet G (2 / 3),
      v ≠ w → (10 : ℕ∞) ≤ G.edist v w)) :
    ∃ k ∈ Finset.Icc 1 9, ∃ u : Fin (k + 1) ↪ Fin n,
      ∃ S₁ ∈ (Finset.univ \ Finset.univ.image u).powersetCard ℓ₀,
      ∃ S₂ ∈ (Finset.univ \ Finset.univ.image u).powersetCard ℓ₀,
        (∀ i : Fin k, G.Adj (u i.castSucc) (u i.succ)) ∧
        (∀ x ∈ S₁, G.Adj (u 0) x) ∧ (∀ y ∈ S₂, G.Adj (u (Fin.last k)) y) := by
  classical
  push Not at hbad
  obtain ⟨v, hv, w, hw, hne, hlt⟩ := hbad
  obtain ⟨walk, hwalk_len⟩ := exists_walk_of_edist_ne_top (ne_top_of_lt hlt)
  let path : G.Path v w := walk.toPath
  have hpath_le : path.1.length ≤ 9 := (Walk.length_bypass_le_length walk).trans
    (Nat.lt_succ_iff.mp (Nat.cast_lt.mp (hwalk_len ▸ hlt)))
  have hpath_pos : 1 ≤ path.1.length := by
    by_contra! h0; exact hne (Walk.eq_of_length_eq_zero (show path.1.length = 0 by omega))
  obtain ⟨u, hu0, hulast, huadj⟩ := path_to_embedding path
  let U : Finset (Fin n) := Finset.univ.image u
  have hU_card : U.card = path.1.length + 1 := by
    rw [Finset.card_image_of_injective _ u.injective, Finset.card_univ, Fintype.card_fin]
  have hdeg_ge : ℓ₀ + 10 ≤ deg G v ∧ ℓ₀ + 10 ≤ deg G w := by
    have hmin : ((ℓ₀ + 10 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * (maxDeg G : ℝ) := by
      push_cast; exact hℓ₀_le.trans (mul_le_mul_of_nonneg_left hlow (by norm_num))
    exact ⟨Nat.cast_le.mp (hmin.trans (mem_highDegSet_iff.mp hv)),
      Nat.cast_le.mp (hmin.trans (mem_highDegSet_iff.mp hw))⟩
  have hnbr_R : ∀ z : Fin n, ℓ₀ + 10 ≤ deg G z →
      ℓ₀ ≤ (G.neighborFinset z ∩ (Finset.univ \ U)).card := fun z hz ↦ by
    have hsub : G.neighborFinset z \ U ⊆ G.neighborFinset z ∩ (Finset.univ \ U) := fun x hx ↦ by
      rw [Finset.mem_sdiff] at hx
      exact Finset.mem_inter.mpr ⟨hx.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx.2⟩⟩
    have hdeg_eq : (G.neighborFinset z).card = deg G z := by
      rw [G.card_neighborFinset_eq_degree, deg_eq_degree]
    have hU10 : U.card ≤ 10 := by omega
    exact (by omega : ℓ₀ ≤ (G.neighborFinset z).card - U.card).trans
      ((Finset.le_card_sdiff U (G.neighborFinset z)).trans (Finset.card_le_card hsub))
  obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq (hnbr_R v hdeg_ge.1)
  obtain ⟨S₂, hS₂_sub, hS₂_card⟩ := Finset.exists_subset_card_eq (hnbr_R w hdeg_ge.2)
  refine ⟨path.1.length, Finset.mem_Icc.mpr ⟨hpath_pos, hpath_le⟩, u, S₁,
    Finset.mem_powersetCard.mpr ⟨hS₁_sub.trans Finset.inter_subset_right, hS₁_card⟩, S₂,
    Finset.mem_powersetCard.mpr ⟨hS₂_sub.trans Finset.inter_subset_right, hS₂_card⟩,
    huadj, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hu0]; exact (G.mem_neighborFinset v x).mp (Finset.mem_inter.mp (hS₁_sub hx)).1
  · rw [hulast]; exact (G.mem_neighborFinset w y).mp (Finset.mem_inter.mp (hS₂_sub hy)).1

private lemma path_star_edges_prob_eq {n ℓ₀ k : ℕ} (c : ℝ) (hk : 1 ≤ k)
    (u : Fin (k + 1) ↪ Fin n) {S₁ S₂ : Finset (Fin n)}
    (hS₁ : S₁ ∈ (Finset.univ \ Finset.univ.image u).powersetCard ℓ₀)
    (hS₂ : S₂ ∈ (Finset.univ \ Finset.univ.image u).powersetCard ℓ₀) :
    (sparseGnp c n).real {G : SimpleGraph (Fin n) |
        (∀ i : Fin k, G.Adj (u i.castSucc) (u i.succ)) ∧
        (∀ x ∈ S₁, G.Adj (u 0) x) ∧ (∀ y ∈ S₂, G.Adj (u (Fin.last k)) y)} =
      (sparseProb c n : ℝ) ^ (k + 2 * ℓ₀) := by
  classical
  let U : Finset (Fin n) := Finset.univ.image u
  let E₀ : Finset (Sym2 (Fin n)) := Finset.univ.image fun i : Fin k ↦ s(u i.castSucc, u i.succ)
  let E₁ : Finset (Sym2 (Fin n)) := S₁.image fun x ↦ s(u 0, x)
  let E₂ : Finset (Sym2 (Fin n)) := S₂.image fun y ↦ s(u (Fin.last k), y)
  have hS₁' := Finset.mem_powersetCard.mp hS₁
  have hS₂' := Finset.mem_powersetCard.mp hS₂
  have hmemU (idx : Fin (k + 1)) : u idx ∈ U := Finset.mem_image_of_mem u (Finset.mem_univ idx)
  have hu_last : u 0 ≠ u (Fin.last k) := fun h ↦ by
    have h0 := congrArg Fin.val (u.injective h); simp at h0; omega
  have hE₀_diag : ∀ e ∈ E₀, ¬e.IsDiag := fun e he ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; rw [Sym2.mk_isDiag_iff]
    intro heq; have := congrArg Fin.val (u.injective heq); simp at this
  have hE₁_diag : ∀ e ∈ E₁, ¬e.IsDiag := fun e he ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he; rw [Sym2.mk_isDiag_iff]
    intro heq; exact (Finset.mem_sdiff.mp (hS₁'.1 hx)).2 (heq ▸ hmemU 0)
  have hE₂_diag : ∀ e ∈ E₂, ¬e.IsDiag := fun e he ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he; rw [Sym2.mk_isDiag_iff]
    intro heq; exact (Finset.mem_sdiff.mp (hS₂'.1 hy)).2 (heq ▸ hmemU (Fin.last k))
  have hE₀_card : E₀.card = k := by
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j hij
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (by simpa using congrArg Fin.val (u.injective h1))
    · have := congrArg Fin.val (u.injective h1); have := congrArg Fin.val (u.injective h2)
      simp at *; omega
  have hE₁_card : E₁.card = ℓ₀ := by
    refine (Finset.card_image_of_injOn fun x₁ hx₁ _ _ hx ↦ ?_).trans hS₁'.2
    rcases Sym2.eq_iff.mp hx with ⟨_, h⟩ | ⟨_, right⟩
    · exact h
    · exact False.elim ((Finset.mem_sdiff.mp (hS₁'.1 hx₁)).2 (right ▸ hmemU 0))
  have hE₂_card : E₂.card = ℓ₀ := by
    refine (Finset.card_image_of_injOn fun y₁ hy₁ _ _ hy ↦ ?_).trans hS₂'.2
    rcases Sym2.eq_iff.mp hy with ⟨_, h⟩ | ⟨_, right⟩
    · exact h
    · exact False.elim ((Finset.mem_sdiff.mp (hS₂'.1 hy₁)).2 (right ▸ hmemU (Fin.last k)))
  have hd₀₁ : Disjoint E₀ E₁ := Finset.disjoint_left.mpr fun e he₀ he₁ ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he₀
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp he₁
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
      exact (Finset.mem_sdiff.mp (hS₁'.1 hx)).2 (h2 ▸ hmemU _)
  have hd₀₂ : Disjoint E₀ E₂ := Finset.disjoint_left.mpr fun e he₀ he₂ ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he₀
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp he₂
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
      exact (Finset.mem_sdiff.mp (hS₂'.1 hy)).2 (h2 ▸ hmemU _)
  have hd₁₂ : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp he₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hu_last h1.symm
    · exact (Finset.mem_sdiff.mp (hS₂'.1 hy)).2 (h2 ▸ hmemU 0)
  let E := E₀ ∪ E₁ ∪ E₂
  have hE_diag : ∀ e ∈ E, ¬e.IsDiag := fun e he ↦ by
    rcases Finset.mem_union.mp he with he01 | he2
    · rcases Finset.mem_union.mp he01 with he0 | he1
      · exact hE₀_diag e he0
      · exact hE₁_diag e he1
    · exact hE₂_diag e he2
  have hE_card : E.card = k + 2 * ℓ₀ := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd₀₂, hd₁₂⟩),
      Finset.card_union_of_disjoint hd₀₁, hE₀_card, hE₁_card, hE₂_card]; omega
  have hset : {G : SimpleGraph (Fin n) |
      (∀ i : Fin k, G.Adj (u i.castSucc) (u i.succ)) ∧
      (∀ x ∈ S₁, G.Adj (u 0) x) ∧ (∀ y ∈ S₂, G.Adj (u (Fin.last k)) y)} =
      {G : SimpleGraph (Fin n) | ∀ e ∈ E, e ∈ G.edgeSet} := by
    ext G
    simp only [Set.mem_ofPred_eq, E, Finset.mem_union, E₀, E₁, E₂, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨h0, h1, h2⟩ e he ↦ by
        rcases he with (⟨i, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨y, hy, rfl⟩
        · exact h0 i
        · exact h1 x hx
        · exact h2 y hy,
      fun h ↦ ⟨fun i ↦ h _ (Or.inl (Or.inl ⟨i, rfl⟩)),
        fun x hx ↦ h _ (Or.inl (Or.inr ⟨x, hx, rfl⟩)), fun y hy ↦ h _ (Or.inr ⟨y, hy, rfl⟩)⟩⟩
  rw [hset, prob_edgeFinset_subset_eq c E hE_diag, hE_card]

private lemma edist_bad_prob_k_le {c : ℝ} (hc : 0 < c) (n k ℓ₀ : ℕ) (hk : 1 ≤ k)
    (hp : (sparseProb c n : ℝ) = c / (n : ℝ)) :
    (sparseGnp c n).real (⋃ u ∈ (Finset.univ : Finset (Fin (k + 1) ↪ Fin n)),
      ⋃ S₁ ∈ (Finset.univ \ Finset.univ.image u).powersetCard ℓ₀,
      ⋃ S₂ ∈ (Finset.univ \ Finset.univ.image u).powersetCard ℓ₀,
        {G : SimpleGraph (Fin n) |
          (∀ i : Fin k, G.Adj (u i.castSucc) (u i.succ)) ∧
          (∀ x ∈ S₁, G.Adj (u 0) x) ∧ (∀ y ∈ S₂, G.Adj (u (Fin.last k)) y)}) ≤
      (n : ℝ) ^ (k + 1) * (n.choose ℓ₀ : ℝ) ^ 2 * (c / (n : ℝ)) ^ (k + 2 * ℓ₀) := by
  classical
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ ↦
      (n.choose ℓ₀ : ℝ) ^ 2 * (c / (n : ℝ)) ^ (k + 2 * ℓ₀)) fun u _ ↦ ?_).trans ?_
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦
        (n.choose ℓ₀ : ℝ) * (c / (n : ℝ)) ^ (k + 2 * ℓ₀)) fun S₁ hS₁ ↦ ?_).trans ?_
    · refine (measureReal_biUnion_finset_le _ _).trans ?_
      have hterm : ∀ S₂ ∈ (Finset.univ \ Finset.univ.image u).powersetCard ℓ₀,
          (sparseGnp c n).real {G : SimpleGraph (Fin n) |
            (∀ i : Fin k, G.Adj (u i.castSucc) (u i.succ)) ∧
            (∀ x ∈ S₁, G.Adj (u 0) x) ∧ (∀ y ∈ S₂, G.Adj (u (Fin.last k)) y)} =
          (c / (n : ℝ)) ^ (k + 2 * ℓ₀) := fun S₂ hS₂ ↦ by
        rw [path_star_edges_prob_eq c hk u hS₁ hS₂, hp]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      gcongr; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    · rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, sq, mul_assoc]
      gcongr; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_fin, ← mul_assoc]
    gcongr; exact_mod_cast Nat.descFactorial_le_pow n (k + 1)

/-- **Two-Thirds High-Degree Separation**: w.h.p. any two distinct vertices in
`highDegSet G (2 / 3)` have graph distance at least $10$ in $G$. -/
theorem holdsWhp_highDegTwoThirds_edist_ge_ten {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun _ G ↦
      ∀ v ∈ highDegSet G (2 / 3), ∀ w ∈ highDegSet G (2 / 3),
        v ≠ w → (10 : ℕ∞) ≤ G.edist v w) := by
  refine holdsWhp_of_good_and_bad_tendsto (holdsWhp_lower_le_maxDeg hc) ?_
  let C₀ : ℝ := Real.log (5 / (8 * Real.exp 1 * c))
  have hrat := (tendsto_order.mp tendsto_thetaParam_zero).2 (4 / 60 : ℝ) (by norm_num)
  have hLll_big := tendsto_log_div_log_log_atTop.eventually_ge_atTop 1320
  have hll_big := tendsto_log_log_atTop.eventually_ge_atTop (12 * |C₀| + 2)
  have hbound : ∀ᶠ n : ℕ in atTop,
      (sparseGnp c n).real {G : SimpleGraph (Fin n) |
        friezeKaronskiLower n ≤ (maxDeg G : ℝ) ∧
        ¬ (∀ v ∈ highDegSet G (2 / 3), ∀ w ∈ highDegSet G (2 / 3),
          v ≠ w → (10 : ℕ∞) ≤ G.edist v w)} ≤
        9 * (max c 1) ^ 9 * Real.exp (-(1 / 8 : ℝ) * Real.log (n : ℝ)) := by
    filter_upwards [eventually_sparseProb_coe_eq hc, eventually_ge_atTop (2 : ℕ),
      eventually_log_log_pos, eventually_log_log_log_pos, hrat, hLll_big, hll_big,
      tendsto_friezeKaronskiLower_atTop.eventually_ge_atTop 30] with
      n hp hn2 hll hlll hθ hLll hll_big hF30
    set L : ℝ := Real.log (n : ℝ); set ℓ : ℝ := Real.log L; set ℓ₃ : ℝ := Real.log ℓ
    set ℓ₀ : ℕ := ⌊(2 / 3 : ℝ) * friezeKaronskiLower n⌋₊ - 10
    have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hθ_eq : ℓ₃ / ℓ = thetaParam n / 4 := by rw [thetaParam_def]; dsimp only [ℓ₃, ℓ, L]; ring
    have h10 : 10 ≤ ⌊(2 / 3 : ℝ) * friezeKaronskiLower n⌋₊ := Nat.le_floor (by linarith)
    have h58_le : (5 / 8 : ℝ) * (L / ℓ) ≤ (ℓ₀ : ℝ) := by
      have hθ' : 3 * ℓ₃ / ℓ ≤ 1 / 20 := by rw [mul_div_assoc, hθ_eq]; linarith
      have hF_ge : (19 / 20 : ℝ) * (L / ℓ) ≤ friezeKaronskiLower n := by
        rw [friezeKaronskiLower_def]
        calc (19 / 20 : ℝ) * (L / ℓ) = (L / ℓ) * (1 - 1 / 20) := by ring
          _ ≤ (L / ℓ) * (1 - 3 * ℓ₃ / ℓ) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hL_pos.le hll.le)
      rw [Nat.cast_sub h10]; linarith [Nat.lt_floor_add_one ((2 / 3 : ℝ) * friezeKaronskiLower n)]
    have hℓ₀_pos : 1 ≤ ℓ₀ := Nat.one_le_cast.mp
      ((by linarith : (1 : ℝ) ≤ (5 / 8 : ℝ) * (L / ℓ)).trans h58_le)
    have hℓ₀_ub : (ℓ₀ : ℝ) + 10 ≤ (2 / 3 : ℝ) * friezeKaronskiLower n := by
      rw [Nat.cast_sub h10]
      linarith [Nat.floor_le (by linarith : 0 ≤ (2 / 3 : ℝ) * friezeKaronskiLower n)]
    classical
    have hcov : {G : SimpleGraph (Fin n) |
        friezeKaronskiLower n ≤ (maxDeg G : ℝ) ∧
        ¬ (∀ v ∈ highDegSet G (2 / 3), ∀ w ∈ highDegSet G (2 / 3),
          v ≠ w → (10 : ℕ∞) ≤ G.edist v w)} ⊆
        ⋃ k ∈ Finset.Icc 1 9, ⋃ u ∈ (Finset.univ : Finset (Fin (k + 1) ↪ Fin n)),
          ⋃ S₁ ∈ (Finset.univ \ Finset.univ.image u).powersetCard ℓ₀,
          ⋃ S₂ ∈ (Finset.univ \ Finset.univ.image u).powersetCard ℓ₀,
            {G : SimpleGraph (Fin n) |
              (∀ i : Fin k, G.Adj (u i.castSucc) (u i.succ)) ∧
              (∀ x ∈ S₁, G.Adj (u 0) x) ∧ (∀ y ∈ S₂, G.Adj (u (Fin.last k)) y)} := by
      intro G ⟨hlow, hnot⟩
      obtain ⟨k, hk, u, S₁, hS₁, S₂, hS₂, hadj, h1, h2⟩ :=
        highDegTwoThirds_bad_event_subset n ℓ₀ hℓ₀_ub G hlow hnot
      exact Set.mem_biUnion hk (Set.mem_biUnion (Finset.mem_univ u)
        (Set.mem_biUnion hS₁ (Set.mem_biUnion hS₂ ⟨hadj, h1, h2⟩)))
    have hexp_bound : (n : ℝ) * (Real.exp 1 * c / (ℓ₀ : ℝ)) ^ (2 * ℓ₀) ≤
        Real.exp (-(1 / 8 : ℝ) * L) := by
      have hℓ₀_r_pos : (0 : ℝ) < (ℓ₀ : ℝ) := Nat.cast_pos.mpr hℓ₀_pos
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hec_pos : 0 < Real.exp 1 * c := by positivity
      have hlog_lb : (9 / 10 : ℝ) * ℓ ≤ Real.log ((ℓ₀ : ℝ) / (Real.exp 1 * c)) := by
        have h2 := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right h58_le hec_pos.le)
        rw [show (5 / 8 : ℝ) * (L / ℓ) / (Real.exp 1 * c) =
            (5 / (8 * Real.exp 1 * c)) * (L / ℓ) by ring,
          Real.log_mul (by positivity) (div_pos hL_pos hll).ne',
          Real.log_div hL_pos.ne' hll.ne'] at h2
        have hℓ₃_le : ℓ₃ ≤ (1 / 60 : ℝ) * ℓ := (div_le_iff₀ hll).mp (by linarith [hθ_eq])
        have hC₀ : -(1 / 12 : ℝ) * ℓ ≤ C₀ := by linarith [neg_abs_le C₀]
        linarith
      have hprod : (9 / 8 : ℝ) * L ≤
          (2 * (ℓ₀ : ℝ)) * Real.log ((ℓ₀ : ℝ) / (Real.exp 1 * c)) :=
        calc (9 / 8 : ℝ) * L = ((5 / 4 : ℝ) * (L / ℓ)) * ((9 / 10 : ℝ) * ℓ) := by
              field_simp [hll.ne']; ring
          _ ≤ (2 * (ℓ₀ : ℝ)) * Real.log ((ℓ₀ : ℝ) / (Real.exp 1 * c)) :=
              mul_le_mul (by linarith) hlog_lb (by positivity) (by positivity)
      have hrpow : (Real.exp 1 * c / (ℓ₀ : ℝ)) ^ (2 * ℓ₀) =
          Real.exp (-((2 * (ℓ₀ : ℝ)) * Real.log ((ℓ₀ : ℝ) / (Real.exp 1 * c)))) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos hec_pos hℓ₀_r_pos),
          ← inv_div (ℓ₀ : ℝ) (Real.exp 1 * c), Real.log_inv]
        push_cast; congr 1; ring
      rw [hrpow, ← Real.exp_log hn_pos, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    refine (measureReal_mono hcov (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ ↦ (max c 1) ^ 9 * Real.exp (-(1 / 8 : ℝ) * L))
      fun k hk ↦ ?_).trans ?_
    · refine (edist_bad_prob_k_le hc n k ℓ₀ (Finset.mem_Icc.mp hk).1 hp).trans ?_
      have hk9 : k ≤ 9 := (Finset.mem_Icc.mp hk).2
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have h1' : (n.choose ℓ₀ : ℝ) * (c / (n : ℝ)) ^ ℓ₀ ≤
          (Real.exp 1 * c / (ℓ₀ : ℝ)) ^ ℓ₀ := by
        calc (n.choose ℓ₀ : ℝ) * (c / (n : ℝ)) ^ ℓ₀
            ≤ (Real.exp 1 * (n : ℝ) / (ℓ₀ : ℝ)) ^ ℓ₀ * (c / (n : ℝ)) ^ ℓ₀ :=
              mul_le_mul_of_nonneg_right (choose_le_exp_mul_div_pow n ℓ₀ hℓ₀_pos) (by positivity)
          _ = (Real.exp 1 * c / (ℓ₀ : ℝ)) ^ ℓ₀ := by rw [← mul_pow]; congr 1; field_simp [hn_ne]
      have hch : (n.choose ℓ₀ : ℝ) ^ 2 * (c / (n : ℝ)) ^ (2 * ℓ₀) ≤
          (Real.exp 1 * c / (ℓ₀ : ℝ)) ^ (2 * ℓ₀) := by
        simpa [mul_pow, ← pow_mul, mul_comm ℓ₀ 2] using pow_le_pow_left₀ (by positivity) h1' 2
      have heq_alg : (n : ℝ) ^ (k + 1) * (n.choose ℓ₀ : ℝ) ^ 2 * (c / (n : ℝ)) ^ (k + 2 * ℓ₀) =
          c ^ k * ((n : ℝ) * ((n.choose ℓ₀ : ℝ) ^ 2 * (c / (n : ℝ)) ^ (2 * ℓ₀))) := by
        calc (n : ℝ) ^ (k + 1) * (n.choose ℓ₀ : ℝ) ^ 2 * (c / (n : ℝ)) ^ (k + 2 * ℓ₀)
            = ((n : ℝ) * (n : ℝ) ^ k) * (n.choose ℓ₀ : ℝ) ^ 2 *
                ((c ^ k / (n : ℝ) ^ k) * (c / (n : ℝ)) ^ (2 * ℓ₀)) := by
              rw [pow_succ', pow_add, div_pow]
          _ = c ^ k * ((n : ℝ) * ((n.choose ℓ₀ : ℝ) ^ 2 * (c / (n : ℝ)) ^ (2 * ℓ₀))) := by
              field_simp [hn_ne]
      rw [heq_alg]
      have hck : c ^ k ≤ (max c 1) ^ 9 :=
        (pow_le_pow_left₀ hc.le (le_max_left c 1) k).trans
          (pow_le_pow_right₀ (le_max_right c 1) hk9)
      exact mul_le_mul hck ((mul_le_mul_of_nonneg_left hch (by positivity)).trans hexp_bound)
        (by positivity) (by positivity)
    · rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; norm_num; ring_nf; rfl
  have hlim : Tendsto (fun n : ℕ ↦ 9 * (max c 1) ^ 9 * Real.exp (-(1 / 8 : ℝ) * Real.log (n : ℝ)))
      atTop (nhds 0) := by
    have hlog_atTop : Tendsto (fun n : ℕ ↦ (1 / 8 : ℝ) * Real.log (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hneg_atBot : Tendsto (fun n : ℕ ↦ -(1 / 8 : ℝ) * Real.log (n : ℝ)) atTop atBot :=
      (Filter.tendsto_neg_atBot_iff.mpr hlog_atTop).congr fun n ↦ by ring
    simpa using (tendsto_const_nhds (x := 9 * (max c 1) ^ 9)).mul
      (Real.tendsto_exp_atBot.comp hneg_atBot)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound hlim

/-! ### 3. No Small Connected Good Degree Tuples -/

private noncomputable def lem2ExtEdges (n m s : ℕ) : ℕ :=
  ⌈(1 + (thetaParam n) ^ ((1 : ℝ) / 3)) * friezeKaronskiLower n⌉₊ - m * (s - 1)

private lemma lem2ExtEdges_def (n m s : ℕ) :
    lem2ExtEdges n m s =
      ⌈(1 + (thetaParam n) ^ ((1 : ℝ) / 3)) * friezeKaronskiLower n⌉₊ - m * (s - 1) := rfl

private lemma no_goodTuple_of_le_one {n m : ℕ} {G : SimpleGraph (Fin n)}
    (hθ : 0 < thetaParam n) (hmax : 1 ≤ maxDeg G) (hm : m ≤ 1) (w : Fin m ↪ Fin n) :
    ¬ IsGoodDegreeTuple G (fun i ↦ deg G (w i)) := by
  intro hgood; rw [isGoodDegreeTuple_iff] at hgood
  have hsum : ∑ i : Fin m, (deg G (w i) : ℝ) ≤ (maxDeg G : ℝ) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · simp
    · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      exact Nat.cast_le.mpr (deg_le_maxDeg G (w 0))
  have hθ3 : 0 < (thetaParam n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hθ _
  have hmax_pos : (0 : ℝ) < (maxDeg G : ℝ) := Nat.cast_pos.mpr hmax
  nlinarith [hgood.2]

private lemma goodTuple_connected_bad_event_subset {n m s K₀ : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (hS_card : S.card = s) (hconn : (G.induce (S : Set (Fin n))).Connected)
    (w : Fin m ↪ Fin n) (hwS : ∀ i, w i ∈ S)
    (hdeg_sum : K₀ + m * (s - 1) ≤ ∑ i : Fin m, deg G (w i)) :
    ∃ E_S ∈ ((S.offDiag).image (fun p : Fin n × Fin n ↦ s(p.1, p.2))).powersetCard (s - 1),
    ∃ w' : Fin m ↪ (S : Set (Fin n)),
    ∃ F ∈ (Finset.univ.biUnion fun i : Fin m ↦
        (Finset.univ \ S).image (fun u : Fin n ↦ s((w' i).1, u))).powersetCard K₀,
      (∀ e ∈ E_S, e ∈ G.edgeSet) ∧ (∀ e ∈ F, e ∈ G.edgeSet) := by
  classical
  let H := G.induce (S : Set (Fin n))
  have hcard_S : Fintype.card (S : Set (Fin n)) = s :=
    (Fintype.card_of_subtype S fun _ ↦ Iff.rfl).trans hS_card
  have hH_edges : s - 1 ≤ H.edgeFinset.card :=
    hcard_S ▸ card_sub_one_le_card_edgeFinset_of_connected H hconn
  obtain ⟨E₀, hE₀_sub, hE₀_card⟩ := Finset.exists_subset_card_eq hH_edges
  let mapSub : Sym2 (S : Set (Fin n)) → Sym2 (Fin n) := Sym2.map Subtype.val
  have hmap_inj : Function.Injective mapSub := Sym2.map.injective Subtype.val_injective
  let E_S : Finset (Sym2 (Fin n)) := E₀.image mapSub
  have hE_S_mem : E_S ∈ ((S.offDiag).image (fun p : Fin n × Fin n ↦ s(p.1, p.2))).powersetCard
      (s - 1) := by
    refine Finset.mem_powersetCard.mpr ⟨fun e he ↦ ?_, ?_⟩
    · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
      induction e₀ using Sym2.ind with | _ a b =>
      have hadj : H.Adj a b := (mem_edgeFinset).mp (hE₀_sub he₀)
      exact Finset.mem_image.mpr ⟨(a.1, b.1),
        Finset.mem_offDiag.mpr ⟨a.2, b.2, Subtype.coe_ne_coe.mpr hadj.ne⟩, rfl⟩
    · rw [Finset.card_image_of_injective _ hmap_inj, hE₀_card]
  have hE_S_edges : ∀ e ∈ E_S, e ∈ G.edgeSet := fun e he ↦ by
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
    induction e₀ using Sym2.ind with | _ a b =>
    have hadj : G.Adj a.1 b.1 := (mem_edgeFinset).mp (hE₀_sub he₀)
    simpa [mapSub] using hadj
  let w' : Fin m ↪ (S : Set (Fin n)) :=
    ⟨fun i ↦ ⟨w i, hwS i⟩, fun _ _ h ↦ w.injective (congrArg Subtype.val h)⟩
  let E_ext : Finset (Sym2 (Fin n)) := Finset.univ.biUnion fun i : Fin m ↦
    ((G.neighborFinset (w i)) \ S).image (fun u ↦ s((w' i).1, u))
  have hE_ext_sub : E_ext ⊆ Finset.univ.biUnion fun i : Fin m ↦
      (Finset.univ \ S).image (fun u : Fin n ↦ s((w' i).1, u)) := fun e he ↦ by
    obtain ⟨i, hi, he_im⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.image_subset_image
      (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl) he_im⟩
  have hdisj_ext : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) fun i ↦
      ((G.neighborFinset (w i)) \ S).image (fun u ↦ s((w' i).1, u)) := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨u₂, hu₂, heq⟩ := Finset.mem_image.mp he₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hij (w.injective h1).symm
      · exact (Finset.mem_sdiff.mp hu₂).2 (h2 ▸ hwS i)
  have hE_ext_card : K₀ ≤ E_ext.card := by
    have hcard_eq : E_ext.card = ∑ i : Fin m, ((G.neighborFinset (w i)) \ S).card := by
      rw [Finset.card_biUnion hdisj_ext]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.card_image_of_injective _ fun _ _ hu ↦ ?_
      rcases Sym2.eq_iff.mp hu with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    have hdeg_i : ∀ i : Fin m, deg G (w i) ≤ ((G.neighborFinset (w i)) \ S).card + (s - 1) :=
      fun i ↦ by
        have hsub : G.neighborFinset (w i) ⊆ (G.neighborFinset (w i) \ S) ∪ S.erase (w i) :=
          fun u hu ↦ by
            by_cases huS : u ∈ S
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
                ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp hu)).symm, huS⟩)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, huS⟩)
        have h3 : (S.erase (w i)).card = s - 1 := by
          rw [Finset.card_erase_of_mem (hwS i), hS_card]
        have h4 : (G.neighborFinset (w i)).card = deg G (w i) := by
          rw [G.card_neighborFinset_eq_degree, deg_eq_degree]
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _) |>.trans_eq
          (by rw [h3]) |>.trans_eq' (by rw [h4])
    have hsum_i := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ ↦ hdeg_i i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← hcard_eq] at hsum_i; omega
  obtain ⟨F, hF_sub, hF_card⟩ := Finset.exists_subset_card_eq hE_ext_card
  have hF_edges : ∀ e ∈ F, e ∈ G.edgeSet := fun e he ↦ by
    obtain ⟨i, _, he_im⟩ := Finset.mem_biUnion.mp (hF_sub he)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he_im
    exact (G.mem_neighborFinset (w i) u).mp (Finset.mem_sdiff.mp hu).1
  exact ⟨E_S, hE_S_mem, w', F, Finset.mem_powersetCard.mpr ⟨hF_sub.trans hE_ext_sub, hF_card⟩,
    hE_S_edges, hF_edges⟩

private lemma connected_goodTuple_pair_prob {n m s K₀ : ℕ} (c : ℝ) (S : Finset (Fin n))
    {E_S : Finset (Sym2 (Fin n))}
    (hE_S : E_S ∈ ((S.offDiag).image (fun p : Fin n × Fin n ↦ s(p.1, p.2))).powersetCard (s - 1))
    (w' : Fin m ↪ (S : Set (Fin n)))
    {F : Finset (Sym2 (Fin n))}
    (hF : F ∈ (Finset.univ.biUnion fun i : Fin m ↦
        (Finset.univ \ S).image (fun u : Fin n ↦ s((w' i).1, u))).powersetCard K₀) :
    (sparseGnp c n).real {G : SimpleGraph (Fin n) |
        (∀ e ∈ E_S, e ∈ G.edgeSet) ∧ (∀ e ∈ F, e ∈ G.edgeSet)} =
      (sparseProb c n : ℝ) ^ ((s - 1) + K₀) := by
  classical
  have hE_S' := Finset.mem_powersetCard.mp hE_S
  have hF' := Finset.mem_powersetCard.mp hF
  have hdiag : ∀ e ∈ E_S ∪ F, ¬e.IsDiag := fun e he ↦ by
    rcases Finset.mem_union.mp he with heS | heF
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hE_S'.1 heS)
      exact Sym2.mk_isDiag_iff.not.mpr (Finset.mem_offDiag.mp hp).2.2
    · obtain ⟨i, _, he_im⟩ := Finset.mem_biUnion.mp (hF'.1 heF)
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he_im; rw [Sym2.mk_isDiag_iff]
      intro heq; exact (Finset.mem_sdiff.mp hu).2 (heq ▸ (w' i).2)
  have hdisj : Disjoint E_S F := Finset.disjoint_left.mpr fun e heS heF ↦ by
    obtain ⟨p, hp, heq1⟩ := Finset.mem_image.mp (hE_S'.1 heS)
    obtain ⟨i, _, he_im⟩ := Finset.mem_biUnion.mp (hF'.1 heF)
    obtain ⟨u, hu, heq2⟩ := Finset.mem_image.mp he_im
    have hp_mem := Finset.mem_offDiag.mp hp; have huS : u ∉ S := (Finset.mem_sdiff.mp hu).2
    rcases Sym2.eq_iff.mp (heq1.trans heq2.symm) with ⟨_, h⟩ | ⟨h, _⟩
    · exact huS (h ▸ hp_mem.2.1)
    · exact huS (h ▸ hp_mem.1)
  have hset : {G : SimpleGraph (Fin n) |
      (∀ e ∈ E_S, e ∈ G.edgeSet) ∧ (∀ e ∈ F, e ∈ G.edgeSet)} =
      {G : SimpleGraph (Fin n) | ∀ e ∈ E_S ∪ F, e ∈ G.edgeSet} := by
    ext G; simp only [Set.mem_ofPred_eq, Finset.mem_union]
    exact ⟨fun ⟨h1, h2⟩ e he ↦ he.elim (h1 e) (h2 e),
      fun h ↦ ⟨fun e he ↦ h e (Or.inl he), fun e he ↦ h e (Or.inr he)⟩⟩
  rw [hset, prob_edgeFinset_subset_eq c (E_S ∪ F) hdiag,
    Finset.card_union_of_disjoint hdisj, hE_S'.2, hF'.2]

private lemma goodTuple_ms_prob_le {c : ℝ} (hc : 0 < c) {n m s K₀ : ℕ}
    (hp : (sparseProb c n : ℝ) = c / (n : ℝ)) (hn : 0 < n) (hs2 : 2 ≤ s) (hm_le_s : m ≤ s)
    (hK₀ : 1 ≤ K₀) :
    (sparseGnp c n).real (⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      ⋃ E_S ∈ ((S.offDiag).image (fun p : Fin n × Fin n ↦ s(p.1, p.2))).powersetCard (s - 1),
      ⋃ w' ∈ (Finset.univ : Finset (Fin m ↪ (S : Set (Fin n)))),
      ⋃ F ∈ (Finset.univ.biUnion fun i : Fin m ↦
          (Finset.univ \ S).image (fun u : Fin n ↦ s((w' i).1, u))).powersetCard K₀,
        {G : SimpleGraph (Fin n) |
          (∀ e ∈ E_S, e ∈ G.edgeSet) ∧ (∀ e ∈ F, e ∈ G.edgeSet)}) ≤
      (n : ℝ) * ((Real.exp 1) ^ 2 * max c 1 * (s : ℝ)) ^ s *
        (Real.exp 1 * c * (m : ℝ) / (K₀ : ℝ)) ^ K₀ := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let tail : ℝ := (s.descFactorial m : ℝ) * ((m * n).choose K₀ : ℝ) * (c / (n : ℝ)) ^ ((s - 1) + K₀)
  have hsum_S : (sparseGnp c n).real (⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      ⋃ E_S ∈ ((S.offDiag).image (fun p : Fin n × Fin n ↦ s(p.1, p.2))).powersetCard (s - 1),
      ⋃ w' ∈ (Finset.univ : Finset (Fin m ↪ (S : Set (Fin n)))),
      ⋃ F ∈ (Finset.univ.biUnion fun i : Fin m ↦
          (Finset.univ \ S).image (fun u : Fin n ↦ s((w' i).1, u))).powersetCard K₀,
        {G : SimpleGraph (Fin n) |
          (∀ e ∈ E_S, e ∈ G.edgeSet) ∧ (∀ e ∈ F, e ∈ G.edgeSet)}) ≤
      (n.choose s : ℝ) * (((s * (s - 1)).choose (s - 1) : ℝ) * tail) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ ((s * (s - 1)).choose (s - 1) : ℝ) * tail)
      fun S hS ↦ ?_).trans ?_
    · have hS_card : S.card = s := (Finset.mem_powersetCard.mp hS).2
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ ↦ tail) fun E_S hES ↦ ?_).trans ?_
      · refine (measureReal_biUnion_finset_le _ _).trans ?_
        refine (Finset.sum_le_sum (g := fun _ ↦ ((m * n).choose K₀ : ℝ) *
            (c / (n : ℝ)) ^ ((s - 1) + K₀)) fun w' _ ↦ ?_).trans ?_
        · refine (measureReal_biUnion_finset_le _ _).trans ?_
          have hF_term : ∀ F ∈ (Finset.univ.biUnion fun i : Fin m ↦
              (Finset.univ \ S).image (fun u : Fin n ↦ s((w' i).1, u))).powersetCard K₀,
              (sparseGnp c n).real
                {G | (∀ e ∈ E_S, e ∈ G.edgeSet) ∧ (∀ e ∈ F, e ∈ G.edgeSet)} =
              (c / (n : ℝ)) ^ ((s - 1) + K₀) := fun F hF ↦ by
            rw [connected_goodTuple_pair_prob c S hES w' hF, hp]
          rw [Finset.sum_congr rfl hF_term, Finset.sum_const, Finset.card_powersetCard,
            nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.choose_le_choose K₀ (Finset.card_biUnion_le.trans (by
            calc ∑ _i : Fin m, ((Finset.univ \ S).image _).card
                ≤ ∑ _i : Fin m, (Finset.univ \ S).card :=
                  Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
              _ ≤ ∑ _i : Fin m, n := Finset.sum_le_sum fun _ _ ↦
                  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
              _ = m * n := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]))
        · have hcard_S : Fintype.card (S : Set (Fin n)) = s :=
            (Fintype.card_of_subtype S fun _ ↦ Iff.rfl).trans hS_card
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
            hcard_S, Fintype.card_fin]
          dsimp only [tail]; ring_nf; rfl
      · rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hES_le : ((S.offDiag).image (fun p : Fin n × Fin n ↦ s(p.1, p.2))).card ≤
            s * (s - 1) := Finset.card_image_le.trans
          (by rw [Finset.offDiag_card, hS_card, ← Nat.mul_sub_one])
        exact_mod_cast Nat.choose_le_choose (s - 1) hES_le
    · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
  refine hsum_S.trans ?_
  have hs1 : 1 ≤ s := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs1
  have hpart1 : (n.choose s : ℝ) * ((s * (s - 1)).choose (s - 1) : ℝ) *
      (s.descFactorial m : ℝ) * (c / (n : ℝ)) ^ (s - 1) ≤
      (n : ℝ) * ((Real.exp 1) ^ 2 * max c 1 * (s : ℝ)) ^ s := by
    have hch1 := choose_le_exp_mul_div_pow n s hs1
    have hch2 := choose_mul_pred_le s hs2
    have hdesc : (s.descFactorial m : ℝ) ≤ (s : ℝ) ^ m := by
      exact_mod_cast Nat.descFactorial_le_pow s m
    have hc_le : (c / (n : ℝ)) ^ (s - 1) ≤ (max c 1 / (n : ℝ)) ^ (s - 1) :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (le_max_left c 1) hn_pos.le) _
    have h1 : (n.choose s : ℝ) * ((s * (s - 1)).choose (s - 1) : ℝ) *
        (s.descFactorial m : ℝ) * (c / (n : ℝ)) ^ (s - 1) ≤
        (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s * (Real.exp 1 * (s : ℝ)) ^ (s - 1) *
          (s : ℝ) ^ m * (max c 1 / (n : ℝ)) ^ (s - 1) := by gcongr
    have heq : (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s * (Real.exp 1 * (s : ℝ)) ^ (s - 1) *
          (s : ℝ) ^ m * (max c 1 / (n : ℝ)) ^ (s - 1) =
        (n : ℝ) * ((Real.exp 1) ^ s * (Real.exp 1) ^ (s - 1)) *
          ((s : ℝ) ^ (s - 1) / (s : ℝ) ^ s) * (s : ℝ) ^ m * (max c 1) ^ (s - 1) := by
      rw [div_pow, div_pow, mul_pow, mul_pow,
        show (n : ℝ) ^ s = (n : ℝ) * (n : ℝ) ^ (s - 1) by rw [← pow_succ', Nat.sub_add_cancel hs1]]
      field_simp [hn_pos.ne', hs_pos.ne']
    have h_exp : (Real.exp 1) ^ s * (Real.exp 1) ^ (s - 1) ≤ ((Real.exp 1) ^ 2) ^ s := by
      have : (Real.exp 1) ^ (s - 1) ≤ (Real.exp 1) ^ s :=
        pow_le_pow_right₀ (Real.one_le_exp zero_le_one) (Nat.sub_le s 1)
      calc (Real.exp 1) ^ s * (Real.exp 1) ^ (s - 1)
          ≤ (Real.exp 1) ^ s * (Real.exp 1) ^ s := mul_le_mul_of_nonneg_left this (by positivity)
        _ = ((Real.exp 1) ^ 2) ^ s := by rw [← pow_add, ← two_mul, pow_mul]
    have h_sdiv : (s : ℝ) ^ (s - 1) / (s : ℝ) ^ s ≤ 1 :=
      (div_le_one (pow_pos hs_pos s)).mpr (pow_le_pow_right₀ hs_ge1 (Nat.sub_le s 1))
    have h_sm : (s : ℝ) ^ m ≤ (s : ℝ) ^ s := pow_le_pow_right₀ hs_ge1 hm_le_s
    have h_c : (max c 1) ^ (s - 1) ≤ (max c 1) ^ s :=
      pow_le_pow_right₀ (le_max_right c 1) (Nat.sub_le s 1)
    refine h1.trans (heq.symm ▸ ?_)
    calc (n : ℝ) * ((Real.exp 1) ^ s * (Real.exp 1) ^ (s - 1)) *
          ((s : ℝ) ^ (s - 1) / (s : ℝ) ^ s) * (s : ℝ) ^ m * (max c 1) ^ (s - 1)
        ≤ (n : ℝ) * ((Real.exp 1) ^ 2) ^ s * 1 * (s : ℝ) ^ s * (max c 1) ^ s := by gcongr
      _ = (n : ℝ) * ((Real.exp 1) ^ 2 * max c 1 * (s : ℝ)) ^ s := by
          rw [mul_one, mul_pow, mul_pow]; ring
  have hpart2 : ((m * n).choose K₀ : ℝ) * (c / (n : ℝ)) ^ K₀ ≤
      (Real.exp 1 * c * (m : ℝ) / (K₀ : ℝ)) ^ K₀ := by
    calc ((m * n).choose K₀ : ℝ) * (c / (n : ℝ)) ^ K₀
        ≤ (Real.exp 1 * ((m * n : ℕ) : ℝ) / (K₀ : ℝ)) ^ K₀ * (c / (n : ℝ)) ^ K₀ :=
          mul_le_mul_of_nonneg_right (choose_le_exp_mul_div_pow (m * n) K₀ hK₀) (by positivity)
      _ = (Real.exp 1 * c * (m : ℝ) / (K₀ : ℝ)) ^ K₀ := by
          rw [← mul_pow]; congr 1; push_cast
          have hK₀_ne : (K₀ : ℝ) ≠ 0 := by positivity
          field_simp [hn_pos.ne', hK₀_ne]
  calc (n.choose s : ℝ) * (((s * (s - 1)).choose (s - 1) : ℝ) * tail)
      = ((n.choose s : ℝ) * ((s * (s - 1)).choose (s - 1) : ℝ) *
          (s.descFactorial m : ℝ) * (c / (n : ℝ)) ^ (s - 1)) *
        (((m * n).choose K₀ : ℝ) * (c / (n : ℝ)) ^ K₀) := by dsimp only [tail]; rw [pow_add]; ring
    _ ≤ ((n : ℝ) * ((Real.exp 1) ^ 2 * max c 1 * (s : ℝ)) ^ s) *
          (Real.exp 1 * c * (m : ℝ) / (K₀ : ℝ)) ^ K₀ :=
        mul_le_mul hpart1 hpart2 (by positivity) (by positivity)

private lemma eventually_lem2_analytic {c : ℝ} (hc : 0 < c) (slack : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (sparseProb c n : ℝ) = c / (n : ℝ) ∧ 2 ≤ n ∧ 0 < thetaParam n ∧ 0 < epsParam n ∧
      1 ≤ friezeKaronskiLower n ∧
      ∃ K_min : ℝ, 0 < K_min ∧
        (∀ m s : ℕ, (m : ℝ) ≤ 2 / epsParam n → s ≤ 3 * m + slack →
          (s : ℝ) ≤ 8 / epsParam n ∧ 1 ≤ lem2ExtEdges n m s ∧
          K_min ≤ (lem2ExtEdges n m s : ℝ)) ∧
        (∀ m s : ℕ, (m : ℝ) ≤ 2 / epsParam n → s ≤ 3 * m + slack →
          (n : ℝ) * ((Real.exp 1) ^ 2 * max c 1 * (s : ℝ)) ^ s *
              (Real.exp 1 * c * (m : ℝ) / (lem2ExtEdges n m s : ℝ)) ^ lem2ExtEdges n m s ≤
            (n : ℝ) * (8 * (Real.exp 1) ^ 2 * max c 1 / epsParam n) ^ (8 / epsParam n) *
              (2 * Real.exp 1 * c / (epsParam n * K_min)) ^ K_min) ∧
        (32 / thetaParam n) * ((n : ℝ) *
          (8 * (Real.exp 1) ^ 2 * max c 1 / epsParam n) ^ (8 / epsParam n) *
          (2 * Real.exp 1 * c / (epsParam n * K_min)) ^ K_min) ≤
          Real.exp (-(1 / 4 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) := by
  let C₁ : ℝ := Real.log (2 * Real.exp 1 * c)
  let C₂ : ℝ := 8 * (Real.exp 1) ^ 2 * max c 1
  have hC₂_ge1 : 1 ≤ C₂ := by
    have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hc1 : 1 ≤ max c 1 := le_max_right c 1
    dsimp only [C₂]; nlinarith only [hexp1, hc1]
  have hθ_half := (tendsto_order.mp tendsto_thetaParam_zero).2 (1 : ℝ) one_pos
  have hθ23 := (tendsto_order.mp tendsto_thetaParam_rpow_one_third_zero).2 (1 / 12 : ℝ)
    (by norm_num)
  have hε_small := (tendsto_order.mp tendsto_epsParam_zero).2 (2 / ((slack : ℝ) + 2))
    (by positivity)
  have hll3_lt := (tendsto_order.mp tendsto_log_log_cube_div_log_zero).2 (1 / 256 : ℝ)
    (by norm_num)
  have hll_big := tendsto_log_log_atTop.eventually_ge_atTop (|Real.log C₂| + Real.log 32 + 2)
  have hlll_big := tendsto_log_log_log_atTop.eventually_ge_atTop (4 * |C₁| + 4)
  filter_upwards [eventually_sparseProb_coe_eq hc, eventually_ge_atTop (2 : ℕ),
    eventually_log_log_pos, eventually_log_log_log_pos, eventually_thetaParam_pos,
    eventually_epsParam_pos, hθ_half, hθ23, hε_small, hll3_lt, hll_big, hlll_big,
    tendsto_friezeKaronskiLower_atTop.eventually_ge_atTop 1] with
    n hp hn2 hll hlll hθ_pos hε_pos hθ1 hθ23_lt hε_sm hll3_lt hll_big hlll_big hF1
  set L : ℝ := Real.log (n : ℝ); set ℓ : ℝ := Real.log L; set ℓ₃ : ℝ := Real.log ℓ
  set θ : ℝ := thetaParam n; set ε : ℝ := epsParam n
  have hθ_eq : θ = 4 * ℓ₃ / ℓ := thetaParam_def n
  have hε_eq : ε = Real.sqrt θ := epsParam_def n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hℓ_ge2 : 2 ≤ ℓ := by
    have : 0 ≤ |Real.log C₂| + Real.log 32 :=
      add_nonneg (abs_nonneg _) (Real.log_nonneg (by norm_num))
    linarith
  have hℓ₃_ge4 : 4 ≤ ℓ₃ := by linarith [abs_nonneg C₁]
  have hε_le1 : ε ≤ 1 := by rw [hε_eq]; exact Real.sqrt_le_one.mpr hθ1.le
  have hθ_ge_invℓ : 1 / ℓ ≤ θ := by
    rw [hθ_eq]; exact div_le_div_of_nonneg_right (by linarith) hll.le
  have hθ_le_ε : θ ≤ ε := by
    rw [hε_eq]; exact (Real.sqrt_sq hθ_pos.le).symm.trans_le
      (Real.sqrt_le_sqrt (by nlinarith only [hθ_pos, hθ1]))
  have hinvθ_le_ℓ : θ⁻¹ ≤ ℓ := by
    simpa [one_div] using (one_div_le hθ_pos hll).mpr (by simpa [one_div] using hθ_ge_invℓ)
  have hinvε_le_ℓ : ε⁻¹ ≤ ℓ := (inv_anti₀ hθ_pos hθ_le_ε).trans hinvθ_le_ℓ
  have hθ_le_θ13 : θ ≤ θ ^ ((1 : ℝ) / 3) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hθ_pos hθ1.le (by norm_num : (1 : ℝ) / 3 ≤ 1)
  have hθ13_nn : 0 ≤ θ ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hθ_pos.le _
  have hθ_div_θ13 : θ ≤ (1 / 12 : ℝ) * θ ^ ((1 : ℝ) / 3) := by
    have hsq : θ = θ ^ ((1 : ℝ) / 3) * (θ ^ ((1 : ℝ) / 3)) ^ 2 := by
      rw [← pow_succ', ← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le]; norm_num
    have h2 : (θ ^ ((1 : ℝ) / 3)) ^ 2 ≤ 1 / 144 := by nlinarith only [hθ23_lt, hθ13_nn]
    calc θ = θ ^ ((1 : ℝ) / 3) * (θ ^ ((1 : ℝ) / 3)) ^ 2 := hsq
      _ ≤ θ ^ ((1 : ℝ) / 3) * (1 / 144 : ℝ) := mul_le_mul_of_nonneg_left h2 hθ13_nn
      _ ≤ (1 / 12 : ℝ) * θ ^ ((1 : ℝ) / 3) := by linarith only [hθ13_nn]
  have hcross : θ ^ ((1 : ℝ) / 3) * θ ≤ (1 / 12 : ℝ) * θ ^ ((1 : ℝ) / 3) :=
    (mul_le_mul_of_nonneg_right hθ23_lt.le hθ_pos.le).trans
      (mul_le_mul_of_nonneg_left hθ_le_θ13 (by norm_num))
  have hslack_le : (slack : ℝ) ≤ 2 / ε := (le_div_iff₀ hε_pos).mpr (by
    have hlt : ε * ((slack : ℝ) + 2) < 2 := (lt_div_iff₀ (by positivity)).mp hε_sm
    rw [mul_add] at hlt; linarith only [hlt, hε_pos])
  have hll3_L : ℓ ^ 3 ≤ (1 / 256 : ℝ) * L := ((div_lt_iff₀ hL_pos).mp hll3_lt).le
  set K_min : ℝ := (L / ℓ) * (1 + (3 / 4 : ℝ) * θ ^ ((1 : ℝ) / 3))
  have hK_min_pos : 0 < K_min := by positivity
  have hLℓ_nn : 0 ≤ L / ℓ := div_nonneg hL_pos.le hll.le
  have hℓ2_L : ℓ ^ 2 ≤ L / ℓ := (le_div_iff₀ hll).mpr (by
    calc ℓ ^ 2 * ℓ = ℓ ^ 3 := by ring
      _ ≤ (1 / 256 : ℝ) * L := hll3_L
      _ ≤ L := by linarith only [hL_pos])
  have hK_min_lb : L / ℓ ≤ K_min := le_mul_of_one_le_right hLℓ_nn (by linarith only [hθ13_nn])
  have hms_prod_bound : (2 / ε) * (8 / ε) ≤ (1 / 8 : ℝ) * (L / ℓ) * θ ^ ((1 : ℝ) / 3) := by
    have h1 : (2 / ε) * (8 / ε) ≤ 16 * ℓ := by
      rw [div_mul_div_comm, show (2 : ℝ) * 8 = 16 by norm_num, ← sq, epsParam_sq hθ_pos.le,
        div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinvθ_le_ℓ (by norm_num)
    have h2 : 16 * ℓ ≤ (1 / 8 : ℝ) * (L / ℓ) * (1 / ℓ) :=
      calc 16 * ℓ = (128 * ℓ ^ 3) / (8 * ℓ ^ 2) := by field_simp [hll.ne']; ring
        _ ≤ L / (8 * ℓ ^ 2) :=
          div_le_div_of_nonneg_right (by linarith only [hll3_L, hL_pos]) (by positivity)
        _ = (1 / 8 : ℝ) * (L / ℓ) * (1 / ℓ) := by ring
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
      (hθ_ge_invℓ.trans hθ_le_θ13) (by positivity)))
  have hms_bounds : ∀ m s : ℕ, (m : ℝ) ≤ 2 / ε → s ≤ 3 * m + slack →
      (s : ℝ) ≤ 8 / ε ∧ 1 ≤ lem2ExtEdges n m s ∧ K_min ≤ (lem2ExtEdges n m s : ℝ) := by
    intro m s hm_le hs_le
    have hs8 : (s : ℝ) ≤ 8 / ε :=
      calc (s : ℝ) ≤ 3 * (m : ℝ) + (slack : ℝ) := by exact_mod_cast hs_le
        _ ≤ 3 * (2 / ε) + 2 / ε := by gcongr
        _ = 8 / ε := by ring
    have hms_ub : ((m * (s - 1) : ℕ) : ℝ) ≤ (1 / 8 : ℝ) * (L / ℓ) * θ ^ ((1 : ℝ) / 3) :=
      calc ((m * (s - 1) : ℕ) : ℝ) = (m : ℝ) * ((s - 1 : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (2 / ε) * (8 / ε) :=
          mul_le_mul hm_le ((Nat.cast_le.mpr (Nat.sub_le s 1)).trans hs8)
            (Nat.cast_nonneg _) (by positivity)
        _ ≤ (1 / 8 : ℝ) * (L / ℓ) * θ ^ ((1 : ℝ) / 3) := hms_prod_bound
    have hF_eq : friezeKaronskiLower n = (L / ℓ) * (1 - (3 / 4 : ℝ) * θ) := by
      rw [friezeKaronskiLower_def, hθ_eq]; dsimp only [ℓ₃, ℓ, L]; field_simp [hll.ne']
    have hprod_lb : (L / ℓ) * (1 + (7 / 8 : ℝ) * θ ^ ((1 : ℝ) / 3)) ≤
        (1 + θ ^ ((1 : ℝ) / 3)) * friezeKaronskiLower n := by
      rw [hF_eq, show (1 + θ ^ ((1 : ℝ) / 3)) * ((L / ℓ) * (1 - (3 / 4 : ℝ) * θ)) =
        (L / ℓ) * (1 + θ ^ ((1 : ℝ) / 3) - (3 / 4 : ℝ) * θ -
          (3 / 4 : ℝ) * (θ ^ ((1 : ℝ) / 3) * θ)) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith only [hθ_div_θ13, hcross]) hLℓ_nn
    have h18 : (1 / 8 : ℝ) * (L / ℓ) * θ ^ ((1 : ℝ) / 3) ≤
        (L / ℓ) * (1 + (7 / 8 : ℝ) * θ ^ ((1 : ℝ) / 3)) := by
      rw [show (1 / 8 : ℝ) * (L / ℓ) * θ ^ ((1 : ℝ) / 3) =
        (L / ℓ) * ((1 / 8 : ℝ) * θ ^ ((1 : ℝ) / 3)) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith only [hθ13_nn]) hLℓ_nn
    have hceil_le := Nat.le_ceil ((1 + θ ^ ((1 : ℝ) / 3)) * friezeKaronskiLower n)
    have hsub_le_nat : m * (s - 1) ≤ ⌈(1 + θ ^ ((1 : ℝ) / 3)) * friezeKaronskiLower n⌉₊ :=
      Nat.cast_le.mp (hms_ub.trans (h18.trans (hprod_lb.trans hceil_le)))
    have hK_ge : K_min ≤ (lem2ExtEdges n m s : ℝ) := by
      rw [lem2ExtEdges_def, Nat.cast_sub hsub_le_nat]
      have hgap : (L / ℓ) * (1 + (3 / 4 : ℝ) * θ ^ ((1 : ℝ) / 3)) ≤
          (L / ℓ) * (1 + (7 / 8 : ℝ) * θ ^ ((1 : ℝ) / 3)) -
            (1 / 8 : ℝ) * (L / ℓ) * θ ^ ((1 : ℝ) / 3) := by ring_nf; rfl
      dsimp only [K_min]; linarith only [hgap, hprod_lb, hms_ub, hceil_le]
    have h1_K : (1 : ℝ) ≤ K_min :=
      (le_trans (by nlinarith only [hℓ_ge2]) hℓ2_L).trans hK_min_lb
    exact ⟨hs8, Nat.one_le_cast.mp (h1_K.trans hK_ge), hK_ge⟩
  have h2ec_le : 2 * Real.exp 1 * c / ε ≤ K_min := by
    have hC_bound : 2 * Real.exp 1 * c ≤ ℓ := by
      have hex : 2 * Real.exp 1 * c = Real.exp C₁ := by
        dsimp only [C₁]; rw [Real.exp_log (by positivity)]
      rw [hex]
      calc Real.exp C₁ ≤ Real.exp |C₁| := Real.exp_le_exp.mpr (le_abs_self C₁)
        _ ≤ Real.exp ℓ₃ := Real.exp_le_exp.mpr (by linarith [abs_nonneg C₁])
        _ = ℓ := Real.exp_log hll
    calc 2 * Real.exp 1 * c / ε = (2 * Real.exp 1 * c) * ε⁻¹ := div_eq_mul_inv _ _
      _ ≤ ℓ * ℓ := mul_le_mul hC_bound hinvε_le_ℓ (by positivity) hll.le
      _ = ℓ ^ 2 := (sq ℓ).symm
      _ ≤ L / ℓ := hℓ2_L
      _ ≤ K_min := hK_min_lb
  have hterm_bound : ∀ m s : ℕ, (m : ℝ) ≤ 2 / ε → s ≤ 3 * m + slack →
      (n : ℝ) * ((Real.exp 1) ^ 2 * max c 1 * (s : ℝ)) ^ s *
          (Real.exp 1 * c * (m : ℝ) / (lem2ExtEdges n m s : ℝ)) ^ lem2ExtEdges n m s ≤
        (n : ℝ) * (C₂ / ε) ^ (8 / ε) * (2 * Real.exp 1 * c / (ε * K_min)) ^ K_min := by
    intro m s hm_le hs_le
    obtain ⟨hs8, _, hK_ge⟩ := hms_bounds m s hm_le hs_le
    have hp1 : ((Real.exp 1) ^ 2 * max c 1 * (s : ℝ)) ^ s ≤ (C₂ / ε) ^ (8 / ε) := by
      have hbase : (Real.exp 1) ^ 2 * max c 1 * (s : ℝ) ≤ C₂ / ε :=
        calc (Real.exp 1) ^ 2 * max c 1 * (s : ℝ)
            ≤ (Real.exp 1) ^ 2 * max c 1 * (8 / ε) := by gcongr
          _ = C₂ / ε := by dsimp only [C₂]; ring
      refine (pow_le_pow_left₀ (by positivity) hbase s).trans ?_
      rw [← Real.rpow_natCast (C₂ / ε) s]
      exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hε_pos).mpr (hε_le1.trans hC₂_ge1)) hs8
    have hp2 : (Real.exp 1 * c * (m : ℝ) / (lem2ExtEdges n m s : ℝ)) ^ lem2ExtEdges n m s ≤
        (2 * Real.exp 1 * c / (ε * K_min)) ^ K_min := by
      set b : ℝ := 2 * Real.exp 1 * c / (ε * K_min)
      have hb_le1 : b ≤ 1 := (div_le_one (by positivity)).mpr
        (by calc 2 * Real.exp 1 * c = (2 * Real.exp 1 * c / ε) * ε := by field_simp [hε_pos.ne']
          _ ≤ K_min * ε := mul_le_mul_of_nonneg_right h2ec_le hε_pos.le
          _ = ε * K_min := mul_comm _ _)
      have hbase : Real.exp 1 * c * (m : ℝ) / (lem2ExtEdges n m s : ℝ) ≤ b :=
        calc Real.exp 1 * c * (m : ℝ) / (lem2ExtEdges n m s : ℝ)
            ≤ Real.exp 1 * c * (2 / ε) / K_min :=
              div_le_div₀ (by positivity) (by gcongr) hK_min_pos hK_ge
          _ = b := by dsimp only [b]; field_simp [hε_pos.ne', hK_min_pos.ne']
      refine (pow_le_pow_left₀ (by positivity) hbase _).trans ?_
      rw [← Real.rpow_natCast b _]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hb_le1 hK_ge
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp1 hn_pos.le) hp2 (by positivity) (by positivity)
  have hexp_bound : (32 / θ) * ((n : ℝ) * (C₂ / ε) ^ (8 / ε) *
      (2 * Real.exp 1 * c / (ε * K_min)) ^ K_min) ≤ Real.exp (-(1 / 4 : ℝ) * (L / ℓ)) := by
    have hlog_pref : Real.log (32 / θ) + (8 / ε) * Real.log (C₂ / ε) ≤
        (1 / 4 : ℝ) * L * θ ^ ((1 : ℝ) / 3) := by
      have hlog32 : Real.log (32 / θ) ≤ Real.log 32 + ℓ₃ := by
        rw [Real.log_div (by norm_num) hθ_pos.ne']
        have h1 := Real.log_le_log (by positivity) hθ_ge_invℓ
        rw [one_div, Real.log_inv] at h1; linarith
      have hlogC2 : Real.log (C₂ / ε) ≤ |Real.log C₂| + ℓ₃ := by
        rw [Real.log_div (by positivity) hε_pos.ne']
        have h1 := Real.log_le_log (by positivity) (hθ_ge_invℓ.trans hθ_le_ε)
        rw [one_div, Real.log_inv] at h1; linarith [le_abs_self (Real.log C₂)]
      have h_ℓ₃ : ℓ₃ ≤ ℓ := (Real.log_le_sub_one_of_pos hll).trans (by linarith)
      have h_c2_nn : 0 ≤ Real.log (C₂ / ε) :=
        Real.log_nonneg ((one_le_div hε_pos).mpr (hε_le1.trans hC₂_ge1))
      have h_8ε : 8 / ε ≤ 8 * ℓ := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinvε_le_ℓ (by norm_num)
      have h1 : Real.log (32 / θ) + (8 / ε) * Real.log (C₂ / ε) ≤ 17 * ℓ ^ 2 :=
        calc Real.log (32 / θ) + (8 / ε) * Real.log (C₂ / ε)
            ≤ 2 * ℓ + (8 * ℓ) * (2 * ℓ) := add_le_add
              (by linarith [abs_nonneg (Real.log C₂)])
              (mul_le_mul h_8ε (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 32)])
                h_c2_nn (by positivity))
          _ ≤ ℓ ^ 2 + 16 * ℓ ^ 2 := by nlinarith only [hℓ_ge2]
          _ = 17 * ℓ ^ 2 := by ring
      have h2 : 17 * ℓ ^ 2 ≤ (1 / 4 : ℝ) * L * (1 / ℓ) := by
        rw [mul_one_div, le_div_iff₀ hll, show 17 * ℓ ^ 2 * ℓ = 17 * ℓ ^ 3 by ring]
        linarith only [hll3_L, hL_pos]
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
        (hθ_ge_invℓ.trans hθ_le_θ13) (by positivity)))
    have hlog_main : L * (1 + (1 / 2 : ℝ) * θ ^ ((1 : ℝ) / 3)) ≤
        K_min * Real.log ((ε * K_min) / (2 * Real.exp 1 * c)) := by
      have hlog_b : ℓ - 2 * ℓ₃ - C₁ ≤ Real.log ((ε * K_min) / (2 * Real.exp 1 * c)) := by
        have hlow_b : (θ * (L / ℓ)) / (2 * Real.exp 1 * c) ≤ (ε * K_min) / (2 * Real.exp 1 * c) :=
          div_le_div_of_nonneg_right
            (mul_le_mul hθ_le_ε hK_min_lb hLℓ_nn hε_pos.le) (by positivity)
        have h2 := Real.log_le_log (by positivity) hlow_b
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul hθ_pos.ne' (div_pos hL_pos hll).ne', Real.log_div hL_pos.ne' hll.ne'] at h2
        have hlogθ : -ℓ₃ ≤ Real.log θ := by
          have := Real.log_le_log (by positivity) hθ_ge_invℓ; rwa [one_div, Real.log_inv] at this
        dsimp only [C₁]; linarith
      have hℓθ : ℓ * θ = 4 * ℓ₃ := by rw [hθ_eq]; field_simp [hll.ne']
      have hlog_b_div : ℓ * (1 - (5 / 8 : ℝ) * θ) ≤
          Real.log ((ε * K_min) / (2 * Real.exp 1 * c)) := by
        have hC₁_le : C₁ ≤ (1 / 8 : ℝ) * (ℓ * θ) := by rw [hℓθ]; linarith [le_abs_self C₁]
        linarith
      have halg : K_min * (ℓ * (1 - (5 / 8 : ℝ) * θ)) =
          L * (1 + (3 / 4 : ℝ) * θ ^ ((1 : ℝ) / 3) - (5 / 8 : ℝ) * θ -
            (15 / 32 : ℝ) * (θ ^ ((1 : ℝ) / 3) * θ)) := by
        dsimp only [K_min]; field_simp [hll.ne']; ring
      have hprod_lb : L * (1 + (1 / 2 : ℝ) * θ ^ ((1 : ℝ) / 3)) ≤
          K_min * (ℓ * (1 - (5 / 8 : ℝ) * θ)) := by
        rw [halg]
        exact mul_le_mul_of_nonneg_left (by linarith only [hθ_div_θ13, hcross, hθ13_nn]) hL_pos.le
      exact hprod_lb.trans (mul_le_mul_of_nonneg_left hlog_b_div hK_min_pos.le)
    have hrew : (32 / θ) * ((n : ℝ) * (C₂ / ε) ^ (8 / ε) *
        (2 * Real.exp 1 * c / (ε * K_min)) ^ K_min) =
        Real.exp (Real.log (32 / θ) + L + (8 / ε) * Real.log (C₂ / ε) -
          K_min * Real.log ((ε * K_min) / (2 * Real.exp 1 * c))) := by
      calc (32 / θ) * ((n : ℝ) * (C₂ / ε) ^ (8 / ε) *
            (2 * Real.exp 1 * c / (ε * K_min)) ^ K_min)
          = Real.exp (Real.log (32 / θ)) * (Real.exp L *
              Real.exp (Real.log (C₂ / ε) * (8 / ε)) *
              Real.exp (Real.log (2 * Real.exp 1 * c / (ε * K_min)) * K_min)) := by
            rw [Real.exp_log (by positivity), Real.exp_log hn_pos,
              ← Real.rpow_def_of_pos (by positivity), ← Real.rpow_def_of_pos (by positivity)]
        _ = Real.exp (Real.log (32 / θ) + L + Real.log (C₂ / ε) * (8 / ε) +
              Real.log (2 * Real.exp 1 * c / (ε * K_min)) * K_min) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ = Real.exp (Real.log (32 / θ) + L + (8 / ε) * Real.log (C₂ / ε) -
              K_min * Real.log ((ε * K_min) / (2 * Real.exp 1 * c))) := by
            rw [← inv_div (ε * K_min) (2 * Real.exp 1 * c), Real.log_inv]; congr 1; ring
    rw [hrew]
    refine Real.exp_le_exp.mpr ?_
    have hneg_le : -(1 / 4 : ℝ) * L * θ ^ ((1 : ℝ) / 3) ≤ -(1 / 4 : ℝ) * (L / ℓ) := by
      have : (1 / 4 : ℝ) * (L / ℓ) ≤ (1 / 4 : ℝ) * L * θ ^ ((1 : ℝ) / 3) :=
        (by ring : (1 / 4 : ℝ) * (L / ℓ) = (1 / 4 : ℝ) * L * (1 / ℓ)) ▸
          mul_le_mul_of_nonneg_left (hθ_ge_invℓ.trans hθ_le_θ13) (by positivity)
      linarith
    exact (by linarith : Real.log (32 / θ) + L + (8 / ε) * Real.log (C₂ / ε) -
      K_min * Real.log ((ε * K_min) / (2 * Real.exp 1 * c)) ≤
      -(1 / 4 : ℝ) * L * θ ^ ((1 : ℝ) / 3)).trans hneg_le
  exact ⟨hp, hn2, hθ_pos, hε_pos, hF1, K_min, hK_min_pos, hms_bounds, hterm_bound, hexp_bound⟩

/-- **No Small Connected Good Degree Tuples (Parametric)**: for every `slack : ℕ`, w.h.p. no
connected vertex subset $S$ with $|S| \le 3m + \mathrm{slack}$ and $m \le 2/\varepsilon(n)$
contains $m$ distinct vertices whose degrees form a good degree tuple $L_m(G)$. -/
theorem holdsWhp_no_small_connected_goodTuple_of_slack {c : ℝ} (hc : 0 < c) (slack : ℕ) :
    HoldsWhp c (fun n G ↦
      ∀ m : ℕ, (m : ℝ) ≤ 2 / epsParam n →
      ∀ S : Finset (Fin n), S.card ≤ 3 * m + slack →
      (G.induce (S : Set (Fin n))).Connected →
      ∀ w : Fin m ↪ Fin n, (∀ i, w i ∈ S) →
        ¬ IsGoodDegreeTuple G (fun i ↦ deg G (w i))) := by
  refine holdsWhp_of_good_and_bad_tendsto (holdsWhp_lower_le_maxDeg hc) ?_
  have hbound : ∀ᶠ n : ℕ in atTop,
      (sparseGnp c n).real {G : SimpleGraph (Fin n) |
        friezeKaronskiLower n ≤ (maxDeg G : ℝ) ∧
        ¬ (∀ m : ℕ, (m : ℝ) ≤ 2 / epsParam n →
          ∀ S : Finset (Fin n), S.card ≤ 3 * m + slack →
          (G.induce (S : Set (Fin n))).Connected →
          ∀ w : Fin m ↪ Fin n, (∀ i, w i ∈ S) →
            ¬ IsGoodDegreeTuple G (fun i ↦ deg G (w i)))} ≤
        Real.exp (-(1 / 4 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) := by
    filter_upwards [eventually_lem2_analytic hc slack] with
      n ⟨hp, hn2, hθ_pos, hε_pos, hF1, K_min, hK_min_pos, hms_bounds, hterm_bound, hexp_bound⟩
    let M_max : ℕ := ⌊2 / epsParam n⌋₊
    classical
    have hcov : {G : SimpleGraph (Fin n) |
        friezeKaronskiLower n ≤ (maxDeg G : ℝ) ∧
        ¬ (∀ m : ℕ, (m : ℝ) ≤ 2 / epsParam n →
          ∀ S : Finset (Fin n), S.card ≤ 3 * m + slack →
          (G.induce (S : Set (Fin n))).Connected →
          ∀ w : Fin m ↪ Fin n, (∀ i, w i ∈ S) →
            ¬ IsGoodDegreeTuple G (fun i ↦ deg G (w i)))} ⊆
        ⋃ m ∈ Finset.Icc 2 M_max, ⋃ s ∈ Finset.Icc m (min (3 * m + slack) n),
        ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ⋃ E_S ∈ ((S.offDiag).image (fun p : Fin n × Fin n ↦ s(p.1, p.2))).powersetCard (s - 1),
        ⋃ w' ∈ (Finset.univ : Finset (Fin m ↪ (S : Set (Fin n)))),
        ⋃ F ∈ (Finset.univ.biUnion fun i : Fin m ↦
            (Finset.univ \ S).image (fun u : Fin n ↦ s((w' i).1, u))).powersetCard
              (lem2ExtEdges n m s),
          {G : SimpleGraph (Fin n) |
            (∀ e ∈ E_S, e ∈ G.edgeSet) ∧ (∀ e ∈ F, e ∈ G.edgeSet)} := by
      intro G ⟨hlow, hnot⟩
      push Not at hnot
      obtain ⟨m, hm_le, S, hS_le, hconn, w, hwS, hgood⟩ := hnot
      have hm2 : 2 ≤ m := by
        by_contra! hm_lt
        exact no_goodTuple_of_le_one hθ_pos (Nat.one_le_cast.mp (hF1.trans hlow)) (by omega) w hgood
      have hs_ge_m : m ≤ S.card := by
        let w' : Fin m ↪ S :=
          ⟨fun i ↦ ⟨w i, hwS i⟩, fun _ _ h ↦ w.injective (congrArg Subtype.val h)⟩
        simpa using Fintype.card_le_of_injective w' w'.injective
      have hs_le_n : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
      have hdeg_sum : lem2ExtEdges n m S.card + m * (S.card - 1) ≤ ∑ i : Fin m, deg G (w i) := by
        have hceil_le : ⌈(1 + (thetaParam n) ^ ((1 : ℝ) / 3)) * friezeKaronskiLower n⌉₊ ≤
            ∑ i : Fin m, deg G (w i) := Nat.ceil_le.mpr
          ((mul_le_mul_of_nonneg_left hlow
            (by positivity : 0 ≤ 1 + (thetaParam n) ^ ((1 : ℝ) / 3))).trans
            (by simpa [Nat.cast_sum] using (isGoodDegreeTuple_iff.mp hgood).2))
        have hpos := (hms_bounds m S.card hm_le hS_le).2.1
        rw [lem2ExtEdges_def] at hpos ⊢; omega
      obtain ⟨E_S, hE_S, w', F, hF, h1, h2⟩ :=
        goodTuple_connected_bad_event_subset G S rfl hconn w hwS hdeg_sum
      exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hm2, Nat.le_floor hm_le⟩)
        (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hs_ge_m, le_min hS_le hs_le_n⟩)
          (Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩)
            (Set.mem_biUnion hE_S (Set.mem_biUnion (Finset.mem_univ w')
              (Set.mem_biUnion hF ⟨h1, h2⟩)))))
    set term : ℝ := (n : ℝ) * (8 * (Real.exp 1) ^ 2 * max c 1 / epsParam n) ^ (8 / epsParam n) *
      (2 * Real.exp 1 * c / (epsParam n * K_min)) ^ K_min
    refine (measureReal_mono hcov (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    have hrow : ∀ m ∈ Finset.Icc 2 M_max,
        (sparseGnp c n).real (⋃ s ∈ Finset.Icc m (min (3 * m + slack) n),
          ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ⋃ E_S ∈ ((S.offDiag).image (fun p : Fin n × Fin n ↦ s(p.1, p.2))).powersetCard (s - 1),
          ⋃ w' ∈ (Finset.univ : Finset (Fin m ↪ (S : Set (Fin n)))),
          ⋃ F ∈ (Finset.univ.biUnion fun i : Fin m ↦
              (Finset.univ \ S).image (fun u : Fin n ↦ s((w' i).1, u))).powersetCard
                (lem2ExtEdges n m s),
            {G : SimpleGraph (Fin n) |
              (∀ e ∈ E_S, e ∈ G.edgeSet) ∧ (∀ e ∈ F, e ∈ G.edgeSet)}) ≤
          (8 / epsParam n) * term := fun m hm ↦ by
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm_le : (m : ℝ) ≤ 2 / epsParam n :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le (by positivity))
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ ↦ term) fun s hs ↦ ?_).trans ?_
      · have hs_ge : m ≤ s := (Finset.mem_Icc.mp hs).1
        have hs_le : s ≤ 3 * m + slack := (Finset.mem_Icc.mp hs).2.trans (min_le_left _ _)
        exact (goodTuple_ms_prob_le hc hp (by omega) (hm2.trans hs_ge) hs_ge
          (hms_bounds m s hm_le hs_le).2.1).trans (hterm_bound m s hm_le hs_le)
      · rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hle1 : min (3 * m + slack) n + 1 - m ≤ 3 * m + slack := by
          have := min_le_left (3 * m + slack) n; omega
        exact (Nat.cast_le.mpr hle1).trans (hms_bounds m (3 * m + slack) hm_le le_rfl).1
    refine ((Finset.sum_le_sum (g := fun _ ↦ (8 / epsParam n) * term) hrow).trans ?_).trans
      hexp_bound
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    calc ((M_max + 1 - 2 : ℕ) : ℝ) * ((8 / epsParam n) * term)
        ≤ (4 / epsParam n) * ((8 / epsParam n) * term) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (Nat.cast_le.mpr (by omega : M_max + 1 - 2 ≤ M_max)).trans
            ((Nat.floor_le (by positivity)).trans (by gcongr; norm_num))
      _ = (32 / thetaParam n) * term := by
          rw [← mul_assoc, div_mul_div_comm, show (4 : ℝ) * 8 = 32 by norm_num,
            ← sq, epsParam_sq hθ_pos.le]
  have hlim : Tendsto (fun n : ℕ ↦
      Real.exp (-(1 / 4 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))))
      atTop (nhds 0) := by
    have hpos : Tendsto (fun n : ℕ ↦
        (1 / 4 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) atTop atTop :=
      Tendsto.const_mul_atTop (r := (1 / 4 : ℝ)) (by norm_num) tendsto_log_div_log_log_atTop
    have hbot : Tendsto (fun n : ℕ ↦
        -(1 / 4 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) atTop atBot :=
      (Filter.tendsto_neg_atBot_iff.mpr hpos).congr fun n ↦ by ring
    exact Real.tendsto_exp_atBot.comp hbot
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound hlim

/-- **No Small Connected Good Degree Tuples**: w.h.p. no connected vertex subset $S$ with
$|S| \le 3m$ and $m \le 2 / \varepsilon(n)$ contains $m$ distinct vertices whose degrees form a
good degree tuple $L_m(G)$. -/
theorem holdsWhp_no_small_connected_goodTuple {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦
      ∀ m : ℕ, (m : ℝ) ≤ 2 / epsParam n →
      ∀ S : Finset (Fin n), S.card ≤ 3 * m → (G.induce (S : Set (Fin n))).Connected →
      ∀ w : Fin m ↪ Fin n, (∀ i, w i ∈ S) →
        ¬ IsGoodDegreeTuple G (fun i ↦ deg G (w i))) :=
  holdsWhp_no_small_connected_goodTuple_of_slack hc 0

/-! ### 4. Corollaries on $G^2$-Neighborhoods of $V_\varepsilon$ and $W_\varepsilon$ -/

private lemma eventually_highDegNbr_params :
    ∀ᶠ n : ℕ in atTop,
      0 < thetaParam n ∧ thetaParam n ≤ 1 ∧ 0 < epsParam n ∧
      1 ≤ friezeKaronskiLower n ∧ 1 ≤ ⌊2 / epsParam n⌋₊ ∧
      2 / epsParam n < (thetaParam n) ^ ((1 : ℝ) / 3) * friezeKaronskiLower n ∧
      epsParam n + (thetaParam n) ^ ((1 : ℝ) / 3) < 1 := by
  have hθ_le1 := (tendsto_order.mp tendsto_thetaParam_zero).2 1 one_pos
  have hθ_sm := (tendsto_order.mp tendsto_thetaParam_zero).2 (4 / 6 : ℝ) (by norm_num)
  have hε_sm := (tendsto_order.mp tendsto_epsParam_zero).2 (1 / 2 : ℝ) (by norm_num)
  have hθ13_sm := (tendsto_order.mp tendsto_thetaParam_rpow_one_third_zero).2 (1 / 2 : ℝ)
    (by norm_num)
  have hll3_lt := (tendsto_order.mp tendsto_log_log_cube_div_log_zero).2 (1 / 8 : ℝ) (by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_log_log_pos, eventually_log_log_log_pos,
    eventually_thetaParam_pos, eventually_epsParam_pos, hθ_le1, hθ_sm, hε_sm, hθ13_sm,
    hll3_lt, tendsto_friezeKaronskiLower_atTop.eventually_ge_atTop 1,
    tendsto_log_log_log_atTop.eventually_ge_atTop 1] with
    n hn2 hll hlll hθ_pos hε_pos hθ1 hθ_sm hε_sm hθ13_sm hll3_lt hF1 hlll1
  set L : ℝ := Real.log (n : ℝ); set ℓ : ℝ := Real.log L; set ℓ₃ : ℝ := Real.log ℓ
  set θ : ℝ := thetaParam n; set ε : ℝ := epsParam n
  have hθ_eq : θ = 4 * ℓ₃ / ℓ := thetaParam_def n
  have hε_eq : ε = Real.sqrt θ := epsParam_def n
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hθ_le_ε : θ ≤ ε := by
    rw [hε_eq]; exact (Real.sqrt_sq hθ_pos.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
  have hθ_ge_invℓ : 1 / ℓ ≤ θ := by
    rw [hθ_eq]; exact div_le_div_of_nonneg_right (by linarith) hll.le
  have hθ_le_θ13 : θ ≤ θ ^ ((1 : ℝ) / 3) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hθ_pos hθ1.le (by norm_num : (1 : ℝ) / 3 ≤ 1)
  have hF_ge : (1 / 2 : ℝ) * (L / ℓ) ≤ friezeKaronskiLower n := by
    rw [friezeKaronskiLower_def]
    have hθ_eq' : ℓ₃ / ℓ = θ / 4 := by rw [hθ_eq]; ring
    have h3 : 3 * ℓ₃ / ℓ ≤ 1 / 2 := by rw [mul_div_assoc, hθ_eq']; linarith
    calc (1 / 2 : ℝ) * (L / ℓ) = (L / ℓ) * (1 - 1 / 2) := by ring
      _ ≤ (L / ℓ) * (1 - 3 * ℓ₃ / ℓ) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hL_pos.le hll.le)
  have h2ε_lt : 2 / ε < θ ^ ((1 : ℝ) / 3) * friezeKaronskiLower n := by
    have hinv_le : ε⁻¹ ≤ ℓ := by
      simpa [one_div] using (one_div_le_one_div_of_le hθ_pos hθ_le_ε).trans
        ((one_div_le hθ_pos hll).mpr (by simpa [one_div] using hθ_ge_invℓ))
    have h1 : 2 / ε ≤ 2 * ℓ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv_le (by norm_num)
    have h2 : 2 * ℓ < (1 / 2 : ℝ) * (L / ℓ) * (1 / ℓ) := by
      have hL4 : 4 * ℓ ^ 3 < L := by have := (div_lt_iff₀ hL_pos).mp hll3_lt; linarith
      calc 2 * ℓ = (4 * ℓ ^ 3) / (2 * ℓ ^ 2) := by field_simp [hll.ne']; ring
        _ < L / (2 * ℓ ^ 2) := div_lt_div_of_pos_right hL4 (by positivity)
        _ = (1 / 2 : ℝ) * (L / ℓ) * (1 / ℓ) := by ring
    have h3 : (1 / 2 : ℝ) * (L / ℓ) * (1 / ℓ) ≤ θ ^ ((1 : ℝ) / 3) * friezeKaronskiLower n := by
      rw [mul_comm (θ ^ ((1 : ℝ) / 3))]
      exact mul_le_mul hF_ge (hθ_ge_invℓ.trans hθ_le_θ13) (by positivity) (by positivity)
    exact h1.trans_lt (h2.trans_le h3)
  have hM₀_ge1 : 1 ≤ ⌊2 / ε⌋₊ := Nat.le_floor (by rw [Nat.cast_one, one_le_div hε_pos]; linarith)
  exact ⟨hθ_pos, hθ1.le, hε_pos, hF1, hM₀_ge1, h2ε_lt, by linarith⟩

private lemma isGoodDegreeTuple_of_subset_vEpsSet {n : ℕ} (G : SimpleGraph (Fin n))
    (W' : Finset (Fin n)) (hW' : W' ⊆ vEpsSet G)
    (hsum : (1 + (thetaParam n) ^ ((1 : ℝ) / 3)) * (maxDeg G : ℝ) ≤
      ∑ w ∈ W', (deg G w : ℝ)) :
    let wEmb : Fin W'.card ↪ Fin n :=
      ⟨fun i ↦ ((Finset.equivFinOfCardEq (rfl : W'.card = W'.card)).symm i).1,
        fun _ _ h ↦ (Finset.equivFinOfCardEq _).symm.injective (Subtype.ext h)⟩
    IsGoodDegreeTuple G (fun i ↦ deg G (wEmb i)) ∧ ∀ i, wEmb i ∈ W' := by
  intro wEmb
  refine ⟨isGoodDegreeTuple_iff.mpr ⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩
  · have hmem : wEmb i ∈ W' := ((Finset.equivFinOfCardEq _).symm i).2
    exact ⟨mem_vEpsSet_iff.mp (hW' hmem), deg_le_maxDeg G (wEmb i)⟩
  · have heq : ∑ i : Fin W'.card, (deg G (wEmb i) : ℝ) = ∑ w ∈ W', (deg G w : ℝ) :=
      (Fintype.sum_equiv (Finset.equivFinOfCardEq rfl).symm _
        (fun w : W' ↦ (deg G (w : Fin n) : ℝ)) fun _ ↦ rfl).trans
        (Finset.sum_coe_sort W' fun w ↦ (deg G w : ℝ))
    exact heq ▸ hsum
  · exact ((Finset.equivFinOfCardEq _).symm i).2

private lemma sum_deg_gt_of_card_eq_M0 {n : ℕ} (G : SimpleGraph (Fin n))
    (hε_pos : 0 < epsParam n) (hε_sum : epsParam n + (thetaParam n) ^ ((1 : ℝ) / 3) < 1)
    (hmax_pos : (0 : ℝ) < (maxDeg G : ℝ))
    {W' : Finset (Fin n)} (hW'sub : W' ⊆ vEpsSet G) (hW'card : W'.card = ⌊2 / epsParam n⌋₊) :
    (1 + (thetaParam n) ^ ((1 : ℝ) / 3)) * (maxDeg G : ℝ) ≤ ∑ w ∈ W', (deg G w : ℝ) := by
  set M₀ : ℕ := ⌊2 / epsParam n⌋₊
  have h1 : (M₀ : ℝ) * (epsParam n * (maxDeg G : ℝ)) ≤ ∑ w ∈ W', (deg G w : ℝ) :=
    calc (M₀ : ℝ) * (epsParam n * (maxDeg G : ℝ))
        = ∑ _w ∈ W', (epsParam n * (maxDeg G : ℝ)) := by
          rw [Finset.sum_const, hW'card, nsmul_eq_mul]
      _ ≤ ∑ w ∈ W', (deg G w : ℝ) := Finset.sum_le_sum fun w hw ↦ mem_vEpsSet_iff.mp (hW'sub hw)
  have hM₀_gt : 2 / epsParam n - 1 < (M₀ : ℝ) := by linarith [Nat.lt_floor_add_one (2 / epsParam n)]
  have hmult : 1 + (thetaParam n) ^ ((1 : ℝ) / 3) < (M₀ : ℝ) * epsParam n := by
    have : (2 / epsParam n - 1) * epsParam n = 2 - epsParam n := by field_simp [hε_pos.ne']
    nlinarith [mul_lt_mul_of_pos_right hM₀_gt hε_pos]
  exact (mul_lt_mul_of_pos_right hmult hmax_pos).le.trans (by linarith)

private lemma contradict_lem2_of_vEps_edist {n d slack : ℕ} {G : SimpleGraph (Fin n)}
    {v : Fin n} {W' : Finset (Fin n)} (hW'sub : W' ⊆ vEpsSet G)
    (hdist : ∀ w ∈ W', G.edist v w ≤ d) (hS_le : 1 + d * W'.card ≤ 3 * W'.card + slack)
    (hm_eps : (W'.card : ℝ) ≤ 2 / epsParam n)
    (hsum : (1 + (thetaParam n) ^ ((1 : ℝ) / 3)) * (maxDeg G : ℝ) ≤ ∑ w ∈ W', (deg G w : ℝ))
    (hlem2 : ∀ m : ℕ, (m : ℝ) ≤ 2 / epsParam n →
      ∀ S : Finset (Fin n), S.card ≤ 3 * m + slack → (G.induce (S : Set (Fin n))).Connected →
      ∀ w : Fin m ↪ Fin n, (∀ i, w i ∈ S) → ¬ IsGoodDegreeTuple G (fun i ↦ deg G (w i))) :
    False := by
  obtain ⟨S, _, hWS, hScard, hconn⟩ := exists_connected_superset_of_edist_le G v W' d hdist
  obtain ⟨hgood, hw_mem⟩ := isGoodDegreeTuple_of_subset_vEpsSet G W' hW'sub hsum
  exact hlem2 W'.card hm_eps S (hScard.trans hS_le) hconn _ (fun i ↦ hWS (hw_mem i)) hgood

/-- **Square-Degree Bound in $V_\varepsilon$**: w.h.p. every vertex $v \in \mathrm{Fin}\,n$ has
at most $\Delta_1 = (1 + 2\theta^{1/3})\Delta$ $G^2$-neighbors in $V_\varepsilon(G)$. -/
theorem holdsWhp_squareNbrCountIn_vEpsSet_le {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦
      ∀ v : Fin n, (squareNbrCountIn G (vEpsSet G) v : ℝ) ≤ deltaOneBound n G) := by
  refine ((holdsWhp_lower_le_maxDeg hc).and
    (holdsWhp_no_small_connected_goodTuple hc)).mono_eventually ?_
  filter_upwards [eventually_highDegNbr_params] with
    n ⟨hθ_pos, hθ1, hε_pos, hF1, hM₀_ge1, h2ε_lt, hε_sum⟩ G ⟨hlow, hlem2⟩
  intro v; by_contra! hgt; classical
  let A : Finset (Fin n) := (vEpsSet G).filter fun u ↦ (graphSquare G).Adj v u
  have hA_card : (A.card : ℝ) = (squareNbrCountIn G (vEpsSet G) v : ℝ) := by
    rw [squareNbrCountIn_eq_card_filter]
  set M₀ : ℕ := ⌊2 / epsParam n⌋₊
  have hθ13_nn : 0 ≤ (thetaParam n) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hθ_pos.le _
  have hmax_pos : (0 : ℝ) < (maxDeg G : ℝ) := lt_of_lt_of_le (by positivity) (hF1.trans hlow)
  have hM₀_lt_delta : (M₀ : ℝ) < deltaOneBound n G := by
    have hM₀_le : (M₀ : ℝ) ≤ 2 / epsParam n := Nat.floor_le (by positivity)
    have h2ε_lt_max := h2ε_lt.trans_le (mul_le_mul_of_nonneg_left hlow hθ13_nn)
    have hθ13_le1 : (thetaParam n) ^ ((1 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one hθ_pos.le hθ1 (by norm_num)
    rw [deltaOneBound_def]; nlinarith
  have hM₀_le_A : M₀ ≤ A.card := Nat.cast_le.mp ((hM₀_lt_delta.trans (hA_card ▸ hgt)).le)
  obtain ⟨W', hW'A, hW'card⟩ := Finset.exists_subset_card_eq hM₀_le_A
  have hdist : ∀ w ∈ W', G.edist v w ≤ (2 : ℕ) := fun w hw ↦ by
    have hadj := (Finset.mem_filter.mp (hW'A hw)).2; rw [graphSquare_adj] at hadj
    rcases hadj.2 with h1 | ⟨u, h1, h2⟩
    · exact (edist_eq_one_iff_adj.mpr h1).le.trans (by norm_num)
    · exact (edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))).trans (by norm_num)
  have hW'_sub : W' ⊆ vEpsSet G := fun w hw ↦ (Finset.mem_filter.mp (hW'A hw)).1
  have hS_le : 1 + 2 * W'.card ≤ 3 * W'.card + 0 := by omega
  exact contradict_lem2_of_vEps_edist hW'_sub hdist hS_le
    (hW'card.symm ▸ Nat.floor_le (by positivity))
    (sum_deg_gt_of_card_eq_M0 G hε_pos hε_sum hmax_pos hW'_sub hW'card)
    (fun m hm S hS ↦ hlem2 m hm S (by simpa using hS))

/-- **Square-Degree Bound Outside $V_\varepsilon$**: w.h.p. every vertex $v \notin V_\varepsilon(G)$
has at most $\Delta_1 = (1 + 2\theta^{1/3})\Delta$ $G^2$-neighbors in $W_\varepsilon(G)$. -/
theorem holdsWhp_squareNbrCountIn_wEpsSet_le {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦
      ∀ v : Fin n, v ∉ vEpsSet G →
        (squareNbrCountIn G (wEpsSet G) v : ℝ) ≤ deltaOneBound n G) := by
  refine ((holdsWhp_lower_le_maxDeg hc).and
    (holdsWhp_no_small_connected_goodTuple_of_slack hc 1)).mono_eventually ?_
  filter_upwards [eventually_highDegNbr_params] with
    n ⟨hθ_pos, _, hε_pos, hF1, _, h2ε_lt, hε_sum⟩ G ⟨hlow, hlem2⟩
  intro v _; by_contra! hgt; classical
  let A : Finset (Fin n) := (wEpsSet G).filter fun t ↦ (graphSquare G).Adj v t
  have hA_card : (A.card : ℝ) = (squareNbrCountIn G (wEpsSet G) v : ℝ) := by
    rw [squareNbrCountIn_eq_card_filter]
  let W : Finset (Fin n) := (vEpsSet G).filter fun w ↦ G.edist v w ≤ (3 : ℕ)
  have hA_cov : A ⊆ W ∪ W.biUnion fun w ↦ G.neighborFinset w := fun t ht ↦ by
    obtain ⟨htW, hadj⟩ := Finset.mem_filter.mp ht
    have hed_vt : G.edist v t ≤ 2 := by
      rw [graphSquare_adj] at hadj
      rcases hadj.2 with h1 | ⟨u, h1, h2⟩
      · exact (edist_eq_one_iff_adj.mpr h1).le.trans (by norm_num)
      · exact (edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))).trans (by norm_num)
    rcases mem_wEpsSet_iff.mp htW with htV | ⟨w, hwV, htw⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htV, hed_vt.trans (by norm_num)⟩)
    · have hed_vw : G.edist v w ≤ (3 : ℕ) :=
        (G.edist_triangle).trans (add_le_add hed_vt (edist_eq_one_iff_adj.mpr htw).le)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨w, Finset.mem_filter.mpr ⟨hwV, hed_vw⟩, (G.mem_neighborFinset w t).mpr htw.symm⟩)
  have hA_le_sum : A.card ≤ W.card + ∑ w ∈ W, deg G w := by
    refine (Finset.card_le_card hA_cov).trans ((Finset.card_union_le _ _).trans ?_)
    refine Nat.add_le_add_left (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ ↦ ?_)) _
    rw [G.card_neighborFinset_eq_degree, deg_eq_degree]
  have hθ13_nn : 0 ≤ (thetaParam n) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hθ_pos.le _
  have hmax_pos : (0 : ℝ) < (maxDeg G : ℝ) := lt_of_lt_of_le (by positivity) (hF1.trans hlow)
  have h2ε_lt_max := h2ε_lt.trans_le (mul_le_mul_of_nonneg_left hlow hθ13_nn)
  set M₀ : ℕ := ⌊2 / epsParam n⌋₊
  by_cases hW_big : M₀ ≤ W.card
  · obtain ⟨W', hW'W, hW'card⟩ := Finset.exists_subset_card_eq hW_big
    have hW'_sub : W' ⊆ vEpsSet G := fun w hw ↦ (Finset.mem_filter.mp (hW'W hw)).1
    exact contradict_lem2_of_vEps_edist hW'_sub (fun w hw ↦ (Finset.mem_filter.mp (hW'W hw)).2)
      (by omega) (hW'card.symm ▸ Nat.floor_le (by positivity))
      (sum_deg_gt_of_card_eq_M0 G hε_pos hε_sum hmax_pos hW'_sub hW'card) hlem2
  · push Not at hW_big
    have hW_lt : (W.card : ℝ) < (thetaParam n) ^ ((1 : ℝ) / 3) * (maxDeg G : ℝ) :=
      (Nat.cast_le.mpr hW_big.le).trans_lt ((Nat.floor_le (by positivity)).trans_lt h2ε_lt_max)
    have hsum : (1 + (thetaParam n) ^ ((1 : ℝ) / 3)) * (maxDeg G : ℝ) ≤
        ∑ w ∈ W, (deg G w : ℝ) := by
      have hA_real : (A.card : ℝ) ≤ (W.card : ℝ) + ∑ w ∈ W, (deg G w : ℝ) := by
        exact_mod_cast hA_le_sum
      have hdelta : (1 + 2 * (thetaParam n) ^ ((1 : ℝ) / 3)) * (maxDeg G : ℝ) < (A.card : ℝ) := by
        simpa [deltaOneBound_def, hA_card] using hgt
      linarith
    exact contradict_lem2_of_vEps_edist (fun w hw ↦ (Finset.mem_filter.mp hw).1)
      (fun w hw ↦ (Finset.mem_filter.mp hw).2) (by omega)
      ((Nat.cast_le.mpr hW_big.le).trans (Nat.floor_le (by positivity))) hsum hlem2

end Papers.arxiv_2312_03563
