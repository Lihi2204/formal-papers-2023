module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raju Nandi, "Matrices with simple symmetric
   digraphs and their group inverses", arXiv:2312.08691, https://arxiv.org/abs/2312.08691.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08691.Defs

/-!
# Structural Theory of Class $\mathcal{D}$, Alternating Cycle Chains, and Matching Products

This module proves the structural matching and alternating-chain results of Section 2 of Raju
Nandi's preprint (`arXiv:2312.08691`):

1. **Pendant-neighbor structure and Proposition 2.1 (`nononpendant`)**:
   - `IsSimpleSymmetric.pendant_not_adj_pendant`: in a strongly connected simple symmetric digraph
     on `3 ≤ Fintype.card V` vertices, no two pendant vertices are adjacent.
   - `IsClassD.not_mem_of_isNonPendantCycle` (Proposition 2.1): no non-pendant cycle can belong to
     a maximum matching of a digraph in $\mathcal{D}$.
2. **Matching cardinality and endpoint structure (Remark 2.2, repaired)**:
   - `IsClassD.isVertexMatched_of_isNonPendant`: every non-pendant vertex is matched in every
     maximum matching of $D \in \mathcal{D}$.
   - `IsClassD.card_maxMatching_eq_card_nonPendant` (Remark 2.2 repaired for `3 ≤ Fintype.card V`,
     excluding $K_2$ which has $k = 0$ non-pendant vertices and matching size $1$).
   - `IsClassD.isPendant_endpoints_of_length_four_altChain` and
     `IsClassD.isPendantCycle_of_length_two_altChain`.
3. **Alternating cycle-chain length bound and uniqueness (Proposition 2.3)**:
   - `IsClassD.length_le_four_of_isAlternatingChain` (`m ≤ 3`).
   - `IsClassD.eq_of_isAlternatingChain` (uniqueness of alternating cycle chains between any two
     vertices in $D \in \mathcal{D}$), plus symmetry `betaBar_comm` and `altChain_reverse`.
4. **Bijection between maximum matchings and pendant-neighbor choices (Remark 2.6, repaired, and
   $\Delta_A$ product formula)**:
   - `IsClassD.matchedMaxMatchings_pendant_biUnion` ($\mathbb{M} = \bigcup \mathbb{M}(i_m)$) and
     `IsSimpleSymmetric.disjoint_matchedMaxMatchings_of_ne` (pairwise disjointness replacing the
     single-index intersection typo $\bigcap_{m=1}^{s+1} \mathbb{M}(i_m) = \emptyset$, which fails
     when $s = 0$).
   - `IsClassD.sum_betaBar_pendant_eq` (Remark 2.6(ii)).
   - `IsClassD.deltaMatrix_eq_prod_alphaCoeff`,
     `IsClassD.deltaMatrix_eq_alphaCoeff_mul_sum_betaBar`, and
     `IsClassD.deltaMatrix_eq_alphaCoeff_mul_alphaCoeff_mul_sum_betaBar`.

## Main declarations

* `Papers.arxiv_2312_08691.IsClassD.not_mem_of_isNonPendantCycle`
* `Papers.arxiv_2312_08691.IsClassD.isVertexMatched_of_isNonPendant`
* `Papers.arxiv_2312_08691.IsClassD.card_maxMatching_eq_card_nonPendant`
* `Papers.arxiv_2312_08691.IsClassD.length_le_four_of_isAlternatingChain`
* `Papers.arxiv_2312_08691.IsClassD.eq_of_isAlternatingChain`
* `Papers.arxiv_2312_08691.pendantNeighbors`, `Papers.arxiv_2312_08691.alphaCoeff`
* `Papers.arxiv_2312_08691.IsClassD.matchedMaxMatchings_pendant_biUnion`
* `Papers.arxiv_2312_08691.IsClassD.sum_betaBar_pendant_eq`
* `Papers.arxiv_2312_08691.IsClassD.deltaMatrix_eq_prod_alphaCoeff`
-/

@[expose] public section

namespace Papers.arxiv_2312_08691

/-! ### 1. Pendant-Neighbor Structure and Proposition 2.1 -/

section PropOneAndTwo

variable {V : Type*}

/-- In a strongly connected simple symmetric digraph with at least `3` vertices, no two pendant
vertices are adjacent. -/
theorem IsSimpleSymmetric.pendant_not_adj_pendant [Fintype V] {D : Digraph V}
    (hD : IsSimpleSymmetric D) (hconn : D.IsStronglyConnected) (hcard : 3 ≤ Fintype.card V)
    {u v : V} (hu : IsPendant D u) (hv : IsPendant D v) : ¬ D.Adj u v := by
  intro huv
  have hex : ∃ w : V, w ≠ u ∧ w ≠ v := by
    by_contra hnone
    push Not at hnone
    have hle : Fintype.card V ≤ 2 := by
      classical
      have hsub : (Finset.univ : Finset V) ⊆ {u, v} := fun x _ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hxu : x = u
        · exact .inl hxu
        · exact .inr (hnone x hxu)
      calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
        _ ≤ ({u, v} : Finset V).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨w, hwu, hwv⟩ := hex
  have hreach : Relation.ReflTransGen D.Adj u w := hconn u w
  have hin : ∀ x : V, Relation.ReflTransGen D.Adj u x → x = u ∨ x = v := by
    intro x hx
    induction hx with
    | refl => exact .inl rfl
    | @tail y z _ hyz ih =>
      rcases ih with rfl | rfl
      · exact .inr (hu.eq_of_adj hD hyz huv)
      · exact .inl (hv.eq_of_adj hD hyz (hD.adj_symm huv))
  rcases hin w hreach with rfl | rfl
  · exact hwu rfl
  · exact hwv rfl

/-- If `D.IsSimpleSymmetric`, `u` is adjacent to a pendant vertex `p`, and `u` is matched to `v ≠ p`
in a cycle matching `M`, then `p` is not matched in `M`. -/
theorem IsSimpleSymmetric.not_isVertexMatched_pendant_of_matched_ne {D : Digraph V}
    (hD : IsSimpleSymmetric D) {M : Finset (Sym2 V)} (hM : IsCycleMatching D M) {u p v : V}
    (hp : IsPendant D p) (hup : D.Adj u p) (hm : s(u, v) ∈ M) (hvp : v ≠ p) :
    ¬ IsVertexMatched M p := by
  rintro ⟨e, he, hpe⟩
  rcases e with ⟨a, b⟩
  have he_cyc := hM.isTwoCycle he
  have hpa : a = p → b = u := fun h ↦ by
    subst h
    exact hp.eq_of_adj hD he_cyc.adj (hD.adj_symm hup)
  have hpb : b = p → a = u := fun h ↦ by
    subst h
    exact hp.eq_of_adj hD he_cyc.adj_symm (hD.adj_symm hup)
  have he_eq : s(a, b) = s(u, p) := by
    rcases Sym2.mem_iff.mp hpe with h1 | h2
    · rw [h1, hpa h1.symm, Sym2.eq_swap]
    · rw [h2, hpb h2.symm]
  have hupM : s(u, p) ∈ M := he_eq ▸ he
  have hsame : s(u, p) = s(u, v) :=
    hM.eq_of_mem hupM hm (Sym2.mem_mk_left u p) (Sym2.mem_mk_left u v)
  rcases Sym2.eq_iff.mp hsame with ⟨_, hpv⟩ | ⟨_, hpv⟩
  · exact hvp hpv.symm
  · exact hD.ne_of_adj hup hpv.symm

/-- If `D.IsSimpleSymmetric` and `p` is a pendant vertex adjacent to `u`, and `u` is unmatched in a
cycle matching `M`, then `p` is also unmatched in `M`. -/
theorem IsSimpleSymmetric.not_isVertexMatched_pendant_of_unmatched {D : Digraph V}
    (hD : IsSimpleSymmetric D) {M : Finset (Sym2 V)} (hM : IsCycleMatching D M) {u p : V}
    (hp : IsPendant D p) (hup : D.Adj u p) (hunm : ¬ IsVertexMatched M u) :
    ¬ IsVertexMatched M p := by
  rintro ⟨e, he, hpe⟩
  rcases e with ⟨a, b⟩
  have he_cyc := hM.isTwoCycle he
  rcases Sym2.mem_iff.mp hpe with h1 | h2
  · have hb : b = u := hp.eq_of_adj hD (h1 ▸ he_cyc.adj) (hD.adj_symm hup)
    exact hunm ⟨s(a, b), he, hb ▸ Sym2.mem_mk_right a b⟩
  · have ha : a = u := hp.eq_of_adj hD (h2 ▸ he_cyc.adj_symm) (hD.adj_symm hup)
    exact hunm ⟨s(a, b), he, ha ▸ Sym2.mem_mk_left a b⟩

/-- In any digraph `D ∈ \mathcal{D}`, no non-pendant 2-cycle can belong to a maximum matching of
`D`. -/
theorem IsClassD.not_mem_of_isNonPendantCycle {D : Digraph V} (hD : IsClassD D)
    {M : Finset (Sym2 V)} (hM : IsMaximumMatching D M) {e : Sym2 V}
    (he : IsNonPendantCycle D e) : e ∉ M := by
  classical
  intro heM
  rcases e with ⟨u, v⟩
  rw [isNonPendantCycle_mk_iff] at he
  rcases he with ⟨huv_cyc, hu_np, hv_np⟩
  obtain ⟨u', hu', huu'⟩ := hD.exists_pendant_adj hu_np
  obtain ⟨v', hv', hvv'⟩ := hD.exists_pendant_adj hv_np
  have huv_ne : u ≠ v := huv_cyc.ne
  have hu'v' : u' ≠ v' := by
    intro heq
    subst heq
    exact huv_ne (hu'.eq_of_adj hD.isSimpleSymmetric (hD.isSymmetric huu') (hD.isSymmetric hvv'))
  have hu'_ne_u : u' ≠ u := (hD.isSimpleSymmetric.ne_of_adj huu').symm
  have hv'_ne_v : v' ≠ v := (hD.isSimpleSymmetric.ne_of_adj hvv').symm
  have hu'_ne_v : u' ≠ v := by
    intro heq
    subst heq
    exact (isNonPendant_iff.mp hv_np) hu'
  have hv'_ne_u : v' ≠ u := by
    intro heq
    subst heq
    exact (isNonPendant_iff.mp hu_np) hv'
  have hu'_unm : ¬ IsVertexMatched M u' :=
    hD.isSimpleSymmetric.not_isVertexMatched_pendant_of_matched_ne hM.1 hu' huu' heM
      (fun h ↦ hu'_ne_v h.symm)
  have hv'_unm : ¬ IsVertexMatched M v' := by
    have hvu : s(v, u) ∈ M := by rwa [Sym2.eq_swap]
    exact hD.isSimpleSymmetric.not_isVertexMatched_pendant_of_matched_ne hM.1 hv' hvv' hvu
      (fun h ↦ hv'_ne_u h.symm)
  let M0 : Finset (Sym2 V) := M.erase s(u, v)
  have hM0 : IsCycleMatching D M0 := hM.1.subset (Finset.erase_subset _ _)
  have hdisj_u : ∀ e' ∈ M0, ∀ x, x ∈ s(u, u') → x ∉ e' := by
    intro e' he' x hx hxe'
    have he'_M : e' ∈ M := Finset.mem_of_mem_erase he'
    have hne : e' ≠ s(u, v) := (Finset.mem_erase.mp he').1
    rcases Sym2.mem_iff.mp hx with hxu | hxu'
    · exact hM.1.disjoint_mem he'_M heM hne hxe' (hxu ▸ Sym2.mem_mk_left u v)
    · exact hu'_unm ⟨e', he'_M, hxu' ▸ hxe'⟩
  have hM1 : IsCycleMatching D (insert s(u, u') M0) :=
    hM0.insert (hD.isSimpleSymmetric.isTwoCycle_mk_iff.mpr huu') hdisj_u
  have hdisj_v : ∀ e' ∈ insert s(u, u') M0, ∀ x, x ∈ s(v, v') → x ∉ e' := by
    intro e' he' x hx hxe'
    rcases Finset.mem_insert.mp he' with rfl | he'
    · rcases Sym2.mem_iff.mp hx with hxv | hxv'
      · rcases Sym2.mem_iff.mp hxe' with hxu | hxu'
        · exact huv_ne (hxu.symm.trans hxv)
        · exact hu'_ne_v (hxu'.symm.trans hxv)
      · rcases Sym2.mem_iff.mp hxe' with hxu | hxu'
        · exact hv'_ne_u (hxv'.symm.trans hxu)
        · exact hu'v' (hxu'.symm.trans hxv')
    · have he'_M : e' ∈ M := Finset.mem_of_mem_erase he'
      have hne : e' ≠ s(u, v) := (Finset.mem_erase.mp he').1
      rcases Sym2.mem_iff.mp hx with hxv | hxv'
      · exact hM.1.disjoint_mem he'_M heM hne hxe' (hxv ▸ Sym2.mem_mk_right u v)
      · exact hv'_unm ⟨e', he'_M, hxv' ▸ hxe'⟩
  let M2 : Finset (Sym2 V) := insert s(v, v') (insert s(u, u') M0)
  have hM2 : IsCycleMatching D M2 :=
    hM1.insert (hD.isSimpleSymmetric.isTwoCycle_mk_iff.mpr hvv') hdisj_v
  have hcard : M2.card = M.card + 1 := by
    have h1 : s(u, u') ∉ M0 := fun h ↦ hu'_unm ⟨s(u, u'), Finset.mem_of_mem_erase h,
      Sym2.mem_mk_right u u'⟩
    have h2 : s(v, v') ∉ insert s(u, u') M0 := fun h ↦
      hdisj_v s(v, v') h v (Sym2.mem_mk_left v v') (Sym2.mem_mk_left v v')
    have hM0_card : M0.card + 1 = M.card := Finset.card_erase_add_one heM
    rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1]
    omega
  have hle := hM.2 M2 hM2
  omega

/-- Every 2-cycle in a maximum matching of `D ∈ \mathcal{D}` is a pendant cycle. -/
theorem IsClassD.isPendantCycle_of_mem_maxMatching {D : Digraph V} (hD : IsClassD D)
    {M : Finset (Sym2 V)} (hM : IsMaximumMatching D M) {e : Sym2 V} (heM : e ∈ M) :
    IsPendantCycle D e := by
  have he_cyc : IsTwoCycle D e := hM.1.isTwoCycle heM
  rcases isTwoCycle_iff_isPendantCycle_or_isNonPendantCycle.mp he_cyc with hp | hnp
  · exact hp
  · exact (hD.not_mem_of_isNonPendantCycle hM hnp heM).elim

/-- In any digraph `D ∈ \mathcal{D}`, every non-pendant vertex is matched in every maximum
matching. -/
theorem IsClassD.isVertexMatched_of_isNonPendant {D : Digraph V} (hD : IsClassD D)
    {M : Finset (Sym2 V)} (hM : IsMaximumMatching D M) {q : V} (hq : IsNonPendant D q) :
    IsVertexMatched M q := by
  classical
  by_contra hunm
  obtain ⟨p, hp, hqp⟩ := hD.exists_pendant_adj hq
  have hp_unm : ¬ IsVertexMatched M p :=
    hD.isSimpleSymmetric.not_isVertexMatched_pendant_of_unmatched hM.1 hp hqp hunm
  have hdisj : ∀ e' ∈ M, ∀ x, x ∈ s(q, p) → x ∉ e' := by
    intro e' he' x hx hxe'
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hunm ⟨e', he', hxe'⟩
    · exact hp_unm ⟨e', he', hxe'⟩
  have hM' : IsCycleMatching D (insert s(q, p) M) :=
    hM.1.insert (hD.isSimpleSymmetric.isTwoCycle_mk_iff.mpr hqp) hdisj
  have hnot : s(q, p) ∉ M := fun h ↦ hunm ⟨s(q, p), h, Sym2.mem_mk_left q p⟩
  have hle := hM.2 (insert s(q, p) M) hM'
  rw [Finset.card_insert_of_notMem hnot] at hle
  omega

/-- Finite set of non-pendant vertices of `D`. -/
noncomputable def nonPendantFinset [Fintype V] (D : Digraph V) : Finset V := by
  classical exact Finset.univ.filter (IsNonPendant D)

/-- Membership in `nonPendantFinset D`. -/
@[simp, grind =] theorem mem_nonPendantFinset_iff [Fintype V] {D : Digraph V} {q : V} :
    q ∈ nonPendantFinset D ↔ IsNonPendant D q := by
  classical simp [nonPendantFinset]

/-- Every finite digraph in $\mathcal{D}$ has `Fintype.card V ≠ 1`. -/
theorem IsClassD.card_ne_one [Fintype V] {D : Digraph V} (hD : IsClassD D) :
    Fintype.card V ≠ 1 := by
  intro h1
  obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.mp h1
  have hv_np : IsNonPendant D v := by
    rintro ⟨j, hj, _⟩
    exact hj.ne (hv j).symm
  obtain ⟨p, hp, _⟩ := hD.exists_pendant_adj hv_np
  exact hv_np ((hv p) ▸ hp)

/-- For a strongly connected digraph `D ∈ \mathcal{D}` with `3 ≤ Fintype.card V`, every maximum
matching `M` has cardinality equal to the number of non-pendant vertices of `D`. (The hypothesis
`3 ≤ Fintype.card V` excludes $K_2$, which lies in $\mathcal{D}$ with `0` non-pendant vertices and
matching cardinality `1`.) -/
theorem IsClassD.card_maxMatching_eq_card_nonPendant [Fintype V] {D : Digraph V}
    (hD : IsClassD D) (hconn : D.IsStronglyConnected) (hcard : 3 ≤ Fintype.card V)
    {M : Finset (Sym2 V)} (hM : IsMaximumMatching D M) :
    M.card = (nonPendantFinset D).card := by
  classical
  have hunique_np : ∀ e ∈ M, ∃! q : V, q ∈ e ∧ IsNonPendant D q := by
    intro e heM
    have hpc := hD.isPendantCycle_of_mem_maxMatching hM heM
    rcases e with ⟨u, v⟩
    have huv : D.Adj u v := hpc.1.adj
    rcases (isPendantCycle_mk_iff.mp hpc).2 with hu | hv
    · have hv_np : IsNonPendant D v := by
        intro hv
        exact hD.isSimpleSymmetric.pendant_not_adj_pendant hconn hcard hu hv huv
      refine ⟨v, ⟨Sym2.mem_mk_right u v, hv_np⟩, fun q ⟨hqe, hq_np⟩ ↦ ?_⟩
      rcases Sym2.mem_iff.mp hqe with rfl | rfl
      · exact ((isNonPendant_iff.mp hq_np) hu).elim
      · rfl
    · have hu_np : IsNonPendant D u := by
        intro hu
        exact hD.isSimpleSymmetric.pendant_not_adj_pendant hconn hcard hu hv huv
      refine ⟨u, ⟨Sym2.mem_mk_left u v, hu_np⟩, fun q ⟨hqe, hq_np⟩ ↦ ?_⟩
      rcases Sym2.mem_iff.mp hqe with rfl | rfl
      · rfl
      · exact ((isNonPendant_iff.mp hq_np) hv).elim
  refine Finset.card_bij (fun e he ↦ (hunique_np e he).choose) ?_ ?_ ?_
  · intro e he
    exact mem_nonPendantFinset_iff.mpr (hunique_np e he).choose_spec.1.2
  · intro e₁ he₁ e₂ he₂ heq
    have h1 := (hunique_np e₁ he₁).choose_spec.1.1
    have h2 := (hunique_np e₂ he₂).choose_spec.1.1
    exact hM.1.eq_of_mem he₁ he₂ h1 (heq ▸ h2)
  · intro q hq
    have hq_np : IsNonPendant D q := mem_nonPendantFinset_iff.mp hq
    obtain ⟨e, heM, hqe⟩ := hD.isVertexMatched_of_isNonPendant hM hq_np
    exact ⟨e, heM, (hunique_np e heM).unique (hunique_np e heM).choose_spec.1 ⟨hqe, hq_np⟩⟩

/-- Both endpoints of a length-3 alternating cycle chain in `D ∈ \mathcal{D}` are pendant
vertices. -/
theorem IsClassD.isPendant_endpoints_of_length_four_altChain {D : Digraph V} (hD : IsClassD D)
    {M : Finset (Sym2 V)} (hM : IsMaximumMatching D M) {i j : V} {L : List V}
    (hL : IsCycleChain D i j L) (halt : IsAlternatingChain M L) (hlen : L.length = 4) :
    IsPendant D i ∧ IsPendant D j := by
  match L with
  | [a, q, z, b] =>
    have ha : a = i := by simpa using hL.2.2.1
    have hb : b = j := by simpa using hL.2.2.2.1
    subst ha hb
    have hnd := hL.2.1
    have hch := hL.2.2.2.2
    rw [isAlternatingChain_four_iff] at halt
    have hq_np : IsNonPendant D q := by
      intro hqp
      have ha_z : a = z := hqp.eq_of_isTwoCycle
        (by rw [Sym2.eq_swap]; exact (List.isChain_cons_cons.mp hch).1)
        (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
      have hnd_a : a ∉ [q, z, b] := (List.nodup_cons.mp hnd).1
      exact hnd_a (by simp [ha_z])
    have hz_np : IsNonPendant D z := by
      intro hzp
      have hq_b : q = b := hzp.eq_of_isTwoCycle
        (by
          rw [Sym2.eq_swap]
          exact (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1)
        (List.isChain_cons_cons.mp
          (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).2).1
      have hnd_q : q ∉ [z, b] := (List.nodup_cons.mp hnd.of_cons).1
      exact hnd_q (by simp [hq_b])
    have hpc_a := hD.isPendantCycle_of_mem_maxMatching hM halt.1
    have hpc_b := hD.isPendantCycle_of_mem_maxMatching hM halt.2.2
    exact ⟨(isPendantCycle_mk_iff.mp hpc_a).2.resolve_right (isNonPendant_iff.mp hq_np),
      (isPendantCycle_mk_iff.mp hpc_b).2.resolve_left (isNonPendant_iff.mp hz_np)⟩
  | [] => simp at hlen
  | [_] => simp at hlen
  | [_, _] => simp at hlen
  | [_, _, _] => simp at hlen
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

/-- A length-1 alternating cycle chain in `D ∈ \mathcal{D}` is a pendant cycle. -/
theorem IsClassD.isPendantCycle_of_length_two_altChain {D : Digraph V} (hD : IsClassD D)
    {M : Finset (Sym2 V)} (hM : IsMaximumMatching D M) {i j : V} {L : List V}
    (hL : IsCycleChain D i j L) (halt : IsAlternatingChain M L) (hlen : L.length = 2) :
    IsPendantCycle D s(i, j) := by
  match L with
  | [a, b] =>
    have ha : a = i := by simpa using hL.2.2.1
    have hb : b = j := by simpa using hL.2.2.2.1
    subst ha hb
    rw [isAlternatingChain_pair_iff] at halt
    exact hD.isPendantCycle_of_mem_maxMatching hM halt
  | [] => simp at hlen
  | [_] => simp at hlen
  | _ :: _ :: _ :: _ => simp at hlen

end PropOneAndTwo

/-! ### 2. Proposition 2.3: Bounded Length and Uniqueness of Alternating Cycle Chains -/

section PropThree

variable {V : Type*}

private lemma isNonPendant_of_chain_interior {D : Digraph V} {u v w : V}
    (huv : IsTwoCycle D s(u, v)) (hvw : IsTwoCycle D s(v, w)) (huw : u ≠ w) :
    IsNonPendant D v := by
  intro hv
  apply huw
  exact hv.eq_of_isTwoCycle (by rwa [Sym2.eq_swap]) hvw

/-- In any digraph `D ∈ \mathcal{D}`, every alternating cycle chain has at most `3` 2-cycles
(`L.length ≤ 4`). -/
theorem IsClassD.length_le_four_of_isAlternatingChain {D : Digraph V} (hD : IsClassD D)
    {M : Finset (Sym2 V)} (hM : IsMaximumMatching D M) {i j : V} {L : List V}
    (hL : IsCycleChain D i j L) (halt : IsAlternatingChain M L) : L.length ≤ 4 := by
  by_contra hgt
  have hodd : Odd (L.length - 1) := by simpa [length_chainEdges] using halt.1
  have h6 : 6 ≤ L.length := by
    rcases hodd with ⟨r, hr⟩
    omega
  match L with
  | a :: b :: c :: d :: e :: f :: rest =>
    have hnd := hL.2.1
    have hch := hL.2.2.2.2
    have hbc : IsTwoCycle D s(b, c) :=
      (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
    have hcd : IsTwoCycle D s(c, d) :=
      (List.isChain_cons_cons.mp
        (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).2).1
    have hde : IsTwoCycle D s(d, e) :=
      (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp
        (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).2).2).1
    have hbd : b ≠ d := by
      intro heq
      subst heq
      exact (List.nodup_cons.mp hnd.of_cons).1 (by simp)
    have hce : c ≠ e := by
      intro heq
      subst heq
      exact (List.nodup_cons.mp hnd.of_cons.of_cons).1 (by simp)
    have hc_np : IsNonPendant D c := isNonPendant_of_chain_interior hbc hcd hbd
    have hd_np : IsNonPendant D d := isNonPendant_of_chain_interior hcd hde hce
    have hcd_mem : s(c, d) ∈ M := by
      have hidx := (halt.2 2 (by simp)).mpr ⟨1, rfl⟩
      simpa [chainEdges_cons_cons] using hidx
    exact hD.not_mem_of_isNonPendantCycle hM
      (isNonPendantCycle_mk_iff.mpr ⟨hcd, hc_np, hd_np⟩) hcd_mem
  | [] => simp at h6
  | [_] => simp at h6
  | [_, _] => simp at h6
  | [_, _, _] => simp at h6
  | [_, _, _, _] => simp at h6
  | [_, _, _, _, _] => simp at h6

/-- Any alternating cycle chain in `D ∈ \mathcal{D}` has `L.length = 2` or `L.length = 4`. -/
theorem IsClassD.length_eq_two_or_four_of_isAlternatingChain {D : Digraph V} (hD : IsClassD D)
    {M : Finset (Sym2 V)} (hM : IsMaximumMatching D M) {i j : V} {L : List V}
    (hL : IsCycleChain D i j L) (halt : IsAlternatingChain M L) :
    L.length = 2 ∨ L.length = 4 := by
  have h2 : 2 ≤ L.length := hL.1
  have h4 : L.length ≤ 4 := hD.length_le_four_of_isAlternatingChain hM hL halt
  have hodd : Odd (L.length - 1) := by simpa [length_chainEdges] using halt.1
  rcases hodd with ⟨r, hr⟩
  omega

/-- In any digraph `D ∈ \mathcal{D}`, any alternating cycle chain between two vertices `i` and
`j` (even with respect to possibly different maximum matchings) is unique. -/
theorem IsClassD.eq_of_isAlternatingChain {D : Digraph V} (hD : IsClassD D)
    {M₁ M₂ : Finset (Sym2 V)} (hM₁ : IsMaximumMatching D M₁) (hM₂ : IsMaximumMatching D M₂)
    {i j : V} {L₁ L₂ : List V}
    (hL₁ : IsCycleChain D i j L₁) (halt₁ : IsAlternatingChain M₁ L₁)
    (hL₂ : IsCycleChain D i j L₂) (halt₂ : IsAlternatingChain M₂ L₂) : L₁ = L₂ := by
  rcases hD.length_eq_two_or_four_of_isAlternatingChain hM₁ hL₁ halt₁ with hlen1 | hlen1 <;>
    rcases hD.length_eq_two_or_four_of_isAlternatingChain hM₂ hL₂ halt₂ with hlen2 | hlen2
  · match L₁, L₂ with
    | [a₁, b₁], [a₂, b₂] =>
      have ha1 : a₁ = i := by simpa using hL₁.2.2.1
      have hb1 : b₁ = j := by simpa using hL₁.2.2.2.1
      have ha2 : a₂ = i := by simpa using hL₂.2.2.1
      have hb2 : b₂ = j := by simpa using hL₂.2.2.2.1
      simp [ha1, hb1, ha2, hb2]
    | [], _ | [_], _ | _ :: _ :: _ :: _, _ | _, [] | _, [_] | _, _ :: _ :: _ :: _ =>
      simp at hlen1 hlen2
  · exfalso
    obtain ⟨hi_p, _⟩ := hD.isPendant_endpoints_of_length_four_altChain hM₂ hL₂ halt₂ hlen2
    match L₁, L₂ with
    | [a₁, b₁], [a₂, q, z, b₂] =>
      have ha1 : a₁ = i := by simpa using hL₁.2.2.1
      have hb1 : b₁ = j := by simpa using hL₁.2.2.2.1
      have ha2 : a₂ = i := by simpa using hL₂.2.2.1
      have hij : IsTwoCycle D s(i, j) := by
        rw [← ha1, ← hb1]
        exact (List.isChain_cons_cons.mp hL₁.2.2.2.2).1
      have hiq : IsTwoCycle D s(i, q) := by
        rw [← ha2]
        exact (List.isChain_cons_cons.mp hL₂.2.2.2.2).1
      have hqj : q = j := hi_p.eq_of_isTwoCycle hiq hij
      have hlast2 : b₂ = j := by simpa using hL₂.2.2.2.1
      subst hqj hlast2
      exact (List.nodup_cons.mp hL₂.2.1.of_cons).1 (by simp)
    | [], _ | [_], _ | _ :: _ :: _ :: _, _ | _, [] | _, [_] | _, [_, _] | _, [_, _, _]
    | _, _ :: _ :: _ :: _ :: _ :: _ => simp at hlen1 hlen2
  · exfalso
    obtain ⟨hi_p, _⟩ := hD.isPendant_endpoints_of_length_four_altChain hM₁ hL₁ halt₁ hlen1
    match L₁, L₂ with
    | [a₁, q, z, b₁], [a₂, b₂] =>
      have ha1 : a₁ = i := by simpa using hL₁.2.2.1
      have ha2 : a₂ = i := by simpa using hL₂.2.2.1
      have hb2 : b₂ = j := by simpa using hL₂.2.2.2.1
      have hij : IsTwoCycle D s(i, j) := by
        rw [← ha2, ← hb2]
        exact (List.isChain_cons_cons.mp hL₂.2.2.2.2).1
      have hiq : IsTwoCycle D s(i, q) := by
        rw [← ha1]
        exact (List.isChain_cons_cons.mp hL₁.2.2.2.2).1
      have hqj : q = j := hi_p.eq_of_isTwoCycle hiq hij
      have hlast1 : b₁ = j := by simpa using hL₁.2.2.2.1
      subst hqj hlast1
      exact (List.nodup_cons.mp hL₁.2.1.of_cons).1 (by simp)
    | _, [] | _, [_] | _, _ :: _ :: _ :: _ | [], _ | [_], _ | [_, _], _ | [_, _, _], _
    | _ :: _ :: _ :: _ :: _ :: _, _ => simp at hlen1 hlen2
  · obtain ⟨hi_p, hj_p⟩ := hD.isPendant_endpoints_of_length_four_altChain hM₁ hL₁ halt₁ hlen1
    match L₁, L₂ with
    | [a₁, q₁, z₁, b₁], [a₂, q₂, z₂, b₂] =>
      have ha1 : a₁ = i := by simpa using hL₁.2.2.1
      have hb1 : b₁ = j := by simpa using hL₁.2.2.2.1
      have ha2 : a₂ = i := by simpa using hL₂.2.2.1
      have hb2 : b₂ = j := by simpa using hL₂.2.2.2.1
      have hiq1 : IsTwoCycle D s(i, q₁) := by
        rw [← ha1]
        exact (List.isChain_cons_cons.mp hL₁.2.2.2.2).1
      have hiq2 : IsTwoCycle D s(i, q₂) := by
        rw [← ha2]
        exact (List.isChain_cons_cons.mp hL₂.2.2.2.2).1
      have hzj1 : IsTwoCycle D s(j, z₁) := by
        rw [← hb1, Sym2.eq_swap]
        exact (List.isChain_cons_cons.mp
          (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hL₁.2.2.2.2).2).2).1
      have hzj2 : IsTwoCycle D s(j, z₂) := by
        rw [← hb2, Sym2.eq_swap]
        exact (List.isChain_cons_cons.mp
          (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hL₂.2.2.2.2).2).2).1
      have hq : q₁ = q₂ := hi_p.eq_of_isTwoCycle hiq1 hiq2
      have hz : z₁ = z₂ := hj_p.eq_of_isTwoCycle hzj1 hzj2
      simp [ha1, hb1, ha2, hb2, hq, hz]
    | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | _ :: _ :: _ :: _ :: _ :: _, _
    | _, [] | _, [_] | _, [_, _] | _, [_, _, _] | _, _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hlen1 hlen2

/-- In `D ∈ \mathcal{D}`, `altChain D i j` coincides with any alternating cycle chain `L` from `i`
to `j` with respect to any maximum matching `M`. -/
theorem IsClassD.altChain_eq_of_isAlternatingChain [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : IsClassD D) {M : Finset (Sym2 V)} (hM : M ∈ maxMatchings D) {i j : V} {L : List V}
    (hL : IsCycleChain D i j L) (halt : IsAlternatingChain M L) : altChain D i j = L := by
  have hmm : IsMaximallyMatchable D i j :=
    ⟨M, mem_matchingChainMatchings_iff.mpr ⟨hM, L, hL, halt⟩⟩
  obtain ⟨hL', M', hM', halt'⟩ := isCycleChain_altChain hmm
  exact hD.eq_of_isAlternatingChain (mem_maxMatchings_iff.mp hM')
    (mem_maxMatchings_iff.mp hM) hL' halt' hL halt

/-- Reversal symmetry of `matchingChainMatchings`: $\mathbb{M}(j, i) = \mathbb{M}(i, j)$. -/
theorem matchingChainMatchings_comm [Fintype V] [DecidableEq V] (D : Digraph V) (i j : V) :
    matchingChainMatchings D j i = matchingChainMatchings D i j := by
  ext M
  simp only [mem_matchingChainMatchings_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨L, hL, halt⟩ ↦ ⟨L.reverse, hL.reverse, halt.reverse⟩,
    fun ⟨L, hL, halt⟩ ↦ ⟨L.reverse, hL.reverse, halt.reverse⟩⟩

/-- Symmetry of `IsMaximallyMatchable`: `IsMaximallyMatchable D j i ↔ IsMaximallyMatchable D i j`.
-/
theorem isMaximallyMatchable_comm [Fintype V] [DecidableEq V] (D : Digraph V) (i j : V) :
    IsMaximallyMatchable D j i ↔ IsMaximallyMatchable D i j := by
  simp only [isMaximallyMatchable_iff, matchingChainMatchings_comm]

/-- In `D ∈ \mathcal{D}`, reversing endpoints reverses `altChain`:
`altChain D j i = (altChain D i j).reverse`. -/
theorem IsClassD.altChain_reverse [Fintype V] [DecidableEq V] {D : Digraph V} (hD : IsClassD D)
    {i j : V} (h : IsMaximallyMatchable D i j) :
    altChain D j i = (altChain D i j).reverse := by
  obtain ⟨hL, M, hM, halt⟩ := isCycleChain_altChain h
  exact hD.altChain_eq_of_isAlternatingChain hM hL.reverse halt.reverse

/-- In `D ∈ \mathcal{D}`, `betaBar A j i M = betaBar A i j M`. -/
theorem IsClassD.betaBar_comm [Fintype V] [DecidableEq V] {R : Type*} [CommSemiring R]
    {A : Matrix V V R} (hD : IsClassD (matrixDigraph A)) (i j : V) (M : Finset (Sym2 V)) :
    betaBar A j i M = betaBar A i j M := by
  classical
  by_cases h : IsMaximallyMatchable (matrixDigraph A) i j
  · rw [betaBar_def, betaBar_def, hD.altChain_reverse h, toFinset_chainEdges_reverse]
  · have hji : ¬ IsMaximallyMatchable (matrixDigraph A) j i := by
      rwa [isMaximallyMatchable_comm]
    rw [betaBar_def, betaBar_def, altChain_of_not_isMaximallyMatchable h,
      altChain_of_not_isMaximallyMatchable hji]

end PropThree

/-! ### 3. Pendant-Neighbor Decompositions, Remark 2.6 (Repaired), and $\Delta_A$ Product Formula -/

section MatchingDecomp

variable {V R : Type*}

/-- The finite set of all pendant vertices adjacent to a vertex `q` in `D`. -/
noncomputable def pendantNeighbors [Fintype V] (D : Digraph V) (q : V) : Finset V := by
  classical exact Finset.univ.filter fun p ↦ IsPendant D p ∧ D.Adj q p

/-- Membership in `pendantNeighbors D q`. -/
@[simp, grind =] theorem mem_pendantNeighbors_iff [Fintype V] {D : Digraph V} {q p : V} :
    p ∈ pendantNeighbors D q ↔ IsPendant D p ∧ D.Adj q p := by
  classical simp [pendantNeighbors]

/-- In `D ∈ \mathcal{D}`, every non-pendant vertex has nonempty `pendantNeighbors`. -/
theorem IsClassD.pendantNeighbors_nonempty [Fintype V] {D : Digraph V} (hD : IsClassD D) {q : V}
    (hq : IsNonPendant D q) : (pendantNeighbors D q).Nonempty := by
  obtain ⟨p, hp, hqp⟩ := hD.exists_pendant_adj hq
  exact ⟨p, mem_pendantNeighbors_iff.mpr ⟨hp, hqp⟩⟩

/-- Distinct vertices have disjoint `pendantNeighbors`. -/
theorem IsSimpleSymmetric.disjoint_pendantNeighbors [Fintype V] {D : Digraph V}
    (hD : IsSimpleSymmetric D) {q₁ q₂ : V} (hne : q₁ ≠ q₂) :
    Disjoint (pendantNeighbors D q₁) (pendantNeighbors D q₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_pendantNeighbors_iff] at hp₁ hp₂
  exact hne (hp₁.1.eq_of_adj hD (hD.adj_symm hp₁.2) (hD.adj_symm hp₂.2))

/-- The local cycle-product sum $\alpha_q = \sum_{p \in N_p(q)} a_{qp} a_{pq}$ at vertex `q`. -/
noncomputable def alphaCoeff [Fintype V] [CommSemiring R] (A : Matrix V V R) (q : V) : R :=
  ∑ p ∈ pendantNeighbors (matrixDigraph A) q, A q p * A p q

/-- Definitional unfolding of `alphaCoeff`. -/
lemma alphaCoeff_def [Fintype V] [CommSemiring R] (A : Matrix V V R) (q : V) :
    alphaCoeff A q = ∑ p ∈ pendantNeighbors (matrixDigraph A) q, A q p * A p q := rfl

/-- Given a choice function `f : ∀ q ∈ nonPendantFinset D, V` selecting a pendant neighbor
`f q hq ∈ pendantNeighbors D q` for each non-pendant vertex `q`, `matchingOfChoice D f` is the
corresponding set of pendant 2-cycles `{s(q, f q hq) | q ∈ nonPendantFinset D}`. -/
noncomputable def matchingOfChoice [Fintype V] [DecidableEq V] (D : Digraph V)
    (f : ∀ q ∈ nonPendantFinset D, V) : Finset (Sym2 V) :=
  (nonPendantFinset D).attach.image fun q ↦ s(q.1, f q.1 q.2)

/-- Definitional unfolding of `matchingOfChoice`. -/
lemma matchingOfChoice_def [Fintype V] [DecidableEq V] (D : Digraph V)
    (f : ∀ q ∈ nonPendantFinset D, V) :
    matchingOfChoice D f = (nonPendantFinset D).attach.image fun q ↦ s(q.1, f q.1 q.2) := rfl

/-- Membership in `matchingOfChoice D f`. -/
@[simp, grind =] theorem mem_matchingOfChoice_iff [Fintype V] [DecidableEq V] {D : Digraph V}
    {f : ∀ q ∈ nonPendantFinset D, V} {e : Sym2 V} :
    e ∈ matchingOfChoice D f ↔ ∃ q : V, ∃ hq : q ∈ nonPendantFinset D, s(q, f q hq) = e := by
  simp [matchingOfChoice]

private lemma matchingOfChoice_pair_inj [Fintype V] {D : Digraph V}
    {S : Finset V} (hS : S ⊆ nonPendantFinset D)
    (f : ∀ r ∈ S, V) (hf : ∀ r (hr : r ∈ S), f r hr ∈ pendantNeighbors D r) :
    Function.Injective (fun r : {x // x ∈ S} ↦ s(r.1, f r.1 r.2)) := by
  rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ heq
  have hf₂ := mem_pendantNeighbors_iff.mp (hf r₂ hr₂)
  have hr₁_np : IsNonPendant D r₁ := mem_nonPendantFinset_iff.mp (hS hr₁)
  rcases Sym2.eq_iff.mp heq with ⟨hreq, _⟩ | ⟨h1, _⟩
  · exact Subtype.ext hreq
  · exfalso
    dsimp only at h1
    rw [h1] at hr₁_np
    exact hr₁_np hf₂.1

/-- For `D ∈ \mathcal{D}`, `D.IsStronglyConnected`, and `3 ≤ Fintype.card V`, any valid pendant
choice function `f` yields a maximum matching `matchingOfChoice D f`. -/
theorem IsClassD.isMaximumMatching_matchingOfChoice [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : IsClassD D) (hconn : D.IsStronglyConnected) (hcard : 3 ≤ Fintype.card V)
    (f : ∀ q ∈ nonPendantFinset D, V)
    (hf : ∀ q (hq : q ∈ nonPendantFinset D), f q hq ∈ pendantNeighbors D q) :
    IsMaximumMatching D (matchingOfChoice D f) := by
  classical
  have hinj := matchingOfChoice_pair_inj Finset.Subset.rfl f hf
  have hcyc : IsCycleMatching D (matchingOfChoice D f) := by
    refine ⟨?_, ?_⟩
    · intro e he
      rw [matchingOfChoice, Finset.mem_image] at he
      rcases he with ⟨⟨q, hq⟩, _, rfl⟩
      exact hD.isSimpleSymmetric.isTwoCycle_mk_iff.mpr (mem_pendantNeighbors_iff.mp (hf q hq)).2
    · intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
      rw [Finset.mem_coe, matchingOfChoice, Finset.mem_image] at he₁ he₂
      rcases he₁ with ⟨⟨q₁, hq₁⟩, _, rfl⟩
      rcases he₂ with ⟨⟨q₂, hq₂⟩, _, rfl⟩
      have hq₁₂ : q₁ ≠ q₂ := fun h ↦ hne (by subst h; rfl)
      have hf₁ := mem_pendantNeighbors_iff.mp (hf q₁ hq₁)
      have hf₂ := mem_pendantNeighbors_iff.mp (hf q₂ hq₂)
      have hq₁_np : IsNonPendant D q₁ := mem_nonPendantFinset_iff.mp hq₁
      have hq₂_np : IsNonPendant D q₂ := mem_nonPendantFinset_iff.mp hq₂
      rcases Sym2.mem_iff.mp hv₁ with h1a | h1b <;>
        rcases Sym2.mem_iff.mp hv₂ with h2a | h2b
      · exact hq₁₂ (h1a.symm.trans h2a)
      · dsimp only at h1a h2b
        rw [← h1a, h2b] at hq₁_np
        exact hq₁_np hf₂.1
      · dsimp only at h1b h2a
        rw [← h2a, h1b] at hq₂_np
        exact hq₂_np hf₁.1
      · exact hq₁₂ (Finset.disjoint_left.mp
          (hD.isSimpleSymmetric.disjoint_pendantNeighbors hq₁₂)
          (hf q₁ hq₁) ((h1b.symm.trans h2b) ▸ hf q₂ hq₂) |>.elim)
  refine ⟨hcyc, fun M' hM' ↦ ?_⟩
  obtain ⟨M0, hM0⟩ := maxMatchings_nonempty D
  have hM0' : IsMaximumMatching D M0 := mem_maxMatchings_iff.mp hM0
  have hcard_M0 := hD.card_maxMatching_eq_card_nonPendant hconn hcard hM0'
  have hM'_le : M'.card ≤ M0.card := hM0'.2 M' hM'
  rw [hcard_M0] at hM'_le
  have hcard_f : (matchingOfChoice D f).card = (nonPendantFinset D).card := by
    rw [matchingOfChoice, Finset.card_image_of_injective _ hinj, Finset.card_attach]
  omega

/-- Every maximum matching `M` of `D ∈ \mathcal{D}` (with `D.IsStronglyConnected` and
`3 ≤ Fintype.card V`) arises uniquely from a choice function in
`(nonPendantFinset D).pi (fun q ↦ pendantNeighbors D q)`. -/
theorem IsClassD.existsUnique_choice_of_isMaximumMatching [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : IsClassD D) (hconn : D.IsStronglyConnected) (hcard : 3 ≤ Fintype.card V)
    {M : Finset (Sym2 V)} (hM : IsMaximumMatching D M) :
    ∃! f : ∀ q ∈ nonPendantFinset D, V,
      (∀ q (hq : q ∈ nonPendantFinset D), f q hq ∈ pendantNeighbors D q) ∧
        matchingOfChoice D f = M := by
  classical
  have hex_p : ∀ q (hq : q ∈ nonPendantFinset D),
      ∃ p ∈ pendantNeighbors D q, s(q, p) ∈ M := by
    intro q hq
    have hq_np : IsNonPendant D q := mem_nonPendantFinset_iff.mp hq
    obtain ⟨p, hpM⟩ := isVertexMatched_iff_exists_partner.mp
      (hD.isVertexMatched_of_isNonPendant hM hq_np)
    have hpc := hD.isPendantCycle_of_mem_maxMatching hM hpM
    have hp_p : IsPendant D p :=
      (isPendantCycle_mk_iff.mp hpc).2.resolve_left (isNonPendant_iff.mp hq_np)
    exact ⟨p, mem_pendantNeighbors_iff.mpr ⟨hp_p, hpc.1.adj⟩, hpM⟩
  let f : ∀ q ∈ nonPendantFinset D, V := fun q hq ↦ (hex_p q hq).choose
  have hf_mem : ∀ q (hq : q ∈ nonPendantFinset D), f q hq ∈ pendantNeighbors D q :=
    fun q hq ↦ (hex_p q hq).choose_spec.1
  have hf_inM : ∀ q (hq : q ∈ nonPendantFinset D), s(q, f q hq) ∈ M :=
    fun q hq ↦ (hex_p q hq).choose_spec.2
  have hsub : matchingOfChoice D f ⊆ M := by
    intro e he
    rw [matchingOfChoice, Finset.mem_image] at he
    rcases he with ⟨⟨q, hq⟩, _, rfl⟩
    exact hf_inM q hq
  have hcard_f : (matchingOfChoice D f).card = (nonPendantFinset D).card := by
    have hmax_f := hD.isMaximumMatching_matchingOfChoice hconn hcard f hf_mem
    exact hD.card_maxMatching_eq_card_nonPendant hconn hcard hmax_f
  have hcard_M : M.card = (nonPendantFinset D).card :=
    hD.card_maxMatching_eq_card_nonPendant hconn hcard hM
  have heq : matchingOfChoice D f = M :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨f, ⟨hf_mem, heq⟩, ?_⟩
  intro g ⟨hg_mem, hgeq⟩
  funext q hq
  have hqM : s(q, g q hq) ∈ M := by
    rw [← hgeq, matchingOfChoice, Finset.mem_image]
    exact ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩
  have heq_e := hM.1.eq_of_mem hqM (hf_inM q hq)
    (Sym2.mem_mk_left q (g q hq)) (Sym2.mem_mk_left q (f q hq))
  rcases Sym2.eq_iff.mp heq_e with ⟨_, hgf⟩ | ⟨hqg, _⟩
  · exact hgf
  · exfalso
    exact (isNonPendant_iff.mp (mem_nonPendantFinset_iff.mp hq))
      (hqg ▸ (mem_pendantNeighbors_iff.mp (hf_mem q hq)).1)

/-- For a simple symmetric digraph `D`, a pendant neighbor `p` of `q`, and a cycle matching `M`,
`M` matches `p` if and only if `s(p, q) ∈ M`. -/
theorem IsSimpleSymmetric.isVertexMatched_pendant_iff_pair_mem {D : Digraph V}
    (hD : IsSimpleSymmetric D) {M : Finset (Sym2 V)} (hM : IsCycleMatching D M)
    {q p : V} (hp : IsPendant D p) (hqp : D.Adj q p) :
    IsVertexMatched M p ↔ s(p, q) ∈ M := by
  refine ⟨fun hm ↦ ?_, fun hm ↦ ⟨s(p, q), hm, Sym2.mem_mk_left p q⟩⟩
  rcases isVertexMatched_iff_exists_partner.mp hm with ⟨x, hx⟩
  have hxq : x = q := hp.eq_of_adj hD (hM.isTwoCycle hx).adj (hD.adj_symm hqp)
  rwa [← hxq]

/-- For a strongly connected `D ∈ \mathcal{D}` and any vertex `q` with nonempty
`pendantNeighbors D q`, $\mathbb{M} = \bigcup_{p \in N_p(q)} \mathbb{M}(p)$. -/
theorem IsClassD.matchedMaxMatchings_pendant_biUnion [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : IsClassD D) (hconn : D.IsStronglyConnected)
    {q : V} (hne : (pendantNeighbors D q).Nonempty) :
    (pendantNeighbors D q).biUnion (matchedMaxMatchings D) = maxMatchings D := by
  classical
  have h1 : Fintype.card V ≠ 1 := hD.card_ne_one
  obtain ⟨p₀, hp₀⟩ := hne
  have hp₀' := mem_pendantNeighbors_iff.mp hp₀
  by_cases hle2 : Fintype.card V ≤ 2
  · have hqp₀ : q ≠ p₀ := hD.isSimpleSymmetric.ne_of_adj hp₀'.2
    have hc2 : Fintype.card V = 2 := by
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨q⟩
      omega
    have huniv : (Finset.univ : Finset V) = {q, p₀} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_pair hqp₀, Finset.card_univ, hc2])).symm
    ext M
    simp only [Finset.mem_biUnion, mem_matchedMaxMatchings_iff, mem_maxMatchings_iff]
    refine ⟨fun ⟨_, _, hM, _⟩ ↦ hM, fun hM ↦ ⟨p₀, hp₀, hM, ?_⟩⟩
    have hcard_ge : 1 ≤ M.card := by
      simpa using hM.2 {s(q, p₀)}
        (isCycleMatching_singleton_iff.mpr (hD.isSimpleSymmetric.isTwoCycle_mk_iff.mpr hp₀'.2))
    obtain ⟨e, heM⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
    rcases e with ⟨a, b⟩
    have hne_ab := (hM.1.isTwoCycle heM).ne
    have ha : a = q ∨ a = p₀ := by
      have hmem : a ∈ ({q, p₀} : Finset V) := huniv ▸ Finset.mem_univ a
      simpa using hmem
    have hb : b = q ∨ b = p₀ := by
      have hmem : b ∈ ({q, p₀} : Finset V) := huniv ▸ Finset.mem_univ b
      simpa using hmem
    refine ⟨s(a, b), heM, ?_⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hne_ab rfl).elim
    · exact Sym2.mem_mk_right _ _
    · exact Sym2.mem_mk_left _ _
    · exact (hne_ab rfl).elim
  · have h3 : 3 ≤ Fintype.card V := by omega
    have hq : IsNonPendant D q := fun hq ↦
      hD.isSimpleSymmetric.pendant_not_adj_pendant hconn h3 hq hp₀'.1 hp₀'.2
    ext M
    simp only [Finset.mem_biUnion, mem_matchedMaxMatchings_iff, mem_maxMatchings_iff]
    refine ⟨fun ⟨_, _, hM, _⟩ ↦ hM, fun hM ↦ ?_⟩
    obtain ⟨f, hf_mem, hf_eq⟩ := (hD.existsUnique_choice_of_isMaximumMatching hconn h3 hM).exists
    have hq' : q ∈ nonPendantFinset D := mem_nonPendantFinset_iff.mpr hq
    refine ⟨f q hq', hf_mem q hq', hM, ?_⟩
    rw [← hf_eq, matchingOfChoice, isVertexMatched_iff]
    exact ⟨s(q, f q hq'), Finset.mem_image.mpr ⟨⟨q, hq'⟩, Finset.mem_attach _ _, rfl⟩,
      Sym2.mem_mk_right q (f q hq')⟩

/-- Distinct pendant neighbors of `q` have disjoint sets of maximum matchings. (The single-index
intersection $\bigcap_{m=1}^{s+1} \mathbb{M}(i_m) = \emptyset$ fails when $s = 0$.) -/
theorem IsSimpleSymmetric.disjoint_matchedMaxMatchings_of_ne [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : IsSimpleSymmetric D) {q p₁ p₂ : V}
    (hp₁ : p₁ ∈ pendantNeighbors D q) (hp₂ : p₂ ∈ pendantNeighbors D q) (hne : p₁ ≠ p₂) :
    Disjoint (matchedMaxMatchings D p₁) (matchedMaxMatchings D p₂) := by
  rw [Finset.disjoint_left]
  intro M hm₁ hm₂
  rw [mem_matchedMaxMatchings_iff, mem_maxMatchings_iff] at hm₁ hm₂
  rw [mem_pendantNeighbors_iff] at hp₁ hp₂
  have h1 : s(p₁, q) ∈ M :=
    (hD.isVertexMatched_pendant_iff_pair_mem hm₁.1.1 hp₁.1 hp₁.2).mp hm₁.2
  have h2 : s(p₂, q) ∈ M :=
    (hD.isVertexMatched_pendant_iff_pair_mem hm₂.1.1 hp₂.1 hp₂.2).mp hm₂.2
  have hsame : s(p₁, q) = s(p₂, q) :=
    hm₁.1.1.eq_of_mem h1 h2 (Sym2.mem_mk_right p₁ q) (Sym2.mem_mk_right p₂ q)
  rcases Sym2.eq_iff.mp hsame with ⟨hp, _⟩ | ⟨hp1q, _⟩
  · exact hne hp
  · exact hD.ne_of_adj hp₁.2 hp1q.symm

/-- For `D ∈ \mathcal{D}` and a pendant neighbor `p` of `q`, $\mathbb{M}(p, q) = \mathbb{M}(p)$.
-/
theorem IsClassD.matchingChainMatchings_pendant_eq [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : IsClassD D) {q p : V} (hp : p ∈ pendantNeighbors D q) :
    matchingChainMatchings D p q = matchedMaxMatchings D p := by
  rw [mem_pendantNeighbors_iff] at hp
  ext M
  simp only [mem_matchingChainMatchings_iff, mem_matchedMaxMatchings_iff]
  refine and_congr_right fun hM ↦ ?_
  have hMmax : IsMaximumMatching D M := mem_maxMatchings_iff.mp hM
  constructor
  · rintro ⟨L, hL, halt⟩
    rcases hD.length_eq_two_or_four_of_isAlternatingChain hMmax hL halt with h2 | h4
    · match L with
      | [a, b] =>
        have ha : a = p := by simpa using hL.2.2.1
        rw [isAlternatingChain_pair_iff] at halt
        exact ⟨s(a, b), halt, ha ▸ Sym2.mem_mk_left a b⟩
      | [] | [_] | _ :: _ :: _ :: _ => simp at h2
    · match L with
      | [a, x, y, b] =>
        have ha : a = p := by simpa using hL.2.2.1
        rw [isAlternatingChain_four_iff] at halt
        rw [← ha]
        exact ⟨s(a, x), halt.1, Sym2.mem_mk_left a x⟩
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h4
  · intro hm
    have hs : s(p, q) ∈ M :=
      (hD.isSimpleSymmetric.isVertexMatched_pendant_iff_pair_mem hMmax.1 hp.1 hp.2).mp hm
    refine ⟨[p, q], isCycleChain_pair_iff.mpr ?_, isAlternatingChain_pair_iff.mpr hs⟩
    exact hD.isSimpleSymmetric.isTwoCycle_mk_iff.mpr (hD.isSymmetric hp.2)

/-- For `D ∈ \mathcal{D}` and a pendant neighbor `p` of `q`, `altChain D p q = [p, q]`. -/
theorem IsClassD.altChain_pendant [Fintype V] [DecidableEq V] {D : Digraph V} (hD : IsClassD D)
    {q p : V} (hp : p ∈ pendantNeighbors D q) {M : Finset (Sym2 V)}
    (hM : M ∈ matchedMaxMatchings D p) : altChain D p q = [p, q] := by
  rw [mem_pendantNeighbors_iff] at hp
  rw [mem_matchedMaxMatchings_iff] at hM
  have hs : s(p, q) ∈ M :=
    (hD.isSimpleSymmetric.isVertexMatched_pendant_iff_pair_mem
      (mem_maxMatchings_iff.mp hM.1).1 hp.1 hp.2).mp hM.2
  exact hD.altChain_eq_of_isAlternatingChain hM.1
    (isCycleChain_pair_iff.mpr (hD.isSimpleSymmetric.isTwoCycle_mk_iff.mpr (hD.isSymmetric hp.2)))
    (isAlternatingChain_pair_iff.mpr hs)

/-- Swap the pendant cycle `s(q, p₁)` for `s(q, p₂)` in a matching `M`. -/
def swapPendantCycle [DecidableEq V] (M : Finset (Sym2 V)) (q p₁ p₂ : V) : Finset (Sym2 V) :=
  insert s(q, p₂) (M.erase s(q, p₁))

/-- Swapping a pendant neighbor `p₁` for `p₂` (both in `pendantNeighbors D q`) maps
`matchedMaxMatchings D p₁` bijectively to `matchedMaxMatchings D p₂`. -/
theorem IsClassD.swapPendantCycle_mem [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : IsClassD D) (hconn : D.IsStronglyConnected) (hcard : 3 ≤ Fintype.card V)
    {q p₁ p₂ : V} (hq : IsNonPendant D q)
    (hp₁ : p₁ ∈ pendantNeighbors D q) (hp₂ : p₂ ∈ pendantNeighbors D q)
    {M : Finset (Sym2 V)} (hM : M ∈ matchedMaxMatchings D p₁) :
    swapPendantCycle M q p₁ p₂ ∈ matchedMaxMatchings D p₂ ∧
      swapPendantCycle (swapPendantCycle M q p₁ p₂) q p₂ p₁ = M ∧
        (swapPendantCycle M q p₁ p₂).erase s(q, p₂) = M.erase s(q, p₁) := by
  classical
  have hM' := mem_matchedMaxMatchings_iff.mp hM
  have hMmax : IsMaximumMatching D M := mem_maxMatchings_iff.mp hM'.1
  have hp₁' := mem_pendantNeighbors_iff.mp hp₁
  have hp₂' := mem_pendantNeighbors_iff.mp hp₂
  have hqp₁ : s(q, p₁) ∈ M := by
    rw [Sym2.eq_swap]
    exact (hD.isSimpleSymmetric.isVertexMatched_pendant_iff_pair_mem hMmax.1 hp₁'.1 hp₁'.2).mp
      hM'.2
  have h_unm_p₂ : p₁ ≠ p₂ → ¬ IsVertexMatched M p₂ := by
    intro hne hm₂
    have hdisj := hD.isSimpleSymmetric.disjoint_matchedMaxMatchings_of_ne hp₁ hp₂ hne
    exact Finset.disjoint_left.mp hdisj hM (mem_matchedMaxMatchings_iff.mpr ⟨hM'.1, hm₂⟩)
  have h_not_in_erase : s(q, p₂) ∉ M.erase s(q, p₁) := by
    intro hmem
    by_cases hne : p₁ = p₂
    · subst hne
      exact (Finset.mem_erase.mp hmem).1 rfl
    · exact h_unm_p₂ hne ⟨s(q, p₂), Finset.mem_of_mem_erase hmem, Sym2.mem_mk_right q p₂⟩
  have hM2_max : IsMaximumMatching D (swapPendantCycle M q p₁ p₂) := by
    obtain ⟨f, ⟨hf_mem, hf_eq⟩, _⟩ :=
      hD.existsUnique_choice_of_isMaximumMatching hconn hcard hMmax
    have hq' : q ∈ nonPendantFinset D := mem_nonPendantFinset_iff.mpr hq
    have hfq : f q hq' = p₁ := by
      have hfqM : s(q, f q hq') ∈ M := by
        rw [← hf_eq, matchingOfChoice, Finset.mem_image]
        exact ⟨⟨q, hq'⟩, Finset.mem_attach _ _, rfl⟩
      have heq := hMmax.1.eq_of_mem hfqM hqp₁ (Sym2.mem_mk_left q (f q hq'))
        (Sym2.mem_mk_left q p₁)
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact ((isNonPendant_iff.mp hq) (h ▸ hp₁'.1)).elim
    let g : ∀ r ∈ nonPendantFinset D, V := fun r hr ↦ if r = q then p₂ else f r hr
    have hg_mem : ∀ r (hr : r ∈ nonPendantFinset D), g r hr ∈ pendantNeighbors D r := by
      intro r hr
      dsimp only [g]
      split_ifs with hrq
      · subst hrq; exact hp₂
      · exact hf_mem r hr
    have hg_eq : matchingOfChoice D g = swapPendantCycle M q p₁ p₂ := by
      rw [swapPendantCycle, ← hf_eq]
      ext e
      simp only [matchingOfChoice, Finset.mem_insert, Finset.mem_erase, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨r, hr, rfl⟩
        by_cases hrq : r = q
        · subst hrq
          simp [g]
        · right
          refine ⟨?_, r, hr, ?_⟩
          · intro hsame
            rcases Sym2.eq_iff.mp hsame with ⟨hrq', _⟩ | ⟨hrp, _⟩
            · exact hrq hrq'
            · exact (isNonPendant_iff.mp (mem_nonPendantFinset_iff.mp hr)) (hrp ▸ hp₁'.1)
          · simp [g, hrq]
      · rintro (rfl | ⟨hne, r, hr, rfl⟩)
        · exact ⟨q, hq', by simp [g]⟩
        · have hrq : r ≠ q := fun heq ↦ by subst heq; exact hne (by simp [hfq])
          exact ⟨r, hr, by simp [g, hrq]⟩
    rw [← hg_eq]
    exact hD.isMaximumMatching_matchingOfChoice hconn hcard g hg_mem
  refine ⟨mem_matchedMaxMatchings_iff.mpr ⟨mem_maxMatchings_iff.mpr hM2_max,
    ⟨s(q, p₂), Finset.mem_insert_self _ _, Sym2.mem_mk_right q p₂⟩⟩, ?_, ?_⟩
  · rw [swapPendantCycle, swapPendantCycle, Finset.erase_insert h_not_in_erase,
      Finset.insert_erase hqp₁]
  · rw [swapPendantCycle, Finset.erase_insert h_not_in_erase]

/-- For a strongly connected `D(A) ∈ \mathcal{D}` and any two pendant neighbors `p₁, p₂` of a
vertex `q`,
$\sum_{M \in \mathbb{M}(p_1, q)} \beta_{\overline{p_1, q}}(M) =
\sum_{M \in \mathbb{M}(p_2, q)} \beta_{\overline{p_2, q}}(M)$. -/
theorem IsClassD.sum_betaBar_pendant_eq [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]
    {A : Matrix V V R} (hD : IsClassD (matrixDigraph A))
    (hconn : (matrixDigraph A).IsStronglyConnected)
    {q p₁ p₂ : V} (hp₁ : p₁ ∈ pendantNeighbors (matrixDigraph A) q)
    (hp₂ : p₂ ∈ pendantNeighbors (matrixDigraph A) q) :
    ∑ M ∈ matchingChainMatchings (matrixDigraph A) p₁ q, betaBar A p₁ q M =
      ∑ M ∈ matchingChainMatchings (matrixDigraph A) p₂ q, betaBar A p₂ q M := by
  classical
  have h1 : Fintype.card V ≠ 1 := hD.card_ne_one
  by_cases hle2 : Fintype.card V ≤ 2
  · have hc2 : Fintype.card V = 2 := by
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨q⟩
      omega
    have hqp₁ : q ≠ p₁ := hD.isSimpleSymmetric.ne_of_adj (mem_pendantNeighbors_iff.mp hp₁).2
    have hqp₂ : q ≠ p₂ := hD.isSimpleSymmetric.ne_of_adj (mem_pendantNeighbors_iff.mp hp₂).2
    have huniv : (Finset.univ : Finset V) = {q, p₁} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_pair hqp₁, Finset.card_univ, hc2])).symm
    rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ p₂) with rfl | hp₂'
    · exact (hqp₂ rfl).elim
    · obtain rfl := Finset.mem_singleton.mp hp₂'
      rfl
  · have h3 : 3 ≤ Fintype.card V := by omega
    have hp₁' := mem_pendantNeighbors_iff.mp hp₁
    have hq : IsNonPendant (matrixDigraph A) q := fun hq ↦
      hD.isSimpleSymmetric.pendant_not_adj_pendant hconn h3 hq hp₁'.1 hp₁'.2
    rw [hD.matchingChainMatchings_pendant_eq hp₁, hD.matchingChainMatchings_pendant_eq hp₂]
    refine Finset.sum_bij (fun M _ ↦ swapPendantCycle M q p₁ p₂) ?_ ?_ ?_ ?_
    · intro M hM
      exact (hD.swapPendantCycle_mem hconn h3 hq hp₁ hp₂ hM).1
    · intro M₁ hM₁ M₂ hM₂ heq
      have h1 := (hD.swapPendantCycle_mem hconn h3 hq hp₁ hp₂ hM₁).2.1
      have h2 := (hD.swapPendantCycle_mem hconn h3 hq hp₁ hp₂ hM₂).2.1
      rw [← h1, ← h2, heq]
    · intro M' hM'
      refine ⟨swapPendantCycle M' q p₂ p₁,
        (hD.swapPendantCycle_mem hconn h3 hq hp₂ hp₁ hM').1,
        (hD.swapPendantCycle_mem hconn h3 hq hp₂ hp₁ hM').2.1⟩
    · intro M hM
      have hM2 := (hD.swapPendantCycle_mem hconn h3 hq hp₁ hp₂ hM).1
      have her := (hD.swapPendantCycle_mem hconn h3 hq hp₁ hp₂ hM).2.2
      rw [betaBar_def, betaBar_def, hD.altChain_pendant hp₁ hM, hD.altChain_pendant hp₂ hM2]
      simp only [chainEdges_pair, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.sdiff_singleton_eq_erase]
      rw [Sym2.eq_swap (a := p₁) (b := q), Sym2.eq_swap (a := p₂) (b := q), her]

private lemma matchingProd_matchingOfChoice [Fintype V] [DecidableEq V] [CommSemiring R]
    (A : Matrix V V R)
    (f : ∀ q ∈ nonPendantFinset (matrixDigraph A), V)
    (hf : ∀ q (hq : q ∈ nonPendantFinset (matrixDigraph A)),
      f q hq ∈ pendantNeighbors (matrixDigraph A) q) :
    matchingProd A (matchingOfChoice (matrixDigraph A) f) =
      ∏ q ∈ (nonPendantFinset (matrixDigraph A)).attach,
        A q.1 (f q.1 q.2) * A (f q.1 q.2) q.1 := by
  have hinj := matchingOfChoice_pair_inj Finset.Subset.rfl f hf
  rw [matchingProd_def, matchingOfChoice, Finset.prod_image (fun x _ y _ h ↦ hinj h)]
  exact Finset.prod_congr rfl fun q _ ↦ sym2CycleProd_mk A q.1 (f q.1 q.2)

/-- **$\Delta_A$ Product Formula**: For any real (or commutative-semiring) matrix `A` with strongly
connected `D(A) ∈ \mathcal{D}` and `3 ≤ Fintype.card V`,
$\Delta_A = \prod_{q \in V \setminus P} \alpha_q$, where
$\alpha_q = \sum_{p \in N_p(q)} a_{qp} a_{pq}$. -/
theorem IsClassD.deltaMatrix_eq_prod_alphaCoeff [Fintype V] [DecidableEq V] [CommSemiring R]
    {A : Matrix V V R} (hD : IsClassD (matrixDigraph A))
    (hconn : (matrixDigraph A).IsStronglyConnected) (hcard : 3 ≤ Fintype.card V) :
    deltaMatrix A = ∏ q ∈ nonPendantFinset (matrixDigraph A), alphaCoeff A q := by
  classical
  let D := matrixDigraph A
  let Q := nonPendantFinset D
  change deltaMatrix A = ∏ q ∈ Q, ∑ p ∈ pendantNeighbors D q, A q p * A p q
  rw [Finset.prod_sum, deltaMatrix_def]
  symm
  refine Finset.sum_bij (fun f _ ↦ matchingOfChoice D f) ?_ ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_pi] at hf
    exact mem_maxMatchings_iff.mpr (hD.isMaximumMatching_matchingOfChoice hconn hcard f hf)
  · intro f₁ hf₁ f₂ hf₂ heq
    rw [Finset.mem_pi] at hf₁ hf₂
    have hM := hD.isMaximumMatching_matchingOfChoice hconn hcard f₁ hf₁
    exact (hD.existsUnique_choice_of_isMaximumMatching hconn hcard hM).unique ⟨hf₁, rfl⟩
      ⟨hf₂, heq.symm⟩
  · intro M hM
    obtain ⟨f, ⟨hf_mem, hf_eq⟩, _⟩ :=
      hD.existsUnique_choice_of_isMaximumMatching hconn hcard (mem_maxMatchings_iff.mp hM)
    exact ⟨f, Finset.mem_pi.mpr hf_mem, hf_eq⟩
  · intro f hf
    rw [Finset.mem_pi] at hf
    exact (matchingProd_matchingOfChoice A f hf).symm

/-- **Single-vertex factorization of $\Delta_A$**: for a pendant neighbor `p` of `q` in a strongly
connected `D(A) ∈ \mathcal{D}`,
$\Delta_A = \alpha_q \sum_{M \in \mathbb{M}(p, q)} \beta_{\overline{p,q}}(M)$. -/
theorem IsClassD.deltaMatrix_eq_alphaCoeff_mul_sum_betaBar [Fintype V] [DecidableEq V]
    {R : Type*} [CommRing R] {A : Matrix V V R} (hD : IsClassD (matrixDigraph A))
    (hconn : (matrixDigraph A).IsStronglyConnected) {q p : V}
    (hp : p ∈ pendantNeighbors (matrixDigraph A) q) :
    deltaMatrix A =
      alphaCoeff A q * ∑ M ∈ matchingChainMatchings (matrixDigraph A) p q, betaBar A p q M := by
  have hunion := hD.matchedMaxMatchings_pendant_biUnion hconn ⟨p, hp⟩
  rw [deltaMatrix_def, ← hunion, Finset.sum_biUnion]
  · have hsplit : ∀ r ∈ pendantNeighbors (matrixDigraph A) q,
        ∑ M ∈ matchedMaxMatchings (matrixDigraph A) r, matchingProd A M =
          (A q r * A r q) *
            ∑ M ∈ matchingChainMatchings (matrixDigraph A) r q, betaBar A r q M := by
      intro r hr
      rw [hD.matchingChainMatchings_pendant_eq hr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun M hM ↦ ?_
      have hr' := mem_pendantNeighbors_iff.mp hr
      have hM' := mem_matchedMaxMatchings_iff.mp hM
      have hsr : s(q, r) ∈ M := by
        rw [Sym2.eq_swap]
        exact (hD.isSimpleSymmetric.isVertexMatched_pendant_iff_pair_mem
          (mem_maxMatchings_iff.mp hM'.1).1 hr'.1 hr'.2).mp hM'.2
      rw [betaBar_def, hD.altChain_pendant hr hM]
      simp only [chainEdges_pair, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
      have hs : A q r * A r q = matchingProd A {s(q, r)} := by
        simp [matchingProd_def, sym2CycleProd_mk]
      rw [Sym2.eq_swap (a := r) (b := q), hs]
      exact (matchingProd_sdiff_mul A (Finset.singleton_subset_iff.mpr hsr)).symm
    rw [Finset.sum_congr rfl hsplit]
    have hconst : ∀ r ∈ pendantNeighbors (matrixDigraph A) q,
        ∑ M ∈ matchingChainMatchings (matrixDigraph A) r q, betaBar A r q M =
          ∑ M ∈ matchingChainMatchings (matrixDigraph A) p q, betaBar A p q M :=
      fun r hr ↦ hD.sum_betaBar_pendant_eq hconn hr hp
    have hrew : ∑ r ∈ pendantNeighbors (matrixDigraph A) q,
        (A q r * A r q) * ∑ M ∈ matchingChainMatchings (matrixDigraph A) r q, betaBar A r q M =
        ∑ r ∈ pendantNeighbors (matrixDigraph A) q,
          (A q r * A r q) * ∑ M ∈ matchingChainMatchings (matrixDigraph A) p q, betaBar A p q M :=
      Finset.sum_congr rfl fun r hr ↦ by rw [hconst r hr]
    rw [hrew, ← Finset.sum_mul, ← alphaCoeff_def]
  · intro r₁ hr₁ r₂ hr₂ hne
    exact hD.isSimpleSymmetric.disjoint_matchedMaxMatchings_of_ne hr₁ hr₂ hne

/-- Product over remaining non-pendant vertices equals the $\beta_{\overline{p,q}}$ sum. -/
theorem IsClassD.sum_betaBar_pendant_eq_prod_erase [Fintype V] [DecidableEq V] {R : Type*}
    [CommRing R] {A : Matrix V V R} (hD : IsClassD (matrixDigraph A))
    (hconn : (matrixDigraph A).IsStronglyConnected) (hcard : 3 ≤ Fintype.card V)
    {q p : V} (hq : IsNonPendant (matrixDigraph A) q)
    (hp : p ∈ pendantNeighbors (matrixDigraph A) q) :
    ∑ M ∈ matchingChainMatchings (matrixDigraph A) p q, betaBar A p q M =
      ∏ r ∈ (nonPendantFinset (matrixDigraph A)).erase q, alphaCoeff A r := by
  classical
  let D := matrixDigraph A
  let Q := nonPendantFinset D
  have hqQ : q ∈ Q := mem_nonPendantFinset_iff.mpr hq
  rw [hD.matchingChainMatchings_pendant_eq hp]
  change _ = ∏ r ∈ Q.erase q, ∑ x ∈ pendantNeighbors D r, A r x * A x r
  rw [Finset.prod_sum]
  symm
  refine Finset.sum_bij
    (fun f _ ↦ matchingOfChoice D (fun r hr ↦
      if hre : r = q then p else f r (Finset.mem_erase.mpr ⟨hre, hr⟩)))
    ?_ ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_pi] at hf
    have hf_mem : ∀ r (hr : r ∈ Q),
        (if hre : r = q then p else f r (Finset.mem_erase.mpr ⟨hre, hr⟩)) ∈
          pendantNeighbors D r := by
      intro r hr
      split_ifs with hre
      · subst hre; exact hp
      · exact hf r (Finset.mem_erase.mpr ⟨hre, hr⟩)
    have hmax := hD.isMaximumMatching_matchingOfChoice hconn hcard _ hf_mem
    refine mem_matchedMaxMatchings_iff.mpr ⟨mem_maxMatchings_iff.mpr hmax, ?_⟩
    rw [matchingOfChoice, isVertexMatched_iff]
    refine ⟨s(q, p), Finset.mem_image.mpr ⟨⟨q, hqQ⟩, Finset.mem_attach _ _, by simp⟩,
      Sym2.mem_mk_right q p⟩
  · intro f₁ hf₁ f₂ hf₂ heq
    rw [Finset.mem_pi] at hf₁ hf₂
    have hmem : ∀ f ∈ (Q.erase q).pi (fun r ↦ pendantNeighbors D r), ∀ r (hr : r ∈ Q),
        (if hre : r = q then p else f r (Finset.mem_erase.mpr ⟨hre, hr⟩)) ∈
          pendantNeighbors D r := by
      intro f hf r hr
      split_ifs with hre
      · subst hre; exact hp
      · exact (Finset.mem_pi.mp hf) r (Finset.mem_erase.mpr ⟨hre, hr⟩)
    have hM := hD.isMaximumMatching_matchingOfChoice hconn hcard _ (hmem f₁ (Finset.mem_pi.mpr hf₁))
    have h12 := (hD.existsUnique_choice_of_isMaximumMatching hconn hcard hM).unique
      ⟨hmem f₁ (Finset.mem_pi.mpr hf₁), rfl⟩ ⟨hmem f₂ (Finset.mem_pi.mpr hf₂), heq.symm⟩
    funext r hr
    have hne : r ≠ q := (Finset.mem_erase.mp hr).1
    have hval := congrFun (congrFun h12 r) (Finset.mem_erase.mp hr).2
    simpa [hne] using hval
  · intro M hM
    have hM' := mem_matchedMaxMatchings_iff.mp hM
    have hMmax : IsMaximumMatching D M := mem_maxMatchings_iff.mp hM'.1
    obtain ⟨f, ⟨hf_mem, hf_eq⟩, _⟩ :=
      hD.existsUnique_choice_of_isMaximumMatching hconn hcard hMmax
    have hp' := mem_pendantNeighbors_iff.mp hp
    have hqpM : s(q, p) ∈ M := by
      rw [Sym2.eq_swap]
      exact (hD.isSimpleSymmetric.isVertexMatched_pendant_iff_pair_mem hMmax.1 hp'.1 hp'.2).mp
        hM'.2
    have hfq : f q hqQ = p := by
      have hfqM : s(q, f q hqQ) ∈ M := by
        rw [← hf_eq, matchingOfChoice, Finset.mem_image]
        exact ⟨⟨q, hqQ⟩, Finset.mem_attach _ _, rfl⟩
      have heq := hMmax.1.eq_of_mem hfqM hqpM (Sym2.mem_mk_left q (f q hqQ))
        (Sym2.mem_mk_left q p)
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact (hq (h ▸ hp'.1)).elim
    refine ⟨fun r hr ↦ f r (Finset.mem_erase.mp hr).2,
      Finset.mem_pi.mpr fun r hr ↦ hf_mem r (Finset.mem_erase.mp hr).2, ?_⟩
    rw [← hf_eq]
    congr 1
    funext r hr
    split_ifs with hre
    · subst hre; exact hfq.symm
    · rfl
  · intro f hf
    rw [Finset.mem_pi] at hf
    let g : ∀ r ∈ Q, V := fun r hr ↦
      if hre : r = q then p else f r (Finset.mem_erase.mpr ⟨hre, hr⟩)
    have hg_mem : ∀ r (hr : r ∈ Q), g r hr ∈ pendantNeighbors D r := by
      intro r hr
      dsimp only [g]
      split_ifs with hre
      · subst hre; exact hp
      · exact hf r (Finset.mem_erase.mpr ⟨hre, hr⟩)
    have hM_mem : matchingOfChoice D g ∈ matchedMaxMatchings D p := by
      have hmax := hD.isMaximumMatching_matchingOfChoice hconn hcard g hg_mem
      refine mem_matchedMaxMatchings_iff.mpr ⟨mem_maxMatchings_iff.mpr hmax, ?_⟩
      rw [matchingOfChoice, isVertexMatched_iff]
      refine ⟨s(q, p), Finset.mem_image.mpr ⟨⟨q, hqQ⟩, Finset.mem_attach _ _, by simp [g]⟩,
        Sym2.mem_mk_right q p⟩
    rw [betaBar_def, hD.altChain_pendant hp hM_mem]
    simp only [chainEdges_pair, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.sdiff_singleton_eq_erase]
    have hp' := mem_pendantNeighbors_iff.mp hp
    have herase_eq : (matchingOfChoice D g).erase s(p, q) =
        (Q.erase q).attach.image fun r ↦ s(r.1, f r.1 r.2) := by
      ext e
      rw [Finset.mem_erase, matchingOfChoice, Finset.mem_image, Finset.mem_image]
      simp only [Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨hne, r, hr, rfl⟩
        have hrq : r ≠ q := fun h ↦ by subst h; apply hne; simp [g, Sym2.eq_swap]
        exact ⟨r, Finset.mem_erase.mpr ⟨hrq, hr⟩, by simp [g, hrq]⟩
      · rintro ⟨r, hr, rfl⟩
        have hrq : r ≠ q := (Finset.mem_erase.mp hr).1
        have hrQ : r ∈ Q := (Finset.mem_erase.mp hr).2
        refine ⟨?_, r, hrQ, by simp [g, hrq]⟩
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨hrp, _⟩ | ⟨hrq', _⟩
        · exact (mem_nonPendantFinset_iff.mp hrQ) (hrp ▸ hp'.1)
        · exact hrq hrq'
    have hinj' := matchingOfChoice_pair_inj (Finset.erase_subset q Q)
      (fun r hr ↦ f r hr) (fun r hr ↦ hf r hr)
    rw [herase_eq, matchingProd_def, Finset.prod_image (fun x _ y _ h ↦ hinj' h)]
    symm
    exact Finset.prod_congr rfl fun r _ ↦ sym2CycleProd_mk A r.1 (f r.1 r.2)

/-- Product over all non-pendant vertices except `q` and `z` equals the
$\beta_{\overline{p_q, p_z}}$ sum for length-3 alternating chain `[p_q, q, z, p_z]`. -/
theorem IsClassD.sum_betaBar_length_three_eq_prod_erase_erase [Fintype V] [DecidableEq V]
    {R : Type*} [CommRing R] {A : Matrix V V R} (hD : IsClassD (matrixDigraph A))
    (hconn : (matrixDigraph A).IsStronglyConnected) (hcard : 3 ≤ Fintype.card V)
    {q z p₁ p₂ : V} (hq : IsNonPendant (matrixDigraph A) q)
    (hz : IsNonPendant (matrixDigraph A) z) (hqz : q ≠ z) (hadj : (matrixDigraph A).Adj q z)
    (hp₁ : p₁ ∈ pendantNeighbors (matrixDigraph A) q)
    (hp₂ : p₂ ∈ pendantNeighbors (matrixDigraph A) z) :
    ∑ M ∈ matchingChainMatchings (matrixDigraph A) p₁ p₂, betaBar A p₁ p₂ M =
      ∏ r ∈ ((nonPendantFinset (matrixDigraph A)).erase q).erase z, alphaCoeff A r := by
  classical
  let D := matrixDigraph A
  let Q := nonPendantFinset D
  have hqQ : q ∈ Q := mem_nonPendantFinset_iff.mpr hq
  have hzQ : z ∈ Q := mem_nonPendantFinset_iff.mpr hz
  have hp₁' := mem_pendantNeighbors_iff.mp hp₁
  have hp₂' := mem_pendantNeighbors_iff.mp hp₂
  have hp₁_ne_z : p₁ ≠ z := fun h ↦ hz (h ▸ hp₁'.1)
  have hp₂_ne_q : p₂ ≠ q := fun h ↦ hq (h ▸ hp₂'.1)
  have hp₁_ne_p₂ : p₁ ≠ p₂ := fun h ↦
    hqz (hp₁'.1.eq_of_adj hD.isSimpleSymmetric (hD.isSymmetric hp₁'.2)
      (h ▸ hD.isSymmetric hp₂'.2))
  have hL_cyc : IsCycleChain D p₁ p₂ [p₁, q, z, p₂] := by
    refine ⟨by simp, ?_, rfl, rfl, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, not_or, or_false, and_true]
      exact ⟨⟨hD.isSimpleSymmetric.ne_of_adj (hD.isSymmetric hp₁'.2), hp₁_ne_z, hp₁_ne_p₂⟩,
        ⟨hqz, hp₂_ne_q.symm⟩, hD.isSimpleSymmetric.ne_of_adj hp₂'.2⟩
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨hD.isSimpleSymmetric.isTwoCycle_mk_iff.mpr (hD.isSymmetric hp₁'.2),
        hD.isSimpleSymmetric.isTwoCycle_mk_iff.mpr hadj,
        hD.isSimpleSymmetric.isTwoCycle_mk_iff.mpr hp₂'.2⟩
  have hmem_iff : ∀ M : Finset (Sym2 V),
      M ∈ matchingChainMatchings D p₁ p₂ ↔
        M ∈ maxMatchings D ∧ s(q, p₁) ∈ M ∧ s(z, p₂) ∈ M := by
    intro M
    rw [mem_matchingChainMatchings_iff]
    refine and_congr_right fun hM ↦ ?_
    have hMmax : IsMaximumMatching D M := mem_maxMatchings_iff.mp hM
    constructor
    · rintro ⟨L, hL, halt⟩
      have hlen : L.length = 4 := by
        rcases hD.length_eq_two_or_four_of_isAlternatingChain hMmax hL halt with h2 | h4
        · exfalso
          match L with
          | [a, b] =>
            have ha : a = p₁ := by simpa using hL.2.2.1
            have hb : b = p₂ := by simpa using hL.2.2.2.1
            have hadj₁₂ : D.Adj p₁ p₂ := by
              rw [← ha, ← hb]
              exact ((List.isChain_cons_cons.mp hL.2.2.2.2).1).adj
            exact hp₂_ne_q
              (hp₁'.1.eq_of_adj hD.isSimpleSymmetric hadj₁₂ (hD.isSymmetric hp₁'.2))
          | [] | [_] | _ :: _ :: _ :: _ => simp at h2
        · exact h4
      have hLeq : L = [p₁, q, z, p₂] := by
        match L with
        | [a, q', z', b] =>
          have ha : a = p₁ := by simpa using hL.2.2.1
          have hb : b = p₂ := by simpa using hL.2.2.2.1
          have hq' : q' = q := hp₁'.1.eq_of_isTwoCycle
            (by rw [← ha]; exact (List.isChain_cons_cons.mp hL.2.2.2.2).1)
            (hD.isSimpleSymmetric.isTwoCycle_mk_iff.mpr (hD.isSymmetric hp₁'.2))
          have hz' : z' = z := hp₂'.1.eq_of_isTwoCycle
            (by
              rw [← hb, Sym2.eq_swap]
              exact (List.isChain_cons_cons.mp
                (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hL.2.2.2.2).2).2).1)
            (hD.isSimpleSymmetric.isTwoCycle_mk_iff.mpr (hD.isSymmetric hp₂'.2))
          simp [ha, hb, hq', hz']
        | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen
      rw [hLeq, isAlternatingChain_four_iff] at halt
      exact ⟨by rw [Sym2.eq_swap]; exact halt.1, halt.2.2⟩
    · rintro ⟨h1, h2⟩
      have hqz_notM : s(q, z) ∉ M := fun hmem ↦ hD.not_mem_of_isNonPendantCycle hMmax
        (isNonPendantCycle_mk_iff.mpr ⟨hD.isSimpleSymmetric.isTwoCycle_mk_iff.mpr hadj, hq, hz⟩)
        hmem
      refine ⟨[p₁, q, z, p₂], hL_cyc, isAlternatingChain_four_iff.mpr ?_⟩
      exact ⟨by rw [Sym2.eq_swap]; exact h1, hqz_notM, h2⟩
  have halt_eq : altChain D p₁ p₂ = [p₁, q, z, p₂] := by
    obtain ⟨M0, hM0⟩ := maxMatchings_nonempty D
    have hM0max := mem_maxMatchings_iff.mp hM0
    obtain ⟨f0, ⟨hf0_mem, _⟩, _⟩ :=
      hD.existsUnique_choice_of_isMaximumMatching hconn hcard hM0max
    let g0 : ∀ r ∈ Q, V := fun r hr ↦ if r = q then p₁ else if r = z then p₂ else f0 r hr
    have hg0_mem : ∀ r (hr : r ∈ Q), g0 r hr ∈ pendantNeighbors D r := by
      intro r hr
      dsimp only [g0]
      split_ifs with hrq hrz
      · subst hrq; exact hp₁
      · subst hrz; exact hp₂
      · exact hf0_mem r hr
    have hM_g0 := mem_maxMatchings_iff.mpr
      (hD.isMaximumMatching_matchingOfChoice hconn hcard g0 hg0_mem)
    have hqz_notM : s(q, z) ∉ matchingOfChoice D g0 := fun hmem ↦
      hD.not_mem_of_isNonPendantCycle (mem_maxMatchings_iff.mp hM_g0)
        (isNonPendantCycle_mk_iff.mpr ⟨hD.isSimpleSymmetric.isTwoCycle_mk_iff.mpr hadj, hq, hz⟩)
        hmem
    have hs1 : s(p₁, q) ∈ matchingOfChoice D g0 := by
      rw [Sym2.eq_swap, matchingOfChoice, Finset.mem_image]
      exact ⟨⟨q, hqQ⟩, Finset.mem_attach _ _, by simp [g0]⟩
    have hs2 : s(z, p₂) ∈ matchingOfChoice D g0 := by
      rw [matchingOfChoice, Finset.mem_image]
      exact ⟨⟨z, hzQ⟩, Finset.mem_attach _ _, by simp [g0, hqz.symm]⟩
    exact hD.altChain_eq_of_isAlternatingChain hM_g0 hL_cyc
      (isAlternatingChain_four_iff.mpr ⟨hs1, hqz_notM, hs2⟩)
  let Q' := (Q.erase q).erase z
  change _ = ∏ r ∈ Q', ∑ x ∈ pendantNeighbors D r, A r x * A x r
  rw [Finset.prod_sum]
  symm
  refine Finset.sum_bij
    (fun f _ ↦ matchingOfChoice D (fun r hr ↦
      if hrq : r = q then p₁
      else if hrz : r = z then p₂
      else f r (Finset.mem_erase.mpr ⟨hrz, Finset.mem_erase.mpr ⟨hrq, hr⟩⟩)))
    ?_ ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_pi] at hf
    have hf_mem : ∀ r (hr : r ∈ Q),
        (if hrq : r = q then p₁ else if hrz : r = z then p₂
          else f r (Finset.mem_erase.mpr ⟨hrz, Finset.mem_erase.mpr ⟨hrq, hr⟩⟩)) ∈
          pendantNeighbors D r := by
      intro r hr
      split_ifs with hrq hrz
      · subst hrq; exact hp₁
      · subst hrz; exact hp₂
      · exact hf r (Finset.mem_erase.mpr ⟨hrz, Finset.mem_erase.mpr ⟨hrq, hr⟩⟩)
    have hmax := mem_maxMatchings_iff.mpr
      (hD.isMaximumMatching_matchingOfChoice hconn hcard _ hf_mem)
    refine (hmem_iff _).mpr ⟨hmax, ?_, ?_⟩
    · rw [matchingOfChoice, Finset.mem_image]
      exact ⟨⟨q, hqQ⟩, Finset.mem_attach _ _, by simp⟩
    · rw [matchingOfChoice, Finset.mem_image]
      exact ⟨⟨z, hzQ⟩, Finset.mem_attach _ _, by simp [hqz.symm]⟩
  · intro f₁ hf₁ f₂ hf₂ heq
    rw [Finset.mem_pi] at hf₁ hf₂
    have hmem : ∀ f ∈ Q'.pi (fun r ↦ pendantNeighbors D r), ∀ r (hr : r ∈ Q),
        (if hrq : r = q then p₁ else if hrz : r = z then p₂
          else f r (Finset.mem_erase.mpr ⟨hrz, Finset.mem_erase.mpr ⟨hrq, hr⟩⟩)) ∈
          pendantNeighbors D r := by
      intro f hf r hr
      split_ifs with hrq hrz
      · subst hrq; exact hp₁
      · subst hrz; exact hp₂
      · exact (Finset.mem_pi.mp hf) r (Finset.mem_erase.mpr ⟨hrz, Finset.mem_erase.mpr ⟨hrq, hr⟩⟩)
    have hM := hD.isMaximumMatching_matchingOfChoice hconn hcard _ (hmem f₁ (Finset.mem_pi.mpr hf₁))
    have h12 := (hD.existsUnique_choice_of_isMaximumMatching hconn hcard hM).unique
      ⟨hmem f₁ (Finset.mem_pi.mpr hf₁), rfl⟩ ⟨hmem f₂ (Finset.mem_pi.mpr hf₂), heq.symm⟩
    funext r hr
    have hrz : r ≠ z := (Finset.mem_erase.mp hr).1
    have hrq : r ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    have hval := congrFun (congrFun h12 r) (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
    simpa [hrq, hrz] using hval
  · intro M hM
    obtain ⟨hMmax_mem, hs1, hs2⟩ := (hmem_iff M).mp hM
    have hMmax : IsMaximumMatching D M := mem_maxMatchings_iff.mp hMmax_mem
    obtain ⟨f, ⟨hf_mem, hf_eq⟩, _⟩ :=
      hD.existsUnique_choice_of_isMaximumMatching hconn hcard hMmax
    have hfq : f q hqQ = p₁ := by
      have hfqM : s(q, f q hqQ) ∈ M := by
        rw [← hf_eq, matchingOfChoice, Finset.mem_image]
        exact ⟨⟨q, hqQ⟩, Finset.mem_attach _ _, rfl⟩
      have heq := hMmax.1.eq_of_mem hfqM hs1 (Sym2.mem_mk_left q (f q hqQ))
        (Sym2.mem_mk_left q p₁)
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact (hq (h ▸ hp₁'.1)).elim
    have hfz : f z hzQ = p₂ := by
      have hfzM : s(z, f z hzQ) ∈ M := by
        rw [← hf_eq, matchingOfChoice, Finset.mem_image]
        exact ⟨⟨z, hzQ⟩, Finset.mem_attach _ _, rfl⟩
      have heq := hMmax.1.eq_of_mem hfzM hs2 (Sym2.mem_mk_left z (f z hzQ))
        (Sym2.mem_mk_left z p₂)
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact (hz (h ▸ hp₂'.1)).elim
    refine ⟨fun r hr ↦ f r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2,
      Finset.mem_pi.mpr fun r hr ↦
        hf_mem r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2, ?_⟩
    rw [← hf_eq]
    congr 1
    funext r hr
    split_ifs with hrq hrz
    · subst hrq; exact hfq.symm
    · subst hrz; exact hfz.symm
    · rfl
  · intro f hf
    rw [Finset.mem_pi] at hf
    let g : ∀ r ∈ Q, V := fun r hr ↦
      if hrq : r = q then p₁
      else if hrz : r = z then p₂
      else f r (Finset.mem_erase.mpr ⟨hrz, Finset.mem_erase.mpr ⟨hrq, hr⟩⟩)
    rw [betaBar_def, halt_eq]
    have hsdiff : matchingOfChoice D g \ (chainEdges [p₁, q, z, p₂]).toFinset =
        Q'.attach.image fun r ↦ s(r.1, f r.1 r.2) := by
      ext e
      simp only [Finset.mem_sdiff, matchingOfChoice, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists, chainEdges_cons_cons, chainEdges_singleton, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨⟨r, hr, rfl⟩, hne1, _, hne3⟩
        have hrq : r ≠ q := fun h ↦ by subst h; apply hne1; simp [g, Sym2.eq_swap]
        have hrz : r ≠ z := fun h ↦ by subst h; apply hne3; simp [g, hqz.symm]
        refine ⟨r, Finset.mem_erase.mpr ⟨hrz, Finset.mem_erase.mpr ⟨hrq, hr⟩⟩,
          by simp [g, hrq, hrz]⟩
      · rintro ⟨r, hr, rfl⟩
        have hrz : r ≠ z := (Finset.mem_erase.mp hr).1
        have hrq : r ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        have hrQ : r ∈ Q := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
        refine ⟨⟨r, hrQ, by simp [g, hrq, hrz]⟩, ?_, ?_, ?_⟩
        · intro heq
          rcases Sym2.eq_iff.mp heq with ⟨hrp, _⟩ | ⟨hrq', _⟩
          · exact (mem_nonPendantFinset_iff.mp hrQ) (hrp ▸ hp₁'.1)
          · exact hrq hrq'
        · intro heq
          rcases Sym2.eq_iff.mp heq with ⟨hrq', _⟩ | ⟨hrz', _⟩
          · exact hrq hrq'
          · exact hrz hrz'
        · intro heq
          rcases Sym2.eq_iff.mp heq with ⟨hrz', _⟩ | ⟨hrp, _⟩
          · exact hrz hrz'
          · exact (mem_nonPendantFinset_iff.mp hrQ) (hrp ▸ hp₂'.1)
    have hinj' := matchingOfChoice_pair_inj
      (Finset.Subset.trans (Finset.erase_subset z _) (Finset.erase_subset q Q))
      (fun r hr ↦ f r hr) (fun r hr ↦ hf r hr)
    rw [hsdiff, matchingProd_def, Finset.prod_image (fun x _ y _ h ↦ hinj' h)]
    symm
    exact Finset.prod_congr rfl fun r _ ↦ sym2CycleProd_mk A r.1 (f r.1 r.2)

/-- Two-vertex factorization of $\Delta_A$: for distinct adjacent non-pendant vertices `q ≠ z`
with pendant neighbors `p₁` of `q` and `p₂` of `z`,
$\Delta_A = \alpha_q \alpha_z \sum_{M \in \mathbb{M}(p_1, p_2)} \beta_{\overline{p_1, p_2}}(M)$. -/
theorem IsClassD.deltaMatrix_eq_alphaCoeff_mul_alphaCoeff_mul_sum_betaBar [Fintype V]
    [DecidableEq V] {R : Type*} [CommRing R] {A : Matrix V V R}
    (hD : IsClassD (matrixDigraph A)) (hconn : (matrixDigraph A).IsStronglyConnected)
    (hcard : 3 ≤ Fintype.card V) {q z p₁ p₂ : V} (hq : IsNonPendant (matrixDigraph A) q)
    (hz : IsNonPendant (matrixDigraph A) z) (hqz : q ≠ z) (hadj : (matrixDigraph A).Adj q z)
    (hp₁ : p₁ ∈ pendantNeighbors (matrixDigraph A) q)
    (hp₂ : p₂ ∈ pendantNeighbors (matrixDigraph A) z) :
    deltaMatrix A =
      alphaCoeff A q * alphaCoeff A z *
        ∑ M ∈ matchingChainMatchings (matrixDigraph A) p₁ p₂, betaBar A p₁ p₂ M := by
  have hprod := hD.deltaMatrix_eq_prod_alphaCoeff hconn hcard
  have hsum := hD.sum_betaBar_length_three_eq_prod_erase_erase hconn hcard hq hz hqz hadj hp₁ hp₂
  have hqQ : q ∈ nonPendantFinset (matrixDigraph A) := mem_nonPendantFinset_iff.mpr hq
  have hzQ : z ∈ (nonPendantFinset (matrixDigraph A)).erase q :=
    Finset.mem_erase.mpr ⟨hqz.symm, mem_nonPendantFinset_iff.mpr hz⟩
  rw [hprod, hsum, ← Finset.mul_prod_erase _ _ hqQ,
    ← Finset.mul_prod_erase ((nonPendantFinset (matrixDigraph A)).erase q) _ hzQ, mul_assoc]

end MatchingDecomp

end Papers.arxiv_2312_08691
