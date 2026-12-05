module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zohreh Aliannejadi, Mehdi Alaeiyan, Alireza
   Gilani, "Generalized T-Edge Distance-Balanced Graphs", arXiv:2312.14863 (v1),
   https://arxiv.org/abs/2312.14863. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14863.Defs

/-!
# Strongly Generalized $t$-Edge Distance-Balanced Graphs and Edge-Shell Discrepancies

This module formalizes the edge-distance shell discrepancies in Section 1 and the strongly
generalized $t$-edge distance-balanced (`Gt-SEDB`) theory in Section 4 (Example 4.4 and Lemma 4.5)
of Zohreh Aliannejadi, Mehdi Alaeiyan, and Alireza Gilani, *Generalized $t$-Edge Distance-Balanced
Graphs* (`arXiv:2312.14863v1`), inside `namespace Papers.arxiv_2312_14863` under standard Lean
axioms.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2312_14863`:

* **Section 1 edge-shell discrepancy witnesses**:
  `edgeDistShell_zero_zero_ne_empty_c4`, `edgeDistShell_disjoint_pred`,
  `not_set_eq_stronglyEdgeDistBalanced_cycleGraph_four`.
* **`Gt-SEDB` definition and `t = 1` shell-range counterexample**:
  `not_unoriented_stronglyGenEdgeDistBalanced`, `c3c4ComplAdj`, `c3c4Compl`, `c3c4Compl_adj`,
  `instDecidableRelC3c4ComplAdj`, `c3c4Compl_stronglyGen_one_not_sedb_not_edb`.
* **Complete bipartite realizations and shell-summation hierarchy (Example 4.4 & Lemma 4.5)**:
  `isStronglyGenEdgeDistBalanced_completeBipartiteGraph_mul`,
  `isStronglyRatioEdgeDistBalanced_completeBipartiteGraph_repaired`,
  `exists_diam_two_isStronglyGenEdgeDistBalanced_not_isGenEdgeDistBalanced`,
  `k24_diam_two_isStronglyGenEdgeDistBalanced_not_isGenEdgeDistBalanced`,
  `k23_diam_two_isGenEdgeDistBalanced_not_isStronglyGenEdgeDistBalanced`,
  `isGenEdgeDistBalanced_of_isStronglyRatioEdgeDistBalanced`,
  `isEdgeDistBalanced_of_isStronglyEdgeDistBalanced`.

## Source correspondence

Corresponds to Section 1 (`template.tex:82–96`) and the `Gt-SEDB` portion of Section 4
(`template.tex:331–363`) of `template.tex` (`arXiv:2312.14863v1`):

* Section 1 edge-shell claims ($\acute{D}_0^0(f)$ and set-vs-cardinality `SEDB`):
  `edgeDistShell_zero_zero_ne_empty_c4`, `edgeDistShell_disjoint_pred`,
  `not_set_eq_stronglyEdgeDistBalanced_cycleGraph_four`.
* `Gt-SEDB` definition and `t = 1` specialization:
  `not_unoriented_stronglyGenEdgeDistBalanced`, `c3c4Compl`,
  `c3c4Compl_stronglyGen_one_not_sedb_not_edb`.
* Example 4.4: `isStronglyGenEdgeDistBalanced_completeBipartiteGraph_mul`,
  `isStronglyRatioEdgeDistBalanced_completeBipartiteGraph_repaired`.
* Lemma 4.5 and `t = 1` remark:
  `exists_diam_two_isStronglyGenEdgeDistBalanced_not_isGenEdgeDistBalanced`,
  `k24_diam_two_isStronglyGenEdgeDistBalanced_not_isGenEdgeDistBalanced`,
  `k23_diam_two_isGenEdgeDistBalanced_not_isStronglyGenEdgeDistBalanced`,
  `isGenEdgeDistBalanced_of_isStronglyRatioEdgeDistBalanced`,
  `isEdgeDistBalanced_of_isStronglyEdgeDistBalanced`.

See `README.md#formalization-notes` for detailed notes on the `(0, 0)`-shell and set-equality
`SEDB` typography in Section 1, and on the `+(t - 1)` shell offset and `1 ≤ i ≤ d - 1` range
truncation in Section 4.
-/

public section

namespace Papers.arxiv_2312_14863

open SimpleGraph

/-! ### 1. Section 1 Edge-Shell Discrepancies -/

section ShellDiscrepancies

/-- Concrete witness refuting `\acute{D}_0^0(f) = \phi`: on `cycleGraph 4`, the `(0, 0)`-shell
of the edge `s(0, 1)` equals `{⟨s(0, 1), _⟩}` and is nonempty. -/
theorem edgeDistShell_zero_zero_ne_empty_c4 :
    (cycleGraph 4).edgeDistShell 0 1 0 0 = {⟨s(0, 1), by decide⟩} ∧
      (cycleGraph 4).edgeDistShell 0 1 0 0 ≠ ∅ := by
  have h := edgeDistShell_zero_zero_eq_singleton (G := cycleGraph 4)
    (by decide : (cycleGraph 4).Adj 0 1)
  refine ⟨h, ?_⟩
  rw [h]
  exact Set.singleton_ne_empty _

/-- For every `1 ≤ i` and any vertices `a b` of a simple graph `G`, the shells
`G.edgeDistShell a b (i - 1) i` and `G.edgeDistShell a b i (i - 1)` are disjoint. -/
theorem edgeDistShell_disjoint_pred {V : Type*} (G : SimpleGraph V) (a b : V) {i : ℕ}
    (hi : 1 ≤ i) :
    Disjoint (G.edgeDistShell a b (i - 1) i) (G.edgeDistShell a b i (i - 1)) := by
  refine Set.disjoint_left.mpr fun e h1 h2 ↦ ?_
  rw [mem_edgeDistShell] at h1 h2
  have hcast : ((i - 1 : ℕ) : ℕ∞) = (i : ℕ∞) := h1.1.symm.trans h2.1
  have hnat : i - 1 = i := Nat.cast_injective hcast
  omega

/-- Disproof of the set-equality `SEDB` condition: `cycleGraph 4` is strongly edge
distance-balanced in shell cardinality (`IsStronglyEdgeDistBalanced`), yet for `i = 1` on edge
`0 ~ 1`, `edgeDistShell 0 1 0 1 ≠ edgeDistShell 0 1 1 0`. -/
theorem not_set_eq_stronglyEdgeDistBalanced_cycleGraph_four :
    (cycleGraph 4).IsStronglyEdgeDistBalanced ∧
      (cycleGraph 4).edgeDistShell 0 1 0 1 ≠ (cycleGraph 4).edgeDistShell 0 1 1 0 := by
  refine ⟨isStronglyEdgeDistBalanced_cycleGraph_four, fun heq ↦ ?_⟩
  have hadj30 : (cycleGraph 4).Adj 3 0 := by decide
  have hed13 : (cycleGraph 4).edist 1 3 = 2 :=
    edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨2, by decide, by decide⟩⟩
  have hed10 : (cycleGraph 4).edist 1 0 = 1 :=
    edist_eq_one_iff_adj.mpr (by decide)
  have hmem : ⟨s(3, 0), hadj30⟩ ∈ (cycleGraph 4).edgeDistShell 0 1 0 1 := by
    rw [mem_edgeDistShell, edgeEDist_mk, edgeEDist_mk]
    simp [hed13, hed10]
  have hmem' : ⟨s(3, 0), hadj30⟩ ∈ (cycleGraph 4).edgeDistShell 0 1 1 0 := heq ▸ hmem
  exact Set.disjoint_left.mp (edgeDistShell_disjoint_pred (cycleGraph 4) 0 1 (by decide))
    hmem hmem'

end ShellDiscrepancies

/-! ### 2. `Gt-SEDB` Definition and `t = 1` Shell-Range Counterexample -/

section StronglyDefAndCounterexample

variable {V : Type*}

/-- Impossibility of the unoriented `+(t - 1)` `Gt-SEDB` definition: on any graph of diameter at
least `2` with `1 < t`, no graph can satisfy `|D'_{i-1}^i(f)| = t |D'_i^{i-1}(f)| + (t - 1)`
for all edges in both endpoint orderings. -/
theorem not_unoriented_stronglyGenEdgeDistBalanced {G : SimpleGraph V}
    (hdiam : 2 ≤ G.diam) {t : ℕ} (ht : 1 < t) :
    ¬ ∀ ⦃a b : V⦄, G.Adj a b → ∀ i ∈ Set.Icc 1 (G.diam - 1),
      G.edgeDistShellCard a b (i - 1) i = t * G.edgeDistShellCard a b i (i - 1) + (t - 1) := by
  intro h
  have hadj : ∃ a b : V, G.Adj a b := by
    by_contra hnone
    have hbot : G = ⊥ := eq_bot_iff_forall_not_adj.mpr fun a b hab ↦ hnone ⟨a, b, hab⟩
    rw [hbot, diam_bot] at hdiam
    omega
  obtain ⟨a, b, hab⟩ := hadj
  have hmem : (1 : ℕ) ∈ Set.Icc 1 (G.diam - 1) := ⟨le_rfl, by omega⟩
  have h1 := h hab 1 hmem
  have h2 := h hab.symm 1 hmem
  simp only [Nat.sub_self] at h1 h2
  rw [edgeDistShellCard_swap G a b 1 0, edgeDistShellCard_swap G a b 0 1] at h2
  zify [Nat.le_of_lt ht] at h1 h2 ht
  nlinarith

/-- Boolean adjacency test for `c3c4Compl` (the complement of `C₃ ⊔ C₄` on `Fin 7`). -/
@[expose] def c3c4ComplAdj (u v : Fin 7) : Bool :=
  u != v &&
    !( (u.1 < 3 && v.1 < 3 && (u.1 + 1) % 3 == v.1 % 3) ||
       (u.1 < 3 && v.1 < 3 && (v.1 + 1) % 3 == u.1 % 3) ||
       (3 ≤ u.1 && 3 ≤ v.1 && ((u.1 - 3 + 1) % 4 == v.1 - 3 || (v.1 - 3 + 1) % 4 == u.1 - 3)) )

/-- Symmetry of `c3c4ComplAdj`. -/
theorem c3c4ComplAdj_symm (u v : Fin 7) : c3c4ComplAdj u v = c3c4ComplAdj v u := by
  revert u v; decide

/-- Irreflexivity of `c3c4ComplAdj`. -/
@[simp] theorem c3c4ComplAdj_irrefl (u : Fin 7) : c3c4ComplAdj u u = false := by
  revert u; decide

/-- Seven-vertex simple graph given by the complement of `C₃ ⊔ C₄` (with `C₃` on `{0, 1, 2}` and
`C₄` on `{3, 4, 5, 6}`). -/
@[expose] def c3c4Compl : SimpleGraph (Fin 7) where
  Adj u v := c3c4ComplAdj u v = true
  symm := ⟨fun {u v} h ↦ c3c4ComplAdj_symm u v ▸ h⟩
  loopless := ⟨fun u h ↦ Bool.false_ne_true ((c3c4ComplAdj_irrefl u).symm.trans h)⟩

/-- Definitional expansion of adjacency in `c3c4Compl`. -/
theorem c3c4Compl_adj (u v : Fin 7) : c3c4Compl.Adj u v ↔ c3c4ComplAdj u v = true := by rfl

/-- Adjacency in `c3c4Compl` is decidable. -/
instance instDecidableRelC3c4ComplAdj : DecidableRel c3c4Compl.Adj := fun u v ↦
  inferInstanceAs <| Decidable (c3c4ComplAdj u v = true)

private lemma c3c4Compl_edist_table :
    ∀ u v : Fin 7,
      c3c4Compl.edist u v = if u = v then 0 else if c3c4Compl.Adj u v then 1 else 2 := by
  intro u v
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    by_cases hadj : c3c4Compl.Adj u v
    · simp only [hadj, ↓reduceIte]
      exact edist_eq_one_iff_adj.mpr hadj
    · simp only [hadj, ↓reduceIte]
      have hdec : ∀ x y : Fin 7, x ≠ y → ¬ c3c4ComplAdj x y = true →
          ∃ w : Fin 7, c3c4ComplAdj x w = true ∧ c3c4ComplAdj w y = true := by decide
      obtain ⟨w, hw1, hw2⟩ := hdec u v huv hadj
      exact edist_eq_two_iff.mpr
        ⟨huv, hadj, ⟨w, hw1, (c3c4Compl.adj_comm w v).mp hw2⟩⟩

private lemma c3c4Compl_connected : c3c4Compl.Connected := by
  have hed : c3c4Compl.ediam ≤ 2 := ediam_le_of_edist_le fun u v ↦ by
    rw [c3c4Compl_edist_table]
    split_ifs <;> simp
  exact connected_of_ediam_ne_top (ne_top_of_le_ne_top (by simp) hed)

private lemma c3c4Compl_diam : c3c4Compl.diam = 2 := by
  have hed : c3c4Compl.ediam ≤ 2 := ediam_le_of_edist_le fun u v ↦ by
    rw [c3c4Compl_edist_table]
    split_ifs <;> simp
  refine le_antisymm (ENat.toNat_le_of_le_natCast hed) ?_
  have h01 : ¬ c3c4ComplAdj 0 1 = true := by decide
  have h2 : c3c4Compl.dist 0 1 = 2 := by
    rw [← Nat.cast_inj (R := ℕ∞), (c3c4Compl_connected 0 1).coe_dist_eq_edist,
      c3c4Compl_edist_table]
    simp [c3c4Compl_adj, h01]
  exact h2.symm.trans_le (dist_le_diam (connected_iff_ediam_ne_top.mp c3c4Compl_connected))

private def c3c4EdgeDist (x u v : Fin 7) : ℕ :=
  min (if x == u then 0 else if c3c4ComplAdj x u then 1 else 2)
    (if x == v then 0 else if c3c4ComplAdj x v then 1 else 2)

private lemma c3c4Compl_edgeEDist (x u v : Fin 7) :
    c3c4Compl.edgeEDist x s(u, v) = (c3c4EdgeDist x u v : ℕ∞) := by
  rw [edgeEDist_mk, c3c4Compl_edist_table, c3c4Compl_edist_table]
  simp only [c3c4EdgeDist, c3c4Compl_adj, beq_iff_eq]
  split_ifs <;> norm_num

private lemma c3c4EdgeDist_pos_of_notMem {a u v : Fin 7} (ha : a ∉ s(u, v)) :
    1 ≤ c3c4EdgeDist a u v := by
  have h1 : a ≠ u := fun h ↦ ha (by simp [h])
  have h2 : a ≠ v := fun h ↦ ha (by simp [h])
  simp only [c3c4EdgeDist, beq_iff_eq, h1, h2, ↓reduceIte]
  split_ifs <;> decide

private lemma c3c4Compl_shell_zero_one_aux (a b : Fin 7) (hab : c3c4Compl.Adj a b) :
    c3c4Compl.edgeDistShellCard a b 0 1 = 3 := by
  let S : Finset (Fin 7) := Finset.univ.filter fun u ↦ u ≠ b ∧ c3c4ComplAdj a u = true
  let f : S → c3c4Compl.edgeSet := fun u ↦ ⟨s(a, u.1), (Finset.mem_filter.mp u.2).2.2⟩
  have hfinj : Function.Injective f := fun u₁ u₂ h ↦ by
    have hval := congrArg Subtype.val h
    simp only [f, Sym2.eq_iff] at hval
    rcases hval with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Subtype.ext h2
    · have hadj : c3c4Compl.Adj a u₂.1 := (Finset.mem_filter.mp u₂.2).2.2
      exact absurd h1 (c3c4Compl.ne_of_adj hadj)
  have himg : c3c4Compl.edgeDistShell a b 0 1 = Set.range f := by
    ext ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at hs
      rw [mem_edgeDistShell, c3c4Compl_edgeEDist, c3c4Compl_edgeEDist]
      simp only [Nat.cast_zero, Nat.cast_one, Set.mem_range, Subtype.exists, f, S,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ha0, hb1⟩
        have ha0' : c3c4EdgeDist a u v = 0 := Nat.cast_injective ha0
        have hb1' : c3c4EdgeDist b u v = 1 := Nat.cast_injective hb1
        have ha_mem : a ∈ s(u, v) := by
          by_contra hnot
          have hge := c3c4EdgeDist_pos_of_notMem hnot
          omega
        rcases Sym2.mem_iff.mp ha_mem with hau | hav
        · subst hau
          have hnb : v ≠ b := by
            intro hvb; subst hvb
            have h0 : c3c4EdgeDist v a v = 0 := by
              simp only [c3c4EdgeDist, beq_iff_eq, ↓reduceIte]; split_ifs <;> decide
            omega
          exact ⟨v, ⟨hnb, hs⟩, Subtype.ext rfl⟩
        · subst hav
          have hnb : u ≠ b := by
            intro hub; subst hub
            have h0 : c3c4EdgeDist u u a = 0 := by
              simp only [c3c4EdgeDist, beq_iff_eq, ↓reduceIte]; split_ifs <;> decide
            omega
          exact ⟨u, ⟨hnb, hs.symm⟩, Subtype.ext Sym2.eq_swap⟩
      · rintro ⟨w, ⟨hwb, _⟩, hseq⟩
        have hsval : s(a, w) = s(u, v) := congrArg Subtype.val hseq
        have hba : c3c4Compl.Adj b a := hab.symm
        have ha_eq : c3c4Compl.edgeEDist a s(u, v) = 0 := by
          rw [← hsval]; exact (edgeEDist_eq_zero_iff c3c4Compl).mpr (by simp)
        have hb_eq : c3c4Compl.edgeEDist b s(u, v) = 1 := by
          rw [← hsval, edgeEDist_mk, c3c4Compl_edist_table, c3c4Compl_edist_table]
          have hb_ne_a : b ≠ a := hab.ne.symm
          simp only [hb_ne_a, ↓reduceIte, hba, hwb.symm]
          split_ifs <;> simp
        rw [c3c4Compl_edgeEDist] at ha_eq hb_eq
        exact ⟨ha_eq, hb_eq⟩
  have hS : ∀ x y : Fin 7, c3c4ComplAdj x y = true →
      (Finset.univ.filter fun u ↦ u ≠ y ∧ c3c4ComplAdj x u = true).card = 3 := by decide
  rw [edgeDistShellCard_def, himg, ← Set.image_univ, Set.ncard_image_of_injective _ hfinj,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe, hS a b hab]

private lemma c3c4Compl_shell_two_one_zero :
    c3c4Compl.edgeDistShellCard 0 3 2 1 = 0 := by
  have hdec : ∀ u v : Fin 7, c3c4ComplAdj u v = true →
      c3c4EdgeDist 0 u v = 2 → c3c4EdgeDist 3 u v ≠ 1 := by decide
  have hempty : c3c4Compl.edgeDistShell 0 3 2 1 = ∅ := by
    ext ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at hs
      rw [mem_edgeDistShell, c3c4Compl_edgeEDist, c3c4Compl_edgeEDist]
      simp only [Nat.cast_ofNat, Nat.cast_one, Set.mem_empty_iff_false, iff_false, not_and]
      intro ha hb
      exact hdec u v hs (Nat.cast_injective ha) (Nat.cast_injective hb)
  simp [edgeDistShellCard_def, hempty]

/-- Counterexample to the claim that `Gt-SEDB` at `t = 1` implies `SEDB` (or `EDB`): the
`7`-vertex graph `c3c4Compl` ($\overline{C_3 \sqcup C_4}$) is connected with diameter `2` and
satisfies `IsStronglyGenEdgeDistBalanced _ 1`, yet fails both `IsStronglyEdgeDistBalanced` and
`IsEdgeDistBalanced` (on edge `0 ~ 3` at shell `i = 2`, `edgeDistShellCard 0 3 1 2 ≥ 1` via
edge `s(4, 6)` while `edgeDistShellCard 0 3 2 1 = 0`). -/
theorem c3c4Compl_stronglyGen_one_not_sedb_not_edb :
    c3c4Compl.Connected ∧
      c3c4Compl.diam = 2 ∧
      IsStronglyGenEdgeDistBalanced c3c4Compl 1 ∧
      ¬ c3c4Compl.IsStronglyEdgeDistBalanced ∧
      ¬ c3c4Compl.IsEdgeDistBalanced := by
  have hnot_edb : ¬ c3c4Compl.IsEdgeDistBalanced := by
    intro hedb
    have h03 : c3c4Compl.Adj 0 3 := by decide
    have he46 : c3c4Compl.Adj 4 6 := by decide
    have hsum := closerEdgeCard_eq_sum_edgeDistShell c3c4Compl_connected h03
    have hsum' := closerEdgeCard_eq_sum_edgeDistShell c3c4Compl_connected h03.symm
    rw [c3c4Compl_diam, show Finset.Icc 1 2 = {1, 2} from by decide,
      Finset.sum_pair (by decide)] at hsum hsum'
    simp only [Nat.sub_self, show (2 : ℕ) - 1 = 1 from rfl] at hsum hsum'
    have h1_01 := c3c4Compl_shell_zero_one_aux 0 3 h03
    have h1_10 := c3c4Compl_shell_zero_one_aux 3 0 h03.symm
    have h02' : c3c4Compl.edgeDistShellCard 3 0 1 2 = 0 := by
      have h := c3c4Compl_shell_two_one_zero
      rwa [← edgeDistShellCard_swap c3c4Compl 0 3 2 1] at h
    have hmem2 : ⟨s(4, 6), he46⟩ ∈ c3c4Compl.edgeDistShell 0 3 1 2 := by
      rw [mem_edgeDistShell, c3c4Compl_edgeEDist, c3c4Compl_edgeEDist]
      have h1 : c3c4EdgeDist 0 4 6 = 1 := by decide
      have h2 : c3c4EdgeDist 3 4 6 = 2 := by decide
      rw [h1, h2]; exact ⟨rfl, rfl⟩
    have hpos2 : 1 ≤ c3c4Compl.edgeDistShellCard 0 3 1 2 := by
      rw [edgeDistShellCard_def]
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, hmem2⟩
    have heq := (isEdgeDistBalanced_def c3c4Compl).mp hedb h03
    rw [hsum, hsum', h1_01, h1_10, h02'] at heq
    omega
  refine ⟨c3c4Compl_connected, c3c4Compl_diam,
    (isStronglyGenEdgeDistBalanced_def c3c4Compl 1).mpr fun a b hab ↦ Or.inl fun i hi ↦ ?_,
    fun hsedb ↦ hnot_edb (hsedb.isEdgeDistBalanced c3c4Compl_connected), hnot_edb⟩
  have hi1 : i = 1 := by
    have hi_lo := hi.1
    have hi_hi := hi.2
    rw [c3c4Compl_diam] at hi_hi
    omega
  subst hi1
  simp only [Nat.sub_self, one_mul, add_zero]
  have h01 := c3c4Compl_shell_zero_one_aux a b hab
  have h10 := c3c4Compl_shell_zero_one_aux b a hab.symm
  rw [← edgeDistShellCard_swap c3c4Compl a b 1 0, h01, h10]

end StronglyDefAndCounterexample

/-! ### 3. Complete Bipartite Realizations and Shell-Summation Hierarchy -/

section Example44AndLemma45

variable {V : Type*}

private lemma connected_completeBipartite_of_nontrivial {α β : Type*} [Finite α] [Finite β]
    [Nonempty α] [Nonempty β] (h : Nontrivial α ∨ Nontrivial β) :
    (completeBipartiteGraph α β).Connected :=
  connected_iff_ediam_ne_top.mpr (by rw [ediam_completeBipartiteGraph_eq_two h]; simp)

private lemma edgeEDist_completeBipartiteGraph_le_one {α β : Type*} (x : α ⊕ β)
    (e : (completeBipartiteGraph α β).edgeSet) :
    (completeBipartiteGraph α β).edgeEDist x e.1 ≤ 1 := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet] at hs
    change (completeBipartiteGraph α β).edgeEDist x s(u, v) ≤ 1
    rcases x with i | j <;> rcases u with i' | j' <;> rcases v with i'' | j''
    · simp at hs
    · exact (min_le_right _ _).trans (edist_eq_one_iff_adj.mpr (by simp)).le
    · exact (min_le_left _ _).trans (edist_eq_one_iff_adj.mpr (by simp)).le
    · simp at hs
    · simp at hs
    · exact (min_le_left _ _).trans (edist_eq_one_iff_adj.mpr (by simp)).le
    · exact (min_le_right _ _).trans (edist_eq_one_iff_adj.mpr (by simp)).le
    · simp at hs

private lemma edgeDistShellCard_completeBipartiteGraph_eq_zero {α β : Type*}
    (u v : α ⊕ β) {k : ℕ} (hk : 2 ≤ k) :
    (completeBipartiteGraph α β).edgeDistShellCard u v (k - 1) k = 0 ∧
      (completeBipartiteGraph α β).edgeDistShellCard u v k (k - 1) = 0 := by
  have h1 : (completeBipartiteGraph α β).edgeDistShell u v (k - 1) k = ∅ := by
    ext e
    simp only [mem_edgeDistShell, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hb
    have hle := edgeEDist_completeBipartiteGraph_le_one v e
    rw [hb] at hle
    exact absurd (Nat.cast_le.mp hle) (by omega)
  have h2 : (completeBipartiteGraph α β).edgeDistShell u v k (k - 1) = ∅ := by
    ext e
    simp only [mem_edgeDistShell, Set.mem_empty_iff_false, iff_false, not_and]
    intro ha _
    have hle := edgeEDist_completeBipartiteGraph_le_one u e
    rw [ha] at hle
    exact absurd (Nat.cast_le.mp hle) (by omega)
  simp [edgeDistShellCard_def, h1, h2]

private lemma edgeDistShellCard_completeBipartiteGraph_one {α β : Type*} [Finite α] [Finite β]
    (i : α) (j : β) :
    (completeBipartiteGraph α β).edgeDistShellCard (.inl i) (.inr j) 0 1 = Nat.card β - 1 ∧
      (completeBipartiteGraph α β).edgeDistShellCard (.inl i) (.inr j) 1 0 = Nat.card α - 1 := by
  have : Nonempty α := ⟨i⟩
  have : Nonempty β := ⟨j⟩
  by_cases hnt : Nontrivial α ∨ Nontrivial β
  · have hconn : (completeBipartiteGraph α β).Connected :=
      connected_completeBipartite_of_nontrivial hnt
    have hadj : (completeBipartiteGraph α β).Adj (.inl i) (.inr j) := by simp
    have h1diam : 1 ≤ (completeBipartiteGraph α β).diam := by
      have h1 := dist_eq_one_iff_adj.mpr hadj
      have hle := dist_le_diam (u := (.inl i : α ⊕ β)) (v := .inr j)
        (connected_iff_ediam_ne_top.mp hconn)
      omega
    have hL : (completeBipartiteGraph α β).closerEdgeCard (.inl i) (.inr j) =
        (completeBipartiteGraph α β).edgeDistShellCard (.inl i) (.inr j) 0 1 := by
      rw [closerEdgeCard_eq_sum_edgeDistShell hconn hadj]
      exact Finset.sum_eq_single 1
        (fun k hk hk1 ↦ (edgeDistShellCard_completeBipartiteGraph_eq_zero (.inl i) (.inr j)
          (by have := (Finset.mem_Icc.mp hk).1; omega)).1)
        (fun h1 ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, h1diam⟩) h1)
    have hR : (completeBipartiteGraph α β).closerEdgeCard (.inr j) (.inl i) =
        (completeBipartiteGraph α β).edgeDistShellCard (.inl i) (.inr j) 1 0 := by
      rw [closerEdgeCard_eq_sum_edgeDistShell hconn hadj.symm,
        edgeDistShellCard_swap (completeBipartiteGraph α β) (.inr j) (.inl i) 0 1]
      exact Finset.sum_eq_single 1
        (fun k hk hk1 ↦ by
          rw [edgeDistShellCard_swap]
          exact (edgeDistShellCard_completeBipartiteGraph_eq_zero (.inl i) (.inr j)
            (by have := (Finset.mem_Icc.mp hk).1; omega)).2)
        (fun h1 ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, h1diam⟩) h1)
    rw [← hL, ← hR, closerEdgeCard_completeBipartiteGraph_inl_inr,
      closerEdgeCard_completeBipartiteGraph_inr_inl]
    exact ⟨rfl, rfl⟩
  · rw [not_or, not_nontrivial_iff_subsingleton, not_nontrivial_iff_subsingleton] at hnt
    rcases hnt with ⟨_, _⟩
    have hedge : ∀ e : (completeBipartiteGraph α β).edgeSet, e.1 = s(.inl i, .inr j) := by
      rintro ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v =>
        rw [mem_edgeSet] at hs
        dsimp only
        rcases u with a | b <;> rcases v with a' | b'
        · simp at hs
        · rw [Subsingleton.elim a i, Subsingleton.elim b' j]
        · rw [Subsingleton.elim b j, Subsingleton.elim a' i, Sym2.eq_swap]
        · simp at hs
    have h01 : (completeBipartiteGraph α β).edgeDistShell (.inl i) (.inr j) 0 1 = ∅ := by
      ext e; simp [hedge e]
    have h10 : (completeBipartiteGraph α β).edgeDistShell (.inl i) (.inr j) 1 0 = ∅ := by
      ext e; simp [hedge e]
    rw [Nat.card_unique, Nat.card_unique, Nat.sub_self, edgeDistShellCard_def,
      edgeDistShellCard_def, h01, h10, Set.ncard_empty]
    exact ⟨rfl, rfl⟩

private lemma diam_completeBipartiteGraph_le_two {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (completeBipartiteGraph (Fin n) (Fin m)).diam ≤ 2 := by
  exact ENat.toNat_le_of_le_natCast (ediam_le_of_edist_le fun x y ↦ by
    rcases x with a | b <;> rcases y with a' | b'
    · exact edist_le (Walk.cons
          (by simp : (completeBipartiteGraph (Fin n) (Fin m)).Adj (.inl a) (.inr ⟨0, hm⟩))
        (Walk.cons
          (by simp : (completeBipartiteGraph (Fin n) (Fin m)).Adj (.inr ⟨0, hm⟩) (.inl a'))
          .nil))
    · exact (edist_eq_one_iff_adj.mpr (by simp)).le.trans one_le_two
    · exact (edist_eq_one_iff_adj.mpr (by simp)).le.trans one_le_two
    · exact edist_le (Walk.cons
          (by simp : (completeBipartiteGraph (Fin n) (Fin m)).Adj (.inr b) (.inl ⟨0, hn⟩))
        (Walk.cons
          (by simp : (completeBipartiteGraph (Fin n) (Fin m)).Adj (.inl ⟨0, hn⟩) (.inr b'))
          .nil)))

private lemma not_isGenEdgeDistBalanced_completeBipartiteGraph_mul {n t : ℕ}
    (hn : 1 ≤ n) (ht : 1 < t) :
    ¬ IsGenEdgeDistBalanced (completeBipartiteGraph (Fin n) (Fin (t * n))) t := by
  intro h
  have htn : 1 ≤ t * n := Nat.mul_pos (by omega) hn
  let i₀ : Fin n := ⟨0, hn⟩
  let j₀ : Fin (t * n) := ⟨0, htn⟩
  have hadj : (completeBipartiteGraph (Fin n) (Fin (t * n))).Adj (.inl i₀) (.inr j₀) := by simp
  rcases (isGenEdgeDistBalanced_def _ t).mp h hadj with hL | hR
  · rw [closerEdgeCard_completeBipartiteGraph_inl_inr,
      closerEdgeCard_completeBipartiteGraph_inr_inl, Nat.card_fin, Nat.card_fin] at hL
    zify [hn, htn] at hL ht
    nlinarith
  · rw [closerEdgeCard_completeBipartiteGraph_inl_inr,
      closerEdgeCard_completeBipartiteGraph_inr_inl, Nat.card_fin, Nat.card_fin] at hR
    zify [hn, htn] at hR ht
    nlinarith

/-- Under the orientation-symmetric `+(t - 1)` shell definition
(`IsStronglyGenEdgeDistBalanced _ t`), `K_{n, tn}` satisfies `IsStronglyGenEdgeDistBalanced _ t`
for all `n, t : ℕ`. -/
theorem isStronglyGenEdgeDistBalanced_completeBipartiteGraph_mul (n t : ℕ) :
    IsStronglyGenEdgeDistBalanced (completeBipartiteGraph (Fin n) (Fin (t * n))) t := by
  rw [isStronglyGenEdgeDistBalanced_def]
  intro u v huv
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases u with i | j
    · exact Fin.elim0 i
    · rcases v with i' | j'
      · exact Fin.elim0 i'
      · simp at huv
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · rcases u with i | j <;> rcases v with i' | j'
      · simp at huv
      · exact Fin.elim0 (Fin.cast (zero_mul n) j')
      · exact Fin.elim0 (Fin.cast (zero_mul n) j)
      · simp at huv
    · rcases u with i | j <;> rcases v with i' | j'
      · simp at huv
      · refine Or.inl fun k hk ↦ ?_
        rcases eq_or_lt_of_le hk.1 with rfl | hk2
        · obtain ⟨hL, hR⟩ := edgeDistShellCard_completeBipartiteGraph_one i j'
          simp only [Nat.sub_self]
          rw [hL, hR, Nat.card_fin, Nat.card_fin]
          zify [hn, ht, Nat.mul_pos ht hn]
          ring
        · exfalso
          have hd2 := diam_completeBipartiteGraph_le_two hn (Nat.mul_pos ht hn)
          have hkmem := hk.2
          omega
      · refine Or.inr fun k hk ↦ ?_
        rcases eq_or_lt_of_le hk.1 with rfl | hk2
        · obtain ⟨hL, hR⟩ := edgeDistShellCard_completeBipartiteGraph_one i' j
          simp only [Nat.sub_self]
          rw [edgeDistShellCard_swap (completeBipartiteGraph _ _) (.inl i') (.inr j) 0 1,
            edgeDistShellCard_swap (completeBipartiteGraph _ _) (.inl i') (.inr j) 1 0,
            hL, hR, Nat.card_fin, Nat.card_fin]
          zify [hn, ht, Nat.mul_pos ht hn]
          ring
        · exfalso
          have hd2 := diam_completeBipartiteGraph_le_two hn (Nat.mul_pos ht hn)
          have hkmem := hk.2
          omega
      · simp at huv

/-- For all `n, t : ℕ`, `K_{n, t(n-1)+1}` satisfies the unshifted full-range shell ratio condition
`IsStronglyRatioEdgeDistBalanced _ t`. -/
theorem isStronglyRatioEdgeDistBalanced_completeBipartiteGraph_repaired (n t : ℕ) :
    IsStronglyRatioEdgeDistBalanced
      (completeBipartiteGraph (Fin n) (Fin (t * (n - 1) + 1))) t := by
  rw [isStronglyRatioEdgeDistBalanced_def]
  intro u v huv
  rcases u with i | j <;> rcases v with i' | j'
  · simp at huv
  · refine Or.inl fun k hk ↦ ?_
    rcases eq_or_lt_of_le hk.1 with rfl | hk2
    · obtain ⟨hL, hR⟩ := edgeDistShellCard_completeBipartiteGraph_one i j'
      simp only [Nat.sub_self]
      rw [hL, hR, Nat.card_fin, Nat.card_fin, Nat.add_sub_cancel]
    · obtain ⟨hL, hR⟩ :=
        edgeDistShellCard_completeBipartiteGraph_eq_zero (.inl i) (.inr j') hk2
      rw [hL, hR, mul_zero]
  · refine Or.inr fun k hk ↦ ?_
    rcases eq_or_lt_of_le hk.1 with rfl | hk2
    · obtain ⟨hL, hR⟩ := edgeDistShellCard_completeBipartiteGraph_one i' j
      simp only [Nat.sub_self]
      rw [edgeDistShellCard_swap (completeBipartiteGraph _ _) (.inl i') (.inr j) 0 1,
        edgeDistShellCard_swap (completeBipartiteGraph _ _) (.inl i') (.inr j) 1 0,
        hL, hR, Nat.card_fin, Nat.card_fin, Nat.add_sub_cancel]
    · obtain ⟨hL, hR⟩ :=
        edgeDistShellCard_completeBipartiteGraph_eq_zero (.inr j) (.inl i') hk2
      rw [hL, hR, mul_zero]
  · simp at huv

/-- For every `1 ≤ n` and `1 < t`, `K_{n, tn}` is connected, bipartite, has diameter `2`, and
satisfies `IsStronglyGenEdgeDistBalanced _ t`, yet is not `IsGenEdgeDistBalanced _ t`. -/
theorem exists_diam_two_isStronglyGenEdgeDistBalanced_not_isGenEdgeDistBalanced
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 < t) :
    (completeBipartiteGraph (Fin n) (Fin (t * n))).Connected ∧
      (completeBipartiteGraph (Fin n) (Fin (t * n))).IsBipartite ∧
      (completeBipartiteGraph (Fin n) (Fin (t * n))).diam = 2 ∧
      IsStronglyGenEdgeDistBalanced (completeBipartiteGraph (Fin n) (Fin (t * n))) t ∧
      ¬ IsGenEdgeDistBalanced (completeBipartiteGraph (Fin n) (Fin (t * n))) t := by
  have htn : 1 ≤ t * n := Nat.mul_pos (by omega) hn
  have htn2 : 2 ≤ t * n := by nlinarith
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin (t * n)) := ⟨⟨0, htn⟩⟩
  have : Nontrivial (Fin (t * n)) := Fin.nontrivial_iff_two_le.mpr htn2
  exact ⟨connected_completeBipartite_of_nontrivial (Or.inr inferInstance),
    IsBipartite.completeBipartiteGraph _ _,
    diam_completeBipartiteGraph_eq_two (Or.inr inferInstance),
    isStronglyGenEdgeDistBalanced_completeBipartiteGraph_mul n t,
    not_isGenEdgeDistBalanced_completeBipartiteGraph_mul hn ht⟩

/-- Concrete diameter-`2` counterexample at `t = 2`: `K_{2, 4}` has diameter `2` and satisfies
`IsStronglyGenEdgeDistBalanced _ 2`, yet is not `IsGenEdgeDistBalanced _ 2`. -/
theorem k24_diam_two_isStronglyGenEdgeDistBalanced_not_isGenEdgeDistBalanced :
    (completeBipartiteGraph (Fin 2) (Fin 4)).Connected ∧
      (completeBipartiteGraph (Fin 2) (Fin 4)).diam = 2 ∧
      IsStronglyGenEdgeDistBalanced (completeBipartiteGraph (Fin 2) (Fin 4)) 2 ∧
      ¬ IsGenEdgeDistBalanced (completeBipartiteGraph (Fin 2) (Fin 4)) 2 := by
  have h := exists_diam_two_isStronglyGenEdgeDistBalanced_not_isGenEdgeDistBalanced
    (n := 2) (t := 2) (by decide) (by decide)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Converse separation at diameter `2`: `K_{2, 3}` has diameter `2`, is `IsGenEdgeDistBalanced _ 2`
and `IsStronglyRatioEdgeDistBalanced _ 2`, yet fails `IsStronglyGenEdgeDistBalanced _ 2`. -/
theorem k23_diam_two_isGenEdgeDistBalanced_not_isStronglyGenEdgeDistBalanced :
    (completeBipartiteGraph (Fin 2) (Fin 3)).Connected ∧
      (completeBipartiteGraph (Fin 2) (Fin 3)).diam = 2 ∧
      IsGenEdgeDistBalanced (completeBipartiteGraph (Fin 2) (Fin 3)) 2 ∧
      IsStronglyRatioEdgeDistBalanced (completeBipartiteGraph (Fin 2) (Fin 3)) 2 ∧
      ¬ IsStronglyGenEdgeDistBalanced (completeBipartiteGraph (Fin 2) (Fin 3)) 2 :=
  ⟨connected_completeBipartite_of_nontrivial (Or.inl inferInstance),
    diam_completeBipartiteGraph_eq_two (Or.inl inferInstance),
    isGenEdgeDistBalanced_completeBipartite_fin_two_three,
    isStronglyRatioEdgeDistBalanced_completeBipartiteGraph_repaired 2 2,
    not_isStronglyGenEdgeDistBalanced_completeBipartite_fin_two_three_two⟩

/-- On any finite connected graph of arbitrary diameter and every `t : ℕ`,
`IsStronglyRatioEdgeDistBalanced _ t` implies `IsGenEdgeDistBalanced _ t` by summing the shell
ratio identities across `1 ≤ i ≤ G.diam`. -/
theorem isGenEdgeDistBalanced_of_isStronglyRatioEdgeDistBalanced [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {t : ℕ} (h : IsStronglyRatioEdgeDistBalanced G t) :
    IsGenEdgeDistBalanced G t := by
  rw [isGenEdgeDistBalanced_def]
  intro a b hadj
  rw [closerEdgeCard_eq_sum_edgeDistShell hconn hadj,
    closerEdgeCard_eq_sum_edgeDistShell hconn hadj.symm]
  rcases (isStronglyRatioEdgeDistBalanced_def G t).mp h hadj with hL | hR
  · left
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [edgeDistShellCard_swap G a b i (i - 1)]
    exact hL i (Finset.mem_Icc.mp hi)
  · right
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [edgeDistShellCard_swap G a b i (i - 1)]
    exact hR i (Finset.mem_Icc.mp hi)

/-- Specialization at `t = 1`: every finite connected `SEDB` graph is `EDB`. -/
theorem isEdgeDistBalanced_of_isStronglyEdgeDistBalanced [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (h : G.IsStronglyEdgeDistBalanced) :
    G.IsEdgeDistBalanced :=
  (isGenEdgeDistBalanced_one_iff G).mp
    (isGenEdgeDistBalanced_of_isStronglyRatioEdgeDistBalanced hconn
      (isStronglyRatioEdgeDistBalanced_one_of_isStronglyEdgeDistBalanced h))

end Example44AndLemma45

end Papers.arxiv_2312_14863
