module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Keusch, "A solution to the 1-2-3
   conjecture", arXiv:2303.02611, https://arxiv.org/abs/2303.02611, DOI:
   https://doi.org/10.1016/j.jctb.2024.01.002. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdgeWeightColoring
public import PaperLib.Combinatorics.SimpleGraph.TreeParityJoin

/-!
# Bipartite Degree-Target $3$-Edge-Weightings (Lemma 5)

Formalization of Lemma 5 of Ralph Keusch, *A Solution to the 1-2-3
Conjecture* (`arXiv:2303.02611`, `123ConjectureRevisedVersion.tex`,
lines 201–235), proved under standard Lean axioms.

Given a finite connected bipartite graph $G = (V, E)$ with parts $B$ and $R$, a degree-target
function $\alpha : V \to \mathbb{N}$ satisfying
$\alpha(v) \in \{2\deg(v) - 1, 2\deg(v), 2\deg(v) + 1\}$ for all $v \in B$, and a subset
$R' \subseteq R$ such that $|R'| + \sum_{v \in B} \alpha(v)$ is even, we construct a
$3$-edge-weighting $\omega : E \to \{1, 2, 3\}$ achieving:
- even weighted degree on $R \setminus R'$,
- odd weighted degree on $R'$, and
- exact weighted degree $s_\omega(v) = \alpha(v)$ on $B$,
together with the endpoint-avoidance and internal-sum constraints along any fixed simple path
$p = (v_1, \dots, v_k)$ ($k \ge 3$) starting and ending in $B$.

## Main declarations

- `Papers.arxiv_2303_02611.exists_bipartite_target_edgeWeighting`: base form of
   (parts (i)–(iii)).
- `Papers.arxiv_2303_02611.exists_bipartite_target_edgeWeighting_with_path`: full path-constrained
  form of  (parts (i)–(vi)).
- `Papers.arxiv_2303_02611.exists_bipartite_target_edgeWeighting_witness_pathGraph_three`:
  concrete non-degenerate witness on `pathGraph 3` with $B = \{0, 2\}$ and $R = \{1\}$.

## Source correspondence

-  (`123ConjectureRevisedVersion.tex:201-235`):
  `exists_bipartite_target_edgeWeighting`, `exists_bipartite_target_edgeWeighting_with_path`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_02611

open SimpleGraph

section BipartiteTargetWeighting

variable {V : Type*}

private noncomputable def incFin (G : SimpleGraph V) [Finite V] (v : V) : Finset G.edgeSet := by
  classical
  exact (Set.toFinite {e : G.edgeSet | e.1 ∈ G.incidenceSet v}).toFinset

private lemma inducedWeight_eq_sum_incFin [Finite V] {G : SimpleGraph V}
    (ω : G.EdgeLabeling ℕ) (v : V) :
    G.inducedWeight ω v = ∑ e ∈ incFin G v, ω e := by
  classical
  rw [inducedWeight_def]
  congr 1

private lemma card_incFin_eq_ncard_neighborSet [Finite V] (G : SimpleGraph V) (v : V) :
    (incFin G v).card = (G.neighborSet v).ncard := by
  classical
  have : Fintype (G.neighborSet v) := Fintype.ofFinite _
  have h1 := inducedWeight_eq_sum_incFin (G := G) (fun _ ↦ (1 : ℕ)) v
  have h2 := G.inducedWeight_eq_sum_neighborFinset (fun _ ↦ (1 : ℕ)) v
  simp only [Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_one] at h1 h2
  rw [← h1, h2, ← Set.ncard_coe_finset (G.neighborFinset v), G.coe_neighborFinset]

private noncomputable def eoFin (G : SimpleGraph V) [Finite V] (E₀ : Set (Sym2 V)) (v : V) :
    Finset G.edgeSet := by
  classical
  exact (incFin G v).filter fun e ↦ e.1 ∈ E₀

private lemma eoFin_subset_incFin [Finite V] (G : SimpleGraph V) (E₀ : Set (Sym2 V)) (v : V) :
    eoFin G E₀ v ⊆ incFin G v := by
  classical
  exact Finset.filter_subset _ _

private lemma mem_eoFin_iff [Finite V] {G : SimpleGraph V} {E₀ : Set (Sym2 V)} {v : V}
    {e : G.edgeSet} : e ∈ eoFin G E₀ v ↔ e.1 ∈ G.incidenceSet v ∧ e.1 ∈ E₀ := by
  classical
  simp [eoFin, incFin]

private lemma card_eoFin_eq_ncard [Finite V] {G : SimpleGraph V} {E₀ : Set (Sym2 V)}
    (hE₀ : E₀ ⊆ G.edgeSet) (v : V) :
    (eoFin G E₀ v).card = {e ∈ E₀ | v ∈ e}.ncard := by
  classical
  let sE : Finset (Sym2 V) := (Set.toFinite {e ∈ E₀ | v ∈ e}).toFinset
  have hnc : {e ∈ E₀ | v ∈ e}.ncard = sE.card := by
    rw [← Set.ncard_coe_finset sE, Set.Finite.coe_toFinset]
  rw [hnc]
  refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_)
  · rw [mem_eoFin_iff] at he
    exact (Set.Finite.mem_toFinset _).mpr ⟨he.2, he.1.2⟩
  · rw [Set.Finite.mem_toFinset] at he
    exact ⟨⟨e, hE₀ he.1⟩, mem_eoFin_iff.mpr ⟨⟨hE₀ he.1, he.2⟩, he.1⟩, rfl⟩

private lemma bipartite_existsUnique_endpoint {G : SimpleGraph V} {B R : Set V}
    (hBR : G.IsBipartiteWith B R) (e : G.edgeSet) : ∃! v : V, v ∈ B ∧ v ∈ e.1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    rcases hBR.mem_of_adj (G.mem_edgeSet.mp he) with ⟨hxB, hyR⟩ | ⟨hxR, hyB⟩
    · refine ⟨x, ⟨hxB, Sym2.mem_mk_left x y⟩, fun v ⟨hvB, hv⟩ ↦ ?_⟩
      exact (Sym2.mem_iff.mp hv).resolve_right fun h ↦
        Set.disjoint_left.mp hBR.disjoint (h ▸ hvB) hyR
    · refine ⟨y, ⟨hyB, Sym2.mem_mk_right x y⟩, fun v ⟨hvB, hv⟩ ↦ ?_⟩
      exact (Sym2.mem_iff.mp hv).resolve_left fun h ↦
        Set.disjoint_left.mp hBR.disjoint (h ▸ hvB) hxR

private lemma finset_sum_weight_of_subset {β : Type*} [DecidableEq β]
    {I S A : Finset β} (hSI : S ⊆ I) (hAS : A ⊆ S) :
    ∑ e ∈ I, (if e ∈ S then if e ∈ A then (1 : ℕ) else 3 else 2) =
      2 * (I.card - S.card) + A.card + 3 * (S.card - A.card) := by
  have hdisj : Disjoint (I \ S) (A ∪ (S \ A)) := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have hxS : x ∉ S := (Finset.mem_sdiff.mp hx1).2
    rcases Finset.mem_union.mp hx2 with hxA | hxSA
    · exact hxS (hAS hxA)
    · exact hxS (Finset.mem_sdiff.mp hxSA).1
  have hdisjA : Disjoint A (S \ A) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 h1
  have hI_eq : I = (I \ S) ∪ (A ∪ (S \ A)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun hxI ↦ by by_cases hxS : x ∈ S <;> by_cases hxA : x ∈ A <;> tauto,
      by rintro (⟨hxI, _⟩ | hxA | ⟨hxS, _⟩); exacts [hxI, hSI (hAS hxA), hSI hxS]⟩
  have hsub_card : (I \ S).card = I.card - S.card := by
    have := Finset.card_sdiff_add_card_eq_card hSI; omega
  have hSA_card : (S \ A).card = S.card - A.card := by
    have := Finset.card_sdiff_add_card_eq_card hAS; omega
  have h1 : ∑ e ∈ I \ S, (if e ∈ S then if e ∈ A then (1 : ℕ) else 3 else 2) =
      2 * (I.card - S.card) := by
    have hc : ∑ e ∈ I \ S, (if e ∈ S then if e ∈ A then (1 : ℕ) else 3 else 2) =
        ∑ _e ∈ I \ S, 2 := Finset.sum_congr rfl fun e he ↦ by simp [(Finset.mem_sdiff.mp he).2]
    rw [hc, Finset.sum_const, smul_eq_mul, hsub_card, mul_comm]
  have h2 : ∑ e ∈ A, (if e ∈ S then if e ∈ A then (1 : ℕ) else 3 else 2) = A.card := by
    have hc : ∑ e ∈ A, (if e ∈ S then if e ∈ A then (1 : ℕ) else 3 else 2) = ∑ _e ∈ A, 1 :=
      Finset.sum_congr rfl fun e he ↦ by simp [hAS he, he]
    simp [hc]
  have h3 : ∑ e ∈ S \ A, (if e ∈ S then if e ∈ A then (1 : ℕ) else 3 else 2) =
      3 * (S.card - A.card) := by
    have hc : ∑ e ∈ S \ A, (if e ∈ S then if e ∈ A then (1 : ℕ) else 3 else 2) =
        ∑ _e ∈ S \ A, 3 := Finset.sum_congr rfl fun e he ↦ by
      have he' := Finset.mem_sdiff.mp he; simp [he'.1, he'.2]
    rw [hc, Finset.sum_const, smul_eq_mul, hSA_card, mul_comm]
  conv_lhs => rw [hI_eq, Finset.sum_union hdisj, Finset.sum_union hdisjA]
  rw [h1, h2, h3]
  have h2le : 2 * S.card ≤ 2 * I.card := Nat.mul_le_mul_left 2 (Finset.card_le_card hSI)
  have h3a : A.card ≤ S.card := Finset.card_le_card hAS
  omega

private lemma target_one_count_spec {d m αv : ℕ} (hmd : m ≤ d)
    (hα : (αv : ℤ) ∈ ({2 * (d : ℤ) - 1, 2 * (d : ℤ), 2 * (d : ℤ) + 1} : Set ℤ))
    (hodd : Odd m ↔ αv ≠ 2 * d) :
    ∃ a : ℕ, a ≤ m ∧ 2 * (d - m) + a + 3 * (m - a) = αv ∧
      (αv = 2 * d + 1 → a < m) ∧ (αv ≠ 2 * d + 1 → 1 ≤ m → 1 ≤ a) ∧
      (2 ≤ m → 1 ≤ a ∧ a < m) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hα
  rcases hα with h | h | h
  · obtain ⟨k, rfl⟩ := hodd.mpr (by omega)
    refine ⟨k + 1, by omega, by omega, fun _ ↦ by omega, fun _ _ ↦ by omega,
      fun _ ↦ ⟨by omega, by omega⟩⟩
  · obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp (mt hodd.mp (by omega))
    refine ⟨k, by omega, by omega, fun _ ↦ by omega, fun _ _ ↦ by omega,
      fun _ ↦ ⟨by omega, by omega⟩⟩
  · obtain ⟨k, rfl⟩ := hodd.mpr (by omega)
    refine ⟨k, by omega, by omega, fun _ ↦ by omega, fun _ _ ↦ by omega,
      fun _ ↦ ⟨by omega, by omega⟩⟩

private lemma subset_avoid_or_include_edge {β : Type*}
    {S : Finset β} {d αv a : ℕ} (ha_le : a ≤ S.card)
    (ha_top : αv = 2 * d + 1 → a < S.card)
    (ha_bot : αv ≠ 2 * d + 1 → 1 ≤ S.card → 1 ≤ a) (e : β) :
    ∃ A : Finset β, A ⊆ S ∧ A.card = a ∧
      (e ∈ S → if αv = 2 * d + 1 then e ∉ A else e ∈ A) := by
  classical
  by_cases heS : e ∈ S
  · have hm1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨e, heS⟩
    by_cases htop : αv = 2 * d + 1
    · have halt : a ≤ (S.erase e).card := by
        have := ha_top htop; rw [Finset.card_erase_of_mem heS]; omega
      obtain ⟨A, hASe, hAc⟩ := Finset.exists_subset_card_eq halt
      refine ⟨A, hASe.trans (Finset.erase_subset _ _), hAc, fun _ ↦ ?_⟩
      simp only [htop, ite_true]
      exact fun h ↦ (Finset.mem_erase.mp (hASe h)).1 rfl
    · have ha1 : 1 ≤ a := ha_bot htop hm1
      have halt : a - 1 ≤ (S.erase e).card := by rw [Finset.card_erase_of_mem heS]; omega
      obtain ⟨A', hA'Se, hA'c⟩ := Finset.exists_subset_card_eq halt
      have heA' : e ∉ A' := fun h ↦ (Finset.mem_erase.mp (hA'Se h)).1 rfl
      exact ⟨insert e A',
        Finset.insert_subset_iff.mpr ⟨heS, hA'Se.trans (Finset.erase_subset _ _)⟩,
        by rw [Finset.card_insert_of_notMem heA', hA'c]; omega, fun _ ↦ by simp [htop]⟩
  · obtain ⟨A, hAS, hAc⟩ := Finset.exists_subset_card_eq ha_le
    exact ⟨A, hAS, hAc, fun h ↦ False.elim (heS h)⟩

private lemma exists_bipartite_target_parity_join [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {B R : Set V} (hBR : G.IsBipartiteWith B R) {α : V → ℕ}
    (hα : ∀ v ∈ B, (α v : ℤ) ∈
      ({2 * ((G.neighborSet v).ncard : ℤ) - 1,
        2 * ((G.neighborSet v).ncard : ℤ),
        2 * ((G.neighborSet v).ncard : ℤ) + 1} : Set ℤ))
    {R' : Set V} (hR' : R' ⊆ R)
    (heven : Even (R'.ncard + ∑ v ∈ (Set.toFinite B).toFinset, α v)) :
    ∃ E₀ : Set (Sym2 V), E₀ ⊆ G.edgeSet ∧
      (∀ v ∈ R \ R', Even (eoFin G E₀ v).card) ∧
      (∀ v ∈ R', Odd (eoFin G E₀ v).card) ∧
      (∀ v ∈ B, (eoFin G E₀ v).card ≤ (incFin G v).card ∧
        (Odd (eoFin G E₀ v).card ↔ α v ≠ 2 * (G.neighborSet v).ncard)) := by
  classical
  let Bfin : Finset V := (Set.toFinite B).toFinset
  let V₀ : Set V := R' ∪ {v ∈ B | α v ≠ 2 * (G.neighborSet v).ncard}
  have hV₀_even : Even V₀.ncard := by
    let Bodd : Finset V := Bfin.filter fun v ↦ α v ≠ 2 * (G.neighborSet v).ncard
    let R'fin : Finset V := (Set.toFinite R').toFinset
    have hdisj : Disjoint R'fin Bodd := Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      rw [Set.Finite.mem_toFinset] at hv1
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hv2
      exact Set.disjoint_left.mp hBR.disjoint hv2.1 (hR' hv1)
    have hV₀_eq : V₀.ncard = R'fin.card + Bodd.card := by
      have hset : V₀ = (R'fin ∪ Bodd : Finset V) := by ext v; simp [V₀, R'fin, Bodd, Bfin]
      rw [hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj]
    have hR'nc : R'.ncard = R'fin.card := by
      rw [← Set.ncard_coe_finset R'fin, Set.Finite.coe_toFinset]
    have hBodd_z2 : (Bodd.card : ZMod 2) = (∑ v ∈ Bfin, α v : ℕ) := by
      rw [Finset.card_filter, Nat.cast_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [Set.Finite.mem_toFinset] at hv
      have hαv := hα v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hαv
      by_cases hne : α v = 2 * (G.neighborSet v).ncard
      · simp [hne, (by decide : (2 : ZMod 2) = 0)]
      · have hodd_α : Odd (α v) := by
          rcases hαv with h | h | h
          · exact ⟨(G.neighborSet v).ncard - 1, by omega⟩
          · exact False.elim (hne (by omega))
          · exact ⟨(G.neighborSet v).ncard, by omega⟩
        simp [hne, (ZMod.natCast_eq_one_iff_odd.mpr hodd_α).symm]
    rw [← ZMod.natCast_eq_zero_iff_even, hV₀_eq, Nat.cast_add, hBodd_z2, ← hR'nc, ← Nat.cast_add]
    exact ZMod.natCast_eq_zero_iff_even.mpr heven
  obtain ⟨E₀, hE₀_sub, hE₀_odd⟩ := hG.exists_parity_edgeSet hV₀_even
  refine ⟨E₀, hE₀_sub, ?_, ?_, ?_⟩
  · intro v ⟨hvR, hvR'⟩
    rw [card_eoFin_eq_ncard hE₀_sub v]
    have hvV₀ : v ∉ V₀ := by
      rintro (h1 | ⟨h2, _⟩)
      · exact hvR' h1
      · exact Set.disjoint_left.mp hBR.disjoint h2 hvR
    exact Nat.not_odd_iff_even.mp (mt (hE₀_odd v).mp hvV₀)
  · intro v hvR'
    rw [card_eoFin_eq_ncard hE₀_sub v, hE₀_odd v]
    exact Or.inl hvR'
  · intro v hv
    refine ⟨Finset.card_le_card (eoFin_subset_incFin G E₀ v), ?_⟩
    rw [card_eoFin_eq_ncard hE₀_sub v, hE₀_odd v]
    refine ⟨?_, fun hne ↦ Or.inr ⟨hv, hne⟩⟩
    rintro (hvR' | ⟨_, hne⟩)
    · exact False.elim (Set.disjoint_left.mp hBR.disjoint hv (hR' hvR'))
    · exact hne

private noncomputable def bVertOf {G : SimpleGraph V} {B R : Set V}
    (hBR : G.IsBipartiteWith B R) (e : G.edgeSet) : V :=
    Classical.choose (bipartite_existsUnique_endpoint hBR e)

private lemma bVertOf_eq {G : SimpleGraph V} {B R : Set V}
    (hBR : G.IsBipartiteWith B R) {v : V} (hvB : v ∈ B) {e : G.edgeSet} (hve : v ∈ e.1) :
    bVertOf hBR e = v :=
  ((Classical.choose_spec (bipartite_existsUnique_endpoint hBR e)).2 v ⟨hvB, hve⟩).symm

private noncomputable def weightingOfSubsets {G : SimpleGraph V}
    {B R : Set V} (hBR : G.IsBipartiteWith B R) (E₀ : Set (Sym2 V))
    (A_of : V → Finset G.edgeSet) : G.EdgeLabeling ℕ := fun e ↦
  let _ := Classical.propDecidable
  if e.1 ∈ E₀ then (if e ∈ A_of (bVertOf hBR e) then 1 else 3) else 2

private lemma weightingOfSubsets_eval {G : SimpleGraph V}
    {B R : Set V} (hBR : G.IsBipartiteWith B R) (E₀ : Set (Sym2 V))
    (A_of : V → Finset G.edgeSet)
    {v : V} (hvB : v ∈ B) {e : G.edgeSet} (hve : v ∈ e.1) :
    weightingOfSubsets hBR E₀ A_of e =
      let _ := Classical.propDecidable
      if e.1 ∈ E₀ then (if e ∈ A_of v then 1 else 3) else 2 := by
  dsimp only [weightingOfSubsets]
  rw [bVertOf_eq hBR hvB hve]

private lemma weightingOfSubsets_spec [Finite V] {G : SimpleGraph V}
    {B R : Set V} (hBR : G.IsBipartiteWith B R) {α : V → ℕ} {R' : Set V} {E₀ : Set (Sym2 V)}
    (hR_even : ∀ v ∈ R \ R', Even (eoFin G E₀ v).card)
    (hR_odd : ∀ v ∈ R', Odd (eoFin G E₀ v).card)
    (A_of : V → Finset G.edgeSet)
    (hA_sub : ∀ v ∈ B, A_of v ⊆ eoFin G E₀ v)
    (hA_sum : ∀ v ∈ B,
      2 * ((incFin G v).card - (eoFin G E₀ v).card) + (A_of v).card +
        3 * ((eoFin G E₀ v).card - (A_of v).card) = α v) :
    let ω := weightingOfSubsets hBR E₀ A_of
    ω.IsKWeighting 3 ∧
    (∀ v ∈ R \ R', Even (G.inducedWeight ω v)) ∧
    (∀ v ∈ R', Odd (G.inducedWeight ω v)) ∧
    (∀ v ∈ B, G.inducedWeight ω v = α v) := by
  classical
  let ω := weightingOfSubsets hBR E₀ A_of
  have hmod_eq : ∀ v : V,
      ((G.inducedWeight ω v : ℕ) : ZMod 2) = ((eoFin G E₀ v).card : ZMod 2) := by
    intro v
    have hind : (G.inducedWeight ω v : ℕ) = ∑ e ∈ incFin G v, ω e :=
      inducedWeight_eq_sum_incFin ω v
    rw [hind, eoFin, Finset.card_filter]
    have hsum_mod : ∀ s : Finset G.edgeSet,
        ((∑ e ∈ s, ω e : ℕ) : ZMod 2) =
          ((∑ e ∈ s, (if e.1 ∈ E₀ then (1 : ℕ) else 0) : ℕ) : ZMod 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have h0 : ∑ e ∈ (∅ : Finset G.edgeSet), ω e = 0 := Finset.sum_empty
        rw [h0, Finset.sum_empty]
      | insert a s ha ih =>
        have h1 : ∑ e ∈ insert a s, ω e = ω a + ∑ e ∈ s, ω e := Finset.sum_insert ha
        have h2 : ∑ e ∈ insert a s, (if e.1 ∈ E₀ then (1 : ℕ) else 0) =
            (if a.1 ∈ E₀ then (1 : ℕ) else 0) +
              ∑ e ∈ s, (if e.1 ∈ E₀ then (1 : ℕ) else 0) := Finset.sum_insert ha
        rw [h1, h2, Nat.cast_add, Nat.cast_add, ih]
        congr 1; dsimp only [ω, weightingOfSubsets]; split_ifs <;> decide
    exact hsum_mod (incFin G v)
  refine ⟨EdgeLabeling.isKWeighting_iff.mpr fun e ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_,
    fun v hvB ↦ ?_⟩
  · dsimp only [ω, weightingOfSubsets]; split_ifs <;> omega
  · rw [← ZMod.natCast_eq_zero_iff_even, hmod_eq v, ZMod.natCast_eq_zero_iff_even]
    exact hR_even v hv
  · rw [← ZMod.natCast_eq_one_iff_odd, hmod_eq v, ZMod.natCast_eq_one_iff_odd]
    exact hR_odd v hv
  · rw [inducedWeight_eq_sum_incFin]
    have hsum : ∑ e ∈ incFin G v, ω e =
        ∑ e ∈ incFin G v,
          if e ∈ eoFin G E₀ v then (if e ∈ A_of v then (1 : ℕ) else 3) else 2 := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he_inc : e.1 ∈ G.incidenceSet v := by
        simpa only [incFin, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using he
      have hev := weightingOfSubsets_eval hBR E₀ A_of hvB he_inc.2
      change ω e = _
      dsimp only [ω]
      rw [hev]
      by_cases heE : e.1 ∈ E₀ <;> simp [mem_eoFin_iff, he_inc, heE]
    rw [hsum, finset_sum_weight_of_subset (eoFin_subset_incFin G E₀ v) (hA_sub v hvB)]
    exact hA_sum v hvB

/-- In a finite connected bipartite graph `G` with parts `B` and `R`, any target function
`α : V → ℕ` with `α v ∈ {2 d_G(v) - 1, 2 d_G(v), 2 d_G(v) + 1}` on `B` and any `R' ⊆ R`
satisfying `Even (R'.ncard + ∑ v ∈ B, α v)` are realized by a `3`-edge-weighting `ω` giving even
weighted degrees on `R \ R'`, odd weighted degrees on `R'`, and exact weighted degree `α v` on `B`.
-/
theorem exists_bipartite_target_edgeWeighting [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {B R : Set V} (hBR : G.IsBipartiteWith B R) {α : V → ℕ}
    (hα : ∀ v ∈ B, (α v : ℤ) ∈
      ({2 * ((G.neighborSet v).ncard : ℤ) - 1,
        2 * ((G.neighborSet v).ncard : ℤ),
        2 * ((G.neighborSet v).ncard : ℤ) + 1} : Set ℤ))
    {R' : Set V} (hR' : R' ⊆ R)
    (heven : Even (R'.ncard + ∑ v ∈ (Set.toFinite B).toFinset, α v)) :
    ∃ ω : G.EdgeLabeling ℕ,
      ω.IsKWeighting 3 ∧
      (∀ v ∈ R \ R', Even (G.inducedWeight ω v)) ∧
      (∀ v ∈ R', Odd (G.inducedWeight ω v)) ∧
      (∀ v ∈ B, G.inducedWeight ω v = α v) := by
  classical
  obtain ⟨E₀, -, hR_even, hR_odd, hB_info⟩ :=
    exists_bipartite_target_parity_join hG hBR hα hR' heven
  have hA_ex : ∀ (v : V) (hv : v ∈ B), ∃ A : Finset G.edgeSet, A ⊆ eoFin G E₀ v ∧
      2 * ((incFin G v).card - (eoFin G E₀ v).card) + A.card +
        3 * ((eoFin G E₀ v).card - A.card) = α v := by
    intro v hv
    have hcard := (hB_info v hv).1
    rw [card_incFin_eq_ncard_neighborSet] at hcard
    obtain ⟨a, ha_le, hsum, -⟩ := target_one_count_spec hcard (hα v hv) (hB_info v hv).2
    obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq ha_le
    exact ⟨A, hAS, by rw [hAcard, card_incFin_eq_ncard_neighborSet]; exact hsum⟩
  let A_of (v : V) : Finset G.edgeSet :=
    if hv : v ∈ B then Classical.choose (hA_ex v hv) else ∅
  refine ⟨weightingOfSubsets hBR E₀ A_of, weightingOfSubsets_spec hBR hR_even hR_odd A_of
    (fun v hv ↦ by simpa [A_of, hv] using (Classical.choose_spec (hA_ex v hv)).1)
    (fun v hv ↦ by simpa [A_of, hv] using (Classical.choose_spec (hA_ex v hv)).2)⟩

/-- Path-constrained bipartite degree-target `3`-edge-weighting: extends
`exists_bipartite_target_edgeWeighting` so that, given a simple path `p : G.Walk u w` of length at
least `2` with `u, w ∈ B`, the weighting simultaneously avoids `1` or `3` on the initial and final
edges according to whether `α` achieves `2 d_G + 1` at `u` or `w`, and satisfies
`ω e_prev + ω e_next ∈ {3, 4, 5}` at every internal vertex `p.getVert i ∈ B`. -/
theorem exists_bipartite_target_edgeWeighting_with_path [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {B R : Set V} (hBR : G.IsBipartiteWith B R) {α : V → ℕ}
    (hα : ∀ v ∈ B, (α v : ℤ) ∈
      ({2 * ((G.neighborSet v).ncard : ℤ) - 1,
        2 * ((G.neighborSet v).ncard : ℤ),
        2 * ((G.neighborSet v).ncard : ℤ) + 1} : Set ℤ))
    {R' : Set V} (hR' : R' ⊆ R)
    (heven : Even (R'.ncard + ∑ v ∈ (Set.toFinite B).toFinset, α v))
    {u w : V} (p : G.Walk u w) (hp : p.IsPath) (hlen : 2 ≤ p.length)
    (hu : u ∈ B) (hw : w ∈ B) :
    ∃ ω : G.EdgeLabeling ℕ,
      ω.IsKWeighting 3 ∧
      (∀ v ∈ R \ R', Even (G.inducedWeight ω v)) ∧
      (∀ v ∈ R', Odd (G.inducedWeight ω v)) ∧
      (∀ v ∈ B, G.inducedWeight ω v = α v) ∧
      (∀ h₁ : G.Adj u p.snd,
        if α u = 2 * (G.neighborSet u).ncard + 1 then ω ⟨s(u, p.snd), h₁⟩ ≠ 1
        else ω ⟨s(u, p.snd), h₁⟩ ≠ 3) ∧
      (∀ i : ℕ, 0 < i → i < p.length → p.getVert i ∈ B →
        ∀ (hprev : G.Adj (p.getVert (i - 1)) (p.getVert i))
          (hnext : G.Adj (p.getVert i) (p.getVert (i + 1))),
          ω ⟨s(p.getVert (i - 1), p.getVert i), hprev⟩ +
            ω ⟨s(p.getVert i, p.getVert (i + 1)), hnext⟩ ∈ ({3, 4, 5} : Set ℕ)) ∧
      (∀ h₂ : G.Adj p.penultimate w,
        if α w = 2 * (G.neighborSet w).ncard + 1 then ω ⟨s(p.penultimate, w), h₂⟩ ≠ 1
        else ω ⟨s(p.penultimate, w), h₂⟩ ≠ 3) := by
  classical
  have huw : u ≠ w := fun h ↦ by
    have h0 : (0 : ℕ) = p.length := hp.getVert_injOn (by simp) (by simp) (by simpa using h)
    omega
  obtain ⟨E₀, -, hR_even, hR_odd, hB_info⟩ :=
    exists_bipartite_target_parity_join hG hBR hα hR' heven
  let eStart : G.edgeSet := ⟨s(u, p.snd), p.adj_snd (Walk.not_nil_iff_lt_length.mpr (by omega))⟩
  let eEnd : G.edgeSet :=
    ⟨s(p.penultimate, w), p.adj_penultimate (Walk.not_nil_iff_lt_length.mpr (by omega))⟩
  have hpath_choice : ∀ (v : V) (hv : v ∈ B),
      ∃ A : Finset G.edgeSet, A ⊆ eoFin G E₀ v ∧
        2 * ((incFin G v).card - (eoFin G E₀ v).card) + A.card +
          3 * ((eoFin G E₀ v).card - A.card) = α v ∧
        (v = u → eStart ∈ eoFin G E₀ v →
          if α u = 2 * (G.neighborSet u).ncard + 1 then eStart ∉ A else eStart ∈ A) ∧
        (v = w → eEnd ∈ eoFin G E₀ v →
          if α w = 2 * (G.neighborSet w).ncard + 1 then eEnd ∉ A else eEnd ∈ A) ∧
        (∀ i : ℕ, 0 < i → i < p.length → p.getVert i = v →
          ∀ (hprev : G.Adj (p.getVert (i - 1)) (p.getVert i))
            (hnext : G.Adj (p.getVert i) (p.getVert (i + 1))),
            let e₁ : G.edgeSet := ⟨s(p.getVert (i - 1), p.getVert i), hprev⟩
            let e₂ : G.edgeSet := ⟨s(p.getVert i, p.getVert (i + 1)), hnext⟩
            e₁ ∈ eoFin G E₀ v → e₂ ∈ eoFin G E₀ v → e₁ ∈ A ∧ e₂ ∉ A) := by
    intro v hv
    have hScard := (hB_info v hv).1
    rw [card_incFin_eq_ncard_neighborSet] at hScard
    obtain ⟨a, ha_le, hsum, ha_top, ha_bot, ha_both⟩ :=
      target_one_count_spec hScard (hα v hv) (hB_info v hv).2
    have hsum' : ∀ A : Finset G.edgeSet, A.card = a →
        2 * ((incFin G v).card - (eoFin G E₀ v).card) + A.card +
          3 * ((eoFin G E₀ v).card - A.card) = α v := fun A hA ↦ by
      rw [hA, card_incFin_eq_ncard_neighborSet]; exact hsum
    by_cases hvu : v = u
    · subst hvu
      have hnot_int : ∀ i, 0 < i → i < p.length → p.getVert i ≠ v := fun i hi0 hil heq ↦ by
        have h0 : i = 0 := hp.getVert_injOn (by simp; omega) (by simp) (by simpa using heq)
        omega
      obtain ⟨A, hAS, hAc, hspec⟩ :=
        subset_avoid_or_include_edge (d := (G.neighborSet v).ncard) ha_le ha_top ha_bot eStart
      exact ⟨A, hAS, hsum' A hAc, fun _ ↦ hspec, fun hbad _ ↦ False.elim (huw hbad),
        fun i hi0 hil hiv ↦ False.elim (hnot_int i hi0 hil hiv)⟩
    · by_cases hvw : v = w
      · subst hvw
        have hnot_int : ∀ i, 0 < i → i < p.length → p.getVert i ≠ v := fun i hi0 hil heq ↦ by
          have hl : i = p.length :=
            hp.getVert_injOn (by simp; omega) (by simp) (by simpa using heq)
          omega
        obtain ⟨A, hAS, hAc, hspec⟩ :=
          subset_avoid_or_include_edge (d := (G.neighborSet v).ncard) ha_le ha_top ha_bot eEnd
        exact ⟨A, hAS, hsum' A hAc, fun hbad _ ↦ False.elim (hvu hbad), fun _ ↦ hspec,
          fun i hi0 hil hiv ↦ False.elim (hnot_int i hi0 hil hiv)⟩
      · by_cases hex_i : ∃ i : ℕ, 0 < i ∧ i < p.length ∧ p.getVert i = v
        · obtain ⟨i, hi0, hil, hiv⟩ := hex_i
          have hprev : G.Adj (p.getVert (i - 1)) (p.getVert i) := by
            have h := p.adj_getVert_succ (i := i - 1) (by omega)
            rwa [Nat.sub_add_cancel hi0] at h
          have hnext : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ hil
          let e₁ : G.edgeSet := ⟨s(p.getVert (i - 1), p.getVert i), hprev⟩
          let e₂ : G.edgeSet := ⟨s(p.getVert i, p.getVert (i + 1)), hnext⟩
          have he₁₂ : e₁ ≠ e₂ := fun h ↦ by
            have hs : s(p.getVert (i - 1), p.getVert i) = s(p.getVert i, p.getVert (i + 1)) :=
              congrArg Subtype.val h
            rw [Sym2.eq_iff] at hs
            rcases hs with ⟨h1, _⟩ | ⟨h2, _⟩
            · have := hp.getVert_injOn (by simp; omega) (by simp; omega) h1
              omega
            · have := hp.getVert_injOn (by simp; omega) (by simp; omega) h2
              omega
          have hi_uniq : ∀ j, 0 < j → j < p.length → p.getVert j = v → j = i :=
            fun j hj0 hjl hjv ↦ hp.getVert_injOn (by simp; omega) (by simp; omega)
              (hjv.trans hiv.symm)
          by_cases hmem12 : e₁ ∈ eoFin G E₀ v ∧ e₂ ∈ eoFin G E₀ v
          · have hm2 : 2 ≤ (eoFin G E₀ v).card := by
              have hsub : ({e₁, e₂} : Finset G.edgeSet) ⊆ eoFin G E₀ v := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> tauto
              have hpair : ({e₁, e₂} : Finset G.edgeSet).card = 2 := Finset.card_pair he₁₂
              exact hpair ▸ Finset.card_mono hsub
            obtain ⟨ha1, ha_lt⟩ := ha_both hm2
            have halt : a - 1 ≤ (((eoFin G E₀ v).erase e₁).erase e₂).card := by
              have he₂_mem : e₂ ∈ (eoFin G E₀ v).erase e₁ :=
                Finset.mem_erase.mpr ⟨he₁₂.symm, hmem12.2⟩
              rw [Finset.card_erase_of_mem he₂_mem, Finset.card_erase_of_mem hmem12.1]; omega
            obtain ⟨A', hA'S, hA'c⟩ := Finset.exists_subset_card_eq halt
            have he₁A' : e₁ ∉ A' := fun h ↦
              (Finset.mem_erase.mp (Finset.erase_subset _ _ (hA'S h))).1 rfl
            have he₂A' : e₂ ∉ A' := fun h ↦ (Finset.mem_erase.mp (hA'S h)).1 rfl
            let A : Finset G.edgeSet := insert e₁ A'
            have hAS : A ⊆ eoFin G E₀ v := Finset.insert_subset_iff.mpr
              ⟨hmem12.1, hA'S.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))⟩
            have hAc : A.card = a := by rw [Finset.card_insert_of_notMem he₁A', hA'c]; omega
            refine ⟨A, hAS, hsum' A hAc, fun hbad _ ↦ False.elim (hvu hbad),
              fun hbad _ ↦ False.elim (hvw hbad), fun j hj0 hjl hjv _ _ _ _ ↦ ?_⟩
            obtain rfl := hi_uniq j hj0 hjl hjv
            refine ⟨Finset.mem_insert_self e₁ A', ?_⟩
            rw [Finset.mem_insert]
            rintro (h | h)
            · exact he₁₂ (Subtype.ext (congrArg Subtype.val h)).symm
            · exact he₂A' h
          · obtain ⟨A, hAS, hAc⟩ := Finset.exists_subset_card_eq ha_le
            refine ⟨A, hAS, hsum' A hAc, fun hbad _ ↦ False.elim (hvu hbad),
              fun hbad _ ↦ False.elim (hvw hbad), fun j hj0 hjl hjv _ _ h1 h2 ↦ ?_⟩
            obtain rfl := hi_uniq j hj0 hjl hjv
            exact False.elim (hmem12 ⟨h1, h2⟩)
        · obtain ⟨A, hAS, hAc⟩ := Finset.exists_subset_card_eq ha_le
          exact ⟨A, hAS, hsum' A hAc, fun hbad _ ↦ False.elim (hvu hbad),
            fun hbad _ ↦ False.elim (hvw hbad),
            fun i hi0 hil hiv ↦ False.elim (hex_i ⟨i, hi0, hil, hiv⟩)⟩
  let A_of (v : V) : Finset G.edgeSet :=
    if hv : v ∈ B then Classical.choose (hpath_choice v hv) else ∅
  have hA_eq : ∀ (v : V) (hv : v ∈ B), A_of v = Classical.choose (hpath_choice v hv) :=
    fun v hv ↦ by simp [A_of, hv]
  let ω := weightingOfSubsets hBR E₀ A_of
  have hbase := weightingOfSubsets_spec hBR hR_even hR_odd A_of
    (fun v hv ↦ by simpa [hA_eq v hv] using (Classical.choose_spec (hpath_choice v hv)).1)
    (fun v hv ↦ by simpa [hA_eq v hv] using (Classical.choose_spec (hpath_choice v hv)).2.1)
  refine ⟨ω, hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2, ?_, ?_, ?_⟩
  · intro h₁
    have hev := weightingOfSubsets_eval hBR E₀ A_of hu (e := ⟨s(u, p.snd), h₁⟩)
      (Sym2.mem_mk_left u p.snd)
    change ω ⟨s(u, p.snd), h₁⟩ = _ at hev
    rw [hev]; dsimp only
    by_cases heE : s(u, p.snd) ∈ E₀
    · have he_eo : eStart ∈ eoFin G E₀ u :=
        mem_eoFin_iff.mpr ⟨G.mk'_mem_incidenceSet_left_iff.mpr h₁, heE⟩
      have hspec := (Classical.choose_spec (hpath_choice u hu)).2.2.1 rfl he_eo
      rw [← hA_eq u hu] at hspec
      have he_eq : (⟨s(u, p.snd), h₁⟩ : G.edgeSet) = eStart := rfl
      by_cases hαu : α u = 2 * (G.neighborSet u).ncard + 1
      · simp only [hαu, ite_true] at hspec; simp [heE, hαu, he_eq, hspec]
      · simp only [hαu, ite_false] at hspec; simp [heE, hαu, he_eq, hspec]
    · simp only [heE, ite_false]; split_ifs <;> decide
  · intro i hi0 hil hiB hprev hnext
    let e₁ : G.edgeSet := ⟨s(p.getVert (i - 1), p.getVert i), hprev⟩
    let e₂ : G.edgeSet := ⟨s(p.getVert i, p.getVert (i + 1)), hnext⟩
    have hev1 := weightingOfSubsets_eval hBR E₀ A_of hiB (e := e₁) (Sym2.mem_mk_right _ _)
    have hev2 := weightingOfSubsets_eval hBR E₀ A_of hiB (e := e₂) (Sym2.mem_mk_left _ _)
    change ω e₁ = _ at hev1; change ω e₂ = _ at hev2
    rw [hev1, hev2]; dsimp only
    by_cases h1E : e₁.1 ∈ E₀ <;> by_cases h2E : e₂.1 ∈ E₀
    · have he1_eo : e₁ ∈ eoFin G E₀ (p.getVert i) :=
        mem_eoFin_iff.mpr ⟨⟨hprev, Sym2.mem_mk_right _ _⟩, h1E⟩
      have he2_eo : e₂ ∈ eoFin G E₀ (p.getVert i) :=
        mem_eoFin_iff.mpr ⟨⟨hnext, Sym2.mem_mk_left _ _⟩, h2E⟩
      have hspec := (Classical.choose_spec (hpath_choice (p.getVert i) hiB)).2.2.2.2
        i hi0 hil rfl hprev hnext he1_eo he2_eo
      rw [← hA_eq (p.getVert i) hiB] at hspec
      have h1A : e₁ ∈ A_of (p.getVert i) := hspec.1
      have h2A : e₂ ∉ A_of (p.getVert i) := hspec.2
      simp [h1E, h2E, h1A, h2A]
    · simp only [h1E, ite_true, h2E, ite_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      split_ifs <;> omega
    · simp only [h1E, ite_false, h2E, ite_true, Set.mem_insert_iff, Set.mem_singleton_iff]
      split_ifs <;> omega
    · simp [h1E, h2E]
  · intro h₂
    have hev := weightingOfSubsets_eval hBR E₀ A_of hw (e := ⟨s(p.penultimate, w), h₂⟩)
      (Sym2.mem_mk_right p.penultimate w)
    change ω ⟨s(p.penultimate, w), h₂⟩ = _ at hev
    rw [hev]; dsimp only
    by_cases heE : s(p.penultimate, w) ∈ E₀
    · have he_eo : eEnd ∈ eoFin G E₀ w :=
        mem_eoFin_iff.mpr ⟨⟨h₂, Sym2.mem_mk_right _ _⟩, heE⟩
      have hspec := (Classical.choose_spec (hpath_choice w hw)).2.2.2.1 rfl he_eo
      rw [← hA_eq w hw] at hspec
      have he_eq : (⟨s(p.penultimate, w), h₂⟩ : G.edgeSet) = eEnd := rfl
      by_cases hαw : α w = 2 * (G.neighborSet w).ncard + 1
      · simp only [hαw, ite_true] at hspec; simp [heE, hαw, he_eq, hspec]
      · simp only [hαw, ite_false] at hspec; simp [heE, hαw, he_eq, hspec]
    · simp only [heE, ite_false]; split_ifs <;> decide

/-- Concrete non-degenerate witness for `exists_bipartite_target_edgeWeighting` on `pathGraph 3`
with bipartition `B = {0, 2}` and `R = {1}`, realizing odd targets `α 0 = 1`, `α 2 = 3` and even
induced weight at `1 ∈ R`. -/
theorem exists_bipartite_target_edgeWeighting_witness_pathGraph_three :
    ∃ ω : (pathGraph 3).EdgeLabeling ℕ,
      ω.IsKWeighting 3 ∧
      Even ((pathGraph 3).inducedWeight ω 1) ∧
      (pathGraph 3).inducedWeight ω 0 = 1 ∧
      (pathGraph 3).inducedWeight ω 2 = 3 := by
  let B : Set (Fin 3) := {0, 2}
  let R : Set (Fin 3) := {1}
  have hconn : (pathGraph 3).Connected := connected_pathGraph_add_one 2
  have hBR : (pathGraph 3).IsBipartiteWith B R := by
    refine ⟨Set.disjoint_left.mpr fun x hxB hxR ↦ ?_, fun u v huv ↦ ?_⟩
    · fin_cases x <;> simp_all [B, R]
    · fin_cases u <;> fin_cases v <;> simp_all [B, R, pathGraph_adj]
  let α : Fin 3 → ℕ := ![1, 0, 3]
  have hnc0 : ((pathGraph 3).neighborSet 0).ncard = 1 := by
    have hset : (pathGraph 3).neighborSet 0 = ({1} : Set (Fin 3)) := by
      ext x; fin_cases x <;> simp [pathGraph_adj]
    rw [hset, Set.ncard_singleton]
  have hnc2 : ((pathGraph 3).neighborSet 2).ncard = 1 := by
    have hset : (pathGraph 3).neighborSet 2 = ({1} : Set (Fin 3)) := by
      ext x; fin_cases x <;> simp [pathGraph_adj]
    rw [hset, Set.ncard_singleton]
  have hα : ∀ v ∈ B, (α v : ℤ) ∈
      ({2 * (((pathGraph 3).neighborSet v).ncard : ℤ) - 1,
        2 * (((pathGraph 3).neighborSet v).ncard : ℤ),
        2 * (((pathGraph 3).neighborSet v).ncard : ℤ) + 1} : Set ℤ) := by
    intro v hv
    rcases hv with rfl | hv2
    · rw [hnc0]; simp [α]
    · obtain rfl := Set.mem_singleton_iff.mp hv2
      rw [hnc2]; simp [α]
  have heven : Even ((∅ : Set (Fin 3)).ncard + ∑ v ∈ (Set.toFinite B).toFinset, α v) := by
    have hBfin : (Set.toFinite B).toFinset = ({0, 2} : Finset (Fin 3)) := by
      ext x; fin_cases x <;> simp [B]
    rw [Set.ncard_empty, zero_add, hBfin]
    decide
  obtain ⟨ω, hbdd, hReven, -, hBval⟩ := exists_bipartite_target_edgeWeighting hconn hBR hα
    (Set.empty_subset R) heven
  exact ⟨ω, hbdd, hReven 1 ⟨Set.mem_singleton 1, Set.notMem_empty 1⟩,
    hBval 0 (by simp [B]), hBval 2 (by simp [B])⟩

end BipartiteTargetWeighting

end Papers.arxiv_2303_02611
