module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2301_01696.TreeStructure

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Matching-Splittable Tree Dichotomy (`lem:non-matchsplit-trees` / `lem:ten`)

This module proves Lemma `lem:non-matchsplit-trees` (`lem:ten`) from Section 4 of
Goldberg and Roth (`arXiv:2301.01696`, `main.tex:885–957`): every class of trees that is not
matching-splittable has unbounded fork number, unbounded star number, or unbounded `hal`-number.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

/-! ### 3. Lemma `lem:non-matchsplit-trees` (`lem:ten`) -/

section NonMatchSplitTrees

variable {V : Type*} [Finite V]

omit [Finite V] in
/-- Pigeonhole on `(a, b) ∈ {1, ..., d} × {1, ..., d}`: any independent set of `> (B - 1) * d ^ 2`
forks (in a tree with `2`-paths bounded by `d ≥ 1`) contains `≥ B` `(a, b)`-forks for some
`1 ≤ a, b ≤ d`. -/
private theorem exists_forkNumGe_of_indep_forks {T : SimpleGraph V} [T.LocallyFinite]
    {d B : ℕ} (hd : 1 ≤ d) (_hB : 1 ≤ B)
    (h2p : ∀ {u v : V} (a : ℕ) (p : T.Walk u v), IsTwoPath T a p → a ≤ d)
    (F : Finset V) (hF_fork : ∀ v ∈ F, IsFork T v)
    (hF_indep : (F : Set V).Pairwise (fun u v => ¬T.Adj u v))
    (hF_card : (B - 1) * (d * d) < F.card) :
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ d ∧ 1 ≤ b ∧ b ≤ d ∧ HasForkNumGe T a b B := by
  classical
  let color : V → Fin d × Fin d := fun v =>
    if hv : v ∈ F then
      let hex := exists_isABFork_le_of_isFork h2p (hF_fork v hv)
      (⟨hex.choose - 1, by have := hex.choose_spec.choose_spec; omega⟩,
       ⟨hex.choose_spec.choose - 1, by have := hex.choose_spec.choose_spec; omega⟩)
    else (⟨0, hd⟩, ⟨0, hd⟩)
  have hex_fiber : ∃ c : Fin d × Fin d, B ≤ (F.filter (fun v => color v = c)).card := by
    by_contra hall
    push Not at hall
    have hsum : F.card = ∑ c : Fin d × Fin d, (F.filter (fun v => color v = c)).card :=
      Finset.card_eq_sum_card_fiberwise (f := color) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
    have hle : ∑ c : Fin d × Fin d, (F.filter (fun v => color v = c)).card ≤
        ∑ _c : Fin d × Fin d, (B - 1) :=
      Finset.sum_le_sum fun c _ => Nat.le_sub_one_of_lt (hall c)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul] at hle
    nlinarith
  obtain ⟨⟨a0, b0⟩, hfiber⟩ := hex_fiber
  refine ⟨a0.1 + 1, b0.1 + 1, by omega, by omega, by omega, by omega,
    F.filter (fun v => color v = (a0, b0)), hfiber, ?_, ?_⟩
  · intro v hv
    simp only [Finset.mem_filter] at hv
    rcases hv with ⟨hvF, hcol⟩
    simp only [color, hvF, ↓reduceDIte] at hcol
    have hex := exists_isABFork_le_of_isFork h2p (hF_fork v hvF)
    have hsp := hex.choose_spec.choose_spec
    have ha_eq : hex.choose = a0.1 + 1 := by
      have := congrArg (fun p : Fin d × Fin d => p.1.1) hcol; dsimp only at this; omega
    have hb_eq : hex.choose_spec.choose = b0.1 + 1 := by
      have := congrArg (fun p : Fin d × Fin d => p.2.1) hcol; dsimp only at this; omega
    rw [← ha_eq, ← hb_eq]; exact hsp.2.2.2.2
  · intro u hu v hv hne
    exact hF_indep (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 hne

/-- Auxiliary subwalk along a walk `p` from index `a` to `a + k`. -/
private def walkSegment {V : Type*} {T : SimpleGraph V} {u₀ u₁ : V} (p : T.Walk u₀ u₁) :
    (a k : ℕ) → a + k ≤ p.length → T.Walk (p.getVert a) (p.getVert (a + k))
  | _, 0, _ => SimpleGraph.Walk.nil
  | a, k + 1, hk =>
      (walkSegment p a k (by omega)).concat (p.adj_getVert_succ (by omega))

private theorem walkSegment_length {V : Type*} {T : SimpleGraph V} {u₀ u₁ : V} (p : T.Walk u₀ u₁)
    (a k : ℕ) (hk : a + k ≤ p.length) : (walkSegment p a k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [walkSegment, ih]

private theorem walkSegment_support_subset {V : Type*} {T : SimpleGraph V} {u₀ u₁ : V}
    (p : T.Walk u₀ u₁) (a k : ℕ) (hk : a + k ≤ p.length) :
    ∀ z ∈ (walkSegment p a k hk).support, ∃ t ≤ k, z = p.getVert (a + t) := by
  induction k with
  | zero =>
    intro z hz
    simp only [walkSegment, SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact ⟨0, le_rfl, hz⟩
  | succ k ih =>
    intro z hz
    simp only [walkSegment, SimpleGraph.Walk.support_concat, List.mem_append,
      List.mem_singleton] at hz
    rcases hz with hz | rfl
    · obtain ⟨t, ht, rfl⟩ := ih (by omega) z hz
      exact ⟨t, by omega, rfl⟩
    · exact ⟨k + 1, le_rfl, rfl⟩

private theorem walkSegment_isPath {V : Type*} {T : SimpleGraph V} {u₀ u₁ : V}
    {p : T.Walk u₀ u₁} (hp : p.IsPath) (a k : ℕ) (hk : a + k ≤ p.length) :
    (walkSegment p a k hk).IsPath := by
  have hget_inj : ∀ i j : ℕ, i ≤ p.length → j ≤ p.length → p.getVert i = p.getVert j → i = j := by
    intro i j hi hj heq
    have hnd := hp.support_nodup
    have hi' : i < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
    have hj' : j < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
    have h1 := SimpleGraph.Walk.getVert_eq_support_getElem p hi
    have h2 := SimpleGraph.Walk.getVert_eq_support_getElem p hj
    have helem : p.support[i]'hi' = p.support[j]'hj' := by rw [← h1, ← h2, heq]
    exact hnd.getElem_inj_iff.mp helem
  induction k with
  | zero => exact SimpleGraph.Walk.IsPath.nil
  | succ k ih =>
    rw [SimpleGraph.Walk.isPath_def]
    simp only [walkSegment, SimpleGraph.Walk.support_concat]
    rw [List.nodup_append]
    refine ⟨(ih (by omega)).support_nodup, List.nodup_singleton _, fun z hz1 z' hz2 => ?_⟩
    rw [List.mem_singleton] at hz2; subst hz2
    intro heq; subst heq
    obtain ⟨t, ht, hteq⟩ := walkSegment_support_subset p a k (by omega) _ hz1
    have := hget_inj (a + k + 1) (a + t) (by omega) (by omega) hteq
    omega

/-- Auxiliary lemma for Case 1: if `p` is a path of length `k` in a tree `T` with `2`-paths
bounded by `d ≥ 1` and no `hal`-gadget of order `d` of length `> h`, and `k ≥ (h + 2) * M`,
then `T` has an independent set of at least `M` forks. -/
private theorem exists_indep_forks_of_long_path {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d h M : ℕ}
    (h2p : ∀ {u v : V} (a : ℕ) (p : T.Walk u v), IsTwoPath T a p → a ≤ d)
    (hnoHal : ∀ L, h < L → ∀ x : Fin (L + 1) → V, ¬IsHalGadget T d L x)
    {u₀ u₁ : V} (p : T.Walk u₀ u₁) (hp : p.IsPath) (hlen : (h + 2) * M ≤ p.length) :
    ∃ F : Finset V, M ≤ F.card ∧ (∀ v ∈ F, IsFork T v) ∧
      (F : Set V).Pairwise (fun u v => ¬T.Adj u v) := by
  classical
  let _ := Fintype.ofFinite V
  have htri : ∀ x y z : V, T.dist x z ≤ T.dist x y + T.dist y z := fun x y z => by
    calc T.dist x z ≤ ((hT.uniquePath x y).append (hT.uniquePath y z)).length :=
          SimpleGraph.dist_le _
      _ = T.dist x y + T.dist y z := by
          rw [SimpleGraph.Walk.length_append, hT.uniquePath_length_eq_dist,
            hT.uniquePath_length_eq_dist]
  have hget_inj : ∀ i j : ℕ, i ≤ p.length → j ≤ p.length → p.getVert i = p.getVert j → i = j := by
    intro i j hi hj heq
    have hnd := hp.support_nodup
    have hi' : i < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
    have hj' : j < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
    have h1 := SimpleGraph.Walk.getVert_eq_support_getElem p hi
    have h2 := SimpleGraph.Walk.getVert_eq_support_getElem p hj
    have helem : p.support[i]'hi' = p.support[j]'hj' := by rw [← h1, ← h2, heq]
    exact hnd.getElem_inj_iff.mp helem
  -- For each segment `j < M`, extract an off-path `(p_{i_j}, w_j, v_j)` with `v_j` a fork in
  -- `hT.sector (p.getVert i_j) w_j`
  have hseg : ∀ j : Fin M,
      ∃ (i : ℕ) (_ : j.1 * (h + 2) < i ∧ i < (j.1 + 1) * (h + 2)) (w v : V),
        T.Adj (p.getVert i) w ∧ w ≠ p.getVert (i - 1) ∧ w ≠ p.getVert (i + 1) ∧
          v ∈ hT.sector (p.getVert i) w ∧ IsFork T v := by
    intro j
    let base := j.1 * (h + 2)
    have hbase_le : base + (h + 2) ≤ p.length := by
      have : (j.1 + 1) * (h + 2) ≤ M * (h + 2) := Nat.mul_le_mul_right _ j.2
      dsimp only [base]; nlinarith
    let x : Fin (h + 2 + 1) → V := fun t => p.getVert (base + t.1)
    have hx_inj : Function.Injective x := fun t₁ t₂ ht =>
      Fin.ext (by have := hget_inj (base + t₁.1) (base + t₂.1) (by omega) (by omega) ht; omega)
    have hx_adj : ∀ t : Fin (h + 2), T.Adj (x t.castSucc) (x t.succ) := fun t => by
      dsimp only [x]
      have := p.adj_getVert_succ (i := base + t.1) (by omega)
      simpa [Nat.add_assoc] using this
    have hnot : ¬IsHalGadget T d (h + 2) x := hnoHal (h + 2) (by omega) x
    simp only [IsHalGadget_def] at hnot
    push Not at hnot
    obtain ⟨t, ht0, htL, hdeg_ne2, hfail⟩ := hnot hx_inj hx_adj
    set i := base + t.1
    have hi_bounds : j.1 * (h + 2) < i ∧ i < (j.1 + 1) * (h + 2) := by
      dsimp only [i, base]; constructor <;> nlinarith
    have hi_le : i + 1 ≤ p.length := by omega
    have hdeg_ge2 : 2 ≤ T.degree (p.getVert i) := by
      have hadj1 : T.Adj (p.getVert i) (p.getVert (i - 1)) := by
        have := p.adj_getVert_succ (i := i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at this
        exact this.symm
      have hadj2 : T.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ (by omega)
      have hne12 : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun h => by
        have := hget_inj (i - 1) (i + 1) (by omega) (by omega) h; omega
      have hsub : ({p.getVert (i - 1), p.getVert (i + 1)} : Finset V) ⊆
          T.neighborFinset (p.getVert i) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl <;> assumption
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hne12, SimpleGraph.card_neighborFinset_eq_degree] at hc
      exact hc
    have hs_i : IsSource T (p.getVert i) := by
      simp only [IsSource_def]
      have hne2 : T.degree (p.getVert i) ≠ 2 := hdeg_ne2
      omega
    obtain ⟨w, hwi, hw_prev, hw_next, hno_ray⟩ := hfail hs_i
    have hw_prev' : w ≠ p.getVert (i - 1) := by
      convert hw_prev using 1; dsimp only [x, i]; congr 1; omega
    have hw_next' : w ≠ p.getVert (i + 1) := by
      convert hw_next using 1
    have hnot_ray : ¬IsRayNbr T (p.getVert i) w := by
      rintro ⟨a, ha⟩
      have had : a ≤ d := by rcases ha.2 with ⟨ℓ, q, hr, _⟩; exact h2p a q hr.1
      exact hno_ray a had ha
    obtain ⟨u_src, hu_sec, hu_is⟩ := (not_isRayNbr_iff_exists_source hT hs_i hwi).mp hnot_ray
    -- Pick a deepest source `v ∈ hT.sector (p.getVert i) w`!
    let srcSet := Finset.univ.filter (fun z => z ∈ hT.sector (p.getVert i) w ∧ IsSource T z)
    have hsrc_ne : srcSet.Nonempty :=
      ⟨u_src, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_sec, hu_is⟩⟩
    obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image srcSet (fun z => T.dist (p.getVert i) z)
      hsrc_ne
    simp only [srcSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
    have hchild_iw : hT.IsChild (p.getVert i) (p.getVert i) w :=
      ⟨hwi, hT.isAncestor_root _ _⟩
    have hv_ne_pi : v ≠ p.getVert i := fun h =>
      hT.notMem_sector_of_isChild hchild_iw (h ▸ hv_mem.1)
    -- Show `IsFork T v` (its parent in `(T, p.getVert i)` is its UNIQUE non-ray neighbour)
    have hv_fork : IsFork T v := by
      refine ⟨hv_mem.2, ?_⟩
      rw [degnl_eq_card_filter]
      have hset : (T.neighborFinset v).filter (fun z => ¬IsRayNbr T v z) =
          {hT.treeParent (p.getVert i) v} := by
        ext z
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hvz, hnr⟩
          rcases (hT.adj_iff_isChild_or_isChild (o := p.getVert i)).mp hvz with hvc | hcv
          · exfalso
            obtain ⟨z', hz', hz'_src⟩ := (not_isRayNbr_iff_exists_source hT hv_mem.2 hvz).mp hnr
            rw [sector_eq_sector_of_isChild hT hvc] at hz'
            have hz'_in : z' ∈ hT.sector (p.getVert i) w :=
              hT.isAncestor_trans hv_mem.1 (hT.isAncestor_trans hvc.isAncestor hz')
            have hle := hv_max z' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'_in, hz'_src⟩)
            have hlt : T.dist (p.getVert i) v < T.dist (p.getVert i) z' := by
              have h1 := hT.vertexLength_le_of_isAncestor hz'
              have h2 := hvc.vertexLength_eq
              rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at h1 h2; omega
            omega
          · exact ((hT.treeParent_eq_iff hv_ne_pi).mpr hcv).symm
        · rintro rfl
          have hpar := hT.isChild_treeParent (o := p.getVert i) hv_ne_pi
          refine ⟨hpar.adj.symm, (not_isRayNbr_iff_exists_source hT hv_mem.2 hpar.adj.symm).mpr ?_⟩
          refine ⟨p.getVert i, ?_, hs_i⟩
          rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_iff_dist_add_dist_eq]
          have h1 := hpar.vertexLength_eq
          rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at h1
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hpar.adj.symm,
            SimpleGraph.dist_comm (u := hT.treeParent (p.getVert i) v),
            SimpleGraph.dist_comm (u := v)]
          omega
      rw [hset, Finset.card_singleton]
    exact ⟨i, hi_bounds, w, v, hwi, hw_prev', hw_next', hv_mem.1, hv_fork⟩
  -- Auxiliary: an off-path sector `hT.sector (p.getVert i) w` is disjoint from `p.support` and
  -- for any `z ∈ hT.sector (p.getVert i) w` and any `m ≤ p.length`, `p.getVert i` lies on the
  -- unique path from `z` to `p.getVert m`.
  have hpi_on_path : ∀ {i : ℕ} (hi : 0 < i ∧ i < p.length) {w z : V},
      T.Adj (p.getVert i) w → w ≠ p.getVert (i - 1) → w ≠ p.getVert (i + 1) →
      z ∈ hT.sector (p.getVert i) w →
      ∀ m : ℕ, m ≤ p.length → p.getVert i ∈ (hT.uniquePath (p.getVert m) z).support := by
    intro i hi w z hwi hw_prev hw_next hz m hm
    -- First show `w ∉ p.support`!
    have hw_not_p : w ∉ p.support := by
      intro hwp
      have hex_idx : ∃ r ≤ p.length, p.getVert r = w := by
        rcases List.mem_iff_getElem.mp hwp with ⟨r, hr, hreq⟩
        rw [SimpleGraph.Walk.length_support] at hr
        exact ⟨r, by omega,
          by rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]; exact hreq⟩
      rcases hex_idx with ⟨r, hr_le, hr_eq⟩
      have hne_i : r ≠ i := fun h => hwi.ne (by rw [← hr_eq, h])
      have hne_prev : r ≠ i - 1 := fun h => hw_prev (by rw [← hr_eq, h])
      have hne_next : r ≠ i + 1 := fun h => hw_next (by rw [← hr_eq, h])
      have hdist1 : T.dist (p.getVert i) (p.getVert r) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (hr_eq ▸ hwi)
      have hdist_p : ∀ a b : ℕ, a ≤ b → b ≤ p.length →
          T.dist (p.getVert a) (p.getVert b) = b - a := by
        intro a b hab hbl
        have hba : a + (b - a) = b := by omega
        let q := walkSegment p a (b - a) (by omega)
        have hqp : q.IsPath := walkSegment_isPath hp a (b - a) (by omega)
        have hlenq : q.length = b - a := walkSegment_length p a (b - a) (by omega)
        have hqeq := hT.uniquePath_eq_of_isPath hqp
        rw [← hba, ← hT.uniquePath_length_eq_dist, ← hqeq, hlenq]; omega
      rcases lt_or_gt_of_ne hne_i with hlt | hgt
      · have := hdist_p r i (by omega) (by omega); rw [SimpleGraph.dist_comm] at this; omega
      · have := hdist_p i r (by omega) hr_le; omega
    -- Since `p` connects `p.getVert m` to `p.getVert i` inside `p.support`, `w` cannot lie on
    -- `uniquePath (p.getVert m) (p.getVert i)`.
    have hw_not_mi : w ∉ (hT.uniquePath (p.getVert m) (p.getVert i)).support := by
      intro hmem
      have hsub : (hT.uniquePath (p.getVert m) (p.getVert i)).support ⊆ p.support := by
        rcases le_total m i with hmi | him
        · have him' : m + (i - m) = i := by omega
          have hq := walkSegment p m (i - m) (by omega)
          have hqp := walkSegment_isPath hp m (i - m) (by omega)
          have h1 := hT.uniquePath_eq_of_isPath hqp
          intro u hu
          rw [← him'] at hu
          rw [← h1] at hu
          obtain ⟨t, _, rfl⟩ := walkSegment_support_subset p m (i - m) (by omega) u hu
          exact p.getVert_mem_support _
        · have hmi' : i + (m - i) = m := by omega
          have hq := walkSegment p i (m - i) (by omega)
          have hqp := (walkSegment_isPath hp i (m - i) (by omega)).reverse
          have h1 := hT.uniquePath_eq_of_isPath hqp
          intro u hu
          rw [← hmi'] at hu
          rw [← h1, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu
          obtain ⟨t, _, rfl⟩ := walkSegment_support_subset p i (m - i) (by omega) u hu
          exact p.getVert_mem_support _
      exact hw_not_p (hsub hmem)
    -- Therefore `p.getVert i` is an ancestor of `w` in `(T, p.getVert m)` → `hT.IsChild (p.getVert
    -- m) (p.getVert i) w`!
    have hchild_m : hT.IsChild (p.getVert m) (p.getVert i) w := by
      rcases (hT.adj_iff_isChild_or_isChild (o := p.getVert m)).mp hwi with h1 | h2
      · exact h1
      · exact absurd h2.isAncestor hw_not_mi
    have hz_m : z ∈ hT.sector (p.getVert m) w := by
      rwa [← sector_eq_sector_of_isChild hT hchild_m]
    exact hT.isAncestor_trans hchild_m.isAncestor hz_m
  -- Assemble the `M` forks and prove they are pairwise distinct and non-adjacent!
  let iOf (j : Fin M) : ℕ := (hseg j).choose
  let wOf (j : Fin M) : V := (hseg j).choose_spec.choose_spec.choose
  let vOf (j : Fin M) : V := (hseg j).choose_spec.choose_spec.choose_spec.choose
  have hspec (j : Fin M) := (hseg j).choose_spec.choose_spec.choose_spec.choose_spec
  have hi_bd (j : Fin M) : j.1 * (h + 2) < iOf j ∧ iOf j < (j.1 + 1) * (h + 2) :=
    (hseg j).choose_spec.choose
  have hi_lt (j : Fin M) : 0 < iOf j ∧ iOf j < p.length := by
    have h1 := hi_bd j
    have h2 : (j.1 + 1) * (h + 2) ≤ M * (h + 2) := Nat.mul_le_mul_right _ j.2
    constructor <;> nlinarith
  have hdist_ge2 : ∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → 2 ≤ T.dist (vOf j₁) (vOf j₂) := by
    intro j₁ j₂ hne
    have hi_ne : iOf j₁ ≠ iOf j₂ := by
      have h1 := hi_bd j₁; have h2 := hi_bd j₂
      intro heq
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have : (j₁.1 + 1) * (h + 2) ≤ j₂.1 * (h + 2) := Nat.mul_le_mul_right _ hlt; omega
      · have : (j₂.1 + 1) * (h + 2) ≤ j₁.1 * (h + 2) := Nat.mul_le_mul_right _ hgt; omega
    have hpi_ne : p.getVert (iOf j₁) ≠ p.getVert (iOf j₂) := fun heq =>
      hi_ne (hget_inj (iOf j₁) (iOf j₂) (by have := hi_lt j₁; omega)
        (by have := hi_lt j₂; omega) heq)
    -- `p.getVert (iOf j₁)` lies on `uniquePath (p.getVert (iOf j₂)) (vOf j₁)`
    have hp1_on : p.getVert (iOf j₁) ∈ (hT.uniquePath (p.getVert (iOf j₂)) (vOf j₁)).support :=
      hpi_on_path (hi_lt j₁) (hspec j₁).1 (hspec j₁).2.1 (hspec j₁).2.2.1 (hspec j₁).2.2.2.1
        (iOf j₂) (by have := hi_lt j₂; omega)
    have hp2_on : p.getVert (iOf j₂) ∈ (hT.uniquePath (p.getVert (iOf j₁)) (vOf j₂)).support :=
      hpi_on_path (hi_lt j₂) (hspec j₂).1 (hspec j₂).2.1 (hspec j₂).2.2.1 (hspec j₂).2.2.2.1
        (iOf j₁) (by have := hi_lt j₁; omega)
    have hchild1 : hT.IsChild (p.getVert (iOf j₁)) (p.getVert (iOf j₁)) (wOf j₁) :=
      ⟨(hspec j₁).1, hT.isAncestor_root _ _⟩
    have hv1_ne : vOf j₁ ≠ p.getVert (iOf j₁) := fun h => by
      have hm1 : vOf j₁ ∈ hT.sector (p.getVert (iOf j₁)) (wOf j₁) := (hspec j₁).2.2.2.1
      rw [h] at hm1
      exact hT.notMem_sector_of_isChild hchild1 hm1
    have hd1 : 1 ≤ T.dist (vOf j₁) (p.getVert (iOf j₁)) :=
      hT.connected.pos_dist_of_ne hv1_ne
    have hchild2 : hT.IsChild (p.getVert (iOf j₂)) (p.getVert (iOf j₂)) (wOf j₂) :=
      ⟨(hspec j₂).1, hT.isAncestor_root _ _⟩
    have hv2_ne : vOf j₂ ≠ p.getVert (iOf j₂) := fun h => by
      have hm2 : vOf j₂ ∈ hT.sector (p.getVert (iOf j₂)) (wOf j₂) := (hspec j₂).2.2.2.1
      rw [h] at hm2
      exact hT.notMem_sector_of_isChild hchild2 hm2
    have hd2 : 1 ≤ T.dist (p.getVert (iOf j₂)) (vOf j₂) :=
      hT.connected.pos_dist_of_ne hv2_ne.symm
    have hd12 : 1 ≤ T.dist (p.getVert (iOf j₁)) (p.getVert (iOf j₂)) :=
      hT.connected.pos_dist_of_ne hpi_ne
    have hnot_w2 : wOf j₂ ∉ (hT.uniquePath (p.getVert (iOf j₂)) (vOf j₁)).support := by
      intro hw2
      have hd_p2w2 : T.dist (p.getVert (iOf j₂)) (wOf j₂) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (hspec j₂).1
      have ha1 : T.dist (p.getVert (iOf j₂)) (p.getVert (iOf j₁)) +
          T.dist (p.getVert (iOf j₁)) (vOf j₁) = T.dist (p.getVert (iOf j₂)) (vOf j₁) :=
        hT.isAncestor_iff_dist_add_dist_eq.mp hp1_on
      have ha2 : T.dist (p.getVert (iOf j₂)) (wOf j₂) + T.dist (wOf j₂) (vOf j₁) =
          T.dist (p.getVert (iOf j₂)) (vOf j₁) :=
        hT.isAncestor_iff_dist_add_dist_eq.mp hw2
      have ha_r2 : T.dist (p.getVert (iOf j₁)) (p.getVert (iOf j₂)) +
          T.dist (p.getVert (iOf j₂)) (vOf j₂) = T.dist (p.getVert (iOf j₁)) (vOf j₂) :=
        hT.isAncestor_iff_dist_add_dist_eq.mp hp2_on
      have ha_w2 : T.dist (p.getVert (iOf j₂)) (wOf j₂) + T.dist (wOf j₂) (vOf j₂) =
          T.dist (p.getVert (iOf j₂)) (vOf j₂) :=
        hT.isAncestor_iff_dist_add_dist_eq.mp (hspec j₂).2.2.2.1
      have htri1 := htri (p.getVert (iOf j₁)) (wOf j₂) (vOf j₂)
      have hcomm12 : T.dist (p.getVert (iOf j₂)) (p.getVert (iOf j₁)) =
          T.dist (p.getVert (iOf j₁)) (p.getVert (iOf j₂)) := SimpleGraph.dist_comm
      rw [← hT.uniquePath_append_of_mem_support hp1_on,
        SimpleGraph.Walk.mem_support_append_iff] at hw2
      rcases hw2 with hleft | hright
      · have ha_l : T.dist (p.getVert (iOf j₂)) (wOf j₂) +
            T.dist (wOf j₂) (p.getVert (iOf j₁)) =
            T.dist (p.getVert (iOf j₂)) (p.getVert (iOf j₁)) :=
          hT.isAncestor_iff_dist_add_dist_eq.mp hleft
        have hcomm_w : T.dist (wOf j₂) (p.getVert (iOf j₁)) =
            T.dist (p.getVert (iOf j₁)) (wOf j₂) := SimpleGraph.dist_comm
        omega
      · have ha_r : T.dist (p.getVert (iOf j₁)) (wOf j₂) + T.dist (wOf j₂) (vOf j₁) =
            T.dist (p.getVert (iOf j₁)) (vOf j₁) :=
          hT.isAncestor_iff_dist_add_dist_eq.mp hright
        omega
    have hchild_v1 : hT.IsChild (vOf j₁) (p.getVert (iOf j₂)) (wOf j₂) := by
      rcases (hT.adj_iff_isChild_or_isChild (o := vOf j₁)).mp (hspec j₂).1 with h1 | h2
      · exact h1
      · exfalso
        have hrev : wOf j₂ ∈ (hT.uniquePath (p.getVert (iOf j₂)) (vOf j₁)).support := by
          rw [← hT.uniquePath_reverse (vOf j₁) (p.getVert (iOf j₂)),
            SimpleGraph.Walk.support_reverse, List.mem_reverse]
          exact h2.isAncestor
        exact hnot_w2 hrev
    have hv2_sec : vOf j₂ ∈ hT.sector (vOf j₁) (wOf j₂) := by
      rw [← sector_eq_sector_of_isChild hT hchild_v1]; exact (hspec j₂).2.2.2.1
    have hp2_anc : hT.IsAncestor (vOf j₁) (p.getVert (iOf j₂)) (vOf j₂) :=
      hT.isAncestor_trans hchild_v1.isAncestor hv2_sec
    have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp hp2_anc
    have hadd' := hT.isAncestor_iff_dist_add_dist_eq.mp hp1_on
    rw [SimpleGraph.dist_comm (u := p.getVert (iOf j₂)) (v := vOf j₁)] at hadd'
    rw [SimpleGraph.dist_comm (u := p.getVert (iOf j₁)) (v := vOf j₁)] at hadd'
    rw [SimpleGraph.dist_comm (u := p.getVert (iOf j₂)) (v := p.getVert (iOf j₁))] at hadd'
    omega
  have hv_inj : Function.Injective vOf := fun j₁ j₂ heq => by
    by_contra hne
    have h2 := hdist_ge2 j₁ j₂ hne
    rw [heq, SimpleGraph.dist_self] at h2; omega
  refine ⟨Finset.univ.image vOf, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    exact (hspec j).2.2.2.2
  · intro u hu v hv hne hadj
    rcases Finset.mem_image.mp hu with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨j₂, _, rfl⟩
    have hj : j₁ ≠ j₂ := fun h => hne (congrArg vOf h)
    have h2 := hdist_ge2 j₁ j₂ hj
    have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    omega

/-- **Lemma `lem:non-matchsplit-trees` (`lem:ten`)**:
Every non-matching-splittable class of trees has unbounded fork number, unbounded star number,
or unbounded `hal`-number. -/
theorem lem_non_matchsplit_trees {𝒯 : Set Graph} (h𝒯 : IsTreeClass 𝒯)
    (hnot : ¬IsMatchingSplittable 𝒯) :
    UnboundedForkNumber 𝒯 ∨ UnboundedStarNumber 𝒯 ∨ UnboundedHalNumber 𝒯 := by
  classical
  -- Step 0: If `2`-paths have unbounded length, then `𝒯` already has unbounded `hal`-number (order
  -- 1).
  by_cases h2p : HasBoundedTwoPaths 𝒯
  · rcases h2p with ⟨d, hd, h2p_bd⟩
    -- Split into Case 1 (unbounded diameter) and Case 2 (bounded diameter).
    by_cases hdiam : ∃ D : ℕ, ∀ T ∈ 𝒯, ∀ u v : {w // w ∈ T.vertices}, T.induced.dist u v ≤ D
    · -- **Case 2: Bounded diameter `D`**.
      rcases hdiam with ⟨D, hD⟩
      by_cases hstar : UnboundedStarNumber 𝒯
      · exact Or.inr (Or.inl hstar)
      · left -- Prove `UnboundedForkNumber 𝒯`!
        simp only [UnboundedStarNumber_def] at hstar
        push Not at hstar
        obtain ⟨s, hs1, hs_bd⟩ := hstar
        intro B hB
        set k := (D + 1) * (B * (d * d) + 1) * (d * d * s + 1) + 1
        have hexT : ∃ T ∈ 𝒯, ¬HasMatchingSplitLe T.induced k := by
          by_contra hall
          push Not at hall
          exact hnot ⟨k, hall⟩
        rcases hexT with ⟨T, hTmem, hTsplit⟩
        have hT : T.induced.IsTree := h𝒯.2 T hTmem
        have hG2p : ∀ {u v : {w // w ∈ T.vertices}} (a : ℕ) (p : T.induced.Walk u v),
            IsTwoPath T.induced a p → a ≤ d := fun a p hp => h2p_bd T hTmem a p hp
        have hGstar : ∀ c : ℕ, 3 ≤ c → ∀ v : {w // w ∈ T.vertices},
            IsSource T.induced v → degla T.induced v c < s := by
          intro c hc v hv
          by_contra hge
          exact hs_bd c hc T hTmem ⟨hc, v, hv, by omega⟩
        let secFin (o w : {v // v ∈ T.vertices}) : Finset {v // v ∈ T.vertices} :=
          Finset.univ.filter (· ∈ hT.sector o w)
        -- Count sources in `T.induced`:
        let allSrc :=
          (Finset.univ : Finset {v // v ∈ T.vertices}).filter (fun v => IsSource T.induced v)
        by_cases hsrc_le1 : allSrc.card ≤ 1
        · -- Subcase 2a: `≤ 1` source → `HasMatchingSplitLe T.induced k`, contradiction!
          exfalso; apply hTsplit
          by_cases hsrc0 : allSrc.card = 0
          · -- 0 sources: `T.induced` has max degree `≤ 2`, so `|V| ≤ D + 1 ≤ k`!
            have hdeg2 : ∀ v : {w // w ∈ T.vertices}, T.induced.degree v ≤ 2 := fun v => by
              by_contra hgt
              have hmem : v ∈ allSrc :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [IsSource_def]; omega⟩
              have := Finset.card_pos.mpr ⟨v, hmem⟩; omega
            have hcard_le : Fintype.card {v // v ∈ T.vertices} ≤ D + 1 := by
              by_cases hsub : Subsingleton {v // v ∈ T.vertices}
              · have := Fintype.card_le_one_iff_subsingleton.mpr hsub; omega
              · have : Nontrivial {v // v ∈ T.vertices} := not_subsingleton_iff_nontrivial.mp hsub
                obtain ⟨r, hr⟩ := hT.exists_vert_degree_one_of_nontrivial
                have hinj : Function.Injective (fun v : {w // w ∈ T.vertices} =>
                    (⟨T.induced.dist r v, by have := hD T hTmem r v; omega⟩ : Fin (D + 1))) := by
                  have hstep : ∀ n : ℕ, ∀ u v : {w // w ∈ T.vertices},
                      T.induced.dist r u = n → T.induced.dist r v = n → u = v := by
                    intro n
                    induction n with
                    | zero =>
                      intro u v hu hv
                      have h1 := (hT.connected.dist_eq_zero_iff.mp hu).symm
                      have h2 := (hT.connected.dist_eq_zero_iff.mp hv).symm
                      exact h1.trans h2.symm
                    | succ n ih =>
                      intro u v hu hv
                      have hu_ne : u ≠ r := fun h => by subst h; simp at hu
                      have hv_ne : v ≠ r := fun h => by subst h; simp at hv
                      have hpu : T.induced.dist r (hT.treeParent r u) = n := by
                        have := hT.vertexLength_treeParent_add_one hu_ne
                        rw [SimpleGraph.vertexLength_def,
                          SimpleGraph.vertexLength_def] at this; omega
                      have hpv : T.induced.dist r (hT.treeParent r v) = n := by
                        have := hT.vertexLength_treeParent_add_one hv_ne
                        rw [SimpleGraph.vertexLength_def,
                          SimpleGraph.vertexLength_def] at this; omega
                      have hp_eq : hT.treeParent r u = hT.treeParent r v := ih _ _ hpu hpv
                      set p := hT.treeParent r u
                      have hc_card : (hT.childrenFinset r p).card ≤ 1 := by
                        by_cases hpr : p = r
                        · rw [hpr]
                          have hsub_c : hT.childrenFinset r r ⊆ T.induced.neighborFinset r :=
                            fun c hc =>
                              (SimpleGraph.mem_neighborFinset ..).mpr
                                ((SimpleGraph.IsTree.mem_childrenFinset_iff hT).mp hc).adj
                          have := Finset.card_le_card hsub_c
                          rw [SimpleGraph.card_neighborFinset_eq_degree, hr] at this; exact this
                        · have hdc := degree_eq_card_children_add_one hT r hpr
                          have hd2 := hdeg2 p; omega
                      have hu_mem : u ∈ hT.childrenFinset r p :=
                        (SimpleGraph.IsTree.mem_childrenFinset_iff hT).mpr
                          (hT.isChild_treeParent hu_ne)
                      have hv_mem : v ∈ hT.childrenFinset r p := by
                        rw [hp_eq]
                        exact (SimpleGraph.IsTree.mem_childrenFinset_iff hT).mpr
                          (hT.isChild_treeParent hv_ne)
                      have hcard1 : (hT.childrenFinset r p).card = 1 :=
                        le_antisymm hc_card (Finset.card_pos.mpr ⟨u, hu_mem⟩)
                      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard1
                      rw [hc, Finset.mem_singleton] at hu_mem hv_mem
                      exact hu_mem.trans hv_mem.symm
                  intro u v heq
                  exact hstep (T.induced.dist r u) u v rfl (congrArg Fin.val heq).symm
                have hle := Fintype.card_le_of_injective _ hinj
                rwa [Fintype.card_fin] at hle
            refine ⟨Finset.univ, ?_, fun ⟨v, hv⟩ => absurd (Finset.mem_univ v) hv⟩
            rw [Finset.card_univ]
            have h1 : 1 ≤ B * (d * d) + 1 := by omega
            have h2 : 1 ≤ d * d * s + 1 := by omega
            have hDk : D + 1 ≤ k := by
              calc D + 1 = (D + 1) * 1 * 1 := by ring
                _ ≤ (D + 1) * (B * (d * d) + 1) * (d * d * s + 1) :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
                _ ≤ k := by dsimp only [k]; omega
            omega
          · -- Exactly 1 source `r`: every neighbour `w` of `r` is a ray neighbour of length `≤ d`!
            have hcard1 : allSrc.card = 1 := by omega
            obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard1
            have hr_src : IsSource T.induced r := by
              have : r ∈ allSrc := by rw [hr_eq]; exact Finset.mem_singleton_self r
              exact (Finset.mem_filter.mp this).2
            have hother_deg : ∀ x : {v // v ∈ T.vertices}, x ≠ r → T.induced.degree x ≤ 2 :=
              fun x hxr => by
                by_contra hgt
                have hx_mem : x ∈ allSrc :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [IsSource_def]; omega⟩
                rw [hr_eq, Finset.mem_singleton] at hx_mem
                exact hxr hx_mem
            let longNbrs := (T.induced.neighborFinset r).filter fun w => 3 ≤ (secFin r w).card
            let S : Finset {v // v ∈ T.vertices} := insert r (longNbrs.biUnion fun w => secFin r w)
            have hnbr_len : ∀ w ∈ T.induced.neighborFinset r,
                (secFin r w).card ≤ d ∧ IsRayNbrLen T.induced r w (secFin r w).card := by
              intro w hw
              have hrw : T.induced.Adj r w := (SimpleGraph.mem_neighborFinset ..).mp hw
              have hsec_deg : ∀ x ∈ hT.sector r w, T.induced.degree x ≤ 2 := fun x hx =>
                hother_deg x (fun h => hT.notMem_sector_of_isChild
                  ⟨hrw, hT.isAncestor_root r w⟩ (h ▸ hx))
              have hray := (isRayNbrLen_iff_sector hT hr_src hrw _).mpr ⟨hsec_deg, rfl⟩
              have hle : (secFin r w).card ≤ d := by
                rcases hray.2 with ⟨ℓ, q, hqr, _⟩; exact hG2p _ q hqr.1
              exact ⟨hle, hray⟩
            have hlong_card : longNbrs.card ≤ d * s := by
              have hsub : longNbrs ⊆ (Finset.range (d + 1)).biUnion fun c =>
                  if 3 ≤ c then rayNbrsLen T.induced r c else ∅ := by
                intro w hw
                simp only [longNbrs, Finset.mem_filter] at hw
                rcases hnbr_len w hw.1 with ⟨hle, hray⟩
                rw [Finset.mem_biUnion]
                refine ⟨(secFin r w).card, Finset.mem_range.mpr (by omega), ?_⟩
                simp only [hw.2, ↓reduceIte, mem_rayNbrsLen_iff]
                exact hray
              calc longNbrs.card
                  ≤ ((Finset.range (d + 1)).biUnion fun c =>
                      if 3 ≤ c then rayNbrsLen T.induced r c else ∅).card :=
                        Finset.card_le_card hsub
                _ ≤ ∑ c ∈ Finset.range (d + 1),
                      (if 3 ≤ c then rayNbrsLen T.induced r c else ∅).card := Finset.card_biUnion_le
                _ ≤ ∑ c ∈ Finset.range (d + 1), if 3 ≤ c then s else 0 := by
                    refine Finset.sum_le_sum fun c _ => ?_
                    split_ifs with hc
                    · exact Nat.le_of_lt (hGstar c hc r hr_src)
                    · simp
                _ ≤ d * s := by
                    have hsum_le : (∑ c ∈ Finset.range (d + 1), if 3 ≤ c then s else 0) ≤
                        ∑ _ ∈ Finset.range d, s := by
                      cases d with
                      | zero => omega
                      | succ d' =>
                        rw [Finset.sum_range_succ']
                        simp only [show ¬(3 ≤ 0) by omega, ↓reduceIte, add_zero]
                        refine Finset.sum_le_sum fun c _ => ?_
                        split_ifs <;> omega
                    simpa [Finset.sum_const, smul_eq_mul] using hsum_le
            have hS_card : S.card ≤ k := by
              have h1 : S.card ≤ 1 + (longNbrs.biUnion fun w => secFin r w).card := by
                have := Finset.card_insert_le r (longNbrs.biUnion fun w => secFin r w)
                dsimp only [S]; omega
              have h2 : (longNbrs.biUnion fun w => secFin r w).card ≤ longNbrs.card * d := by
                calc _ ≤ ∑ w ∈ longNbrs, (secFin r w).card := Finset.card_biUnion_le
                  _ ≤ ∑ _ ∈ longNbrs, d := Finset.sum_le_sum fun w hw =>
                      (hnbr_len w (Finset.mem_filter.mp hw).1).1
                  _ = longNbrs.card * d := by simp
              have h3 : 1 + d * s * d ≤ k := by
                have hA : 1 ≤ (D + 1) * (B * (d * d) + 1) :=
                  Nat.mul_pos (by omega) (by omega)
                calc 1 + d * s * d = 1 * (d * d * s + 1) := by ring
                  _ ≤ (D + 1) * (B * (d * d) + 1) * (d * d * s + 1) :=
                      Nat.mul_le_mul_right _ hA
                  _ ≤ k := by dsimp only [k]; omega
              nlinarith
            have hS_split : IsSplittingSet T.induced (S : Set {v // v ∈ T.vertices}) := by
              rintro ⟨v, hv⟩ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h1 h2
              apply Subtype.ext; dsimp only
              have hv_ne : v ≠ r := fun h => hv (by simp [S, h])
              obtain ⟨w, ⟨hrw, hvw⟩, _⟩ := (hT.mem_sector_ne_iff_existsUnique_child
                (o := r) (u := r) (v := v)).mp ⟨hT.isAncestor_root r v, hv_ne⟩
              have hw_not_long : w ∉ longNbrs := fun hwl =>
                hv (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
                  ⟨w, hwl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩))
              have hsec_le2 : (secFin r w).card ≤ 2 := by
                by_contra hge3
                exact hw_not_long (Finset.mem_filter.mpr
                  ⟨(SimpleGraph.mem_neighborFinset ..).mpr hrw.adj, by omega⟩)
              have hu_in : ∀ u : {z // z ∈ T.vertices},
                  u ∉ (S : Set {z // z ∈ T.vertices}) → T.induced.Adj v u → u ∈ hT.sector r w := by
                intro u hu hvu
                have hu_ne : u ≠ r := fun h => hu (by simp [S, h])
                rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hvu with hvc | hcv
                · exact hT.isAncestor_trans hvw hvc.isAncestor
                · rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hv_ne).mp hvw with
                    hvw_eq | ha
                  · exfalso
                    have hpr : hT.treeParent r v = r :=
                      hT.isAncestor_treeParent_of_isChild (hvw_eq ▸ hrw)
                    exact hu_ne (((hT.treeParent_eq_iff hv_ne).mpr hcv).symm.trans hpr)
                  · rwa [hT.isAncestor_treeParent_of_isChild hcv] at ha
              have h1_in := hu_in u₁ hu₁ h1
              have h2_in := hu_in u₂ hu₂ h2
              have hv_ne_u1 : v ≠ u₁ := T.induced.ne_of_adj h1
              have hv_ne_u2 : v ≠ u₂ := T.induced.ne_of_adj h2
              by_contra hne
              have hsub : ({v, u₁, u₂} : Finset {z // z ∈ T.vertices}) ⊆ secFin r w := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rcases hz with rfl | rfl | rfl <;> assumption
              have h3 := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem (by simp [hv_ne_u1, hv_ne_u2]),
                Finset.card_pair hne] at h3
              omega
            exact ⟨S, hS_card, hS_split⟩
        · -- Subcase 2b: `≥ 2` sources! Pick a source `r` as root!
          obtain ⟨r, hr_mem, u₀, hu₀_mem, hru₀⟩ :=
            Finset.one_lt_card.mp (by omega : 1 < allSrc.card)
          have hr_src : IsSource T.induced r := (Finset.mem_filter.mp hr_mem).2
          have hu₀_src : IsSource T.induced u₀ := (Finset.mem_filter.mp hu₀_mem).2
          let F : Finset {v // v ∈ T.vertices} := Finset.univ.filter fun v =>
            v ≠ r ∧ IsSource T.induced v ∧
              ∀ c ∈ hT.childrenFinset r v, ∀ x ∈ hT.sector r c, T.induced.degree x ≤ 2
          have hF_fork : ∀ v ∈ F, IsFork T.induced v := by
            intro v hv
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            rcases hv with ⟨hvr, hv_src, hv_ch⟩
            refine ⟨hv_src, ?_⟩
            rw [degnl_eq_card_filter]
            have hset : (T.induced.neighborFinset v).filter (fun w => ¬IsRayNbr T.induced v w) =
                {hT.treeParent r v} := by
              ext w
              simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
              constructor
              · rintro ⟨hvw, hnr⟩
                rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hvw with hvc | hcv
                · exfalso
                  obtain ⟨x, hx, hx_src⟩ := (not_isRayNbr_iff_exists_source hT hv_src hvw).mp hnr
                  rw [sector_eq_sector_of_isChild hT hvc] at hx
                  have hle2 := hv_ch w ((SimpleGraph.IsTree.mem_childrenFinset_iff hT).mpr hvc) x hx
                  simp only [IsSource_def] at hx_src; omega
                · exact ((hT.treeParent_eq_iff hvr).mpr hcv).symm
              · rintro rfl
                have hpar := hT.isChild_treeParent (o := r) hvr
                refine ⟨hpar.adj.symm,
                  (not_isRayNbr_iff_exists_source hT hv_src hpar.adj.symm).mpr ⟨r, ?_, hr_src⟩⟩
                rw [SimpleGraph.IsTree.mem_sector_iff,
                  SimpleGraph.IsTree.isAncestor_iff_dist_add_dist_eq]
                have h1 := hpar.vertexLength_eq
                rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at h1
                rw [SimpleGraph.dist_eq_one_iff_adj.mpr hpar.adj.symm,
                  SimpleGraph.dist_comm (u := hT.treeParent r v), SimpleGraph.dist_comm (u := v)]
                omega
            rw [hset, Finset.card_singleton]
          have hF_indep : (F : Set {v // v ∈ T.vertices}).Pairwise (fun u v => ¬T.induced.Adj u v)
            := by
            intro u hu v hv _ hadj
            simp only [Finset.mem_coe, F, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
            rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with huv | hvu
            · have hle2 := hu.2.2 v ((SimpleGraph.IsTree.mem_childrenFinset_iff hT).mpr huv) v
                (hT.self_mem_sector r v)
              have := hv.2.1; simp only [IsSource_def] at this; omega
            · have hle2 := hv.2.2 u ((SimpleGraph.IsTree.mem_childrenFinset_iff hT).mpr hvu) u
                (hT.self_mem_sector r u)
              have := hu.2.1; simp only [IsSource_def] at this; omega
          by_cases hF_big : (B - 1) * (d * d) < F.card
          · obtain ⟨a, b, ha1, _, hb1, _, hfn⟩ :=
              exists_forkNumGe_of_indep_forks hd hB hG2p F hF_fork hF_indep hF_big
            exact ⟨a, b, ha1, hb1, T, hTmem, hfn⟩
          · exfalso; apply hTsplit
            have hex_desc_F : ∀ u : {v // v ∈ T.vertices},
                u ≠ r → IsSource T.induced u → ∃ v ∈ F, hT.IsAncestor r u v := by
              intro u hur hu_src
              let U := Finset.univ.filter fun z => z ∈ hT.sector r u ∧ IsSource T.induced z
              have hUne : U.Nonempty :=
                ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT.self_mem_sector r u, hu_src⟩⟩
              obtain ⟨v, hv_mem, hv_max⟩ :=
                Finset.exists_max_image U (fun z => T.induced.dist r z) hUne
              simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
              refine ⟨v, ?_, hv_mem.1⟩
              simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨fun h => by
                  subst h
                  exact hur (hT.isAncestor_root_iff.mp hv_mem.1),
                hv_mem.2, fun c hc x hx => ?_⟩
              rw [SimpleGraph.IsTree.mem_childrenFinset_iff] at hc
              by_contra hgt
              have hx_src : IsSource T.induced x := by simp only [IsSource_def]; omega
              have hx_in : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hT.isAncestor_trans hv_mem.1 (hT.isAncestor_trans hc.isAncestor hx), hx_src⟩
              have hle := hv_max x hx_in
              have h1 := hT.vertexLength_le_of_isAncestor hx
              have h2 := hc.vertexLength_eq
              rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at h1 h2
              omega
            have hF_ne : F.Nonempty := by
              obtain ⟨v, hvF, _⟩ := hex_desc_F u₀ hru₀.symm hu₀_src
              exact ⟨v, hvF⟩
            let T' : Finset {v // v ∈ T.vertices} := F.biUnion (fun v => hT.ancestorFinset r v)
            have hT'_src : ∀ u : {v // v ∈ T.vertices}, IsSource T.induced u → u ∈ T' := by
              intro u hu
              by_cases hur : u = r
              · obtain ⟨v, hvF⟩ := hF_ne
                rw [hur]
                exact Finset.mem_biUnion.mpr ⟨v, hvF, (hT.mem_ancestorFinset_iff).mpr
                  (hT.isAncestor_root r v)⟩
              · obtain ⟨v, hvF, huv⟩ := hex_desc_F u hur hu
                exact Finset.mem_biUnion.mpr ⟨v, hvF, (hT.mem_ancestorFinset_iff).mpr huv⟩
            have hT'_anc : ∀ u ∈ T', ∀ a : {v // v ∈ T.vertices},
                hT.IsAncestor r a u → a ∈ T' := by
              intro u hu a hau
              rcases Finset.mem_biUnion.mp hu with ⟨v, hvF, huv⟩
              rw [hT.mem_ancestorFinset_iff] at huv
              exact Finset.mem_biUnion.mpr ⟨v, hvF, (hT.mem_ancestorFinset_iff).mpr
                (hT.isAncestor_trans hau huv)⟩
            have hT'_card : T'.card ≤ (D + 1) * F.card := by
              calc T'.card ≤ ∑ v ∈ F, (hT.ancestorFinset r v).card := Finset.card_biUnion_le
                _ ≤ ∑ _ ∈ F, (D + 1) := Finset.sum_le_sum fun v _ => by
                    rw [hT.card_ancestorFinset, SimpleGraph.vertexLength_def]
                    have := hD T hTmem r v; omega
                _ = (D + 1) * F.card := by simp [mul_comm]
            have hchild_off : ∀ u ∈ T', ∀ w : {v // v ∈ T.vertices}, hT.IsChild r u w → w ∉ T' →
                IsSource T.induced u ∧ IsRayNbrLen T.induced u w (secFin r w).card ∧
                  (secFin r w).card ≤ d := by
              intro u hu w huw hw_not
              have hu_src : IsSource T.induced u := by
                by_cases hur : u = r
                · exact hur ▸ hr_src
                · by_cases huF : u ∈ F
                  · exact (Finset.mem_filter.mp huF).2.2.1
                  · rcases Finset.mem_biUnion.mp hu with ⟨v, hvF, huv⟩
                    rw [hT.mem_ancestorFinset_iff] at huv
                    have huv_ne : v ≠ u := fun h => huF (h ▸ hvF)
                    obtain ⟨c', ⟨huc', hvc'⟩, _⟩ :=
                      (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := u) (v := v)).mp
                        ⟨huv, huv_ne⟩
                    have hc'_in : c' ∈ T' := Finset.mem_biUnion.mpr
                      ⟨v, hvF, (hT.mem_ancestorFinset_iff).mpr hvc'⟩
                    have hwc' : w ≠ c' := fun h => hw_not (h ▸ hc'_in)
                    have hdc := degree_eq_card_children_add_one hT r hur
                    have hsub : ({w,
                      c'} : Finset {v // v ∈ T.vertices}) ⊆ hT.childrenFinset r u := by
                      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                      rw [SimpleGraph.IsTree.mem_childrenFinset_iff]
                      rcases hz with rfl | rfl <;> assumption
                    have h2 := Finset.card_le_card hsub
                    rw [Finset.card_pair hwc'] at h2
                    simp only [IsSource_def]; omega
              have hsec_deg : ∀ x ∈ hT.sector u w, T.induced.degree x ≤ 2 := fun x hx => by
                rw [sector_eq_sector_of_isChild hT huw] at hx
                by_contra hgt
                have hx_in : x ∈ T' := hT'_src x (by simp only [IsSource_def]; omega)
                exact hw_not (hT'_anc x hx_in w hx)
              have hsec_eq : hT.sector u w = hT.sector r w := sector_eq_sector_of_isChild hT huw
              have hray : IsRayNbrLen T.induced u w (secFin r w).card := by
                rw [isRayNbrLen_iff_sector hT hu_src huw.adj]
                refine ⟨hsec_deg, ?_⟩
                simp only [secFin, hsec_eq]
              have hle : (secFin r w).card ≤ d := by
                rcases hray.2 with ⟨ℓ, q, hqr, _⟩; exact hG2p _ q hqr.1
              exact ⟨hu_src, hray, hle⟩
            let longOff (u : {v // v ∈ T.vertices}) : Finset {v // v ∈ T.vertices} :=
              (hT.childrenFinset r u).filter fun w => w ∉ T' ∧ 3 ≤ (secFin r w).card
            let S : Finset {v // v ∈ T.vertices} := T' ∪
              T'.biUnion fun u => (longOff u).biUnion fun w => secFin r w
            have hS_card : S.card ≤ k := by
              have hlong_u : ∀ u ∈ T', (longOff u).card ≤ d * s := by
                intro u hu
                by_cases hu_ne : (longOff u).Nonempty
                · obtain ⟨w₀, hw₀⟩ := hu_ne
                  have hw₀' := Finset.mem_filter.mp hw₀
                  have hu_src := (hchild_off u hu w₀
                    ((SimpleGraph.IsTree.mem_childrenFinset_iff hT).mp hw₀'.1) hw₀'.2.1).1
                  have hsub : longOff u ⊆ (Finset.range (d + 1)).biUnion fun c =>
                      if 3 ≤ c then rayNbrsLen T.induced u c else ∅ := by
                    intro w hw
                    have hw' := Finset.mem_filter.mp hw
                    obtain ⟨_, hray, hle⟩ := hchild_off u hu w
                      ((SimpleGraph.IsTree.mem_childrenFinset_iff hT).mp hw'.1) hw'.2.1
                    rw [Finset.mem_biUnion]
                    refine ⟨(secFin r w).card, Finset.mem_range.mpr (by omega), ?_⟩
                    simp only [hw'.2.2, ↓reduceIte, mem_rayNbrsLen_iff]; exact hray
                  calc (longOff u).card
                      ≤ ((Finset.range (d + 1)).biUnion fun c =>
                          if 3 ≤ c then rayNbrsLen T.induced u c else ∅).card :=
                        Finset.card_le_card hsub
                    _ ≤ ∑ c ∈ Finset.range (d + 1),
                          (if 3 ≤ c then rayNbrsLen T.induced u c else ∅).card :=
                        Finset.card_biUnion_le
                    _ ≤ ∑ c ∈ Finset.range (d + 1), if 3 ≤ c then s else 0 := by
                        refine Finset.sum_le_sum fun c _ => ?_
                        split_ifs with hc
                        · exact Nat.le_of_lt (hGstar c hc u hu_src)
                        · simp
                    _ ≤ d * s := by
                        cases d with
                        | zero => omega
                        | succ d' =>
                          rw [Finset.sum_range_succ']
                          simp only [show ¬(3 ≤ 0) by omega, ↓reduceIte, add_zero]
                          calc _ ≤ ∑ _ ∈ Finset.range (d' + 1), s :=
                                Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
                            _ = (d' + 1) * s := by simp
                · rw [Finset.not_nonempty_iff_eq_empty.mp hu_ne]; simp
              have hbi_u : ∀ u ∈ T',
                  ((longOff u).biUnion fun w => secFin r w).card ≤ d * d * s := by
                intro u hu
                calc _ ≤ ∑ w ∈ longOff u, (secFin r w).card := Finset.card_biUnion_le
                  _ ≤ ∑ _ ∈ longOff u, d := Finset.sum_le_sum fun w hw => by
                      have hw' := Finset.mem_filter.mp hw
                      exact (hchild_off u hu w
                        ((SimpleGraph.IsTree.mem_childrenFinset_iff hT).mp hw'.1) hw'.2.1).2.2
                  _ = (longOff u).card * d := by simp
                  _ ≤ (d * s) * d := Nat.mul_le_mul_right d (hlong_u u hu)
                  _ = d * d * s := by ring
              have hS1 : S.card ≤ T'.card + T'.card * (d * d * s) := by
                calc S.card ≤ T'.card + (T'.biUnion fun u =>
                      (longOff u).biUnion fun w => secFin r w).card :=
                      Finset.card_union_le _ _
                  _ ≤ T'.card + ∑ u ∈ T',
                        ((longOff u).biUnion fun w => secFin r w).card :=
                      Nat.add_le_add_left Finset.card_biUnion_le _
                  _ ≤ T'.card + ∑ _ ∈ T', (d * d * s) :=
                      Nat.add_le_add_left (Finset.sum_le_sum hbi_u) _
                  _ = T'.card + T'.card * (d * d * s) := by simp
              have hF_le : F.card ≤ B * (d * d) + 1 := by
                have hB1 : (B - 1) * (d * d) ≤ B * (d * d) :=
                  Nat.mul_le_mul_right _ (Nat.sub_le B 1)
                omega
              have hT'_le : T'.card ≤ (D + 1) * (B * (d * d) + 1) :=
                hT'_card.trans (Nat.mul_le_mul_left _ hF_le)
              calc S.card ≤ T'.card * (d * d * s + 1) := by linarith
                _ ≤ (D + 1) * (B * (d * d) + 1) * (d * d * s + 1) :=
                    Nat.mul_le_mul_right _ hT'_le
                _ ≤ k := by dsimp only [k]; omega
            have hS_split : IsSplittingSet T.induced (S : Set {v // v ∈ T.vertices}) := by
              have hbound : ∀ v : {w // w ∈ T.vertices}, v ∉ T' →
                  ∃ u ∈ T', ∃ w : {z // z ∈ T.vertices},
                    hT.IsChild r u w ∧ w ∉ T' ∧ v ∈ hT.sector r w := by
                intro v hv
                have hgo : ∀ m : ℕ, ∀ z : {w // w ∈ T.vertices}, T.induced.dist r z = m → z ∉ T' →
                    ∃ u ∈ T', ∃ w : {y // y ∈ T.vertices},
                      hT.IsChild r u w ∧ w ∉ T' ∧ z ∈ hT.sector r w := by
                  intro m
                  induction m with
                  | zero =>
                    intro z hz hzn
                    have hzr : z = r := (hT.connected.dist_eq_zero_iff.mp hz).symm
                    exact absurd (hzr ▸ hT'_src r hr_src) hzn
                  | succ m ih =>
                    intro z hz hzn
                    have hzr : z ≠ r := fun h => by subst h; simp at hz
                    set p := hT.treeParent r z
                    have hpz := hT.isChild_treeParent (o := r) hzr
                    by_cases hpT : p ∈ T'
                    · exact ⟨p, hpT, z, hpz, hzn, hT.self_mem_sector r z⟩
                    · have hpd : T.induced.dist r p = m := by
                        have := hT.vertexLength_treeParent_add_one hzr
                        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this
                        change T.induced.dist r p + 1 = T.induced.dist r z at this; omega
                      obtain ⟨u, huT, w, huw, hw_not, hpw⟩ := ih p hpd hpT
                      exact ⟨u, huT, w, huw, hw_not, hT.isAncestor_trans hpw hpz.isAncestor⟩
                exact hgo (T.induced.dist r v) v rfl hv
              rintro ⟨v, hv⟩ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h1 h2
              apply Subtype.ext; dsimp only
              have hvT : v ∉ T' := fun h => hv (Finset.mem_union_left _ h)
              obtain ⟨u, huT, w, huw, hw_not, hvw⟩ := hbound v hvT
              have hw_not_long : w ∉ longOff u := fun hwl =>
                hv (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                  ⟨u, huT, Finset.mem_biUnion.mpr
                    ⟨w, hwl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩⟩))
              have hsec_le2 : (secFin r w).card ≤ 2 := by
                by_contra hge3
                exact hw_not_long (Finset.mem_filter.mpr
                  ⟨(SimpleGraph.IsTree.mem_childrenFinset_iff hT).mpr huw, hw_not, by omega⟩)
              have hu_in : ∀ z : {y // y ∈ T.vertices},
                  z ∉ (S : Set {y // y ∈ T.vertices}) → T.induced.Adj v z → z ∈ hT.sector r w := by
                intro z hz hvz
                have hzT : z ∉ T' := fun h => hz (Finset.mem_union_left _ h)
                have hvr : v ≠ r := fun h => hvT (h ▸ hT'_src r hr_src)
                rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hvz with hvc | hcv
                · exact hT.isAncestor_trans hvw hvc.isAncestor
                · rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hvr).mp hvw with hvw_eq | ha
                  · exfalso
                    have hpu : hT.treeParent r v = u :=
                      hT.isAncestor_treeParent_of_isChild (hvw_eq ▸ huw)
                    have hzu : z = u := ((hT.treeParent_eq_iff hvr).mpr hcv).symm.trans hpu
                    exact hzT (hzu ▸ huT)
                  · rwa [hT.isAncestor_treeParent_of_isChild hcv] at ha
              have h1_in := hu_in u₁ hu₁ h1
              have h2_in := hu_in u₂ hu₂ h2
              have hv_ne_u1 : v ≠ u₁ := T.induced.ne_of_adj h1
              have hv_ne_u2 : v ≠ u₂ := T.induced.ne_of_adj h2
              by_contra hne
              have hsub : ({v, u₁, u₂} : Finset {y // y ∈ T.vertices}) ⊆ secFin r w := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rcases hz with rfl | rfl | rfl <;> assumption
              have h3 := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem (by simp [hv_ne_u1, hv_ne_u2]),
                Finset.card_pair hne] at h3
              omega
            exact ⟨S, hS_card, hS_split⟩
    · -- **Case 1: Unbounded diameter**.
      by_cases hhal : UnboundedHalNumber 𝒯
      · exact Or.inr (Or.inr hhal)
      · left -- Prove `UnboundedForkNumber 𝒯`!
        have hno_hal_d : ∃ h : ℕ, ∀ T ∈ 𝒯, ∀ L : ℕ, h < L →
            ∀ x : Fin (L + 1) → {w // w ∈ T.vertices}, ¬IsHalGadget T.induced d L x := by
          simp only [UnboundedHalNumber_def] at hhal
          push Not at hhal
          obtain ⟨B₀, _, hB₀⟩ := hhal d hd
          refine ⟨B₀, fun T hTmem L hL x hx => hB₀ T hTmem ⟨L, by omega, x, hx⟩⟩
        rcases hno_hal_d with ⟨h, hnoHal⟩
        intro B hB
        set M := (B - 1) * (d * d) + 1
        set K := (h + 2) * M
        push Not at hdiam
        obtain ⟨T, hTmem, u₀, u₁, hdist⟩ := hdiam K
        have hT : T.induced.IsTree := h𝒯.2 T hTmem
        let p := hT.uniquePath u₀ u₁
        have hp := hT.uniquePath_isPath u₀ u₁
        have hplen : K ≤ p.length := by
          rw [hT.uniquePath_length_eq_dist]; omega
        obtain ⟨F, hF_card, hF_fork, hF_indep⟩ := exists_indep_forks_of_long_path hT
          (fun a q hq => h2p_bd T hTmem a q hq) (hnoHal T hTmem) p hp hplen
        obtain ⟨a, b, ha1, _, hb1, _, hfn⟩ :=
          exists_forkNumGe_of_indep_forks hd hB
            (fun a q hq => h2p_bd T hTmem a q hq) F hF_fork hF_indep (by omega)
        exact ⟨a, b, ha1, hb1, T, hTmem, hfn⟩
  · -- Unbounded `2`-paths ⇒ `UnboundedHalNumber 𝒯` (with order `d = 1`)!
    right; right
    refine ⟨1, le_rfl, fun B hB => ?_⟩
    simp only [HasBoundedTwoPaths_def] at h2p
    push Not at h2p
    obtain ⟨T, hTmem, u, v, a, p, ⟨hp, hlen, _, _, _, hinner⟩, hgt⟩ := h2p B hB
    refine ⟨T, hTmem, a, by omega, fun i : Fin (a + 1) => p.getVert i.1, ?_, ?_, ?_⟩
    · intro i j heq
      dsimp only at heq
      have hnd := hp.support_nodup
      have hi' : i.1 < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
      have hj' : j.1 < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
      have h1 := SimpleGraph.Walk.getVert_eq_support_getElem p (by omega : i.1 ≤ p.length)
      have h2 := SimpleGraph.Walk.getVert_eq_support_getElem p (by omega : j.1 ≤ p.length)
      have helem : p.support[i.1]'hi' = p.support[j.1]'hj' := by rw [← h1, ← h2, heq]
      exact Fin.ext (hnd.getElem_inj_iff.mp helem)
    · intro i; exact p.adj_getVert_succ (by omega : i.1 < p.length)
    · intro i hi0 hia; exact Or.inl (hinner i.1 hi0 hia)

end NonMatchSplitTrees

end Papers.arxiv_2301_01696
