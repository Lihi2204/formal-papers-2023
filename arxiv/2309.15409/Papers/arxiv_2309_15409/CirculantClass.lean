module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Henning, Sandi Klavžar, Elżbieta
   Kleszcz, Monika Pilśniak, "The Sierpi\'{n}ski Domination Number", arXiv:2309.15409,
   https://arxiv.org/abs/2309.15409. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_15409.CycleModOne
public import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# Circulant Family in $\mathcal{H}_k$ (`arXiv:2309.15409`, `main.tex:242`)

This module formalizes the circulant-graph membership claim from Section 3.1 (`main.tex:242`) of
Michael A. Henning, Sandi Klavžar, Elżbieta Kleszcz, and Monika Pilśniak,
*The Sierpiński Domination Number* (`arXiv:2309.15409v1`):

* `circulantGraph_inClassHk`: for all $k \ge 1$ and $p \ge 1$, the circulant graph
  $C_{k(2p+1)+1}\langle [p] \rangle$ on Mathlib's canonical `SimpleGraph.circulantGraph` belongs
  to $\mathcal{H}_k$.
* `circulantGraph_three_mul_add_one_singleton_inClassHk`: specialization to $p = 1$,
  $C_{3k+1}\langle \{1\} \rangle \in \mathcal{H}_k$.
* `upperSierpinskiDominationNumber_cycleGraph_circulant`: resulting upper Sierpiński domination
  number $\Gamma_{\mathrm{S}}(C_n, C_{k(2p+1)+1}\langle [p] \rangle) = kn + \lceil n / 3 \rceil$.
-/

public section

namespace Papers.arxiv_2309_15409

open SimpleGraph

private lemma card_closedNeighborFinset_circulant_interval {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p)
    (v : Fin (k * (2 * p + 1) + 1)) :
    ((SimpleGraph.circulantGraph
      {d : Fin (k * (2 * p + 1) + 1) | 1 ≤ d.val ∧ d.val ≤ p}).closedNeighborFinset v).card ≤
      2 * p + 1 := by
  let n := k * (2 * p + 1) + 1
  have : NeZero n := ⟨by dsimp [n]; omega⟩
  have hn_pos : 2 * p + 1 < n := by
    have : 2 * p + 1 ≤ k * (2 * p + 1) := Nat.le_mul_of_pos_left (2 * p + 1) hk
    dsimp [n]
    omega
  let H := SimpleGraph.circulantGraph {d : Fin n | 1 ≤ d.val ∧ d.val ≤ p}
  have hsub : H.closedNeighborFinset v ⊆
      (Finset.range (2 * p + 1)).image fun t ↦ v + Fin.ofNat n t - Fin.ofNat n p := by
    intro w hw
    rw [mem_closedNeighborFinset] at hw
    rcases hw with hwv | hadj
    · subst hwv
      refine Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr (by omega), ?_⟩
      exact add_sub_cancel_right w (Fin.ofNat n p)
    · rw [SimpleGraph.circulantGraph_adj] at hadj
      rcases hadj with ⟨_, hmem⟩
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · let d := (v - w).val
        have hd_le : d ≤ p := h2
        refine Finset.mem_image.mpr ⟨p - d, Finset.mem_range.mpr (by omega), ?_⟩
        apply add_right_cancel (b := Fin.ofNat n p)
        rw [sub_add_cancel]
        have hv : v = w + (v - w) := (add_sub_cancel w v).symm
        conv_lhs => rw [hv, add_assoc]
        congr 1
        ext
        rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat]
        have hp_lt : p < n := by omega
        have hpd_lt : p - d < n := by omega
        change (d + (p - d) % n) % n = p % n
        rw [Nat.mod_eq_of_lt hpd_lt, Nat.add_sub_of_le hd_le]
      · let d := (w - v).val
        have hd_le : d ≤ p := h2
        refine Finset.mem_image.mpr ⟨p + d, Finset.mem_range.mpr (by omega), ?_⟩
        apply add_right_cancel (b := Fin.ofNat n p)
        rw [sub_add_cancel]
        have hw' : w = v + (w - v) := (add_sub_cancel v w).symm
        conv_rhs => rw [hw', add_assoc]
        congr 1
        ext
        rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat]
        have hp_lt : p < n := by omega
        have hpd_lt : p + d < n := by omega
        change (p + d) % n = (d + p % n) % n
        rw [Nat.mod_eq_of_lt hp_lt, Nat.mod_eq_of_lt hpd_lt, Nat.add_comm p d,
          Nat.mod_eq_of_lt (by omega)]
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (by simp)

private lemma card_le_circulant_mul_card {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p)
    {X D : Finset (Fin (k * (2 * p + 1) + 1))}
    (hD : (SimpleGraph.circulantGraph
      {d : Fin (k * (2 * p + 1) + 1) | 1 ≤ d.val ∧ d.val ≤ p}).IsSubsetDominatingSet
      (X : Set (Fin (k * (2 * p + 1) + 1))) (D : Set (Fin (k * (2 * p + 1) + 1)))) :
    X.card ≤ (2 * p + 1) * D.card := by
  let n := k * (2 * p + 1) + 1
  let H := SimpleGraph.circulantGraph {d : Fin n | 1 ≤ d.val ∧ d.val ≤ p}
  change H.IsSubsetDominatingSet (X : Set (Fin n)) (D : Set (Fin n)) at hD
  rw [isSubsetDominatingSet_iff] at hD
  have hsub : X ⊆ H.finsetClosedNeighborFinset D := by
    intro x hx
    rcases hD x hx with hxD | ⟨v, hvD, hadj⟩
    · exact (mem_finsetClosedNeighborFinset H D x).mpr (Or.inl hxD)
    · exact (mem_finsetClosedNeighborFinset H D x).mpr (Or.inr ⟨v, hvD, hadj⟩)
  refine (Finset.card_le_card hsub).trans ?_
  rw [finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
  refine Finset.card_biUnion_le.trans ?_
  calc
    ∑ v ∈ D, (H.closedNeighborFinset v).card ≤ ∑ _v ∈ D, (2 * p + 1) :=
      Finset.sum_le_sum fun v _ ↦ card_closedNeighborFinset_circulant_interval hk hp v
    _ = (2 * p + 1) * D.card := by simp [Nat.mul_comm]

private lemma circulant_interval_adj_of_dist {k p : ℕ}
    (x : Fin (k * (2 * p + 1) + 1)) {a b : ℕ}
    (ha : a < k * (2 * p + 1) + 1) (hb : b < k * (2 * p + 1) + 1)
    (hne : a ≠ b) (hdist : (a ≤ b ∧ b - a ≤ p) ∨ (b ≤ a ∧ a - b ≤ p)) :
    (SimpleGraph.circulantGraph
      {d : Fin (k * (2 * p + 1) + 1) | 1 ≤ d.val ∧ d.val ≤ p}).Adj
      (x + ⟨a, ha⟩) (x + ⟨b, hb⟩) := by
  let n := k * (2 * p + 1) + 1
  have hxne : x + ⟨a, ha⟩ ≠ x + ⟨b, hb⟩ := by
    intro h
    exact hne (congrArg Fin.val (add_left_cancel h))
  rw [SimpleGraph.circulantGraph_adj]
  refine ⟨hxne, ?_⟩
  rcases hdist with ⟨hab, hle⟩ | ⟨hba, hle⟩
  · right
    have hdiff : x + ⟨b, hb⟩ - (x + ⟨a, ha⟩) = ⟨b - a, by omega⟩ := by
      rw [add_sub_add_left_eq_sub]
      apply sub_eq_of_eq_add
      ext
      rw [Fin.val_add]
      dsimp
      have hlt : b - a + a < n := by dsimp [n]; omega
      rw [Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hab]
    change 1 ≤ (x + ⟨b, hb⟩ - (x + ⟨a, ha⟩)).val ∧
      (x + ⟨b, hb⟩ - (x + ⟨a, ha⟩)).val ≤ p
    rw [hdiff]
    dsimp
    exact ⟨by omega, hle⟩
  · left
    have hdiff : x + ⟨a, ha⟩ - (x + ⟨b, hb⟩) = ⟨a - b, by omega⟩ := by
      rw [add_sub_add_left_eq_sub]
      apply sub_eq_of_eq_add
      ext
      rw [Fin.val_add]
      dsimp
      have hlt : a - b + b < n := by dsimp [n]; omega
      rw [Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hba]
    change 1 ≤ (x + ⟨a, ha⟩ - (x + ⟨b, hb⟩)).val ∧
      (x + ⟨a, ha⟩ - (x + ⟨b, hb⟩)).val ≤ p
    rw [hdiff]
    dsimp
    exact ⟨by omega, hle⟩

private def stepCircFinset (k p : ℕ) (x : Fin (k * (2 * p + 1) + 1)) (a r : ℕ) :
    Finset (Fin (k * (2 * p + 1) + 1)) :=
  ((Finset.range r).filter fun j ↦ j * (2 * p + 1) + a < k * (2 * p + 1) + 1).attach.image
    fun ⟨j, hj⟩ ↦ x + ⟨j * (2 * p + 1) + a, (Finset.mem_filter.mp hj).2⟩

private lemma card_stepCircFinset_le (k p : ℕ) (x : Fin (k * (2 * p + 1) + 1)) (a r : ℕ) :
    (stepCircFinset k p x a r).card ≤ r := by
  unfold stepCircFinset
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_attach]
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma mem_stepCircFinset_of_lt {k p : ℕ} (x : Fin (k * (2 * p + 1) + 1)) {a r j : ℕ}
    (hj : j < r) (hlt : j * (2 * p + 1) + a < k * (2 * p + 1) + 1) :
    x + ⟨j * (2 * p + 1) + a, hlt⟩ ∈ stepCircFinset k p x a r := by
  unfold stepCircFinset
  have hmem : j ∈ (Finset.range r).filter fun j ↦
      j * (2 * p + 1) + a < k * (2 * p + 1) + 1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hlt⟩
  exact Finset.mem_image.mpr ⟨⟨j, hmem⟩, Finset.mem_attach _ _, rfl⟩

private lemma notMem_stepCircFinset_self {k p : ℕ} (x : Fin (k * (2 * p + 1) + 1))
    {a r : ℕ} (ha : 1 ≤ a) :
    x ∉ stepCircFinset k p x a r := by
  have : NeZero (k * (2 * p + 1) + 1) := ⟨by omega⟩
  unfold stepCircFinset
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨⟨j, hj⟩, _, hEq⟩
  have hzero : (⟨j * (2 * p + 1) + a, (Finset.mem_filter.mp hj).2⟩ :
      Fin (k * (2 * p + 1) + 1)) = 0 :=
    add_left_cancel (hEq.trans (add_zero x).symm)
  have hval : j * (2 * p + 1) + a = 0 := congrArg Fin.val hzero
  omega

private lemma exists_mem_or_adj_stepCircFinset {k p a r t : ℕ}
    (hr : ∀ j < r, j * (2 * p + 1) + a < k * (2 * p + 1) + 1)
    (x : Fin (k * (2 * p + 1) + 1)) (ht : t < k * (2 * p + 1) + 1)
    (hlo : a ≤ t + p) (hhi : t + (p + 1) ≤ r * (2 * p + 1) + a) :
    x + ⟨t, ht⟩ ∈ stepCircFinset k p x a r ∨
      ∃ u ∈ stepCircFinset k p x a r,
        (SimpleGraph.circulantGraph
          {d : Fin (k * (2 * p + 1) + 1) | 1 ≤ d.val ∧ d.val ≤ p}).Adj u (x + ⟨t, ht⟩) := by
  have hm : 0 < 2 * p + 1 := by omega
  let j := (t + p - a) / (2 * p + 1)
  have hj_mul : j * (2 * p + 1) ≤ t + p - a := Nat.div_mul_le_self (t + p - a) (2 * p + 1)
  have hlt_mul : t + p - a < j * (2 * p + 1) + (2 * p + 1) := Nat.lt_div_mul_add hm
  have hj : j < r := by
    rw [Nat.div_lt_iff_lt_mul hm]
    omega
  have hja : j * (2 * p + 1) + a < k * (2 * p + 1) + 1 := hr j hj
  have hmem : x + ⟨j * (2 * p + 1) + a, hja⟩ ∈ stepCircFinset k p x a r :=
    mem_stepCircFinset_of_lt x hj hja
  by_cases heq : j * (2 * p + 1) + a = t
  · left
    have hEq : (⟨t, ht⟩ : Fin (k * (2 * p + 1) + 1)) = ⟨j * (2 * p + 1) + a, hja⟩ :=
      Fin.ext heq.symm
    simpa [hEq] using hmem
  · right
    refine ⟨x + ⟨j * (2 * p + 1) + a, hja⟩, hmem, ?_⟩
    have hdist : (j * (2 * p + 1) + a ≤ t ∧ t - (j * (2 * p + 1) + a) ≤ p) ∨
        (t ≤ j * (2 * p + 1) + a ∧ j * (2 * p + 1) + a - t ≤ p) := by
      omega
    exact circulant_interval_adj_of_dist x hja ht heq hdist

private lemma div_add_div_compl_circulant {k m d : ℕ} (hm : 0 < m) (hd1 : 1 ≤ d)
    (hdk : d ≤ k * m) :
    (d - 1) / m + (k * m - d) / m = k - 1 := by
  let q₁ := (d - 1) / m
  let r₁ := (d - 1) % m
  let q₂ := (k * m - d) / m
  let r₂ := (k * m - d) % m
  have hdm1 : q₁ * m + r₁ + 1 = d := by
    have h := Nat.div_add_mod (d - 1) m
    rw [Nat.mul_comm] at h
    dsimp [q₁, r₁]
    omega
  have hdm2 : q₂ * m + r₂ = k * m - d := by
    have h := Nat.div_add_mod (k * m - d) m
    rw [Nat.mul_comm] at h
    exact h
  have hr1 : r₁ < m := Nat.mod_lt _ hm
  have hr2 : r₂ < m := Nat.mod_lt _ hm
  have hsum : q₁ * m + q₂ * m + (r₁ + r₂) + 1 = k * m := by omega
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    rw [hk', Nat.zero_mul] at hdk
    omega
  have hlo : ¬ q₁ + q₂ < k - 1 := by
    intro hlt
    have hle : q₁ + q₂ + 2 ≤ k := by omega
    have hmul : (q₁ + q₂ + 2) * m ≤ k * m := Nat.mul_le_mul_right m hle
    rw [Nat.add_mul, Nat.add_mul] at hmul
    omega
  have hhi : ¬ k ≤ q₁ + q₂ := by
    intro hge
    have hmul : k * m ≤ (q₁ + q₂) * m := Nat.mul_le_mul_right m hge
    rw [Nat.add_mul] at hmul
    omega
  change q₁ + q₂ = k - 1
  omega

private lemma inClassHk_of_iso {W W' : Type*} [Fintype W] [Fintype W'] {k : ℕ}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (hH : InClassHk k H) (e : H ≃g H') :
    InClassHk k H' where
  dominationNumber_eq := by
    rw [← hH.dominationNumber_eq]
    exact e.symm.dominationNumber_eq
  dominationNumber_deleteVertex_eq v _ := by
    classical
    have hv := hH.dominationNumber_deleteVertex_eq (e.symm v)
    let f : {w : W // w ≠ e.symm v} ≃ {w' : W' // w' ≠ v} :=
      { toFun := fun w ↦ ⟨e w.1, fun h ↦ w.2 (by simpa using congrArg e.symm h)⟩
        invFun := fun w' ↦ ⟨e.symm w'.1, fun h ↦ w'.2 (by simpa using congrArg e h)⟩
        left_inv := fun w ↦ Subtype.ext (e.symm_apply_apply w.1)
        right_inv := fun w' ↦ Subtype.ext (e.apply_symm_apply w'.1) }
    have edel : H.deleteVertex (e.symm v) ≃g H'.deleteVertex v :=
      { toEquiv := f
        map_rel_iff' := by
          intro a b
          change H'.Adj (e a.1) (e b.1) ↔ H.Adj a.1 b.1
          exact e.map_rel_iff }
    rw [← edel.dominationNumber_eq, hv]
  exists_gammaSet_mem x' y' := by
    classical
    obtain ⟨D, hD, hcard, hx, hy⟩ := hH.exists_gammaSet_mem (e.symm x') (e.symm y')
    let D' : Finset W' := D.image e
    have hD' : H'.IsDominatingSet (D' : Set W') := by
      intro w' hw'
      have hw : e.symm w' ∉ D := fun h ↦
        hw' (Finset.mem_image.mpr ⟨e.symm w', h, e.apply_symm_apply w'⟩)
      obtain ⟨u, hu, hadj⟩ := hD (e.symm w') hw
      refine ⟨e u, Finset.mem_image_of_mem e hu, ?_⟩
      simpa using e.map_adj_iff.mpr hadj
    refine ⟨D', hD', ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ e.injective, hcard]
    · exact Finset.mem_image.mpr ⟨e.symm x', hx, e.apply_symm_apply x'⟩
    · exact Finset.mem_image.mpr ⟨e.symm y', hy, e.apply_symm_apply y'⟩

/-- More generally (`main.tex:242`), for $k \ge 1$, $p \ge 1$, $n = k(2p + 1) + 1$, and
$L = [p] = \{1, \dots, p\}$, the circulant graph $C_n\langle L \rangle$ belongs to
$\mathcal{H}_k$. -/
theorem circulantGraph_inClassHk {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    InClassHk k
      (SimpleGraph.circulantGraph
        {d : Fin (k * (2 * p + 1) + 1) | 1 ≤ d.val ∧ d.val ≤ p}) := by
  let n := k * (2 * p + 1) + 1
  have : NeZero n := ⟨by dsimp [n]; omega⟩
  let H := SimpleGraph.circulantGraph {d : Fin n | 1 ≤ d.val ∧ d.val ≤ p}
  have hm : 0 < 2 * p + 1 := by omega
  have hhr_k : ∀ j < k, j * (2 * p + 1) + (p + 1) < n := by
    intro j hj
    have hmul : (j + 1) * (2 * p + 1) ≤ k * (2 * p + 1) := Nat.mul_le_mul_right _ hj
    have hadd : j * (2 * p + 1) + (2 * p + 1) = (j + 1) * (2 * p + 1) := by ring
    dsimp [n]
    omega
  have hdel_dom : ∀ x w : Fin n, w ≠ x →
      w ∈ stepCircFinset k p x (p + 1) k ∨
        ∃ u ∈ stepCircFinset k p x (p + 1) k, H.Adj u w := by
    intro x w hwx
    obtain ⟨t, ht, ht1, rfl⟩ := exists_eq_add_mk_of_ne x w hwx
    exact exists_mem_or_adj_stepCircFinset hhr_k x ht (by omega) (by omega)
  have hdom_ge : k + 1 ≤ H.dominationNumber := by
    obtain ⟨D, hD, hcard⟩ := H.exists_isDominatingSet_card_eq_dominationNumber
    have hsub : H.IsSubsetDominatingSet (Finset.univ : Finset (Fin n)) (D : Set (Fin n)) := by
      simpa [isSubsetDominatingSet_univ_iff] using hD
    have hle := card_le_circulant_mul_card hk hp hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    rw [hcard] at hle
    change k * (2 * p + 1) + 1 ≤ (2 * p + 1) * H.dominationNumber at hle
    by_contra hlt
    have hleD : H.dominationNumber ≤ k := by omega
    have hmul : (2 * p + 1) * H.dominationNumber ≤ (2 * p + 1) * k :=
      Nat.mul_le_mul_left (2 * p + 1) hleD
    rw [Nat.mul_comm k (2 * p + 1)] at hle
    omega
  have hdom_eq : H.dominationNumber = k + 1 := by
    apply le_antisymm _ hdom_ge
    let D : Finset (Fin n) := insert 0 (stepCircFinset k p 0 (p + 1) k)
    have hD : H.IsDominatingSet (D : Set (Fin n)) := by
      intro w hw
      have hw0 : w ≠ 0 := fun h ↦ hw (by simp [D, h])
      rcases hdel_dom 0 w hw0 with hmem | ⟨u, hu, hadj⟩
      · exact (hw (Finset.mem_insert_of_mem hmem)).elim
      · exact ⟨u, Finset.mem_insert_of_mem hu, hadj.symm⟩
    refine (H.dominationNumber_le_of_isDominatingSet hD).trans ?_
    exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (card_stepCircFinset_le _ _ _ _ _) 1)
  refine ⟨hdom_eq, ?_, ?_⟩
  · intro v _
    apply le_antisymm
    · have hv : v ∉ stepCircFinset k p v (p + 1) k := notMem_stepCircFinset_self v (by omega)
      exact (dominationNumber_deleteVertex_le_of_dom H v hv (hdel_dom v)).trans
        (card_stepCircFinset_le k p v (p + 1) k)
    · obtain ⟨D, hcard, _, hsub, _⟩ := exists_finset_card_eq_dominationNumber_deleteVertex H v
      have hle := card_le_circulant_mul_card hk hp hsub
      have hcompl : (({v}ᶜ : Finset (Fin n))).card = k * (2 * p + 1) := by
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
        change k * (2 * p + 1) + 1 - 1 = k * (2 * p + 1)
        omega
      rw [hcompl, hcard] at hle
      change k * (2 * p + 1) ≤ (2 * p + 1) * (H.deleteVertex v).dominationNumber at hle
      by_contra hlt
      have hleD : (H.deleteVertex v).dominationNumber ≤ k - 1 := by
        change ¬ k ≤ (H.deleteVertex v).dominationNumber at hlt
        omega
      have h1 : (2 * p + 1) * (H.deleteVertex v).dominationNumber ≤ (2 * p + 1) * (k - 1) :=
        Nat.mul_le_mul_left _ hleD
      have h2 : (2 * p + 1) * (k - 1) + (2 * p + 1) = (2 * p + 1) * k := by
        calc
          (2 * p + 1) * (k - 1) + (2 * p + 1) = (2 * p + 1) * (k - 1 + 1) := by ring
          _ = (2 * p + 1) * k := by rw [Nat.sub_add_cancel hk]
      rw [Nat.mul_comm k (2 * p + 1)] at hle
      omega
  · intro x y
    by_cases hxy : x = y
    · subst hxy
      let D : Finset (Fin n) := insert x (stepCircFinset k p x (p + 1) k)
      have hD : H.IsDominatingSet (D : Set (Fin n)) := by
        intro w hw
        have hwx : w ≠ x := fun h ↦ hw (by simp [D, h])
        rcases hdel_dom x w hwx with hmem | ⟨u, hu, hadj⟩
        · exact (hw (Finset.mem_insert_of_mem hmem)).elim
        · exact ⟨u, Finset.mem_insert_of_mem hu, hadj.symm⟩
      have hle : D.card ≤ k + 1 :=
        (Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right (card_stepCircFinset_le _ _ _ _ _) 1)
      have hge : k + 1 ≤ D.card := by
        rw [← hdom_eq]
        exact H.dominationNumber_le_of_isDominatingSet hD
      exact ⟨D, hD, le_antisymm hle hge, by simp [D], by simp [D]⟩
    · obtain ⟨d, hd_lt, hd_pos, hy⟩ := exists_eq_add_mk_of_ne x y (Ne.symm hxy)
      let arc : Fin n → ℕ → Finset (Fin n) := fun z L ↦
        stepCircFinset k p z (2 * p + 1) ((L - 1) / (2 * p + 1))
      let D : Finset (Fin n) := insert x (insert y (arc x d ∪ arc y (n - d)))
      have hle : D.card ≤ k + 1 := by
        have ha : D.card ≤ (insert y (arc x d ∪ arc y (n - d))).card + 1 :=
          Finset.card_insert_le _ _
        have hb := Finset.card_insert_le y (arc x d ∪ arc y (n - d))
        have h2 := Finset.card_union_le (arc x d) (arc y (n - d))
        have h3 : (arc x d).card ≤ (d - 1) / (2 * p + 1) :=
          card_stepCircFinset_le k p x (2 * p + 1) ((d - 1) / (2 * p + 1))
        have h4 : (arc y (n - d)).card ≤ (n - d - 1) / (2 * p + 1) :=
          card_stepCircFinset_le k p y (2 * p + 1) ((n - d - 1) / (2 * p + 1))
        have hsum : (d - 1) / (2 * p + 1) + (n - d - 1) / (2 * p + 1) = k - 1 := by
          have hnd : n - d - 1 = k * (2 * p + 1) - d := by omega
          rw [hnd]
          exact div_add_div_compl_circulant hm hd_pos (by omega)
        omega
      have harc_hr : ∀ {L : ℕ} (hL : L ≤ n),
          ∀ j < (L - 1) / (2 * p + 1), j * (2 * p + 1) + (2 * p + 1) < n := by
        intro L hL j hj
        have hmul : (j + 1) * (2 * p + 1) ≤ ((L - 1) / (2 * p + 1)) * (2 * p + 1) :=
          Nat.mul_le_mul_right _ hj
        have hdiv : ((L - 1) / (2 * p + 1)) * (2 * p + 1) ≤ L - 1 :=
          Nat.div_mul_le_self (L - 1) (2 * p + 1)
        have h1 : j * (2 * p + 1) + (2 * p + 1) = (j + 1) * (2 * p + 1) := by ring
        have hLpos : 1 ≤ L := by omega
        omega
      have hdom : H.IsDominatingSet (D : Set (Fin n)) := by
        intro w hwD
        obtain ⟨t, ht, rfl⟩ := exists_eq_add_mk x w
        have ht0 : t ≠ 0 := by
          intro h0
          have hzero : (⟨t, ht⟩ : Fin n) = 0 := Fin.ext h0
          exact hwD (by simp [D, hzero])
        have htd : t ≠ d := by
          intro hd
          have hEq : (⟨t, ht⟩ : Fin n) = ⟨d, hd_lt⟩ := Fin.ext hd
          exact hwD (by simp [D, hy, hEq])
        by_cases hlt_d : t < d
        · by_cases hxp : t ≤ p
          · refine ⟨x, by simp [D], ?_⟩
            have hadj := circulant_interval_adj_of_dist x (a := 0) (b := t)
              (by omega) ht (by omega) (Or.inl ⟨Nat.zero_le t, hxp⟩)
            have h0 : x + ⟨0, by omega⟩ = x := by
              change x + 0 = x
              exact add_zero x
            rw [h0] at hadj
            exact hadj.symm
          · by_cases hyp : d ≤ t + p
            · refine ⟨y, by simp [D], ?_⟩
              rw [hy]
              exact (circulant_interval_adj_of_dist x hd_lt ht (by omega)
                (Or.inr ⟨hlt_d.le, by omega⟩)).symm
            · have hlt_div : d - 1 < ((d - 1) / (2 * p + 1)) * (2 * p + 1) + (2 * p + 1) :=
                Nat.lt_div_mul_add hm
              have hhi : t + (p + 1) ≤ ((d - 1) / (2 * p + 1)) * (2 * p + 1) + (2 * p + 1) := by
                omega
              rcases exists_mem_or_adj_stepCircFinset (harc_hr (by omega)) x ht (by omega) hhi with
                  hmem | ⟨u, hu, hadj⟩
              · exact (hwD (by simp [D, arc, hmem])).elim
              · exact ⟨u, by simp [D, arc, hu], hadj.symm⟩
        · have hd_lt_t : d < t := by omega
          by_cases hyp : t - d ≤ p
          · refine ⟨y, by simp [D], ?_⟩
            rw [hy]
            exact (circulant_interval_adj_of_dist x hd_lt ht (by omega)
              (Or.inl ⟨hd_lt_t.le, hyp⟩)).symm
          · by_cases hxp : n - t ≤ p
            · refine ⟨x, by simp [D], ?_⟩
              have hne : x + ⟨t, ht⟩ ≠ x := by
                intro h
                have hz : (⟨t, ht⟩ : Fin n) = 0 := by
                  simpa using add_left_cancel (h.trans (add_zero x).symm)
                have hval : t = 0 := congrArg Fin.val hz
                omega
              rw [SimpleGraph.circulantGraph_adj]
              refine ⟨hne, Or.inr ?_⟩
              have hsub : x - (x + ⟨t, ht⟩) = ⟨n - t, by omega⟩ := by
                rw [sub_add_eq_sub_sub, sub_self, zero_sub, neg_eq_iff_add_eq_zero]
                ext
                rw [Fin.val_add, Fin.val_zero]
                dsimp
                rw [Nat.add_sub_of_le ht.le, Nat.mod_self]
              rw [Set.mem_ofPred, hsub]
              dsimp
              exact ⟨by omega, hxp⟩
            · have hs_lt : t - d < n := by omega
              have hw_y : x + ⟨t, ht⟩ = y + ⟨t - d, hs_lt⟩ := by
                rw [hy, add_assoc]
                congr 1
                ext
                rw [Fin.val_add]
                dsimp
                rw [Nat.add_sub_of_le hd_lt_t.le, Nat.mod_eq_of_lt ht]
              rw [hw_y] at hwD ⊢
              have hlt_div : n - d - 1 <
                  ((n - d - 1) / (2 * p + 1)) * (2 * p + 1) + (2 * p + 1) :=
                Nat.lt_div_mul_add hm
              have hhi : (t - d) + (p + 1) ≤
                  ((n - d - 1) / (2 * p + 1)) * (2 * p + 1) + (2 * p + 1) := by
                omega
              rcases exists_mem_or_adj_stepCircFinset (harc_hr (L := n - d) (by omega)) y hs_lt
                  (by omega) hhi with hmem | ⟨u, hu, hadj⟩
              · exact (hwD (by simp [D, arc, hmem])).elim
              · exact ⟨u, by simp [D, arc, hu], hadj.symm⟩
      have hge : k + 1 ≤ D.card := by
        rw [← hdom_eq]
        exact H.dominationNumber_le_of_isDominatingSet hdom
      exact ⟨D, hdom, le_antisymm hle hge, by simp [D], by simp [D]⟩

/-- The circulant graph $C_{3k+1}\langle \{1\} \rangle = C_{3k+1}$ belongs to $\mathcal{H}_k$ for
every $k \ge 1$ (`main.tex:242`). -/
theorem circulantGraph_three_mul_add_one_singleton_inClassHk {k : ℕ} (hk : 1 ≤ k) :
    InClassHk k (SimpleGraph.circulantGraph {d : Fin (3 * k + 1) | d.val = 1}) := by
  have heq : k * (2 * 1 + 1) + 1 = 3 * k + 1 := by ring
  let e : SimpleGraph.circulantGraph
      {d : Fin (k * (2 * 1 + 1) + 1) | 1 ≤ d.val ∧ d.val ≤ 1} ≃g
      SimpleGraph.circulantGraph {d : Fin (3 * k + 1) | d.val = 1} :=
    { toEquiv := finCongr heq
      map_rel_iff' := by
        intro a b
        have hsub : ∀ u v : Fin (k * (2 * 1 + 1) + 1),
            (finCongr heq u - finCongr heq v).val = (u - v).val := by
          intro u v
          have hadd : finCongr heq v + finCongr heq (u - v) = finCongr heq u := by
            ext
            simp only [finCongr_apply, Fin.val_add, Fin.val_cast]
            have h : (v + (u - v)).val = u.val := by rw [add_sub_cancel]
            rw [Fin.val_add] at h
            simpa [heq] using h
          have hEq : finCongr heq u - finCongr heq v = finCongr heq (u - v) :=
            (eq_sub_of_add_eq' hadd).symm
          rw [hEq]
          rfl
        simp only [SimpleGraph.circulantGraph_adj, Equiv.apply_eq_iff_eq,
          Set.mem_ofPred_eq, hsub]
        simp [Nat.le_antisymm_iff, and_comm] }
  exact inClassHk_of_iso (circulantGraph_inClassHk hk (le_refl 1)) e

/-- Corollary of Theorem 3.6 and `main.tex:242`: for $n \ge 3$ and $k, p \ge 1$,
$\Gamma_{\mathrm{S}}(C_n, C_{k(2p+1)+1}\langle [p] \rangle) = kn + \lceil n / 3 \rceil$. -/
theorem upperSierpinskiDominationNumber_cycleGraph_circulant {n k p : ℕ}
    (hn : 3 ≤ n) (hk : 1 ≤ k) (hp : 1 ≤ p) :
    upperSierpinskiDominationNumber (cycleGraph n)
      (SimpleGraph.circulantGraph
        {d : Fin (k * (2 * p + 1) + 1) | 1 ≤ d.val ∧ d.val ≤ p}) =
      k * n + (n + 2) / 3 :=
  upperSierpinskiDominationNumber_cycleGraph_of_inClassHk hn (circulantGraph_inClassHk hk hp)

end Papers.arxiv_2309_15409
