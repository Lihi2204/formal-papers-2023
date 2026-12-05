module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Dhannya, N. S. Narayanaswamy, K. K.
   Nisha, "Exactly Hittable Interval Graphs", arXiv:2301.00387,
   https://arxiv.org/abs/2301.00387, DOI: https://doi.org/10.46298/dmtcs.10762. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00387.MonotonePartition

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Order

/-!
# Theorem 2: Exact Hittability of the Canonical Representation (`arXiv:2301.00387`)

This module proves **Theorem 2 (`thm:EHIHeqEHIG`, `main.tex:120-122`)** unconditionally under
standard Lean axioms: for every finite interval graph `G` and every valid linear ordering `Q` of
its maximal cliques, `G` is an `EHIG` if and only if its canonical interval representation `H_G`
(`canonicalIntervalModel hQ`) is exactly hittable (`thm_ehig_iff_canonical_eh`).

Because Theorem 1 (`thm:EHInterGraphs`) is false (refuted in `Counterexamples.lean`), we bypass
the refuted Section 3 intermediate claims and prove Theorem 2 directly:

1. For a connected `EHIG`, `exists_strictMono_min_witnessedPartition` yields a minimum-size
   witnessed ordered clique partition `(P, p)` with `StrictMono p`.
2. Maximizing `∑ v, P.part v` over all such witnessed partitions guarantees that every block
   `C_a = {v | P.part v = a}` is hit *exactly* by one of the four canonical point families
   (a zero point `z_k`, a bridge point `e_k`, a left-wing point `l(v₀)`, or a right-wing point
   `r(v₀)`) (`exists_canonical_hit_partition_of_connected`).
3. For a general (possibly disconnected) finite interval graph, each connected component's maximal
   cliques form a contiguous subinterval of `Q`, so the component-wise canonical hitting points
   map directly into `H_G` without interfering across components (`thm_ehig_iff_canonical_eh`).
-/

public section

namespace Papers.arxiv_2301_00387

open SimpleGraph

section TheoremTwoProof

variable {V : Type*} [Finite V] {G : SimpleGraph V} {t : ℕ} {Q : Fin t → Set V}

/-- **Connected case (canonical fiber realizability)**: Every connected finite `EHIG` with clique
ordering `Q` admits a vertex partition `part : V → Fin m` whose fibers are each realized by one of
the four canonical point types of `H_G` (zero point, bridge point, left wing, or right wing). -/
private lemma exists_canonical_hit_partition_of_connected (hconn : G.Connected)
    (hQ : IsCliqueOrdering G t Q) (hEH : HasOrderedCliquePartition G) :
    ∃ (m : ℕ) (part : V → Fin m), ∀ a : Fin m,
      (∃ k : Fin t, ∀ v : V, v ∈ Q k ↔ part v = a) ∨
      (∃ (k : Fin t) (hk : (k : ℕ) + 1 < t),
        ∀ v : V, (v ∈ Q k ∧ v ∈ Q ⟨(k : ℕ) + 1, hk⟩) ↔ part v = a) ∨
      (∃ v₀ : V, ∀ v : V,
        (v ∈ Q (leftCliqueIdx hQ v₀) ∧
          (leftCliqueIdx hQ v < leftCliqueIdx hQ v₀ ∨
            rightCliqueIdx hQ v ≤ rightCliqueIdx hQ v₀)) ↔ part v = a) ∨
      (∃ v₀ : V, ∀ v : V,
        (v ∈ Q (rightCliqueIdx hQ v₀) ∧
          (rightCliqueIdx hQ v₀ < rightCliqueIdx hQ v ∨
            leftCliqueIdx hQ v₀ ≤ leftCliqueIdx hQ v)) ↔ part v = a) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨m, W₀, hmin, hmono₀⟩ := exists_strictMono_min_witnessedPartition hconn hQ hEH
  -- Maximize `weight W = ∑ v : V, (W.P.part v : ℕ)` over witnessed partitions with
  -- `StrictMono W.p`.
  let weight (W : WitnessedPartition G t Q m) : ℕ := ∑ v : V, (W.P.part v : ℕ)
  let bound : ℕ := Fintype.card V * m
  have hweight_le : ∀ W : WitnessedPartition G t Q m, weight W ≤ bound := fun W ↦ by
    calc weight W = ∑ v : V, (W.P.part v : ℕ) := rfl
      _ ≤ ∑ _v : V, m := Finset.sum_le_sum fun v _ ↦ (W.P.part v).isLt.le
      _ = Fintype.card V * m := by simp
  have hex_gap : ∃ g : ℕ, ∃ W : WitnessedPartition G t Q m,
      StrictMono W.p ∧ bound - weight W = g :=
    ⟨bound - weight W₀, W₀, hmono₀, rfl⟩
  let g : ℕ := Nat.find hex_gap
  obtain ⟨W, hmono, hWg⟩ := Nat.find_spec hex_gap
  have hmax_weight : ∀ W' : WitnessedPartition G t Q m, StrictMono W'.p → weight W' ≤ weight W := by
    intro W' hmono'
    have hge : g ≤ bound - weight W' := by
      by_contra hlt
      push Not at hlt
      exact Nat.find_min hex_gap hlt ⟨W', hmono', rfl⟩
    have h1 := hweight_le W
    have h2 := hweight_le W'
    omega
  have hsurj := min_partition_surjective W.P hmin
  -- Helper: shifting a single vertex `v` from block `a` to `a + 1` contradicts `hmax_weight`.
  have hno_right_shift : ∀ (a : Fin m) (ha : (a : ℕ) + 1 < m) (v : V),
      W.P.part v = a →
      v ∈ Q (W.p ⟨(a : ℕ) + 1, ha⟩) →
      (∀ u : V, G.Adj u v → (a : ℕ) ≤ (W.P.part u : ℕ)) → False := by
    intro a ha v hv hvQ hno_left
    let a1 : Fin m := ⟨(a : ℕ) + 1, ha⟩
    let part' : V → Fin m := fun x ↦ if x = v then a1 else W.P.part x
    let P' : OrderedCliquePartition G m :=
      { part := part'
        adj_of_eq := fun x y hne hEq ↦ by
          by_cases hxv : x = v <;> by_cases hyv : y = v
          · exact absurd (hxv.trans hyv.symm) hne
          · subst hxv
            simp only [part', ↓reduceIte, hyv] at hEq
            exact hQ.isClique (W.p a1) hvQ (W.fiber_sub a1 y hEq.symm) hne
          · subst hyv
            simp only [part', ↓reduceIte, hxv] at hEq
            exact hQ.isClique (W.p a1) (W.fiber_sub a1 x hEq) hvQ hne
          · simp only [part', hxv, hyv, ↓reduceIte] at hEq
            exact W.P.adj_of_eq hne hEq
        dist_le_one := fun x y hadj ↦ by
          have hd := W.P.dist_le_one hadj
          have hd' := W.P.dist_le_one hadj.symm
          by_cases hxv : x = v
          · subst hxv
            have hyv : y ≠ x := hadj.ne'
            simp only [part', ↓reduceIte, hyv, a1]
            have := hno_left y hadj.symm
            omega
          · by_cases hyv : y = v
            · subst hyv
              simp only [part', ↓reduceIte, hxv, a1]
              rw [hv] at hd
              omega
            · simp only [part', hxv, hyv, ↓reduceIte]
              exact hd }
    let W' : WitnessedPartition G t Q m :=
      { P := P'
        p := W.p
        fiber_sub := fun b x hx ↦ by
          by_cases hxv : x = v
          · subst hxv
            have hb : b = a1 := by simpa [P', part'] using hx.symm
            rw [hb]; exact hvQ
          · have : W.P.part x = b := by simpa [P', part', hxv] using hx
            exact W.fiber_sub b x this }
    have hlt_w : weight W < weight W' := by
      refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨v, Finset.mem_univ v, ?_⟩
      · by_cases hxv : x = v
        · subst hxv
          change (W.P.part x : ℕ) ≤ (part' x : ℕ)
          simp only [part', ↓reduceIte]
          rw [hv]; dsimp only [a1]; omega
        · change (W.P.part x : ℕ) ≤ (part' x : ℕ)
          simp only [part', hxv, ↓reduceIte]; exact le_rfl
      · change (W.P.part v : ℕ) < (part' v : ℕ)
        simp only [part', ↓reduceIte]
        rw [hv]; dsimp only [a1]; omega
    exact not_lt_of_ge (hmax_weight W' hmono) hlt_w
  -- Helper: any vertex in `Q k` containing `C_a` has `|part w - a| ≤ 1`.
  have hQ_parts : ∀ (a : Fin m) (k : Fin t),
      (∀ v : V, W.P.part v = a → v ∈ Q k) →
      ∀ w ∈ Q k, (W.P.part w : ℕ) + 1 = (a : ℕ) ∨ W.P.part w = a ∨
        (W.P.part w : ℕ) = (a : ℕ) + 1 := by
    intro a k hsub w hw
    by_cases hwa : W.P.part w = a
    · exact Or.inr (Or.inl hwa)
    · obtain ⟨v, hv⟩ := hsurj a
      have hwv : w ≠ v := fun h ↦ hwa (h ▸ hv)
      have hadj : G.Adj w v := hQ.isClique k hw (hsub v hv) hwv
      have h1 := W.P.dist_le_one hadj
      have h2 := W.P.dist_le_one hadj.symm
      rw [hv] at h1 h2
      have hne : (W.P.part w : ℕ) ≠ (a : ℕ) := fun h ↦ hwa (Fin.ext h)
      omega
  -- Helper: `Q k \ C_a` cannot intersect both `C_{a-1}` and `C_{a+1}`.
  have hQ_one_side : ∀ (a : Fin m) (k : Fin t) (w₁ w₂ : V),
      w₁ ∈ Q k → w₂ ∈ Q k →
      (W.P.part w₁ : ℕ) + 1 = (a : ℕ) → (W.P.part w₂ : ℕ) = (a : ℕ) + 1 → False := by
    intro a k w₁ w₂ hw₁ hw₂ h1 h2
    have hne : w₁ ≠ w₂ := fun h ↦ by subst h; omega
    have hadj := hQ.isClique k hw₁ hw₂ hne
    have hd := W.P.dist_le_one hadj.symm
    omega
  refine ⟨m, W.P.part, fun a ↦ ?_⟩
  let Ca : Finset V := Finset.univ.filter (fun v ↦ W.P.part v = a)
  have hCa_ne : Ca.Nonempty := by
    obtain ⟨v, hv⟩ := hsurj a
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  let ia : Fin t := Ca.sup' hCa_ne (leftCliqueIdx hQ)
  let ja : Fin t := Ca.inf' hCa_ne (rightCliqueIdx hQ)
  have hia_le_pa : ia ≤ W.p a :=
    Finset.sup'_le hCa_ne _ fun v hv ↦
      leftCliqueIdx_le_of_mem hQ (W.fiber_sub a v (Finset.mem_filter.mp hv).2)
  have hpa_le_ja : W.p a ≤ ja :=
    Finset.le_inf' hCa_ne _ fun v hv ↦
      le_rightCliqueIdx_of_mem hQ (W.fiber_sub a v (Finset.mem_filter.mp hv).2)
  have hCa_sub_Q : ∀ k : Fin t, ia ≤ k → k ≤ ja → ∀ v : V, W.P.part v = a → v ∈ Q k := by
    intro k hk1 hk2 v hv
    have hvCa : v ∈ Ca := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    rw [mem_clique_iff_between_endpoints hQ]
    exact ⟨(Finset.le_sup' (f := leftCliqueIdx hQ) hvCa).trans hk1,
      hk2.trans (Finset.inf'_le (f := rightCliqueIdx hQ) hvCa)⟩
  have hpm_lt_ia : ∀ ham : 0 < (a : ℕ), W.p ⟨(a : ℕ) - 1, by omega⟩ < ia := by
    intro ham
    by_contra hge
    push Not at hge
    have hlt : W.p ⟨(a : ℕ) - 1, by omega⟩ < W.p a :=
      hmono (show (⟨(a : ℕ) - 1, by omega⟩ : Fin m) < a by
        change (a : ℕ) - 1 < (a : ℕ); omega)
    have hsub := hCa_sub_Q (W.p ⟨(a : ℕ) - 1, by omega⟩) hge (hlt.le.trans hpa_le_ja)
    apply min_partition_not_clique_union W.P hmin
      (show (⟨(a : ℕ) - 1, by omega⟩ : Fin m) ≠ a from fun h ↦ by
        have := congrArg Fin.val h; dsimp only at this; omega)
    intro x hx y hy hne
    have hxQ : x ∈ Q (W.p ⟨(a : ℕ) - 1, by omega⟩) := by
      rcases hx with hx1 | hx2
      · exact W.fiber_sub _ x hx1
      · exact hsub x hx2
    have hyQ : y ∈ Q (W.p ⟨(a : ℕ) - 1, by omega⟩) := by
      rcases hy with hy1 | hy2
      · exact W.fiber_sub _ y hy1
      · exact hsub y hy2
    exact hQ.isClique _ hxQ hyQ hne
  have hja_lt_pp : ∀ hap : (a : ℕ) + 1 < m, ja < W.p ⟨(a : ℕ) + 1, hap⟩ := by
    intro hap
    by_contra hge
    push Not at hge
    have hlt : W.p a < W.p ⟨(a : ℕ) + 1, hap⟩ :=
      hmono (show a < ⟨(a : ℕ) + 1, hap⟩ by change (a : ℕ) < (a : ℕ) + 1; omega)
    have hsub := hCa_sub_Q (W.p ⟨(a : ℕ) + 1, hap⟩) (hia_le_pa.trans hlt.le) hge
    apply min_partition_not_clique_union W.P hmin
      (show a ≠ ⟨(a : ℕ) + 1, hap⟩ from fun h ↦ by
        have := congrArg Fin.val h; dsimp only at this; omega)
    intro x hx y hy hne
    have hxQ : x ∈ Q (W.p ⟨(a : ℕ) + 1, hap⟩) := by
      rcases hx with hx1 | hx2
      · exact hsub x hx1
      · exact W.fiber_sub _ x hx2
    have hyQ : y ∈ Q (W.p ⟨(a : ℕ) + 1, hap⟩) := by
      rcases hy with hy1 | hy2
      · exact hsub y hy1
      · exact W.fiber_sub _ y hy2
    exact hQ.isClique _ hxQ hyQ hne
  -- Case 1: Some `k ∈ [ia, ja]` has `Q k = C_a` (zero point).
  by_cases hZero : ∃ k : Fin t, ia ≤ k ∧ k ≤ ja ∧ ∀ w ∈ Q k, W.P.part w = a
  · obtain ⟨k, hk1, hk2, hkEq⟩ := hZero
    exact Or.inl ⟨k, fun v ↦ ⟨hkEq v, hCa_sub_Q k hk1 hk2 v⟩⟩
  · -- Otherwise every `k ∈ [ia, ja]` has a `-` witness (`C_{a-1}`) or a `+` witness (`C_{a+1}`).
    push Not at hZero
    let isPos (k : Fin t) : Prop := ∃ w ∈ Q k, (W.P.part w : ℕ) = (a : ℕ) + 1
    let isNeg (k : Fin t) : Prop := ∃ w ∈ Q k, (W.P.part w : ℕ) + 1 = (a : ℕ)
    have hpos_or_neg : ∀ k : Fin t, ia ≤ k → k ≤ ja → isPos k ∨ isNeg k := by
      intro k hk1 hk2
      obtain ⟨w, hwQ, hwa⟩ := hZero k hk1 hk2
      rcases hQ_parts a k (hCa_sub_Q k hk1 hk2) w hwQ with hneg | heq | hpos
      · exact Or.inr ⟨w, hwQ, hneg⟩
      · exact absurd heq hwa
      · exact Or.inl ⟨w, hwQ, hpos⟩
    -- Case 2: Both a `+` clique and a `-` clique exist in `[ia, ja]` (bridge point).
    by_cases hBoth : (∃ k, ia ≤ k ∧ k ≤ ja ∧ isPos k) ∧ (∃ k, ia ≤ k ∧ k ≤ ja ∧ isNeg k)
    · have hex_adj : ∃ k : Fin t, ∃ hk : (k : ℕ) + 1 < t,
          ia ≤ k ∧ (⟨(k : ℕ) + 1, hk⟩ : Fin t) ≤ ja ∧
          ((isNeg k ∧ isPos ⟨(k : ℕ) + 1, hk⟩) ∨ (isPos k ∧ isNeg ⟨(k : ℕ) + 1, hk⟩)) := by
        obtain ⟨⟨kP, hkP1, hkP2, hP⟩, ⟨kN, hkN1, hkN2, hN⟩⟩ := hBoth
        have hstep : ∀ d (x y : Fin t), ia ≤ x → y ≤ ja → (x : ℕ) + d = (y : ℕ) →
            (isPos x ∧ isNeg y) ∨ (isNeg x ∧ isPos y) →
            ∃ k : Fin t, ∃ hk : (k : ℕ) + 1 < t,
              ia ≤ k ∧ (⟨(k : ℕ) + 1, hk⟩ : Fin t) ≤ ja ∧
              ((isNeg k ∧ isPos ⟨(k : ℕ) + 1, hk⟩) ∨ (isPos k ∧ isNeg ⟨(k : ℕ) + 1, hk⟩)) := by
          intro d
          induction d with
          | zero =>
            intro x y _ _ hxy hPN
            have heq : x = y := Fin.ext (by omega)
            subst heq
            rcases hPN with ⟨⟨w₂, hw₂, h2⟩, ⟨w₁, hw₁, h1⟩⟩ | ⟨⟨w₁, hw₁, h1⟩, ⟨w₂, hw₂, h2⟩⟩ <;>
              exact absurd (hQ_one_side a x w₁ w₂ hw₁ hw₂ h1 h2) id
          | succ r ih =>
            intro x y hx hy hxy hPN
            have hx1_lt : (x : ℕ) + 1 < t := by have := y.isLt; omega
            let x1 : Fin t := ⟨(x : ℕ) + 1, hx1_lt⟩
            have hx1_le : x1 ≤ y := by change (x : ℕ) + 1 ≤ (y : ℕ); omega
            have hia_le_x1 : ia ≤ x1 :=
              hx.trans (show x ≤ x1 by change (x : ℕ) ≤ (x : ℕ) + 1; omega)
            have hx1_le_ja : x1 ≤ ja := hx1_le.trans hy
            rcases hpos_or_neg x1 hia_le_x1 hx1_le_ja with hP1 | hN1
            · rcases hPN with ⟨_, hNy⟩ | ⟨hNx, _⟩
              · exact ih x1 y hia_le_x1 hy (by dsimp only [x1]; omega) (Or.inl ⟨hP1, hNy⟩)
              · exact ⟨x, hx1_lt, hx, hx1_le_ja, Or.inl ⟨hNx, hP1⟩⟩
            · rcases hPN with ⟨hPx, _⟩ | ⟨_, hPy⟩
              · exact ⟨x, hx1_lt, hx, hx1_le_ja, Or.inr ⟨hPx, hN1⟩⟩
              · exact ih x1 y hia_le_x1 hy (by dsimp only [x1]; omega) (Or.inr ⟨hN1, hPy⟩)
        rcases le_total kP kN with hle | hle
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show (kP : ℕ) ≤ (kN : ℕ) from hle)
          exact hstep d kP kN hkP1 hkN2 hd.symm (Or.inl ⟨hP, hN⟩)
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show (kN : ℕ) ≤ (kP : ℕ) from hle)
          exact hstep d kN kP hkN1 hkP2 hd.symm (Or.inr ⟨hN, hP⟩)
      obtain ⟨k, hk, hk1, hk2, hswitch⟩ := hex_adj
      let k1 : Fin t := ⟨(k : ℕ) + 1, hk⟩
      have hk_le_k1 : k ≤ k1 := by change (k : ℕ) ≤ (k : ℕ) + 1; omega
      refine Or.inr (Or.inl ⟨k, hk, fun v ↦ ?_⟩)
      constructor
      · rintro ⟨hvk, hvk1⟩
        rcases hQ_parts a k (hCa_sub_Q k hk1 (hk_le_k1.trans hk2)) v hvk with hneg | heq | hpos
        · rcases hswitch with ⟨_, ⟨w₂, hw₂, h2⟩⟩ | ⟨⟨w₂, hw₂, h2⟩, _⟩
          · exact absurd (hQ_one_side a k1 v w₂ hvk1 hw₂ hneg h2) id
          · exact absurd (hQ_one_side a k v w₂ hvk hw₂ hneg h2) id
        · exact heq
        · rcases hswitch with ⟨⟨w₁, hw₁, h1⟩, _⟩ | ⟨_, ⟨w₁, hw₁, h1⟩⟩
          · exact absurd (hQ_one_side a k w₁ v hw₁ hvk h1 hpos) id
          · exact absurd (hQ_one_side a k1 w₁ v hw₁ hvk1 h1 hpos) id
      · intro hva
        exact ⟨hCa_sub_Q k hk1 (hk_le_k1.trans hk2) v hva,
          hCa_sub_Q k1 (hk1.trans hk_le_k1) hk2 v hva⟩
    · -- Case 3 or Case 4: Uniformly `+` or uniformly `-` on `[ia, ja]`.
      rcases hpos_or_neg ia le_rfl (hia_le_pa.trans hpa_le_ja) with hiaP | hiaN
      · -- Case 3: Uniformly `+`, so `Q ia \ C_a ⊆ C_{a+1}`. Use left wing of `D_{ia}`!
        have hallP : ∀ w ∈ Q ia, W.P.part w ≠ a → (W.P.part w : ℕ) = (a : ℕ) + 1 := by
          intro w hwQ hne
          obtain ⟨wP, hwPQ, hP⟩ := hiaP
          rcases hQ_parts a ia (hCa_sub_Q ia le_rfl (hia_le_pa.trans hpa_le_ja)) w hwQ with
            hneg | heq | hpos
          · exact absurd (hQ_one_side a ia w wP hwQ hwPQ hneg hP) id
          · exact absurd heq hne
          · exact hpos
        have hap : (a : ℕ) + 1 < m := by
          obtain ⟨wP, _, hP⟩ := hiaP
          have := (W.P.part wP).isLt; omega
        let a1 : Fin m := ⟨(a : ℕ) + 1, hap⟩
        have hcond1 : ∀ w ∈ Q ia, W.P.part w ≠ a → leftCliqueIdx hQ w = ia := by
          intro w hwQ hne
          have hw_a1 : W.P.part w = a1 := Fin.ext (hallP w hwQ hne)
          apply le_antisymm (leftCliqueIdx_le_of_mem hQ hwQ)
          by_contra hlt
          push Not at hlt
          have hia_pos : 0 < (ia : ℕ) := by have := (leftCliqueIdx hQ w).isLt; omega
          let im : Fin t := ⟨(ia : ℕ) - 1, by omega⟩
          have him_lt_ia : im < ia := by change (ia : ℕ) - 1 < (ia : ℕ); omega
          have hw_im : w ∈ Q im := by
            rw [mem_clique_iff_between_endpoints hQ]
            have : (leftCliqueIdx hQ w : ℕ) ≤ (im : ℕ) := by
              have : (leftCliqueIdx hQ w : ℕ) < (ia : ℕ) := hlt
              dsimp only [im]; omega
            exact ⟨this, him_lt_ia.le.trans (le_rightCliqueIdx_of_mem hQ hwQ)⟩
          have hQim_sub : ∀ y ∈ Q im, W.P.part y = a ∨ W.P.part y = a1 := by
            intro y hy
            by_cases hyw : y = w
            · exact Or.inr (hyw ▸ hw_a1)
            · have hadj := hQ.isClique im hy hw_im hyw
              have h1 := W.P.dist_le_one hadj
              have h2 := W.P.dist_le_one hadj.symm
              rw [hw_a1] at h1 h2
              dsimp only [a1] at h1 h2
              by_cases hya2 : (W.P.part y : ℕ) = (a : ℕ) + 2
              · exfalso
                have hy_pa2 : y ∈ Q (W.p (W.P.part y)) := W.fiber_sub _ y rfl
                have hpa_lt : W.p a < W.p (W.P.part y) :=
                  hmono (show a < W.P.part y by change (a : ℕ) < (W.P.part y : ℕ); omega)
                have hy_pa : y ∈ Q (W.p a) :=
                  hQ.consecutive y (him_lt_ia.le.trans hia_le_pa) hpa_lt.le hy hy_pa2
                obtain ⟨v₀, hv₀⟩ := hsurj a
                have hyv₀ : y ≠ v₀ := fun h ↦ by subst h; rw [hv₀] at hya2; omega
                have hadj' := hQ.isClique (W.p a) hy_pa (W.fiber_sub a v₀ hv₀) hyv₀
                have := W.P.dist_le_one hadj'
                rw [hv₀] at this; omega
              · have hcases : (W.P.part y : ℕ) = (a : ℕ) ∨ (W.P.part y : ℕ) = (a : ℕ) + 1 := by
                  omega
                rcases hcases with h | h
                · exact Or.inl (Fin.ext h)
                · exact Or.inr (Fin.ext h)
          have hex_diff : ∃ y ∈ Q im, y ∉ Q ia := by
            by_contra hall
            push Not at hall
            have hEq : Q im = Q ia := (hQ.maximal im).eq_of_le (hQ.isClique ia) hall
            exact him_lt_ia.ne (hQ.injective hEq)
          obtain ⟨y, hyim, hy_not_ia⟩ := hex_diff
          rcases hQim_sub y hyim with hya | hya1
          · exact hy_not_ia (hCa_sub_Q ia le_rfl (hia_le_pa.trans hpa_le_ja) y hya)
          · have hy_pa1 : y ∈ Q (W.p a1) := W.fiber_sub a1 y hya1
            have hia_lt_pa1 : ia < W.p a1 :=
              (hia_le_pa.trans hpa_le_ja).trans_lt (hja_lt_pp hap)
            exact hy_not_ia (hQ.consecutive y him_lt_ia.le hia_lt_pa1.le hyim hy_pa1)
        have hcond2 : ∀ v : V, W.P.part v = a → leftCliqueIdx hQ v = ia →
            ∀ w ∈ Q ia, W.P.part w ≠ a → rightCliqueIdx hQ v < rightCliqueIdx hQ w := by
          intro v hv hlv w hwQ hne
          have hw_a1 : W.P.part w = a1 := Fin.ext (hallP w hwQ hne)
          by_contra hge
          push Not at hge
          have hpa1_le_rw : W.p a1 ≤ rightCliqueIdx hQ w :=
            le_rightCliqueIdx_of_mem hQ (W.fiber_sub a1 w hw_a1)
          have hpa1_le_rv : W.p a1 ≤ rightCliqueIdx hQ v := hpa1_le_rw.trans hge
          have hv_pa1 : v ∈ Q (W.p a1) := by
            rw [mem_clique_iff_between_endpoints hQ, hlv]
            exact ⟨(hia_le_pa.trans hpa_le_ja).trans (hja_lt_pp hap).le, hpa1_le_rv⟩
          have hno_left : ∀ u : V, G.Adj u v → (a : ℕ) ≤ (W.P.part u : ℕ) := by
            intro u hadj
            by_contra hlt_u
            push Not at hlt_u
            have ham : 0 < (a : ℕ) := by omega
            have hu_am : W.P.part u = ⟨(a : ℕ) - 1, by omega⟩ := by
              have := W.P.dist_le_one hadj.symm
              rw [hv] at this
              exact Fin.ext (by dsimp only; omega)
            obtain ⟨r, hur, hvr⟩ := hQ.exists_mem_of_adj hadj
            have hu_notin : u ∉ Q ia := by
              intro huia
              exact hQ_one_side a ia u w huia hwQ
                (by rw [hu_am]; dsimp only; omega) (by rw [hw_a1])
            have hpm_lt := hpm_lt_ia ham
            have hr_lt : r < ia := by
              by_contra hge_r
              push Not at hge_r
              exact hu_notin (hQ.consecutive u hpm_lt.le hge_r (W.fiber_sub _ u hu_am) hur)
            have hle_r : leftCliqueIdx hQ v ≤ r := leftCliqueIdx_le_of_mem hQ hvr
            rw [hlv] at hle_r
            exact not_lt_of_ge hle_r hr_lt
          exact hno_right_shift a hap v hv hv_pa1 hno_left
        let CaL : Finset V := Ca.filter (fun v ↦ leftCliqueIdx hQ v = ia)
        have hCaL_ne : CaL.Nonempty := by
          obtain ⟨v, hvCa, hlv⟩ := Finset.exists_mem_eq_sup' hCa_ne (leftCliqueIdx hQ)
          exact ⟨v, Finset.mem_filter.mpr ⟨hvCa, hlv.symm⟩⟩
        obtain ⟨v₀, hv₀L, hv₀R⟩ := Finset.exists_mem_eq_sup' hCaL_ne (rightCliqueIdx hQ)
        have hv₀_a : W.P.part v₀ = a := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₀L).1).2
        have hv₀_l : leftCliqueIdx hQ v₀ = ia := (Finset.mem_filter.mp hv₀L).2
        refine Or.inr (Or.inr (Or.inl ⟨v₀, fun v ↦ ?_⟩))
        rw [hv₀_l]
        constructor
        · rintro ⟨hvQ, hcond⟩
          by_contra hne
          have hlv := hcond1 v hvQ hne
          rcases hcond with hlt | hle_r
          · rw [hlv] at hlt; exact lt_irrefl _ hlt
          · have hlt_r := hcond2 v₀ hv₀_a hv₀_l v hvQ hne
            exact not_lt_of_ge hle_r hlt_r
        · intro hva
          refine ⟨hCa_sub_Q ia le_rfl (hia_le_pa.trans hpa_le_ja) v hva, ?_⟩
          have hvCa : v ∈ Ca := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hva⟩
          have hlv_le : leftCliqueIdx hQ v ≤ ia := Finset.le_sup' (f := leftCliqueIdx hQ) hvCa
          rcases lt_or_eq_of_le hlv_le with hlt | heq
          · exact Or.inl hlt
          · right
            rw [← hv₀R]
            exact Finset.le_sup' (f := rightCliqueIdx hQ) (Finset.mem_filter.mpr ⟨hvCa, heq⟩)
      · -- Case 4: Uniformly `-`, so `Q ja \ C_a ⊆ C_{a-1}`. Use right wing of `D_{ja}`!
        have hjaN : isNeg ja := by
          rcases hpos_or_neg ja (hia_le_pa.trans hpa_le_ja) le_rfl with hP | hN
          · exact absurd ⟨⟨ja, hia_le_pa.trans hpa_le_ja, le_rfl, hP⟩,
              ⟨ia, le_rfl, hia_le_pa.trans hpa_le_ja, hiaN⟩⟩ hBoth
          · exact hN
        have hallN : ∀ w ∈ Q ja, W.P.part w ≠ a → (W.P.part w : ℕ) + 1 = (a : ℕ) := by
          intro w hwQ hne
          obtain ⟨wN, hwNQ, hN⟩ := hjaN
          rcases hQ_parts a ja (hCa_sub_Q ja (hia_le_pa.trans hpa_le_ja) le_rfl) w hwQ with
            hneg | heq | hpos
          · exact hneg
          · exact absurd heq hne
          · exact absurd (hQ_one_side a ja wN w hwNQ hwQ hN hpos) id
        have ham : 0 < (a : ℕ) := by
          obtain ⟨wN, _, hN⟩ := hjaN
          omega
        let am : Fin m := ⟨(a : ℕ) - 1, by omega⟩
        have hcond1' : ∀ w ∈ Q ja, W.P.part w ≠ a → rightCliqueIdx hQ w = ja := by
          intro w hwQ hne
          have hw_am : W.P.part w = am := Fin.ext (by
            have := hallN w hwQ hne; dsimp only [am]; omega)
          apply le_antisymm _ (le_rightCliqueIdx_of_mem hQ hwQ)
          by_contra hgt
          push Not at hgt
          have hja1_lt : (ja : ℕ) + 1 < t := by have := (rightCliqueIdx hQ w).isLt; omega
          let jp : Fin t := ⟨(ja : ℕ) + 1, hja1_lt⟩
          have hja_lt_jp : ja < jp := by change (ja : ℕ) < (ja : ℕ) + 1; omega
          have hw_jp : w ∈ Q jp := by
            rw [mem_clique_iff_between_endpoints hQ]
            have : (jp : ℕ) ≤ (rightCliqueIdx hQ w : ℕ) := by
              have : (ja : ℕ) < (rightCliqueIdx hQ w : ℕ) := hgt
              dsimp only [jp]; omega
            exact ⟨(leftCliqueIdx_le_of_mem hQ hwQ).trans hja_lt_jp.le, this⟩
          have hQjp_sub : ∀ y ∈ Q jp, W.P.part y = am ∨ W.P.part y = a := by
            intro y hy
            by_cases hyw : y = w
            · exact Or.inl (hyw ▸ hw_am)
            · have hadj := hQ.isClique jp hy hw_jp hyw
              have h1 := W.P.dist_le_one hadj
              have h2 := W.P.dist_le_one hadj.symm
              rw [hw_am] at h1 h2
              dsimp only [am] at h1 h2
              by_cases hyam2 : (W.P.part y : ℕ) + 2 = (a : ℕ)
              · exfalso
                have hy_pam2 : y ∈ Q (W.p (W.P.part y)) := W.fiber_sub _ y rfl
                have hlt_pa : W.p (W.P.part y) < W.p a :=
                  hmono (show W.P.part y < a by change (W.P.part y : ℕ) < (a : ℕ); omega)
                have hy_pa : y ∈ Q (W.p a) :=
                  hQ.consecutive y hlt_pa.le (hpa_le_ja.trans hja_lt_jp.le) hy_pam2 hy
                obtain ⟨v₀, hv₀⟩ := hsurj a
                have hyv₀ : y ≠ v₀ := fun h ↦ by subst h; rw [hv₀] at hyam2; omega
                have hadj' := hQ.isClique (W.p a) hy_pa (W.fiber_sub a v₀ hv₀) hyv₀
                have := W.P.dist_le_one hadj'.symm
                rw [hv₀] at this; omega
              · have hcases : (W.P.part y : ℕ) = (a : ℕ) - 1 ∨ (W.P.part y : ℕ) = (a : ℕ) := by
                  omega
                rcases hcases with h | h
                · exact Or.inl (Fin.ext h)
                · exact Or.inr (Fin.ext h)
          have hex_diff : ∃ y ∈ Q jp, y ∉ Q ja := by
            by_contra hall
            push Not at hall
            have hEq : Q jp = Q ja := (hQ.maximal jp).eq_of_le (hQ.isClique ja) hall
            exact hja_lt_jp.ne' (hQ.injective hEq)
          obtain ⟨y, hyjp, hy_not_ja⟩ := hex_diff
          rcases hQjp_sub y hyjp with hyam | hya
          · have hy_pam : y ∈ Q (W.p am) := W.fiber_sub am y hyam
            have hpam_lt_ja : W.p am < ja :=
              (hpm_lt_ia ham).trans_le (hia_le_pa.trans hpa_le_ja)
            exact hy_not_ja (hQ.consecutive y hpam_lt_ja.le hja_lt_jp.le hy_pam hyjp)
          · exact hy_not_ja (hCa_sub_Q ja (hia_le_pa.trans hpa_le_ja) le_rfl y hya)
        have hcond2' : ∀ v : V, W.P.part v = a → rightCliqueIdx hQ v = ja →
            ∀ w ∈ Q ja, W.P.part w ≠ a → leftCliqueIdx hQ w < leftCliqueIdx hQ v := by
          intro v hv hrv w hwQ hne
          have hw_am : W.P.part w = am := Fin.ext (by
            have := hallN w hwQ hne; dsimp only [am]; omega)
          by_contra hge
          push Not at hge
          have hpam_lt_pa : W.p am < W.p a :=
            hmono (show am < a by change (a : ℕ) - 1 < (a : ℕ); omega)
          have hw_pa : w ∈ Q (W.p a) :=
            hQ.consecutive w hpam_lt_pa.le hpa_le_ja (W.fiber_sub am w hw_am) hwQ
          have hno_left : ∀ u : V, G.Adj u w → (am : ℕ) ≤ (W.P.part u : ℕ) := by
            intro u hadj
            by_contra hlt_u
            push Not at hlt_u
            have hu_le : (W.P.part u : ℕ) + 2 = (a : ℕ) := by
              have := W.P.dist_le_one hadj.symm
              rw [hw_am] at this; dsimp only [am] at this hlt_u; omega
            obtain ⟨r, hur, hwr⟩ := hQ.exists_mem_of_adj hadj
            have hu_notin : u ∉ Q (W.p a) := by
              intro hupa
              have huv : u ≠ v := fun h ↦ by subst h; rw [hv] at hu_le; omega
              have hadj_uv := hQ.isClique (W.p a) hupa (W.fiber_sub a v hv) huv
              have := W.P.dist_le_one hadj_uv.symm
              rw [hv] at this; omega
            have hpu_lt : W.p (W.P.part u) < W.p a :=
              hmono (show W.P.part u < a by change (W.P.part u : ℕ) < (a : ℕ); omega)
            have hr_lt : r < W.p a := by
              by_contra hge_r
              push Not at hge_r
              exact hu_notin (hQ.consecutive u hpu_lt.le hge_r (W.fiber_sub _ u rfl) hur)
            have hlw_le_r : leftCliqueIdx hQ w ≤ r := leftCliqueIdx_le_of_mem hQ hwr
            have hv_r : v ∈ Q r := by
              rw [mem_clique_iff_between_endpoints hQ, hrv]
              exact ⟨hge.trans hlw_le_r, hr_lt.le.trans hpa_le_ja⟩
            have huv : u ≠ v := fun h ↦ by subst h; rw [hv] at hu_le; omega
            have hadj_uv := hQ.isClique r hur hv_r huv
            have := W.P.dist_le_one hadj_uv.symm
            rw [hv] at this; omega
          have ham1 : (am : ℕ) + 1 < m := by dsimp only [am]; omega
          have ham1_eq : (⟨(am : ℕ) + 1, ham1⟩ : Fin m) = a :=
            Fin.ext (by dsimp only [am]; omega)
          exact hno_right_shift am ham1 w hw_am (ham1_eq.symm ▸ hw_pa) hno_left
        let CaR : Finset V := Ca.filter (fun v ↦ rightCliqueIdx hQ v = ja)
        have hCaR_ne : CaR.Nonempty := by
          obtain ⟨v, hvCa, hrv⟩ := Finset.exists_mem_eq_inf' hCa_ne (rightCliqueIdx hQ)
          exact ⟨v, Finset.mem_filter.mpr ⟨hvCa, hrv.symm⟩⟩
        obtain ⟨v₀, hv₀R, hv₀L⟩ := Finset.exists_mem_eq_inf' hCaR_ne (leftCliqueIdx hQ)
        have hv₀_a : W.P.part v₀ = a := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₀R).1).2
        have hv₀_r : rightCliqueIdx hQ v₀ = ja := (Finset.mem_filter.mp hv₀R).2
        refine Or.inr (Or.inr (Or.inr ⟨v₀, fun v ↦ ?_⟩))
        rw [hv₀_r]
        constructor
        · rintro ⟨hvQ, hcond⟩
          by_contra hne
          have hrv := hcond1' v hvQ hne
          rcases hcond with hgt | hle_l
          · rw [hrv] at hgt; exact lt_irrefl _ hgt
          · have hlt_l := hcond2' v₀ hv₀_a hv₀_r v hvQ hne
            exact not_lt_of_ge hle_l hlt_l
        · intro hva
          refine ⟨hCa_sub_Q ja (hia_le_pa.trans hpa_le_ja) le_rfl v hva, ?_⟩
          have hvCa : v ∈ Ca := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hva⟩
          have hrv_ge : ja ≤ rightCliqueIdx hQ v := Finset.inf'_le (f := rightCliqueIdx hQ) hvCa
          rcases lt_or_eq_of_le hrv_ge with hgt | heq
          · exact Or.inl hgt
          · right
            rw [← hv₀L]
            exact Finset.inf'_le (f := leftCliqueIdx hQ) (Finset.mem_filter.mpr ⟨hvCa, heq.symm⟩)

/-- Lifting from connected components: if `G` is a finite `EHIG` with clique ordering `Q`, then
its canonical interval representation `H_G` is exactly hittable. -/
private lemma canonical_exactlyHittable_of_ehig (hQ : IsCliqueOrdering G t Q)
    (hEH : IsExactlyHittableIntervalGraph G) :
    (canonicalIntervalModel hQ).IsExactlyHittable := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · rw [IntervalModel.isExactlyHittable_iff]
    exact ⟨∅, IntervalModel.isExactHittingSet_iff.mpr fun v ↦ isEmptyElim v⟩
  · have hQ_ne : ∀ i : Fin t, (Q i).Nonempty := by
      intro i
      by_contra hEmp
      rw [Set.not_nonempty_iff_eq_empty] at hEmp
      obtain ⟨v₀⟩ := hNonempty
      have hcl : G.IsClique ({v₀} : Set V) := by simp
      have hEq := (hQ.maximal i).eq_of_le hcl (by simp [hEmp])
      have : v₀ ∈ Q i := hEq ▸ Set.mem_singleton v₀
      simp [hEmp] at this
    let compOf (i : Fin t) : G.ConnectedComponent :=
      G.connectedComponentMk (Classical.choose (hQ_ne i))
    have hcompOf_eq : ∀ (i : Fin t) (v : V), v ∈ Q i → G.connectedComponentMk v = compOf i := by
      intro i v hv
      let w := Classical.choose (hQ_ne i)
      have hw : w ∈ Q i := Classical.choose_spec (hQ_ne i)
      by_cases h : v = w
      · exact h ▸ rfl
      · exact ConnectedComponent.sound (Adj.reachable (hQ.isClique i hv hw h))
    have hcomp_convex : ∀ (K : G.ConnectedComponent) {i j k : Fin t},
        i ≤ j → j ≤ k → compOf i = K → compOf k = K → compOf j = K := by
      intro K i j k hij hjk hi hk
      obtain ⟨u, hu⟩ := hQ_ne i
      obtain ⟨w, hw⟩ := hQ_ne k
      have hreach : G.Reachable u w :=
        ConnectedComponent.exact ((hcompOf_eq i u hu).trans (hi.trans (hk.symm.trans
          (hcompOf_eq k w hw).symm)))
      obtain ⟨p⟩ := hreach
      have hwalk : ∀ {a b : V} (q : G.Walk a b),
          G.connectedComponentMk a = K →
          (∃ r ≤ j, a ∈ Q r) → (∃ s ≥ j, b ∈ Q s) → ∃ x ∈ Q j, G.connectedComponentMk x = K := by
        intro a b q haK ⟨r, hr, har⟩ ⟨s, hs, hbs⟩
        induction q generalizing r with
        | @nil u =>
          exact ⟨u, hQ.consecutive u hr hs har hbs, haK⟩
        | @cons a c b hadj rest ih =>
          obtain ⟨m, ham, hcm⟩ := hQ.exists_mem_of_adj hadj
          by_cases hm : m ≤ j
          · exact ih (by rw [← haK]; exact (ConnectedComponent.sound hadj.reachable).symm)
              m hm hcm hbs
          · push Not at hm
            exact ⟨a, hQ.consecutive a hr hm.le har ham, haK⟩
      obtain ⟨x, hxQ, hxK⟩ := hwalk p ((hcompOf_eq i u hu).trans hi) ⟨i, hij, hu⟩ ⟨k, hjk, hw⟩
      exact (hcompOf_eq j x hxQ).symm.trans hxK
    have hex_comp : ∀ K : G.ConnectedComponent,
        ∃ S : Set (Fin (canonicalNumPts hQ)),
          (∀ v : V, G.connectedComponentMk v = K →
            ∃! x, x ∈ S ∧ x ∈ ((canonicalIntervalModel hQ).interval v).toSet) ∧
          (∀ x ∈ S, ∀ v : V, x ∈ ((canonicalIntervalModel hQ).interval v).toSet →
            G.connectedComponentMk v = K) := by
      intro K
      let idxK : Finset (Fin t) := Finset.univ.filter (fun i ↦ compOf i = K)
      let tK : ℕ := idxK.card
      let embK : Fin tK ↪o Fin t := idxK.orderEmbOfFin rfl
      have hmem_emb : ∀ i ∈ idxK, ∃ a : Fin tK, embK a = i := fun i hi ↦ by
        have : i ∈ Set.range embK := by rw [Finset.range_orderEmbOfFin]; exact hi
        exact this
      have hembK_comp : ∀ a : Fin tK, compOf (embK a) = K := fun a ↦
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem idxK rfl a)).2
      let GK : SimpleGraph K.supp := G.induce K.supp
      have hGK_conn : GK.Connected := by
        have : Nonempty K.supp := K.nonempty_supp.to_subtype
        refine Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_
        have hreach : G.Reachable u v := ConnectedComponent.exact (hu.trans hv.symm)
        obtain ⟨p⟩ := hreach
        have hmem_supp : ∀ z ∈ p.support, z ∈ K.supp := by
          intro z hz
          have huz : G.Reachable u z := by
            obtain ⟨q, _, _⟩ := Walk.mem_support_iff_exists_append.mp hz
            exact ⟨q⟩
          exact (ConnectedComponent.sound huz).symm.trans hu
        let rec liftP : ∀ {a b : V} (q : G.Walk a b),
            (∀ z ∈ q.support, z ∈ K.supp) → ∀ (ha : a ∈ K.supp) (hb : b ∈ K.supp),
            GK.Walk ⟨a, ha⟩ ⟨b, hb⟩
          | _, _, .nil, _, _, _ => .nil
          | a, _, .cons (v := c) hadj rest, hq, ha, hb =>
            have hc : c ∈ K.supp := hq c (List.mem_cons_of_mem _ (Walk.start_mem_support _))
            .cons (show GK.Adj ⟨a, ha⟩ ⟨c, hc⟩ from hadj)
              (liftP rest (fun z hz ↦ hq z (List.mem_cons_of_mem _ hz)) hc hb)
        exact ⟨liftP p hmem_supp hu hv⟩
      let QK : Fin tK → Set K.supp := fun a ↦ {v : K.supp | v.1 ∈ Q (embK a)}
      have hQK : IsCliqueOrdering GK tK QK := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro a b hab
          apply embK.injective
          apply hQ.injective
          ext v
          constructor
          · intro hv
            have hvK : v ∈ K.supp := (hcompOf_eq (embK a) v hv).trans (hembK_comp a)
            have : (⟨v, hvK⟩ : K.supp) ∈ QK a := hv
            rw [hab] at this
            exact this
          · intro hv
            have hvK : v ∈ K.supp := (hcompOf_eq (embK b) v hv).trans (hembK_comp b)
            have : (⟨v, hvK⟩ : K.supp) ∈ QK b := hv
            rw [← hab] at this
            exact this
        · intro a
          refine ⟨fun u hu v hv hne ↦ hQ.isClique (embK a) hu hv (Subtype.coe_ne_coe.mpr hne), ?_⟩
          intro C hC hsub
          have hC_G : G.IsClique (Subtype.val '' C) := by
            rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
            exact hC hu hv (fun h ↦ hne (congrArg Subtype.val h))
          have hsub_G : Q (embK a) ⊆ Subtype.val '' C := by
            intro v hv
            have hvK : v ∈ K.supp := (hcompOf_eq (embK a) v hv).trans (hembK_comp a)
            exact ⟨⟨v, hvK⟩, hsub hv, rfl⟩
          have hEq := (hQ.maximal (embK a)).eq_of_le hC_G hsub_G
          intro v hv
          change v.1 ∈ Q (embK a)
          rw [hEq]
          exact ⟨v, hv, rfl⟩
        · intro C hC
          have hC_G : G.IsClique (Subtype.val '' C) := by
            rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
            exact hC.prop hu hv (fun h ↦ hne (congrArg Subtype.val h))
          have hC_max : Maximal G.IsClique (Subtype.val '' C) := by
            refine ⟨hC_G, fun D hD hsub ↦ ?_⟩
            have hC_ne : C.Nonempty := by
              by_contra hEmp
              rw [Set.not_nonempty_iff_eq_empty] at hEmp
              obtain ⟨v₀, hv₀⟩ := K.nonempty_supp
              have hcl : GK.IsClique ({⟨v₀, hv₀⟩} : Set K.supp) := by simp
              have hEq := hC.eq_of_le hcl (by simp [hEmp])
              have : (⟨v₀, hv₀⟩ : K.supp) ∈ C := hEq ▸ Set.mem_singleton _
              simp [hEmp] at this
            obtain ⟨u₀, hu₀⟩ := hC_ne
            have hD_sub_K : D ⊆ K.supp := by
              intro w hw
              by_cases hwu : w = u₀.1
              · exact hwu ▸ u₀.2
              · have hadj := hD hw (hsub ⟨u₀, hu₀, rfl⟩) hwu
                exact (ConnectedComponent.sound hadj.reachable).trans u₀.2
            let D' : Set K.supp := {x : K.supp | x.1 ∈ D}
            have hD'_cl : GK.IsClique D' := fun x hx y hy hne ↦
              hD hx hy (Subtype.coe_ne_coe.mpr hne)
            have hsub' : C ⊆ D' := fun x hx ↦ hsub ⟨x, hx, rfl⟩
            have hEq' := hC.eq_of_le hD'_cl hsub'
            intro w hw
            have hw' : (⟨w, hD_sub_K hw⟩ : K.supp) ∈ C := by rw [hEq']; exact hw
            exact ⟨⟨w, hD_sub_K hw⟩, hw', rfl⟩
          obtain ⟨i, hi⟩ := hQ.surj_maximal (Subtype.val '' C) hC_max
          obtain ⟨v, hv⟩ := hQ_ne i
          have hvC : v ∈ Subtype.val '' C := hi ▸ hv
          obtain ⟨u, _, rfl⟩ := hvC
          have hiK : i ∈ idxK := Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, (hcompOf_eq i u.1 hv).symm.trans u.2⟩
          obtain ⟨a, ha⟩ := hmem_emb i hiK
          refine ⟨a, ?_⟩
          ext x
          change x.1 ∈ Q (embK a) ↔ x ∈ C
          rw [ha, hi]
          exact ⟨fun ⟨y, hy, heq⟩ ↦ (Subtype.ext heq) ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
        · intro v a b c hab hbc ha hc
          exact hQ.consecutive v.1 (embK.monotone hab) (embK.monotone hbc) ha hc
      have hGK_eh : HasOrderedCliquePartition GK :=
        (ehig_iff_hasOrderedCliquePartition
          ((isIntervalGraph_iff_exists_cliqueOrdering GK).mpr ⟨tK, QK, hQK⟩)).mp
          (hEH.of_embedding (Embedding.induce K.supp))
      obtain ⟨mK, partK, hpartK⟩ := exists_canonical_hit_partition_of_connected hGK_conn hQK hGK_eh
      have hlr_eq : ∀ v : K.supp,
          embK (leftCliqueIdx hQK v) = leftCliqueIdx hQ v.1 ∧
          embK (rightCliqueIdx hQK v) = rightCliqueIdx hQ v.1 := by
        intro v
        have hmem_l : v.1 ∈ Q (embK (leftCliqueIdx hQK v)) := leftCliqueIdx_mem hQK v
        have hmem_r : v.1 ∈ Q (embK (rightCliqueIdx hQK v)) := rightCliqueIdx_mem hQK v
        have hmem_l' : leftCliqueIdx hQ v.1 ∈ idxK := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hcompOf_eq _ v.1 (leftCliqueIdx_mem hQ v.1)).symm.trans v.2⟩
        have hmem_r' : rightCliqueIdx hQ v.1 ∈ idxK := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hcompOf_eq _ v.1 (rightCliqueIdx_mem hQ v.1)).symm.trans v.2⟩
        obtain ⟨aL, haL⟩ := hmem_emb _ hmem_l'
        obtain ⟨aR, haR⟩ := hmem_emb _ hmem_r'
        have hvL : v ∈ QK aL := by
          change v.1 ∈ Q (embK aL); rw [haL]; exact leftCliqueIdx_mem hQ v.1
        have hvR : v ∈ QK aR := by
          change v.1 ∈ Q (embK aR); rw [haR]; exact rightCliqueIdx_mem hQ v.1
        exact ⟨le_antisymm (haL ▸ embK.monotone (leftCliqueIdx_le_of_mem hQK hvL))
            (leftCliqueIdx_le_of_mem hQ hmem_l),
          le_antisymm (le_rightCliqueIdx_of_mem hQ hmem_r)
            (haR ▸ embK.monotone (le_rightCliqueIdx_of_mem hQK hvR))⟩
      -- Map each fiber `a : Fin mK` directly to its canonical hitting point in `H_G`.
      have hex_pt : ∀ a : Fin mK, ∃ y : Fin (canonicalNumPts hQ),
          (∀ v : K.supp, y ∈ ((canonicalIntervalModel hQ).interval v.1).toSet ↔ partK v = a) ∧
          (∀ w : V, y ∈ ((canonicalIntervalModel hQ).interval w).toSet →
            G.connectedComponentMk w = K) := by
        intro a
        rcases hpartK a with ⟨k, hk⟩ | ⟨k, hk_lt, hk⟩ | ⟨v₀, hv₀⟩ | ⟨v₀, hv₀⟩
        · refine ⟨gadgetZeroPt hQ (embK k), fun v ↦ ?_, fun w hw ↦ ?_⟩
          · rw [hitSet_zeroPt hQ (embK k) v.1]; exact hk v
          · exact (hcompOf_eq _ w ((hitSet_zeroPt hQ (embK k) w).mp hw)).trans (hembK_comp k)
        · let k1 : Fin tK := ⟨(k : ℕ) + 1, hk_lt⟩
          have hemb_adj : (embK k : ℕ) + 1 = (embK k1 : ℕ) := by
            have hlt : (embK k : ℕ) < (embK k1 : ℕ) :=
              embK.strictMono (show k < k1 by change (k : ℕ) < (k : ℕ) + 1; omega)
            by_contra hne
            have hmid_lt : (embK k : ℕ) + 1 < t := by have := (embK k1).isLt; omega
            let mid : Fin t := ⟨(embK k : ℕ) + 1, hmid_lt⟩
            have hmid_comp : compOf mid = K :=
              hcomp_convex K (show embK k ≤ mid by change (embK k : ℕ) ≤ (embK k : ℕ) + 1; omega)
                (show mid ≤ embK k1 by change (embK k : ℕ) + 1 ≤ (embK k1 : ℕ); omega)
                (hembK_comp k) (hembK_comp k1)
            have hmid_mem : mid ∈ idxK := Finset.mem_filter.mpr ⟨Finset.mem_univ mid, hmid_comp⟩
            obtain ⟨b, hb⟩ := hmem_emb mid hmid_mem
            have h1 : k < b := embK.lt_iff_lt.mp (by
              rw [hb]; change (embK k : ℕ) < (embK k : ℕ) + 1; omega)
            have h2 : b < k1 := embK.lt_iff_lt.mp (by
              rw [hb]; change (embK k : ℕ) + 1 < (embK k1 : ℕ); omega)
            have : (k : ℕ) < (b : ℕ) := h1
            have : (b : ℕ) < (k : ℕ) + 1 := h2
            omega
          have hemb1_lt : (embK k : ℕ) + 1 < t := by have := (embK k1).isLt; omega
          have hemb1_eq : (⟨(embK k : ℕ) + 1, hemb1_lt⟩ : Fin t) = embK k1 := Fin.ext hemb_adj
          refine ⟨gadgetBridgePt hQ (embK k), fun v ↦ ?_, fun w hw ↦ ?_⟩
          · rw [hitSet_bridgePt hQ (embK k) hemb1_lt v.1, hemb1_eq]; exact hk v
          · exact (hcompOf_eq _ w ((hitSet_bridgePt hQ (embK k) hemb1_lt w).mp hw).1).trans
              (hembK_comp k)
        · refine ⟨((canonicalIntervalModel hQ).interval v₀.1).left, fun v ↦ ?_, fun w hw ↦ ?_⟩
          · rw [hitSet_leftWingPt hQ v₀.1 v.1, ← (hlr_eq v₀).1, ← (hlr_eq v₀).2,
              ← (hlr_eq v).1, ← (hlr_eq v).2]
            simp only [embK.lt_iff_lt, embK.le_iff_le]
            exact hv₀ v
          · have hmem := ((hitSet_leftWingPt hQ v₀.1 w).mp hw).1
            rw [← (hlr_eq v₀).1] at hmem
            exact (hcompOf_eq _ w hmem).trans (hembK_comp _)
        · refine ⟨((canonicalIntervalModel hQ).interval v₀.1).right, fun v ↦ ?_, fun w hw ↦ ?_⟩
          · rw [hitSet_rightWingPt hQ v₀.1 v.1, ← (hlr_eq v₀).1, ← (hlr_eq v₀).2,
              ← (hlr_eq v).1, ← (hlr_eq v).2]
            simp only [embK.lt_iff_lt, embK.le_iff_le]
            exact hv₀ v
          · have hmem := ((hitSet_rightWingPt hQ v₀.1 w).mp hw).1
            rw [← (hlr_eq v₀).2] at hmem
            exact (hcompOf_eq _ w hmem).trans (hembK_comp _)
      let hitPt : Fin mK → Fin (canonicalNumPts hQ) := fun a ↦ Classical.choose (hex_pt a)
      have hhit_spec : ∀ a : Fin mK,
          (∀ v : K.supp, hitPt a ∈ ((canonicalIntervalModel hQ).interval v.1).toSet ↔
            partK v = a) ∧
          (∀ w : V, hitPt a ∈ ((canonicalIntervalModel hQ).interval w).toSet →
            G.connectedComponentMk w = K) :=
        fun a ↦ Classical.choose_spec (hex_pt a)
      refine ⟨Set.range hitPt, ?_, ?_⟩
      · intro v hvK
        let vk : K.supp := ⟨v, hvK⟩
        refine ⟨hitPt (partK vk),
          ⟨⟨partK vk, rfl⟩, (hhit_spec (partK vk)).1 vk |>.mpr rfl⟩, ?_⟩
        rintro y ⟨⟨a, rfl⟩, hyv⟩
        have hEq : partK vk = a := (hhit_spec a).1 vk |>.mp hyv
        rw [hEq]
      · rintro y ⟨a, rfl⟩ w hw
        exact (hhit_spec a).2 w hw
    let compSet (K : G.ConnectedComponent) : Set (Fin (canonicalNumPts hQ)) :=
      Classical.choose (hex_comp K)
    have hcompSet_spec (K : G.ConnectedComponent) := Classical.choose_spec (hex_comp K)
    rw [IntervalModel.isExactlyHittable_iff]
    refine ⟨⋃ K : G.ConnectedComponent, compSet K,
      IntervalModel.isExactHittingSet_iff.mpr fun v ↦ ?_⟩
    let K := G.connectedComponentMk v
    obtain ⟨x, ⟨hxK, hxv⟩, huniq⟩ := (hcompSet_spec K).1 v rfl
    refine ⟨x, ⟨Set.mem_iUnion.mpr ⟨K, hxK⟩, hxv⟩, ?_⟩
    rintro y ⟨hyU, hyv⟩
    obtain ⟨K', hyK'⟩ := Set.mem_iUnion.mp hyU
    have hK'eq : K = K' := (hcompSet_spec K').2 y hyK' v hyv
    subst hK'eq
    exact huniq y ⟨hyK', hyv⟩

/-- **Theorem 2 (`thm:EHIHeqEHIG`, `main.tex:120-122`)**: Let `G` be a finite interval graph and
let `H_G` be its canonical interval representation constructed from any maximal-clique linear
ordering `Q`. Then `G` is an `EHIG` if and only if `H_G` is exactly hittable. -/
theorem thm_ehig_iff_canonical_eh (hQ : IsCliqueOrdering G t Q) :
    IsExactlyHittableIntervalGraph G ↔ (canonicalIntervalModel hQ).IsExactlyHittable := by
  constructor
  · exact canonical_exactlyHittable_of_ehig hQ
  · intro hCan
    rw [isExactlyHittableIntervalGraph_iff]
    exact ⟨canonicalNumPts hQ, canonicalIntervalModel hQ, hCan⟩

end TheoremTwoProof

end Papers.arxiv_2301_00387
