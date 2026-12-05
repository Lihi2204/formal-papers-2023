module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linsong Wei, Yuqi Xu, Weihua Yang, Yunxia
   Zhang, "A Characterization of $4$-Connected Graphs with no $ K_{3,3}+v $-Minor",
   arXiv:2310.12283, https://arxiv.org/abs/2310.12283. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12283.MinimalSplitReduction

/-!
# Splits and Edge Additions of $\Gamma_2$ and $\Gamma_3$

This module formalizes Lemmas 3.4–3.7 of Wei, Xu, Yang, and Zhang (`arXiv:2310.12283`) under
standard Lean axioms,
together with the $\Gamma_3$ counterexample:

1. **Minors in $\Gamma_3$ and edge additions to $\Gamma_2, \Gamma_3$ (`isMinor_k33PlusV_gamma3`,
   `isMinor_k33PlusV_of_edgeAddition_gamma2`, `lem3_4_isMinor_k33PlusV_of_edgeAddition_gamma3`)**:
   $\Gamma_3$ already contains $K_{3,3}+v$ as a minor, as does every single-edge addition to
   $\Gamma_2$ or $\Gamma_3$.
2. **Degree-$6$ splits of $\Gamma_1$ and the $\Gamma_3$ counterexample
   (`lem3_5_isFourSplitAt_gamma1_deg_six_iff`,
   `isVertexConnected_four_and_isFourSplitAt_and_isMinor_k33PlusV_gamma3`)**: $\Gamma_2$ is the
   unique $(K_{3,3}+v)$-minor-free $4$-split of the degree-$6$ vertex of $\Gamma_1$, whereas
   $\Gamma_3$ is a $4$-connected $4$-split containing $K_{3,3}+v$.
3. **Splits of $\Gamma_2$ and $\Gamma_3$ (`lem3_6_isMinor_k33PlusV_of_isFourSplit_gamma2`,
   `lem3_7_isMinor_k33PlusV_of_isFourSplit_gamma3`)**: every $4$-split of $\Gamma_2$ or $\Gamma_3$
   contains $K_{3,3}+v$ as a minor.

## Main declarations

* `Papers.arxiv_2310_12283.isMinor_k33PlusV_gamma3`
* `Papers.arxiv_2310_12283.isMinor_k33PlusV_of_edgeAddition_gamma2`
* `Papers.arxiv_2310_12283.lem3_4_isMinor_k33PlusV_of_edgeAddition_gamma3`
* `Papers.arxiv_2310_12283.lem3_5_isFourSplitAt_gamma1_deg_six_iff`
* `Papers.arxiv_2310_12283.isVertexConnected_four_and_isFourSplitAt_and_isMinor_k33PlusV_gamma3`
* `Papers.arxiv_2310_12283.lem3_6_isMinor_k33PlusV_of_isFourSplit_gamma2`
* `Papers.arxiv_2310_12283.lem3_7_isMinor_k33PlusV_of_isFourSplit_gamma3`

## Source correspondence

Corresponds to `\label{lem3.4}`, and `\label{lem3.7}` in
Section 3 of `arXiv:2310.12283`
(`A_characterization_of_4-connected_graphs_with_no_K3,3+v-minor.tex`).

## Formalization Notes

* In `\label{lem3.5}` (and the proof of `\label{lem3.4}`), $\Gamma_3 = \Gamma_2 + a v_1$ is
  listed alongside $\Gamma_2$ as $(K_{3,3}+v)$-minor-free. Since $\mathrm{Aut}(\Gamma_2)$ acts
  transitively on all $12$ non-edges of $\Gamma_2 \cong K_4 \square K_2$, $\Gamma_3$ contains
  $K_{3,3}+v$ as a minor upon contracting edge $v_2 v_6$ (`isMinor_k33PlusV_gamma3`,
  `isVertexConnected_four_and_isFourSplitAt_and_isMinor_k33PlusV_gamma3`); removing $\Gamma_3$
  from `\label{lem3.5}` yields the sharp characterization
  `lem3_5_isFourSplitAt_gamma1_deg_six_iff`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_12283

open SimpleGraph
open scoped Papers.arxiv_2310_12283

/-! ### Automorphisms of $\Gamma_2$ -/

private def gamma2UFun : Fin 4 → Fin 8 → Fin 8
  | 0 => id
  | 1 => fun | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 4 | 6 => 6 | 7 => 7
  | 2 => fun | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 5 | 4 => 4 | 5 => 3 | 6 => 6 | 7 => 7
  | 3 => fun | 0 => 7 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5 | 7 => 0

private def gamma2VFun : Fin 3 → Fin 8 → Fin 8
  | 0 => id
  | 1 => fun | 0 => 0 | 1 => 7 | 2 => 2 | 3 => 3 | 4 => 6 | 5 => 5 | 6 => 4 | 7 => 1
  | 2 => fun | 0 => 0 | 1 => 1 | 2 => 7 | 3 => 6 | 4 => 4 | 5 => 5 | 6 => 3 | 7 => 2

private def gamma2NonEdgeFun (k : Fin 12) (x : Fin 8) : Fin 8 :=
  gamma2VFun ⟨k.val / 4, by omega⟩ (gamma2UFun ⟨k.val % 4, Nat.mod_lt _ (by decide)⟩ x)

private lemma gamma2NonEdgeFun_valid (k : Fin 12) :
    (∀ x, gamma2NonEdgeFun k (finInv (gamma2NonEdgeFun k) x) = x) ∧
    (∀ x, finInv (gamma2NonEdgeFun k) (gamma2NonEdgeFun k x) = x) ∧
    (∀ u v, gamma2.Adj (gamma2NonEdgeFun k u) (gamma2NonEdgeFun k v) ↔ gamma2.Adj u v) := by
  revert k; decide

private def gamma2NonEdgeIso (k : Fin 12) : gamma2 ≃g gamma2 :=
  isoOfInvPair (gamma2NonEdgeFun k) (finInv (gamma2NonEdgeFun k))
    (gamma2NonEdgeFun_valid k).1 (gamma2NonEdgeFun_valid k).2.1 (gamma2NonEdgeFun_valid k).2.2

private lemma gamma2NonEdgeIso_coe (k : Fin 12) :
    (gamma2NonEdgeIso k : Fin 8 → Fin 8) = gamma2NonEdgeFun k :=
  isoOfInvPair_coe _ _ _ _ _

/-! ### 4. Lemma 3.4 & Minors in $\Gamma_3$ and $\Gamma_2 + e$ -/

/-- $\Gamma_3$ contains $K_{3,3}+v$ as a minor (obtained by contracting the matching edge
`s(1, 4)`). -/
theorem isMinor_k33PlusV_gamma3 : IsMinor k33PlusV gamma3 := by
  let B : Option (Fin 3 ⊕ Fin 3) → Finset (Fin 8)
    | none => {7}
    | some (.inl 0) => {1, 4}
    | some (.inl 1) => {0}
    | some (.inl 2) => {3}
    | some (.inr 0) => {2}
    | some (.inr 1) => {6}
    | some (.inr 2) => {5}
  exact isMinor_k33PlusV_of_branchMap B (by decide) (by decide) (by decide) (by decide)

private lemma gamma2NonEdgeFun_trans :
    ∀ u v : Fin 8, u ≠ v → ¬ gamma2.Adj u v →
      ∃ k : Fin 12, (gamma2NonEdgeFun k u = 0 ∧ gamma2NonEdgeFun k v = 6) ∨
        (gamma2NonEdgeFun k u = 6 ∧ gamma2NonEdgeFun k v = 0) := by
  decide

/-- Every graph obtained by adding a single new edge to $\Gamma_2$ is isomorphic to $\Gamma_3$ and
therefore contains $K_{3,3}+v$ as a minor. -/
theorem isMinor_k33PlusV_of_edgeAddition_gamma2 {V : Type*} {G : SimpleGraph V}
    (h : IsEdgeAddition gamma2 G) : IsMinor k33PlusV G := by
  obtain ⟨u, v, huv, hnadj, ⟨e⟩⟩ := isEdgeAddition_iff.mp h
  obtain ⟨k, hkuv⟩ := gamma2NonEdgeFun_trans u v huv hnadj
  let g := gamma2NonEdgeIso k
  have hcoe : (g : Fin 8 → Fin 8) = gamma2NonEdgeFun k := gamma2NonEdgeIso_coe k
  have htarget : addEdge gamma2 (g u) (g v) = gamma3 := by
    rw [hcoe]
    rcases hkuv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [addEdge_def, gamma3_def, hu, hv]
    · rw [addEdge_def, gamma3_def, hu, hv, Sym2.eq_swap]
  have hmin : IsMinor k33PlusV (addEdge gamma2 u v) :=
    (Iso.isMinor_congr_right (isoAddEdgeOfAuto g u v)).mpr
      (htarget ▸ isMinor_k33PlusV_gamma3)
  exact (Iso.isMinor_congr_right e).mpr hmin

/-- Every graph obtained by adding a single new edge to `gamma3` contains `k33PlusV` as a
minor. -/
theorem lem3_4_isMinor_k33PlusV_of_edgeAddition_gamma3 {V : Type*} {G : SimpleGraph V}
    (h : IsEdgeAddition gamma3 G) : IsMinor k33PlusV G := by
  obtain ⟨u, v, _, _, ⟨e⟩⟩ := isEdgeAddition_iff.mp h
  exact (Iso.isMinor_congr_right e).mpr
    (isMinor_k33PlusV_gamma3.trans (IsMinor.of_le le_sup_left))

/-! ### 5. 4-Splitting the Degree-6 Vertex of $\Gamma_1$ & Counterexamples -/

private def gamma1SplitThreeEquiv : ({x : Fin 7 // x ≠ 3} ⊕ Bool) ≃ Fin 8 where
  toFun
    | .inl ⟨0, _⟩ => 0
    | .inl ⟨1, _⟩ => 1
    | .inl ⟨2, _⟩ => 2
    | .inl ⟨4, _⟩ => 3
    | .inl ⟨5, _⟩ => 4
    | .inl ⟨6, _⟩ => 5
    | .inr true => 6
    | .inr false => 7
  invFun
    | 0 => .inl ⟨0, by decide⟩
    | 1 => .inl ⟨1, by decide⟩
    | 2 => .inl ⟨2, by decide⟩
    | 3 => .inl ⟨4, by decide⟩
    | 4 => .inl ⟨5, by decide⟩
    | 5 => .inl ⟨6, by decide⟩
    | 6 => .inr true
    | 7 => .inr false
  left_inv u := by
    rcases u with ⟨x, hx⟩ | (_ | _)
    · fin_cases x <;> first | rfl | exact (hx rfl).elim
    · rfl
    · rfl
  right_inv y := by fin_cases y <;> rfl

private def gamma1SplitGamma2Iso :
    finFourSplit gamma1 3 {0, 1, 2} {4, 5, 6} ≃g gamma2 where
  toEquiv := gamma1SplitThreeEquiv
  map_rel_iff' {u w} := by
    (rcases u with ⟨x, hx⟩ | (_ | _) <;> [fin_cases x; skip; skip] <;>
      try exact (hx rfl).elim) <;>
    (rcases w with ⟨y, hy⟩ | (_ | _) <;> [fin_cases y; skip; skip] <;>
      try exact (hy rfl).elim) <;>
    decide +revert

private def gamma1SplitGamma3Iso :
    finFourSplit gamma1 3 {0, 1, 2} {0, 4, 5, 6} ≃g gamma3 where
  toEquiv := gamma1SplitThreeEquiv
  map_rel_iff' {u w} := by
    (rcases u with ⟨x, hx⟩ | (_ | _) <;> [fin_cases x; skip; skip] <;>
      try exact (hx rfl).elim) <;>
    (rcases w with ⟨y, hy⟩ | (_ | _) <;> [fin_cases y; skip; skip] <;>
      try exact (hy rfl).elim) <;>
    decide +revert

private lemma isMinor_k33PlusV_gamma1_deg6_other {A₀ B₀ : Finset (Fin 7)}
    (hAB : (A₀ = {0, 1, 6} ∧ B₀ = {2, 4, 5}) ∨ (A₀ = {0, 1, 4} ∧ B₀ = {2, 5, 6})) :
    IsMinor k33PlusV (finFourSplit gamma1 3 A₀ B₀) := by
  let B : Option (Fin 3 ⊕ Fin 3) → Finset ({x : Fin 7 // x ≠ 3} ⊕ Bool)
    | none => {splitInl 0}
    | some (.inl 0) => {splitInl 4, splitInl 6}
    | some (.inl 1) => {splitInl 1}
    | some (.inl 2) => {.inr true}
    | some (.inr 0) => {splitInl 2}
    | some (.inr 1) => {.inr false}
    | some (.inr 2) => {splitInl 5}
  rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact isMinor_k33PlusV_of_branchMap B (by decide) (by decide) (by decide) (by decide)

private def gamma1S3Fun : Fin 6 → Fin 7 → Fin 7
  | 0 => id
  | 1 => fun | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5
  | 2 => fun | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 6 | 5 => 5 | 6 => 4
  | 3 => fun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 4 | 6 => 6
  | 4 => fun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 6 | 5 => 4 | 6 => 5
  | 5 => fun | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 6 | 6 => 4

private lemma gamma1S3Fun_valid (i : Fin 6) :
    (∀ x, gamma1S3Fun i (finInv (gamma1S3Fun i) x) = x) ∧
    (∀ x, finInv (gamma1S3Fun i) (gamma1S3Fun i x) = x) ∧
    gamma1S3Fun i 3 = 3 ∧
    (∀ u v, gamma1.Adj (gamma1S3Fun i u) (gamma1S3Fun i v) ↔ gamma1.Adj u v) := by
  revert i; decide

private def gamma1S3Iso (i : Fin 6) : gamma1 ≃g gamma1 :=
  isoOfInvPair (gamma1S3Fun i) (finInv (gamma1S3Fun i))
    (gamma1S3Fun_valid i).1 (gamma1S3Fun_valid i).2.1 (gamma1S3Fun_valid i).2.2.2

private lemma gamma1S3Iso_coe (i : Fin 6) :
    (gamma1S3Iso i : Fin 7 → Fin 7) = gamma1S3Fun i :=
  isoOfInvPair_coe _ _ _ _ _

private def gamma1Nbr3 : Finset (Fin 7) := {0, 1, 2, 4, 5, 6}

private lemma neighborFinset_gamma1_three : gamma1.neighborFinset 3 = gamma1Nbr3 := by decide

private lemma gamma1_deg6_minimal_orbits :
    ∀ x ∈ gamma1Nbr3, ∀ y ∈ gamma1Nbr3, ∀ z ∈ gamma1Nbr3,
      x ≠ y → x ≠ z → y ≠ z →
        let A₀ : Finset (Fin 7) := {x, y, z}
        let B₀ : Finset (Fin 7) := gamma1Nbr3 \ {x, y, z}
        ∃ i : Fin 6,
          let f := gamma1S3Fun i
          ((mapsToFinset f A₀ {0, 1, 2} ∧ mapsToFinset f B₀ {4, 5, 6}) ∨
            (mapsToFinset f B₀ {0, 1, 2} ∧ mapsToFinset f A₀ {4, 5, 6})) ∨
          (((mapsToFinset f A₀ {0, 1, 6} ∧ mapsToFinset f B₀ {2, 4, 5}) ∨
              (mapsToFinset f A₀ {0, 1, 4} ∧ mapsToFinset f B₀ {2, 5, 6})) ∨
            ((mapsToFinset f B₀ {0, 1, 6} ∧ mapsToFinset f A₀ {2, 4, 5}) ∨
              (mapsToFinset f B₀ {0, 1, 4} ∧ mapsToFinset f A₀ {2, 5, 6}))) := by
  decide

/-- `gamma2` is the unique `k33PlusV`-minor-free graph (up to isomorphism) obtained by
$4$-splitting a vertex of degree `6` in `gamma1`. -/
theorem lem3_5_isFourSplitAt_gamma1_deg_six_iff {V : Type*} {G : SimpleGraph V}
    {v : Fin 7} (hdeg : (gamma1.neighborSet v).ncard = 6) :
    (gamma1.IsFourSplitAt v G ∧ ¬ IsMinor k33PlusV G) ↔ Nonempty (G ≃g gamma2) := by
  have hv3 : v = 3 := by
    rw [← gamma1.coe_neighborFinset v, Set.ncard_coe_finset] at hdeg
    revert v hdeg; decide
  subst hv3
  rw [isFourSplitAt_iff]
  refine ⟨fun ⟨⟨A, B, hA, hB, hAB, hA3, hB3, ⟨e⟩⟩, hnot⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · obtain ⟨A₀, B₀, hA₀N, hB₀N, hA₀B₀, hA₀3, hB₀3, hA₀A, hB₀B⟩ :=
      exists_minimal_finset_three_split neighborFinset_gamma1_three (by decide)
        hA hB hAB hA3 hB3
    obtain ⟨x, hxN, y, hyN, z, hzN, hxy, hxz, hyz, rfl, rfl⟩ :=
      eq_triple_and_sdiff_of_card_six (by decide) hA₀N hB₀N hA₀B₀ hA₀3 hB₀3
    obtain ⟨i, horb⟩ := gamma1_deg6_minimal_orbits x hxN y hyN z hzN hxy hxz hyz
    let A₀ : Finset (Fin 7) := {x, y, z}
    let B₀ : Finset (Fin 7) := gamma1Nbr3 \ {x, y, z}
    let g := gamma1S3Iso i
    have hgcoe : (g : Fin 7 → Fin 7) = gamma1S3Fun i := gamma1S3Iso_coe i
    have hgfix : g 3 = 3 := by rw [hgcoe]; exact (gamma1S3Fun_valid i).2.2.1
    rw [← hgcoe] at horb
    have hcontra_minor : IsMinor k33PlusV (finFourSplit gamma1 3 A₀ B₀) →
        Nonempty (G ≃g gamma2) := fun hmin ↦
      False.elim (hnot ((Iso.isMinor_congr_right e).mpr
        (hmin.trans (IsMinor.of_le (fourSplit_mono hA₀A hB₀B)))))
    rcases horb with (⟨h1, h2⟩ | ⟨h1, h2⟩) |
        ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩))
    · have h1' := finset_image_eq_of_mapsToFinset g h1
      have h2' := finset_image_eq_of_mapsToFinset g h2
      have iso₀ : finFourSplit gamma1 3 A₀ B₀ ≃g gamma2 :=
        (autoFourSplitIso g hgfix A₀ B₀).trans (by rw [h1', h2']; exact gamma1SplitGamma2Iso)
      exact iso_of_not_isMinor_of_minimal_iso hA₀A hB₀B hA hB e hnot iso₀
        (fun _ ↦ isMinor_k33PlusV_of_edgeAddition_gamma2)
    · have h1' := finset_image_eq_of_mapsToFinset g h1
      have h2' := finset_image_eq_of_mapsToFinset g h2
      have iso₀ : finFourSplit gamma1 3 A₀ B₀ ≃g gamma2 :=
        (gamma1.fourSplitSwapIso 3 (A₀ : Set _) (B₀ : Set _)).trans
          ((autoFourSplitIso g hgfix B₀ A₀).trans (by rw [h1', h2']; exact gamma1SplitGamma2Iso))
      exact iso_of_not_isMinor_of_minimal_iso hA₀A hB₀B hA hB e hnot iso₀
        (fun _ ↦ isMinor_k33PlusV_of_edgeAddition_gamma2)
    · exact hcontra_minor (isMinor_finFourSplit_of_perm g hgfix h1 h2
        (isMinor_k33PlusV_gamma1_deg6_other (Or.inl ⟨rfl, rfl⟩)))
    · exact hcontra_minor (isMinor_finFourSplit_of_perm g hgfix h1 h2
        (isMinor_k33PlusV_gamma1_deg6_other (Or.inr ⟨rfl, rfl⟩)))
    · exact hcontra_minor (isMinor_finFourSplit_swap (isMinor_finFourSplit_of_perm g hgfix h1 h2
        (isMinor_k33PlusV_gamma1_deg6_other (Or.inl ⟨rfl, rfl⟩))))
    · exact hcontra_minor (isMinor_finFourSplit_swap (isMinor_finFourSplit_of_perm g hgfix h1 h2
        (isMinor_k33PlusV_gamma1_deg6_other (Or.inr ⟨rfl, rfl⟩))))
  · refine ⟨isFourSplitAt_iff.mp (isFourSplitAt_of_finset_iso (by decide) (by decide) (by decide)
        (by decide) (by decide) (e.trans gamma1SplitGamma2Iso.symm)),
      fun hmin ↦ not_isMinor_k33PlusV_gamma2 ((Iso.isMinor_congr_right e).mp hmin)⟩

/-- `gamma3` is $4$-vertex-connected and obtained by $4$-splitting the degree-`6` vertex `3` of
`gamma1`, yet `gamma3` contains `k33PlusV` as a minor. -/
theorem isVertexConnected_four_and_isFourSplitAt_and_isMinor_k33PlusV_gamma3 :
    gamma3.IsVertexConnected 4 ∧ gamma1.IsFourSplitAt 3 gamma3 ∧ IsMinor k33PlusV gamma3 :=
  ⟨isVertexConnected_four_gamma3,
    isFourSplitAt_of_finset_iso (by decide) (by decide) (by decide) (by decide) (by decide)
      gamma1SplitGamma3Iso.symm,
    isMinor_k33PlusV_gamma3⟩

/-! ### 6. Every 4-Split of $\Gamma_2$ Contains a $K_{3,3}+v$ Minor -/

private def gamma2Flip : Fin 8 → Fin 8
  | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | 5 => 0 | 6 => 7 | 7 => 6

private def gamma2R4Fun : Fin 4 → Fin 8 → Fin 8
  | 0 => id
  | 1 => fun | 0 => 7 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5 | 7 => 0
  | 2 => fun | 0 => 0 | 1 => 7 | 2 => 2 | 3 => 3 | 4 => 6 | 5 => 5 | 6 => 4 | 7 => 1
  | 3 => fun | 0 => 0 | 1 => 1 | 2 => 7 | 3 => 6 | 4 => 4 | 5 => 5 | 6 => 3 | 7 => 2

private def gamma2VertFun (k : Fin 8) (x : Fin 8) : Fin 8 :=
  if hk : k.val < 4 then gamma2R4Fun ⟨k.val, hk⟩ x
  else gamma2R4Fun ⟨k.val - 4, by omega⟩ (gamma2Flip x)

private lemma gamma2VertFun_valid (k : Fin 8) :
    (∀ x, gamma2VertFun k (finInv (gamma2VertFun k) x) = x) ∧
    (∀ x, finInv (gamma2VertFun k) (gamma2VertFun k x) = x) ∧
    (∀ u v, gamma2.Adj (gamma2VertFun k u) (gamma2VertFun k v) ↔ gamma2.Adj u v) := by
  revert k; decide

private def gamma2VertIso (k : Fin 8) : gamma2 ≃g gamma2 :=
  isoOfInvPair (gamma2VertFun k) (finInv (gamma2VertFun k))
    (gamma2VertFun_valid k).1 (gamma2VertFun_valid k).2.1 (gamma2VertFun_valid k).2.2

private lemma gamma2VertIso_coe (k : Fin 8) :
    (gamma2VertIso k : Fin 8 → Fin 8) = gamma2VertFun k :=
  isoOfInvPair_coe _ _ _ _ _

private lemma gamma2VertFun_trans : ∀ v : Fin 8, ∃ k : Fin 8, gamma2VertFun k v = 6 := by
  decide

private lemma isMinor_k33PlusV_gamma2_split_case1 :
    IsMinor k33PlusV (finFourSplit gamma2 6 {3, 4, 5} {3, 4, 7}) := by
  let B : Option (Fin 3 ⊕ Fin 3) → Finset ({x : Fin 8 // x ≠ 6} ⊕ Bool)
    | none => {splitInl 2}
    | some (.inl 0) => {splitInl 0, splitInl 5}
    | some (.inl 1) => {.inr true, splitInl 7}
    | some (.inl 2) => {splitInl 4}
    | some (.inr 0) => {splitInl 1}
    | some (.inr 1) => {splitInl 3}
    | some (.inr 2) => {.inr false}
  exact isMinor_k33PlusV_of_branchMap B (by decide) (by decide) (by decide) (by decide)

private lemma isMinor_k33PlusV_gamma2_split_case2 :
    IsMinor k33PlusV (finFourSplit gamma2 6 {3, 4, 7} {3, 5, 7}) := by
  let B : Option (Fin 3 ⊕ Fin 3) → Finset ({x : Fin 8 // x ≠ 6} ⊕ Bool)
    | none => {.inr true}
    | some (.inl 0) => {splitInl 3}
    | some (.inl 1) => {splitInl 7}
    | some (.inl 2) => {splitInl 1, splitInl 4}
    | some (.inr 0) => {splitInl 0, splitInl 5}
    | some (.inr 1) => {.inr false}
    | some (.inr 2) => {splitInl 2}
  exact isMinor_k33PlusV_of_branchMap B (by decide) (by decide) (by decide) (by decide)

private def gamma2Fix6Fun : Fin 6 → Fin 8 → Fin 8
  | 0 => id
  | 1 => fun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 5 | 6 => 6 | 7 => 7
  | 2 => fun | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 5 | 4 => 4 | 5 => 3 | 6 => 6 | 7 => 7
  | 3 => fun | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 4 | 6 => 6 | 7 => 7
  | 4 => fun | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 4 | 4 => 5 | 5 => 3 | 6 => 6 | 7 => 7
  | 5 => fun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 5 | 4 => 3 | 5 => 4 | 6 => 6 | 7 => 7

private lemma gamma2Fix6Fun_valid (i : Fin 6) :
    (∀ x, gamma2Fix6Fun i (finInv (gamma2Fix6Fun i) x) = x) ∧
    (∀ x, finInv (gamma2Fix6Fun i) (gamma2Fix6Fun i x) = x) ∧
    gamma2Fix6Fun i 6 = 6 ∧
    (∀ u v, gamma2.Adj (gamma2Fix6Fun i u) (gamma2Fix6Fun i v) ↔ gamma2.Adj u v) := by
  revert i; decide

private def gamma2Fix6Iso (i : Fin 6) : gamma2 ≃g gamma2 :=
  isoOfInvPair (gamma2Fix6Fun i) (finInv (gamma2Fix6Fun i))
    (gamma2Fix6Fun_valid i).1 (gamma2Fix6Fun_valid i).2.1 (gamma2Fix6Fun_valid i).2.2.2

private lemma gamma2Fix6Iso_coe (i : Fin 6) :
    (gamma2Fix6Iso i : Fin 8 → Fin 8) = gamma2Fix6Fun i :=
  isoOfInvPair_coe _ _ _ _ _

private def gamma2Nbr6 : Finset (Fin 8) := {3, 4, 5, 7}

private lemma neighborFinset_gamma2_six : gamma2.neighborFinset 6 = gamma2Nbr6 := by decide

private lemma gamma2_minimal_orbits :
    ∀ a ∈ gamma2Nbr6, ∀ b ∈ gamma2Nbr6, a ≠ b →
      let A₀ := gamma2Nbr6.erase a
      let B₀ := gamma2Nbr6.erase b
      ∃ i : Fin 6,
        let f := gamma2Fix6Fun i
        ((mapsToFinset f A₀ {3, 4, 5} ∧ mapsToFinset f B₀ {3, 4, 7}) ∨
          (mapsToFinset f B₀ {3, 4, 5} ∧ mapsToFinset f A₀ {3, 4, 7})) ∨
        ((mapsToFinset f A₀ {3, 4, 7} ∧ mapsToFinset f B₀ {3, 5, 7}) ∨
          (mapsToFinset f B₀ {3, 4, 7} ∧ mapsToFinset f A₀ {3, 5, 7})) := by
  decide

/-- Every $4$-split of `gamma2` contains `k33PlusV` as a minor. -/
theorem lem3_6_isMinor_k33PlusV_of_isFourSplit_gamma2 {V : Type*} {G : SimpleGraph V}
    (h : gamma2.IsFourSplit G) : IsMinor k33PlusV G := by
  obtain ⟨v, hv⟩ := isFourSplit_iff.mp h
  obtain ⟨k₀, hk₀v⟩ := gamma2VertFun_trans v
  let g₀ := gamma2VertIso k₀
  have hsplit6 : gamma2.IsFourSplitAt 6 G := by
    have h6 := (Iso.isFourSplitAt_iff g₀ (Iso.refl : G ≃g G) v).mp hv
    have hg₀v : g₀ v = 6 := by rw [gamma2VertIso_coe k₀]; exact hk₀v
    rwa [hg₀v] at h6
  obtain ⟨A, B, hA, hB, hAB, hA3, hB3, ⟨e⟩⟩ := isFourSplitAt_iff.mp hsplit6
  obtain ⟨A₀, B₀, hA₀N, hB₀N, hA₀B₀, hA₀3, hB₀3, hA₀A, hB₀B⟩ :=
    exists_minimal_finset_three_split neighborFinset_gamma2_six (by decide)
      hA hB hAB hA3 hB3
  obtain ⟨a, haN, b, hbN, hab, rfl, rfl⟩ :=
    eq_erase_pair_of_card_four (by decide) hA₀N hB₀N hA₀B₀ hA₀3 hB₀3
  obtain ⟨i, horb⟩ := gamma2_minimal_orbits a haN b hbN hab
  let g := gamma2Fix6Iso i
  have hgcoe : (g : Fin 8 → Fin 8) = gamma2Fix6Fun i := gamma2Fix6Iso_coe i
  have hgfix : g 6 = 6 := by rw [hgcoe]; exact (gamma2Fix6Fun_valid i).2.2.1
  rw [← hgcoe] at horb
  have hmin6 : IsMinor k33PlusV
      (finFourSplit gamma2 6 (gamma2Nbr6.erase a) (gamma2Nbr6.erase b)) := by
    rcases horb with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact isMinor_finFourSplit_of_perm g hgfix h1 h2 isMinor_k33PlusV_gamma2_split_case1
    · exact isMinor_finFourSplit_swap
        (isMinor_finFourSplit_of_perm g hgfix h1 h2 isMinor_k33PlusV_gamma2_split_case1)
    · exact isMinor_finFourSplit_of_perm g hgfix h1 h2 isMinor_k33PlusV_gamma2_split_case2
    · exact isMinor_finFourSplit_swap
        (isMinor_finFourSplit_of_perm g hgfix h1 h2 isMinor_k33PlusV_gamma2_split_case2)
  exact (Iso.isMinor_congr_right e).mpr (hmin6.trans (IsMinor.of_le (fourSplit_mono hA₀A hB₀B)))

/-! ### 7. Every 4-Split of $\Gamma_3$ Contains a $K_{3,3}+v$ Minor -/

/-- Every $4$-split of `gamma3` contains `k33PlusV` as a minor. -/
theorem lem3_7_isMinor_k33PlusV_of_isFourSplit_gamma3 {V : Type*} {G : SimpleGraph V}
    (h : gamma3.IsFourSplit G) : IsMinor k33PlusV G :=
  isMinor_k33PlusV_gamma3.trans h.isMinor

end Papers.arxiv_2310_12283
