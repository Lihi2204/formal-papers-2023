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
# Edge Additions and $4$-Splits of $DW_4$ and $\Gamma_1$

This module formalizes Lemmas 3.1–3.3 of
Wei, Xu, Yang, and Zhang (`arXiv:2310.12283`) under standard Lean axioms:

1. **Edge additions to $\Gamma_1$ (`lem3_1_isMinor_k33PlusV_of_edgeAddition_gamma1`)**: every
   single-edge addition to $\Gamma_1$ contains $K_{3,3}+v$ as a minor.
2. **Degree-$5$ splits of $DW_4$ (`lem3_2_isFourSplitAt_doubleWheel_four_deg_five_iff`)**:
   $\Gamma_1$ is the unique $(K_{3,3}+v)$-minor-free graph (up to isomorphism) obtained by
   $4$-splitting a vertex of degree $5$ in $DW_4$.
3. **Degree-$4$ splits of $\Gamma_1$
   (`lem3_3_isMinor_k33PlusV_of_isFourSplitAt_gamma1_deg_four`)**: every $4$-split of a vertex of
   degree $4$ in $\Gamma_1$ contains $K_{3,3}+v$ as a minor.

## Main declarations

* `Papers.arxiv_2310_12283.lem3_1_isMinor_k33PlusV_of_edgeAddition_gamma1`
* `Papers.arxiv_2310_12283.lem3_2_isFourSplitAt_doubleWheel_four_deg_five_iff`
* `Papers.arxiv_2310_12283.lem3_3_isMinor_k33PlusV_of_isFourSplitAt_gamma1_deg_four`

## Source correspondence

Corresponds to `\label{lem3.1}`, and `\label{lem3.3}` in Section 3 of
`arXiv:2310.12283` (`A_characterization_of_4-connected_graphs_with_no_K3,3+v-minor.tex`).

## Formalization Notes

None. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_12283

open SimpleGraph
open scoped Papers.arxiv_2310_12283

/-! ### Automorphism Group of $\Gamma_1$ ($S_3 \times \mathbb{Z}_2$) -/

private def gamma1S3Fun : Fin 6 → Fin 7 → Fin 7
  | 0 => id
  | 1 => fun | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5
  | 2 => fun | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 6 | 5 => 5 | 6 => 4
  | 3 => fun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 4 | 6 => 6
  | 4 => fun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 6 | 5 => 4 | 6 => 5
  | 5 => fun | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 6 | 6 => 4

private def gamma1Rev : Fin 7 → Fin 7
  | 0 => 6 | 1 => 5 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 1 | 6 => 0

private def gamma1AutFun (k : Fin 12) (x : Fin 7) : Fin 7 :=
  if hk : k.val < 6 then gamma1S3Fun ⟨k.val, hk⟩ x
  else gamma1S3Fun ⟨k.val - 6, by omega⟩ (gamma1Rev x)

private lemma gamma1AutFun_valid (k : Fin 12) :
    (∀ x, gamma1AutFun k (finInv (gamma1AutFun k) x) = x) ∧
    (∀ x, finInv (gamma1AutFun k) (gamma1AutFun k x) = x) ∧
    gamma1AutFun k 3 = 3 ∧
    (∀ u v, gamma1.Adj (gamma1AutFun k u) (gamma1AutFun k v) ↔ gamma1.Adj u v) := by
  revert k; decide

private def gamma1AutIso (k : Fin 12) : gamma1 ≃g gamma1 :=
  isoOfInvPair (gamma1AutFun k) (finInv (gamma1AutFun k))
    (gamma1AutFun_valid k).1 (gamma1AutFun_valid k).2.1 (gamma1AutFun_valid k).2.2.2

private lemma gamma1AutIso_coe (k : Fin 12) :
    (gamma1AutIso k : Fin 7 → Fin 7) = gamma1AutFun k :=
  isoOfInvPair_coe _ _ _ _ _

/-! ### 1. Lemma 3.1: Edge Additions to $\Gamma_1$ -/

private lemma isMinor_k33PlusV_gamma1_add_zero_four : IsMinor k33PlusV (addEdge gamma1 0 4) := by
  let B : Option (Fin 3 ⊕ Fin 3) → Finset (Fin 7)
    | none => {6}
    | some (.inl 0) => {3}
    | some (.inl 1) => {4}
    | some (.inl 2) => {1}
    | some (.inr 0) => {0}
    | some (.inr 1) => {5}
    | some (.inr 2) => {2}
  exact isMinor_k33PlusV_of_branchMap B (by decide) (by decide) (by decide) (by decide)

private lemma gamma1AutFun_nonEdge_trans :
    ∀ u v : Fin 7, u ≠ v → ¬ gamma1.Adj u v →
      ∃ k : Fin 12, (gamma1AutFun k u = 0 ∧ gamma1AutFun k v = 4) ∨
        (gamma1AutFun k u = 4 ∧ gamma1AutFun k v = 0) := by
  decide

/-- Every graph obtained by adding a single new edge to `gamma1` contains `k33PlusV` as a
minor. -/
theorem lem3_1_isMinor_k33PlusV_of_edgeAddition_gamma1 {V : Type*} {G : SimpleGraph V}
    (h : IsEdgeAddition gamma1 G) : IsMinor k33PlusV G := by
  obtain ⟨u, v, huv, hnadj, ⟨e⟩⟩ := isEdgeAddition_iff.mp h
  obtain ⟨k, hkuv⟩ := gamma1AutFun_nonEdge_trans u v huv hnadj
  let g := gamma1AutIso k
  have hcoe : (g : Fin 7 → Fin 7) = gamma1AutFun k := gamma1AutIso_coe k
  have htarget : addEdge gamma1 (g u) (g v) = addEdge gamma1 0 4 := by
    rw [hcoe]
    rcases hkuv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [addEdge_def, addEdge_def, hu, hv]
    · rw [addEdge_def, addEdge_def, hu, hv, Sym2.eq_swap]
  have hmin : IsMinor k33PlusV (addEdge gamma1 u v) :=
    (Iso.isMinor_congr_right (isoAddEdgeOfAuto g u v)).mpr
      (htarget ▸ isMinor_k33PlusV_gamma1_add_zero_four)
  exact (Iso.isMinor_congr_right e).mpr hmin

/-! ### 2. Lemma 3.2: 4-Splitting a Degree-5 Vertex of $DW_4$ -/

private def dw4HubSwapIso : doubleWheel 4 ≃g doubleWheel 4 where
  toFun := Sum.map id Bool.not
  invFun := Sum.map id Bool.not
  left_inv u := by rcases u with i | (_ | _) <;> rfl
  right_inv u := by rcases u with i | (_ | _) <;> rfl
  map_rel_iff' {u w} := by
    rcases u with i | (_ | _) <;> rcases w with j | (_ | _) <;> simp

private def dw4SplitGamma1Iso :
    finFourSplit (doubleWheel 4) (.inr true)
      {.inl 0, .inl 1, .inr false} {.inl 2, .inl 3, .inr false} ≃g gamma1 where
  toFun
    | .inr false => 0
    | .inl ⟨.inl 0, _⟩ => 1
    | .inl ⟨.inl 1, _⟩ => 2
    | .inl ⟨.inr false, _⟩ => 3
    | .inl ⟨.inl 2, _⟩ => 4
    | .inl ⟨.inl 3, _⟩ => 5
    | .inr true => 6
  invFun
    | 0 => .inr false
    | 1 => .inl ⟨.inl 0, by decide⟩
    | 2 => .inl ⟨.inl 1, by decide⟩
    | 3 => .inl ⟨.inr false, by decide⟩
    | 4 => .inl ⟨.inl 2, by decide⟩
    | 5 => .inl ⟨.inl 3, by decide⟩
    | 6 => .inr true
  left_inv u := by
    rcases u with ⟨i | b, hx⟩ | (_ | _)
    · fin_cases i <;> rfl
    · cases b <;> [rfl; exact (hx rfl).elim]
    · rfl
    · rfl
  right_inv y := by fin_cases y <;> rfl
  map_rel_iff' {u w} := by
    (rcases u with ⟨i | (_ | _), hu⟩ | (_ | _) <;>
      [fin_cases i; skip; exact (hu rfl).elim; skip; skip]) <;>
    (rcases w with ⟨j | (_ | _), hw⟩ | (_ | _) <;>
      [fin_cases j; skip; exact (hw rfl).elim; skip; skip]) <;>
    decide +revert

private lemma isMinor_k33PlusV_dw4_case2 :
    IsMinor k33PlusV (finFourSplit (doubleWheel 4) (.inr true)
      {.inl 0, .inl 2, .inr false} {.inl 1, .inl 3, .inr false}) := by
  let B : Option (Fin 3 ⊕ Fin 3) → Finset ({x : Fin 4 ⊕ Bool // x ≠ .inr true} ⊕ Bool)
    | none => {splitInl (.inr false)}
    | some (.inl 0) => {splitInl (.inl 0)}
    | some (.inl 1) => {splitInl (.inl 2)}
    | some (.inl 2) => {.inr true}
    | some (.inr 0) => {splitInl (.inl 1)}
    | some (.inr 1) => {splitInl (.inl 3)}
    | some (.inr 2) => {.inr false}
  exact isMinor_k33PlusV_of_branchMap B (by decide) (by decide) (by decide) (by decide)

private lemma isMinor_k33PlusV_dw4_case3 :
    IsMinor k33PlusV (finFourSplit (doubleWheel 4) (.inr true)
      {.inl 0, .inl 1, .inr false} {.inl 0, .inl 2, .inl 3}) := by
  let B : Option (Fin 3 ⊕ Fin 3) → Finset ({x : Fin 4 ⊕ Bool // x ≠ .inr true} ⊕ Bool)
    | none => {splitInl (.inl 3)}
    | some (.inl 0) => {splitInl (.inl 0)}
    | some (.inl 1) => {splitInl (.inl 2)}
    | some (.inl 2) => {.inr false}
    | some (.inr 0) => {splitInl (.inr false)}
    | some (.inr 1) => {.inr true}
    | some (.inr 2) => {splitInl (.inl 1)}
  exact isMinor_k33PlusV_of_branchMap B (by decide) (by decide) (by decide) (by decide)

private lemma isMinor_k33PlusV_dw4_case4 :
    IsMinor k33PlusV (finFourSplit (doubleWheel 4) (.inr true)
      {.inl 0, .inl 2, .inr false} {.inl 0, .inl 1, .inl 3}) := by
  let B : Option (Fin 3 ⊕ Fin 3) → Finset ({x : Fin 4 ⊕ Bool // x ≠ .inr true} ⊕ Bool)
    | none => {splitInl (.inr false)}
    | some (.inl 0) => {splitInl (.inl 1)}
    | some (.inl 1) => {splitInl (.inl 3)}
    | some (.inl 2) => {.inr false}
    | some (.inr 0) => {splitInl (.inl 0)}
    | some (.inr 1) => {splitInl (.inl 2)}
    | some (.inr 2) => {.inr true}
  exact isMinor_k33PlusV_of_branchMap B (by decide) (by decide) (by decide) (by decide)

private def dw4DihedralFun (k : Fin 8) : Fin 4 ⊕ Bool → Fin 4 ⊕ Bool
  | .inl i =>
    let q : Fin 4 := ⟨k.val % 4, Nat.mod_lt _ (by decide)⟩
    if k.val < 4 then .inl (i + q) else .inl (q - i)
  | .inr b => .inr b

private def dw4DihedralInv (k : Fin 8) : Fin 4 ⊕ Bool → Fin 4 ⊕ Bool
  | .inl i =>
    let q : Fin 4 := ⟨k.val % 4, Nat.mod_lt _ (by decide)⟩
    if k.val < 4 then .inl (i - q) else .inl (q - i)
  | .inr b => .inr b

private lemma dw4DihedralFun_valid (k : Fin 8) :
    (∀ x, dw4DihedralFun k (dw4DihedralInv k x) = x) ∧
    (∀ x, dw4DihedralInv k (dw4DihedralFun k x) = x) ∧
    dw4DihedralFun k (.inr true) = .inr true ∧
    (∀ u w, (doubleWheel 4).Adj (dw4DihedralFun k u) (dw4DihedralFun k w) ↔
      (doubleWheel 4).Adj u w) := by
  revert k; decide

private def dw4DihedralIso (k : Fin 8) : doubleWheel 4 ≃g doubleWheel 4 :=
  isoOfInvPair (dw4DihedralFun k) (dw4DihedralInv k)
    (dw4DihedralFun_valid k).1 (dw4DihedralFun_valid k).2.1 (dw4DihedralFun_valid k).2.2.2

private lemma dw4DihedralIso_coe (k : Fin 8) :
    (dw4DihedralIso k : Fin 4 ⊕ Bool → Fin 4 ⊕ Bool) = dw4DihedralFun k :=
  isoOfInvPair_coe _ _ _ _ _

private def dw4NbrTrue : Finset (Fin 4 ⊕ Bool) :=
  {.inl 0, .inl 1, .inl 2, .inl 3, .inr false}

private lemma neighborFinset_dw4_inr_true :
    (doubleWheel 4).neighborFinset (.inr true) = dw4NbrTrue := by decide

private instance instDecidableMapsToFinsetDw4 (f : Fin 4 ⊕ Bool → Fin 4 ⊕ Bool)
    (A C : Finset (Fin 4 ⊕ Bool)) : Decidable (mapsToFinset f A C) :=
  instDecidableMapsToFinset f A C

private lemma dw4_minimal_orbits :
    ∀ w ∈ dw4NbrTrue, ∀ x ∈ dw4NbrTrue, ∀ y ∈ dw4NbrTrue,
      w ≠ x → w ≠ y → x ≠ y →
        let A₀ : Finset (Fin 4 ⊕ Bool) := {w, x, y}
        let B₀ : Finset (Fin 4 ⊕ Bool) := insert w (dw4NbrTrue \ {w, x, y})
        ∃ k : Fin 8,
          ((mapsToFinset (dw4DihedralFun k) A₀ {.inl 0, .inl 1, .inr false} ∧
              mapsToFinset (dw4DihedralFun k) B₀ {.inl 2, .inl 3, .inr false}) ∨
            (mapsToFinset (dw4DihedralFun k) B₀ {.inl 0, .inl 1, .inr false} ∧
              mapsToFinset (dw4DihedralFun k) A₀ {.inl 2, .inl 3, .inr false})) ∨
          ((mapsToFinset (dw4DihedralFun k) A₀ {.inl 0, .inl 2, .inr false} ∧
              mapsToFinset (dw4DihedralFun k) B₀ {.inl 1, .inl 3, .inr false}) ∨
            (mapsToFinset (dw4DihedralFun k) B₀ {.inl 0, .inl 2, .inr false} ∧
              mapsToFinset (dw4DihedralFun k) A₀ {.inl 1, .inl 3, .inr false})) ∨
          ((mapsToFinset (dw4DihedralFun k) A₀ {.inl 0, .inl 1, .inr false} ∧
              mapsToFinset (dw4DihedralFun k) B₀ {.inl 0, .inl 2, .inl 3}) ∨
            (mapsToFinset (dw4DihedralFun k) B₀ {.inl 0, .inl 1, .inr false} ∧
              mapsToFinset (dw4DihedralFun k) A₀ {.inl 0, .inl 2, .inl 3})) ∨
          ((mapsToFinset (dw4DihedralFun k) A₀ {.inl 0, .inl 2, .inr false} ∧
              mapsToFinset (dw4DihedralFun k) B₀ {.inl 0, .inl 1, .inl 3}) ∨
            (mapsToFinset (dw4DihedralFun k) B₀ {.inl 0, .inl 2, .inr false} ∧
              mapsToFinset (dw4DihedralFun k) A₀ {.inl 0, .inl 1, .inl 3})) := by
  decide

private lemma dw4_split_inr_true_iff {V : Type*} {G : SimpleGraph V} :
    ((doubleWheel 4).IsFourSplitAt (.inr true) G ∧ ¬ IsMinor k33PlusV G) ↔
      Nonempty (G ≃g gamma1) := by
  rw [isFourSplitAt_iff]
  refine ⟨fun ⟨⟨A, B, hA, hB, hAB, hA3, hB3, ⟨e⟩⟩, hnot⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · obtain ⟨A₀, B₀, hA₀N, hB₀N, hA₀B₀, hA₀3, hB₀3, hA₀A, hB₀B⟩ :=
      exists_minimal_finset_three_split neighborFinset_dw4_inr_true (by decide)
        hA hB hAB hA3 hB3
    obtain ⟨w, hwN, x, hxN, y, hyN, hwx, hwy, hxy, rfl, rfl⟩ :=
      eq_inter_triple_of_card_five (by decide) hA₀N hB₀N hA₀B₀ hA₀3 hB₀3
    obtain ⟨k, horb⟩ := dw4_minimal_orbits w hwN x hxN y hyN hwx hwy hxy
    let A₀ : Finset (Fin 4 ⊕ Bool) := {w, x, y}
    let B₀ : Finset (Fin 4 ⊕ Bool) := insert w (dw4NbrTrue \ {w, x, y})
    let g := dw4DihedralIso k
    have hgcoe : (g : Fin 4 ⊕ Bool → Fin 4 ⊕ Bool) = dw4DihedralFun k := dw4DihedralIso_coe k
    have hgfix : g (.inr true) = .inr true := by
      rw [hgcoe]; exact (dw4DihedralFun_valid k).2.2.1
    rw [← hgcoe] at horb
    have hcontra_minor : IsMinor k33PlusV (finFourSplit (doubleWheel 4) (.inr true) A₀ B₀) →
        Nonempty (G ≃g gamma1) := fun hmin ↦
      False.elim (hnot ((Iso.isMinor_congr_right e).mpr
        (hmin.trans (IsMinor.of_le (fourSplit_mono hA₀A hB₀B)))))
    rcases horb with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) |
        (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h1' := finset_image_eq_of_mapsToFinset g h1
      have h2' := finset_image_eq_of_mapsToFinset g h2
      have iso₀ : finFourSplit (doubleWheel 4) (.inr true) A₀ B₀ ≃g gamma1 :=
        (autoFourSplitIso g hgfix A₀ B₀).trans (by rw [h1', h2']; exact dw4SplitGamma1Iso)
      exact iso_of_not_isMinor_of_minimal_iso hA₀A hB₀B hA hB e hnot iso₀
        (fun _ ↦ lem3_1_isMinor_k33PlusV_of_edgeAddition_gamma1)
    · have h1' := finset_image_eq_of_mapsToFinset g h1
      have h2' := finset_image_eq_of_mapsToFinset g h2
      have iso₀ : finFourSplit (doubleWheel 4) (.inr true) A₀ B₀ ≃g gamma1 :=
        ((doubleWheel 4).fourSplitSwapIso (.inr true) (A₀ : Set _) (B₀ : Set _)).trans
          ((autoFourSplitIso g hgfix B₀ A₀).trans (by rw [h1', h2']; exact dw4SplitGamma1Iso))
      exact iso_of_not_isMinor_of_minimal_iso hA₀A hB₀B hA hB e hnot iso₀
        (fun _ ↦ lem3_1_isMinor_k33PlusV_of_edgeAddition_gamma1)
    · exact hcontra_minor (isMinor_finFourSplit_of_perm g hgfix h1 h2 isMinor_k33PlusV_dw4_case2)
    · exact hcontra_minor (isMinor_finFourSplit_swap
        (isMinor_finFourSplit_of_perm g hgfix h1 h2 isMinor_k33PlusV_dw4_case2))
    · exact hcontra_minor (isMinor_finFourSplit_of_perm g hgfix h1 h2 isMinor_k33PlusV_dw4_case3)
    · exact hcontra_minor (isMinor_finFourSplit_swap
        (isMinor_finFourSplit_of_perm g hgfix h1 h2 isMinor_k33PlusV_dw4_case3))
    · exact hcontra_minor (isMinor_finFourSplit_of_perm g hgfix h1 h2 isMinor_k33PlusV_dw4_case4)
    · exact hcontra_minor (isMinor_finFourSplit_swap
        (isMinor_finFourSplit_of_perm g hgfix h1 h2 isMinor_k33PlusV_dw4_case4))
  · refine ⟨isFourSplitAt_iff.mp (isFourSplitAt_of_finset_iso (by decide) (by decide) (by decide)
        (by decide) (by decide) (e.trans dw4SplitGamma1Iso.symm)),
      fun hmin ↦ not_isMinor_k33PlusV_gamma1 ((Iso.isMinor_congr_right e).mp hmin)⟩

/-- `gamma1` is the unique `k33PlusV`-minor-free graph (up to isomorphism) obtained by
$4$-splitting a vertex of degree `5` in `doubleWheel 4`. -/
theorem lem3_2_isFourSplitAt_doubleWheel_four_deg_five_iff {V : Type*} {G : SimpleGraph V}
    {v : Fin 4 ⊕ Bool} (hdeg : ((doubleWheel 4).neighborSet v).ncard = 5) :
    ((doubleWheel 4).IsFourSplitAt v G ∧ ¬ IsMinor k33PlusV G) ↔ Nonempty (G ≃g gamma1) := by
  rcases v with i | (_ | _)
  · rw [ncard_neighborSet_doubleWheel_inl (by decide) i] at hdeg; omega
  · have hswap : (doubleWheel 4).IsFourSplitAt (.inr false) G ↔
        (doubleWheel 4).IsFourSplitAt (.inr true) G := by
      have h := Iso.isFourSplitAt_iff dw4HubSwapIso (Iso.refl : G ≃g G) (.inr false)
      have heq : dw4HubSwapIso (.inr false) = .inr true := rfl
      rwa [heq] at h
    rw [hswap]
    exact dw4_split_inr_true_iff
  · exact dw4_split_inr_true_iff

/-! ### 3. 4-Splitting a Degree-4 Vertex of $\Gamma_1$ -/

private lemma gamma1AutFun_degFour_trans :
    ∀ v : Fin 7, v ≠ 3 → ∃ k : Fin 12, gamma1AutFun k v = 0 := by
  decide

private lemma isMinor_k33PlusV_gamma1_deg4_case12 {B₀ : Finset (Fin 7)}
    (hB₀ : B₀ = {1, 3, 6} ∨ B₀ = {1, 2, 6}) :
    IsMinor k33PlusV (finFourSplit gamma1 0 {2, 3, 6} B₀) := by
  let B : Option (Fin 3 ⊕ Fin 3) → Finset ({x : Fin 7 // x ≠ 0} ⊕ Bool)
    | none => {splitInl 5}
    | some (.inl 0) => {splitInl 3}
    | some (.inl 1) => {splitInl 2, splitInl 4}
    | some (.inl 2) => {.inr true}
    | some (.inr 0) => {splitInl 6}
    | some (.inr 1) => {splitInl 1}
    | some (.inr 2) => {.inr false}
  rcases hB₀ with rfl | rfl <;>
    exact isMinor_k33PlusV_of_branchMap B (by decide) (by decide) (by decide) (by decide)

private lemma isMinor_k33PlusV_gamma1_deg4_case3 :
    IsMinor k33PlusV (finFourSplit gamma1 0 {2, 3, 6} {1, 2, 3}) := by
  let B : Option (Fin 3 ⊕ Fin 3) → Finset ({x : Fin 7 // x ≠ 0} ⊕ Bool)
    | none => {.inr true}
    | some (.inl 0) => {splitInl 3}
    | some (.inl 1) => {splitInl 2}
    | some (.inl 2) => {splitInl 5, splitInl 6}
    | some (.inr 0) => {splitInl 1}
    | some (.inr 1) => {.inr false}
    | some (.inr 2) => {splitInl 4}
  exact isMinor_k33PlusV_of_branchMap B (by decide) (by decide) (by decide) (by decide)

private lemma isMinor_k33PlusV_gamma1_deg4_case4 :
    IsMinor k33PlusV (finFourSplit gamma1 0 {1, 2, 6} {1, 2, 3}) := by
  let B : Option (Fin 3 ⊕ Fin 3) → Finset ({x : Fin 7 // x ≠ 0} ⊕ Bool)
    | none => {.inr true}
    | some (.inl 0) => {splitInl 1}
    | some (.inl 1) => {splitInl 2}
    | some (.inl 2) => {splitInl 6}
    | some (.inr 0) => {splitInl 3}
    | some (.inr 1) => {.inr false}
    | some (.inr 2) => {splitInl 4, splitInl 5}
  exact isMinor_k33PlusV_of_branchMap B (by decide) (by decide) (by decide) (by decide)

private def gamma1Fix0Idx : Fin 2 → Fin 12
  | 0 => 0
  | 1 => 3

private lemma gamma1Fix0Idx_fix (j : Fin 2) : gamma1AutFun (gamma1Fix0Idx j) 0 = 0 := by
  revert j; decide

private def gamma1Nbr0 : Finset (Fin 7) := {1, 2, 3, 6}

private lemma neighborFinset_gamma1_zero : gamma1.neighborFinset 0 = gamma1Nbr0 := by decide

private lemma gamma1_deg4_minimal_orbits :
    ∀ a ∈ gamma1Nbr0, ∀ b ∈ gamma1Nbr0, a ≠ b →
      let A₀ := gamma1Nbr0.erase a
      let B₀ := gamma1Nbr0.erase b
      ∃ j : Fin 2,
        let f := gamma1AutFun (gamma1Fix0Idx j)
        ((mapsToFinset f A₀ {2, 3, 6} ∧
            (mapsToFinset f B₀ {1, 3, 6} ∨ mapsToFinset f B₀ {1, 2, 6})) ∨
          (mapsToFinset f B₀ {2, 3, 6} ∧
            (mapsToFinset f A₀ {1, 3, 6} ∨ mapsToFinset f A₀ {1, 2, 6}))) ∨
        ((mapsToFinset f A₀ {2, 3, 6} ∧ mapsToFinset f B₀ {1, 2, 3}) ∨
          (mapsToFinset f B₀ {2, 3, 6} ∧ mapsToFinset f A₀ {1, 2, 3})) ∨
        ((mapsToFinset f A₀ {1, 2, 6} ∧ mapsToFinset f B₀ {1, 2, 3}) ∨
          (mapsToFinset f B₀ {1, 2, 6} ∧ mapsToFinset f A₀ {1, 2, 3})) := by
  decide

/-- Every graph obtained by $4$-splitting a vertex of degree `4` in `gamma1` contains `k33PlusV`
as a minor. -/
theorem lem3_3_isMinor_k33PlusV_of_isFourSplitAt_gamma1_deg_four {V : Type*}
    {G : SimpleGraph V} {v : Fin 7} (hdeg : (gamma1.neighborSet v).ncard = 4)
    (hsplit : gamma1.IsFourSplitAt v G) : IsMinor k33PlusV G := by
  have hv3 : v ≠ 3 := by
    rintro rfl
    have h6 : (gamma1.neighborSet 3).ncard = 6 := by
      rw [← gamma1.coe_neighborFinset 3, Set.ncard_coe_finset]; decide
    omega
  obtain ⟨k₀, hk₀v⟩ := gamma1AutFun_degFour_trans v hv3
  let g₀ := gamma1AutIso k₀
  have hsplit0 : gamma1.IsFourSplitAt 0 G := by
    have h := (Iso.isFourSplitAt_iff g₀ (Iso.refl : G ≃g G) v).mp hsplit
    have hg₀v : g₀ v = 0 := by rw [gamma1AutIso_coe k₀]; exact hk₀v
    rwa [hg₀v] at h
  obtain ⟨A, B, hA, hB, hAB, hA3, hB3, ⟨e⟩⟩ := isFourSplitAt_iff.mp hsplit0
  obtain ⟨A₀, B₀, hA₀N, hB₀N, hA₀B₀, hA₀3, hB₀3, hA₀A, hB₀B⟩ :=
    exists_minimal_finset_three_split neighborFinset_gamma1_zero (by decide)
      hA hB hAB hA3 hB3
  obtain ⟨a, haN, b, hbN, hab, rfl, rfl⟩ :=
    eq_erase_pair_of_card_four (by decide) hA₀N hB₀N hA₀B₀ hA₀3 hB₀3
  obtain ⟨j, horb⟩ := gamma1_deg4_minimal_orbits a haN b hbN hab
  let g := gamma1AutIso (gamma1Fix0Idx j)
  have hgcoe : (g : Fin 7 → Fin 7) = gamma1AutFun (gamma1Fix0Idx j) :=
    gamma1AutIso_coe (gamma1Fix0Idx j)
  have hgfix : g 0 = 0 := by rw [hgcoe]; exact gamma1Fix0Idx_fix j
  rw [← hgcoe] at horb
  have hmin0 : IsMinor k33PlusV
      (finFourSplit gamma1 0 (gamma1Nbr0.erase a) (gamma1Nbr0.erase b)) := by
    rcases horb with (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩) |
        (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact isMinor_finFourSplit_of_perm g hgfix h1 h2
        (isMinor_k33PlusV_gamma1_deg4_case12 (Or.inl rfl))
    · exact isMinor_finFourSplit_of_perm g hgfix h1 h2
        (isMinor_k33PlusV_gamma1_deg4_case12 (Or.inr rfl))
    · exact isMinor_finFourSplit_swap (isMinor_finFourSplit_of_perm g hgfix h1 h2
        (isMinor_k33PlusV_gamma1_deg4_case12 (Or.inl rfl)))
    · exact isMinor_finFourSplit_swap (isMinor_finFourSplit_of_perm g hgfix h1 h2
        (isMinor_k33PlusV_gamma1_deg4_case12 (Or.inr rfl)))
    · exact isMinor_finFourSplit_of_perm g hgfix h1 h2 isMinor_k33PlusV_gamma1_deg4_case3
    · exact isMinor_finFourSplit_swap
        (isMinor_finFourSplit_of_perm g hgfix h1 h2 isMinor_k33PlusV_gamma1_deg4_case3)
    · exact isMinor_finFourSplit_of_perm g hgfix h1 h2 isMinor_k33PlusV_gamma1_deg4_case4
    · exact isMinor_finFourSplit_swap
        (isMinor_finFourSplit_of_perm g hgfix h1 h2 isMinor_k33PlusV_gamma1_deg4_case4)
  exact (Iso.isMinor_congr_right e).mpr (hmin0.trans (IsMinor.of_le (fourSplit_mono hA₀A hB₀B)))

end Papers.arxiv_2310_12283
