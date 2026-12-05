module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MacKenzie Carr, Eun-Kyung Cho, Nicholas
   Crawford, Vesna Iršič, Leilani Pai, Rebecca Robinson, "On the interval coloring impropriety
   of graphs", arXiv:2312.14881, https://arxiv.org/abs/2312.14881. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Combinatorics.IntervalEdgeColoring.Impropriety

import Papers.arxiv_2312_14881.Defs

/-!
# Interval Coloring Impropriety of Strong Products (`arXiv:2312.14881`, Section 7)

Formalizes the upper bound on the interval coloring impropriety of the strong product `G ⊠ H`
in Section 7 of `arXiv:2312.14881v1`.

## Main declarations

- `Papers.arxiv_2312_14881.strongProdEdgeLabeling`: constructive coloring of `G ⊠ H` combining
  given `α : G.EdgeLabeling ℕ` and `β : H.EdgeLabeling ℕ` via shifted horizontal/vertical intervals
  and `α(u₁ u₂) + β(v₁ v₂)` on diagonal edges.
- `Papers.arxiv_2312_14881.isImproperIntervalColoring_strongProd`: proves `strongProdEdgeLabeling`
  is a `(max kα kβ + G.maxDegree * kβ)`-improper interval coloring when `α`, `β` are `kα`- and
  `kβ`-improper interval colorings.
- `Papers.arxiv_2312_14881.intervalColoringImpropriety_strongProd_le`:
  `(G ⊠ H).intervalColoringImpropriety ≤ max μ_G μ_H + G.maxDegree * μ_H + H.maxDegree * μ_G`.

## Source correspondence

Formalizes Section 7, Equation `(1)` (`\label{eq:strong}`, `May_30_Interval_Coloring.tex:1290-1297`)
of `arXiv:2312.14881v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_14881

open SimpleGraph

open scoped SimpleGraph

private lemma strongProd_horiz_adj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {p q : V × W} (h : (G ⊠ H).Adj p q) (hv : p.2 = q.2) : G.Adj p.1 q.1 := by
  rcases strongProd_adj_iff_three_cases.mp h with ⟨_, hH⟩ | ⟨_, hG⟩ | ⟨_, hH⟩
  · exact False.elim (H.ne_of_adj hH hv)
  · exact hG
  · exact False.elim (H.ne_of_adj hH hv)

private lemma strongProd_vert_adj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {p q : V × W} (h : (G ⊠ H).Adj p q) (hv : p.2 ≠ q.2) (hu : p.1 = q.1) : H.Adj p.2 q.2 := by
  rcases strongProd_adj_iff_three_cases.mp h with ⟨_, hH⟩ | ⟨h2, _⟩ | ⟨hG, _⟩
  · exact hH
  · exact False.elim (hv h2)
  · exact False.elim (G.ne_of_adj hG hu)

private lemma strongProd_diag_adj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {p q : V × W} (h : (G ⊠ H).Adj p q) (hv : p.2 ≠ q.2) (hu : p.1 ≠ q.1) :
    G.Adj p.1 q.1 ∧ H.Adj p.2 q.2 := by
  rcases strongProd_adj_iff_three_cases.mp h with ⟨h1, _⟩ | ⟨h2, _⟩ | hboth
  · exact False.elim (hu h1)
  · exact False.elim (hv h2)
  · exact hboth

private noncomputable def strongProdEdgeColor {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (α : G.EdgeLabeling ℕ) (β : H.EdgeLabeling ℕ) (p q : V × W) (h : (G ⊠ H).Adj p q) : ℕ := by
  classical
  exact
    if hv : p.2 = q.2 then
      α.get p.1 q.1 (strongProd_horiz_adj h hv) + β.minIncidentColor p.2
    else if hu : p.1 = q.1 then
      α.maxIncidentColor p.1 + β.get p.2 q.2 (strongProd_vert_adj h hv hu) + 1
    else
      α.get p.1 q.1 (strongProd_diag_adj h hv hu).1 +
        β.get p.2 q.2 (strongProd_diag_adj h hv hu).2

private lemma strongProdEdgeColor_symm {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (α : G.EdgeLabeling ℕ) (β : H.EdgeLabeling ℕ) (p q : V × W) (h : (G ⊠ H).Adj p q) :
    strongProdEdgeColor α β q p h.symm = strongProdEdgeColor α β p q h := by
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  unfold strongProdEdgeColor
  by_cases hv : p₂ = q₂
  · subst hv
    rw [dite_eq_left rfl, dite_eq_left rfl, α.get_comm]
  · have hv' : q₂ ≠ p₂ := Ne.symm hv
    rw [dite_eq_right hv', dite_eq_right hv]
    by_cases hu : p₁ = q₁
    · subst hu
      rw [dite_eq_left rfl, dite_eq_left rfl, β.get_comm]
    · have hu' : q₁ ≠ p₁ := Ne.symm hu
      rw [dite_eq_right hu', dite_eq_right hu, α.get_comm, β.get_comm]

/-- Edge labeling of the strong product `G ⊠ H` induced by `α : G.EdgeLabeling ℕ` and
`β : H.EdgeLabeling ℕ`, shifting horizontal edges by `β.minIncidentColor`, vertical edges by
`α.maxIncidentColor + 1`, and assigning `α(u₁ u₂) + β(v₁ v₂)` to diagonal edges. -/
noncomputable def strongProdEdgeLabeling {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (α : G.EdgeLabeling ℕ) (β : H.EdgeLabeling ℕ) : (G ⊠ H).EdgeLabeling ℕ :=
  EdgeLabeling.mk (strongProdEdgeColor α β) (strongProdEdgeColor_symm α β)

@[simp]
lemma strongProdEdgeLabeling_get_horiz {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (α : G.EdgeLabeling ℕ) (β : H.EdgeLabeling ℕ) {u₁ u₂ : V} {v : W} (hG : G.Adj u₁ u₂) :
    (strongProdEdgeLabeling α β).get (u₁, v) (u₂, v)
        (strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inl ⟨rfl, hG⟩))) =
      α.get u₁ u₂ hG + β.minIncidentColor v := by
  let hadj : (G ⊠ H).Adj (u₁, v) (u₂, v) :=
    strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inl ⟨rfl, hG⟩))
  change strongProdEdgeColor α β (u₁, v) (u₂, v) hadj = _
  unfold strongProdEdgeColor
  rw [dite_eq_left rfl]

@[simp]
lemma strongProdEdgeLabeling_get_vert {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (α : G.EdgeLabeling ℕ) (β : H.EdgeLabeling ℕ) {u : V} {v₁ v₂ : W} (hH : H.Adj v₁ v₂) :
    (strongProdEdgeLabeling α β).get (u, v₁) (u, v₂)
        (strongProd_adj_iff_three_cases.mpr (Or.inl ⟨rfl, hH⟩)) =
      α.maxIncidentColor u + β.get v₁ v₂ hH + 1 := by
  have hne : v₁ ≠ v₂ := H.ne_of_adj hH
  let hadj : (G ⊠ H).Adj (u, v₁) (u, v₂) :=
    strongProd_adj_iff_three_cases.mpr (Or.inl ⟨rfl, hH⟩)
  change strongProdEdgeColor α β (u, v₁) (u, v₂) hadj = _
  unfold strongProdEdgeColor
  rw [dite_eq_right hne, dite_eq_left rfl]

@[simp]
lemma strongProdEdgeLabeling_get_diag {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (α : G.EdgeLabeling ℕ) (β : H.EdgeLabeling ℕ) {u₁ u₂ : V} {v₁ v₂ : W}
    (hG : G.Adj u₁ u₂) (hH : H.Adj v₁ v₂) :
    (strongProdEdgeLabeling α β).get (u₁, v₁) (u₂, v₂)
        (strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inr ⟨hG, hH⟩))) =
      α.get u₁ u₂ hG + β.get v₁ v₂ hH := by
  have hu : u₁ ≠ u₂ := G.ne_of_adj hG
  have hv : v₁ ≠ v₂ := H.ne_of_adj hH
  let hadj : (G ⊠ H).Adj (u₁, v₁) (u₂, v₂) :=
    strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inr ⟨hG, hH⟩))
  change strongProdEdgeColor α β (u₁, v₁) (u₂, v₂) hadj = _
  unfold strongProdEdgeColor
  rw [dite_eq_right hv, dite_eq_right hu]

private lemma strongProdEdgeLabeling_get_cases {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (α : G.EdgeLabeling ℕ) (β : H.EdgeLabeling ℕ)
    {u v : V} {x y : W} (hadj : (G ⊠ H).Adj (u, x) (v, y)) :
    (x = y ∧ ∃ hG : G.Adj u v,
      (strongProdEdgeLabeling α β).get (u, x) (v, y) hadj =
        α.get u v hG + β.minIncidentColor x) ∨
    (u = v ∧ ∃ hH : H.Adj x y,
      (strongProdEdgeLabeling α β).get (u, x) (v, y) hadj =
        α.maxIncidentColor u + β.get x y hH + 1) ∨
    (∃ (hG : G.Adj u v) (hH : H.Adj x y),
      (strongProdEdgeLabeling α β).get (u, x) (v, y) hadj =
        α.get u v hG + β.get x y hH) := by
  rcases strongProd_adj_iff_three_cases.mp hadj with ⟨h1, hH⟩ | ⟨h2, hG⟩ | ⟨hG, hH⟩
  · subst h1
    exact Or.inr (Or.inl ⟨rfl, hH, strongProdEdgeLabeling_get_vert α β hH⟩)
  · subst h2
    exact Or.inl ⟨rfl, hG, strongProdEdgeLabeling_get_horiz α β hG⟩
  · exact Or.inr (Or.inr ⟨hG, hH, strongProdEdgeLabeling_get_diag α β hG hH⟩)

private lemma ncard_biUnion_finset_le_sum {α β : Type*} (s : Finset α) (f : α → Set β)
    (hfin : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ (s : Set α), f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
    have hfin_s : ∀ x ∈ s, (f x).Finite := fun x hx ↦ hfin x (Finset.mem_insert_of_mem hx)
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (ih hfin_s) _)

private lemma ordConnected_strongProdEdgeLabeling {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {kα kβ : ℕ}
    {α : G.EdgeLabeling ℕ} {β : H.EdgeLabeling ℕ}
    (hα : G.IsImproperIntervalColoring kα α) (hβ : H.IsImproperIntervalColoring kβ β)
    (p : V × W) :
    Set.OrdConnected ((strongProdEdgeLabeling α β).incidentColorSet p) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  rcases p with ⟨u, v⟩
  let C := strongProdEdgeLabeling α β
  by_cases hu : G.IsIsolated u <;> by_cases hv : H.IsIsolated v
  · have hemp : C.incidentColorSet (u, v) = ∅ := by
      rw [C.incidentColorSet_eq_empty_iff]
      intro ⟨u', v'⟩ hadj
      rcases strongProd_adj_iff_three_cases.mp hadj with ⟨_, hH⟩ | ⟨_, hG⟩ | ⟨hG, _⟩
      · exact hv v' hH
      · exact hu u' hG
      · exact hu u' hG
    rw [hemp]
    exact Set.ordConnected_empty
  · have himg : C.incidentColorSet (u, v) =
        (· + (α.maxIncidentColor u + 1)) '' β.incidentColorSet v := by
      ext c
      simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_image]
      refine ⟨fun ⟨⟨u', v'⟩, hadj, heq⟩ ↦ ?_, fun ⟨b, ⟨v', hv', hbv⟩, hcb⟩ ↦ ?_⟩
      · rcases strongProdEdgeLabeling_get_cases α β hadj with
          ⟨_, hG, _⟩ | ⟨hu', hH, hval⟩ | ⟨hG, _, _⟩
        · exact False.elim (hu u' hG)
        · subst hu'
          refine ⟨β.get v v' hH, ⟨v', hH, rfl⟩, ?_⟩
          rw [← heq, hval]
          omega
        · exact False.elim (hu u' hG)
      · refine ⟨(u, v'), strongProd_adj_iff_three_cases.mpr (Or.inl ⟨rfl, hv'⟩), ?_⟩
        rw [strongProdEdgeLabeling_get_vert α β hv', hbv, ← hcb]
        omega
    rw [himg, Set.ordConnected_def]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hza, hzb⟩
    dsimp only at hza hzb
    refine ⟨z - (α.maxIncidentColor u + 1), ?_, by dsimp only; omega⟩
    exact (hβ.ordConnected_incidentColorSet v).out ha hb ⟨by omega, by omega⟩
  · have himg : C.incidentColorSet (u, v) =
        (· + β.minIncidentColor v) '' α.incidentColorSet u := by
      ext c
      simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_image]
      refine ⟨fun ⟨⟨u', v'⟩, hadj, heq⟩ ↦ ?_, fun ⟨a, ⟨u', hu', hau⟩, hca⟩ ↦ ?_⟩
      · rcases strongProdEdgeLabeling_get_cases α β hadj with
          ⟨hv', hG, hval⟩ | ⟨_, hH, _⟩ | ⟨_, hH, _⟩
        · subst hv'
          exact ⟨α.get u u' hG, ⟨u', hG, rfl⟩, hval.symm.trans heq⟩
        · exact False.elim (hv v' hH)
        · exact False.elim (hv v' hH)
      · refine ⟨(u', v), strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inl ⟨rfl, hu'⟩)), ?_⟩
        rw [strongProdEdgeLabeling_get_horiz α β hu', hau, ← hca]
    rw [himg, Set.ordConnected_def]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hza, hzb⟩
    dsimp only at hza hzb
    refine ⟨z - β.minIncidentColor v, ?_, by dsimp only; omega⟩
    exact (hα.ordConnected_incidentColorSet u).out ha hb ⟨by omega, by omega⟩
  · have hα_fin : (α.incidentColorSet u).Finite := α.finite_incidentColorSet u
    have hβ_fin : (β.incidentColorSet v).Finite := β.finite_incidentColorSet v
    have hα_le : α.minIncidentColor u ≤ α.maxIncidentColor u :=
      α.minIncidentColor_le_maxIncidentColor hα_fin
    have hβ_le : β.minIncidentColor v ≤ β.maxIncidentColor v :=
      β.minIncidentColor_le_maxIncidentColor hβ_fin
    have hIcc_α := incidentColorSet_eq_Icc_of_finite hα hu
    have hIcc_β := incidentColorSet_eq_Icc_of_finite hβ hv
    have hset : C.incidentColorSet (u, v) =
        Set.Icc (α.minIncidentColor u + β.minIncidentColor v)
          (α.maxIncidentColor u + β.maxIncidentColor v + 1) := by
      ext c
      simp only [Set.mem_Icc]
      constructor
      · intro hc
        obtain ⟨⟨u', v'⟩, hadj, heq⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc
        rw [← heq]
        rcases strongProdEdgeLabeling_get_cases α β hadj with
          ⟨hv', hG, hval⟩ | ⟨hu', hH, hval⟩ | ⟨hG, hH, hval⟩
        · subst hv'
          rw [hval]
          have h1 := α.minIncidentColor_le_of_adj hG
          have h2 := α.le_maxIncidentColor_of_adj hG hα_fin
          omega
        · subst hu'
          rw [hval]
          have h1 := β.minIncidentColor_le_of_adj hH
          have h2 := β.le_maxIncidentColor_of_adj hH hβ_fin
          omega
        · rw [hval]
          have h1 := α.minIncidentColor_le_of_adj hG
          have h2 := α.le_maxIncidentColor_of_adj hG hα_fin
          have h3 := β.minIncidentColor_le_of_adj hH
          have h4 := β.le_maxIncidentColor_of_adj hH hβ_fin
          omega
      · rintro ⟨hc1, hc2⟩
        by_cases hlow : c ≤ α.maxIncidentColor u + β.minIncidentColor v
        · have hc_α : c - β.minIncidentColor v ∈ α.incidentColorSet u := by
            rw [hIcc_α, Set.mem_Icc]
            omega
          obtain ⟨u', hu', hget⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc_α
          refine EdgeLabeling.mem_incidentColorSet_iff.mpr
            ⟨(u', v), strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inl ⟨rfl, hu'⟩)), ?_⟩
          rw [strongProdEdgeLabeling_get_horiz α β hu', hget]
          omega
        · have hc_β : c - (α.maxIncidentColor u + 1) ∈ β.incidentColorSet v := by
            rw [hIcc_β, Set.mem_Icc]
            omega
          obtain ⟨v', hv', hget⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc_β
          refine EdgeLabeling.mem_incidentColorSet_iff.mpr
            ⟨(u, v'), strongProd_adj_iff_three_cases.mpr (Or.inl ⟨rfl, hv'⟩), ?_⟩
          rw [strongProdEdgeLabeling_get_vert α β hv', hget]
          omega
    rw [hset]
    exact Set.ordConnected_Icc

/-- Under `kα`- and `kβ`-improper interval colorings `α` and `β`, `strongProdEdgeLabeling α β` is
a `(max kα kβ + G.maxDegree * kβ)`-improper interval coloring of `G ⊠ H`. -/
theorem isImproperIntervalColoring_strongProd {V W : Type*} [Fintype V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    {kα kβ : ℕ} {α : G.EdgeLabeling ℕ} {β : H.EdgeLabeling ℕ}
    (hα : G.IsImproperIntervalColoring kα α) (hβ : H.IsImproperIntervalColoring kβ β) :
    (G ⊠ H).IsImproperIntervalColoring (max kα kβ + G.maxDegree * kβ)
      (strongProdEdgeLabeling α β) := by
  classical
  have := Fintype.ofFinite W
  let C := strongProdEdgeLabeling α β
  refine ⟨ordConnected_strongProdEdgeLabeling hα hβ, fun ⟨u, v⟩ c ↦ ?_⟩
  refine ⟨C.finite_incidentColorNeighbors_of_finite (u, v) c, ?_⟩
  let Sh : Set (V × W) :=
    (fun u' ↦ (u', v)) '' α.incidentColorNeighbors u (c - β.minIncidentColor v)
  let Sv : Set (V × W) :=
    (fun v' ↦ (u, v')) '' β.incidentColorNeighbors v (c - α.maxIncidentColor u - 1)
  let fDiag : V → Set (V × W) := fun u' ↦
    if hG : G.Adj u u' then
      (fun v' ↦ (u', v')) '' β.incidentColorNeighbors v (c - α.get u u' hG)
    else ∅
  let Sdiag : Set (V × W) := ⋃ u' ∈ (G.neighborFinset u : Set V), fDiag u'
  have hSh_fin : Sh.Finite := (hα.finite_incidentColorNeighbors u _).image _
  have hSv_fin : Sv.Finite := (hβ.finite_incidentColorNeighbors v _).image _
  have hf_fin : ∀ u' ∈ G.neighborFinset u, (fDiag u').Finite := fun u' _ ↦ by
    by_cases hG : G.Adj u u'
    · simp only [fDiag, hG, ↓reduceDIte]
      exact (hβ.finite_incidentColorNeighbors v _).image _
    · simp only [fDiag, hG, ↓reduceDIte, Set.finite_empty]
  have hSdiag_fin : Sdiag.Finite := (G.neighborFinset u).finite_toSet.biUnion hf_fin
  have hSh_le : Sh.ncard ≤ kα :=
    (Set.ncard_image_le (hα.finite_incidentColorNeighbors u _)).trans
      (hα.ncard_incidentColorNeighbors_le u _)
  have hSv_le : Sv.ncard ≤ kβ :=
    (Set.ncard_image_le (hβ.finite_incidentColorNeighbors v _)).trans
      (hβ.ncard_incidentColorNeighbors_le v _)
  have hSdiag_le : Sdiag.ncard ≤ G.maxDegree * kβ := by
    calc
      Sdiag.ncard ≤ ∑ u' ∈ G.neighborFinset u, (fDiag u').ncard :=
        ncard_biUnion_finset_le_sum (G.neighborFinset u) fDiag hf_fin
      _ ≤ ∑ _u' ∈ G.neighborFinset u, kβ := Finset.sum_le_sum fun u' _ ↦ by
        by_cases hG : G.Adj u u'
        · simp only [fDiag, hG, ↓reduceDIte]
          exact (Set.ncard_image_le (hβ.finite_incidentColorNeighbors v _)).trans
            (hβ.ncard_incidentColorNeighbors_le v _)
        · simp [fDiag, hG]
      _ = G.degree u * kβ := by
        rw [Finset.sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree]
      _ ≤ G.maxDegree * kβ := Nat.mul_le_mul_right kβ (G.degree_le_maxDegree u)
  by_cases hrange : c ≤ α.maxIncidentColor u + β.minIncidentColor v
  · have hcov : C.incidentColorNeighbors (u, v) c ⊆ Sh ∪ Sdiag := by
      intro ⟨u', v'⟩ hp
      obtain ⟨hadj, heq⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hp
      rcases strongProdEdgeLabeling_get_cases α β hadj with
        ⟨hv', hG, hval⟩ | ⟨hu', hH, hval⟩ | ⟨hG, hH, hval⟩
      · subst hv'
        left
        refine ⟨u', EdgeLabeling.mem_incidentColorNeighbors_iff.mpr ⟨hG, ?_⟩, rfl⟩
        have hsum : α.get u u' hG + β.minIncidentColor v = c := by rw [← heq, hval]
        omega
      · subst hu'
        have hmin : β.minIncidentColor v ≤ β.get v v' hH := β.minIncidentColor_le_of_adj hH
        have hsum : α.maxIncidentColor u + β.get v v' hH + 1 = c := by rw [← heq, hval]
        omega
      · right
        refine Set.mem_iUnion₂.mpr ⟨u', ?_, ?_⟩
        · simpa [mem_neighborFinset] using hG
        · simp only [fDiag, hG, ↓reduceDIte]
          refine ⟨v', EdgeLabeling.mem_incidentColorNeighbors_iff.mpr ⟨hH, ?_⟩, rfl⟩
          have hsum : α.get u u' hG + β.get v v' hH = c := by rw [← heq, hval]
          omega
    calc
      (C.incidentColorNeighbors (u, v) c).ncard
          ≤ (Sh ∪ Sdiag).ncard := Set.ncard_le_ncard hcov (hSh_fin.union hSdiag_fin)
      _ ≤ Sh.ncard + Sdiag.ncard := Set.ncard_union_le Sh Sdiag
      _ ≤ kα + G.maxDegree * kβ := Nat.add_le_add hSh_le hSdiag_le
      _ ≤ max kα kβ + G.maxDegree * kβ := Nat.add_le_add_right (le_max_left kα kβ) _
  · have hcov : C.incidentColorNeighbors (u, v) c ⊆ Sv ∪ Sdiag := by
      intro ⟨u', v'⟩ hp
      obtain ⟨hadj, heq⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hp
      rcases strongProdEdgeLabeling_get_cases α β hadj with
        ⟨hv', hG, hval⟩ | ⟨hu', hH, hval⟩ | ⟨hG, hH, hval⟩
      · subst hv'
        have hmax : α.get u u' hG ≤ α.maxIncidentColor u :=
          α.le_maxIncidentColor_of_adj hG (α.finite_incidentColorSet u)
        have hsum : α.get u u' hG + β.minIncidentColor v = c := by rw [← heq, hval]
        omega
      · subst hu'
        left
        refine ⟨v', EdgeLabeling.mem_incidentColorNeighbors_iff.mpr ⟨hH, ?_⟩, rfl⟩
        have hsum : α.maxIncidentColor u + β.get v v' hH + 1 = c := by rw [← heq, hval]
        omega
      · right
        refine Set.mem_iUnion₂.mpr ⟨u', ?_, ?_⟩
        · simpa [mem_neighborFinset] using hG
        · simp only [fDiag, hG, ↓reduceDIte]
          refine ⟨v', EdgeLabeling.mem_incidentColorNeighbors_iff.mpr ⟨hH, ?_⟩, rfl⟩
          have hsum : α.get u u' hG + β.get v v' hH = c := by rw [← heq, hval]
          omega
    calc
      (C.incidentColorNeighbors (u, v) c).ncard
          ≤ (Sv ∪ Sdiag).ncard := Set.ncard_le_ncard hcov (hSv_fin.union hSdiag_fin)
      _ ≤ Sv.ncard + Sdiag.ncard := Set.ncard_union_le Sv Sdiag
      _ ≤ kβ + G.maxDegree * kβ := Nat.add_le_add hSv_le hSdiag_le
      _ ≤ max kα kβ + G.maxDegree * kβ := Nat.add_le_add_right (le_max_right kα kβ) _

/-- **Strong Product Upper Bound**: for any finite simple graphs `G` and `H`,
`(G ⊠ H).intervalColoringImpropriety ≤ max μ_int(G) μ_int(H) + Δ(G) * μ_int(H) + Δ(H) * μ_int(G)`.
-/
theorem intervalColoringImpropriety_strongProd_le
    {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G ⊠ H).intervalColoringImpropriety ≤
      max G.intervalColoringImpropriety H.intervalColoringImpropriety +
        G.maxDegree * H.intervalColoringImpropriety +
        H.maxDegree * G.intervalColoringImpropriety := by
  obtain ⟨α, hα⟩ := G.exists_isImproperIntervalColoring_impropriety
  obtain ⟨β, hβ⟩ := H.exists_isImproperIntervalColoring_impropriety
  exact (intervalColoringImpropriety_le (isImproperIntervalColoring_strongProd hα hβ)).trans
    (Nat.le_add_right _ _)

/-- Concrete benchmark check on `K_2 ⊠ K_2`: the strong product upper bound holds. -/
theorem intervalColoringImpropriety_strongProd_top_fin_two :
    ((⊤ : SimpleGraph (Fin 2)) ⊠ (⊤ : SimpleGraph (Fin 2))).intervalColoringImpropriety ≤ 3 := by
  have h := intervalColoringImpropriety_strongProd_le
    (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))
  rw [intervalColoringImpropriety_top_fin_two, maxDegree_top] at h
  simpa using h

end Papers.arxiv_2312_14881
