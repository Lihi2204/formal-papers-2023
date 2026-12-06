module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Quentin Deschamps, Aline
   Parreau, "Metric dimension parameterized by treewidth in chordal graphs", arXiv:2303.10646,
   https://arxiv.org/abs/2303.10646. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10646.Resolving
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension

/-!
# Extended Metric Dimension (EMD), Traces, Leaf Rule, and Exact Distance Sets
(`arXiv:2303.10646`, Section 3.1 & Section 3.2.1)

This module formalizes Section 3.1 (`sec:defpb`) and Section 3.2.1 of Bousquet–Deschamps–Parreau
(`arXiv:2303.10646`):

- `SubtreeSpec`: self-contained local specification of a subtree of a valid `NiceCliqueTree`.
- Vector operations (`vecMin`, `restrictVec`, `extendVec`, `extendErase`, `castVec`), distance
  vectors (`distVec`), valid traces (`IsValidTrace`, `traceVec`, `traceSet`), vector resolution
  (`ResolvesVec`, `SetResolvesVec`), and the **Trace Resolution Lemma** (`main.tex:344-350`).
- Extended Metric Dimension instances (`EMDData`, `IsValidEMDInstance`), solutions
  (`IsEMDSolution`, `def_instance`), and dimension (`emdDim`, `def_dim`), with the closed
  `D_pair` outer-distance range (`d(y, K) ≤ d(x, K) + 1 ≤ 3`) required for sound and complete
  introduce/forget transitions.
- **Lemma `correct`** (`main.tex:393-395`): `emdDim_root_eq_minResolvingContaining`.
- **Lemma `calcul_leaf`** (`main.tex:407-418`): `emdDim_leaf`.
- Computable exact `insideDist3` / `outsideDist3` distance-vector sets for every node of a
  `NiceCliqueTree` (`mem_insideDist3_iff`, `outsideDist3_spec`).
-/

public section

namespace Papers.arxiv_2303_10646

open SimpleGraph

/-! ### Self-contained subtree specification -/

section SubtreeSpecSection

variable {V : Type*} [DecidableEq V]

/-- Self-contained local specification of a subtree `t` of a valid `NiceCliqueTree` of `G`:
local validity, subtree-boundary separation, and internal edge coverage. -/
@[expose, nolint defsWithUnderscore]
def SubtreeSpec (G : SimpleGraph V) (t : NiceCliqueTree V) : Prop :=
  t.LocalValid G ∧
  (∀ ⦃u w : V⦄, u ∈ t.subtreeVerts \ t.bag → w ∉ t.subtreeVerts → ¬ G.Adj u w) ∧
  (∀ ⦃u w : V⦄, u ∈ t.subtreeVerts → w ∈ t.subtreeVerts → G.Adj u w → t.CoversPair u w)

theorem NiceCliqueTree.IsNiceCliqueTreeOf.subtreeSpec [Fintype V] {G : SimpleGraph V}
    {T : NiceCliqueTree V} (hT : T.IsNiceCliqueTreeOf G) : SubtreeSpec G T :=
  ⟨hT.1, fun _ _ _ hw ↦ (hw (hT.2.1 ▸ Finset.mem_univ _)).elim,
    fun _ _ _ _ hadj ↦ hT.2.2 hadj⟩

theorem SubtreeSpec.introduce_child {G : SimpleGraph V} {v : V} {c : NiceCliqueTree V}
    (h : SubtreeSpec G (.introduce v c)) : SubtreeSpec G c := by
  obtain ⟨⟨hv_not, -, hc_val⟩, hsep, hcov⟩ := h
  refine ⟨hc_val, ?_, ?_⟩
  · intro u w hu hw hadj
    obtain ⟨hu_c, hu_nbag⟩ := Finset.mem_sdiff.mp hu
    by_cases hwv : w = v
    · subst hwv
      rcases hcov (Finset.mem_insert_of_mem hu_c) (Finset.mem_insert_self w _) hadj with
          ⟨hu_in, -⟩ | hcc
      · rcases Finset.mem_insert.mp hu_in with rfl | hu_bag
        · exact hv_not hu_c
        · exact hu_nbag hu_bag
      · exact hv_not hcc.mem_subtreeVerts.2
    · have hu_diff : u ∈ (NiceCliqueTree.introduce v c).subtreeVerts \
          (NiceCliqueTree.introduce v c).bag := by
        rw [NiceCliqueTree.subtreeVerts_introduce, NiceCliqueTree.bag_introduce, Finset.mem_sdiff]
        exact ⟨Finset.mem_insert_of_mem hu_c, fun hm ↦ by
          rcases Finset.mem_insert.mp hm with rfl | hm'
          · exact hv_not hu_c
          · exact hu_nbag hm'⟩
      have hw_not : w ∉ (NiceCliqueTree.introduce v c).subtreeVerts := by
        rw [NiceCliqueTree.subtreeVerts_introduce, Finset.mem_insert]
        exact not_or.mpr ⟨hwv, hw⟩
      exact hsep hu_diff hw_not hadj
  · intro u w hu hw hadj
    rcases hcov (Finset.mem_insert_of_mem hu) (Finset.mem_insert_of_mem hw) hadj with
        ⟨hu_in, hw_in⟩ | hcc
    · have hu_bag : u ∈ c.bag :=
        (Finset.mem_insert.mp hu_in).resolve_left (fun h' ↦ hv_not (h' ▸ hu))
      have hw_bag : w ∈ c.bag :=
        (Finset.mem_insert.mp hw_in).resolve_left (fun h' ↦ hv_not (h' ▸ hw))
      cases c with
      | leaf _ => exact ⟨hu_bag, hw_bag⟩
      | introduce _ _ => exact Or.inl ⟨hu_bag, hw_bag⟩
      | forget _ _ => exact Or.inl ⟨hu_bag, hw_bag⟩
      | join _ _ => exact Or.inl ⟨hu_bag, hw_bag⟩
    · exact hcc

theorem SubtreeSpec.forget_child {G : SimpleGraph V} {v : V} {c : NiceCliqueTree V}
    (h : SubtreeSpec G (.forget v c)) : SubtreeSpec G c := by
  obtain ⟨⟨-, -, hc_val⟩, hsep, hcov⟩ := h
  refine ⟨hc_val, ?_, ?_⟩
  · intro u w hu hw hadj
    obtain ⟨hu_c, hu_nbag⟩ := Finset.mem_sdiff.mp hu
    exact hsep (Finset.mem_sdiff.mpr ⟨hu_c, fun hm ↦ hu_nbag (Finset.erase_subset v _ hm)⟩) hw hadj
  · intro u w hu hw hadj
    rcases hcov hu hw hadj with ⟨hu_in, hw_in⟩ | hcc
    · have hu_bag : u ∈ c.bag := Finset.erase_subset v _ hu_in
      have hw_bag : w ∈ c.bag := Finset.erase_subset v _ hw_in
      cases c with
      | leaf _ => exact ⟨hu_bag, hw_bag⟩
      | introduce _ _ => exact Or.inl ⟨hu_bag, hw_bag⟩
      | forget _ _ => exact Or.inl ⟨hu_bag, hw_bag⟩
      | join _ _ => exact Or.inl ⟨hu_bag, hw_bag⟩
    · exact hcc

theorem SubtreeSpec.join_left {G : SimpleGraph V} {l r : NiceCliqueTree V}
    (h : SubtreeSpec G (.join l r)) : SubtreeSpec G l := by
  obtain ⟨⟨hbag, hdisj, hl_val, -⟩, hsep, hcov⟩ := h
  refine ⟨hl_val, ?_, ?_⟩
  · intro u w hu hw hadj
    obtain ⟨hu_l, hu_nbag⟩ := Finset.mem_sdiff.mp hu
    by_cases hwr : w ∈ r.subtreeVerts
    · rcases hcov (Finset.mem_union_left _ hu_l) (Finset.mem_union_right _ hwr) hadj with
          ⟨hu_in, -⟩ | hcl | hcr
      · exact hu_nbag hu_in
      · exact hw hcl.mem_subtreeVerts.2
      · exact Finset.disjoint_left.mp hdisj hu hcr.mem_subtreeVerts.1
    · exact hsep (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hu_l, hu_nbag⟩)
        (by rw [NiceCliqueTree.subtreeVerts_join, Finset.mem_union]; exact not_or.mpr ⟨hw, hwr⟩)
        hadj
  · intro u w hu hw hadj
    rcases hcov (Finset.mem_union_left _ hu) (Finset.mem_union_left _ hw) hadj with
        ⟨hu_in, hw_in⟩ | hcl | hcr
    · cases l with
      | leaf _ => exact ⟨hu_in, hw_in⟩
      | introduce _ _ => exact Or.inl ⟨hu_in, hw_in⟩
      | forget _ _ => exact Or.inl ⟨hu_in, hw_in⟩
      | join _ _ => exact Or.inl ⟨hu_in, hw_in⟩
    · exact hcl
    · by_cases hub : u ∈ l.bag
      · by_cases hwb : w ∈ l.bag
        · cases l with
          | leaf _ => exact ⟨hub, hwb⟩
          | introduce _ _ => exact Or.inl ⟨hub, hwb⟩
          | forget _ _ => exact Or.inl ⟨hub, hwb⟩
          | join _ _ => exact Or.inl ⟨hub, hwb⟩
        · exact (Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hw, hwb⟩)
            hcr.mem_subtreeVerts.2).elim
      · exact (Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hu, hub⟩)
          hcr.mem_subtreeVerts.1).elim

theorem SubtreeSpec.join_right {G : SimpleGraph V} {l r : NiceCliqueTree V}
    (h : SubtreeSpec G (.join l r)) : SubtreeSpec G r := by
  obtain ⟨⟨hbag, hdisj, -, hr_val⟩, hsep, hcov⟩ := h
  have hdisj' := NiceCliqueTree.disjoint_join_right hbag hdisj
  refine ⟨hr_val, ?_, ?_⟩
  · intro u w hu hw hadj
    obtain ⟨hu_r, hu_nbag⟩ := Finset.mem_sdiff.mp hu
    by_cases hwl : w ∈ l.subtreeVerts
    · rcases hcov (Finset.mem_union_right _ hu_r) (Finset.mem_union_left _ hwl) hadj with
          ⟨hu_in, -⟩ | hcl | hcr
      · exact hu_nbag (hbag ▸ hu_in)
      · exact Finset.disjoint_left.mp hdisj' hu hcl.mem_subtreeVerts.1
      · exact hw hcr.mem_subtreeVerts.2
    · exact hsep
        (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hu_r, fun hm ↦ hu_nbag (hbag ▸ hm)⟩)
        (by rw [NiceCliqueTree.subtreeVerts_join, Finset.mem_union]; exact not_or.mpr ⟨hwl, hw⟩)
        hadj
  · intro u w hu hw hadj
    rcases hcov (Finset.mem_union_right _ hu) (Finset.mem_union_right _ hw) hadj with
        ⟨hu_in, hw_in⟩ | hcl | hcr
    · rw [hbag] at hu_in hw_in
      cases r with
      | leaf _ => exact ⟨hu_in, hw_in⟩
      | introduce _ _ => exact Or.inl ⟨hu_in, hw_in⟩
      | forget _ _ => exact Or.inl ⟨hu_in, hw_in⟩
      | join _ _ => exact Or.inl ⟨hu_in, hw_in⟩
    · by_cases hub : u ∈ r.bag
      · by_cases hwb : w ∈ r.bag
        · cases r with
          | leaf _ => exact ⟨hub, hwb⟩
          | introduce _ _ => exact Or.inl ⟨hub, hwb⟩
          | forget _ _ => exact Or.inl ⟨hub, hwb⟩
          | join _ _ => exact Or.inl ⟨hub, hwb⟩
        · exact (Finset.disjoint_left.mp hdisj' (Finset.mem_sdiff.mpr ⟨hw, hwb⟩)
            hcl.mem_subtreeVerts.2).elim
      · exact (Finset.disjoint_left.mp hdisj' (Finset.mem_sdiff.mpr ⟨hu, hub⟩)
          hcl.mem_subtreeVerts.1).elim
    · exact hcr

/-- Under `SubtreeSpec G t`, `t.bag` separates any vertex in `t.subtreeVerts` from any vertex
outside `t.subtreeVerts`. -/
theorem SubtreeSpec.separates_of_mem_notMem {G : SimpleGraph V} {t : NiceCliqueTree V}
    (h : SubtreeSpec G t) {x y : V} (hx : x ∈ t.subtreeVerts) (hy : y ∉ t.subtreeVerts) :
    Separates G (t.bag : Set V) x y :=
  separates_of_no_edge
    (fun _ _ hu hw ↦
      h.2.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hu.1, Finset.mem_coe.not.mp hu.2⟩)
        (Finset.mem_coe.not.mp hw))
    (Finset.mem_coe.mpr hx) (Finset.mem_coe.not.mpr hy)

/-- Under `SubtreeSpec G (.join l r)`, the common bag `l.bag` separates every `x ∈ l.subtreeVerts`
from every `y ∈ r.subtreeVerts`. -/
theorem SubtreeSpec.separates_join {G : SimpleGraph V} {l r : NiceCliqueTree V}
    (h : SubtreeSpec G (.join l r)) {x y : V} (hx : x ∈ l.subtreeVerts) (hy : y ∈ r.subtreeVerts) :
    Separates G (l.bag : Set V) x y := by
  by_cases hyl : y ∈ l.subtreeVerts
  · have hyb : y ∈ l.bag := by
      by_contra hnb
      exact Finset.disjoint_left.mp h.1.2.1 (Finset.mem_sdiff.mpr ⟨hyl, hnb⟩) hy
    exact separates_of_mem_right (Finset.mem_coe.mpr hyb)
  · exact h.join_left.separates_of_mem_notMem hx hyl

end SubtreeSpecSection

/-! ### Vector operations, traces, and vector resolution (`main.tex:316-355`) -/

section VectorsAndTraces

variable {V α : Type*}

/-- Minimum coordinate of a natural-valued vector on a bag `K` (`0` if `K` is empty). -/
@[expose, nolint defsWithUnderscore]
def vecMin {K : Finset V} (f : K → ℕ) : ℕ :=
  if hK : K.Nonempty then
    (K.attach.image f).min' (by
      obtain ⟨u, hu⟩ := hK
      exact ⟨f ⟨u, hu⟩, Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach K _, rfl⟩⟩)
  else 0

theorem vecMin_le {K : Finset V} (hK : K.Nonempty) (f : K → ℕ) (u : K) :
    vecMin f ≤ f u := by
  simp only [vecMin, hK, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨u, Finset.mem_attach K u, rfl⟩)

theorem exists_eq_vecMin {K : Finset V} (hK : K.Nonempty) (f : K → ℕ) :
    ∃ u : K, f u = vecMin f := by
  simp only [vecMin, hK, ↓reduceDIte]
  have hmem := Finset.min'_mem (K.attach.image f) (by
    obtain ⟨u, hu⟩ := hK
    exact ⟨f ⟨u, hu⟩, Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach K _, rfl⟩⟩)
  rcases Finset.mem_image.mp hmem with ⟨u, -, hu⟩
  exact ⟨u, hu⟩

theorem le_vecMin {K : Finset V} (hK : K.Nonempty) {f : K → ℕ} {m : ℕ}
    (h : ∀ u : K, m ≤ f u) : m ≤ vecMin f := by
  obtain ⟨u, hu⟩ := exists_eq_vecMin hK f
  rw [← hu]; exact h u

theorem vecMin_add_const {K : Finset V} (hK : K.Nonempty) (f : K → ℕ) (c : ℕ) :
    vecMin (fun u ↦ f u + c) = vecMin f + c := by
  obtain ⟨u₁, hu₁⟩ := exists_eq_vecMin hK f
  obtain ⟨u₂, hu₂⟩ := exists_eq_vecMin hK (fun u ↦ f u + c)
  have h1 := vecMin_le hK (fun u ↦ f u + c) u₁
  have h2 := vecMin_le hK f u₂
  omega

/-- Restriction of a vector on `K₂` to a subset `K₁ ⊆ K₂` (corresponds to `r⁻`). -/
@[expose, nolint defsWithUnderscore]
def restrictVec {K₁ K₂ : Finset V} (h : K₁ ⊆ K₂) (f : K₂ → α) : K₁ → α :=
  fun u ↦ f ⟨u.1, h u.2⟩

theorem restrictVec_apply {K₁ K₂ : Finset V} (h : K₁ ⊆ K₂) (f : K₂ → α) (u : K₁) :
    restrictVec h f u = f ⟨u.1, h u.2⟩ := rfl

/-- Extension of a vector on `K` to `insert v K` by assigning value `m` at `v` (corresponds to
`r | m` when `v ∉ K`). -/
@[expose, nolint defsWithUnderscore]
def extendVec [DecidableEq V] {K : Finset V} (f : K → α) (v : V) (m : α) :
    ↥(insert v K) → α :=
  fun u ↦ if h : u.1 ∈ K then f ⟨u.1, h⟩ else m

theorem extendVec_apply [DecidableEq V] {K : Finset V} (f : K → α) (v : V) (m : α)
    (u : ↥(insert v K)) :
    extendVec f v m u = if h : u.1 ∈ K then f ⟨u.1, h⟩ else m := rfl

@[simp]
theorem extendVec_of_mem [DecidableEq V] {K : Finset V} (f : K → α) (v : V) (m : α)
    {x : V} (hx : x ∈ K) :
    extendVec f v m ⟨x, Finset.mem_insert_of_mem hx⟩ = f ⟨x, hx⟩ := by
  simp [extendVec, hx]

@[simp]
theorem extendVec_self [DecidableEq V] {K : Finset V} (f : K → α) {v : V} (hv : v ∉ K) (m : α) :
    extendVec f v m ⟨v, Finset.mem_insert_self v K⟩ = m := by
  simp [extendVec, hv]

@[simp]
theorem restrictVec_extendVec [DecidableEq V] {K : Finset V} (f : K → α) (v : V) (m : α) :
    restrictVec (Finset.subset_insert v K) (extendVec f v m) = f := by
  ext ⟨x, hx⟩; simp [restrictVec, extendVec, hx]

/-- Extension of a vector on `K.erase v` to `K` by assigning value `m` at `v`. -/
@[expose, nolint defsWithUnderscore]
def extendErase [DecidableEq V] {K : Finset V} (v : V) (f : ↥(K.erase v) → α) (m : α) :
    K → α :=
  fun u ↦ if h : u.1 = v then m else f ⟨u.1, Finset.mem_erase.mpr ⟨h, u.2⟩⟩

theorem extendErase_apply [DecidableEq V] {K : Finset V} (v : V) (f : ↥(K.erase v) → α)
    (m : α) (u : K) :
    extendErase v f m u = if h : u.1 = v then m else f ⟨u.1, Finset.mem_erase.mpr ⟨h, u.2⟩⟩ := rfl

@[simp]
theorem extendErase_self [DecidableEq V] {K : Finset V} (v : V) (f : ↥(K.erase v) → α)
    (m : α) (hv : v ∈ K) :
    extendErase v f m ⟨v, hv⟩ = m := by
  simp [extendErase]

@[simp]
theorem extendErase_of_ne [DecidableEq V] {K : Finset V} (v : V) (f : ↥(K.erase v) → α)
    (m : α) {x : V} (hx : x ∈ K) (hne : x ≠ v) :
    extendErase v f m ⟨x, hx⟩ = f ⟨x, Finset.mem_erase.mpr ⟨hne, hx⟩⟩ := by
  simp [extendErase, hne]

@[simp]
theorem restrictVec_extendErase [DecidableEq V] {K : Finset V} (v : V)
    (f : ↥(K.erase v) → α) (m : α) :
    restrictVec (Finset.erase_subset v K) (extendErase v f m) = f := by
  ext ⟨x, hx⟩
  have hne : x ≠ v := (Finset.mem_erase.mp hx).1
  simp [restrictVec, extendErase, hne]

/-- Transport a vector along an equality of bags `K₁ = K₂`. -/
@[expose, nolint defsWithUnderscore]
def castVec {K₁ K₂ : Finset V} (h : K₁ = K₂) (f : K₁ → α) : K₂ → α :=
  fun u ↦ f ⟨u.1, h.symm ▸ u.2⟩

theorem castVec_apply {K₁ K₂ : Finset V} (h : K₁ = K₂) (f : K₁ → α) (u : K₂) :
    castVec h f u = f ⟨u.1, h.symm ▸ u.2⟩ := rfl

/-- A Boolean trace vector on `K` is *valid* if it is not the all-ones vector, i.e., at least one
coordinate is `false` (`0`). -/
@[expose, nolint defsWithUnderscore]
def IsValidTrace {K : Finset V} (r : K → Bool) : Prop :=
  ∃ u : K, r u = false

@[nolint defsWithUnderscore]
instance instDecidableIsValidTrace {K : Finset V} (r : K → Bool) : Decidable (IsValidTrace r) :=
  Fintype.decidableExistsFintype

/-- Distance vector of a vertex `x` to a bag `K` (`main.tex:326`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def distVec (G : SimpleGraph V) (K : Finset V) (x : V) : K → ℕ :=
  fun u ↦ G.dist x u.1

theorem distVec_apply (G : SimpleGraph V) (K : Finset V) (x : V) (u : K) :
    distVec G K x u = G.dist x u.1 := rfl

theorem vecMin_distVec {G : SimpleGraph V} {K : Finset V} (hK : K.Nonempty) (x : V) :
    vecMin (distVec G K x) = distToSet G x (K : Set V) := by
  obtain ⟨u, hu⟩ := exists_eq_vecMin hK (distVec G K x)
  obtain ⟨w, hwK, hweq⟩ := exists_mem_dist_eq_distToSet (G := G) (x := x)
    (Finset.coe_nonempty.mpr hK)
  have h1 : distToSet G x (K : Set V) ≤ vecMin (distVec G K x) := by
    rw [← hu]; exact distToSet_le (Finset.mem_coe.mpr u.2)
  have h2 : vecMin (distVec G K x) ≤ distToSet G x (K : Set V) := by
    rw [← hweq]; exact vecMin_le hK (distVec G K x) ⟨w, Finset.mem_coe.mp hwK⟩
  omega

/-- Trace vector of a vertex `x` on a clique `K` (`main.tex:333`): coordinate `u` is `false` (`0`)
if `G.dist x u = d(x, K)` and `true` (`1`) otherwise (`d(x, K) + 1`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def traceVec (G : SimpleGraph V) (K : Finset V) (x : V) : K → Bool :=
  fun u ↦ decide (G.dist x u.1 ≠ distToSet G x (K : Set V))

theorem traceVec_apply (G : SimpleGraph V) (K : Finset V) (x : V) (u : K) :
    traceVec G K x u = decide (G.dist x u.1 ≠ distToSet G x (K : Set V)) := rfl

theorem traceVec_eq_false_iff {G : SimpleGraph V} {K : Finset V} {x : V} {u : K} :
    traceVec G K x u = false ↔ G.dist x u.1 = distToSet G x (K : Set V) := by
  simp [traceVec]

theorem traceVec_eq_true_iff {G : SimpleGraph V} {K : Finset V} {x : V} {u : K} :
    traceVec G K x u = true ↔ G.dist x u.1 ≠ distToSet G x (K : Set V) := by
  simp [traceVec]

theorem dist_eq_distToSet_add_traceVec {G : SimpleGraph V} (hG : G.Connected) {K : Finset V}
    (hK : G.IsClique (K : Set V)) (hKne : K.Nonempty) (x : V) (u : K) :
    G.dist x u.1 = distToSet G x (K : Set V) + if traceVec G K x u then 1 else 0 := by
  rcases dist_eq_distToSet_or_add_one hG hK (Finset.coe_nonempty.mpr hKne)
      (Finset.mem_coe.mpr u.2) with h0 | h1
  · have hf : traceVec G K x u = false := traceVec_eq_false_iff.mpr h0
    simp [hf, h0]
  · have ht : traceVec G K x u = true := traceVec_eq_true_iff.mpr (by omega)
    simp [ht, h1]

theorem isValidTrace_traceVec {G : SimpleGraph V} {K : Finset V} (hKne : K.Nonempty) (x : V) :
    IsValidTrace (traceVec G K x) := by
  obtain ⟨u, huK, heq⟩ := exists_mem_dist_eq_distToSet (G := G) (x := x)
    (Finset.coe_nonempty.mpr hKne)
  exact ⟨⟨u, Finset.mem_coe.mp huK⟩, traceVec_eq_false_iff.mpr heq⟩

/-- Trace set `Tr_K(S)` of a finite vertex set `S` on `K` (`main.tex:335`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def traceSet (G : SimpleGraph V) (K : Finset V) (S : Finset V) : Finset (K → Bool) :=
  S.image (traceVec G K)

theorem traceSet_eq_image (G : SimpleGraph V) (K : Finset V) (S : Finset V) :
    traceSet G K S = S.image (traceVec G K) := rfl

/-- Vector resolution (`def_resolve_vec`, `main.tex:340-342`): trace vector `r` resolves `(p, q)`
if `min_u (p u + r u) ≠ min_u (q u + r u)`. -/
@[expose, nolint defsWithUnderscore]
def ResolvesVec {K : Finset V} (r : K → Bool) (p q : K → ℕ) : Prop :=
  vecMin (fun u ↦ p u + if r u then 1 else 0) ≠ vecMin (fun u ↦ q u + if r u then 1 else 0)

theorem resolvesVec_iff {K : Finset V} {r : K → Bool} {p q : K → ℕ} :
    ResolvesVec r p q ↔
      vecMin (fun u ↦ p u + if r u then 1 else 0) ≠
        vecMin (fun u ↦ q u + if r u then 1 else 0) := Iff.rfl

@[nolint defsWithUnderscore]
instance instDecidableResolvesVec {K : Finset V} (r : K → Bool) (p q : K → ℕ) :
    Decidable (ResolvesVec r p q) :=
  inferInstanceAs (Decidable (_ ≠ _))

/-- Resolution of a pair of distance vectors by a set `M` of trace vectors (`main.tex:353-355`). -/
@[expose, nolint defsWithUnderscore]
def SetResolvesVec {K : Finset V} (M : Finset (K → Bool)) (p q : K → ℕ) : Prop :=
  ∃ r ∈ M, ResolvesVec r p q

@[nolint defsWithUnderscore]
instance instDecidableSetResolvesVec {K : Finset V} (M : Finset (K → Bool))
    (p q : K → ℕ) : Decidable (SetResolvesVec M p q) :=
  Finset.decidableExistsAndFinset

theorem ResolvesVec.symm {K : Finset V} {r : K → Bool} {p q : K → ℕ}
    (h : ResolvesVec r p q) : ResolvesVec r q p :=
  Ne.symm h

theorem resolvesVec_shift_add_one {K : Finset V} (hK : K.Nonempty) (r : K → Bool)
    {p q p' q' : K → ℕ} (hp : ∀ u, p u = p' u + 1) (hq : ∀ u, q u = q' u + 1) :
    ResolvesVec r p' q' → ResolvesVec r p q := by
  intro hne
  unfold ResolvesVec at hne ⊢
  have h1 : (fun u ↦ p u + if r u then 1 else 0) = fun u ↦ (p' u + if r u then 1 else 0) + 1 := by
    ext u; rw [hp u]; omega
  have h2 : (fun u ↦ q u + if r u then 1 else 0) = fun u ↦ (q' u + if r u then 1 else 0) + 1 := by
    ext u; rw [hq u]; omega
  rw [h1, h2, vecMin_add_const hK, vecMin_add_const hK]
  omega

/-- Exact distance formula via trace across a clique separator `K`: if `K` is a nonempty clique
separating `s` and `x`, then `G.dist s x = d(s, K) + min_{u ∈ K} (d(x, u) + trace_K(s)_u)`. -/
theorem dist_eq_distToSet_add_vecMin_of_separates {G : SimpleGraph V} (hG : G.Connected)
    {K : Finset V} (hK : G.IsClique (K : Set V)) (hKne : K.Nonempty) {s x : V}
    (hsep : Separates G (K : Set V) s x) :
    G.dist s x = distToSet G s (K : Set V) +
      vecMin (fun u ↦ distVec G K x u + if traceVec G K s u then 1 else 0) := by
  rw [dist_eq_sInf_add_of_separates hG hsep]
  have hfun : ∀ u : K, G.dist s u.1 + G.dist u.1 x =
      (distVec G K x u + if traceVec G K s u then 1 else 0) + distToSet G s (K : Set V) := by
    intro u
    have hs := dist_eq_distToSet_add_traceVec hG hK hKne s u
    have hcm : G.dist u.1 x = G.dist x u.1 := G.dist_comm
    dsimp only [distVec]
    omega
  obtain ⟨u₁, hu₁⟩ := exists_eq_vecMin hKne
    (fun u ↦ distVec G K x u + if traceVec G K s u then 1 else 0)
  have hmem₁ : (distVec G K x u₁ + if traceVec G K s u₁ then 1 else 0) + distToSet G s (K : Set V)
      ∈ (fun u ↦ G.dist s u + G.dist u x) '' (K : Set V) :=
    ⟨u₁.1, Finset.mem_coe.mpr u₁.2, hfun u₁⟩
  have hle : sInf ((fun u ↦ G.dist s u + G.dist u x) '' (K : Set V)) ≤
      distToSet G s (K : Set V) +
        vecMin (fun u ↦ distVec G K x u + if traceVec G K s u then 1 else 0) := by
    have := Nat.sInf_le hmem₁
    omega
  have hge : distToSet G s (K : Set V) +
      vecMin (fun u ↦ distVec G K x u + if traceVec G K s u then 1 else 0) ≤
      sInf ((fun u ↦ G.dist s u + G.dist u x) '' (K : Set V)) := by
    refine le_csInf ⟨_, hmem₁⟩ ?_
    rintro _ ⟨w, hwK, rfl⟩
    have hstep := vecMin_le hKne
      (fun u ↦ distVec G K x u + if traceVec G K s u then 1 else 0) ⟨w, Finset.mem_coe.mp hwK⟩
    have hf := hfun ⟨w, Finset.mem_coe.mp hwK⟩
    dsimp only at hstep hf ⊢
    omega
  omega

/-- **Trace Resolution Lemma (`arXiv:2303.10646`, Section 3.1, `main.tex:344-350`)**, strengthened
to an exact equivalence: if `K` is a nonempty clique separating `s` from both `x` and `y`, then
`s` resolves `(x, y)` iff `traceVec G K s` resolves `(distVec G K x, distVec G K y)`. -/
theorem resolves_iff_resolvesVec_of_separates {G : SimpleGraph V} (hG : G.Connected)
    {K : Finset V} (hK : G.IsClique (K : Set V)) (hKne : K.Nonempty) {s x y : V}
    (hsepx : Separates G (K : Set V) s x) (hsepy : Separates G (K : Set V) s y) :
    Resolves G s x y ↔ ResolvesVec (traceVec G K s) (distVec G K x) (distVec G K y) := by
  have hx := dist_eq_distToSet_add_vecMin_of_separates hG hK hKne hsepx
  have hy := dist_eq_distToSet_add_vecMin_of_separates hG hK hKne hsepy
  rw [resolves_iff, resolvesVec_iff, hx, hy]
  omega

/-- Two vertices `y₁, y₂` separated from `s` by `K` with identical distance vectors to `K` have the
same distance to `s`. -/
theorem dist_eq_of_separates_of_distVec_eq {G : SimpleGraph V} (hG : G.Connected)
    {K : Finset V} {s y₁ y₂ : V}
    (h1 : Separates G (K : Set V) s y₁) (h2 : Separates G (K : Set V) s y₂)
    (heq : distVec G K y₁ = distVec G K y₂) : G.dist s y₁ = G.dist s y₂ := by
  rw [dist_eq_sInf_add_of_separates hG h1, dist_eq_sInf_add_of_separates hG h2]
  congr 1
  ext d
  simp only [Set.mem_image, Finset.mem_coe]
  constructor <;> rintro ⟨u, huK, rfl⟩ <;> refine ⟨u, huK, ?_⟩
  · have h := congrFun heq ⟨u, huK⟩
    dsimp only [distVec] at h
    have c1 : G.dist u y₁ = G.dist y₁ u := G.dist_comm
    have c2 : G.dist u y₂ = G.dist y₂ u := G.dist_comm
    rw [c1, c2, h]
  · have h := congrFun heq ⟨u, huK⟩
    dsimp only [distVec] at h
    have c1 : G.dist u y₁ = G.dist y₁ u := G.dist_comm
    have c2 : G.dist u y₂ = G.dist y₂ u := G.dist_comm
    rw [c1, c2, h]

/-- Vector version of **Lemma `resolve_far`**: every valid trace `r` on a clique `K` resolves
`(distVec G K x₁, distVec G K x₂)` whenever `|d(x₁, K) - d(x₂, K)| ≥ 2`. -/
theorem resolvesVec_of_dist_gap {G : SimpleGraph V} (hG : G.Connected) {K : Finset V}
    (hK : G.IsClique (K : Set V)) (hKne : K.Nonempty) {r : K → Bool} (hr : IsValidTrace r)
    {x₁ x₂ : V}
    (hgap : distToSet G x₁ (K : Set V) + 2 ≤ distToSet G x₂ (K : Set V) ∨
      distToSet G x₂ (K : Set V) + 2 ≤ distToSet G x₁ (K : Set V)) :
    ResolvesVec r (distVec G K x₁) (distVec G K x₂) := by
  obtain ⟨u₀, hu₀⟩ := hr
  have hbound : ∀ x : V,
      distToSet G x (K : Set V) ≤ vecMin (fun u ↦ distVec G K x u + if r u then 1 else 0) ∧
      vecMin (fun u ↦ distVec G K x u + if r u then 1 else 0) ≤
        distToSet G x (K : Set V) + 1 := by
    intro x
    constructor
    · refine le_vecMin hKne fun u ↦ ?_
      have := distToSet_le (G := G) (x := x) (Finset.mem_coe.mpr u.2)
      dsimp only [distVec]; omega
    · have hle := vecMin_le hKne (fun u ↦ distVec G K x u + if r u then 1 else 0) u₀
      have hup := dist_le_distToSet_add_one hG hK (Finset.coe_nonempty.mpr hKne)
        (x := x) (Finset.mem_coe.mpr u₀.2)
      have hval : (distVec G K x u₀ + if r u₀ then 1 else 0) = G.dist x u₀.1 := by
        simp [hu₀, distVec]
      omega
  have hb₁ := hbound x₁
  have hb₂ := hbound x₂
  unfold ResolvesVec
  rcases hgap with h | h <;> omega

end VectorsAndTraces

/-! ### EMD instances, solutions, dimension, root (`correct`), and leaf (`calcul_leaf`) -/

section EMDCore

variable {V : Type*}

/-- Coerce a `Fin 4`-valued distance vector on `K` to `K → ℕ`. -/
@[expose, nolint defsWithUnderscore]
def toNat4 {K : Finset V} (p : K → Fin 4) : K → ℕ := fun u ↦ (p u).1

theorem toNat4_apply {K : Finset V} (p : K → Fin 4) (u : K) : toNat4 p u = (p u).1 := rfl

/-- Coerce a `Fin 5`-valued distance vector on `K` to `K → ℕ`. -/
@[expose, nolint defsWithUnderscore]
def toNat5 {K : Finset V} (q : K → Fin 5) : K → ℕ := fun u ↦ (q u).1

theorem toNat5_apply {K : Finset V} (q : K → Fin 5) (u : K) : toNat5 q u = (q u).1 := rfl

/-- Embed a `Fin 4`-valued distance vector into `Fin 5`. -/
@[expose, nolint defsWithUnderscore]
def fin4ToFin5 {K : Finset V} (p : K → Fin 4) : K → Fin 5 := fun u ↦ ⟨(p u).1, by omega⟩

theorem fin4ToFin5_val {K : Finset V} (p : K → Fin 4) (u : K) :
    (fin4ToFin5 p u).1 = (p u).1 := rfl

@[simp]
theorem toNat5_fin4ToFin5 {K : Finset V} (p : K → Fin 4) :
    toNat5 (fin4ToFin5 p) = toNat4 p := rfl

theorem toNat4_injective {K : Finset V} : Function.Injective (toNat4 (K := K)) := by
  intro p₁ p₂ h
  ext u
  exact congrFun h u

theorem toNat5_injective {K : Finset V} : Function.Injective (toNat5 (K := K)) := by
  intro q₁ q₂ h
  ext u
  exact congrFun h u

/-- Combinatorial data of an Extended Metric Dimension (EMD) instance at a bag `K`
(`arXiv:2303.10646`, Section 3.1, `main.tex:360-370`). -/
@[ext]
structure EMDData (K : Finset V) where
  /-- Prescribed subset of `K` included in the resolving set. -/
  sI : Finset V
  /-- Required internal trace vectors on `K`. -/
  dInt : Finset (K → Bool)
  /-- Available external trace vectors on `K`. -/
  dExt : Finset (K → Bool)
  /-- Pairs `(p, q)` of distance vectors (`p` inside at distance `≤ 2`, `q` outside at distance
  `≤ min p + 1 ≤ 3`) required to be resolved by the subtree solution. -/
  dPair : Finset ((K → Fin 4) × (K → Fin 5))
  deriving DecidableEq

attribute [nolint defsWithUnderscore] EMDData.sI EMDData.dInt EMDData.dExt EMDData.dPair
  instDecidableEqEMDData instDecidableEqEMDData.decEq

/-- Validity predicate for an EMD instance `I` at a node `t` of a nice clique tree
(`main.tex:360-370`, with the closed `D_pair` outer-distance bound `d(y, K) ≤ d(x, K) + 1 ≤ 3`
and valid-trace invariant on `D_int`, `D_ext`). -/
@[expose, nolint defsWithUnderscore]
def IsValidEMDInstance [DecidableEq V] (G : SimpleGraph V) (t : NiceCliqueTree V)
    (I : EMDData t.bag) : Prop :=
  I.sI ⊆ t.bag ∧
  (∀ r ∈ I.dInt, IsValidTrace r) ∧
  (∀ r ∈ I.dExt, IsValidTrace r) ∧
  (I.dExt.Nonempty ∨ I.sI.Nonempty) ∧
  (∀ pq ∈ I.dPair,
    (∃ x ∈ t.subtreeVerts, distToSet G x (t.bag : Set V) ≤ 2 ∧
      distVec G t.bag x = toNat4 pq.1) ∧
    (∃ y ∉ t.subtreeVerts, distToSet G y (t.bag : Set V) ≤ vecMin (toNat4 pq.1) + 1 ∧
      distVec G t.bag y = toNat5 pq.2))

/-- Solution predicate for an EMD instance `I` (`def_instance`, `main.tex:373-382`):
`(S1)` resolves all pairs in `t.subtreeVerts` via `S` or `I.dExt`,
`(S2)` realizes all traces in `I.dInt`,
`(S3)` resolves all vertex pairs realizing `(p, q) ∈ I.dPair`, and
`(S4)` satisfies `S ∩ t.bag = I.sI`. -/
@[expose, nolint defsWithUnderscore]
def IsEMDSolution [DecidableEq V] (G : SimpleGraph V) (t : NiceCliqueTree V)
    (I : EMDData t.bag) (S : Finset V) : Prop :=
  S ⊆ t.subtreeVerts ∧
  (∀ x ∈ t.subtreeVerts, ∀ y ∈ t.subtreeVerts, x ≠ y →
    SetResolves G (S : Set V) x y ∨
      SetResolvesVec I.dExt (distVec G t.bag x) (distVec G t.bag y)) ∧
  (∀ r ∈ I.dInt, ∃ s ∈ S, traceVec G t.bag s = r) ∧
  (∀ pq ∈ I.dPair, ∀ x ∈ t.subtreeVerts, distVec G t.bag x = toNat4 pq.1 →
    ∀ y ∉ t.subtreeVerts, distVec G t.bag y = toNat5 pq.2 → SetResolves G (S : Set V) x y) ∧
  S ∩ t.bag = I.sI

/-- Extended metric dimension `dim(I)` in `ℕ∞` (`def_dim`, `main.tex:385-387`): the minimum
cardinality of a solution `S` of `I`, or `⊤` if no solution exists. -/
@[expose, nolint defsWithUnderscore]
noncomputable def emdDim [DecidableEq V] (G : SimpleGraph V) (t : NiceCliqueTree V)
    (I : EMDData t.bag) : ℕ∞ :=
  ⨅ (S : Finset V) (_ : IsEMDSolution G t I S), (S.card : ℕ∞)

theorem emdDim_le_of_isEMDSolution [DecidableEq V] {G : SimpleGraph V} {t : NiceCliqueTree V}
    {I : EMDData t.bag} {S : Finset V} (hS : IsEMDSolution G t I S) :
    emdDim G t I ≤ (S.card : ℕ∞) :=
  iInf₂_le S hS

theorem emdDim_eq_top_iff [DecidableEq V] {G : SimpleGraph V} {t : NiceCliqueTree V}
    {I : EMDData t.bag} :
    emdDim G t I = ⊤ ↔ ∀ S : Finset V, ¬ IsEMDSolution G t I S := by
  simp only [emdDim, iInf_eq_top]
  constructor
  · intro h S hS
    exact ENat.natCast_ne_top S.card (h S hS)
  · intro h S hS
    exact (h S hS).elim

theorem exists_isEMDSolution_card_eq_emdDim [DecidableEq V] {G : SimpleGraph V}
    {t : NiceCliqueTree V} {I : EMDData t.bag} (hfin : emdDim G t I ≠ ⊤) :
    ∃ S : Finset V, IsEMDSolution G t I S ∧ (S.card : ℕ∞) = emdDim G t I := by
  classical
  have hex : ∃ S : Finset V, IsEMDSolution G t I S := by
    by_contra hall
    push Not at hall
    exact hfin (emdDim_eq_top_iff.mpr hall)
  let sols : Finset (Finset V) := t.subtreeVerts.powerset.filter fun S ↦ IsEMDSolution G t I S
  have hne : sols.Nonempty := by
    obtain ⟨S, hS⟩ := hex
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS.1, hS⟩⟩
  obtain ⟨S₀, hS₀_mem, hS₀_min⟩ := sols.exists_min_image Finset.card hne
  have hS₀ : IsEMDSolution G t I S₀ := (Finset.mem_filter.mp hS₀_mem).2
  refine ⟨S₀, hS₀, le_antisymm ?_ (emdDim_le_of_isEMDSolution hS₀)⟩
  refine le_iInf₂ fun S hS ↦ ?_
  have hmem : S ∈ sols := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS.1, hS⟩
  exact Nat.cast_le.mpr (hS₀_min S hmem)

/-- The canonical root EMD instance `I₀ = ({r}, ∅, ∅, ∅)` for a nice clique tree rooted at `{r}`
(`Lemma correct`, `main.tex:393-395`). -/
@[expose, nolint defsWithUnderscore]
def rootEMDInstance [DecidableEq V] {T : NiceCliqueTree V} {r : V} : EMDData T.bag :=
  ⟨{r}, ∅, ∅, ∅⟩

/-- Minimum cardinality of a metric generator (resolving set) of `G` containing vertex `r`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def minResolvingContaining (G : SimpleGraph V) (r : V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ r ∈ S ∧ G.IsMetricGenerator (S : Set V)}

theorem minResolvingContaining_eq_sInf (G : SimpleGraph V) (r : V) :
    minResolvingContaining G r =
      sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ r ∈ S ∧ G.IsMetricGenerator (S : Set V)} := rfl

/-- **Lemma `correct` (`arXiv:2303.10646`, `main.tex:393-395`)**: for any finite connected graph `G`
and nice clique tree `T` rooted at `{r}`, the root instance `I₀ = ({r}, ∅, ∅, ∅)` is valid and its
extended metric dimension equals `minResolvingContaining G r`. -/
theorem emdDim_root_eq_minResolvingContaining [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {T : NiceCliqueTree V} {r : V} (hT : T.IsNiceCliqueTreeRootedAt G r) :
    IsValidEMDInstance G T (rootEMDInstance (T := T) (r := r)) ∧
      emdDim G T (rootEMDInstance (T := T) (r := r)) = (minResolvingContaining G r : ℕ∞) := by
  have hval : IsValidEMDInstance G T (rootEMDInstance (T := T) (r := r)) := by
    refine ⟨by simp [rootEMDInstance, hT.2], by simp [rootEMDInstance], by simp [rootEMDInstance],
      Or.inr (by simp [rootEMDInstance]), by simp [rootEMDInstance]⟩
  have hsol_iff : ∀ S : Finset V,
      IsEMDSolution G T (rootEMDInstance (T := T) (r := r)) S ↔
        r ∈ S ∧ G.IsMetricGenerator (S : Set V) := by
    intro S
    rw [hG.isMetricGenerator_iff_dist]
    simp only [IsEMDSolution, rootEMDInstance, hT.1.2.1, hT.2, Finset.subset_univ, true_and,
      Finset.notMem_empty, false_imp_iff, implies_true, SetResolvesVec,
      Finset.mem_univ, forall_true_left]
    constructor
    · rintro ⟨hres, hinter⟩
      refine ⟨?_, fun x y hne ↦ (hres x y hne).elim id (fun ⟨_, h, _⟩ ↦ h.elim)⟩
      have : r ∈ S ∩ {r} := by rw [hinter]; exact Finset.mem_singleton_self r
      exact (Finset.mem_inter.mp this).1
    · rintro ⟨hr, hgen⟩
      refine ⟨fun x y hne ↦ Or.inl (hgen hne), ?_⟩
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hr, h⟩⟩
  have hne_set :
      {k : ℕ | ∃ S : Finset V, S.card = k ∧ r ∈ S ∧ G.IsMetricGenerator (S : Set V)}.Nonempty :=
    ⟨(Finset.univ : Finset V).card, Finset.univ, rfl, Finset.mem_univ r,
      by simpa using G.isMetricGenerator_univ⟩
  obtain ⟨S_min, hS_card, hr_min, hgen_min⟩ := Nat.sInf_mem hne_set
  refine ⟨hval, le_antisymm ?_ ?_⟩
  · have hsol := (hsol_iff S_min).mpr ⟨hr_min, hgen_min⟩
    have hle := emdDim_le_of_isEMDSolution hsol
    rwa [hS_card] at hle
  · refine le_iInf₂ fun S hS ↦ ?_
    obtain ⟨hrS, hgenS⟩ := (hsol_iff S).mp hS
    exact Nat.cast_le.mpr (Nat.sInf_le ⟨S, rfl, hrS, hgenS⟩)

/-- **Lemma `calcul_leaf` (`arXiv:2303.10646`, `main.tex:407-418`)**: exact closed-form extended
metric dimension of any valid EMD instance at a leaf node `NiceCliqueTree.leaf v`. -/
theorem emdDim_leaf [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected) {v : V}
    {I : EMDData (NiceCliqueTree.leaf v).bag} (hI : IsValidEMDInstance G (.leaf v) I) :
    emdDim G (.leaf v) I =
      if I.sI = ∅ ∧ I.dInt = ∅ ∧ I.dPair = ∅ then (0 : ℕ∞)
      else if I.sI = {v} ∧ I.dInt ⊆ {fun _ ↦ false} then (1 : ℕ∞)
      else ⊤ := by
  have hsub_SI : I.sI = ∅ ∨ I.sI = {v} := by
    have h : I.sI ⊆ {v} := hI.1
    exact Finset.subset_singleton_iff.mp h
  have hsol_eq : ∀ S : Finset V, IsEMDSolution G (.leaf v) I S → S = I.sI := by
    intro S hS
    have h1 : S ⊆ {v} := hS.1
    have h2 : S ∩ {v} = I.sI := hS.2.2.2.2
    rw [Finset.inter_eq_left.mpr h1] at h2
    exact h2
  split_ifs with h0 h1
  · obtain ⟨hSI, hDint, hDpair⟩ := h0
    have hsol0 : IsEMDSolution G (.leaf v) I ∅ := by
      refine ⟨Finset.empty_subset _, ?_, ?_, ?_, by simp [hSI]⟩
      · intro x hx y hy hne
        rw [NiceCliqueTree.subtreeVerts_leaf, Finset.mem_singleton] at hx hy
        exact (hne (hx.trans hy.symm)).elim
      · intro r hr; rw [hDint] at hr; exact (Finset.notMem_empty r hr).elim
      · intro pq hpq; rw [hDpair] at hpq; exact (Finset.notMem_empty pq hpq).elim
    exact le_antisymm (by simpa using emdDim_le_of_isEMDSolution hsol0) bot_le
  · obtain ⟨hSI, hDint⟩ := h1
    have hsol1 : IsEMDSolution G (.leaf v) I {v} := by
      refine ⟨Finset.Subset.rfl, ?_, ?_, ?_, by simp [hSI]⟩
      · intro x hx y hy hne
        rw [NiceCliqueTree.subtreeVerts_leaf, Finset.mem_singleton] at hx hy
        exact (hne (hx.trans hy.symm)).elim
      · intro r hr
        have hr_eq : r = fun _ ↦ false := Finset.mem_singleton.mp (hDint hr)
        refine ⟨v, Finset.mem_singleton_self v, ?_⟩
        ext ⟨u, hu⟩
        rw [hr_eq, traceVec_eq_false_iff]
        have huv : u = v := Finset.mem_singleton.mp hu
        subst huv
        have h0' : distToSet G u (({u} : Finset V) : Set V) = 0 :=
          (distToSet_eq_zero_iff hG (by simp)).mpr (by simp)
        rw [G.dist_self, NiceCliqueTree.bag_leaf, h0']
      · intro pq _ x hx _ y hy _
        have hxv : x = v := Finset.mem_singleton.mp hx
        have hyv : y ≠ v := fun h ↦ hy (Finset.mem_singleton.mpr h)
        refine ⟨v, Finset.mem_coe.mpr (Finset.mem_singleton_self v), ?_⟩
        rw [resolves_iff, hxv, G.dist_self]
        intro h0'
        exact hyv ((hG.dist_eq_zero_iff).mp h0'.symm).symm
    apply le_antisymm (by simpa using emdDim_le_of_isEMDSolution hsol1)
    refine le_iInf₂ fun S hS ↦ ?_
    rw [hsol_eq S hS, hSI]; simp
  · rw [emdDim_eq_top_iff]
    intro S hS
    have hSeq := hsol_eq S hS
    subst hSeq
    rcases hsub_SI with hSI | hSI
    · rw [hSI] at hS
      have hDint : I.dInt = ∅ := by
        ext r
        simp only [Finset.notMem_empty, iff_false]
        intro hr
        obtain ⟨s, hs, -⟩ := hS.2.2.1 r hr
        exact Finset.notMem_empty s hs
      have hDpair : I.dPair = ∅ := by
        ext pq
        simp only [Finset.notMem_empty, iff_false]
        intro hpq
        obtain ⟨⟨x, hx, -, hxp⟩, ⟨y, hy, -, hyq⟩⟩ := hI.2.2.2.2 pq hpq
        obtain ⟨s, hs, -⟩ := hS.2.2.2.1 pq hpq x hx hxp y hy hyq
        exact Finset.notMem_empty s (Finset.mem_coe.mp hs)
      exact h0 ⟨hSI, hDint, hDpair⟩
    · have hDint : I.dInt ⊆ {fun _ ↦ false} := by
        intro r hr
        rw [Finset.mem_singleton]
        obtain ⟨u, hu⟩ := hI.2.1 r hr
        ext ⟨w, hw⟩
        have hwv : w = v := Finset.mem_singleton.mp hw
        have huv : u.1 = v := Finset.mem_singleton.mp u.2
        have heq : (⟨w, hw⟩ : (NiceCliqueTree.leaf v).bag) = u := Subtype.ext (hwv.trans huv.symm)
        rw [heq, hu]
      exact h1 ⟨hSI, hDint⟩

end EMDCore

/-! ### Exact computable distance-vector sets (`insideDist3`, `outsideDist3`) -/

section ExactDistSets

variable {V : Type*} [DecidableEq V]

/-- Helper to coerce `ℕ` into `Fin 5` by clamping at `4` (exact on values `≤ 4`). -/
@[expose, nolint defsWithUnderscore]
def toFin5 (n : ℕ) : Fin 5 := ⟨min n 4, by omega⟩

theorem toFin5_val_of_le_four {n : ℕ} (hn : n ≤ 4) : (toFin5 n).1 = n := by
  simp [toFin5, hn]

/-- Bottom-up exact set of `Fin 5`-valued distance vectors on `t.bag` of all vertices
`x ∈ t.subtreeVerts` at distance `≤ 3` from `t.bag`. Computed purely from `t` without querying
graph distances. -/
@[expose, nolint defsWithUnderscore]
def insideDist3 : (t : NiceCliqueTree V) → Finset (t.bag → Fin 5)
  | .leaf _ => {fun _ ↦ ⟨0, by omega⟩}
  | .introduce v c =>
      insert (extendVec (fun _ ↦ (⟨1, by omega⟩ : Fin 5)) v ⟨0, by omega⟩)
        ((insideDist3 c).image fun p ↦ extendVec p v (toFin5 (vecMin (toNat5 p) + 1)))
  | .forget v c =>
      ((insideDist3 c).filter fun p ↦
        vecMin (restrictVec (Finset.erase_subset v c.bag) (toNat5 p)) ≤ 3).image
        (restrictVec (Finset.erase_subset v c.bag))
  | .join l r =>
      insideDist3 l ∪
        if h : l.bag = r.bag then (insideDist3 r).image (castVec h.symm) else ∅

/-- Exact characterization of `insideDist3`: for every subtree `t` satisfying `SubtreeSpec G t`
of a connected graph `G`, `p ∈ insideDist3 t` iff `p` is the distance vector to `t.bag` of some
vertex `x ∈ t.subtreeVerts` with `distToSet G x t.bag ≤ 3`. -/
theorem mem_insideDist3_iff {G : SimpleGraph V} (hG : G.Connected) {t : NiceCliqueTree V}
    (hSpec : SubtreeSpec G t) (p : t.bag → Fin 5) :
    p ∈ insideDist3 t ↔
      ∃ x ∈ t.subtreeVerts, distToSet G x (t.bag : Set V) ≤ 3 ∧ distVec G t.bag x = toNat5 p := by
  induction t with
  | leaf v =>
    dsimp only [insideDist3]
    rw [Finset.mem_singleton]
    simp only [NiceCliqueTree.subtreeVerts_leaf, NiceCliqueTree.bag_leaf, Finset.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨v, rfl, ?_, ?_⟩
      · have : distToSet G v (({v} : Finset V) : Set V) = 0 :=
          (distToSet_eq_zero_iff hG (by simp)).mpr (by simp)
        omega
      · ext ⟨u, hu⟩
        have huv : u = v := Finset.mem_singleton.mp hu
        subst huv; simp [distVec, toNat5]
    · rintro ⟨x, rfl, -, hpx⟩
      ext ⟨u, hu⟩
      have huv : u = x := Finset.mem_singleton.mp hu
      subst huv
      have h := congrFun hpx ⟨u, hu⟩
      simp only [distVec, G.dist_self, toNat5] at h
      exact h.symm
  | introduce v c ih =>
    simp only [NiceCliqueTree.bag_introduce] at p ⊢
    have hSpec_c := hSpec.introduce_child
    have hc_ne : c.bag.Nonempty := hSpec_c.1.bag_nonempty
    have hv_not : v ∉ c.subtreeVerts := hSpec.1.1
    have hv_not_bag : v ∉ c.bag := fun h ↦ hv_not (c.bag_subset_subtreeVerts h)
    have hv_adj : ∀ u ∈ c.bag, G.Adj v u := hSpec.1.2.1
    have hx_dist_v : ∀ x ∈ c.subtreeVerts, G.dist x v = distToSet G x (c.bag : Set V) + 1 := by
      intro x hx
      have hsep : Separates G (c.bag : Set V) x v := hSpec_c.separates_of_mem_notMem hx hv_not
      obtain ⟨u, huK, hsum⟩ := exists_mem_dist_add_dist_eq hG hsep
      have huv : G.dist u v = 1 :=
        G.dist_eq_one_iff_adj.mpr (hv_adj u (Finset.mem_coe.mp huK)).symm
      have hlo : distToSet G x (c.bag : Set V) + 1 ≤ G.dist x v := by
        have := distToSet_le (G := G) (x := x) huK; omega
      obtain ⟨w, hwK, hweq⟩ := exists_mem_dist_eq_distToSet (G := G) (x := x)
        (Finset.coe_nonempty.mpr hc_ne)
      have hwv : G.dist w v = 1 :=
        G.dist_eq_one_iff_adj.mpr (hv_adj w (Finset.mem_coe.mp hwK)).symm
      have htri : G.dist x v ≤ G.dist x w + G.dist w v := hG.dist_triangle
      omega
    have hx_distSet : ∀ x ∈ c.subtreeVerts,
        distToSet G x ((insert v c.bag : Finset V) : Set V) = distToSet G x (c.bag : Set V) := by
      intro x hx
      apply le_antisymm
      · obtain ⟨w, hwK, hweq⟩ := exists_mem_dist_eq_distToSet (G := G) (x := x)
          (Finset.coe_nonempty.mpr hc_ne)
        rw [← hweq]
        exact distToSet_le (G := G) (x := x)
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (b := v) (Finset.mem_coe.mp hwK)))
      · refine le_distToSet (by simp) ?_
        intro u hu
        rw [Finset.mem_coe, Finset.mem_insert] at hu
        rcases hu with rfl | huK
        · rw [hx_dist_v x hx]; omega
        · exact distToSet_le (Finset.mem_coe.mpr huK)
    change p ∈ insert (extendVec (fun _ ↦ (⟨1, by omega⟩ : Fin 5)) v ⟨0, by omega⟩)
      ((insideDist3 c).image fun p ↦ extendVec p v (toFin5 (vecMin (toNat5 p) + 1))) ↔ _
    rw [Finset.mem_insert, Finset.mem_image]
    simp only [NiceCliqueTree.subtreeVerts_introduce, Finset.mem_insert]
    constructor
    · rintro (rfl | ⟨p', hp', rfl⟩)
      · refine ⟨v, Or.inl rfl, ?_, ?_⟩
        · have : distToSet G v ((insert v c.bag : Finset V) : Set V) = 0 :=
            (distToSet_eq_zero_iff hG (by simp)).mpr (by simp)
          omega
        · ext ⟨u, hu⟩
          by_cases huK : u ∈ c.bag
          · have hadj : G.Adj v u := hv_adj u huK
            have : (⟨u, hu⟩ : ↥(insert v c.bag)) = ⟨u, Finset.mem_insert_of_mem huK⟩ := rfl
            rw [this]
            simp [distVec, toNat5, extendVec, huK, G.dist_eq_one_iff_adj.mpr hadj]
          · have huv : u = v := (Finset.mem_insert.mp hu).resolve_right huK
            subst huv
            simp [distVec, toNat5, extendVec, hv_not_bag]
      · obtain ⟨x, hxc, hdx3, hpx⟩ := (ih hSpec_c p').mp hp'
        refine ⟨x, Or.inr hxc, by rwa [hx_distSet x hxc], ?_⟩
        have hmin : vecMin (toNat5 p') = distToSet G x (c.bag : Set V) := by
          rw [← hpx, vecMin_distVec hc_ne]
        ext ⟨u, hu⟩
        by_cases huK : u ∈ c.bag
        · have h := congrFun hpx ⟨u, huK⟩
          simp only [distVec, toNat5, extendVec, huK, ↓reduceDIte] at h ⊢
          exact h
        · have huv : u = v := (Finset.mem_insert.mp hu).resolve_right huK
          subst huv
          simp only [distVec, toNat5, extendVec, hv_not_bag, ↓reduceDIte]
          rw [hx_dist_v x hxc, hmin, toFin5_val_of_le_four (by omega)]
    · rintro ⟨x, hx, hdx3, hpx⟩
      rcases hx with rfl | hxc
      · left
        ext ⟨u, hu⟩
        have h := congrFun hpx ⟨u, hu⟩
        dsimp only [distVec, toNat5] at h
        by_cases huK : u ∈ c.bag
        · have hadj : G.Adj x u := hv_adj u huK
          simp only [extendVec, huK, ↓reduceDIte]
          rw [G.dist_eq_one_iff_adj.mpr hadj] at h
          exact h.symm
        · have huv : u = x := (Finset.mem_insert.mp hu).resolve_right huK
          subst huv
          simp only [extendVec, hv_not_bag, ↓reduceDIte]
          rw [G.dist_self] at h
          exact h.symm
      · right
        have hdx3_c : distToSet G x (c.bag : Set V) ≤ 3 := by rwa [hx_distSet x hxc] at hdx3
        let p' : c.bag → Fin 5 := restrictVec (Finset.subset_insert v c.bag) p
        have hpx' : distVec G c.bag x = toNat5 p' := by
          ext ⟨u, hu⟩
          exact congrFun hpx ⟨u, Finset.mem_insert_of_mem hu⟩
        have hp'_mem : p' ∈ insideDist3 c := (ih hSpec_c p').mpr ⟨x, hxc, hdx3_c, hpx'⟩
        refine ⟨p', hp'_mem, ?_⟩
        have hmin : vecMin (toNat5 p') = distToSet G x (c.bag : Set V) := by
          rw [← hpx', vecMin_distVec hc_ne]
        ext ⟨u, hu⟩
        by_cases huK : u ∈ c.bag
        · simp [extendVec, huK, p', restrictVec]
        · have huv : u = v := (Finset.mem_insert.mp hu).resolve_right huK
          subst huv
          have h := congrFun hpx ⟨u, hu⟩
          dsimp only [distVec, toNat5] at h
          rw [hx_dist_v x hxc] at h
          simp only [extendVec, hv_not_bag, ↓reduceDIte]
          rw [hmin, toFin5_val_of_le_four (by omega)]
          exact h
  | forget v c ih =>
    have hSpec_c := hSpec.forget_child
    have hf_ne : (c.bag.erase v).Nonempty := hSpec.1.bag_nonempty
    have hc_ne : c.bag.Nonempty := hSpec_c.1.bag_nonempty
    have hKcl : G.IsClique (c.bag : Set V) := hSpec_c.1.bag_isClique
    dsimp only [insideDist3]
    rw [Finset.mem_image]
    simp only [Finset.mem_filter, NiceCliqueTree.subtreeVerts_forget, NiceCliqueTree.bag_forget]
    constructor
    · rintro ⟨p', ⟨hp'_mem, hp'_le⟩, rfl⟩
      obtain ⟨x, hxc, -, hpx⟩ := (ih hSpec_c p').mp hp'_mem
      have hres : distVec G (c.bag.erase v) x =
          toNat5 (restrictVec (Finset.erase_subset v c.bag) p') := by
        ext ⟨u, hu⟩; exact congrFun hpx ⟨u, Finset.erase_subset v c.bag hu⟩
      have hmin_eq : vecMin (restrictVec (Finset.erase_subset v c.bag) (toNat5 p')) =
          distToSet G x ((c.bag.erase v : Finset V) : Set V) := by
        rw [← vecMin_distVec hf_ne x, hres]
        rfl
      exact ⟨x, hxc, hmin_eq ▸ hp'_le, hres⟩
    · rintro ⟨x, hxc, hdx3, hpx⟩
      have hdx3_c : distToSet G x (c.bag : Set V) ≤ 3 := by
        obtain ⟨u, hu, heq⟩ := exists_mem_dist_eq_distToSet (G := G) (x := x)
          (Finset.coe_nonempty.mpr hf_ne)
        have hle := distToSet_le (G := G) (x := x)
          (Finset.mem_coe.mpr (Finset.erase_subset v c.bag (Finset.mem_coe.mp hu)))
        omega
      let p' : c.bag → Fin 5 := fun u ↦ toFin5 (G.dist x u.1)
      have hpx' : distVec G c.bag x = toNat5 p' := by
        ext ⟨u, hu⟩
        have hup := dist_le_distToSet_add_one hG hKcl (Finset.coe_nonempty.mpr hc_ne)
          (x := x) (Finset.mem_coe.mpr hu)
        simp only [distVec, toNat5, p']
        exact (toFin5_val_of_le_four (by omega)).symm
      have hp'_mem : p' ∈ insideDist3 c := (ih hSpec_c p').mpr ⟨x, hxc, hdx3_c, hpx'⟩
      have hres : restrictVec (Finset.erase_subset v c.bag) p' = p := by
        ext ⟨u, hu⟩
        have h1 := congrFun hpx' ⟨u, Finset.erase_subset v c.bag hu⟩
        have h2 := congrFun hpx ⟨u, hu⟩
        dsimp only [distVec, toNat5, restrictVec] at h1 h2 ⊢
        omega
      refine ⟨p', ⟨hp'_mem, ?_⟩, hres⟩
      have hmin_eq : vecMin (restrictVec (Finset.erase_subset v c.bag) (toNat5 p')) =
          distToSet G x ((c.bag.erase v : Finset V) : Set V) := by
        rw [← vecMin_distVec hf_ne x, hpx]
        congr 1; ext ⟨u, hu⟩
        have h := congrFun hres ⟨u, hu⟩
        exact congrArg Fin.val h
      rwa [hmin_eq]
  | join l r ihl ihr =>
    simp only [NiceCliqueTree.bag_join] at p ⊢
    have hbag : l.bag = r.bag := hSpec.1.1
    have hSpec_l := hSpec.join_left
    have hSpec_r := hSpec.join_right
    change p ∈ insideDist3 l ∪
      (if h : l.bag = r.bag then (insideDist3 r).image (castVec h.symm) else ∅) ↔ _
    rw [dite_eq_left hbag, Finset.mem_union, Finset.mem_image]
    simp only [NiceCliqueTree.subtreeVerts_join, Finset.mem_union]
    constructor
    · rintro (hl | ⟨p', hr, rfl⟩)
      · obtain ⟨x, hxl, hdx3, hpx⟩ := (ihl hSpec_l p).mp hl
        exact ⟨x, Or.inl hxl, hdx3, hpx⟩
      · obtain ⟨x, hxr, hdx3, hpx⟩ := (ihr hSpec_r p').mp hr
        refine ⟨x, Or.inr hxr, by rwa [hbag], ?_⟩
        ext ⟨u, hu⟩
        exact congrFun hpx ⟨u, hbag ▸ hu⟩
    · rintro ⟨x, hx, hdx3, hpx⟩
      rcases hx with hxl | hxr
      · exact Or.inl ((ihl hSpec_l p).mpr ⟨x, hxl, hdx3, hpx⟩)
      · right
        let p' : r.bag → Fin 5 := castVec hbag p
        have hpx' : distVec G r.bag x = toNat5 p' := by
          ext ⟨u, hu⟩; exact congrFun hpx ⟨u, hbag.symm ▸ hu⟩
        refine ⟨p', (ihr hSpec_r p').mpr ⟨x, hxr, by rwa [← hbag], hpx'⟩, ?_⟩
        ext ⟨u, hu⟩; rfl

/-- Exact top-down transition of the `outsideDist3` distance-vector set across each constructor of
`NiceCliqueTree`. -/
@[expose, nolint defsWithUnderscore]
def outsideDist3IntroChild (v : V) (c : NiceCliqueTree V)
    (out : Finset (↥(insert v c.bag) → Fin 5)) : Finset (c.bag → Fin 5) :=
  insert (fun _ ↦ ⟨1, by omega⟩)
    ((out.filter fun q ↦
      vecMin (restrictVec (Finset.subset_insert v c.bag) (toNat5 q)) ≤ 3).image
      (restrictVec (Finset.subset_insert v c.bag)))

/-- Top-down transition of `outsideDist3` across a forget node `NiceCliqueTree.forget v c`. -/
@[expose, nolint defsWithUnderscore]
def outsideDist3ForgetChild (v : V) (c : NiceCliqueTree V)
    (out : Finset (↥(c.bag.erase v) → Fin 5)) : Finset (c.bag → Fin 5) :=
  out.image fun q ↦ extendErase v q (toFin5 (vecMin (toNat5 q) + 1))

/-- Top-down transition of `outsideDist3` to the left child `l` of `NiceCliqueTree.join l r`. -/
@[expose, nolint defsWithUnderscore]
def outsideDist3JoinLeft (l r : NiceCliqueTree V)
    (out : Finset (l.bag → Fin 5)) : Finset (l.bag → Fin 5) :=
  out ∪
    if h : l.bag = r.bag then
      ((insideDist3 r).filter fun q ↦ 1 ≤ vecMin (toNat5 q)).image (castVec h.symm)
    else ∅

theorem outsideDist3JoinLeft_eq_of_bag_eq {l r : NiceCliqueTree V} (h : l.bag = r.bag)
    (out : Finset (l.bag → Fin 5)) :
    outsideDist3JoinLeft l r out =
      out ∪ ((insideDist3 r).filter fun q ↦ 1 ≤ vecMin (toNat5 q)).image (castVec h.symm) := by
  simp [outsideDist3JoinLeft, h]

/-- Top-down transition of `outsideDist3` to the right child `r` of `NiceCliqueTree.join l r`. -/
@[expose, nolint defsWithUnderscore]
def outsideDist3JoinRight (l r : NiceCliqueTree V)
    (out : Finset (l.bag → Fin 5)) : Finset (r.bag → Fin 5) :=
  if h : l.bag = r.bag then
    (out.image (castVec h)) ∪
      ((insideDist3 l).filter fun q ↦ 1 ≤ vecMin (toNat5 q)).image (castVec h)
  else ∅

theorem outsideDist3JoinRight_eq_of_bag_eq {l r : NiceCliqueTree V} (h : l.bag = r.bag)
    (out : Finset (l.bag → Fin 5)) :
    outsideDist3JoinRight l r out =
      (out.image (castVec h)) ∪
        ((insideDist3 l).filter fun q ↦ 1 ≤ vecMin (toNat5 q)).image (castVec h) := by
  simp [outsideDist3JoinRight, h]

/-- Invariant predicate for the top-down `outsideDist3` set at a subtree `t`. -/
@[expose, nolint defsWithUnderscore]
def IsOutsideDist3 (G : SimpleGraph V) (t : NiceCliqueTree V)
    (out : Finset (t.bag → Fin 5)) : Prop :=
  ∀ q : t.bag → Fin 5, q ∈ out ↔
    ∃ y ∉ t.subtreeVerts, distToSet G y (t.bag : Set V) ≤ 3 ∧ distVec G t.bag y = toNat5 q

theorem isOutsideDist3_root [Fintype V] {G : SimpleGraph V} {T : NiceCliqueTree V}
    (hT : T.IsNiceCliqueTreeOf G) : IsOutsideDist3 G T ∅ := by
  intro q
  simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
  intro y hy
  exact (hy (hT.2.1 ▸ Finset.mem_univ y)).elim

theorem isOutsideDist3_intro_child {G : SimpleGraph V} (hG : G.Connected) {v : V}
    {c : NiceCliqueTree V} (hSpec : SubtreeSpec G (.introduce v c))
    {out : Finset (↥(insert v c.bag) → Fin 5)}
    (hout : IsOutsideDist3 G (.introduce v c) out) :
    IsOutsideDist3 G c (outsideDist3IntroChild v c out) := by
  have hc_ne : c.bag.Nonempty := hSpec.introduce_child.1.bag_nonempty
  have hv_not : v ∉ c.subtreeVerts := hSpec.1.1
  have hv_adj : ∀ u ∈ c.bag, G.Adj v u := hSpec.1.2.1
  have hKcl : G.IsClique ((insert v c.bag : Finset V) : Set V) := hSpec.1.bag_isClique
  intro q
  dsimp only [outsideDist3IntroChild]
  rw [Finset.mem_insert, Finset.mem_image]
  simp only [Finset.mem_filter]
  constructor
  · rintro (rfl | ⟨q', ⟨hq'_mem, hq'_le⟩, rfl⟩)
    · refine ⟨v, hv_not, ?_, ?_⟩
      · obtain ⟨u, hu⟩ := hc_ne
        have h1 := distToSet_le (G := G) (x := v) (Finset.mem_coe.mpr hu)
        rw [G.dist_eq_one_iff_adj.mpr (hv_adj u hu)] at h1
        omega
      · ext ⟨u, hu⟩
        simp [distVec, toNat5, G.dist_eq_one_iff_adj.mpr (hv_adj u hu)]
    · obtain ⟨y, hy_not, -, hyq⟩ := (hout q').mp hq'_mem
      have hy_not_c : y ∉ c.subtreeVerts := fun h ↦ hy_not (Finset.mem_insert_of_mem h)
      have hres : distVec G c.bag y = toNat5 (restrictVec (Finset.subset_insert v c.bag) q') := by
        ext ⟨u, hu⟩; exact congrFun hyq ⟨u, Finset.mem_insert_of_mem hu⟩
      have hmin : vecMin (restrictVec (Finset.subset_insert v c.bag) (toNat5 q')) =
          distToSet G y (c.bag : Set V) := by
        rw [← vecMin_distVec hc_ne y, hres]; rfl
      exact ⟨y, hy_not_c, hmin ▸ hq'_le, hres⟩
  · rintro ⟨y, hy_not_c, hdy3, hyq⟩
    by_cases hyv : y = v
    · left
      subst hyv
      ext ⟨u, hu⟩
      have h := congrFun hyq ⟨u, hu⟩
      simp only [distVec, toNat5, G.dist_eq_one_iff_adj.mpr (hv_adj u hu)] at h
      exact h.symm
    · right
      have hy_not : y ∉ (NiceCliqueTree.introduce v c).subtreeVerts := by
        rw [NiceCliqueTree.subtreeVerts_introduce, Finset.mem_insert]
        exact not_or.mpr ⟨hyv, hy_not_c⟩
      have hdy3_p : distToSet G y ((insert v c.bag : Finset V) : Set V) ≤ 3 := by
        obtain ⟨u, hu, heq⟩ := exists_mem_dist_eq_distToSet (G := G) (x := y)
          (Finset.coe_nonempty.mpr hc_ne)
        have hle := distToSet_le (G := G) (x := y)
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (b := v) (Finset.mem_coe.mp hu)))
        omega
      let q' : ↥(insert v c.bag) → Fin 5 := fun u ↦ toFin5 (G.dist y u.1)
      have hyq' : distVec G (insert v c.bag) y = toNat5 q' := by
        ext ⟨u, hu⟩
        have hup := dist_le_distToSet_add_one hG hKcl (by simp)
          (x := y) (Finset.mem_coe.mpr hu)
        simp only [distVec, toNat5, q']
        exact (toFin5_val_of_le_four (by omega)).symm
      have hq'_mem : q' ∈ out := (hout q').mpr ⟨y, hy_not, hdy3_p, hyq'⟩
      have hres : restrictVec (Finset.subset_insert v c.bag) q' = q := by
        ext ⟨u, hu⟩
        have h1 := congrFun hyq' ⟨u, Finset.mem_insert_of_mem hu⟩
        have h2 := congrFun hyq ⟨u, hu⟩
        dsimp only [distVec, toNat5, restrictVec] at h1 h2 ⊢
        omega
      refine ⟨q', ⟨hq'_mem, ?_⟩, hres⟩
      have hmin : vecMin (restrictVec (Finset.subset_insert v c.bag) (toNat5 q')) =
          distToSet G y (c.bag : Set V) := by
        rw [← vecMin_distVec hc_ne y, hyq]
        congr 1; ext ⟨u, hu⟩; exact congrArg Fin.val (congrFun hres ⟨u, hu⟩)
      rwa [hmin]

theorem isOutsideDist3_forget_child {G : SimpleGraph V} (hG : G.Connected) {v : V}
    {c : NiceCliqueTree V} (hSpec : SubtreeSpec G (.forget v c))
    {out : Finset (↥(c.bag.erase v) → Fin 5)}
    (hout : IsOutsideDist3 G (.forget v c) out) :
    IsOutsideDist3 G c (outsideDist3ForgetChild v c out) := by
  have hf_ne : (c.bag.erase v).Nonempty := hSpec.1.bag_nonempty
  have hc_ne : c.bag.Nonempty := hSpec.forget_child.1.bag_nonempty
  have hv_bag : v ∈ c.bag := hSpec.1.1
  have hKcl_c : G.IsClique (c.bag : Set V) := hSpec.forget_child.1.bag_isClique
  have hv_adj : ∀ u ∈ c.bag.erase v, G.Adj v u := fun u hu ↦
    hKcl_c (Finset.mem_coe.mpr hv_bag) (Finset.mem_coe.mpr (Finset.erase_subset v _ hu))
      (Finset.mem_erase.mp hu).1.symm
  have hy_dist_v : ∀ y ∉ c.subtreeVerts,
      G.dist y v = distToSet G y ((c.bag.erase v : Finset V) : Set V) + 1 := by
    intro y hy
    have hv_sub : v ∈ (NiceCliqueTree.forget v c).subtreeVerts := c.bag_subset_subtreeVerts hv_bag
    have hsep : Separates G ((c.bag.erase v : Finset V) : Set V) v y :=
      hSpec.separates_of_mem_notMem hv_sub hy
    obtain ⟨u, huK, hsum⟩ := exists_mem_dist_add_dist_eq hG hsep
    have hvu : G.dist v u = 1 :=
      G.dist_eq_one_iff_adj.mpr (hv_adj u (Finset.mem_coe.mp huK))
    have hlo : distToSet G y ((c.bag.erase v : Finset V) : Set V) + 1 ≤ G.dist y v := by
      have := distToSet_le (G := G) (x := y) huK
      have c1 : G.dist v y = G.dist y v := G.dist_comm
      have c2 : G.dist u y = G.dist y u := G.dist_comm
      omega
    obtain ⟨w, hwK, hweq⟩ := exists_mem_dist_eq_distToSet (G := G) (x := y)
      (Finset.coe_nonempty.mpr hf_ne)
    have hwv : G.dist w v = 1 :=
      G.dist_eq_one_iff_adj.mpr (hv_adj w (Finset.mem_coe.mp hwK)).symm
    have htri : G.dist y v ≤ G.dist y w + G.dist w v := hG.dist_triangle
    omega
  have hy_distSet : ∀ y ∉ c.subtreeVerts,
      distToSet G y (c.bag : Set V) = distToSet G y ((c.bag.erase v : Finset V) : Set V) := by
    intro y hy
    apply le_antisymm
    · obtain ⟨w, hwK, hweq⟩ := exists_mem_dist_eq_distToSet (G := G) (x := y)
        (Finset.coe_nonempty.mpr hf_ne)
      rw [← hweq]
      exact distToSet_le (G := G) (x := y)
        (Finset.mem_coe.mpr (Finset.erase_subset v c.bag (Finset.mem_coe.mp hwK)))
    · refine le_distToSet (Finset.coe_nonempty.mpr hc_ne) ?_
      intro u hu
      by_cases huv : u = v
      · subst huv; rw [hy_dist_v y hy]; omega
      · exact distToSet_le (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨huv, Finset.mem_coe.mp hu⟩))
  intro q
  dsimp only [outsideDist3ForgetChild]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q', hq'_mem, rfl⟩
    obtain ⟨y, hy_not, hdy3, hyq⟩ := (hout q').mp hq'_mem
    simp only [NiceCliqueTree.bag_forget] at hdy3 hyq
    have hmin : vecMin (toNat5 q') = distToSet G y ((c.bag.erase v : Finset V) : Set V) := by
      rw [← hyq, vecMin_distVec hf_ne]
    refine ⟨y, hy_not, by rw [hy_distSet y hy_not]; exact hdy3, ?_⟩
    ext ⟨u, hu⟩
    by_cases huv : u = v
    · subst huv
      simp only [distVec, toNat5, extendErase, ↓reduceDIte]
      rw [hy_dist_v y hy_not, hmin, toFin5_val_of_le_four (by omega)]
    · simp only [distVec, toNat5, extendErase, huv, ↓reduceDIte]
      exact congrFun hyq ⟨u, Finset.mem_erase.mpr ⟨huv, hu⟩⟩
  · rintro ⟨y, hy_not, hdy3, hyq⟩
    let q' : ↥(c.bag.erase v) → Fin 5 := restrictVec (Finset.erase_subset v c.bag) q
    have hyq' : distVec G (c.bag.erase v) y = toNat5 q' := by
      ext ⟨u, hu⟩; exact congrFun hyq ⟨u, Finset.erase_subset v c.bag hu⟩
    have hdy3' : distToSet G y ((c.bag.erase v : Finset V) : Set V) ≤ 3 := by
      rwa [← hy_distSet y hy_not]
    have hq'_mem : q' ∈ out := (hout q').mpr ⟨y, hy_not, hdy3', hyq'⟩
    have hmin : vecMin (toNat5 q') = distToSet G y ((c.bag.erase v : Finset V) : Set V) := by
      rw [← hyq', vecMin_distVec hf_ne]
    refine ⟨q', hq'_mem, ?_⟩
    ext ⟨u, hu⟩
    by_cases huv : u = v
    · subst huv
      have h := congrFun hyq ⟨u, hu⟩
      dsimp only [distVec, toNat5] at h
      rw [hy_dist_v y hy_not] at h
      simp only [extendErase, ↓reduceDIte]
      rw [hmin, toFin5_val_of_le_four (by omega)]
      exact h
    · simp [extendErase, huv, q', restrictVec]

theorem isOutsideDist3_join_left {G : SimpleGraph V} (hG : G.Connected)
    {l r : NiceCliqueTree V} (hSpec : SubtreeSpec G (.join l r))
    {out : Finset (l.bag → Fin 5)}
    (hout : IsOutsideDist3 G (.join l r) out) :
    IsOutsideDist3 G l (outsideDist3JoinLeft l r out) := by
  have hbag : l.bag = r.bag := hSpec.1.1
  have hdisj : Disjoint (l.subtreeVerts \ l.bag) r.subtreeVerts := hSpec.1.2.1
  have hSpec_r := hSpec.join_right
  have hr_ne : r.bag.Nonempty := hSpec_r.1.bag_nonempty
  intro q
  dsimp only [outsideDist3JoinLeft]
  rw [dite_eq_left hbag, Finset.mem_union, Finset.mem_image]
  simp only [Finset.mem_filter]
  constructor
  · rintro (hq | ⟨q', ⟨hq'_in, hq'_pos⟩, rfl⟩)
    · obtain ⟨y, hy_not, hdy3, hyq⟩ := (hout q).mp hq
      exact ⟨y, fun h ↦ hy_not (Finset.mem_union_left _ h), hdy3, hyq⟩
    · obtain ⟨y, hyr, hdy3, hyq⟩ := (mem_insideDist3_iff hG hSpec_r q').mp hq'_in
      have hy_not_bag : y ∉ r.bag := by
        intro hyb
        have h0 : distToSet G y (r.bag : Set V) = 0 :=
          (distToSet_eq_zero_iff hG (Finset.coe_nonempty.mpr hr_ne)).mpr
            (Finset.mem_coe.mpr hyb)
        rw [← hyq, vecMin_distVec hr_ne] at hq'_pos
        omega
      have hy_not_l : y ∉ l.subtreeVerts := by
        intro hyl
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_sdiff.mpr ⟨hyl, hbag.symm ▸ hy_not_bag⟩) hyr
      refine ⟨y, hy_not_l, by rwa [hbag], ?_⟩
      ext ⟨u, hu⟩; exact congrFun hyq ⟨u, hbag ▸ hu⟩
  · rintro ⟨y, hy_not_l, hdy3, hyq⟩
    by_cases hyr : y ∈ r.subtreeVerts
    · right
      let q' : r.bag → Fin 5 := castVec hbag q
      have hyq' : distVec G r.bag y = toNat5 q' := by
        ext ⟨u, hu⟩; exact congrFun hyq ⟨u, hbag.symm ▸ hu⟩
      have hdy3' : distToSet G y (r.bag : Set V) ≤ 3 := by rwa [← hbag]
      have hy_not_rbag : y ∉ r.bag := fun h ↦
        hy_not_l (l.bag_subset_subtreeVerts (hbag.symm ▸ h))
      have hpos : 1 ≤ vecMin (toNat5 q') := by
        rw [← hyq', vecMin_distVec hr_ne]
        exact distToSet_pos_of_notMem hG (Finset.coe_nonempty.mpr hr_ne)
          (Finset.mem_coe.not.mpr hy_not_rbag)
      refine ⟨q', ⟨(mem_insideDist3_iff hG hSpec_r q').mpr ⟨y, hyr, hdy3', hyq'⟩, hpos⟩, ?_⟩
      ext ⟨u, hu⟩; rfl
    · left
      have hy_not : y ∉ (NiceCliqueTree.join l r).subtreeVerts := by
        rw [NiceCliqueTree.subtreeVerts_join, Finset.mem_union]
        exact not_or.mpr ⟨hy_not_l, hyr⟩
      exact (hout q).mpr ⟨y, hy_not, hdy3, hyq⟩

theorem isOutsideDist3_join_right {G : SimpleGraph V} (hG : G.Connected)
    {l r : NiceCliqueTree V} (hSpec : SubtreeSpec G (.join l r))
    {out : Finset (l.bag → Fin 5)}
    (hout : IsOutsideDist3 G (.join l r) out) :
    IsOutsideDist3 G r (outsideDist3JoinRight l r out) := by
  have hbag : l.bag = r.bag := hSpec.1.1
  have hdisj' := NiceCliqueTree.disjoint_join_right hbag hSpec.1.2.1
  have hSpec_l := hSpec.join_left
  have hl_ne : l.bag.Nonempty := hSpec_l.1.bag_nonempty
  intro q
  dsimp only [outsideDist3JoinRight]
  rw [dite_eq_left hbag, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  simp only [Finset.mem_filter]
  constructor
  · rintro (⟨q', hq', rfl⟩ | ⟨q', ⟨hq'_in, hq'_pos⟩, rfl⟩)
    · obtain ⟨y, hy_not, hdy3, hyq⟩ := (hout q').mp hq'
      refine ⟨y, fun h ↦ hy_not (Finset.mem_union_right _ h), by rwa [← hbag], ?_⟩
      ext ⟨u, hu⟩; exact congrFun hyq ⟨u, hbag.symm ▸ hu⟩
    · obtain ⟨y, hyl, hdy3, hyq⟩ := (mem_insideDist3_iff hG hSpec_l q').mp hq'_in
      have hy_not_bag : y ∉ l.bag := by
        intro hyb
        have h0 : distToSet G y (l.bag : Set V) = 0 :=
          (distToSet_eq_zero_iff hG (Finset.coe_nonempty.mpr hl_ne)).mpr
            (Finset.mem_coe.mpr hyb)
        rw [← hyq, vecMin_distVec hl_ne] at hq'_pos
        omega
      have hy_not_r : y ∉ r.subtreeVerts := by
        intro hyr
        exact Finset.disjoint_left.mp hdisj'
          (Finset.mem_sdiff.mpr ⟨hyr, hbag ▸ hy_not_bag⟩) hyl
      refine ⟨y, hy_not_r, by rwa [← hbag], ?_⟩
      ext ⟨u, hu⟩; exact congrFun hyq ⟨u, hbag.symm ▸ hu⟩
  · rintro ⟨y, hy_not_r, hdy3, hyq⟩
    by_cases hyl : y ∈ l.subtreeVerts
    · right
      let q' : l.bag → Fin 5 := castVec hbag.symm q
      have hyq' : distVec G l.bag y = toNat5 q' := by
        ext ⟨u, hu⟩; exact congrFun hyq ⟨u, hbag ▸ hu⟩
      have hdy3' : distToSet G y (l.bag : Set V) ≤ 3 := by rwa [hbag]
      have hy_not_lbag : y ∉ l.bag := fun h ↦
        hy_not_r (r.bag_subset_subtreeVerts (hbag ▸ h))
      have hpos : 1 ≤ vecMin (toNat5 q') := by
        rw [← hyq', vecMin_distVec hl_ne]
        exact distToSet_pos_of_notMem hG (Finset.coe_nonempty.mpr hl_ne)
          (Finset.mem_coe.not.mpr hy_not_lbag)
      refine ⟨q', ⟨(mem_insideDist3_iff hG hSpec_l q').mpr ⟨y, hyl, hdy3', hyq'⟩, hpos⟩, ?_⟩
      ext ⟨u, hu⟩; rfl
    · left
      have hy_not : y ∉ (NiceCliqueTree.join l r).subtreeVerts := by
        rw [NiceCliqueTree.subtreeVerts_join, Finset.mem_union]
        exact not_or.mpr ⟨hyl, hy_not_r⟩
      let q' : l.bag → Fin 5 := castVec hbag.symm q
      have hyq' : distVec G l.bag y = toNat5 q' := by
        ext ⟨u, hu⟩; exact congrFun hyq ⟨u, hbag ▸ hu⟩
      refine ⟨q',
        (hout q').mpr ⟨y, hy_not, by rw [NiceCliqueTree.bag_join, hbag]; exact hdy3, hyq'⟩, ?_⟩
      ext ⟨u, hu⟩; rfl

/-- Computable validity predicate for an EMD instance `I` at a bag `K`, parameterized by the
precomputed exact `insideDist3` and `outsideDist3` sets (`main.tex:360-370`). -/
@[expose, nolint defsWithUnderscore]
def IsValidEMDData {K : Finset V} (in3 out3 : Finset (K → Fin 5)) (I : EMDData K) : Prop :=
  I.sI ⊆ K ∧
  (∀ r ∈ I.dInt, IsValidTrace r) ∧
  (∀ r ∈ I.dExt, IsValidTrace r) ∧
  (I.dExt.Nonempty ∨ I.sI.Nonempty) ∧
  (∀ pq ∈ I.dPair,
    vecMin (toNat4 pq.1) ≤ 2 ∧
    fin4ToFin5 pq.1 ∈ in3 ∧
    vecMin (toNat5 pq.2) ≤ vecMin (toNat4 pq.1) + 1 ∧
    pq.2 ∈ out3)

@[nolint defsWithUnderscore]
instance instDecidableIsValidEMDData {K : Finset V} (in3 out3 : Finset (K → Fin 5))
    (I : EMDData K) : Decidable (IsValidEMDData in3 out3 I) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Equivalence between computable `IsValidEMDData` and graph-theoretic `IsValidEMDInstance`
whenever `in3 = insideDist3 t` and `out3` satisfies `IsOutsideDist3 G t out3`. -/
theorem isValidEMDData_iff {G : SimpleGraph V} (hG : G.Connected) {t : NiceCliqueTree V}
    (hSpec : SubtreeSpec G t) {out3 : Finset (t.bag → Fin 5)}
    (hout : IsOutsideDist3 G t out3) (I : EMDData t.bag) :
    IsValidEMDData (insideDist3 t) out3 I ↔ IsValidEMDInstance G t I := by
  have ht_ne : t.bag.Nonempty := hSpec.1.bag_nonempty
  simp only [IsValidEMDData, IsValidEMDInstance]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall₂_congr fun pq _ ↦ ?_
  constructor
  · rintro ⟨hp2, hpin, hqle, hqout⟩
    obtain ⟨x, hx, -, hxp⟩ := (mem_insideDist3_iff hG hSpec (fin4ToFin5 pq.1)).mp hpin
    obtain ⟨y, hy, -, hyq⟩ := (hout pq.2).mp hqout
    have hdx : distToSet G x (t.bag : Set V) = vecMin (toNat4 pq.1) := by
      rw [← vecMin_distVec ht_ne x, hxp]; rfl
    have hdy : distToSet G y (t.bag : Set V) = vecMin (toNat5 pq.2) := by
      rw [← vecMin_distVec ht_ne y, hyq]
    exact ⟨⟨x, hx, hdx ▸ hp2, hxp⟩, ⟨y, hy, hdy ▸ hqle, hyq⟩⟩
  · rintro ⟨⟨x, hx, hdx2, hxp⟩, ⟨y, hy, hdyle, hyq⟩⟩
    have hdx : vecMin (toNat4 pq.1) = distToSet G x (t.bag : Set V) := by
      rw [← hxp, vecMin_distVec ht_ne x]
    have hdy : vecMin (toNat5 pq.2) = distToSet G y (t.bag : Set V) := by
      rw [← hyq, vecMin_distVec ht_ne y]
    refine ⟨hdx ▸ hdx2, ?_, hdy ▸ hdyle, ?_⟩
    · exact (mem_insideDist3_iff hG hSpec (fin4ToFin5 pq.1)).mpr
        ⟨x, hx, by omega, hxp⟩
    · exact (hout pq.2).mpr ⟨y, hy, by omega, hyq⟩

end ExactDistSets

end Papers.arxiv_2303_10646
