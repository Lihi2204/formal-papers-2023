module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lisa Sauermann and Dmitrii Zakharov, "A Sharp Ramsey Theorem for Ordered Hypergraph Matchings",
arXiv:2309.04813, https://arxiv.org/abs/2309.04813 (Advances in Combinatorics 2025:6,
DOI: 10.19086/aic.2025.6). Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2309_04813.Defs
public import Papers.arxiv_2309_04813.DoublePattern

/-!
# Vertex Doubling on Ordered Integer Matchings

Vertex-doubling operation on ordered $r'$-uniform integer matchings for the inductive proof of
Theorem 4.1 in Lisa Sauermann and Dmitrii Zakharov, *A Sharp Ramsey Theorem for Ordered Hypergraph
Matchings* (`arXiv:2309.04813`, `journal_version.tex`, Section 4,
lines 587–590):

1. **Vertex doubling (`doubleEdge`, `doubleMatching`)**: doubling the `j`-th vertex of every
   edge `e'` via `v ↦ 2 * v` and inserting `2 * v_j - 1` immediately before `2 * v_j` produces an
   `(r' + 1)`-uniform ordered matching of the exact same size.
2. **Pairwise patterns and clique bounds (`edgePairPattern_doubleEdge`,
   `maxCliqueSize_doubleMatching_doublePattern_le`, `maxCliqueSize_doubleMatching_le_one`)**:
   distinct edges in `doubleMatching j H` form the `doublePattern j` image of the underlying edges
   in `H`, so `maxCliqueSize (doubleMatching j H) (doublePattern j P') ≤ maxCliqueSize H P'` and
   `maxCliqueSize (doubleMatching j H) P ≤ 1` outside the image of `doublePattern j`.

## Main declarations

- `doubleEdge`, `doubleEdge_card`, `disjoint_doubleEdge`, `doubleMatching`, `doubleMatching_size`,
  `mem_doubleMatching_edges`, `edgePairPattern_doubleEdge`, `edgePairPattern_mem_doubleMatching`,
  `maxCliqueSize_doubleMatching_doublePattern_le`, `maxCliqueSize_doubleMatching_le_one`.

## Source correspondence

All references are to `journal_version.tex`:
- Section 4 (Proof of Theorem 4.1, lines 587–590): `doubleEdge`, `doubleMatching`,
  `edgePairPattern_doubleEdge`, `maxCliqueSize_doubleMatching_doublePattern_le`,
  `maxCliqueSize_doubleMatching_le_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_04813

open Finset

/-! ### Vertex-doubling on ordered integer matchings -/

section VertexDoubling

/-- Double the `j`-th vertex of an `r'`-element edge `e : Finset ℤ` by mapping `v ↦ 2 * v` and
inserting `2 * v_j - 1` right before `2 * v_j`. -/
def doubleEdge {r' : ℕ} (j : Fin r') (e : Finset ℤ) (he : e.card = r') : Finset ℤ :=
  insert (2 * e.orderEmbOfFin he j - 1) (e.image (2 * ·))

@[simp, grind =] lemma mem_doubleEdge {r' : ℕ} (j : Fin r') (e : Finset ℤ) (he : e.card = r')
    {z : ℤ} :
    z ∈ doubleEdge j e he ↔ z = 2 * e.orderEmbOfFin he j - 1 ∨ ∃ v ∈ e, 2 * v = z := by
  simp [doubleEdge]

/-- `doubleEdge j e he` has cardinality `r' + 1`. -/
theorem doubleEdge_card {r' : ℕ} (j : Fin r') (e : Finset ℤ) (he : e.card = r') :
    (doubleEdge j e he).card = r' + 1 := by
  have hnot : 2 * e.orderEmbOfFin he j - 1 ∉ e.image (2 * ·) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨v, _, hv⟩
    omega
  rw [doubleEdge, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (fun a b h ↦ by omega), he]

/-- Doubling the `j`-th vertex preserves disjointness of edges. -/
theorem disjoint_doubleEdge {r' : ℕ} (j : Fin r') {e f : Finset ℤ}
    (he : e.card = r') (hf : f.card = r') (hdisj : Disjoint e f) :
    Disjoint (doubleEdge j e he) (doubleEdge j f hf) := by
  refine Finset.disjoint_left.mpr fun z hze hzf ↦ ?_
  rcases (mem_doubleEdge j e he).mp hze with rfl | ⟨u, hu, rfl⟩
  · rcases (mem_doubleEdge j f hf).mp hzf with h | ⟨v, _, hv⟩
    · have hue := Finset.orderEmbOfFin_mem e he j
      have hvf := Finset.orderEmbOfFin_mem f hf j
      have heq : e.orderEmbOfFin he j = f.orderEmbOfFin hf j := by omega
      exact Finset.disjoint_left.mp hdisj hue (heq ▸ hvf)
    · omega
  · rcases (mem_doubleEdge j f hf).mp hzf with h | ⟨v, hv, hveq⟩
    · omega
    · have : u = v := by omega
      exact Finset.disjoint_left.mp hdisj hu (this ▸ hv)

/-- Construct `doubleMatching j H : OrderedMatching (r' + 1) ℤ` by doubling the `j`-th vertex
of every edge in `H : OrderedMatching r' ℤ`. -/
noncomputable def doubleMatching {r' : ℕ} (j : Fin r') (H : OrderedMatching r' ℤ) :
    OrderedMatching (r' + 1) ℤ where
  edges := H.edges.attach.image (fun e ↦ doubleEdge j e.1 (H.card_eq e.1 e.2))
  edge_card := by
    intro e' he'
    rcases Finset.mem_image.mp he' with ⟨⟨e, he⟩, _, rfl⟩
    exact doubleEdge_card j e (H.card_eq e he)
  pairwise_disjoint := by
    intro e₁' he₁' e₂' he₂' hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁') with ⟨⟨e₁, he₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂') with ⟨⟨e₂, he₂⟩, _, rfl⟩
    have h12 : e₁ ≠ e₂ := fun h ↦ by subst h; exact hne rfl
    exact disjoint_doubleEdge j (H.card_eq e₁ he₁) (H.card_eq e₂ he₂)
      (H.disjoint_of_ne he₁ he₂ h12)

/-- `doubleMatching j H` has the same number of edges as `H`. -/
theorem doubleMatching_size {r' : ℕ} (j : Fin r') (H : OrderedMatching r' ℤ) :
    (doubleMatching j H).size = H.size := by
  rw [OrderedMatching.size_eq_card, doubleMatching, Finset.card_image_of_injOn,
    Finset.card_attach, OrderedMatching.size_eq_card]
  intro ⟨e₁, he₁⟩ _ ⟨e₂, he₂⟩ _ heq
  by_contra hne
  have h12 : e₁ ≠ e₂ := fun h ↦ hne (Subtype.ext h)
  have hdisj := disjoint_doubleEdge j (H.card_eq e₁ he₁) (H.card_eq e₂ he₂)
    (H.disjoint_of_ne he₁ he₂ h12)
  dsimp only at heq
  rw [heq, Finset.disjoint_self_iff_empty] at hdisj
  have hcard := doubleEdge_card j e₂ (H.card_eq e₂ he₂)
  rw [hdisj, Finset.card_empty] at hcard
  omega

/-- Membership characterization for `(doubleMatching j H).edges`. -/
theorem mem_doubleMatching_edges {r' : ℕ} (j : Fin r') (H : OrderedMatching r' ℤ)
    {e' : Finset ℤ} :
    e' ∈ (doubleMatching j H).edges ↔
      ∃ (e : Finset ℤ) (he : e ∈ H.edges), doubleEdge j e (H.card_eq e he) = e' := by
  simp [doubleMatching]

private lemma contractPos_eq_of_lt {r' : ℕ} (lo hi : ℕ) (hlo : lo < 2 * r') (hhi : hi < 2 * r')
    (hlohi : lo < hi) {a b : Fin (2 * (r' + 1))} (hab : a < b)
    (hce : contractPos lo hi hlo hhi a = contractPos lo hi hlo hhi b) :
    (a.1 = lo ∧ b.1 = lo + 1) ∨ (a.1 = hi + 1 ∧ b.1 = hi + 2) := by
  have hval : (contractPos lo hi hlo hhi a).1 = (contractPos lo hi hlo hhi b).1 :=
    congrArg Fin.val hce
  change a.1 < b.1 at hab
  by_cases ha1 : a.1 ≤ lo
  · rw [contractPos_le lo hi hlo hhi ha1] at hval
    by_cases hb1 : b.1 ≤ lo
    · rw [contractPos_le lo hi hlo hhi hb1] at hval; dsimp only at hval; omega
    · by_cases hb2 : b.1 ≤ hi + 1
      · rw [contractPos_mid lo hi hlo hhi hb1 hb2] at hval; dsimp only at hval; omega
      · rw [contractPos_gt lo hi hlo hhi hb1 hb2] at hval; dsimp only at hval; omega
  · by_cases ha2 : a.1 ≤ hi + 1
    · rw [contractPos_mid lo hi hlo hhi ha1 ha2] at hval
      have hb1 : ¬ b.1 ≤ lo := by omega
      by_cases hb2 : b.1 ≤ hi + 1
      · rw [contractPos_mid lo hi hlo hhi hb1 hb2] at hval; dsimp only at hval; omega
      · rw [contractPos_gt lo hi hlo hhi hb1 hb2] at hval; dsimp only at hval; omega
    · rw [contractPos_gt lo hi hlo hhi ha1 ha2] at hval
      have hb1 : ¬ b.1 ≤ lo := by omega
      have hb2 : ¬ b.1 ≤ hi + 1 := by omega
      rw [contractPos_gt lo hi hlo hhi hb1 hb2] at hval; dsimp only at hval; omega

/-- Helper: ordering of `doubleEdge j e' ∪ doubleEdge j f'` relates directly to `e' ∪ f'` via
`doublePattern j`. -/
theorem edgePairPattern_doubleEdge {r' : ℕ} (j : Fin r') {e' f' : Finset ℤ}
    (he' : e'.card = r') (hf' : f'.card = r') (hdisj' : Disjoint e' f') :
    edgePairPattern (doubleEdge j e' he') (doubleEdge j f' hf')
      (doubleEdge_card j e' he') (doubleEdge_card j f' hf')
      (disjoint_doubleEdge j he' hf' hdisj') =
      doublePattern j (edgePairPattern e' f' he' hf' hdisj') := by
  classical
  have hr' : 0 < r' := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact Fin.elim0 j)
  have hne_e' : e'.Nonempty := Finset.card_pos.mp (he' ▸ hr')
  have hne_f' : f'.Nonempty := Finset.card_pos.mp (hf' ▸ hr')
  wlog hmin : e'.min' hne_e' ≤ f'.min' hne_f' generalizing e' f'
  · have hlt : f'.min' hne_f' ≤ e'.min' hne_e' := le_of_not_ge hmin
    have hsym := this hf' he' hdisj'.symm hne_f' hne_e' hlt
    rw [edgePairPattern_symm (doubleEdge j e' he') (doubleEdge j f' hf')
      (doubleEdge_card j e' he') (doubleEdge_card j f' hf')
      (disjoint_doubleEdge j he' hf' hdisj'),
      edgePairPattern_symm e' f' he' hf' hdisj'] at hsym
    exact hsym
  have hfirst' : firstEdge e' f' he' hf' = e' := firstEdge_eq_left he' hf' hr' hmin
  let e := doubleEdge j e' he'
  let f := doubleEdge j f' hf'
  have he : e.card = r' + 1 := doubleEdge_card j e' he'
  have hf : f.card = r' + 1 := doubleEdge_card j f' hf'
  have hdisj : Disjoint e f := disjoint_doubleEdge j he' hf' hdisj'
  have hne_e : e.Nonempty := Finset.card_pos.mp (he ▸ Nat.succ_pos r')
  have hne_f : f.Nonempty := Finset.card_pos.mp (hf ▸ Nat.succ_pos r')
  have hmin_lt : e'.min' hne_e' < f'.min' hne_f' := by
    refine lt_of_le_of_ne hmin fun heq ↦ ?_
    exact Finset.disjoint_left.mp hdisj' (Finset.min'_mem e' hne_e')
      (heq ▸ Finset.min'_mem f' hne_f')
  have hmin_ef : e.min' hne_e ≤ f.min' hne_f := by
    have h2e : 2 * e'.min' hne_e' ∈ e :=
      (mem_doubleEdge j e' he').mpr (Or.inr ⟨e'.min' hne_e', Finset.min'_mem e' hne_e', rfl⟩)
    have hle_e : e.min' hne_e ≤ 2 * e'.min' hne_e' := Finset.min'_le e _ h2e
    have hle_f : 2 * f'.min' hne_f' - 1 ≤ f.min' hne_f := by
      rcases (mem_doubleEdge j f' hf').mp (Finset.min'_mem f hne_f) with h | ⟨v, hv, hv_eq⟩
      · have hle := Finset.min'_le f' _ (Finset.orderEmbOfFin_mem f' hf' j)
        omega
      · have hle := Finset.min'_le f' v hv
        omega
    omega
  have hfirst : firstEdge e f he hf = e := firstEdge_eq_left he hf (Nat.succ_pos r') hmin_ef
  let P' := edgePairPattern e' f' he' hf' hdisj'
  have hcard' : (e' ∪ f').card = 2 * r' := by
    rw [Finset.card_union_of_disjoint hdisj', he', hf']; omega
  have hcard : (e ∪ f).card = 2 * (r' + 1) := by
    rw [Finset.card_union_of_disjoint hdisj, he, hf]; omega
  let emb' : Fin (2 * r') ↪o ℤ := (e' ∪ f').orderEmbOfFin hcard'
  let posA := (Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = true)).orderEmbOfFin
    P'.count_A
  let posB := (Finset.univ.filter (fun k : Fin (2 * r') ↦ P'.letter k = false)).orderEmbOfFin
    P'.count_B
  have hpA_eq : emb' (posA j) = e'.orderEmbOfFin he' j := by
    have hfun : (fun i : Fin r' ↦ emb' (posA i)) = e'.orderEmbOfFin he' := by
      refine Finset.orderEmbOfFin_unique he' (fun i ↦ ?_) (emb'.strictMono.comp posA.strictMono)
      have hm := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ P'.count_A i)).2
      change decide (emb' (posA i) ∈ firstEdge e' f' he' hf') = true at hm
      rwa [decide_eq_true_eq, hfirst'] at hm
    exact congr_fun hfun j
  have hpB_eq : emb' (posB j) = f'.orderEmbOfFin hf' j := by
    have hfun : (fun i : Fin r' ↦ emb' (posB i)) = f'.orderEmbOfFin hf' := by
      refine Finset.orderEmbOfFin_unique hf' (fun i ↦ ?_) (emb'.strictMono.comp posB.strictMono)
      have hm := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ P'.count_B i)).2
      change decide (emb' (posB i) ∈ firstEdge e' f' he' hf') = false at hm
      rw [decide_eq_false_iff_not, hfirst'] at hm
      have hmem := Finset.orderEmbOfFin_mem (e' ∪ f') hcard' (posB i)
      exact (Finset.mem_union.mp hmem).resolve_left hm
    exact congr_fun hfun j
  let lo : ℕ := min (posA j).1 (posB j).1
  let hi : ℕ := max (posA j).1 (posB j).1
  have hlo_lt : lo < 2 * r' := min_lt_of_left_lt (posA j).isLt
  have hhi_lt : hi < 2 * r' := max_lt (posA j).isLt (posB j).isLt
  have hne_AB : (posA j).1 ≠ (posB j).1 := fun h ↦ by
    have h1 := hpA_eq.symm.trans (congrArg emb' (Fin.ext h) |>.trans hpB_eq)
    exact Finset.disjoint_left.mp hdisj' (Finset.orderEmbOfFin_mem e' he' j)
      (h1 ▸ Finset.orderEmbOfFin_mem f' hf' j)
  have hlo_hi : lo < hi := by dsimp only [lo, hi]; omega
  let isOdd (k : Fin (2 * (r' + 1))) : Bool := decide (k.1 = lo ∨ k.1 = hi + 1)
  let embFn (k : Fin (2 * (r' + 1))) : ℤ :=
    let s := contractPos lo hi hlo_lt hhi_lt k
    if isOdd k then 2 * emb' s - 1 else 2 * emb' s
  have hcontract_mono : Monotone (contractPos lo hi hlo_lt hhi_lt) := by
    intro a b hab
    change (contractPos lo hi hlo_lt hhi_lt a).1 ≤ (contractPos lo hi hlo_lt hhi_lt b).1
    change a.1 ≤ b.1 at hab
    by_cases ha1 : a.1 ≤ lo
    · rw [contractPos_le lo hi hlo_lt hhi_lt ha1]
      by_cases hb1 : b.1 ≤ lo
      · rw [contractPos_le lo hi hlo_lt hhi_lt hb1]; exact hab
      · by_cases hb2 : b.1 ≤ hi + 1
        · rw [contractPos_mid lo hi hlo_lt hhi_lt hb1 hb2]; dsimp only; omega
        · rw [contractPos_gt lo hi hlo_lt hhi_lt hb1 hb2]; dsimp only; omega
    · by_cases ha2 : a.1 ≤ hi + 1
      · rw [contractPos_mid lo hi hlo_lt hhi_lt ha1 ha2]
        have hb1 : ¬ b.1 ≤ lo := by omega
        by_cases hb2 : b.1 ≤ hi + 1
        · rw [contractPos_mid lo hi hlo_lt hhi_lt hb1 hb2]; dsimp only; omega
        · rw [contractPos_gt lo hi hlo_lt hhi_lt hb1 hb2]; dsimp only; omega
      · rw [contractPos_gt lo hi hlo_lt hhi_lt ha1 ha2]
        have hb1 : ¬ b.1 ≤ lo := by omega
        have hb2 : ¬ b.1 ≤ hi + 1 := by omega
        rw [contractPos_gt lo hi hlo_lt hhi_lt hb1 hb2]; dsimp only; omega
  have hembFn_mono : StrictMono embFn := by
    intro a b hab
    have hs_le : contractPos lo hi hlo_lt hhi_lt a ≤ contractPos lo hi hlo_lt hhi_lt b :=
      hcontract_mono hab.le
    rcases lt_or_eq_of_le hs_le with hs_lt | hs_eq
    · have h2 : emb' (contractPos lo hi hlo_lt hhi_lt a) + 1 ≤
          emb' (contractPos lo hi hlo_lt hhi_lt b) := emb'.strictMono hs_lt
      dsimp only [embFn]
      split_ifs <;> omega
    · have hodd : isOdd a = true ∧ isOdd b = false := by
        rcases contractPos_eq_of_lt lo hi hlo_lt hhi_lt hlo_hi hab hs_eq with
          ⟨ha, hb⟩ | ⟨ha, hb⟩
        · dsimp only [isOdd]
          rw [decide_eq_true (Or.inl ha), decide_eq_false (by omega)]
          exact ⟨rfl, rfl⟩
        · dsimp only [isOdd]
          rw [decide_eq_true (Or.inr ha), decide_eq_false (by omega)]
          exact ⟨rfl, rfl⟩
      dsimp only [embFn]
      rw [hodd.1, hodd.2, hs_eq]
      simp only [↓reduceIte, Bool.false_eq_true]
      omega
  have hx_lo_hi :
      emb' ⟨lo, hlo_lt⟩ = e'.orderEmbOfFin he' j ∧ emb' ⟨hi, hhi_lt⟩ = f'.orderEmbOfFin hf' j ∨
      emb' ⟨lo, hlo_lt⟩ = f'.orderEmbOfFin hf' j ∧ emb' ⟨hi, hhi_lt⟩ = e'.orderEmbOfFin he' j := by
    rcases lt_or_gt_of_ne hne_AB with hlt | hlt
    · left
      have h1 : (⟨lo, hlo_lt⟩ : Fin (2 * r')) = posA j := Fin.ext (min_eq_left hlt.le)
      have h2 : (⟨hi, hhi_lt⟩ : Fin (2 * r')) = posB j := Fin.ext (max_eq_right hlt.le)
      exact ⟨h1 ▸ hpA_eq, h2 ▸ hpB_eq⟩
    · right
      have h1 : (⟨lo, hlo_lt⟩ : Fin (2 * r')) = posB j := Fin.ext (min_eq_right hlt.le)
      have h2 : (⟨hi, hhi_lt⟩ : Fin (2 * r')) = posA j := Fin.ext (max_eq_left hlt.le)
      exact ⟨h1 ▸ hpB_eq, h2 ▸ hpA_eq⟩
  have hembFn_mem : ∀ k : Fin (2 * (r' + 1)), embFn k ∈ e ∪ f := by
    intro k
    dsimp only [embFn]
    set s := contractPos lo hi hlo_lt hhi_lt k
    by_cases ho : isOdd k = true
    · rw [ite_eq_left ho]
      have hko : k.1 = lo ∨ k.1 = hi + 1 := by
        dsimp only [isOdd] at ho; exact decide_eq_true_eq.mp ho
      rcases hko with hklo | hkhi
      · have hs : s = ⟨lo, hlo_lt⟩ := Fin.ext (by
          dsimp only [s]; rw [contractPos_le lo hi hlo_lt hhi_lt hklo.le]; exact hklo)
        rw [hs]
        rcases hx_lo_hi with ⟨hL, _⟩ | ⟨hL, _⟩
        · rw [hL]; exact Finset.mem_union_left f ((mem_doubleEdge j e' he').mpr (Or.inl rfl))
        · rw [hL]; exact Finset.mem_union_right e ((mem_doubleEdge j f' hf').mpr (Or.inl rfl))
      · have hs : s = ⟨hi, hhi_lt⟩ := by
          dsimp only [s]
          rw [contractPos_mid lo hi hlo_lt hhi_lt (by omega) (by omega)]
          exact Fin.ext (by dsimp only; omega)
        rw [hs]
        rcases hx_lo_hi with ⟨_, hR⟩ | ⟨_, hR⟩
        · rw [hR]; exact Finset.mem_union_right e ((mem_doubleEdge j f' hf').mpr (Or.inl rfl))
        · rw [hR]; exact Finset.mem_union_left f ((mem_doubleEdge j e' he').mpr (Or.inl rfl))
    · rw [ite_eq_right ho]
      rcases Finset.mem_union.mp (Finset.orderEmbOfFin_mem (e' ∪ f') hcard' s) with hs | hs
      · exact Finset.mem_union_left f ((mem_doubleEdge j e' he').mpr (Or.inr ⟨emb' s, hs, rfl⟩))
      · exact Finset.mem_union_right e ((mem_doubleEdge j f' hf').mpr (Or.inr ⟨emb' s, hs, rfl⟩))
  have hemb_eq : ((e ∪ f).orderEmbOfFin hcard : Fin (2 * (r' + 1)) → ℤ) = embFn :=
    (Finset.orderEmbOfFin_unique hcard hembFn_mem hembFn_mono).symm
  ext k
  rw [edgePairPattern_letter e f he hf hdisj hcard k, hfirst, congr_fun hemb_eq k,
    doublePattern_letter_contractPos, edgePairPattern_letter e' f' he' hf' hdisj' hcard', hfirst']
  rw [decide_eq_decide]
  dsimp only [embFn]
  set s := contractPos lo hi hlo_lt hhi_lt k
  by_cases ho : isOdd k = true
  · rw [ite_eq_left ho]
    have hko : k.1 = lo ∨ k.1 = hi + 1 := by
      dsimp only [isOdd] at ho; exact decide_eq_true_eq.mp ho
    constructor
    · intro hmem
      rcases (mem_doubleEdge j e' he').mp hmem with heq | ⟨_, _, h2⟩
      · have huv : emb' s = e'.orderEmbOfFin he' j := by omega
        rw [huv]; exact Finset.orderEmbOfFin_mem e' he' j
      · exfalso; omega
    · intro hmem
      rcases hko with hklo | hkhi
      · have hs : s = ⟨lo, hlo_lt⟩ := Fin.ext (by
          dsimp only [s]; rw [contractPos_le lo hi hlo_lt hhi_lt hklo.le]; exact hklo)
        rw [hs] at hmem ⊢
        rcases hx_lo_hi with ⟨hL, _⟩ | ⟨hL, _⟩
        · rw [hL]; exact (mem_doubleEdge j e' he').mpr (Or.inl rfl)
        · exfalso; rw [hL] at hmem
          exact Finset.disjoint_left.mp hdisj' hmem (Finset.orderEmbOfFin_mem f' hf' j)
      · have hs : s = ⟨hi, hhi_lt⟩ := by
          dsimp only [s]
          rw [contractPos_mid lo hi hlo_lt hhi_lt (by omega) (by omega)]
          exact Fin.ext (by dsimp only; omega)
        rw [hs] at hmem ⊢
        rcases hx_lo_hi with ⟨_, hR⟩ | ⟨_, hR⟩
        · exfalso; rw [hR] at hmem
          exact Finset.disjoint_left.mp hdisj' hmem (Finset.orderEmbOfFin_mem f' hf' j)
        · rw [hR]; exact (mem_doubleEdge j e' he').mpr (Or.inl rfl)
  · rw [ite_eq_right ho]
    constructor
    · intro hmem
      rcases (mem_doubleEdge j e' he').mp hmem with heq | ⟨v, hv, h2⟩
      · exfalso; omega
      · have : emb' s = v := by omega
        exact this ▸ hv
    · intro hmem
      exact (mem_doubleEdge j e' he').mpr (Or.inr ⟨emb' s, hmem, rfl⟩)

/-- Every pair of distinct edges in `doubleMatching j H` forms the `doublePattern j` image of
some distinct pair of edges in `H`. -/
theorem edgePairPattern_mem_doubleMatching {r' : ℕ} (j : Fin r') (H : OrderedMatching r' ℤ)
    {e f : Finset ℤ} (he : e ∈ (doubleMatching j H).edges) (hf : f ∈ (doubleMatching j H).edges)
    (hne : e ≠ f) :
    ∃ (e' : Finset ℤ) (he' : e' ∈ H.edges) (f' : Finset ℤ) (hf' : f' ∈ H.edges) (hne' : e' ≠ f'),
      edgePairPattern e f ((doubleMatching j H).card_eq e he)
        ((doubleMatching j H).card_eq f hf) ((doubleMatching j H).disjoint_of_ne he hf hne) =
      doublePattern j (edgePairPattern e' f' (H.card_eq e' he') (H.card_eq f' hf')
        (H.disjoint_of_ne he' hf' hne')) := by
  rcases (mem_doubleMatching_edges j H).mp he with ⟨e', he', rfl⟩
  rcases (mem_doubleMatching_edges j H).mp hf with ⟨f', hf', rfl⟩
  have hne' : e' ≠ f' := fun h ↦ by subst h; exact hne rfl
  refine ⟨e', he', f', hf', hne', ?_⟩
  exact edgePairPattern_doubleEdge j (H.card_eq e' he') (H.card_eq f' hf')
    (H.disjoint_of_ne he' hf' hne')

/-- For every `P' : Pattern r'`, `maxCliqueSize (doubleMatching j H) (doublePattern j P') ≤
maxCliqueSize H P'`. -/
theorem maxCliqueSize_doubleMatching_doublePattern_le {r' : ℕ} (j : Fin r')
    (H : OrderedMatching r' ℤ) (P' : Pattern r') :
    maxCliqueSize (doubleMatching j H) (doublePattern j P') ≤ maxCliqueSize H P' := by
  classical
  rw [maxCliqueSize_le_iff]
  intro S hS
  let S' : Finset (Finset ℤ) :=
    H.edges.filter fun e' ↦ ∃ he' : e' ∈ H.edges, doubleEdge j e' (H.card_eq e' he') ∈ S
  have hS'_sub : S' ⊆ H.edges := Finset.filter_subset _ _
  have himg : S'.image (fun e' ↦ if he' : e' ∈ H.edges then doubleEdge j e' (H.card_eq e' he')
      else ∅) = S := by
    ext e
    simp only [Finset.mem_image, S', Finset.mem_filter]
    constructor
    · rintro ⟨e', ⟨he', _, heS⟩, rfl⟩
      rwa [dite_eq_left he']
    · intro heS
      rcases (mem_doubleMatching_edges j H).mp (hS.1 heS) with ⟨e', he', rfl⟩
      refine ⟨e', ⟨he', he', heS⟩, ?_⟩
      rw [dite_eq_left he']
  have hS_le : S.card ≤ S'.card := by
    rw [← himg]; exact Finset.card_image_le
  have hS'_cl : IsPatternClique H P' S' := by
    refine isPatternClique_of_forall hS'_sub ?_
    intro e' he'S f' hf'S hne'
    have he' : e' ∈ H.edges := hS'_sub he'S
    have hf' : f' ∈ H.edges := hS'_sub hf'S
    have heS : doubleEdge j e' (H.card_eq e' he') ∈ S :=
      (Finset.mem_filter.mp he'S).2.choose_spec
    have hfS : doubleEdge j f' (H.card_eq f' hf') ∈ S :=
      (Finset.mem_filter.mp hf'S).2.choose_spec
    have hne : doubleEdge j e' (H.card_eq e' he') ≠ doubleEdge j f' (H.card_eq f' hf') := by
      intro heq
      have hdisj := disjoint_doubleEdge j (H.card_eq e' he') (H.card_eq f' hf')
        (H.disjoint_of_ne he' hf' hne')
      rw [heq, Finset.disjoint_self_iff_empty] at hdisj
      have hcard := doubleEdge_card j f' (H.card_eq f' hf')
      rw [hdisj, Finset.card_empty] at hcard
      omega
    have hpat := hS.pattern_eq heS hfS hne
    have hpat2 := edgePairPattern_doubleEdge j (H.card_eq e' he') (H.card_eq f' hf')
      (H.disjoint_of_ne he' hf' hne')
    exact doublePattern_injective j (hpat2.symm.trans hpat)
  exact hS_le.trans (card_le_maxCliqueSize hS'_cl)

/-- If `P : Pattern (r' + 1)` is not of the form `doublePattern j P'`, then no two distinct edges
in `doubleMatching j H` form pattern `P`, so `maxCliqueSize (doubleMatching j H) P ≤ 1`. -/
theorem maxCliqueSize_doubleMatching_le_one {r' : ℕ} (j : Fin r') (H : OrderedMatching r' ℤ)
    {P : Pattern (r' + 1)} (hP : ∀ P' : Pattern r', doublePattern j P' ≠ P) :
    maxCliqueSize (doubleMatching j H) P ≤ 1 := by
  rw [maxCliqueSize_le_one_iff]
  intro e he f hf hne hpat
  rcases (mem_doubleMatching_edges j H).mp he with ⟨e', he', rfl⟩
  rcases (mem_doubleMatching_edges j H).mp hf with ⟨f', hf', rfl⟩
  have hne' : e' ≠ f' := fun h ↦ by subst h; exact hne rfl
  have hpat2 := edgePairPattern_doubleEdge j (H.card_eq e' he') (H.card_eq f' hf')
    (H.disjoint_of_ne he' hf' hne')
  exact hP _ (hpat2.symm.trans hpat)

end VertexDoubling

end Papers.arxiv_2309_04813
