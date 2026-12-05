module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Derandomization
   of quantum algorithm for triangle finding", arXiv:2309.13268,
   https://arxiv.org/abs/2309.13268, DOI: https://doi.org/10.1016/j.ic.2025.105295. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13268.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Layer 1 Quantum Data Update and Lemma 5 (`lem:layer_1_update`)

This module formalizes **Lemma 5 (`lem:layer_1_update`, `main.tex:752-778`)** of Guanzhong Li
and Lvzhou Li, *Derandomization of quantum algorithm for triangle finding* (`arXiv:2309.13268`):

* Given adjacent `r₁`-subsets `R₁, R₁'` of `[n]` (edges of the Johnson graph `J(n, r₁)`), the
  quantum data structure `|D(R₁)⟩ = (1 / √C(n - r₁, r₂)) ∑_{R₂ ∩ R₁ = ∅} |R₂⟩ |G_{R₁, R₂}⟩`
  (`main.tex:431, 758`) stores the `r₁ × r₂` submatrix of edge weights ordered ascending by row
  and column vertex indices.
* `layer1DataUpdate` implements `U_{1,2} ∘ U_{1,1}` as an explicit `QProg` using exactly
  `2 * (r₁ + r₂)` oracle queries (`2 * r₁` for `U_{1,1}` and `2 * r₂` for `U_{1,2}`), mapping
  `|R₁', R₁, D(R₁)⟩ ↦ |R₁', R₁, D(R₁')⟩` identically on every `WeightedGraph n M`.
* Also exports reusable single-query and sequential table-loading combinators (`queryTableEntry`,
  `queryTableSeq`) built directly from `QProg.querySlot` and `QProg.controlled`.
-/

public section

namespace Papers.arxiv_2309_13268

open Finset Cslib.Quantum

/-! ### 1. Reusable Table-Loading `QProg` Combinators -/

/-- Isolate coordinate `p₀ : I` of a table `I → V` into `(V × ({ p // p ≠ p₀ } → V))`. -/
def funSlotEquiv {I V : Type*} [DecidableEq I] (p₀ : I) :
    (I → V) ≃ V × ({ p : I // p ≠ p₀ } → V) where
  toFun f := (f p₀, fun q ↦ f q.1)
  invFun pv p := if h : p = p₀ then pv.1 else pv.2 ⟨p, h⟩
  left_inv f := by
    funext p
    by_cases h : p = p₀
    · subst h; simp
    · simp [h]
  right_inv pv := by
    rcases pv with ⟨v, g⟩
    apply Prod.ext
    · simp
    · funext ⟨p, hp⟩; simp [hp]

/-- Single-query program on workspace `G × (I → WeightBits M)` that XORs
`encodeWeight M (A (addr g))` into table entry `slot g` when the oracle index register is `(0, 0)`.
Uses exactly `1` oracle query. -/
noncomputable def queryTableEntry {n M : ℕ} {G I : Type*} [Fintype G] [Fintype I] [DecidableEq I]
    (slot : G → I) (addr : G → Fin n × Fin n) :
    QProg (Fin n × Fin n) (WeightBits M) (G × (I → WeightBits M)) :=
  (QProg.controlled 1
    (fun g : G ↦ QProg.querySlot (funSlotEquiv (slot g)) (fun _ ↦ addr g))
    (fun _ ↦ QProg.queries_querySlot _ _)).reindexWork (Equiv.prodComm (I → WeightBits M) G)

@[simp] theorem queries_queryTableEntry {n M : ℕ} {G I : Type*} [Fintype G] [Fintype I]
    [DecidableEq I] (slot : G → I) (addr : G → Fin n × Fin n) :
    (queryTableEntry (M := M) slot addr).queries = 1 := by
  simp [queryTableEntry]

private theorem ket_prodComm_iso {ι V A B : Type*} [Fintype ι] [Fintype V] [Fintype A] [Fintype B]
    [DecidableEq ι] [DecidableEq V] [DecidableEq A] [DecidableEq B]
    (i : ι) (v : V) (a : A) (b : B) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (Equiv.prodCongr (.refl ι) (Equiv.prodCongr (.refl V) (Equiv.prodComm A B)))
        (ket (i, v, a, b)) = ket (i, v, b, a) := by
  ext ⟨i', v', b', a'⟩
  change (ket (i, v, a, b)).ofLp (i', v', a', b') = (ket (i, v, b, a)).ofLp (i', v', b', a')
  simp only [ket_apply, Prod.mk.injEq]
  refine if_congr ?_ rfl rfl
  tauto

private theorem fiberUnitary_ket {ι V W G : Type*} [Fintype ι] [Fintype V] [Fintype W] [Fintype G]
    [DecidableEq ι] [DecidableEq V] [DecidableEq W] [DecidableEq G]
    (F : G → ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W)
    (i : ι) (v : V) (w : W) (g : G) (i' : ι) (v' : V) (w' : W)
    (hF : F g (ket (i, v, w)) = ket (i', v', w')) :
    fiberUnitary F (ket (i, v, w, g)) = ket (i', v', w', g) := by
  ext ⟨j, u, y, g'⟩
  rw [fiberUnitary_apply]
  by_cases hg : g' = g
  · subst hg
    have hslice : (WithLp.toLp 2 fun p : ι × V × W ↦
        (ket (i, v, w, g')).ofLp (p.1, p.2.1, p.2.2, g')) = ket (i, v, w) := by
      ext ⟨a, b, c⟩; simp [ket_apply]
    rw [hslice, hF]; simp [ket_apply]
  · have hzero : (WithLp.toLp 2 fun p : ι × V × W ↦
        (ket (i, v, w, g)).ofLp (p.1, p.2.1, p.2.2, g')) = 0 := by
      ext ⟨a, b, c⟩; simp [ket_apply, hg]
    rw [hzero, map_zero]
    simp [ket_apply, hg]

/-- Exact action of `queryTableEntry` on a computational basis state at oracle index `(0, 0)`. -/
theorem eval_queryTableEntry_ket_zero {n M : ℕ} (hn : 0 < n) {G I : Type*} [Fintype G]
    [DecidableEq G] [Fintype I] [DecidableEq I]
    (slot : G → I) (addr : G → Fin n × Fin n) (A : Fin n × Fin n → Fin M)
    (v₀ : WeightBits M) (g : G) (tbl : I → WeightBits M) :
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    (queryTableEntry (M := M) slot addr).eval (weightOracleStep M) A
        (ket (zeroIdx, v₀, (g, tbl))) =
      ket (zeroIdx, v₀, (g,
        Function.update tbl (slot g) (tbl (slot g) + encodeWeight M (A (addr g))))) := by
  intro zeroIdx
  rw [queryTableEntry, QProg.eval_reindexWork, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply]
  have hsymm :
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (Equiv.prodCongr (.refl (Fin n × Fin n))
          (Equiv.prodCongr (.refl (WeightBits M)) (Equiv.prodComm (I → WeightBits M) G)))).symm
        (ket (zeroIdx, v₀, (g, tbl))) = ket (zeroIdx, v₀, (tbl, g)) := by
    rw [LinearIsometryEquiv.symm_apply_eq]
    exact (ket_prodComm_iso zeroIdx v₀ tbl g).symm
  rw [hsymm, QProg.eval_controlled]
  have hslot := QProg.eval_querySlot_ket_zero hn (funSlotEquiv (slot g)) (fun _ ↦ addr g) A v₀
    (tbl (slot g)) (fun q : { p : I // p ≠ slot g } ↦ tbl q.1)
  have hsymm_eq : (funSlotEquiv (slot g)).symm (tbl (slot g), fun q ↦ tbl q.1) = tbl :=
    (funSlotEquiv (slot g)).symm_apply_apply tbl
  have hupd_eq :
      (funSlotEquiv (slot g)).symm
        (tbl (slot g) + encodeWeight M (A (addr g)), fun q ↦ tbl q.1) =
        Function.update tbl (slot g) (tbl (slot g) + encodeWeight M (A (addr g))) := by
    funext p
    by_cases hp : p = slot g
    · subst hp; simp [funSlotEquiv]
    · simp [funSlotEquiv, hp]
  rw [hsymm_eq, hupd_eq] at hslot
  rw [fiberUnitary_ket _ zeroIdx v₀ tbl g zeroIdx v₀ _ hslot]
  exact ket_prodComm_iso zeroIdx v₀ _ g

/-- Sequential `k`-query table update applying `queryTableEntry (slot i) (addr i)` for
`i = 0, …, k - 1`. Uses exactly `k` oracle queries. -/
noncomputable def queryTableSeq {n M : ℕ} {G I : Type*} [Fintype G] [Fintype I] [DecidableEq I] :
    ∀ k : ℕ, (Fin k → G → I) → (Fin k → G → Fin n × Fin n) →
      QProg (Fin n × Fin n) (WeightBits M) (G × (I → WeightBits M))
  | 0, _, _ => QProg.ofUnitary (LinearIsometryEquiv.refl ℂ _)
  | k + 1, slot, addr =>
      (queryTableEntry (slot (Fin.last k)) (addr (Fin.last k))).comp
        (queryTableSeq k (fun i ↦ slot i.castSucc) (fun i ↦ addr i.castSucc))

@[simp] theorem queries_queryTableSeq {n M : ℕ} {G I : Type*} [Fintype G] [Fintype I]
    [DecidableEq I] (k : ℕ) (slot : Fin k → G → I) (addr : Fin k → G → Fin n × Fin n) :
    (queryTableSeq (M := M) k slot addr).queries = k := by
  induction k with
  | zero => simp [queryTableSeq]
  | succ k ih =>
    simp only [queryTableSeq, QProg.queries_comp, queries_queryTableEntry, ih]

/-- Classical fold of `k` bitwise-XOR table updates matching `queryTableSeq`. -/
def tableSeqUpdate {n M : ℕ} {G I : Type*} [DecidableEq I] (A : Fin n × Fin n → Fin M) (g : G) :
    ∀ k : ℕ, (Fin k → G → I) → (Fin k → G → Fin n × Fin n) → (I → WeightBits M) →
      (I → WeightBits M)
  | 0, _, _, tbl => tbl
  | k + 1, slot, addr, tbl =>
      let tbl' := tableSeqUpdate A g k (fun i ↦ slot i.castSucc) (fun i ↦ addr i.castSucc) tbl
      Function.update tbl' (slot (Fin.last k) g)
        (tbl' (slot (Fin.last k) g) + encodeWeight M (A (addr (Fin.last k) g)))

/-- Exact computational-basis action of `queryTableSeq` at oracle index `(0, 0)`. -/
theorem eval_queryTableSeq_ket_zero {n M : ℕ} (hn : 0 < n) {G I : Type*} [Fintype G]
    [DecidableEq G] [Fintype I] [DecidableEq I]
    (k : ℕ) (slot : Fin k → G → I) (addr : Fin k → G → Fin n × Fin n)
    (A : Fin n × Fin n → Fin M) (v₀ : WeightBits M) (g : G) (tbl : I → WeightBits M) :
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    (queryTableSeq (M := M) k slot addr).eval (weightOracleStep M) A
        (ket (zeroIdx, v₀, (g, tbl))) =
      ket (zeroIdx, v₀, (g, tableSeqUpdate A g k slot addr tbl)) := by
  intro zeroIdx
  induction k with
  | zero => simp [queryTableSeq, tableSeqUpdate]
  | succ k ih =>
    simp only [queryTableSeq, QProg.eval_comp, LinearIsometryEquiv.trans_apply, tableSeqUpdate]
    rw [ih (fun i ↦ slot i.castSucc) (fun i ↦ addr i.castSucc),
      eval_queryTableEntry_ket_zero hn]

/-- Closed-form coordinate evaluation of `tableSeqUpdate` when the `k` slots are injective. -/
theorem tableSeqUpdate_apply_of_injective {n M : ℕ} {G I : Type*} [DecidableEq I]
    (A : Fin n × Fin n → Fin M) (g : G) (k : ℕ)
    (slot : Fin k → G → I) (addr : Fin k → G → Fin n × Fin n)
    (hinj : Function.Injective (fun i : Fin k ↦ slot i g))
    (tbl : I → WeightBits M) (p : I) :
    tableSeqUpdate A g k slot addr tbl p =
      if h : ∃ i : Fin k, slot i g = p then
        tbl p + encodeWeight M (A (addr h.choose g))
      else tbl p := by
  induction k with
  | zero =>
    simp only [tableSeqUpdate]
    split_ifs with h
    · exact Fin.elim0 h.choose
    · rfl
  | succ k ih =>
    have hinj' : Function.Injective (fun i : Fin k ↦ slot i.castSucc g) := fun i j hij ↦
      Fin.castSucc_injective k (hinj hij)
    simp only [tableSeqUpdate]
    by_cases hlast : p = slot (Fin.last k) g
    · subst hlast
      rw [Function.update_self, ih (fun i ↦ slot i.castSucc) (fun i ↦ addr i.castSucc) hinj']
      have hnot : ¬ ∃ i : Fin k, slot i.castSucc g = slot (Fin.last k) g := by
        rintro ⟨i, hi⟩
        have := hinj hi
        exact Fin.castSucc_ne_last i this
      have hex : ∃ i : Fin (k + 1), slot i g = slot (Fin.last k) g := ⟨Fin.last k, rfl⟩
      simp only [hnot, ↓reduceDIte, hex]
      have hch : hex.choose = Fin.last k := hinj hex.choose_spec
      rw [hch]
    · rw [Function.update_of_ne hlast,
        ih (fun i ↦ slot i.castSucc) (fun i ↦ addr i.castSucc) hinj']
      by_cases hprev : ∃ i : Fin k, slot i.castSucc g = p
      · have hex : ∃ i : Fin (k + 1), slot i g = p := ⟨hprev.choose.castSucc, hprev.choose_spec⟩
        simp only [hprev, ↓reduceDIte, hex]
        have hch : hex.choose = hprev.choose.castSucc :=
          hinj (hex.choose_spec.trans hprev.choose_spec.symm)
        rw [hch]
      · have hnot : ¬ ∃ i : Fin (k + 1), slot i g = p := by
          rintro ⟨i, hi⟩
          refine Fin.lastCases ?_ (fun j ↦ ?_) i hi
          · intro hEq; exact hlast hEq.symm
          · intro hEq; exact hprev ⟨j, hEq⟩
        simp only [hprev, ↓reduceDIte, hnot]

/-! ### 2. Fixed-Size Subsets, Johnson Adjacency, and Ascending Submatrix Data -/

/-- Type of `k`-element subsets of `Fin n`. -/
abbrev SubsetCard (n k : ℕ) := { S : Finset (Fin n) // S.card = k }

/-- Two `r`-subsets `R, R' ⊆ Fin n` are adjacent in the Johnson graph `J(n, r)` iff
`|R \ R'| = 1` (equivalently `|R ∩ R'| = r - 1`). -/
@[expose] def JohnsonAdj {n r : ℕ} (R R' : SubsetCard n r) : Prop :=
  (R.val \ R'.val).card = 1

theorem johnsonAdj_iff {n r : ℕ} (R R' : SubsetCard n r) :
    JohnsonAdj R R' ↔ (R.val \ R'.val).card = 1 :=
  Iff.rfl

instance {n r : ℕ} : DecidableRel (@JohnsonAdj n r) :=
  fun R R' ↦ inferInstanceAs (Decidable ((R.val \ R'.val).card = 1))

theorem johnsonAdj_symm {n r : ℕ} {R R' : SubsetCard n r} (h : JohnsonAdj R R') :
    JohnsonAdj R' R := by
  unfold JohnsonAdj at h ⊢
  have h1 := Finset.card_sdiff_add_card_inter R.val R'.val
  have h2 := Finset.card_sdiff_add_card_inter R'.val R.val
  rw [Finset.inter_comm] at h2
  rw [R.prop] at h1; rw [R'.prop] at h2
  omega

/-- The unique vertex `x₁ ∈ R \ R'` removed in the Johnson edge `R → R'`. -/
def johnsonRemoved {n r : ℕ} (R R' : SubsetCard n r) (h : JohnsonAdj R R') : Fin n :=
  (R.val \ R'.val).min' (Finset.card_pos.mp (by rw [h]; decide))

/-- The unique vertex `x₁' ∈ R' \ R` added in the Johnson edge `R → R'`. -/
def johnsonAdded {n r : ℕ} (R R' : SubsetCard n r) (h : JohnsonAdj R R') : Fin n :=
  johnsonRemoved R' R (johnsonAdj_symm h)

private theorem sdiff_eq_singleton_johnsonRemoved {n r : ℕ} {R R' : SubsetCard n r}
    (h : JohnsonAdj R R') : R.val \ R'.val = {johnsonRemoved R R' h} := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
  have hmin : johnsonRemoved R R' h = x := by
    have hmem : johnsonRemoved R R' h ∈ R.val \ R'.val := Finset.min'_mem _ _
    rw [hx, Finset.mem_singleton] at hmem; exact hmem
  rw [hmin, hx]

theorem johnsonRemoved_mem {n r : ℕ} {R R' : SubsetCard n r} (h : JohnsonAdj R R') :
    johnsonRemoved R R' h ∈ R.val ∧ johnsonRemoved R R' h ∉ R'.val := by
  have hmem : johnsonRemoved R R' h ∈ R.val \ R'.val := Finset.min'_mem _ _
  exact Finset.mem_sdiff.mp hmem

theorem johnsonAdded_mem {n r : ℕ} {R R' : SubsetCard n r} (h : JohnsonAdj R R') :
    johnsonAdded R R' h ∈ R'.val ∧ johnsonAdded R R' h ∉ R.val :=
  johnsonRemoved_mem (johnsonAdj_symm h)

theorem johnsonAdj_insert_erase {n r : ℕ} {R R' : SubsetCard n r} (h : JohnsonAdj R R') :
    R'.val = insert (johnsonAdded R R' h) (R.val.erase (johnsonRemoved R R' h)) := by
  have hs1 := sdiff_eq_singleton_johnsonRemoved h
  have hs2 := sdiff_eq_singleton_johnsonRemoved (johnsonAdj_symm h)
  have hrm := johnsonRemoved_mem h
  have had := johnsonAdded_mem h
  ext v
  simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · intro hv
    by_cases hvr : v ∈ R.val
    · right
      refine ⟨?_, hvr⟩
      intro heq; subst heq; exact hrm.2 hv
    · left
      have : v ∈ R'.val \ R.val := Finset.mem_sdiff.mpr ⟨hv, hvr⟩
      rw [hs2, Finset.mem_singleton] at this; exact this
  · rintro (rfl | ⟨hne, hvr⟩)
    · exact had.1
    · by_contra hnot
      have : v ∈ R.val \ R'.val := Finset.mem_sdiff.mpr ⟨hvr, hnot⟩
      rw [hs1, Finset.mem_singleton] at this; exact hne this

/-- Ascending-order index of an element `v ∈ S` within `S : SubsetCard n k`. -/
def subsetIdx {n k : ℕ} (S : SubsetCard n k) (v : Fin n) (hv : v ∈ S.val) : Fin k :=
  (S.val.orderIsoOfFin S.prop).symm ⟨v, hv⟩

theorem orderEmb_subsetIdx {n k : ℕ} (S : SubsetCard n k) {v : Fin n} (hv : v ∈ S.val) :
    S.val.orderEmbOfFin S.prop (subsetIdx S v hv) = v := by
  have h := (S.val.orderIsoOfFin S.prop).apply_symm_apply ⟨v, hv⟩
  exact congrArg Subtype.val h

theorem subsetIdx_orderEmb {n k : ℕ} (S : SubsetCard n k) (i : Fin k) :
    subsetIdx S (S.val.orderEmbOfFin S.prop i) (Finset.orderEmbOfFin_mem S.val S.prop i) = i := by
  exact (S.val.orderIsoOfFin S.prop).symm_apply_apply i

/-- Flat `r₁ * r₂` table of `WeightBits M` (using `finProdFinEquiv` so `Fintype` and
`DecidableEq` are synthesized automatically). -/
abbrev L1DataMat (M r₁ r₂ : ℕ) := Fin (r₁ * r₂) → WeightBits M

/-- The `r₁ × r₂` submatrix `G_{R₁, R₂}` of encoded edge weights ordered ascending by elements
of `R₁` (rows) and `R₂` (columns) (`main.tex:433`). -/
@[expose] def dataMatrix {n M r₁ r₂ : ℕ} (G : WeightedGraph n M)
    (R₁ : SubsetCard n r₁) (R₂ : SubsetCard n r₂) : L1DataMat M r₁ r₂ :=
  fun q ↦
    let p := finProdFinEquiv.symm q
    encodeWeight M (G.weight (R₁.val.orderEmbOfFin R₁.prop p.1,
      R₂.val.orderEmbOfFin R₂.prop p.2))

theorem dataMatrix_apply {n M r₁ r₂ : ℕ} (G : WeightedGraph n M)
    (R₁ : SubsetCard n r₁) (R₂ : SubsetCard n r₂) (q : Fin (r₁ * r₂)) :
    dataMatrix G R₁ R₂ q =
      encodeWeight M (G.weight (R₁.val.orderEmbOfFin R₁.prop (finProdFinEquiv.symm q).1,
        R₂.val.orderEmbOfFin R₂.prop (finProdFinEquiv.symm q).2)) := rfl

theorem dataMatrix_finProdFinEquiv {n M r₁ r₂ : ℕ} (G : WeightedGraph n M)
    (R₁ : SubsetCard n r₁) (R₂ : SubsetCard n r₂) (i : Fin r₁) (j : Fin r₂) :
    dataMatrix G R₁ R₂ (finProdFinEquiv (i, j)) =
      encodeWeight M (G.weight (R₁.val.orderEmbOfFin R₁.prop i,
        R₂.val.orderEmbOfFin R₂.prop j)) := by
  simp [dataMatrix]

/-- Control triple `(R₁', R₁, R₂)` for Lemma 5 (`lem:layer_1_update`). -/
@[ext] structure L1UpdateCtrl (n r₁ r₂ : ℕ) where
  /-- Adjacent target `r₁`-subset `R₁'`. -/
  R₁' : SubsetCard n r₁
  /-- Current `r₁`-subset `R₁`. -/
  R₁ : SubsetCard n r₁
  /-- Disjoint `r₂`-subset `R₂`. -/
  R₂ : SubsetCard n r₂
  deriving DecidableEq

/-- Equivalence between `L1UpdateCtrl` and nested triples (for `Fintype`). -/
def L1UpdateCtrl.equivProd (n r₁ r₂ : ℕ) :
    L1UpdateCtrl n r₁ r₂ ≃ SubsetCard n r₁ × SubsetCard n r₁ × SubsetCard n r₂ where
  toFun g := (g.R₁', g.R₁, g.R₂)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

instance (n r₁ r₂ : ℕ) : Fintype (L1UpdateCtrl n r₁ r₂) :=
  Fintype.ofEquiv _ (L1UpdateCtrl.equivProd n r₁ r₂).symm

/-- Workspace register `(R₁', R₁, R₂, G_{R₁, R₂})` for Lemma 5 (`lem:layer_1_update`). -/
abbrev L1UpdateWork (n M r₁ r₂ : ℕ) :=
  L1UpdateCtrl n r₁ r₂ × L1DataMat M r₁ r₂

/-- The quantum state `|R₁'⟩ |R₁⟩ |D(R₁)⟩` (`main.tex:431, 758`) at oracle index `(0, 0)` and
answer register `0`. -/
@[expose] noncomputable def layer1DataState {n M r₁ r₂ : ℕ} (hn : 0 < n) (G : WeightedGraph n M)
    (R₁' R₁ : SubsetCard n r₁) :
    ValueState (Fin n × Fin n) (WeightBits M) (L1UpdateWork n M r₁ r₂) :=
  let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  let valid : Finset (SubsetCard n r₂) := Finset.univ.filter fun R₂ ↦ Disjoint R₂.val R₁.val
  ((Real.sqrt (valid.card : ℝ) : ℂ)⁻¹) •
    ∑ R₂ ∈ valid, ket (zeroIdx, (0 : WeightBits M), (⟨R₁', R₁, R₂⟩, dataMatrix G R₁ R₂))

theorem map_layer1DataState {n M r₁ r₂ : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (hn : 0 < n) (G : WeightedGraph n M) (R₁' R₁ : SubsetCard n r₁)
    (f : ValueState (Fin n × Fin n) (WeightBits M) (L1UpdateWork n M r₁ r₂) →ₗ[ℂ] E) :
    let valid : Finset (SubsetCard n r₂) := Finset.univ.filter fun R₂ ↦ Disjoint R₂.val R₁.val
    f (layer1DataState hn G R₁' R₁) = ((Real.sqrt (valid.card : ℝ) : ℂ)⁻¹) •
      ∑ R₂ ∈ valid, f (ket ((⟨0, hn⟩, ⟨0, hn⟩), (0 : WeightBits M),
        (⟨R₁', R₁, R₂⟩, dataMatrix G R₁ R₂))) := by
  dsimp only; rw [layer1DataState, map_smul, map_sum]

/-! ### 3. Explicit Construction of `U_{1,1}` (`2 r₁` queries) and `U_{1,2}` (`2 r₂` queries) -/

/-- Swap two distinct elements `a ∉ S, b ∈ S` inside a `k`-subset `S`. -/
def swapSubset {n k : ℕ} (S : SubsetCard n k) (a b : Fin n) (ha : a ∉ S.val) (hb : b ∈ S.val) :
    SubsetCard n k :=
  ⟨insert a (S.val.erase b), by
    have hna : a ∉ S.val.erase b := fun h ↦ ha (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hna, Finset.card_erase_of_mem hb, S.prop]
    have hpos : 0 < k := S.prop ▸ Finset.card_pos.mpr ⟨b, hb⟩
    omega⟩

/-- Map each ascending index `j'` of `S₂` back to its corresponding index in `S₁`, when
`S₂ = insert a (S₁.erase b)` (`a ∉ S₁, b ∈ S₁`), routing the new element `a` to the slot of `b`. -/
def idxTransfer {n k : ℕ} (S₁ S₂ : SubsetCard n k) (a b : Fin n)
    (h : S₂.val = insert a (S₁.val.erase b)) (hb : b ∈ S₁.val) (j' : Fin k) : Fin k :=
  let v := S₂.val.orderEmbOfFin S₂.prop j'
  if hv : v = a then subsetIdx S₁ b hb
  else subsetIdx S₁ v (by
    have hmem : v ∈ insert a (S₁.val.erase b) := h ▸ Finset.orderEmbOfFin_mem S₂.val S₂.prop j'
    rcases Finset.mem_insert.mp hmem with rfl | h2
    · exact absurd rfl hv
    · exact Finset.mem_of_mem_erase h2)

private theorem idxTransfer_apply_orderEmb {n k : ℕ} (S₁ S₂ : SubsetCard n k) (a b : Fin n)
    (h : S₂.val = insert a (S₁.val.erase b)) (hb : b ∈ S₁.val) (j' : Fin k) :
    S₁.val.orderEmbOfFin S₁.prop (idxTransfer S₁ S₂ a b h hb j') =
      if S₂.val.orderEmbOfFin S₂.prop j' = a then b else S₂.val.orderEmbOfFin S₂.prop j' := by
  unfold idxTransfer
  dsimp only
  split_ifs with hv
  · exact orderEmb_subsetIdx S₁ hb
  · exact orderEmb_subsetIdx S₁ _

private theorem idxTransfer_left_inv {n k : ℕ} (S₁ S₂ : SubsetCard n k) (a b : Fin n)
    (ha : a ∉ S₁.val) (hb : b ∈ S₁.val) (h : S₂.val = insert a (S₁.val.erase b)) :
    have _hb₂ : b ∉ S₂.val := by
      rw [h]; simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      exact ⟨fun heq ↦ ha (heq ▸ hb), fun heq _ ↦ heq rfl⟩
    have ha₂ : a ∈ S₂.val := by rw [h]; exact Finset.mem_insert_self a _
    have h' : S₁.val = insert b (S₂.val.erase a) := by
      rw [h, Finset.erase_insert (fun hx ↦ ha (Finset.mem_of_mem_erase hx)),
        Finset.insert_erase hb]
    ∀ j : Fin k, idxTransfer S₁ S₂ a b h hb (idxTransfer S₂ S₁ b a h' ha₂ j) = j := by
  intro _hb₂ ha₂ h' j
  apply (S₁.val.orderEmbOfFin S₁.prop).injective
  rw [idxTransfer_apply_orderEmb, idxTransfer_apply_orderEmb]
  set v := S₁.val.orderEmbOfFin S₁.prop j
  have hv_mem : v ∈ S₁.val := Finset.orderEmbOfFin_mem S₁.val S₁.prop j
  have hv_ne_a : v ≠ a := fun heq ↦ ha (heq ▸ hv_mem)
  by_cases hvb : v = b
  · simp [hvb]
  · simp [hvb, hv_ne_a]

private theorem swapSubset_invol {n k : ℕ} (S : SubsetCard n k) (a b : Fin n)
    (ha : a ∉ S.val) (hb : b ∈ S.val) :
    have hb' : b ∉ (swapSubset S a b ha hb).val := by
      simp only [swapSubset, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      exact ⟨fun h ↦ ha (h ▸ hb), fun h _ ↦ h rfl⟩
    have ha' : a ∈ (swapSubset S a b ha hb).val := Finset.mem_insert_self a _
    swapSubset (swapSubset S a b ha hb) b a hb' ha' = S := by
  intro hb' ha'
  apply Subtype.ext
  change insert b ((insert a (S.val.erase b)).erase a) = S.val
  rw [Finset.erase_insert (fun h ↦ ha (Finset.mem_of_mem_erase h)), Finset.insert_erase hb]

theorem swapSubset_val {n k : ℕ} (S : SubsetCard n k) (a b : Fin n)
    (ha : a ∉ S.val) (hb : b ∈ S.val) :
    (swapSubset S a b ha hb).val = insert a (S.val.erase b) := by
  unfold swapSubset; rfl

private theorem idxTransfer_congr {n k : ℕ} {S₁ S₂ S₃ : SubsetCard n k} (hEq : S₂ = S₃)
    (a b : Fin n) (h₂ : S₂.val = insert a (S₁.val.erase b)) (hb : b ∈ S₁.val) (j : Fin k) :
    idxTransfer S₁ S₂ a b h₂ hb j = idxTransfer S₁ S₃ a b (hEq ▸ h₂) hb j := by
  subst hEq; rfl

/-- Auxiliary involution on `(R₂, mat)` for `U_{1,1}` when `R₁, R₁'` are adjacent:
swaps `x₁' ↔ x₁` inside `R₂` (when exactly one is in `R₂`) and permutes columns of `mat`
correspondingly so ascending order is restored. -/
def u11SortPerm {n M r₁ r₂ : ℕ} (R₁' R₁ : SubsetCard n r₁) :
    Equiv.Perm (SubsetCard n r₂ × L1DataMat M r₁ r₂) :=
  if hadj : JohnsonAdj R₁ R₁' then
    let x₁ := johnsonRemoved R₁ R₁' hadj
    let x₁' := johnsonAdded R₁ R₁' hadj
    let step : SubsetCard n r₂ × L1DataMat M r₁ r₂ →
        SubsetCard n r₂ × L1DataMat M r₁ r₂ := fun ⟨R₂, mat⟩ ↦
      if h1 : x₁' ∈ R₂.val ∧ x₁ ∉ R₂.val then
        let R₂' := swapSubset R₂ x₁ x₁' h1.2 h1.1
        (R₂', fun q ↦
          let p := finProdFinEquiv.symm q
          mat (finProdFinEquiv (p.1,
            idxTransfer R₂ R₂' x₁ x₁' (swapSubset_val R₂ x₁ x₁' h1.2 h1.1) h1.1 p.2)))
      else if h2 : x₁ ∈ R₂.val ∧ x₁' ∉ R₂.val then
        let R₂' := swapSubset R₂ x₁' x₁ h2.2 h2.1
        (R₂', fun q ↦
          let p := finProdFinEquiv.symm q
          mat (finProdFinEquiv (p.1,
            idxTransfer R₂ R₂' x₁' x₁ (swapSubset_val R₂ x₁' x₁ h2.2 h2.1) h2.1 p.2)))
      else (R₂, mat)
    have hstep_invol : ∀ p, step (step p) = p := fun ⟨R₂, mat⟩ ↦ by
      by_cases h1 : x₁' ∈ R₂.val ∧ x₁ ∉ R₂.val
      · have hfirst : step (R₂, mat) =
            (swapSubset R₂ x₁ x₁' h1.2 h1.1, fun q ↦
              let p := finProdFinEquiv.symm q
              mat (finProdFinEquiv (p.1,
                idxTransfer R₂ (swapSubset R₂ x₁ x₁' h1.2 h1.1) x₁ x₁'
                  (swapSubset_val R₂ x₁ x₁' h1.2 h1.1) h1.1 p.2))) := by
          dsimp only [step]; rw [dite_eq_left_of_eq_true (eq_true h1)]
        rw [hfirst]
        set R₂' := swapSubset R₂ x₁ x₁' h1.2 h1.1
        have hnot1 : ¬ (x₁' ∈ R₂'.val ∧ x₁ ∉ R₂'.val) := fun hc ↦ hc.2 (Finset.mem_insert_self x₁ _)
        have h2 : x₁ ∈ R₂'.val ∧ x₁' ∉ R₂'.val := by
          refine ⟨Finset.mem_insert_self x₁ _, ?_⟩
          simp only [R₂', swapSubset, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
          exact ⟨fun heq ↦ h1.2 (heq ▸ h1.1), fun heq _ ↦ heq rfl⟩
        dsimp only [step]
        rw [dite_eq_right_of_eq_false (eq_false hnot1), dite_eq_left_of_eq_true (eq_true h2)]
        have hEqS : swapSubset R₂' x₁' x₁ h2.2 h2.1 = R₂ :=
          swapSubset_invol R₂ x₁ x₁' h1.2 h1.1
        refine Prod.ext hEqS ?_
        funext q
        simp only [Equiv.symm_apply_apply]
        have htr := idxTransfer_congr hEqS x₁' x₁
          (swapSubset_val R₂' x₁' x₁ h2.2 h2.1) h2.1 (finProdFinEquiv.symm q).2
        rw [htr, idxTransfer_left_inv R₂ R₂' x₁ x₁' h1.2 h1.1
          (swapSubset_val R₂ x₁ x₁' h1.2 h1.1), Prod.mk.eta, Equiv.apply_symm_apply]
      · by_cases h2 : x₁ ∈ R₂.val ∧ x₁' ∉ R₂.val
        · have hfirst : step (R₂, mat) =
              (swapSubset R₂ x₁' x₁ h2.2 h2.1, fun q ↦
                let p := finProdFinEquiv.symm q
                mat (finProdFinEquiv (p.1,
                  idxTransfer R₂ (swapSubset R₂ x₁' x₁ h2.2 h2.1) x₁' x₁
                    (swapSubset_val R₂ x₁' x₁ h2.2 h2.1) h2.1 p.2))) := by
            dsimp only [step]
            rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
          rw [hfirst]
          set R₂' := swapSubset R₂ x₁' x₁ h2.2 h2.1
          have h1' : x₁' ∈ R₂'.val ∧ x₁ ∉ R₂'.val := by
            refine ⟨Finset.mem_insert_self x₁' _, ?_⟩
            simp only [R₂', swapSubset, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
            exact ⟨fun heq ↦ h2.2 (heq ▸ h2.1), fun heq _ ↦ heq rfl⟩
          dsimp only [step]; rw [dite_eq_left_of_eq_true (eq_true h1')]
          have hEqS : swapSubset R₂' x₁ x₁' h1'.2 h1'.1 = R₂ :=
            swapSubset_invol R₂ x₁' x₁ h2.2 h2.1
          refine Prod.ext hEqS ?_
          funext q
          simp only [Equiv.symm_apply_apply]
          have htr := idxTransfer_congr hEqS x₁ x₁'
            (swapSubset_val R₂' x₁ x₁' h1'.2 h1'.1) h1'.1 (finProdFinEquiv.symm q).2
          rw [htr, idxTransfer_left_inv R₂ R₂' x₁' x₁ h2.2 h2.1
            (swapSubset_val R₂ x₁' x₁ h2.2 h2.1), Prod.mk.eta, Equiv.apply_symm_apply]
        · dsimp only [step]
          rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2),
            dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
    { toFun := step, invFun := step, left_inv := hstep_invol, right_inv := hstep_invol }
  else Equiv.refl _

/-- Row-sorting bijection on `mat` for `U_{1,2}` when `R₁, R₁'` are adjacent:
maps row `i'` of `R₁'` to its source row in `R₁` (with `x₁'` reading from the updated row `x₁`). -/
def u12RowEquiv {n r₁ : ℕ} (R₁' R₁ : SubsetCard n r₁) : Fin r₁ ≃ Fin r₁ :=
  if hadj : JohnsonAdj R₁ R₁' then
    let x₁ := johnsonRemoved R₁ R₁' hadj
    let x₁' := johnsonAdded R₁ R₁' hadj
    have hrm := johnsonRemoved_mem hadj
    have had := johnsonAdded_mem hadj
    have h1 : R₁'.val = insert x₁' (R₁.val.erase x₁) := johnsonAdj_insert_erase hadj
    have h2 : R₁.val = insert x₁ (R₁'.val.erase x₁') := by
      rw [h1, Finset.erase_insert (fun hx ↦ had.2 (Finset.mem_of_mem_erase hx)),
        Finset.insert_erase hrm.1]
    { toFun := idxTransfer R₁ R₁' x₁' x₁ h1 hrm.1
      invFun := idxTransfer R₁' R₁ x₁ x₁' h2 had.1
      left_inv := idxTransfer_left_inv R₁' R₁ x₁ x₁' hrm.2 had.1 h2
      right_inv := idxTransfer_left_inv R₁ R₁' x₁' x₁ had.2 hrm.1 h1 }
  else Equiv.refl _

private noncomputable def liftWorkPerm {n M r₁ r₂ : ℕ}
    (σ : Equiv.Perm (L1UpdateWork n M r₁ r₂)) :
    ValueState (Fin n × Fin n) (WeightBits M) (L1UpdateWork n M r₁ r₂) ≃ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) (L1UpdateWork n M r₁ r₂) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.prodCongr (.refl (Fin n × Fin n)) (Equiv.prodCongr (.refl (WeightBits M)) σ))

private theorem liftWorkPerm_ket {n M r₁ r₂ : ℕ}
    (σ : Equiv.Perm (L1UpdateWork n M r₁ r₂))
    (i : Fin n × Fin n) (v : WeightBits M) (w : L1UpdateWork n M r₁ r₂) :
    liftWorkPerm σ (ket (i, v, w)) = ket (i, v, σ w) := by
  ext ⟨i', v', w'⟩
  change (ket (i, v, w)).ofLp (i', v', σ.symm w') = (ket (i, v, σ w)).ofLp (i', v', w')
  simp only [ket_apply, Prod.mk.injEq]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨rfl, rfl, h⟩; exact ⟨rfl, rfl, by rw [← h, Equiv.apply_symm_apply]⟩
  · rintro ⟨rfl, rfl, h⟩; exact ⟨rfl, rfl, by rw [h, Equiv.symm_apply_apply]⟩

/-- First half `U_{1,1}` of Lemma 5 (`2 * r₁` queries, `main.tex:759, 762-766`):
updates `R₂` and column `x₁'` to `R₂'` and column `x₁` whenever `x₁' ∈ R₂`, then restores
ascending column order. -/
noncomputable def layer1UpdateU11 {n M r₁ r₂ : ℕ} (hn : 0 < n) (hr₂ : 0 < r₂) :
    QProg (Fin n × Fin n) (WeightBits M) (L1UpdateWork n M r₁ r₂) :=
  let zeroEdge : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  let slot : Fin r₁ → L1UpdateCtrl n r₁ r₂ → Fin (r₁ * r₂) :=
    fun i g ↦
      if hadj : JohnsonAdj g.R₁ g.R₁' then
        let x₁' := johnsonAdded g.R₁ g.R₁' hadj
        if hx : x₁' ∈ g.R₂.val then finProdFinEquiv (i, subsetIdx g.R₂ x₁' hx)
        else finProdFinEquiv (i, ⟨0, hr₂⟩)
      else finProdFinEquiv (i, ⟨0, hr₂⟩)
  let addrClear : Fin r₁ → L1UpdateCtrl n r₁ r₂ → Fin n × Fin n :=
    fun i g ↦
      if hadj : JohnsonAdj g.R₁ g.R₁' then
        let x₁' := johnsonAdded g.R₁ g.R₁' hadj
        if x₁' ∈ g.R₂.val then (g.R₁.val.orderEmbOfFin g.R₁.prop i, x₁') else zeroEdge
      else zeroEdge
  let addrWrite : Fin r₁ → L1UpdateCtrl n r₁ r₂ → Fin n × Fin n :=
    fun i g ↦
      if hadj : JohnsonAdj g.R₁ g.R₁' then
        let x₁ := johnsonRemoved g.R₁ g.R₁' hadj
        let x₁' := johnsonAdded g.R₁ g.R₁' hadj
        if x₁' ∈ g.R₂.val then (g.R₁.val.orderEmbOfFin g.R₁.prop i, x₁) else zeroEdge
      else zeroEdge
  let sortPerm : Equiv.Perm (L1UpdateWork n M r₁ r₂) :=
    { toFun := fun ⟨g, mat⟩ ↦
        let p := u11SortPerm g.R₁' g.R₁ (g.R₂, mat)
        (⟨g.R₁', g.R₁, p.1⟩, p.2)
      invFun := fun ⟨g, mat⟩ ↦
        let p := (u11SortPerm g.R₁' g.R₁).symm (g.R₂, mat)
        (⟨g.R₁', g.R₁, p.1⟩, p.2)
      left_inv := fun ⟨⟨R₁', R₁, R₂⟩, mat⟩ ↦ by simp
      right_inv := fun ⟨⟨R₁', R₁, R₂⟩, mat⟩ ↦ by simp }
  (QProg.ofUnitary (liftWorkPerm sortPerm)).comp
    ((queryTableSeq r₁ slot addrWrite).comp (queryTableSeq r₁ slot addrClear))

@[simp] theorem queries_layer1UpdateU11 {n M r₁ r₂ : ℕ} (hn : 0 < n) (hr₂ : 0 < r₂) :
    (layer1UpdateU11 (M := M) (r₁ := r₁) hn hr₂).queries = 2 * r₁ := by
  simp only [layer1UpdateU11, QProg.queries_comp, QProg.queries_ofUnitary, queries_queryTableSeq]
  ring

/-- Second half `U_{1,2}` of Lemma 5 (`2 * r₂` queries, `main.tex:760, 768-770`):
replaces row `x₁` with row `x₁'` and permutes the `r₁` rows back into ascending order of `R₁'`. -/
noncomputable def layer1UpdateU12 {n M r₁ r₂ : ℕ} (hn : 0 < n) (hr₁ : 0 < r₁) :
    QProg (Fin n × Fin n) (WeightBits M) (L1UpdateWork n M r₁ r₂) :=
  let zeroEdge : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  let slot : Fin r₂ → L1UpdateCtrl n r₁ r₂ → Fin (r₁ * r₂) :=
    fun j g ↦
      if hadj : JohnsonAdj g.R₁ g.R₁' then
        finProdFinEquiv
          (subsetIdx g.R₁ (johnsonRemoved g.R₁ g.R₁' hadj) (johnsonRemoved_mem hadj).1, j)
      else finProdFinEquiv (⟨0, hr₁⟩, j)
  let addrClear : Fin r₂ → L1UpdateCtrl n r₁ r₂ → Fin n × Fin n :=
    fun j g ↦
      if hadj : JohnsonAdj g.R₁ g.R₁' then
        (johnsonRemoved g.R₁ g.R₁' hadj, g.R₂.val.orderEmbOfFin g.R₂.prop j)
      else zeroEdge
  let addrWrite : Fin r₂ → L1UpdateCtrl n r₁ r₂ → Fin n × Fin n :=
    fun j g ↦
      if hadj : JohnsonAdj g.R₁ g.R₁' then
        (johnsonAdded g.R₁ g.R₁' hadj, g.R₂.val.orderEmbOfFin g.R₂.prop j)
      else zeroEdge
  let sortPerm : Equiv.Perm (L1UpdateWork n M r₁ r₂) :=
    { toFun := fun ⟨g, mat⟩ ↦
        (g, fun q ↦
          let p := finProdFinEquiv.symm q
          mat (finProdFinEquiv (u12RowEquiv g.R₁' g.R₁ p.1, p.2)))
      invFun := fun ⟨g, mat⟩ ↦
        (g, fun q ↦
          let p := finProdFinEquiv.symm q
          mat (finProdFinEquiv ((u12RowEquiv g.R₁' g.R₁).symm p.1, p.2)))
      left_inv := fun ⟨g, mat⟩ ↦ by
        refine Prod.ext rfl ?_; funext q
        simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun ⟨g, mat⟩ ↦ by
        refine Prod.ext rfl ?_; funext q
        simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Prod.mk.eta] }
  (QProg.ofUnitary (liftWorkPerm sortPerm)).comp
    ((queryTableSeq r₂ slot addrWrite).comp (queryTableSeq r₂ slot addrClear))

@[simp] theorem queries_layer1UpdateU12 {n M r₁ r₂ : ℕ} (hn : 0 < n) (hr₁ : 0 < r₁) :
    (layer1UpdateU12 (M := M) (r₂ := r₂) hn hr₁).queries = 2 * r₂ := by
  simp only [layer1UpdateU12, QProg.queries_comp, QProg.queries_ofUnitary, queries_queryTableSeq]
  ring

/-- The complete Layer-1 `Data` update program `U_{1,2} ∘ U_{1,1}` (`main.tex:752-778`),
using exactly `2 * (r₁ + r₂)` oracle queries. -/
noncomputable def layer1DataUpdate {n M r₁ r₂ : ℕ} (hn : 0 < n) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    QProg (Fin n × Fin n) (WeightBits M) (L1UpdateWork n M r₁ r₂) :=
  (layer1UpdateU12 hn hr₁).comp (layer1UpdateU11 hn hr₂)

@[simp] theorem queries_layer1DataUpdate {n M r₁ r₂ : ℕ} (hn : 0 < n) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) :
    (layer1DataUpdate (M := M) hn hr₁ hr₂).queries = 2 * (r₁ + r₂) := by
  simp only [layer1DataUpdate, QProg.queries_comp, queries_layer1UpdateU11, queries_layer1UpdateU12]
  ring

/-! ### 4. Proof of Lemma 5 (`lem:layer_1_update`, `main.tex:752-778`) -/

/-- Exact action of `U_{1,1}` on a single computational basis state `|(R₁', R₁, R₂, G_{R₁,R₂})⟩`
with `R₁, R₁'` adjacent and `R₂ ∩ R₁ = ∅`. -/
private theorem eval_u11_basis {n M r₁ r₂ : ℕ} (hn : 0 < n) (hr₂ : 0 < r₂)
    (G : WeightedGraph n M) {R₁' R₁ : SubsetCard n r₁} (hadj : JohnsonAdj R₁ R₁')
    (R₂ : SubsetCard n r₂) (hdisj : Disjoint R₂.val R₁.val) :
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    let x₁ := johnsonRemoved R₁ R₁' hadj
    let x₁' := johnsonAdded R₁ R₁' hadj
    have hx₁_not : x₁ ∉ R₂.val :=
      Finset.disjoint_left.mp hdisj.symm (johnsonRemoved_mem hadj).1
    let R₂' : SubsetCard n r₂ :=
      if hx : x₁' ∈ R₂.val then swapSubset R₂ x₁ x₁' hx₁_not hx else R₂
    (layer1UpdateU11 (M := M) hn hr₂).eval (weightOracleStep M) G.weight
        (ket (zeroIdx, (0 : WeightBits M), (⟨R₁', R₁, R₂⟩, dataMatrix G R₁ R₂))) =
      ket (zeroIdx, (0 : WeightBits M), (⟨R₁', R₁, R₂'⟩, dataMatrix G R₁ R₂')) := by
  intro zeroIdx x₁ x₁' hx₁_not R₂'
  simp only [layer1UpdateU11, QProg.eval_comp, QProg.eval_ofUnitary,
    LinearIsometryEquiv.trans_apply]
  rw [eval_queryTableSeq_ket_zero hn, eval_queryTableSeq_ket_zero hn, liftWorkPerm_ket]
  set g : L1UpdateCtrl n r₁ r₂ := ⟨R₁', R₁, R₂⟩
  set slot11 : Fin r₁ → L1UpdateCtrl n r₁ r₂ → Fin (r₁ * r₂) := fun i g' ↦
    if hadj' : JohnsonAdj g'.R₁ g'.R₁' then
      let y := johnsonAdded g'.R₁ g'.R₁' hadj'
      if hx : y ∈ g'.R₂.val then finProdFinEquiv (i, subsetIdx g'.R₂ y hx)
      else finProdFinEquiv (i, ⟨0, hr₂⟩)
    else finProdFinEquiv (i, ⟨0, hr₂⟩)
  set addrClear11 : Fin r₁ → L1UpdateCtrl n r₁ r₂ → Fin n × Fin n := fun i g' ↦
    if hadj' : JohnsonAdj g'.R₁ g'.R₁' then
      let y := johnsonAdded g'.R₁ g'.R₁' hadj'
      if y ∈ g'.R₂.val then (g'.R₁.val.orderEmbOfFin g'.R₁.prop i, y) else zeroIdx
    else zeroIdx
  set addrWrite11 : Fin r₁ → L1UpdateCtrl n r₁ r₂ → Fin n × Fin n := fun i g' ↦
    if hadj' : JohnsonAdj g'.R₁ g'.R₁' then
      let x := johnsonRemoved g'.R₁ g'.R₁' hadj'
      let y := johnsonAdded g'.R₁ g'.R₁' hadj'
      if y ∈ g'.R₂.val then (g'.R₁.val.orderEmbOfFin g'.R₁.prop i, x) else zeroIdx
    else zeroIdx
  have hinj : Function.Injective (fun i : Fin r₁ ↦ slot11 i g) := by
    intro i₁ i₂ hEq
    by_cases hx : x₁' ∈ R₂.val <;>
      · simp only [slot11, g, hadj, ↓reduceDIte, x₁', hx] at hEq
        exact (Prod.mk.inj (finProdFinEquiv.injective hEq)).1
  by_cases hx : x₁' ∈ R₂.val
  · have hstep : ∀ q : Fin (r₁ * r₂),
        tableSeqUpdate G.weight g r₁ slot11 addrWrite11
          (tableSeqUpdate G.weight g r₁ slot11 addrClear11 (dataMatrix G R₁ R₂)) q =
        let p := finProdFinEquiv.symm q
        if p.2 = subsetIdx R₂ x₁' hx then
          encodeWeight M (G.weight (R₁.val.orderEmbOfFin R₁.prop p.1, x₁))
        else dataMatrix G R₁ R₂ q := fun q ↦ by
      rw [tableSeqUpdate_apply_of_injective G.weight g r₁ slot11 addrWrite11 hinj,
        tableSeqUpdate_apply_of_injective G.weight g r₁ slot11 addrClear11 hinj]
      set p := finProdFinEquiv.symm q
      have hq : q = finProdFinEquiv p := (Equiv.apply_symm_apply finProdFinEquiv q).symm
      by_cases hj : p.2 = subsetIdx R₂ x₁' hx
      · have hex : ∃ i' : Fin r₁, slot11 i' g = q := by
          refine ⟨p.1, ?_⟩
          rw [hq]
          simp only [slot11, g, hadj, ↓reduceDIte, x₁', hx]
          exact congrArg finProdFinEquiv (Prod.ext rfl hj.symm)
        simp only [hex, ↓reduceDIte, hj, ↓reduceIte]
        have hch : hex.choose = p.1 := by
          have hspec : slot11 hex.choose g = finProdFinEquiv p := hex.choose_spec.trans hq
          dsimp only [slot11, g] at hspec
          rw [dite_eq_left_of_eq_true (eq_true hadj)] at hspec
          rw [dite_eq_left_of_eq_true (eq_true hx)] at hspec
          exact (Prod.mk.inj (finProdFinEquiv.injective hspec)).1
        rw [hch]
        simp only [addrClear11, addrWrite11, g, hadj, ↓reduceDIte, x₁, x₁', hx, ↓reduceIte,
          dataMatrix, p, hj, orderEmb_subsetIdx R₂ hx]
        rw [weightBits_add_self, zero_add]
      · have hnot : ¬ ∃ i' : Fin r₁, slot11 i' g = q := by
          rintro ⟨i', hi'⟩
          rw [hq] at hi'
          simp only [slot11, g, hadj, ↓reduceDIte, x₁', hx] at hi'
          exact hj (Prod.mk.inj (finProdFinEquiv.injective hi')).2.symm
        simp only [hnot, ↓reduceDIte, hj, ↓reduceIte]
    congr 1; refine Prod.ext rfl (Prod.ext rfl ?_)
    have hsort : u11SortPerm R₁' R₁ (R₂, tableSeqUpdate G.weight g r₁ slot11 addrWrite11
        (tableSeqUpdate G.weight g r₁ slot11 addrClear11 (dataMatrix G R₁ R₂))) =
        (R₂', dataMatrix G R₁ R₂') := by
      have h1 : x₁' ∈ R₂.val ∧ x₁ ∉ R₂.val := ⟨hx, hx₁_not⟩
      dsimp only [u11SortPerm]
      rw [dite_eq_left_of_eq_true (eq_true hadj)]
      dsimp only [Equiv.coe_fn_mk]
      rw [dite_eq_left_of_eq_true (eq_true h1)]
      have hR2' : R₂' = swapSubset R₂ x₁ x₁' hx₁_not hx := by
        dsimp only [R₂']; rw [dite_eq_left_of_eq_true (eq_true hx)]
      rw [hR2']
      refine Prod.ext rfl ?_
      funext q
      dsimp only
      set p := finProdFinEquiv.symm q
      rw [hstep (finProdFinEquiv (p.1,
        idxTransfer R₂ (swapSubset R₂ x₁ x₁' hx₁_not hx) x₁ x₁'
          (swapSubset_val R₂ x₁ x₁' hx₁_not hx) hx p.2))]
      simp only [Equiv.symm_apply_apply]
      have hord := idxTransfer_apply_orderEmb R₂ (swapSubset R₂ x₁ x₁' hx₁_not hx) x₁ x₁'
        (swapSubset_val R₂ x₁ x₁' hx₁_not hx) hx p.2
      by_cases hv : (swapSubset R₂ x₁ x₁' hx₁_not hx).val.orderEmbOfFin
          (swapSubset R₂ x₁ x₁' hx₁_not hx).prop p.2 = x₁
      · have hidx : idxTransfer R₂ (swapSubset R₂ x₁ x₁' hx₁_not hx) x₁ x₁'
            (swapSubset_val R₂ x₁ x₁' hx₁_not hx) hx p.2 =
            subsetIdx R₂ x₁' hx := by
          unfold idxTransfer; simp [hv]
        simp only [hidx, ↓reduceIte, dataMatrix, p, hv]
      · have hidx_ne : idxTransfer R₂ (swapSubset R₂ x₁ x₁' hx₁_not hx) x₁ x₁'
            (swapSubset_val R₂ x₁ x₁' hx₁_not hx) hx p.2 ≠
            subsetIdx R₂ x₁' hx := by
          intro hEq
          have := congrArg (R₂.val.orderEmbOfFin R₂.prop) hEq
          rw [hord, orderEmb_subsetIdx R₂ hx] at this
          simp only [hv, ↓reduceIte] at this
          have hmem := Finset.orderEmbOfFin_mem (swapSubset R₂ x₁ x₁' hx₁_not hx).val
            (swapSubset R₂ x₁ x₁' hx₁_not hx).prop p.2
          rw [this] at hmem
          simp only [swapSubset, Finset.mem_insert, Finset.mem_erase] at hmem
          rcases hmem with heq | ⟨hne, _⟩
          · exact hx₁_not (heq ▸ hx)
          · exact hne rfl
        simp only [hidx_ne, ↓reduceIte, dataMatrix, Equiv.symm_apply_apply, p, hord, hv]
    simp only [Equiv.coe_fn_mk, g, hsort]
  · have hstep : tableSeqUpdate G.weight g r₁ slot11 addrWrite11
        (tableSeqUpdate G.weight g r₁ slot11 addrClear11 (dataMatrix G R₁ R₂)) =
        dataMatrix G R₁ R₂ := by
      funext q
      rw [tableSeqUpdate_apply_of_injective G.weight g r₁ slot11 addrWrite11 hinj,
        tableSeqUpdate_apply_of_injective G.weight g r₁ slot11 addrClear11 hinj]
      by_cases h : ∃ i' : Fin r₁, slot11 i' g = q
      · simp only [h, ↓reduceDIte, addrClear11, addrWrite11, g, hadj, x₁', hx, ↓reduceIte]
        rw [add_assoc, weightBits_add_self, add_zero]
      · simp only [h, ↓reduceDIte]
    rw [hstep]
    congr 1; refine Prod.ext rfl (Prod.ext rfl ?_)
    have hnot1 : ¬ (x₁' ∈ R₂.val ∧ x₁ ∉ R₂.val) := fun h ↦ hx h.1
    have hnot2 : ¬ (x₁ ∈ R₂.val ∧ x₁' ∉ R₂.val) := fun h ↦ hx₁_not h.1
    have hsort : u11SortPerm R₁' R₁ (R₂, dataMatrix G R₁ R₂) = (R₂', dataMatrix G R₁ R₂') := by
      dsimp only [u11SortPerm]
      rw [dite_eq_left_of_eq_true (eq_true hadj)]
      dsimp only [Equiv.coe_fn_mk]
      rw [dite_eq_right_of_eq_false (eq_false hnot1), dite_eq_right_of_eq_false (eq_false hnot2)]
      have hR2' : R₂' = R₂ := by dsimp only [R₂']; rw [dite_eq_right_of_eq_false (eq_false hx)]
      rw [hR2']
    simp only [Equiv.coe_fn_mk, g, hsort]

/-- Exact action of `U_{1,2}` on a single computational basis state `|(R₁', R₁, R₂', G_{R₁,R₂'})⟩`
with `R₁, R₁'` adjacent. -/
private theorem eval_u12_basis {n M r₁ r₂ : ℕ} (hn : 0 < n) (hr₁ : 0 < r₁)
    (G : WeightedGraph n M) {R₁' R₁ : SubsetCard n r₁} (hadj : JohnsonAdj R₁ R₁')
    (R₂' : SubsetCard n r₂) :
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    (layer1UpdateU12 (M := M) hn hr₁).eval (weightOracleStep M) G.weight
        (ket (zeroIdx, (0 : WeightBits M), (⟨R₁', R₁, R₂'⟩, dataMatrix G R₁ R₂'))) =
      ket (zeroIdx, (0 : WeightBits M), (⟨R₁', R₁, R₂'⟩, dataMatrix G R₁' R₂')) := by
  intro zeroIdx
  set x₁ := johnsonRemoved R₁ R₁' hadj
  set x₁' := johnsonAdded R₁ R₁' hadj
  have hrm := johnsonRemoved_mem hadj
  have had := johnsonAdded_mem hadj
  simp only [layer1UpdateU12, QProg.eval_comp, QProg.eval_ofUnitary,
    LinearIsometryEquiv.trans_apply]
  rw [eval_queryTableSeq_ket_zero hn, eval_queryTableSeq_ket_zero hn, liftWorkPerm_ket]
  set g : L1UpdateCtrl n r₁ r₂ := ⟨R₁', R₁, R₂'⟩
  set slot12 : Fin r₂ → L1UpdateCtrl n r₁ r₂ → Fin (r₁ * r₂) := fun j g' ↦
    if hadj' : JohnsonAdj g'.R₁ g'.R₁' then
      finProdFinEquiv
        (subsetIdx g'.R₁ (johnsonRemoved g'.R₁ g'.R₁' hadj') (johnsonRemoved_mem hadj').1, j)
    else finProdFinEquiv (⟨0, hr₁⟩, j)
  set addrClear12 : Fin r₂ → L1UpdateCtrl n r₁ r₂ → Fin n × Fin n := fun j g' ↦
    if hadj' : JohnsonAdj g'.R₁ g'.R₁' then
      (johnsonRemoved g'.R₁ g'.R₁' hadj', g'.R₂.val.orderEmbOfFin g'.R₂.prop j)
    else zeroIdx
  set addrWrite12 : Fin r₂ → L1UpdateCtrl n r₁ r₂ → Fin n × Fin n := fun j g' ↦
    if hadj' : JohnsonAdj g'.R₁ g'.R₁' then
      (johnsonAdded g'.R₁ g'.R₁' hadj', g'.R₂.val.orderEmbOfFin g'.R₂.prop j)
    else zeroIdx
  have hinj : Function.Injective (fun j : Fin r₂ ↦ slot12 j g) := by
    intro j₁ j₂ hEq
    simp only [slot12, g, hadj, ↓reduceDIte] at hEq
    exact (Prod.mk.inj (finProdFinEquiv.injective hEq)).2
  have hstep : ∀ q : Fin (r₁ * r₂),
      tableSeqUpdate G.weight g r₂ slot12 addrWrite12
        (tableSeqUpdate G.weight g r₂ slot12 addrClear12 (dataMatrix G R₁ R₂')) q =
      let p := finProdFinEquiv.symm q
      if p.1 = subsetIdx R₁ x₁ hrm.1 then
        encodeWeight M (G.weight (x₁', R₂'.val.orderEmbOfFin R₂'.prop p.2))
      else dataMatrix G R₁ R₂' q := fun q ↦ by
    rw [tableSeqUpdate_apply_of_injective G.weight g r₂ slot12 addrWrite12 hinj,
      tableSeqUpdate_apply_of_injective G.weight g r₂ slot12 addrClear12 hinj]
    set p := finProdFinEquiv.symm q
    have hq : q = finProdFinEquiv p := (Equiv.apply_symm_apply finProdFinEquiv q).symm
    by_cases hi : p.1 = subsetIdx R₁ x₁ hrm.1
    · have hex : ∃ j' : Fin r₂, slot12 j' g = q := by
        refine ⟨p.2, ?_⟩
        rw [hq]
        simp only [slot12, g, hadj, ↓reduceDIte]
        exact congrArg finProdFinEquiv (Prod.ext hi.symm rfl)
      simp only [hex, ↓reduceDIte, hi, ↓reduceIte]
      have hch : hex.choose = p.2 := by
        have hspec : slot12 hex.choose g = finProdFinEquiv p := hex.choose_spec.trans hq
        dsimp only [slot12, g] at hspec
        rw [dite_eq_left_of_eq_true (eq_true hadj)] at hspec
        exact (Prod.mk.inj (finProdFinEquiv.injective hspec)).2
      rw [hch]
      simp only [addrClear12, addrWrite12, g, hadj, ↓reduceDIte, x₁, x₁', dataMatrix, p, hi,
        orderEmb_subsetIdx R₁ hrm.1]
      rw [weightBits_add_self, zero_add]
    · have hnot : ¬ ∃ j' : Fin r₂, slot12 j' g = q := by
        rintro ⟨j', hj'⟩
        rw [hq] at hj'
        simp only [slot12, g, hadj, ↓reduceDIte] at hj'
        exact hi (Prod.mk.inj (finProdFinEquiv.injective hj')).1.symm
      simp only [hnot, ↓reduceDIte, hi, ↓reduceIte]
  congr 1; refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  funext q
  set p := finProdFinEquiv.symm q
  simp only [Equiv.coe_fn_mk, g, u12RowEquiv, hadj, ↓reduceDIte]
  rw [hstep (finProdFinEquiv
    (idxTransfer R₁ R₁' x₁' x₁ (johnsonAdj_insert_erase hadj) hrm.1 p.1, p.2))]
  simp only [Equiv.symm_apply_apply]
  have hord := idxTransfer_apply_orderEmb R₁ R₁' x₁' x₁ (johnsonAdj_insert_erase hadj) hrm.1 p.1
  by_cases hv : R₁'.val.orderEmbOfFin R₁'.prop p.1 = x₁'
  · have hidx : idxTransfer R₁ R₁' x₁' x₁ (johnsonAdj_insert_erase hadj) hrm.1 p.1 =
        subsetIdx R₁ x₁ hrm.1 := by unfold idxTransfer; simp [hv]
    simp only [hidx, ↓reduceIte, dataMatrix, p, hv]
  · have hidx_ne : idxTransfer R₁ R₁' x₁' x₁ (johnsonAdj_insert_erase hadj) hrm.1 p.1 ≠
        subsetIdx R₁ x₁ hrm.1 := by
      intro hEq
      have := congrArg (R₁.val.orderEmbOfFin R₁.prop) hEq
      rw [hord, orderEmb_subsetIdx R₁ hrm.1] at this
      simp only [hv, ↓reduceIte] at this
      have hmem := Finset.orderEmbOfFin_mem R₁'.val R₁'.prop p.1
      rw [this] at hmem
      exact hrm.2 hmem
    simp only [hidx_ne, ↓reduceIte, dataMatrix, Equiv.symm_apply_apply, p, hord, hv]

/-- **Lemma 5 (`lem:layer_1_update`, `main.tex:752-778`)**:
The concrete `QProg` `layer1DataUpdate` uses exactly `2 * (r₁ + r₂)` oracle queries and transforms
`|R₁'⟩ |R₁⟩ |D(R₁)⟩` identically into `|R₁'⟩ |R₁⟩ |D(R₁')⟩` for every `WeightedGraph n M` and
every pair of adjacent `r₁`-subsets `R₁, R₁'` in `J(n, r₁)`. -/
theorem layer1_data_update {n M r₁ r₂ : ℕ} (hn : 0 < n) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (G : WeightedGraph n M) {R₁' R₁ : SubsetCard n r₁} (hadj : JohnsonAdj R₁ R₁') :
    (layer1DataUpdate (M := M) hn hr₁ hr₂).queries = 2 * (r₁ + r₂) ∧
    (layer1DataUpdate (M := M) hn hr₁ hr₂).eval (weightOracleStep M) G.weight
      (layer1DataState hn G R₁' R₁) =
      let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
      let valid' : Finset (SubsetCard n r₂) :=
        Finset.univ.filter fun R₂' ↦ Disjoint R₂'.val R₁'.val
      ((Real.sqrt (valid'.card : ℝ) : ℂ)⁻¹) •
        ∑ R₂' ∈ valid',
          ket (zeroIdx, (0 : WeightBits M), (⟨R₁', R₁, R₂'⟩, dataMatrix G R₁' R₂')) := by
  refine ⟨queries_layer1DataUpdate hn hr₁ hr₂, ?_⟩
  dsimp only
  set zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  set valid' : Finset (SubsetCard n r₂) := Finset.univ.filter fun R₂' ↦ Disjoint R₂'.val R₁'.val
  set valid : Finset (SubsetCard n r₂) := Finset.univ.filter fun R₂ ↦ Disjoint R₂.val R₁.val
  set x₁ := johnsonRemoved R₁ R₁' hadj
  set x₁' := johnsonAdded R₁ R₁' hadj
  have hrm := johnsonRemoved_mem hadj
  have had := johnsonAdded_mem hadj
  have hR1'_eq := johnsonAdj_insert_erase hadj
  -- Bijection φ : valid → valid' swapping x₁' ↔ x₁
  let φ : SubsetCard n r₂ → SubsetCard n r₂ := fun R₂ ↦
    if h : x₁' ∈ R₂.val ∧ x₁ ∉ R₂.val then swapSubset R₂ x₁ x₁' h.2 h.1 else R₂
  let ψ : SubsetCard n r₂ → SubsetCard n r₂ := fun R₂' ↦
    if h : x₁ ∈ R₂'.val ∧ x₁' ∉ R₂'.val then swapSubset R₂' x₁' x₁ h.2 h.1 else R₂'
  have hφ_mem : ∀ R₂ ∈ valid, φ R₂ ∈ valid' := by
    intro R₂ hR₂
    have hdisj : Disjoint R₂.val R₁.val := (Finset.mem_filter.mp hR₂).2
    have hx₁_not : x₁ ∉ R₂.val := Finset.disjoint_left.mp hdisj.symm hrm.1
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [φ]
    by_cases hx : x₁' ∈ R₂.val
    · have h1 : x₁' ∈ R₂.val ∧ x₁ ∉ R₂.val := ⟨hx, hx₁_not⟩
      rw [dite_eq_left_of_eq_true (eq_true h1)]
      rw [Finset.disjoint_left]; intro v hv hvr
      simp only [swapSubset, Finset.mem_insert, Finset.mem_erase] at hv
      rcases hv with rfl | ⟨hne, hvr2⟩
      · exact hrm.2 hvr
      · rw [hR1'_eq, Finset.mem_insert, Finset.mem_erase] at hvr
        rcases hvr with rfl | ⟨_, hvr1⟩
        · exact hne rfl
        · exact Finset.disjoint_left.mp hdisj hvr2 hvr1
    · have hnot : ¬ (x₁' ∈ R₂.val ∧ x₁ ∉ R₂.val) := fun h ↦ hx h.1
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
      rw [Finset.disjoint_left]; intro v hv hvr
      rw [hR1'_eq, Finset.mem_insert, Finset.mem_erase] at hvr
      rcases hvr with rfl | ⟨_, hvr1⟩
      · exact hx hv
      · exact Finset.disjoint_left.mp hdisj hv hvr1
  have hψ_mem : ∀ R₂' ∈ valid', ψ R₂' ∈ valid := by
    intro R₂' hR₂'
    have hdisj : Disjoint R₂'.val R₁'.val := (Finset.mem_filter.mp hR₂').2
    have hx₁'_not : x₁' ∉ R₂'.val := Finset.disjoint_left.mp hdisj.symm had.1
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [ψ]
    by_cases hx : x₁ ∈ R₂'.val
    · have h1 : x₁ ∈ R₂'.val ∧ x₁' ∉ R₂'.val := ⟨hx, hx₁'_not⟩
      rw [dite_eq_left_of_eq_true (eq_true h1)]
      rw [Finset.disjoint_left]; intro v hv hvr
      simp only [swapSubset, Finset.mem_insert, Finset.mem_erase] at hv
      rcases hv with rfl | ⟨hne, hvr2⟩
      · exact had.2 hvr
      · have hvr1' : v ∈ R₁'.val := by
          rw [hR1'_eq, Finset.mem_insert, Finset.mem_erase]; exact Or.inr ⟨hne, hvr⟩
        exact Finset.disjoint_left.mp hdisj hvr2 hvr1'
    · have hnot : ¬ (x₁ ∈ R₂'.val ∧ x₁' ∉ R₂'.val) := fun h ↦ hx h.1
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
      rw [Finset.disjoint_left]; intro v hv hvr
      by_cases hveq : v = x₁
      · exact hx (hveq ▸ hv)
      · have hvr1' : v ∈ R₁'.val := by
          rw [hR1'_eq, Finset.mem_insert, Finset.mem_erase]; exact Or.inr ⟨hveq, hvr⟩
        exact Finset.disjoint_left.mp hdisj hv hvr1'
  have hψφ : ∀ R₂ ∈ valid, ψ (φ R₂) = R₂ := by
    intro R₂ hR₂
    have hx₁_not : x₁ ∉ R₂.val :=
      Finset.disjoint_left.mp (Finset.mem_filter.mp hR₂).2.symm hrm.1
    dsimp only [φ, ψ]
    by_cases hx : x₁' ∈ R₂.val
    · have h1 : x₁' ∈ R₂.val ∧ x₁ ∉ R₂.val := ⟨hx, hx₁_not⟩
      rw [dite_eq_left_of_eq_true (eq_true h1)]
      have h2 : x₁ ∈ (swapSubset R₂ x₁ x₁' h1.2 h1.1).val ∧
          x₁' ∉ (swapSubset R₂ x₁ x₁' h1.2 h1.1).val := by
        refine ⟨Finset.mem_insert_self x₁ _, ?_⟩
        simp only [swapSubset, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        exact ⟨fun heq ↦ h1.2 (heq ▸ h1.1), fun heq _ ↦ heq rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true h2)]
      exact swapSubset_invol R₂ x₁ x₁' h1.2 h1.1
    · have hnot1 : ¬ (x₁' ∈ R₂.val ∧ x₁ ∉ R₂.val) := fun h ↦ hx h.1
      have hnot2 : ¬ (x₁ ∈ R₂.val ∧ x₁' ∉ R₂.val) := fun h ↦ hx₁_not h.1
      rw [dite_eq_right_of_eq_false (eq_false hnot1), dite_eq_right_of_eq_false (eq_false hnot2)]
  have hφψ : ∀ R₂' ∈ valid', φ (ψ R₂') = R₂' := by
    intro R₂' hR₂'
    have hx₁'_not : x₁' ∉ R₂'.val :=
      Finset.disjoint_left.mp (Finset.mem_filter.mp hR₂').2.symm had.1
    dsimp only [φ, ψ]
    by_cases hx : x₁ ∈ R₂'.val
    · have h1 : x₁ ∈ R₂'.val ∧ x₁' ∉ R₂'.val := ⟨hx, hx₁'_not⟩
      rw [dite_eq_left_of_eq_true (eq_true h1)]
      have h2 : x₁' ∈ (swapSubset R₂' x₁' x₁ h1.2 h1.1).val ∧
          x₁ ∉ (swapSubset R₂' x₁' x₁ h1.2 h1.1).val := by
        refine ⟨Finset.mem_insert_self x₁' _, ?_⟩
        simp only [swapSubset, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        exact ⟨fun heq ↦ h1.2 (heq ▸ h1.1), fun heq _ ↦ heq rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true h2)]
      exact swapSubset_invol R₂' x₁' x₁ h1.2 h1.1
    · have hnot1 : ¬ (x₁ ∈ R₂'.val ∧ x₁' ∉ R₂'.val) := fun h ↦ hx h.1
      have hnot2 : ¬ (x₁' ∈ R₂'.val ∧ x₁ ∉ R₂'.val) := fun h ↦ hx₁'_not h.1
      rw [dite_eq_right_of_eq_false (eq_false hnot1), dite_eq_right_of_eq_false (eq_false hnot2)]
  have hcard : valid.card = valid'.card :=
    Finset.card_bij (fun R₂ _ ↦ φ R₂) hφ_mem
      (fun a ha b hb hEq ↦ by rw [← hψφ a ha, ← hψφ b hb, hEq])
      (fun b hb ↦ ⟨ψ b, hψ_mem b hb, hφψ b hb⟩)
  simp only [layer1DataState, layer1DataUpdate, QProg.eval_comp, LinearIsometryEquiv.trans_apply,
    map_smul, map_sum]
  rw [show (Finset.univ.filter fun R₂ : SubsetCard n r₂ ↦ Disjoint R₂.val R₁.val) = valid from rfl,
    hcard]
  congr 1
  refine Finset.sum_bij (fun R₂ _ ↦ φ R₂) hφ_mem
    (fun a ha b hb hEq ↦ by rw [← hψφ a ha, ← hψφ b hb, hEq])
    (fun b hb ↦ ⟨ψ b, hψ_mem b hb, hφψ b hb⟩) ?_
  intro R₂ hR₂
  have hdisj : Disjoint R₂.val R₁.val := (Finset.mem_filter.mp hR₂).2
  have hx₁_not : x₁ ∉ R₂.val := Finset.disjoint_left.mp hdisj.symm hrm.1
  have hφ_eq : φ R₂ = if hx : x₁' ∈ R₂.val then swapSubset R₂ x₁ x₁' hx₁_not hx else R₂ := by
    dsimp only [φ]
    by_cases hx : x₁' ∈ R₂.val
    · have h1 : x₁' ∈ R₂.val ∧ x₁ ∉ R₂.val := ⟨hx, hx₁_not⟩
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true hx)]
    · have h1 : ¬ (x₁' ∈ R₂.val ∧ x₁ ∉ R₂.val) := fun h ↦ hx h.1
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false hx)]
  rw [eval_u11_basis hn hr₂ G hadj R₂ hdisj, ← hφ_eq, eval_u12_basis hn hr₁ G hadj (φ R₂)]

end Papers.arxiv_2309_13268
