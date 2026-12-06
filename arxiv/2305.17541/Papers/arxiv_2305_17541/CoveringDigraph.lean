module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Todd Bichoupan,
"Minimal Posets with Prescribed Maximal Chain Cardinalities",
arXiv:2305.17541 (v1), https://arxiv.org/abs/2305.17541.
Original paper copyright (c) 2023 Todd Bichoupan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Order.Cover
public import Papers.arxiv_2305_17541.MaximalChains

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Preorder.Finite

/-!
# Covering Relations, Covering Digraphs, and Covering Chains

This module formalizes the covering-relation and covering-digraph results from Section 1 of
Todd Bichoupan, *"Minimal Posets with Prescribed Maximal Chain Cardinalities"*
(`arXiv:2305.17541v1`):

1. **Finite order recovery from covering relations**:
   recovery of `≤` on finite partial orders as the reflexive-transitive closure of `⋖`
   (`le_iff_reflTransGen_covBy`, `le_iff_exists_covBy_seq`).
2. **Covering digraphs and their intrinsic characterization**:
   the covering digraph `coveringDigraph P : Digraph P`, order-isomorphism transport
   (`orderIsoCoveringDigraphIso`), acyclicity (`isAcyclic_coveringDigraph`), and the intrinsic
   characterization of digraphs arising as covering relations of partial orders via acyclicity and
   uniqueness of directed walks/paths between arc endpoints
   (`exists_partialOrder_coveringDigraph_eq_iff`,
   `exists_partialOrder_coveringDigraph_eq_iff_unique_walk`,
   `exists_partialOrder_coveringDigraph_eq_iff_unique_isPath`).
3. **Covering chains and maximal-chain covering sequences**:
   suborder-saturated covering chains `IsCoveringChainSet P C`, inclusion of all maximal chains
   (`isCoveringChainSet_of_isMaxChain`), enumeration as covering sequences
   (`isCoveringChainSet_iff_exists_covBy_seq`), characterization of nonempty maximal chains as
   covering sequences from minimal to maximal elements (`mem_maximalChains_iff_exists_covBy_seq`),
   and the `Fin 3` sharpness witness (`fin_three_chain_zero_two_not_covBy_seq`).

## Main declarations

- `Papers.«arxiv-2305.17541».le_iff_reflTransGen_covBy`,
  `Papers.«arxiv-2305.17541».le_iff_exists_covBy_seq`
- `Papers.«arxiv-2305.17541».coveringDigraph`,
  `Papers.«arxiv-2305.17541».orderIsoCoveringDigraphIso`,
  `Papers.«arxiv-2305.17541».isAcyclic_coveringDigraph`,
  `Papers.«arxiv-2305.17541».exists_partialOrder_coveringDigraph_eq_iff`,
  `Papers.«arxiv-2305.17541».exists_partialOrder_coveringDigraph_eq_iff_unique_walk`,
  `Papers.«arxiv-2305.17541».exists_partialOrder_coveringDigraph_eq_iff_unique_isPath`
- `Papers.«arxiv-2305.17541».IsCoveringChainSet`,
  `Papers.«arxiv-2305.17541».isCoveringChainSet_of_isMaxChain`,
  `Papers.«arxiv-2305.17541».isCoveringChainSet_iff_exists_covBy_seq`,
  `Papers.«arxiv-2305.17541».mem_maximalChains_iff_exists_covBy_seq`,
  `Papers.«arxiv-2305.17541».fin_three_chain_zero_two_not_covBy_seq`

## Source correspondence

- `arXiv:2305.17541v1`, Section 1 (Background):
  - Recovery of a finite partial order from its covering relation:
    `le_iff_reflTransGen_covBy`, `le_iff_exists_covBy_seq`.
  - Covering relation as an acyclic digraph with unique edge paths:
    `coveringDigraph`, `isAcyclic_coveringDigraph`,
    `exists_partialOrder_coveringDigraph_eq_iff`,
    `exists_partialOrder_coveringDigraph_eq_iff_unique_walk`,
    `exists_partialOrder_coveringDigraph_eq_iff_unique_isPath`.
  - Covering chains and maximal chains as covering sequences between minimal and maximal elements:
    `IsCoveringChainSet`, `isCoveringChainSet_iff_exists_covBy_seq`,
    `mem_maximalChains_iff_exists_covBy_seq`.

## Formalization notes

- In Section 1 (final paragraph), the prose states that a nonempty finite subset `C ⊆ P` is a chain
  if and only if its elements can be ordered as a covering sequence `a_0 ⋖ a_1 ⋖ ⋯ ⋖ a_n`. For
  general (non-saturated) chains this fails when intermediate elements are skipped: on `Fin 3`,
  `{0, 2}` is a chain of cardinality `2` with minimum `0` and maximum `2`, yet admits no covering
  enumeration in `Fin 3` (`fin_three_chain_zero_two_not_covBy_seq`). The equivalence holds verbatim
  for covering (saturated) chains `IsCoveringChainSet` (`isCoveringChainSet_iff_exists_covBy_seq`),
  and because every maximal chain is automatically a covering chain
  (`isCoveringChainSet_of_isMaxChain`), the maximal-chain covering-sequence characterization
  (`mem_maximalChains_iff_exists_covBy_seq`) holds unconditionally as stated.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2305_17541

/-! ### Covering Relations and Covering Digraphs -/

section CoveringDigraph

/-- In a finite partial order `P`, `x ≤ y` holds if and only if `x` and `y` are related by the
reflexive-transitive closure of the covering relation `⋖`. -/
theorem le_iff_reflTransGen_covBy {P : Type*} [PartialOrder P] [Finite P] {x y : P} :
    x ≤ y ↔ ReflTransGen (· ⋖ ·) x y := by
  let _ : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  exact _root_.le_iff_reflTransGen_covBy

/-- In a finite partial order `P`, `x ≤ y` holds if and only if there exists a finite covering
sequence `a 0 ⋖ a 1 ⋖ ⋯ ⋖ a n` starting at `x` and ending at `y`. -/
theorem le_iff_exists_covBy_seq {P : Type*} [PartialOrder P] [Finite P] {x y : P} :
    x ≤ y ↔
      ∃ (n : ℕ) (a : Fin (n + 1) → P),
        a 0 = x ∧ a (Fin.last n) = y ∧ ∀ i : Fin n, a i.castSucc ⋖ a i.succ := by
  rw [le_iff_reflTransGen_covBy]
  constructor
  · intro h
    induction h with
    | refl =>
      exact ⟨0, fun _ ↦ x, rfl, rfl, fun i ↦ Fin.elim0 i⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, a, ha0, halast, hstep⟩ := ih
      refine ⟨n + 1, Fin.snoc a c, ?_, by simp, fun i ↦ ?_⟩
      · have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
        rw [h0, Fin.snoc_castSucc, ha0]
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [Fin.snoc_castSucc, halast, Fin.succ_last, Fin.snoc_last]
          exact hbc
        · rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
          exact hstep j
  · rintro ⟨n, a, rfl, rfl, hstep⟩
    suffices ∀ (k : ℕ) (hk : k ≤ n), ReflTransGen (· ⋖ ·) (a 0) (a ⟨k, Nat.lt_succ_of_le hk⟩) from
      this n le_rfl
    intro k hk
    induction k with
    | zero => exact .refl
    | succ m ih =>
      have hm : m < n := Nat.lt_of_succ_le hk
      exact (ih hm.le).tail (hstep ⟨m, hm⟩)

/-- The covering digraph (Hasse digraph) of a preorder `P`, with a directed arc from `x` to `y`
precisely when `x ⋖ y`. -/
@[nolint defsWithUnderscore, expose] def coveringDigraph (P : Type*) [Preorder P] : Digraph P where
  Adj x y := x ⋖ y

/-- Definitional unfolding of `coveringDigraph`. -/
lemma coveringDigraph_def (P : Type*) [Preorder P] : coveringDigraph P = ⟨(· ⋖ ·)⟩ := by
  rfl

/-- Adjacency in `coveringDigraph P` is the covering relation `x ⋖ y`. -/
@[simp, grind =]
theorem coveringDigraph_adj {P : Type*} [Preorder P] {x y : P} :
    (coveringDigraph P).Adj x y ↔ x ⋖ y := by
  rfl

/-- An order isomorphism `e : P ≃o Q` induces a digraph isomorphism between `coveringDigraph P` and
`coveringDigraph Q`. -/
@[nolint defsWithUnderscore]
def orderIsoCoveringDigraphIso {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    (coveringDigraph P).Iso (coveringDigraph Q) where
  toEquiv := e.toEquiv
  map_rel_iff' := apply_covBy_apply_iff e

private lemma lt_of_transGen_coveringDigraph {P : Type*} [Preorder P] {x y : P}
    (h : TransGen (coveringDigraph P).Adj x y) : x < y := by
  induction h with
  | single hxy => exact hxy.lt
  | tail _ hyz ih => exact ih.trans hyz.lt

/-- The covering digraph of any preorder (in particular, of any partial order) is acyclic. -/
theorem isAcyclic_coveringDigraph (P : Type*) [Preorder P] : (coveringDigraph P).IsAcyclic :=
  Digraph.isAcyclic_iff.mpr fun v hv ↦ lt_irrefl v (lt_of_transGen_coveringDigraph hv)

private lemma lt_of_arrowWalk_length_pos {P : Type*} [Preorder P] {x y : P}
    (p : TauCeti.ArrowWalk (coveringDigraph P).AdjHom x y) (hpos : 0 < p.length) : x < y := by
  induction p with
  | nil => exact (Nat.lt_irrefl 0 hpos).elim
  | @cons w z q e ih =>
    cases q with
    | nil => exact e.down.lt
    | cons q' e' => exact (ih (Nat.succ_pos _)).trans e.down.lt

private lemma exists_arrowWalk_length_pos_of_transGen {V : Type*} {D : Digraph V} {x y : V}
    (h : TransGen D.Adj x y) : ∃ p : TauCeti.ArrowWalk D.AdjHom x y, 0 < p.length := by
  obtain ⟨u, hxu, huy⟩ := TransGen.tail'_iff.mp h
  obtain ⟨q⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hxu
  exact ⟨q.cons ⟨huy⟩, Nat.succ_pos _⟩

private lemma arrowWalk_eq_single_of_length_eq_one {V : Type*} {D : Digraph V} {x y : V}
    (hxy : D.Adj x y) (p : TauCeti.ArrowWalk D.AdjHom x y) (hlen : p.length = 1) :
    p = (TauCeti.ArrowWalk.nil x).cons ⟨hxy⟩ := by
  cases p with
  | nil => exact absurd hlen Nat.zero_ne_one
  | @cons w _ q e =>
    cases q with
    | nil =>
      rcases e with ⟨_⟩
      rfl
    | cons _ _ => exact absurd (Nat.succ.inj hlen) (Nat.succ_ne_zero _)

private lemma arrowWalk_length_comp {V : Type*} {D : Digraph V} {x y z : V}
    (p₁ : TauCeti.ArrowWalk D.AdjHom x y) (p₂ : TauCeti.ArrowWalk D.AdjHom y z) :
    (p₁.comp p₂).length = p₁.length + p₂.length := by
  induction p₂ with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

/-- A digraph `D` on `V` is the covering digraph of some partial order on `V` if and only if `D` is
acyclic and every directed walk between the endpoints of an arc of `D` has length `1`. -/
theorem exists_partialOrder_coveringDigraph_eq_iff {V : Type*} (D : Digraph V) :
    (∃ inst : PartialOrder V, @coveringDigraph V inst.toPreorder = D) ↔
      D.IsAcyclic ∧ ∀ x y : V, D.Adj x y → ∀ p : TauCeti.ArrowWalk D.AdjHom x y, p.length = 1 := by
  constructor
  · rintro ⟨inst, rfl⟩
    refine ⟨@isAcyclic_coveringDigraph V inst.toPreorder, fun x y hxy p ↦ ?_⟩
    cases p with
    | nil => exact (hxy.ne rfl).elim
    | @cons w _ q e =>
      cases q with
      | nil => rfl
      | cons q' e' =>
        have hxw : @LT.lt V inst.toLT x w :=
          @lt_of_arrowWalk_length_pos V inst.toPreorder x w
            (TauCeti.ArrowWalk.cons (Q := (@coveringDigraph V inst.toPreorder).AdjHom) q' e')
            (Nat.succ_pos _)
        exact (hxy.2 hxw e.down.lt).elim
  · rintro ⟨hacyc, huniq⟩
    have hpo := hacyc.isPartialOrder_reflTransGen
    let inst : PartialOrder V :=
      { le := ReflTransGen D.Adj
        le_refl := hpo.refl
        le_trans := hpo.trans
        le_antisymm := hpo.antisymm }
    have hlt_iff : ∀ {a b : V}, @LT.lt V inst.toLT a b ↔ TransGen D.Adj a b := by
      intro a b
      rw [@lt_iff_le_and_ne V inst]
      refine ⟨fun ⟨hle, hne⟩ ↦ ?_, fun htr ↦ ⟨htr.to_reflTransGen, hacyc.ne_of_transGen htr⟩⟩
      exact (reflTransGen_iff_eq_or_transGen.mp hle).resolve_left hne.symm
    refine ⟨inst, ?_⟩
    ext x y
    change @CovBy V inst.toLT x y ↔ D.Adj x y
    rw [@covBy_iff_lt_and_eq_or_eq V inst]
    constructor
    · rintro ⟨hxy_lt, hbetween⟩
      have htr : TransGen D.Adj x y := hlt_iff.mp hxy_lt
      rcases TransGen.tail'_iff.mp htr with ⟨z, hxz, hzy⟩
      rcases reflTransGen_iff_eq_or_transGen.mp hxz with rfl | hxz'
      · exact hzy
      · rcases hbetween z hxz'.to_reflTransGen (.single hzy) with rfl | rfl
        · exact (hacyc.ne_of_transGen hxz' rfl).elim
        · exact (hacyc.isLoopless.ne_of_adj hzy rfl).elim
    · intro hxy
      refine ⟨hlt_iff.mpr (.single hxy), fun z hxz hzy ↦ ?_⟩
      rcases reflTransGen_iff_eq_or_transGen.mp hxz with rfl | hxz'
      · exact .inl rfl
      rcases reflTransGen_iff_eq_or_transGen.mp hzy with rfl | hzy'
      · exact .inr rfl
      obtain ⟨p₁, hp₁⟩ := exists_arrowWalk_length_pos_of_transGen hxz'
      obtain ⟨p₂, hp₂⟩ := exists_arrowWalk_length_pos_of_transGen hzy'
      have hlen := huniq x y hxy (p₁.comp p₂)
      have hcomp := arrowWalk_length_comp p₁ p₂
      omega

/-- Equivalent characterization of covering digraphs of partial orders: `D` is the covering digraph
of some partial order on `V` if and only if `D` is acyclic and every arc of `D` is the unique
directed walk connecting its endpoints. -/
theorem exists_partialOrder_coveringDigraph_eq_iff_unique_walk {V : Type*} (D : Digraph V) :
    (∃ inst : PartialOrder V, @coveringDigraph V inst.toPreorder = D) ↔
      D.IsAcyclic ∧
        ∀ x y : V, D.Adj x y → ∃! _ : TauCeti.ArrowWalk D.AdjHom x y, True := by
  rw [exists_partialOrder_coveringDigraph_eq_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x y ↦ imp_congr_right fun hxy ↦ ?_
  let p₀ : TauCeti.ArrowWalk D.AdjHom x y := (TauCeti.ArrowWalk.nil x).cons ⟨hxy⟩
  constructor
  · intro hlen
    exact ⟨p₀, trivial, fun q _ ↦ arrowWalk_eq_single_of_length_eq_one hxy q (hlen q)⟩
  · rintro ⟨q₀, -, huniq⟩ p
    have hp : p = q₀ := huniq p trivial
    have hp₀ : p₀ = q₀ := huniq p₀ trivial
    rw [hp, ← hp₀]
    rfl

/-- Equivalent characterization of covering digraphs of partial orders: `D` is the covering digraph
of some partial order on `V` if and only if `D` is acyclic and every arc of `D` is the unique
simple directed path connecting its endpoints. -/
theorem exists_partialOrder_coveringDigraph_eq_iff_unique_isPath {V : Type*} (D : Digraph V) :
    (∃ inst : PartialOrder V, @coveringDigraph V inst.toPreorder = D) ↔
      D.IsAcyclic ∧
        ∀ x y : V, D.Adj x y → ∃! p : TauCeti.ArrowWalk D.AdjHom x y, p.IsPath := by
  rw [exists_partialOrder_coveringDigraph_eq_iff]
  refine and_congr_right fun hacyc ↦ forall₂_congr fun x y ↦ imp_congr_right fun hxy ↦ ?_
  let p₀ : TauCeti.ArrowWalk D.AdjHom x y := (TauCeti.ArrowWalk.nil x).cons ⟨hxy⟩
  constructor
  · intro hlen
    exact ⟨p₀, hacyc.isPath_arrowWalk p₀,
      fun q _ ↦ arrowWalk_eq_single_of_length_eq_one hxy q (hlen q)⟩
  · rintro ⟨q₀, _, huniq⟩ p
    have hp : p = q₀ := huniq p (hacyc.isPath_arrowWalk p)
    have hp₀ : p₀ = q₀ := huniq p₀ (hacyc.isPath_arrowWalk p₀)
    rw [hp, ← hp₀]
    rfl

end CoveringDigraph

/-! ### Covering Chains, Maximal-Chain Covering Sequences, and `Fin 3` Sharpness -/

section CoveringChains

/-- A subset `C : Set P` of a preorder `P` is a covering (or suborder-saturated) chain if `C` is a
chain in `P` and every covering relation in the induced suborder `(C, ≤)` is a covering relation in
`P`. -/
@[nolint defsWithUnderscore, expose]
def IsCoveringChainSet (P : Type*) [Preorder P] (C : Set P) : Prop :=
  IsChain (· ≤ ·) C ∧ ∀ x : C, ∀ y : C, x ⋖ y → (x : P) ⋖ (y : P)

/-- Definitional unfolding of `IsCoveringChainSet`. -/
lemma isCoveringChainSet_def (P : Type*) [Preorder P] (C : Set P) :
    IsCoveringChainSet P C = (IsChain (· ≤ ·) C ∧ ∀ x : C, ∀ y : C, x ⋖ y → (x : P) ⋖ (y : P)) := by
  rfl

/-- Characterization of `IsCoveringChainSet`. -/
@[simp, grind =]
theorem isCoveringChainSet_iff {P : Type*} [Preorder P] {C : Set P} :
    IsCoveringChainSet P C ↔ IsChain (· ≤ ·) C ∧ ∀ x : C, ∀ y : C, x ⋖ y → (x : P) ⋖ (y : P) := by
  rfl

/-- Every covering chain is a chain. -/
theorem IsCoveringChainSet.isChain {P : Type*} [Preorder P] {C : Set P}
    (hC : IsCoveringChainSet P C) : IsChain (· ≤ ·) C := by
  exact hC.1

/-- Every maximal chain in a partial order is automatically a covering chain. -/
theorem isCoveringChainSet_of_isMaxChain {P : Type*} [PartialOrder P] {C : Set P}
    (hC : IsMaxChain (· ≤ ·) C) : IsCoveringChainSet P C := by
  refine ⟨hC.isChain, fun x y hxy ↦ ⟨hxy.lt, fun z hxz hzy ↦ ?_⟩⟩
  by_cases hz : z ∈ C
  · exact hxy.2 (show x < ⟨z, hz⟩ from hxz) (show (⟨z, hz⟩ : C) < y from hzy)
  · have hins : IsChain (· ≤ ·) (insert z C) := by
      refine hC.isChain.insert fun w hw _ ↦ ?_
      rcases hC.isChain.total hw x.2 with hwx | hxw
      · exact .inr (hwx.trans hxz.le)
      · rcases eq_or_lt_of_le hxw with rfl | hxw'
        · exact .inr hxz.le
        · rcases hC.isChain.total hw y.2 with hwy | hyw
          · rcases eq_or_lt_of_le hwy with rfl | hwy'
            · exact .inl hzy.le
            · exact (hxy.2 (show x < ⟨w, hw⟩ from hxw') (show (⟨w, hw⟩ : C) < y from hwy')).elim
          · exact .inl (hzy.le.trans hyw)
    have heq := hC.2 hins (Set.subset_insert z C)
    exact hz (heq ▸ Set.mem_insert z C)

/-- Any covering sequence `a : Fin (n + 1) → P` in a preorder is strictly monotone. -/
theorem strictMono_of_covBy_seq {P : Type*} [Preorder P] {n : ℕ} {a : Fin (n + 1) → P}
    (ha : ∀ i : Fin n, a i.castSucc ⋖ a i.succ) : StrictMono a := by
  intro i j hij
  have hstep : ∀ (k : ℕ) (hk : i.1 < k) (hkn : k ≤ n), a i < a ⟨k, Nat.lt_succ_of_le hkn⟩ := by
    intro k hk hkn
    induction k with
    | zero => omega
    | succ m ih =>
      have hm : m < n := Nat.lt_of_succ_le hkn
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | him
      · exact (ha ⟨i.1, hm⟩).lt
      · exact (ih him hm.le).trans (ha ⟨m, hm⟩).lt
  exact hstep j.1 hij (Nat.le_of_lt_succ j.2)

/-- For a covering sequence `a : Fin (n + 1) → P`, `a 0` is the least element of `Set.range a`. -/
theorem isLeast_range_of_covBy_seq {P : Type*} [Preorder P] {n : ℕ} {a : Fin (n + 1) → P}
    (ha : ∀ i : Fin n, a i.castSucc ⋖ a i.succ) : IsLeast (Set.range a) (a 0) :=
  ⟨⟨0, rfl⟩, by rintro _ ⟨k, rfl⟩; exact (strictMono_of_covBy_seq ha).monotone (Fin.zero_le k)⟩

/-- For a covering sequence `a : Fin (n + 1) → P`, `a (Fin.last n)` is the greatest element of
`Set.range a`. -/
theorem isGreatest_range_of_covBy_seq {P : Type*} [Preorder P] {n : ℕ} {a : Fin (n + 1) → P}
    (ha : ∀ i : Fin n, a i.castSucc ⋖ a i.succ) : IsGreatest (Set.range a) (a (Fin.last n)) :=
  ⟨⟨Fin.last n, rfl⟩,
    by rintro _ ⟨k, rfl⟩; exact (strictMono_of_covBy_seq ha).monotone (Fin.le_last k)⟩

/-- If a covering sequence `a : Fin (n + 1) → P` has `Set.range a = (C : Set P)`, then
`C.card = n + 1`. -/
theorem card_eq_of_range_covBy_seq {P : Type*} [Preorder P] {C : Finset P} {n : ℕ}
    {a : Fin (n + 1) → P} (hrange : Set.range a = (C : Set P))
    (ha : ∀ i : Fin n, a i.castSucc ⋖ a i.succ) : C.card = n + 1 := by
  have hinj : Injective a := (strictMono_of_covBy_seq ha).injective
  have hC : C = Finset.univ.map ⟨a, hinj⟩ := by
    apply Finset.coe_injective
    simp [hrange]
  rw [hC, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma fin_castSucc_covBy_succ {n : ℕ} (i : Fin n) : i.castSucc ⋖ i.succ :=
  ⟨Fin.castSucc_lt_succ, fun k hik hki ↦ by
    have h1 : i.1 < k.1 := hik
    have h2 : k.1 < i.1 + 1 := hki
    omega⟩

/-- A nonempty finite subset `C : Finset P` of a partial order `P` is a covering chain if and only
if its elements can be enumerated as a covering sequence `a 0 ⋖ a 1 ⋖ ⋯ ⋖ a n`. -/
theorem isCoveringChainSet_iff_exists_covBy_seq {P : Type*} [PartialOrder P] {C : Finset P}
    (hC : C.Nonempty) :
    IsCoveringChainSet P (C : Set P) ↔
      ∃ (n : ℕ) (a : Fin (n + 1) → P),
        Set.range a = (C : Set P) ∧ ∀ i : Fin n, a i.castSucc ⋖ a i.succ := by
  constructor
  · rintro ⟨hchain, hcov⟩
    classical
    let n := C.card - 1
    have hn : C.card = n + 1 := (Nat.sub_add_cancel (Finset.Nonempty.card_pos hC)).symm
    let instFin : Fintype (C : Set P) := Fintype.ofFinset C fun _ ↦ Iff.rfl
    let instLin : LinearOrder (C : Set P) :=
      { Subtype.partialOrder _ with
        le_total := fun x y ↦ hchain.total x.2 y.2
        toDecidableLE := Classical.decRel _ }
    have hcard : @Fintype.card (C : Set P) instFin = n + 1 := by
      rw [Fintype.card_ofFinset, hn]
    let _ : LinearOrder (C : Set P) := instLin
    let _ : Fintype (C : Set P) := instFin
    let φ : Fin (n + 1) ≃o (C : Set P) := Fintype.orderIsoFinOfCardEq (C : Set P) hcard
    let e := φ.symm
    refine ⟨n, fun k ↦ (φ k : P), ?_, fun i ↦ ?_⟩
    · ext x
      simp only [Set.mem_range, Finset.mem_coe]
      exact ⟨by rintro ⟨k, rfl⟩; exact (φ k).2,
        fun hx ↦ ⟨e ⟨x, hx⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨x, hx⟩)⟩⟩
    · have hsub : φ i.castSucc ⋖ φ i.succ := by
        refine ⟨φ.lt_iff_lt.mpr Fin.castSucc_lt_succ, fun z h1 h2 ↦ ?_⟩
        have h1' : i.castSucc < e z := by
          simpa only [e, OrderIso.symm_apply_apply] using e.lt_iff_lt.mpr h1
        have h2' : e z < i.succ := by
          simpa only [e, OrderIso.symm_apply_apply] using e.lt_iff_lt.mpr h2
        exact (fin_castSucc_covBy_succ i).2 h1' h2'
      exact hcov (φ i.castSucc) (φ i.succ) hsub
  · rintro ⟨n, a, hrange, ha⟩
    have hmono : StrictMono a := strictMono_of_covBy_seq ha
    have hchain : IsChain (· ≤ ·) (C : Set P) := by
      rw [← hrange]
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
      rcases le_total i j with hij | hji
      · exact .inl (hmono.monotone hij)
      · exact .inr (hmono.monotone hji)
    refine ⟨hchain, fun x y hxy ↦ ?_⟩
    have hx_mem : (x : P) ∈ Set.range a := hrange.symm ▸ x.2
    have hy_mem : (y : P) ∈ Set.range a := hrange.symm ▸ y.2
    obtain ⟨i, hi⟩ := hx_mem
    obtain ⟨j, hj⟩ := hy_mem
    have hij_lt : i < j := by
      by_contra hnot
      have hji : j ≤ i := le_of_not_gt hnot
      have hyx : (y : P) ≤ (x : P) := hj ▸ hi ▸ hmono.monotone hji
      exact not_le_of_gt (show (x : P) < (y : P) from hxy.lt) hyx
    have hin : i.1 < n := by omega
    let i' : Fin n := ⟨i.1, hin⟩
    have hi_eq : i'.castSucc = i := Fin.ext rfl
    rcases eq_or_lt_of_le (show i'.succ ≤ j from hij_lt) with hsucc_eq | hsucc_lt
    · rw [← hi, ← hj, ← hi_eq, ← hsucc_eq]
      exact ha i'
    · have hmid_mem : a i'.succ ∈ (C : Set P) := hrange ▸ ⟨i'.succ, rfl⟩
      have hlt1 : x < ⟨a i'.succ, hmid_mem⟩ := by
        change (x : P) < a i'.succ
        rw [← hi, ← hi_eq]
        exact hmono Fin.castSucc_lt_succ
      have hlt2 : (⟨a i'.succ, hmid_mem⟩ : C) < y := by
        change a i'.succ < (y : P)
        rw [← hj]
        exact hmono hsucc_lt
      exact (hxy.2 hlt1 hlt2).elim

/-- **Maximal-chain covering-sequence characterization**: a nonempty finite subset `C : Finset P` of
a finite partial order `P` belongs to `maximalChains P` if and only if its elements can be
enumerated as a covering sequence `a 0 ⋖ a 1 ⋖ ⋯ ⋖ a n` where `a 0` is minimal in `P` and
`a (Fin.last n)` is maximal in `P`. -/
theorem mem_maximalChains_iff_exists_covBy_seq {P : Type*} [PartialOrder P] [Fintype P]
    {C : Finset P} (hC : C.Nonempty) :
    C ∈ maximalChains P ↔
      ∃ (n : ℕ) (a : Fin (n + 1) → P),
        Set.range a = (C : Set P) ∧ (∀ i : Fin n, a i.castSucc ⋖ a i.succ) ∧
          Minimal ⊤ (a 0) ∧ Maximal ⊤ (a (Fin.last n)) := by
  rw [mem_maximalChains_iff]
  constructor
  · intro hmax
    obtain ⟨n, a, hrange, ha⟩ :=
      (isCoveringChainSet_iff_exists_covBy_seq hC).mp (isCoveringChainSet_of_isMaxChain hmax)
    have hleast := isLeast_range_of_covBy_seq ha
    have hgreat := isGreatest_range_of_covBy_seq ha
    refine ⟨n, a, hrange, ha, ⟨trivial, fun z _ hza ↦ ?_⟩, ⟨trivial, fun z _ haz ↦ ?_⟩⟩
    · have hins : IsChain (· ≤ ·) (insert z (C : Set P)) :=
        hmax.isChain.insert fun w hw _ ↦ .inl (hza.trans (hleast.2 (hrange.symm ▸ hw)))
      have hzC : z ∈ (C : Set P) := hmax.2 hins (Set.subset_insert z _) ▸ Set.mem_insert z _
      exact hleast.2 (hrange.symm ▸ hzC)
    · have hins : IsChain (· ≤ ·) (insert z (C : Set P)) :=
        hmax.isChain.insert fun w hw _ ↦ .inr ((hgreat.2 (hrange.symm ▸ hw)).trans haz)
      have hzC : z ∈ (C : Set P) := hmax.2 hins (Set.subset_insert z _) ▸ Set.mem_insert z _
      exact hgreat.2 (hrange.symm ▸ hzC)
  · rintro ⟨n, a, hrange, ha, hmin, hmax⟩
    have hcov : IsCoveringChainSet P (C : Set P) :=
      (isCoveringChainSet_iff_exists_covBy_seq hC).mpr ⟨n, a, hrange, ha⟩
    refine ⟨hcov.isChain, fun D hD hCD ↦ Set.Subset.antisymm hCD fun z hzD ↦ ?_⟩
    classical
    have haD : ∀ k : Fin (n + 1), a k ∈ D := fun k ↦ hCD (hrange ▸ ⟨k, rfl⟩)
    have ha0_le : a 0 ≤ z := by
      rcases hD.total (haD 0) hzD with h | h
      · exact h
      · exact hmin.le_of_le trivial h
    have hz_last : z ≤ a (Fin.last n) := by
      rcases hD.total hzD (haD (Fin.last n)) with h | h
      · exact h
      · exact hmax.le_of_ge trivial h
    let S : Finset (Fin (n + 1)) := Finset.univ.filter fun k ↦ a k ≤ z
    have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ha0_le⟩⟩
    set k := S.max' hSne
    have hk_le : a k ≤ z := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    by_cases hklast : k = Fin.last n
    · rw [← hrange]
      exact ⟨Fin.last n, le_antisymm (hklast ▸ hk_le) hz_last⟩
    · have hkn : k.1 < n := Fin.lt_last_iff_ne_last.mpr hklast
      let i : Fin n := ⟨k.1, hkn⟩
      have hi_cast : i.castSucc = k := Fin.ext rfl
      have hlt_succ : k < i.succ := by
        rw [← hi_cast]
        exact Fin.castSucc_lt_succ
      have hsucc_notMem : i.succ ∉ S := fun hmem ↦
        not_lt_of_ge (Finset.le_max' S i.succ hmem) hlt_succ
      have hnot_le : ¬ a i.succ ≤ z := fun hle ↦
        hsucc_notMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      have hz_le_succ : z ≤ a i.succ := (hD.total hzD (haD i.succ)).resolve_right hnot_le
      have hi_le : a i.castSucc ≤ z := by
        rw [hi_cast]
        exact hk_le
      rw [← hrange]
      rcases (ha i).eq_or_eq hi_le hz_le_succ with hz_eq | hz_eq
      · exact ⟨i.castSucc, hz_eq.symm⟩
      · exact ⟨i.succ, hz_eq.symm⟩

/-- Concrete counterexample on `Fin 3` showing that a nonempty non-maximal chain need not admit a
covering enumeration: `{0, 2}` is a chain of cardinality `2` with minimum `0` and maximum `2`, yet
is not a covering chain and cannot be ordered as `a 0 ⋖ ⋯ ⋖ a n` in `Fin 3`. -/
theorem fin_three_chain_zero_two_not_covBy_seq :
    (({0, 2} : Finset (Fin 3)).Nonempty ∧
      IsChain (· ≤ ·) (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) ∧
      IsLeast (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) (0 : Fin 3) ∧
      IsGreatest (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) (2 : Fin 3) ∧
      ({0, 2} : Finset (Fin 3)).card = 2) ∧
    ¬ IsCoveringChainSet (Fin 3) (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) ∧
    ¬ ∃ (n : ℕ) (a : Fin (n + 1) → Fin 3),
        Set.range a = (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) ∧
          ∀ i : Fin n, a i.castSucc ⋖ a i.succ := by
  have hne : ({0, 2} : Finset (Fin 3)).Nonempty := ⟨0, by simp⟩
  have hch : IsChain (· ≤ ·) (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) :=
    fun x _ y _ _ ↦ le_total x y
  have hleast : IsLeast (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) (0 : Fin 3) :=
    ⟨by simp, fun x _ ↦ Fin.zero_le x⟩
  have hgreat : IsGreatest (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) (2 : Fin 3) :=
    ⟨by simp, fun x _ ↦ Fin.le_last x⟩
  have hcard : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have hnot_seq :
      ¬ ∃ (n : ℕ) (a : Fin (n + 1) → Fin 3),
          Set.range a = (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) ∧
            ∀ i : Fin n, a i.castSucc ⋖ a i.succ := by
    rintro ⟨n, a, hrange, ha⟩
    have hn : n = 1 := by
      have hc := card_eq_of_range_covBy_seq hrange ha
      omega
    subst hn
    have ha0 : a 0 = 0 := IsLeast.unique (hrange ▸ isLeast_range_of_covBy_seq ha) hleast
    have ha1 : a 1 = 2 := IsGreatest.unique (hrange ▸ isGreatest_range_of_covBy_seq ha) hgreat
    have h02 : (0 : Fin 3) ⋖ (2 : Fin 3) := ha0 ▸ ha1 ▸ ha 0
    exact h02.2 (show (0 : Fin 3) < 1 by decide) (show (1 : Fin 3) < 2 by decide)
  have hnot_cov : ¬ IsCoveringChainSet (Fin 3) (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) :=
    fun hcov ↦ hnot_seq ((isCoveringChainSet_iff_exists_covBy_seq hne).mp hcov)
  exact ⟨⟨hne, hch, hleast, hgreat, hcard⟩, hnot_cov, hnot_seq⟩

end CoveringChains

end Papers.arxiv_2305_17541
