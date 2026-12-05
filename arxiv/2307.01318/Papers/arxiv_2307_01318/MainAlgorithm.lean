module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisao Tamaki, "A contraction-recursive
   algorithm for treewidth", arXiv:2307.01318, https://arxiv.org/abs/2307.01318. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01318.EdgeSelection
public import Papers.arxiv_2307_01318.HeuristicPID

import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Sort
import Mathlib.Data.Set.Card
import PaperLib.Combinatorics.GraphMinor.Treewidth
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination

/-!
# Contraction-Recursive Treewidth Algorithm and Main Iteration (Section 3)

This module formalizes Section 3 (`sec:main`, `main.tex:510-666`) of Tamaki's paper together with
concrete non-degenerate witnesses verifying joint satisfiability across the core predicates and
algorithms:

1. **Minimal contraction certificates** (`main.tex:212-217`, `518-519`, `551-552`):
   `IsMinimalContraction`, contraction-transitivity lifting (`IsMinimalContraction.of_contraction`),
   the base inductive step (`IsMinimalContraction.self_of_forall_contractEdge_le`), and existence of
   minimal `k`-treewidth contractions (`exists_isMinimalContraction_of_le_treewidth`).
2. **Procedure `RTW(G, k, P)` (Algorithm 2, `alg:basic`, `main.tex:544-581`)**:
   - `RTWResult`, edge ordering via `edgeValue` (`edgeValueOnEdge`, `orderedEdges`),
   - `rtwLoop` implementing the edge-contraction loop using `contractPMCs` (Section 7) and
     `uncontractPMCs` (Section 6),
   - `rtwFin` and `rtw` implementing well-founded recursion on `|V(G)|` with HPID exact decision
     `SmallFeasibleGen` (Section 4) as `s.finish()`,
   - Complete soundness, completeness, and certificate correctness (`rtw_correct`,
     `rtw_yes_iff_treewidth_le`, and the Algorithm 2 invariant `rtw_correct_of_le_succ`).
3. **Main iteration for computing `tw(G)` (Algorithm 1, `alg:main`, `main.tex:521-539`)**:
   - `MainResult`, `initialMinimalPMCs`, `mainIterationLoop`, `mainIteration`,
   - Exactness and dual certificate correctness (`mainIteration_correct`): computes `G.treewidth`
     together with a PMC set `P ⊆ Π(G)` certifying `tw_P(G) = tw(G)` and (whenever `0 < tw(G)`) a
     minimal contraction `H` of `G` with `tw(H) = tw(G)`.
4. **Concrete non-degenerate witnesses**:
   - `cycle4Graph` (`C_4`): joint witness for `IsMinimalSeparator`, `IsAlmostClique`,
     `IsSafeSeparator`, `SmallFeasibleGen`, `rtw` (both `yes` and `no`), and `mainIteration`.
   - `diamondGraph` (`K_4 \ {1, 3}`): positive joint-hypothesis witness for the repaired
     almost-clique contraction theorem
     `treewidth_contractEdge_eq_of_almostClique_isMinimalSeparator`.

## Main definitions

- `Papers.arxiv_2307_01318.IsMinimalContraction`
- `Papers.arxiv_2307_01318.RTWResult`
- `Papers.arxiv_2307_01318.rtw`
- `Papers.arxiv_2307_01318.MainResult`
- `Papers.arxiv_2307_01318.mainIteration`

## Main results

- `Papers.arxiv_2307_01318.exists_isMinimalContraction_of_le_treewidth`
- `Papers.arxiv_2307_01318.rtw_correct`
- `Papers.arxiv_2307_01318.rtw_yes_iff_treewidth_le`
- `Papers.arxiv_2307_01318.mainIteration_correct`
- `Papers.arxiv_2307_01318.cycle4Graph_witness`
- `Papers.arxiv_2307_01318.diamondGraph_almostClique_witness`
-/

public section

namespace Papers.arxiv_2307_01318

open SimpleGraph

/-! ### 1. Minimal Contraction Certificates (`main.tex:212-217`, `518-519`) -/

section MinimalContractions

variable {U V W : Type*}

/-- A finite graph `H` on vertex type `W` is a **minimal `k`-treewidth contraction** of `G` if
`H` is a contraction of `G`, `H.treewidth = k`, and every single-edge contraction `H / e`
(`e ∈ H.edgeSet`) has strictly smaller treewidth `(H.contractEdge e).treewidth < k`
(`main.tex:212-217`, `551-552`). -/
def IsMinimalContraction [Finite W] (G : SimpleGraph V) (H : SimpleGraph W)
    (k : ℕ) : Prop :=
  IsContractionOf H G ∧ H.treewidth = k ∧ ∀ e ∈ H.edgeSet, (H.contractEdge e).treewidth < k

/-- Characterization of `IsMinimalContraction`. -/
theorem isMinimalContraction_iff [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} :
    IsMinimalContraction G H k ↔
      IsContractionOf H G ∧ H.treewidth = k ∧
        ∀ e ∈ H.edgeSet, (H.contractEdge e).treewidth < k := Iff.rfl

/-- A minimal `k`-treewidth contraction of `G` certifies the lower bound `k ≤ G.treewidth`. -/
theorem IsMinimalContraction.le_treewidth [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} (h : IsMinimalContraction G H k) : k ≤ G.treewidth :=
  h.2.1 ▸ h.1.treewidth_le

/-- Lifting a minimal contraction of a contraction `H` of `G` directly to `G` (Algorithm 2,
`main.tex:562-563`). -/
theorem IsMinimalContraction.of_contraction [Finite U]
    {G : SimpleGraph V} {H : SimpleGraph W} {F : SimpleGraph U} {k : ℕ}
    (hF : IsMinimalContraction H F k) (hHG : IsContractionOf H G) :
    IsMinimalContraction G F k :=
  ⟨hF.1.trans hHG, hF.2.1, hF.2.2⟩

/-- Transporting `IsMinimalContraction` along a graph isomorphism on `G`. -/
theorem IsMinimalContraction.congr_graph [Finite W]
    {G₁ : SimpleGraph U} {G₂ : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (e : G₁ ≃g G₂) (h : IsMinimalContraction G₁ H k) :
    IsMinimalContraction G₂ H k := by
  have hG₁G₂ : IsContractionOf G₁ G₂ :=
    (IsContractionOf.refl G₂).congr_left e
  exact h.of_contraction hG₁G₂

/-- If a graph has no edges (`G.edgeSet = ∅`), its treewidth is `0`. -/
theorem treewidth_eq_zero_of_edgeSet_empty [Finite V] {G : SimpleGraph V}
    (hE : G.edgeSet = ∅) : G.treewidth = 0 := by
  rw [edgeSet_eq_empty.mp hE]
  exact treewidth_bot

/-- **Algorithm 2 base step (`main.tex:577-579`)**: if `k < G.treewidth` and every single-edge
contraction `G / e` (`e ∈ G.edgeSet`) has treewidth `≤ k`, then `G.treewidth = k + 1` and `G`
itself is a minimal `(k + 1)`-treewidth contraction of `G`. -/
theorem IsMinimalContraction.self_of_forall_contractEdge_le [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hgt : k < G.treewidth)
    (hall : ∀ e ∈ G.edgeSet, (G.contractEdge e).treewidth ≤ k) :
    IsMinimalContraction G G (k + 1) := by
  have hne : G.edgeSet.Nonempty := by
    by_contra hemp
    have h0 := treewidth_eq_zero_of_edgeSet_empty (Set.not_nonempty_iff_eq_empty.mp hemp)
    omega
  obtain ⟨e₀, he₀⟩ := hne
  have hup : G.treewidth ≤ (G.contractEdge e₀).treewidth + 1 :=
    treewidth_le_treewidth_contractEdge_add_one he₀
  have he₀_le := hall e₀ he₀
  have htw : G.treewidth = k + 1 := by omega
  exact ⟨IsContractionOf.refl G, htw, fun e he ↦ Nat.lt_succ_of_le (hall e he)⟩

/-- **Existence of minimal `k`-treewidth contractions (`main.tex:212-217`)**: for every finite graph
`G` and every `k` with `0 < k ≤ G.treewidth`, there exists a minimal `k`-treewidth contraction `H`
of `G` on `Fin m` with `m ≤ Nat.card V`. -/
theorem exists_isMinimalContraction_of_le_treewidth.{u} {V : Type u} [Finite V]
    (G : SimpleGraph V) {k : ℕ} (hk0 : 0 < k) (hk : k ≤ G.treewidth) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)), m ≤ Nat.card V ∧ IsMinimalContraction G H k := by
  have haux : ∀ n : ℕ, ∀ (W : Type u) [Finite W] (F : SimpleGraph W),
      Nat.card W ≤ n → k ≤ F.treewidth →
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)), m ≤ Nat.card W ∧ IsMinimalContraction F H k := by
    intro n
    induction n with
    | zero =>
      intro W _ F hcard hF
      have h0 : Nat.card W = 0 := Nat.le_zero.mp hcard
      have hle := F.treewidth_le_natCard_sub_one
      omega
    | succ n ih =>
      intro W _ F hcard hF
      by_cases hex : ∃ e ∈ F.edgeSet, k ≤ (F.contractEdge e).treewidth
      · obtain ⟨e, he, hke⟩ := hex
        have hlt : Nat.card (Quotient (edgeSetoid e)) < Nat.card W := by
          induction e using Sym2.ind with
          | _ u v =>
            have h := (F.mem_edgeSet.mp he).natCard_quotient_edgeSetoid_add_one
            omega
        obtain ⟨m, H, hm, hmin⟩ := ih (Quotient (edgeSetoid e)) (F.contractEdge e) (by omega) hke
        exact ⟨m, H, hm.trans hlt.le, hmin.of_contraction (IsContractionOf.of_contractEdge he)⟩
      · push Not at hex
        have hF_eq : F.treewidth = k := by
          have hne : F.edgeSet.Nonempty := by
            by_contra hemp
            have h0 := treewidth_eq_zero_of_edgeSet_empty (Set.not_nonempty_iff_eq_empty.mp hemp)
            omega
          obtain ⟨e₀, he₀⟩ := hne
          have hup := treewidth_le_treewidth_contractEdge_add_one he₀
          have hlt := hex e₀ he₀
          omega
        let _ : Fintype W := Fintype.ofFinite W
        let eW : W ≃ Fin (Nat.card W) :=
          (Fintype.equivFin W).trans (finCongr (Nat.card_eq_fintype_card.symm))
        let H : SimpleGraph (Fin (Nat.card W)) := F.map eW.toEmbedding
        have hiso : H ≃g F := (Iso.map eW F).symm
        have hmin : IsMinimalContraction F H k := by
          refine ⟨(IsContractionOf.refl F).congr_left hiso, by rw [hiso.treewidth_eq, hF_eq],
            fun e he ↦ ?_⟩
          let e' : Sym2 W := Sym2.map hiso e
          have he' : e' ∈ F.edgeSet := by
            induction e using Sym2.ind with
            | _ a b => exact hiso.map_adj_iff.mpr (H.mem_edgeSet.mp he)
          have hinv : Sym2.map hiso.symm e' = e := by
            dsimp only [e']
            rw [Sym2.map_map]
            have hid : (hiso.symm : W → Fin (Nat.card W)) ∘ hiso = id :=
              funext fun x ↦ hiso.symm_apply_apply x
            rw [hid, Sym2.map_id]; rfl
          let fwd : Quotient (edgeSetoid e) → Quotient (edgeSetoid e') :=
            Quotient.lift (fun a ↦ contractProj e' (hiso a)) (by
              intro a b hab
              rcases hab with rfl | hpair
              · rfl
              · apply Quotient.sound; right
                have h1 : Sym2.map hiso s(a, b) = s(hiso a, hiso b) := rfl
                rw [← h1, hpair])
          let bwd : Quotient (edgeSetoid e') → Quotient (edgeSetoid e) :=
            Quotient.lift (fun a ↦ contractProj e (hiso.symm a)) (by
              intro a b hab
              rcases hab with rfl | hpair
              · rfl
              · apply Quotient.sound; right
                have h1 : Sym2.map hiso.symm s(a, b) = s(hiso.symm a, hiso.symm b) := rfl
                rw [← hinv, ← h1, hpair])
          have hbf : ∀ z : Fin (Nat.card W), bwd (fwd ⟦z⟧) = ⟦z⟧ := fun z ↦
            congrArg (contractProj e) (hiso.symm_apply_apply z)
          have hiso_c : H.contractEdge e ≃g F.contractEdge e' :=
            { toEquiv :=
                { toFun := fwd
                  invFun := bwd
                  left_inv := fun q ↦ by
                    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
                    exact hbf a
                  right_inv := fun q ↦ by
                    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
                    exact congrArg (contractProj e') (hiso.apply_symm_apply a) }
              map_rel_iff' := fun {q₁ q₂} ↦ by
                obtain ⟨a, rfl⟩ := Quotient.exists_rep q₁
                obtain ⟨b, rfl⟩ := Quotient.exists_rep q₂
                constructor
                · rintro ⟨hne, x, y, hxy, hx, hy⟩
                  exact ⟨fun hEq ↦ hne (congrArg fwd hEq), hiso.symm x, hiso.symm y,
                    hiso.symm.map_adj_iff.mpr hxy,
                    (congrArg bwd hx).trans (hbf a),
                    (congrArg bwd hy).trans (hbf b)⟩
                · rintro ⟨hne, x, y, hxy, hx, hy⟩
                  have hne' : fwd ⟦a⟧ ≠ fwd ⟦b⟧ := fun hEq ↦
                    hne ((hbf a).symm.trans ((congrArg bwd hEq).trans (hbf b)))
                  exact ⟨hne', hiso x, hiso y, hiso.map_adj_iff.mpr hxy,
                    congrArg fwd hx, congrArg fwd hy⟩ }
          rw [hiso_c.treewidth_eq]
          exact hex e' he'
        exact ⟨Nat.card W, H, le_rfl, hmin⟩
  exact haux (Nat.card V) V G le_rfl hk

end MinimalContractions

/-! ### 2. Algorithm 2: `RTW(G, k, P)` (`alg:basic`, `main.tex:544-581`) -/

section RTWAlgorithm

variable {V W : Type*}

/-- Output of the contraction-recursive treewidth decision procedure `RTW(G, k, P)`
(Algorithm 2, `alg:basic`, `main.tex:544-581`): either `yes P'` with a PMC set `P' ⊆ Π(G)`
certifying `tw_{P'}(G) ≤ k`, or `no m H` with a minimal `(k + 1)`-contraction `H` of `G`
on `Fin m`. -/
inductive RTWResult (V : Type*) where
  | yes (P : Set (Set V))
  | no (m : ℕ) (H : SimpleGraph (Fin m))

/-- Transporting a PMC set along a graph isomorphism does not increase `pmcTreewidth`. -/
private theorem pmcTreewidth_image_le_of_iso {A B : Type*}
    {G₁ : SimpleGraph A} {G₂ : SimpleGraph B} (φ : G₁ ≃g G₂) (Q : Set (Set A)) :
    pmcTreewidth G₂ ((fun X : Set A ↦ φ '' X) '' Q) ≤ pmcTreewidth G₁ Q := by
  by_cases htop : pmcTreewidth G₁ Q = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨m, T, bag, hA, hW⟩ :=
      exists_admitsTD_of_pmcTreewidth_lt_top (lt_top_iff_ne_top.mpr htop)
    let bag' : Fin m → Set B := fun i ↦ φ '' bag i
    have hTD' : G₂.IsTreeDecomposition T bag' := by
      refine ⟨hA.isTreeDecomposition.isTree, ?_, ?_, ?_⟩
      · ext b
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true, bag', Set.mem_image]
        obtain ⟨i, hi⟩ := hA.isTreeDecomposition.exists_mem_of_vertex (φ.symm b)
        exact ⟨i, φ.symm b, hi, φ.apply_symm_apply b⟩
      · intro b₁ b₂ hb
        obtain ⟨i, h₁, h₂⟩ := hA.isTreeDecomposition.exists_bag_of_adj
          (φ.symm.map_adj_iff.mpr hb)
        exact ⟨i, ⟨φ.symm b₁, h₁, φ.apply_symm_apply b₁⟩,
          ⟨φ.symm b₂, h₂, φ.apply_symm_apply b₂⟩⟩
      · intro b
        have hEq : {i : Fin m | b ∈ bag' i} = {i : Fin m | φ.symm b ∈ bag i} := by
          ext i; simp only [Set.mem_ofPred_eq, bag', Set.mem_image]
          exact ⟨fun ⟨a, ha, hab⟩ ↦ by rw [← hab, φ.symm_apply_apply]; exact ha,
            fun h ↦ ⟨φ.symm b, h, φ.apply_symm_apply b⟩⟩
        rw [hEq]
        exact hA.isTreeDecomposition.preconnected_fiber (φ.symm b)
    have hA' : AdmitsTD G₂ ((fun X : Set A ↦ φ '' X) '' Q) T bag' :=
      admitsTD_iff.mpr ⟨hTD', fun i ↦ ⟨bag i, hA.bag_mem i, rfl⟩⟩
    refine (pmcTreewidth_le_of_admitsTD hA').trans ?_
    rw [← hW, weightedWidth_le_iff]
    intro i
    have hcard : (bag' i).ncard = (bag i).ncard := Set.ncard_image_of_injective _ φ.injective
    change (((bag' i).ncard - 1 : ℕ) : ℕ∞) ≤ weightedWidth (fun U ↦ U.ncard - 1) bag
    rw [hcard]
    exact le_weightedWidth (ω := fun U ↦ U.ncard - 1) bag i

/-- Transporting a PMC set along a graph isomorphism preserves `pmcs` and `pmcTreewidth`. -/
private theorem pmcTreewidth_image_of_iso {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (P : Set (Set V)) :
    let P' : Set (Set W) := (fun X : Set V ↦ e '' X) '' P
    (P ⊆ pmcs G → P' ⊆ pmcs H) ∧ pmcTreewidth H P' = pmcTreewidth G P := by
  let P' : Set (Set W) := (fun X : Set V ↦ e '' X) '' P
  have hsub : P ⊆ pmcs G → P' ⊆ pmcs H := by
    rintro hP _ ⟨X, hX, rfl⟩
    exact mem_pmcs_iff.mpr ((isPMC_image_iff_of_iso e).mpr (mem_pmcs_iff.mp (hP hX)))
  refine ⟨hsub, le_antisymm (pmcTreewidth_image_le_of_iso e P) ?_⟩
  have hback : (fun Y : Set W ↦ e.symm '' Y) '' P' = P := by
    ext X
    simp only [P', Set.mem_image]
    constructor
    · rintro ⟨_, ⟨X₀, hX₀, rfl⟩, rfl⟩
      have hEq : e.symm '' (e '' X₀) = X₀ := by
        ext v; simp [e.symm_apply_apply]
      rwa [hEq]
    · intro hX
      exact ⟨e '' X, ⟨X, hX, rfl⟩, by ext v; simp [e.symm_apply_apply]⟩
  have hle2 := pmcTreewidth_image_le_of_iso e.symm P'
  rwa [hback] at hle2

/-- The symmetric edge value on `Sym2 V` (returning `edgeValue G u v huv` for edges of `G` and
`0` otherwise), used to order candidate contraction edges in Algorithm 2 (`main.tex:558`,
`1008-1010`). -/
noncomputable def edgeValueOnEdge (G : SimpleGraph V) (e : Sym2 V) : ℚ :=
  by
    classical
    exact Sym2.lift ⟨fun u v ↦ if h : G.Adj u v then edgeValue G u v h else 0, by
      intro u v
      by_cases huv : G.Adj u v
      · have hvu : G.Adj v u := huv.symm
        simp only [huv, hvu, ↓reduceDIte]
        exact edgeValue_symm huv
      · have hvu : ¬ G.Adj v u := fun h ↦ huv h.symm
        simp only [huv, hvu, ↓reduceDIte]⟩ e

/-- Candidate contraction edges of `G : SimpleGraph (Fin n)` sorted in non-decreasing order of
`edgeValueOnEdge` (`main.tex:558`, `1008-1010`). -/
noncomputable def orderedEdges {n : ℕ} (G : SimpleGraph (Fin n)) : List (Sym2 (Fin n)) :=
  by
    classical
    exact (Finset.univ.filter fun e : Sym2 (Fin n) ↦ e ∈ G.edgeSet).toList.mergeSort
      (fun e₁ e₂ ↦ decide (edgeValueOnEdge G e₁ ≤ edgeValueOnEdge G e₂))

/-- `orderedEdges G` contains precisely the edges of `G`. -/
theorem mem_orderedEdges_iff {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ orderedEdges G ↔ e ∈ G.edgeSet := by
  classical
  unfold orderedEdges
  rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList, Finset.mem_filter]
  simp

/-- The **edge-contraction `for` loop** of Algorithm 2 (`alg:basic`, `main.tex:559-573`):
iterating over candidate edges `e ∈ es`, contracts the current PMC pool `acc` via `contractPMCs`,
recursively solves `G / e`, returns immediately on a negative contraction certificate `no m H`,
or uncontracts a positive certificate `Ψ` via `uncontractPMCs` and imports it into `acc`. -/
noncomputable def rtwLoop {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (solve : (e : Sym2 (Fin n)) → e ∈ G.edgeSet → Set (Set (Quotient (edgeSetoid e))) →
      RTWResult (Quotient (edgeSetoid e)))
    (acc : Set (Set (Fin n))) :
    (es : List (Sym2 (Fin n))) → (∀ e ∈ es, e ∈ G.edgeSet) →
    Sum (RTWResult (Fin n)) (Set (Set (Fin n)))
  | [], _ => Sum.inr acc
  | e :: rest, hes =>
    by
      classical
      let he : e ∈ G.edgeSet := hes e (List.mem_cons_self ..)
      let Θ := contractPMCs G (contractProj e) acc
      exact match solve e he Θ with
      | .no m H => Sum.inl (.no m H)
      | .yes Ψ =>
        let Ψ' := uncontractPMCs G (contractProj e) Ψ
        let acc' := acc ∪ Ψ'
        if pmcTreewidth G acc' ≤ (k : ℕ∞) then
          Sum.inl (.yes acc')
        else
          rtwLoop G k solve acc' rest fun e' he' ↦ hes e' (List.mem_cons_of_mem _ he')

/-- Soundness and completeness invariant for `rtwLoop` (`main.tex:559-573`). -/
private theorem rtwLoop_spec {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ}
    {solve : (e : Sym2 (Fin n)) → e ∈ G.edgeSet → Set (Set (Quotient (edgeSetoid e))) →
      RTWResult (Quotient (edgeSetoid e))}
    (hsolve : ∀ (e : Sym2 (Fin n)) (he : e ∈ G.edgeSet) (Θ : Set (Set (Quotient (edgeSetoid e)))),
      Θ ⊆ pmcs (G.contractEdge e) →
      match solve e he Θ with
      | .yes Ψ => Ψ ⊆ pmcs (G.contractEdge e) ∧ pmcTreewidth (G.contractEdge e) Ψ ≤ (k : ℕ∞)
      | .no _ H => IsMinimalContraction (G.contractEdge e) H (k + 1))
    {acc : Set (Set (Fin n))} (hacc : acc ⊆ pmcs G)
    (es : List (Sym2 (Fin n))) (hes : ∀ e ∈ es, e ∈ G.edgeSet) :
    match rtwLoop G k solve acc es hes with
    | Sum.inl (.yes P') => P' ⊆ pmcs G ∧ pmcTreewidth G P' ≤ (k : ℕ∞)
    | Sum.inl (.no _ H) => IsMinimalContraction G H (k + 1)
    | Sum.inr acc' => acc' ⊆ pmcs G ∧ ∀ e ∈ es, (G.contractEdge e).treewidth ≤ k := by
  classical
  induction es generalizing acc with
  | nil =>
    exact ⟨hacc, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons e rest ih =>
    unfold rtwLoop
    dsimp only
    have he : e ∈ G.edgeSet := hes e (List.mem_cons_self ..)
    have hcon := IsContractor.of_mem_edgeSet he
    have hΘsub : contractPMCs G (contractProj e) acc ⊆ pmcs (G.contractEdge e) := by
      rw [← hcon.2]; exact contractPMCs_subset_pmcs G (contractProj e) acc
    have hres := hsolve e he (contractPMCs G (contractProj e) acc) hΘsub
    cases hcall : solve e he (contractPMCs G (contractProj e) acc) with
    | no m H =>
      rw [hcall] at hres
      exact hres.of_contraction (IsContractionOf.of_contractEdge he)
    | yes Ψ =>
      rw [hcall] at hres
      dsimp only
      have hΨ'sub : uncontractPMCs G (contractProj e) Ψ ⊆ pmcs G :=
        uncontractPMCs_subset_pmcs G (contractProj e) Ψ
      have hacc' : acc ∪ uncontractPMCs G (contractProj e) Ψ ⊆ pmcs G :=
        Set.union_subset hacc hΨ'sub
      have he_tw : (G.contractEdge e).treewidth ≤ k := by
        have hle := (treewidth_le_pmcTreewidth (G.contractEdge e) Ψ).trans hres.2
        exact_mod_cast hle
      by_cases hle : pmcTreewidth G (acc ∪ uncontractPMCs G (contractProj e) Ψ) ≤ (k : ℕ∞)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
        exact ⟨hacc', hle⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
        have hih := ih hacc' fun e' he' ↦ hes e' (List.mem_cons_of_mem _ he')
        cases hloop : rtwLoop G k solve (acc ∪ uncontractPMCs G (contractProj e) Ψ) rest
            (fun e' he' ↦ hes e' (List.mem_cons_of_mem _ he')) with
        | inl res =>
          rw [hloop] at hih
          cases res with
          | yes P' => exact hih
          | no m H => exact hih
        | inr acc_end =>
          rw [hloop] at hih
          refine ⟨hih.1, fun e' he' ↦ ?_⟩
          rcases List.mem_cons.mp he' with rfl | hrest
          · exact he_tw
          · exact hih.2 e' hrest

/-- Single recursive edge-contraction call step inside `rtwFin`, reindexing `G / e` to `Fin m`
with `m < n`. -/
private noncomputable def rtwStep (n : ℕ) (G : SimpleGraph (Fin n))
    (recCall : ∀ m < n, SimpleGraph (Fin m) → Set (Set (Fin m)) → RTWResult (Fin m))
    (e : Sym2 (Fin n)) (he : e ∈ G.edgeSet) (Θ : Set (Set (Quotient (edgeSetoid e)))) :
    RTWResult (Quotient (edgeSetoid e)) :=
  by
    classical
    let m := Nat.card (Quotient (edgeSetoid e))
    have hm : m < n := by
      induction e using Sym2.ind with
      | _ u v =>
        have h := (G.mem_edgeSet.mp he).natCard_quotient_edgeSetoid_add_one
        rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at h
        dsimp only [m]; omega
    let _ : Fintype (Quotient (edgeSetoid e)) := Fintype.ofFinite _
    let φ : Quotient (edgeSetoid e) ≃ Fin m :=
      (Fintype.equivFin _).trans (finCongr (Nat.card_eq_fintype_card.symm))
    let Ge : SimpleGraph (Fin m) := (G.contractEdge e).map φ.toEmbedding
    let Θ' : Set (Set (Fin m)) := (fun X ↦ φ '' X) '' Θ
    exact match recCall m hm Ge Θ' with
    | .no m' H => .no m' H
    | .yes Ψ' => .yes ((fun Y ↦ φ.symm '' Y) '' Ψ')

/-- **Algorithm 2 (`rtwFin`, `alg:basic`, `main.tex:544-581`)** on `Fin n` by strong recursion on
`n = |V(G)|`. Combines early width checking, edge-value-ordered contraction recursion with
`contractPMCs` and `uncontractPMCs`, and exact HPID termination via `SmallFeasibleGen`. -/
noncomputable def rtwFin (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ)
    (P : Set (Set (Fin n))) : RTWResult (Fin n) :=
  by
    classical
    exact if pmcTreewidth G P ≤ (k : ℕ∞) then
      .yes P
    else
      match rtwLoop G k (rtwStep n G fun m _ Ge Θ' ↦ rtwFin m Ge k Θ') P
          (orderedEdges G) (fun e he ↦ (mem_orderedEdges_iff G e).mp he) with
      | Sum.inl res => res
      | Sum.inr _ =>
        if SmallFeasibleGen G k Set.univ then .yes (pmcs G) else .no n G
termination_by n

/-- Soundness and completeness of `rtwFin` (`alg:basic`, `main.tex:544-581`). -/
theorem rtwFin_correct (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ) (P : Set (Set (Fin n)))
    (hP : P ⊆ pmcs G) :
    match rtwFin n G k P with
    | .yes P' => P' ⊆ pmcs G ∧ pmcTreewidth G P' ≤ (k : ℕ∞) ∧ G.treewidth ≤ k
    | .no _ H => IsMinimalContraction G H (k + 1) ∧ k < G.treewidth := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold rtwFin
    by_cases hle : pmcTreewidth G P ≤ (k : ℕ∞)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      have htw : G.treewidth ≤ k := by
        have := (treewidth_le_pmcTreewidth G P).trans hle
        exact_mod_cast this
      exact ⟨hP, hle, htw⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
      let solve := rtwStep n G fun m _ Ge Θ' ↦ rtwFin m Ge k Θ'
      have hsolve : ∀ (e : Sym2 (Fin n)) (he : e ∈ G.edgeSet)
          (Θ : Set (Set (Quotient (edgeSetoid e)))),
          Θ ⊆ pmcs (G.contractEdge e) →
          match solve e he Θ with
          | .yes Ψ => Ψ ⊆ pmcs (G.contractEdge e) ∧ pmcTreewidth (G.contractEdge e) Ψ ≤ (k : ℕ∞)
          | .no _ H => IsMinimalContraction (G.contractEdge e) H (k + 1) := by
        intro e he Θ hΘ
        dsimp only [solve, rtwStep]
        let m := Nat.card (Quotient (edgeSetoid e))
        have hm : m < n := by
          induction e using Sym2.ind with
          | _ u v =>
            have h := (G.mem_edgeSet.mp he).natCard_quotient_edgeSetoid_add_one
            rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at h
            dsimp only [m]; omega
        let _ : Fintype (Quotient (edgeSetoid e)) := Fintype.ofFinite _
        let φ : Quotient (edgeSetoid e) ≃ Fin m :=
          (Fintype.equivFin _).trans (finCongr (Nat.card_eq_fintype_card.symm))
        let Ge : SimpleGraph (Fin m) := (G.contractEdge e).map φ.toEmbedding
        let hiso : G.contractEdge e ≃g Ge := Iso.map φ (G.contractEdge e)
        let Θ' : Set (Set (Fin m)) := (fun X ↦ φ '' X) '' Θ
        have hΘ'sub : Θ' ⊆ pmcs Ge := (pmcTreewidth_image_of_iso hiso Θ).1 hΘ
        have hrec := ih m hm Ge Θ' hΘ'sub
        cases hcall : rtwFin m Ge k Θ' with
        | no m' H =>
          rw [hcall] at hrec
          exact hrec.1.congr_graph hiso.symm
        | yes Ψ' =>
          rw [hcall] at hrec
          have hback := pmcTreewidth_image_of_iso hiso.symm Ψ'
          exact ⟨hback.1 hrec.1, hback.2.trans_le hrec.2.1⟩
      have hloop := rtwLoop_spec hsolve hP (orderedEdges G)
        (fun e he ↦ (mem_orderedEdges_iff G e).mp he)
      change match
          match rtwLoop G k solve P (orderedEdges G)
              (fun e he ↦ (mem_orderedEdges_iff G e).mp he) with
          | Sum.inl res => res
          | Sum.inr _ => if SmallFeasibleGen G k Set.univ then .yes (pmcs G) else .no n G with
        | .yes P' => P' ⊆ pmcs G ∧ pmcTreewidth G P' ≤ (k : ℕ∞) ∧ G.treewidth ≤ k
        | .no _ H => IsMinimalContraction G H (k + 1) ∧ k < G.treewidth
      cases hres : rtwLoop G k solve P (orderedEdges G)
          (fun e he ↦ (mem_orderedEdges_iff G e).mp he) with
      | inl r =>
        rw [hres] at hloop
        cases r with
        | yes P' =>
          have htw : G.treewidth ≤ k := by
            have := (treewidth_le_pmcTreewidth G P').trans hloop.2
            exact_mod_cast this
          exact ⟨hloop.1, hloop.2, htw⟩
        | no m H =>
          exact ⟨hloop, hloop.le_treewidth⟩
      | inr acc' =>
        rw [hres] at hloop
        by_cases hgen : SmallFeasibleGen G k Set.univ
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgen h]
          have htw : G.treewidth ≤ k := smallFeasibleGen_univ_iff.mp hgen
          refine ⟨subset_rfl, ?_, htw⟩
          rw [pmcTreewidth_pmcs_eq]
          exact_mod_cast htw
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgen]
          have hgt : k < G.treewidth :=
            Nat.lt_of_not_ge (fun h ↦ hgen (smallFeasibleGen_univ_iff.mpr h))
          have hall : ∀ e ∈ G.edgeSet, (G.contractEdge e).treewidth ≤ k := fun e he ↦
            hloop.2 e ((mem_orderedEdges_iff G e).mpr he)
          exact ⟨IsMinimalContraction.self_of_forall_contractEdge_le hgt hall, hgt⟩

/-- **Algorithm 2 (`rtw`, `alg:basic`, `main.tex:544-581`)** lifted to an arbitrary finite vertex
type `[Finite V]`. -/
noncomputable def rtw [Finite V] (G : SimpleGraph V) (k : ℕ) (P : Set (Set V)) : RTWResult V :=
  by
    classical
    let _ : Fintype V := Fintype.ofFinite V
    let n := Nat.card V
    let φ : V ≃ Fin n := (Fintype.equivFin V).trans (finCongr (Nat.card_eq_fintype_card.symm))
    let G' : SimpleGraph (Fin n) := G.map φ.toEmbedding
    let P' : Set (Set (Fin n)) := (fun X ↦ φ '' X) '' P
    exact match rtwFin n G' k P' with
    | .no m H => .no m H
    | .yes Q => .yes ((fun Y ↦ φ.symm '' Y) '' Q)

/-- **Correctness of Algorithm 2 (`rtw_correct`, `alg:basic`, `main.tex:544-581`, `653-656`)**:
for any finite graph `G`, target `k`, and `P ⊆ Π(G)`:
- if `rtw G k P = .yes P'`, then `P' ⊆ Π(G)`, `tw_{P'}(G) ≤ k`, and `G.treewidth ≤ k`;
- if `rtw G k P = .no m H`, then `H` is a minimal `(k + 1)`-treewidth contraction of `G` and
  `k < G.treewidth`. -/
theorem rtw_correct [Finite V] (G : SimpleGraph V) (k : ℕ) (P : Set (Set V)) (hP : P ⊆ pmcs G) :
    match rtw G k P with
    | .yes P' => P' ⊆ pmcs G ∧ pmcTreewidth G P' ≤ (k : ℕ∞) ∧ G.treewidth ≤ k
    | .no _ H => IsMinimalContraction G H (k + 1) ∧ k < G.treewidth := by
  classical
  unfold rtw
  let _ : Fintype V := Fintype.ofFinite V
  let n := Nat.card V
  let φ : V ≃ Fin n := (Fintype.equivFin V).trans (finCongr (Nat.card_eq_fintype_card.symm))
  let G' : SimpleGraph (Fin n) := G.map φ.toEmbedding
  let hiso : G ≃g G' := Iso.map φ G
  let P' : Set (Set (Fin n)) := (fun X ↦ φ '' X) '' P
  have hP' : P' ⊆ pmcs G' := (pmcTreewidth_image_of_iso hiso P).1 hP
  have hres := rtwFin_correct n G' k P' hP'
  dsimp only
  cases hcall : rtwFin n G' k P' with
  | no m H =>
    rw [hcall] at hres
    exact ⟨hres.1.congr_graph hiso.symm, hiso.treewidth_eq ▸ hres.2⟩
  | yes Q =>
    rw [hcall] at hres
    have hback := pmcTreewidth_image_of_iso hiso.symm Q
    exact ⟨hback.1 hres.1, hback.2.trans_le hres.2.1, hiso.treewidth_eq.symm ▸ hres.2.2⟩

/-- Exact decision equivalence for Algorithm 2 (`main.tex:514-519`): `rtw G k P` returns `yes`
iff `G.treewidth ≤ k`. -/
theorem rtw_yes_iff_treewidth_le [Finite V] {G : SimpleGraph V} {k : ℕ} {P : Set (Set V)}
    (hP : P ⊆ pmcs G) :
    (∃ P', rtw G k P = .yes P') ↔ G.treewidth ≤ k := by
  have hcor := rtw_correct G k P hP
  cases hcall : rtw G k P with
  | yes P' =>
    rw [hcall] at hcor
    exact ⟨fun _ ↦ hcor.2.2, fun _ ↦ ⟨P', rfl⟩⟩
  | no m H =>
    rw [hcall] at hcor
    refine ⟨fun ⟨_, h⟩ ↦ (by cases h), fun hle ↦ (not_lt_of_ge hle hcor.2).elim⟩

/-- Algorithm 2 precondition-preserving corollary (`main.tex:548-552`): under `P ⊆ Π(G)` and
`tw_P(G) ≤ k + 1`, `rtw G k P` either certifies `tw(G) ≤ k` or returns a minimal `(k + 1)`-
contraction `H` of `G` with `G.treewidth = k + 1`. -/
theorem rtw_correct_of_le_succ [Finite V] {G : SimpleGraph V} {k : ℕ} {P : Set (Set V)}
    (hP : P ⊆ pmcs G) (hup : pmcTreewidth G P ≤ ((k + 1 : ℕ) : ℕ∞)) :
    match rtw G k P with
    | .yes P' => P' ⊆ pmcs G ∧ pmcTreewidth G P' ≤ (k : ℕ∞) ∧ G.treewidth ≤ k
    | .no _ H => IsMinimalContraction G H (k + 1) ∧ G.treewidth = k + 1 := by
  have hcor := rtw_correct G k P hP
  have hGup : G.treewidth ≤ k + 1 := by
    have := (treewidth_le_pmcTreewidth G P).trans hup
    exact_mod_cast this
  cases hcall : rtw G k P with
  | yes P' => rw [hcall] at hcor; exact hcor
  | no m H => rw [hcall] at hcor; exact ⟨hcor.1, by omega⟩

end RTWAlgorithm

/-! ### 3. Algorithm 1: Main Iteration (`alg:main`, `main.tex:521-539`) -/

section MainIteration

variable {V : Type*}

/-- Output of Algorithm 1 (`mainIteration`, `alg:main`, `main.tex:521-539`): the exact treewidth
`width`, an upper-bound PMC certificate `pmcCert ⊆ Π(G)`, and (whenever `0 < width`) a minimal
contraction certificate `contractionCert` certifying `width ≤ tw(G)`. -/
structure MainResult (V : Type*) where
  /-- The computed treewidth of `G`. -/
  width : ℕ
  /-- A set of potential maximal cliques of `G` certifying `tw_P(G) = width`. -/
  pmcCert : Set (Set V)
  /-- A minimal `width`-contraction of `G` certifying `width ≤ tw(G)` when `0 < width`. -/
  contractionCert : Option (Σ m : ℕ, SimpleGraph (Fin m))

/-- Initial minimal tree-decomposition PMC set for Algorithm 1 (`main.tex:526-528`), obtained by
minimalizing the trivial 1-bag tree decomposition of width `Nat.card V - 1`. -/
noncomputable def initialMinimalPMCs [Finite V] (G : SimpleGraph V) : Set (Set V) :=
  by
    classical
    let T₀ : SimpleGraph (Fin 1) := ⊥
    have hT₀ : T₀.IsTree := by
      refine ⟨by rw [connected_iff]; exact ⟨fun a b ↦ by rw [Subsingleton.elim a b], ⟨0⟩⟩,
        fun _ c hc ↦ ?_⟩
      have h3 := hc.three_le_length
      have h01 := hc.getVert_injOn' (by omega : 0 ≤ c.length - 1) (by omega : 1 ≤ c.length - 1)
      exact absurd (h01 (Subsingleton.elim _ _)) (by omega)
    let bag₀ : Fin 1 → Set V := fun _ ↦ Set.univ
    have hTD₀ : G.IsTreeDecompositionOfWidthLe T₀ bag₀ (Nat.card V - 1) :=
      ⟨⟨hT₀, by ext v; simp [bag₀], fun u v _ ↦ ⟨0, trivial, trivial⟩,
        fun _ ⟨a, _⟩ ⟨b, _⟩ ↦ by rw [Subsingleton.elim a b]⟩,
       fun _ ↦ ⟨Set.toFinite _, by
        dsimp only [bag₀]
        rw [Set.ncard_univ]
        omega⟩⟩
    let hex := exists_isMinimalizationOfTD hTD₀
    let bag := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    exact Set.range bag

/-- `initialMinimalPMCs G` is a subset of `pmcs G` with `pmcTreewidth ≤ Nat.card V - 1`. -/
theorem initialMinimalPMCs_spec [Finite V] (G : SimpleGraph V) :
    initialMinimalPMCs G ⊆ pmcs G ∧
      pmcTreewidth G (initialMinimalPMCs G) ≤ ((Nat.card V - 1 : ℕ) : ℕ∞) := by
  classical
  let T₀ : SimpleGraph (Fin 1) := ⊥
  have hT₀ : T₀.IsTree := by
    refine ⟨by rw [connected_iff]; exact ⟨fun a b ↦ by rw [Subsingleton.elim a b], ⟨0⟩⟩,
      fun _ c hc ↦ ?_⟩
    have h3 := hc.three_le_length
    have h01 := hc.getVert_injOn' (by omega : 0 ≤ c.length - 1) (by omega : 1 ≤ c.length - 1)
    exact absurd (h01 (Subsingleton.elim _ _)) (by omega)
  let bag₀ : Fin 1 → Set V := fun _ ↦ Set.univ
  have hTD₀ : G.IsTreeDecompositionOfWidthLe T₀ bag₀ (Nat.card V - 1) :=
    ⟨⟨hT₀, by ext v; simp [bag₀], fun u v _ ↦ ⟨0, trivial, trivial⟩,
      fun _ ⟨a, _⟩ ⟨b, _⟩ ↦ by rw [Subsingleton.elim a b]⟩,
     fun _ ↦ ⟨Set.toFinite _, by dsimp only [bag₀]; rw [Set.ncard_univ]; omega⟩⟩
  set hex := exists_isMinimalizationOfTD hTD₀
  set m := Classical.choose hex
  set T := Classical.choose (Classical.choose_spec hex)
  set bag := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
  set hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
  have hEq : initialMinimalPMCs G = Set.range bag := rfl
  rw [hEq]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hspec.1.isMinimalTreeDecomposition.isTreeDecomposition_and_mem_pmcs.2 i
  · have hA : AdmitsTD G (Set.range bag) T bag :=
      admitsTD_iff.mpr ⟨hspec.2.1, Set.mem_range_self⟩
    refine (pmcTreewidth_le_of_admitsTD hA).trans ?_
    rw [weightedWidth_le_iff]
    intro i
    have hi : (bag i).ncard ≤ (Nat.card V - 1) + 1 := (hspec.2.2 i).2
    exact_mod_cast (show (bag i).ncard - 1 ≤ Nat.card V - 1 by omega)

/-- The descending `while` loop of Algorithm 1 (`alg:main`, `main.tex:529-537`): starting from an
upper bound `k` certified by `P`, repeatedly calls `rtw G (k - 1) P` until `rtw` returns `no`
(or `k = 0`). -/
noncomputable def mainIterationLoop [Finite V] (G : SimpleGraph V) :
    ℕ → Set (Set V) → MainResult V
  | 0, P => ⟨0, P, none⟩
  | k + 1, P =>
    match rtw G k P with
    | .no m H => ⟨k + 1, P, some ⟨m, H⟩⟩
    | .yes P' => mainIterationLoop G k P'

/-- Correctness of `mainIterationLoop` starting from any valid initial `(k, P)`. -/
theorem mainIterationLoop_correct [Finite V] (G : SimpleGraph V) (k : ℕ) (P : Set (Set V))
    (hP : P ⊆ pmcs G) (hup : pmcTreewidth G P ≤ (k : ℕ∞)) :
    let res := mainIterationLoop G k P
    res.width = G.treewidth ∧
      res.pmcCert ⊆ pmcs G ∧
      pmcTreewidth G res.pmcCert = (G.treewidth : ℕ∞) ∧
      (0 < G.treewidth →
        ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
          res.contractionCert = some ⟨m, H⟩ ∧ IsMinimalContraction G H G.treewidth) := by
  induction k generalizing P with
  | zero =>
    have htw0 : G.treewidth = 0 := by
      have h := (treewidth_le_pmcTreewidth G P).trans hup
      have h' : G.treewidth ≤ 0 := by exact_mod_cast h
      omega
    refine ⟨htw0.symm, hP, ?_, fun hpos ↦ by omega⟩
    change pmcTreewidth G P = (G.treewidth : ℕ∞)
    rw [htw0]
    exact le_antisymm hup (htw0 ▸ treewidth_le_pmcTreewidth G P)
  | succ k ih =>
    unfold mainIterationLoop
    have hcor := rtw_correct_of_le_succ hP hup
    cases hcall : rtw G k P with
    | no m H =>
      rw [hcall] at hcor
      refine ⟨hcor.2.symm, hP, ?_, fun _ ↦ ⟨m, H, rfl, hcor.2.symm ▸ hcor.1⟩⟩
      change pmcTreewidth G P = (G.treewidth : ℕ∞)
      rw [hcor.2]
      exact le_antisymm hup (hcor.2 ▸ treewidth_le_pmcTreewidth G P)
    | yes P' =>
      rw [hcall] at hcor
      exact ih P' hcor.1 hcor.2.1

/-- **Algorithm 1 (`mainIteration`, `alg:main`, `main.tex:521-539`)**: computes the exact treewidth
`G.treewidth` of any finite graph `G` with matching upper-bound PMC certificate and (when
`0 < G.treewidth`) lower-bound minimal contraction certificate. -/
noncomputable def mainIteration [Finite V] (G : SimpleGraph V) : MainResult V :=
  mainIterationLoop G (Nat.card V - 1) (initialMinimalPMCs G)

/-- **Correctness of Algorithm 1 (`mainIteration_correct`, `alg:main`, `main.tex:521-539`)**:
for every finite graph `G`, `mainIteration G` terminates with:
1. `(mainIteration G).width = G.treewidth`,
2. `(mainIteration G).pmcCert ⊆ pmcs G` and
   `pmcTreewidth G (mainIteration G).pmcCert = G.treewidth`,
3. whenever `0 < G.treewidth`, `(mainIteration G).contractionCert = some ⟨m, H⟩` where `H` is a
   minimal `G.treewidth`-contraction of `G`. -/
theorem mainIteration_correct [Finite V] (G : SimpleGraph V) :
    let res := mainIteration G
    res.width = G.treewidth ∧
      res.pmcCert ⊆ pmcs G ∧
      pmcTreewidth G res.pmcCert = (G.treewidth : ℕ∞) ∧
      (0 < G.treewidth →
        ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
          res.contractionCert = some ⟨m, H⟩ ∧ IsMinimalContraction G H G.treewidth) :=
  let ⟨hsub, hle⟩ := initialMinimalPMCs_spec G
  mainIterationLoop_correct G (Nat.card V - 1) (initialMinimalPMCs G) hsub hle

end MainIteration

/-! ### 4. Concrete Non-Degenerate Joint-Hypothesis Witnesses -/

section ConcreteWitnesses

/-- The 4-cycle graph `C_4` on `Fin 4` (`0 ~ 1 ~ 2 ~ 3 ~ 0`), a connected non-chordal graph of
treewidth `2`. -/
def cycle4Graph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- `cycle4Graph` has treewidth `2`. -/
theorem cycle4Graph_treewidth : cycle4Graph.treewidth = 2 := by
  have hle : cycle4Graph.treewidth ≤ 2 := by
    let T : SimpleGraph (Fin 2) := completeGraph (Fin 2)
    let bag : Fin 2 → Set (Fin 4) := fun i ↦ if i = 0 then {0, 1, 2} else {0, 2, 3}
    have hT : T.IsTree := by
      have hconn : T.Connected := by
        rw [connected_iff]
        refine ⟨fun a b ↦ ?_, ⟨0⟩⟩
        by_cases h : a = b
        · subst h; exact .refl _
        · exact Adj.reachable h
      refine ⟨hconn, fun _ c hc ↦ ?_⟩
      have h3 := hc.three_le_length
      have h01 := hc.getVert_injOn' (by omega : 0 ≤ c.length - 1) (by omega : 1 ≤ c.length - 1)
      have h02 := hc.getVert_injOn' (by omega : 0 ≤ c.length - 1) (by omega : 2 ≤ c.length - 1)
      have h12 := hc.getVert_injOn' (by omega : 1 ≤ c.length - 1) (by omega : 2 ≤ c.length - 1)
      have ha : c.getVert 0 ≠ c.getVert 1 := fun h ↦ by have := h01 h; omega
      have hb : c.getVert 0 ≠ c.getVert 2 := fun h ↦ by have := h02 h; omega
      have hd : c.getVert 1 ≠ c.getVert 2 := fun h ↦ by have := h12 h; omega
      have h0 := (c.getVert 0).isLt
      have h1 := (c.getVert 1).isLt
      have h2 := (c.getVert 2).isLt
      omega
    have hTD : cycle4Graph.IsTreeDecomposition T bag := by
      refine ⟨hT, ?_, ?_, ?_⟩
      · ext v
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        fin_cases v
        · exact ⟨0, by simp [bag]⟩
        · exact ⟨0, by simp [bag]⟩
        · exact ⟨0, by simp [bag]⟩
        · exact ⟨1, by simp [bag]⟩
      · intro u v huv
        fin_cases u <;> fin_cases v <;> simp [cycle4Graph] at huv
        · exact ⟨0, by simp [bag], by simp [bag]⟩
        · exact ⟨1, by simp [bag], by simp [bag]⟩
        · exact ⟨0, by simp [bag], by simp [bag]⟩
        · exact ⟨0, by simp [bag], by simp [bag]⟩
        · exact ⟨0, by simp [bag], by simp [bag]⟩
        · exact ⟨1, by simp [bag], by simp [bag]⟩
        · exact ⟨1, by simp [bag], by simp [bag]⟩
        · exact ⟨1, by simp [bag], by simp [bag]⟩
      · intro v ⟨a, _⟩ ⟨b, _⟩
        by_cases hab : a = b
        · subst hab; exact .refl _
        · exact Adj.reachable (G := T.induce {i | v ∈ bag i}) hab
    refine cycle4Graph.treewidth_le_iff.mpr ⟨2, T, bag, hTD, fun i ↦ ⟨Set.toFinite _, ?_⟩⟩
    fin_cases i
    · change (bag 0).ncard ≤ 2 + 1
      have h0 : bag 0 = (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by ext x; simp [bag]
      rw [h0, Set.ncard_coe_finset]; decide
    · change (bag 1).ncard ≤ 2 + 1
      have h1 : bag 1 = (({0, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by ext x; simp [bag]
      rw [h1, Set.ncard_coe_finset]; decide
  have hge : 2 ≤ cycle4Graph.treewidth := by
    let B : Fin 3 → Set (Fin 4) := fun i ↦
      match i with
      | ⟨0, _⟩ => {0, 3}
      | ⟨1, _⟩ => {1}
      | ⟨2, _⟩ => {2}
    have hM : IsMinorModel (completeGraph (Fin 3)) cycle4Graph B := by
      refine (isMinorModel_iff _ _ _).mpr ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hne ↦ ?_,
        fun i j hne ↦ ?_⟩
      · fin_cases i
        · exact ⟨0, by simp [B]⟩
        · exact ⟨1, by simp [B]⟩
        · exact ⟨2, by simp [B]⟩
      · fin_cases i
        · rw [connected_iff]
          have h0in : (0 : Fin 4) ∈ B 0 := by simp [B]
          refine ⟨fun a b ↦ ?_, ⟨⟨0, h0in⟩⟩⟩
          have hto0 : ∀ x : ↥(B 0), (cycle4Graph.induce (B 0)).Reachable x ⟨0, h0in⟩ := by
            rintro ⟨u, hu⟩
            fin_cases u
            · exact .refl _
            · simp [B] at hu
            · simp [B] at hu
            · exact Adj.reachable (G := cycle4Graph.induce (B 0)) (by simp [cycle4Graph])
          exact (hto0 a).trans (hto0 b).symm
        · rw [connected_iff]; exact ⟨Preconnected.of_subsingleton, ⟨⟨1, by simp [B]⟩⟩⟩
        · rw [connected_iff]; exact ⟨Preconnected.of_subsingleton, ⟨⟨2, by simp [B]⟩⟩⟩
      · refine Set.disjoint_left.mpr fun z h1 h2 ↦ ?_
        fin_cases i <;> fin_cases j <;> simp [B] at h1 h2 hne <;> omega
      · fin_cases i <;> fin_cases j
        · exact (hne rfl).elim
        · exact ⟨0, by simp [B], 1, by simp [B], by simp [cycle4Graph]⟩
        · exact ⟨3, by simp [B], 2, by simp [B], by simp [cycle4Graph]⟩
        · exact ⟨1, by simp [B], 0, by simp [B], by simp [cycle4Graph]⟩
        · exact (hne rfl).elim
        · exact ⟨1, by simp [B], 2, by simp [B], by simp [cycle4Graph]⟩
        · exact ⟨2, by simp [B], 3, by simp [B], by simp [cycle4Graph]⟩
        · exact ⟨2, by simp [B], 1, by simp [B], by simp [cycle4Graph]⟩
        · exact (hne rfl).elim
    have hle' := ((isMinor_iff _ _).mpr ⟨B, hM⟩).treewidth_le
    rw [treewidth_completeGraph_fin] at hle'
    exact hle'
  omega

/-- **Joint non-degenerate witness on `C_4`**: simultaneously inhabits `IsMinimalSeparator`,
`IsAlmostClique`, `IsSafeSeparator` (`thm:safe` (1)), `SmallFeasibleGen` (positive at `k = 2` and
negative at `k = 1`), `rtw` (both `yes` and `no`), and `mainIteration` (exact `width = 2` with
matching PMC and minimal-contraction certificates). -/
theorem cycle4Graph_witness :
    cycle4Graph.Connected ∧
      IsMinimalSeparator cycle4Graph ({0, 2} : Set (Fin 4)) ∧
      IsAlmostClique cycle4Graph ({0, 2} : Set (Fin 4)) ∧
      IsSafeSeparator cycle4Graph ({0, 2} : Set (Fin 4)) ∧
      SmallFeasibleGen cycle4Graph 2 Set.univ ∧
      ¬ SmallFeasibleGen cycle4Graph 1 Set.univ ∧
      (∃ P', rtw cycle4Graph 2 (pmcs cycle4Graph) = .yes P') ∧
      (∃ m H, rtw cycle4Graph 1 (pmcs cycle4Graph) = .no m H ∧
        IsMinimalContraction cycle4Graph H 2) ∧
      (mainIteration cycle4Graph).width = 2 := by
  have hconn : cycle4Graph.Connected := by
    rw [connected_iff]
    refine ⟨fun a b ↦ ?_, ⟨0⟩⟩
    have hto0 : ∀ x : Fin 4, cycle4Graph.Reachable x 0 := fun x ↦ by
      fin_cases x
      · exact .refl _
      · exact Adj.reachable (by simp [cycle4Graph])
      · exact (Adj.reachable (show cycle4Graph.Adj 2 1 by simp [cycle4Graph])).trans
          (Adj.reachable (show cycle4Graph.Adj 1 0 by simp [cycle4Graph]))
      · exact Adj.reachable (by simp [cycle4Graph])
    exact (hto0 a).trans (hto0 b).symm
  have hSmin : IsMinimalSeparator cycle4Graph ({0, 2} : Set (Fin 4)) := by
    rw [isMinimalSeparator_iff_exists_two_isFullComponentOf]
    have hN1 : openNeighborhood cycle4Graph ({1} : Set (Fin 4)) = {0, 2} := by
      rw [openNeighborhood_singleton]; ext x; fin_cases x <;> simp [cycle4Graph]
    have hN3 : openNeighborhood cycle4Graph ({3} : Set (Fin 4)) = {0, 2} := by
      rw [openNeighborhood_singleton]; ext x; fin_cases x <;> simp [cycle4Graph]
    refine ⟨{1}, {3}, ?_, ?_, by simp⟩
    · refine isFullComponentOf_iff.mpr ⟨?_, hN1⟩
      rw [← hN1]
      refine isConnectedComponentOf_compl_openNeighborhood ?_
      rw [connected_iff]; exact ⟨Preconnected.of_subsingleton, ⟨⟨1, rfl⟩⟩⟩
    · refine isFullComponentOf_iff.mpr ⟨?_, hN3⟩
      rw [← hN3]
      refine isConnectedComponentOf_compl_openNeighborhood ?_
      rw [connected_iff]; exact ⟨Preconnected.of_subsingleton, ⟨⟨3, rfl⟩⟩⟩
  have halm : IsAlmostClique cycle4Graph ({0, 2} : Set (Fin 4)) := by
    refine isAlmostClique_iff.mpr ⟨0, by simp, fun a ha b hb hne ↦ ?_⟩
    have ha2 : a = 2 := by
      rcases ha.1 with rfl | rfl
      · exact (ha.2 rfl).elim
      · rfl
    have hb2 : b = 2 := by
      rcases hb.1 with rfl | rfl
      · exact (hb.2 rfl).elim
      · rfl
    exact (hne (ha2.trans hb2.symm)).elim
  have hsafe : IsSafeSeparator cycle4Graph ({0, 2} : Set (Fin 4)) :=
    isSafeSeparator_of_almostClique_isMinimalSeparator hSmin halm
  have hgen2 : SmallFeasibleGen cycle4Graph 2 Set.univ :=
    smallFeasibleGen_univ_iff.mpr (by rw [cycle4Graph_treewidth])
  have hgen1 : ¬ SmallFeasibleGen cycle4Graph 1 Set.univ := fun h ↦ by
    have := smallFeasibleGen_univ_iff.mp h
    rw [cycle4Graph_treewidth] at this; omega
  have hrtw2 : ∃ P', rtw cycle4Graph 2 (pmcs cycle4Graph) = .yes P' :=
    (rtw_yes_iff_treewidth_le subset_rfl).mpr (by rw [cycle4Graph_treewidth])
  have hrtw1 : ∃ m H, rtw cycle4Graph 1 (pmcs cycle4Graph) = .no m H ∧
      IsMinimalContraction cycle4Graph H 2 := by
    have hcor := rtw_correct cycle4Graph 1 (pmcs cycle4Graph) subset_rfl
    cases hcall : rtw cycle4Graph 1 (pmcs cycle4Graph) with
    | yes P' =>
      rw [hcall] at hcor
      rw [cycle4Graph_treewidth] at hcor; omega
    | no m H =>
      rw [hcall] at hcor
      exact ⟨m, H, rfl, hcor.1⟩
  have hmain : (mainIteration cycle4Graph).width = 2 := by
    rw [(mainIteration_correct cycle4Graph).1, cycle4Graph_treewidth]
  exact ⟨hconn, hSmin, halm, hsafe, hgen2, hgen1, hrtw2, hrtw1, hmain⟩

/-- The 4-vertex **diamond graph** (`K_4` minus edge `1 ~ 3`), a connected non-complete graph of
treewidth `2` where `N(1) = {0, 2}` IS a minimal separator and `N(1) \ {0} = {2}` is a clique. -/
def diamondGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ ((u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun h' ↦ h (h'.elim
    (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- **Positive joint-hypothesis witness for repaired `prop:almost_clique_contraction`**:
on `diamondGraph`, `s(0, 1)` is an edge whose neighborhood `N(1) = {0, 2}` IS a minimal separator
with `N(1) \ {0} = {2}` a clique, and `tw(diamondGraph / s(0, 1)) = 2 = tw(diamondGraph)`
(complementing the `pawGraph` disproof where `N(1)` is not a minimal separator). -/
theorem diamondGraph_almostClique_witness :
    diamondGraph.Connected ∧ diamondGraph ≠ ⊤ ∧
      diamondGraph.Adj 0 1 ∧
      IsMinimalSeparator diamondGraph (diamondGraph.neighborSet 1) ∧
      diamondGraph.IsClique (diamondGraph.neighborSet 1 \ {0}) ∧
      diamondGraph.treewidth = 2 ∧
      (diamondGraph.contractEdge s((0 : Fin 4), 1)).treewidth = diamondGraph.treewidth := by
  have hconn : diamondGraph.Connected := by
    rw [connected_iff]
    refine ⟨fun a b ↦ ?_, ⟨0⟩⟩
    have hto0 : ∀ x : Fin 4, diamondGraph.Reachable x 0 := fun x ↦ by
      fin_cases x
      · exact .refl _
      · exact Adj.reachable (by simp [diamondGraph])
      · exact Adj.reachable (by simp [diamondGraph])
      · exact Adj.reachable (by simp [diamondGraph])
    exact (hto0 a).trans (hto0 b).symm
  have hne_top : diamondGraph ≠ ⊤ := fun h ↦ by
    have : diamondGraph.Adj 1 3 := by rw [h, top_adj]; decide
    simp [diamondGraph] at this
  have h01 : diamondGraph.Adj 0 1 := by simp [diamondGraph]
  have hN1 : diamondGraph.neighborSet 1 = ({0, 2} : Set (Fin 4)) := by
    ext x; fin_cases x <;> simp [diamondGraph]
  have hSmin : IsMinimalSeparator diamondGraph (diamondGraph.neighborSet 1) := by
    rw [hN1, isMinimalSeparator_iff_exists_two_isFullComponentOf]
    have h1 : openNeighborhood diamondGraph ({1} : Set (Fin 4)) = {0, 2} := by
      rw [openNeighborhood_singleton, hN1]
    have h3 : openNeighborhood diamondGraph ({3} : Set (Fin 4)) = {0, 2} := by
      rw [openNeighborhood_singleton]; ext x; fin_cases x <;> simp [diamondGraph]
    refine ⟨{1}, {3}, ?_, ?_, by simp⟩
    · refine isFullComponentOf_iff.mpr ⟨?_, h1⟩
      rw [← h1]
      refine isConnectedComponentOf_compl_openNeighborhood ?_
      rw [connected_iff]; exact ⟨Preconnected.of_subsingleton, ⟨⟨1, rfl⟩⟩⟩
    · refine isFullComponentOf_iff.mpr ⟨?_, h3⟩
      rw [← h3]
      refine isConnectedComponentOf_compl_openNeighborhood ?_
      rw [connected_iff]; exact ⟨Preconnected.of_subsingleton, ⟨⟨3, rfl⟩⟩⟩
  have hcl : diamondGraph.IsClique (diamondGraph.neighborSet 1 \ {0}) := by
    rw [hN1]
    intro a ha b hb hne
    have ha2 : a = 2 := by
      rcases ha.1 with rfl | rfl
      · exact (ha.2 rfl).elim
      · rfl
    have hb2 : b = 2 := by
      rcases hb.1 with rfl | rfl
      · exact (hb.2 rfl).elim
      · rfl
    exact (hne (ha2.trans hb2.symm)).elim
  have htw : diamondGraph.treewidth = 2 := by
    have hle : diamondGraph.treewidth ≤ 2 := by
      let T : SimpleGraph (Fin 2) := completeGraph (Fin 2)
      let bag : Fin 2 → Set (Fin 4) := fun i ↦ if i = 0 then {0, 1, 2} else {0, 2, 3}
      have hT : T.IsTree := by
        have hc : T.Connected := by
          rw [connected_iff]
          refine ⟨fun a b ↦ ?_, ⟨0⟩⟩
          by_cases h : a = b
          · subst h; exact .refl _
          · exact Adj.reachable h
        refine ⟨hc, fun _ c hcyc ↦ ?_⟩
        have h3 := hcyc.three_le_length
        have h01' := hcyc.getVert_injOn' (by omega : 0 ≤ c.length - 1) (by omega : 1 ≤ c.length - 1)
        have h02' := hcyc.getVert_injOn' (by omega : 0 ≤ c.length - 1) (by omega : 2 ≤ c.length - 1)
        have h12' := hcyc.getVert_injOn' (by omega : 1 ≤ c.length - 1) (by omega : 2 ≤ c.length - 1)
        have ha : c.getVert 0 ≠ c.getVert 1 := fun h ↦ by have := h01' h; omega
        have hb : c.getVert 0 ≠ c.getVert 2 := fun h ↦ by have := h02' h; omega
        have hd : c.getVert 1 ≠ c.getVert 2 := fun h ↦ by have := h12' h; omega
        have h0 := (c.getVert 0).isLt
        have h1 := (c.getVert 1).isLt
        have h2 := (c.getVert 2).isLt
        omega
      have hTD : diamondGraph.IsTreeDecomposition T bag := by
        refine ⟨hT, ?_, ?_, ?_⟩
        · ext v
          simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          fin_cases v
          · exact ⟨0, by simp [bag]⟩
          · exact ⟨0, by simp [bag]⟩
          · exact ⟨0, by simp [bag]⟩
          · exact ⟨1, by simp [bag]⟩
        · intro u v huv
          have hmem0 : ∀ x : Fin 4, x ≠ 3 → x ∈ bag 0 := fun x hx ↦ by
            fin_cases x <;> simp_all [bag]
          have hmem1 : ∀ x : Fin 4, x ≠ 1 → x ∈ bag 1 := fun x hx ↦ by
            fin_cases x <;> simp_all [bag]
          by_cases hu3 : u = 3
          · subst hu3
            have hv1 : v ≠ 1 := fun hv ↦ huv.2 (Or.inr ⟨rfl, hv⟩)
            exact ⟨1, hmem1 3 (by decide), hmem1 v hv1⟩
          · by_cases hv3 : v = 3
            · subst hv3
              have hu1 : u ≠ 1 := fun hu ↦ huv.2 (Or.inl ⟨hu, rfl⟩)
              exact ⟨1, hmem1 u hu1, hmem1 3 (by decide)⟩
            · exact ⟨0, hmem0 u hu3, hmem0 v hv3⟩
        · intro v ⟨a, _⟩ ⟨b, _⟩
          by_cases hab : a = b
          · subst hab; exact .refl _
          · exact Adj.reachable (G := T.induce {i | v ∈ bag i}) hab
      refine diamondGraph.treewidth_le_iff.mpr ⟨2, T, bag, hTD, fun i ↦ ⟨Set.toFinite _, ?_⟩⟩
      fin_cases i
      · change (bag 0).ncard ≤ 2 + 1
        have h0 : bag 0 = (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by ext x; simp [bag]
        rw [h0, Set.ncard_coe_finset]; decide
      · change (bag 1).ncard ≤ 2 + 1
        have h1 : bag 1 = (({0, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by ext x; simp [bag]
        rw [h1, Set.ncard_coe_finset]; decide
    have hge : 2 ≤ diamondGraph.treewidth := by
      have hsub : cycle4Graph ≤ diamondGraph := fun u v huv ↦ by
        fin_cases u <;> fin_cases v <;> simp_all [cycle4Graph, diamondGraph]
      rw [← cycle4Graph_treewidth]
      exact treewidth_mono hsub
    omega
  exact ⟨hconn, hne_top, h01, hSmin, hcl, htw,
    treewidth_contractEdge_eq_of_almostClique_isMinimalSeparator h01 hSmin hcl⟩

end ConcreteWitnesses

end Papers.arxiv_2307_01318
