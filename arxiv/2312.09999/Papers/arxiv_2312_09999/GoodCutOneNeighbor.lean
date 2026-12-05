module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Binlong Li, Nika Salia, Casey
   Tompkins, Kitti Varga, Manran Zhu, "On graphs without cycles of length 0 modulo 4",
   arXiv:2312.09999 (v1), https://arxiv.org/abs/2312.09999v1, DOI:
   https://doi.org/10.1016/j.jctb.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09999.MinCounterexample
public import Papers.arxiv_2312_09999.CycleArcs
public import Papers.arxiv_2312_09999.GoodCutCycle
public import Papers.arxiv_2312_09999.GoodCutChords

import Papers.arxiv_2312_09999.GoodCutHelpers
import Papers.arxiv_2312_09999.GoodCutOneComp
import Papers.arxiv_2312_09999.Bridges
import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.FiniteMenger
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarFace

/-!
# Claim 5 Subclaim 5.4 and Menger Cut-Vertex Helpers

Proves Subclaim 5.4 from Section 3 of Győri–Li–Salia–Tompkins–Varga–Zhu
(`arXiv:2312.09999v1`) together with reusable Menger separation and two-fan lemmas on
$G - Q$ (`B₁ ∪ P`) shared with Subclaim 5.6:

* `all_outside_C_in_B1`: every vertex outside $C$ belongs to $B_1$ (from `clOneComponent`).
* `exists_sep_in_G_minus_Q_of_two_mem_part`: when $N_C(B_1) \cap P = \{u_1, u_2\}$ for an
  even-span independent part $P$, some vertex $z \in (B_1 \setminus B) \cap V(G - Q)$ separates
  $B$ from $P$ in $G - Q$.
* `exists_two_paths_from_cut_to_two_part`: when $y$ already separates $B \cup \{x\}$ from $Q$ in
  $G - P$, Menger's theorem yields two internally-disjoint paths from $x$ to $\{u_1, u_2\}$ inside
  $(B_1 \setminus (B \cup \{y\})) \cup \{u_1, u_2\}$.
* `clOneNeighbor`: Subclaim 5.4, $|N_X(B_1)| = 1$ or $|N_Y(B_1)| = 1$.

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 3, lines 467–475.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Menger Separation and Fan Extraction in $G - Q$ -/

section MengerHelpers

/-- By Subclaim 5.1 (`clOneComponent`), every vertex outside $C$ lies in `compVerts G C B₁`. -/
lemma all_outside_C_in_B1 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x₀ y₀ : V} (B₀ : (G.induce ({x₀, y₀}ᶜ : Set V)).ConnectedComponent)
    {x y : V} (hcut : IsGoodCut G x y)
    (B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) (hBD : B ≠ D)
    (hB₀sub : compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x, y} B)
    (hmax : ∀ (x' y' : V), IsGoodCut G x' y' →
      x' ∉ compVerts G {x₀, y₀} B₀ → y' ∉ compVerts G {x₀, y₀} B₀ →
      ∀ (B' : (G.induce ({x', y'}ᶜ : Set V)).ConnectedComponent),
      compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x', y'} B' →
      (compVerts G {x', y'} B').ncard ≤ (compVerts G {x, y} B).ncard)
    {C : List V} (hC : IsCycleList G C) (hCeven : Even C.length)
    (hCG1 : ∀ v ∈ C, v ∈ compVerts G {x, y} D ∪ {x, y})
    {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁)
    (hCmax : ∀ (C' : List V), IsCycleList G C' → Even C'.length →
      (∀ v ∈ C', v ∈ compVerts G {x, y} D ∪ {x, y}) →
      ∀ (B₁' : (G.induce {v : V | v ∈ C'}ᶜ).ConnectedComponent),
        compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C'} B₁' →
        (compVerts G {v : V | v ∈ C'} B₁').ncard ≤ (compVerts G {v : V | v ∈ C} B₁).ncard)
    {v : V} (hv : v ∉ C) : v ∈ compVerts G {v : V | v ∈ C} B₁ :=
  ⟨hv, clOneComponent hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁ hCmax
    ((G.induce {v : V | v ∈ C}ᶜ).connectedComponentMk ⟨v, hv⟩)⟩

/-- Any two distinct elements of a set of cardinality $2$ exhaust the set. -/
lemma eq_pair_of_ncard_eq_two {V : Type*} [Finite V] {S : Set V} (hcard : S.ncard = 2) :
    ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ S = {u₁, u₂} := by
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := (Set.one_lt_ncard (Set.toFinite S)).mp (by omega)
  have hsub : ({u₁, u₂} : Set V) ⊆ S := by rintro z (rfl | rfl) <;> assumption
  refine ⟨u₁, u₂, hne, (Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite S)).symm⟩
  rw [Set.ncard_pair hne, hcard]

private lemma mem_support_of_induce {V : Type*} {G : SimpleGraph V} {U : Set V}
    {a b : V} (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∈ U) {z : U}
    (hz : z ∈ (p.induce U hp).support) : z.1 ∈ p.support := by
  induction p with
  | nil =>
    simp only [Walk.induce, Walk.support_nil, List.mem_singleton] at hz ⊢
    exact congrArg Subtype.val hz
  | cons _ r ih =>
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact Walk.start_mem_support _
    · exact List.mem_cons_of_mem _ (ih _ hz')

/-- When $N_C(B_1) \cap P = \{u_1, u_2\}$ ($u_1 \ne u_2$) for an even-span independent part $P$ of
$V(C) = P \sqcup Q$, there exists a vertex $z \in B_1 \setminus B$ separating $B$ from $P$ in
$G - Q$ (`main.tex` lines 472, 494). -/
lemma exists_sep_in_G_minus_Q_of_two_mem_part {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x₀ y₀ : V} (B₀ : (G.induce ({x₀, y₀}ᶜ : Set V)).ConnectedComponent)
    {x y : V} (hcut : IsGoodCut G x y)
    (B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) (hBD : B ≠ D)
    (hB₀sub : compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x, y} B)
    (hmax : ∀ (x' y' : V), IsGoodCut G x' y' →
      x' ∉ compVerts G {x₀, y₀} B₀ → y' ∉ compVerts G {x₀, y₀} B₀ →
      ∀ (B' : (G.induce ({x', y'}ᶜ : Set V)).ConnectedComponent),
      compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x', y'} B' →
      (compVerts G {x', y'} B').ncard ≤ (compVerts G {x, y} B).ncard)
    {C : List V} (hC : IsCycleList G C) (hCeven : Even C.length)
    (hCG1 : ∀ v ∈ C, v ∈ compVerts G {x, y} D ∪ {x, y})
    {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁)
    (hCmax : ∀ (C' : List V), IsCycleList G C' → Even C'.length →
      (∀ v ∈ C', v ∈ compVerts G {x, y} D ∪ {x, y}) →
      ∀ (B₁' : (G.induce {v : V | v ∈ C'}ᶜ).ConnectedComponent),
        compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C'} B₁' →
        (compVerts G {v : V | v ∈ C'} B₁').ncard ≤ (compVerts G {v : V | v ∈ C} B₁).ncard)
    {P Q : Set V} (hpart : ∀ v, v ∈ C ↔ v ∈ P ∨ v ∈ Q) (hdisjPQ : Disjoint P Q)
    (hspanP : ∀ {i j : ℕ} (hi : i < C.length) (hj : j < C.length),
      C[i]'hi ∈ P → C[j]'hj ∈ P → Even (cycleSpan C i j))
    (hceP : ∀ {u v : V}, u ∈ P → v ∈ P → s(u, v) ∉ cycleEdgeSet C)
    {u₁ u₂ : V} (hu12 : u₁ ≠ u₂)
    (hNP : compNeighbors G {v : V | v ∈ C} B₁ ∩ P = {u₁, u₂}) :
    ∃ z : V, z ∈ compVerts G {v : V | v ∈ C} B₁ ∧ z ∉ compVerts G {x, y} B ∧
      ∀ b ∈ compVerts G {x, y} B, ∀ p ∈ P, ∀ w : G.Walk b p,
        (∀ v ∈ w.support, v ∉ Q) → z ∈ w.support := by
  classical
  have h2 := clTwoConnected hG
  have hPC : ∀ v ∈ P, v ∈ C := fun v hv ↦ (hpart v).mpr (Or.inl hv)
  have hu₁NP : u₁ ∈ compNeighbors G {v : V | v ∈ C} B₁ ∩ P := hNP ▸ Or.inl rfl
  have hu₂NP : u₂ ∈ compNeighbors G {v : V | v ∈ C} B₁ ∩ P := hNP ▸ Or.inr rfl
  obtain ⟨hxP, hyP⟩ := not_mem_part_of_two_mem_part hG hcut hBD hC hCeven hCG1 hBsubB₁
    hPC hspanP hceP hu₁NP hu₂NP hu12
  have hb₀_ex := compVerts_nonempty G {x, y} B
  -- Case 1: x ∈ Q or y ∈ Q (so at most one of {x, y} lies outside Q!)
  by_cases hxyQ : x ∈ Q ∨ y ∈ Q
  · have hboth_not_Q : ¬ (x ∈ Q ∧ y ∈ Q) := by
      rintro ⟨hxQ, hyQ⟩
      have hxC : x ∈ C := (hpart x).mpr (Or.inr hxQ)
      have hyC : y ∈ C := (hpart y).mpr (Or.inr hyQ)
      obtain ⟨_, hN_eq⟩ := compVerts_eq_B_of_pair_mem hG hcut hBD hCG1 hBsubB₁ hxC hyC
      have hu₁xy : u₁ ∈ ({x, y} : Set V) := hN_eq ▸ hu₁NP.1
      rcases hu₁xy with rfl | rfl
      · exact Set.disjoint_left.mp hdisjPQ hu₁NP.2 hxQ
      · exact Set.disjoint_left.mp hdisjPQ hu₁NP.2 hyQ
    obtain ⟨z, hzxy, hz_notQ, hotherQ⟩ :
        ∃ z : V, (z = x ∨ z = y) ∧ z ∉ Q ∧ ∀ t : V, (t = x ∨ t = y) → t ≠ z → t ∈ Q := by
      rcases hxyQ with hxQ | hyQ
      · refine ⟨y, Or.inr rfl, fun hyQ ↦ hboth_not_Q ⟨hxQ, hyQ⟩, fun t ht hne ↦ ?_⟩
        rcases ht with rfl | rfl; exacts [hxQ, (hne rfl).elim]
      · refine ⟨x, Or.inl rfl, fun hxQ ↦ hboth_not_Q ⟨hxQ, hyQ⟩, fun t ht hne ↦ ?_⟩
        rcases ht with rfl | rfl; exacts [(hne rfl).elim, hyQ]
    have hz_notC : z ∉ C := fun hzC ↦ by
      rcases (hpart z).mp hzC with hzP | hzQ
      · rcases hzxy with rfl | rfl <;> contradiction
      · exact hz_notQ hzQ
    have hzB₁ : z ∈ compVerts G {v : V | v ∈ C} B₁ :=
      all_outside_C_in_B1 hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁ hCmax hz_notC
    have hz_notB : z ∉ compVerts G {x, y} B := fun hB ↦ hB.1 hzxy
    refine ⟨z, hzB₁, hz_notB, fun b hbB p hpP w hwQ ↦ ?_⟩
    have hp_notB : p ∉ compVerts G {x, y} B := fun hpB ↦ (hBsubB₁ hpB).1 (hPC p hpP)
    obtain ⟨a, t, haB, ht_notB, hat, _, hts⟩ :=
      exists_boundary_step w (P := fun v ↦ v ∈ compVerts G {x, y} B) hbB hp_notB
    have htxy : t = x ∨ t = y := (mem_compVerts_or_mem_of_adj haB hat).resolve_left ht_notB
    by_cases htz : t = z
    · exact htz ▸ hts
    · exact (hwQ t hts (hotherQ t htxy htz)).elim
  -- Case 2: neither x nor y lies in Q (hence both x, y ∉ C, so both x, y ∈ B₁ \ B).
  · push Not at hxyQ
    obtain ⟨hxQ, hyQ⟩ := hxyQ
    have hxC : x ∉ C := fun h ↦ ((hpart x).mp h).elim hxP hxQ
    have hyC : y ∉ C := fun h ↦ ((hpart y).mp h).elim hyP hyQ
    have hxB₁ : x ∈ compVerts G {v : V | v ∈ C} B₁ :=
      all_outside_C_in_B1 hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁ hCmax hxC
    have hyB₁ : y ∈ compVerts G {v : V | v ∈ C} B₁ :=
      all_outside_C_in_B1 hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁ hCmax hyC
    let U : Set V := (compVerts G {v : V | v ∈ C} B₁ \ compVerts G {x, y} B) ∪ {u₁, u₂}
    let H : SimpleGraph U := G.induce U
    let xU : U := ⟨x, Or.inl ⟨hxB₁, fun h ↦ h.1 (Or.inl rfl)⟩⟩
    let yU : U := ⟨y, Or.inl ⟨hyB₁, fun h ↦ h.1 (Or.inr rfl)⟩⟩
    let u₁U : U := ⟨u₁, Or.inr (Or.inl rfl)⟩
    let u₂U : U := ⟨u₂, Or.inr (Or.inr rfl)⟩
    let A : Set U := {xU, yU}
    let T : Set U := {u₁U, u₂U}
    by_cases hsep2 : ∀ S : Set U, H.IsABSeparator A T S → 2 ≤ S.ncard
    · obtain ⟨a, b, p, ha, hb, hp, hdisj⟩ := exists_disjoint_paths_menger H A T 2 hsep2
      have ha_ne : a 0 ≠ a 1 := fun h ↦
        hdisj 0 1 (by decide) (a 0) (Walk.start_mem_support (p 0))
          (by rw [h]; exact Walk.start_mem_support (p 1))
      have hb_ne : b 0 ≠ b 1 := fun h ↦
        hdisj 0 1 (by decide) (b 0) (Walk.end_mem_support (p 0))
          (by rw [h]; exact Walk.end_mem_support (p 1))
      let qW : ∀ i : Fin 2, G.Walk (a i).1 (b i).1 := fun i ↦ liftInduceWalk (p i)
      have hq0_path : (qW 0).IsPath := liftInduceWalk_isPath (hp 0)
      have hq1_path : (qW 1).IsPath := liftInduceWalk_isPath (hp 1)
      have hq_disj : ∀ z ∈ (qW 0).support, z ∉ (qW 1).support := by
        intro z hz0 hz1
        dsimp only [qW] at hz0 hz1
        rw [liftInduceWalk_support, List.mem_map] at hz0 hz1
        obtain ⟨z0, hz0s, rfl⟩ := hz0; obtain ⟨z1, hz1s, heq⟩ := hz1
        obtain rfl : z0 = z1 := Subtype.ext heq.symm
        exact hdisj 0 1 (by decide) z0 hz0s hz1s
      have hq_mem : ∀ i : Fin 2, ∀ z ∈ (qW i).support, z ∈ U :=
        fun i _ hz ↦ liftInduceWalk_mem (p i) hz
      have ha_cases : ((a 0).1 = x ∧ (a 1).1 = y) ∨ ((a 0).1 = y ∧ (a 1).1 = x) := by
        rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1
        · exact (ha_ne (h0.trans h1.symm)).elim
        · exact Or.inl ⟨congrArg Subtype.val h0, congrArg Subtype.val h1⟩
        · exact Or.inr ⟨congrArg Subtype.val h0, congrArg Subtype.val h1⟩
        · exact (ha_ne (h0.trans h1.symm)).elim
      have hb_mem : (b 0).1 ∈ ({u₁, u₂} : Set V) ∧ (b 1).1 ∈ ({u₁, u₂} : Set V) ∧
          (b 0).1 ≠ (b 1).1 := by
        refine ⟨?_, ?_, fun h ↦ hb_ne (Subtype.ext h)⟩
        · rcases hb 0 with h | h <;> simp [congrArg Subtype.val h, u₁U, u₂U]
        · rcases hb 1 with h | h <;> simp [congrArg Subtype.val h, u₁U, u₂U]
      have hR₀ := hcut.exists_adjustablePath h2 B
      let S₀ : Set V := compVerts G {x, y} B ∪ {x, y}
      have hU_inter_S₀ : ∀ z ∈ U, z ∈ S₀ → z = x ∨ z = y := by
        rintro z (⟨_, hz_notB⟩ | rfl | rfl) (hzB | hzxy)
        · exact (hz_notB hzB).elim
        · exact hzxy
        · exact ((hBsubB₁ hzB).1 hu₁NP.1.1).elim
        · rcases hzxy with rfl | rfl; exacts [(hxC hu₁NP.1.1).elim, (hyC hu₁NP.1.1).elim]
        · exact ((hBsubB₁ hzB).1 hu₂NP.1.1).elim
        · rcases hzxy with rfl | rfl; exacts [(hxC hu₂NP.1.1).elim, (hyC hu₂NP.1.1).elim]
      have hbuild : ∀ {r₁ r₂ : V} (πx : G.Walk x r₁) (πy : G.Walk y r₂),
          πx.IsPath → πy.IsPath → r₁ ∈ ({u₁, u₂} : Set V) → r₂ ∈ ({u₁, u₂} : Set V) → r₁ ≠ r₂ →
          (∀ z ∈ πx.support, z ∈ U) → (∀ z ∈ πy.support, z ∈ U) →
          (∀ z ∈ πx.support, z ∉ πy.support) → False := by
        intro r₁ r₂ πx πy hπx hπy hr₁ hr₂ hr12 hπxU hπyU hπ_disj
        have h1 : IsAdjustablePath G x r₂ (S₀ ∪ {w | w ∈ πy.support}) :=
          hR₀.append_path hπy fun z hzS hzπ ↦
            (hU_inter_S₀ z (hπyU z hzπ) hzS).resolve_left fun hzx ↦
              hπ_disj x (Walk.start_mem_support πx) (hzx ▸ hzπ)
        have h2' : IsAdjustablePath G r₂ r₁ ((S₀ ∪ {w | w ∈ πy.support}) ∪ {w | w ∈ πx.support}) :=
          h1.symm.append_path hπx fun z hzS hzπx ↦ by
            rcases hzS with hzS₀ | hzπy
            · exact (hU_inter_S₀ z (hπxU z hzπx) hzS₀).resolve_right fun hzy ↦
                hπ_disj y (hzy ▸ hzπx) (Walk.start_mem_support πy)
            · exact (hπ_disj z hzπx hzπy).elim
        let S_all := (S₀ ∪ {w | w ∈ πy.support}) ∪ {w | w ∈ πx.support}
        have hr₁P : r₁ ∈ P := by rcases hr₁ with rfl | rfl; exacts [hu₁NP.2, hu₂NP.2]
        have hr₂P : r₂ ∈ P := by rcases hr₂ with rfl | rfl; exacts [hu₁NP.2, hu₂NP.2]
        have hS_C : ∀ z ∈ S_all, z ∈ C → z = r₂ ∨ z = r₁ := by
          intro z hz hzC
          have hz_in : z ∈ S₀ ∨ z ∈ U := by
            rcases hz with (hz0 | hzy) | hzx
            exacts [Or.inl hz0, Or.inr (hπyU z hzy), Or.inr (hπxU z hzx)]
          have hzU_C : ∀ w ∈ U, w ∈ C → w = u₁ ∨ w = u₂ := by
            rintro w (⟨hwB₁, _⟩ | rfl | rfl) hwC
            exacts [(hwB₁.1 hwC).elim, Or.inl rfl, Or.inr rfl]
          have hpair_eq : ({u₁, u₂} : Set V) = {r₂, r₁} := by
            rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
            exacts [(hr12 rfl).elim, Set.pair_comm _ _, rfl, (hr12 rfl).elim]
          rcases hz_in with (hzB | rfl | rfl) | hzU
          · exact ((hBsubB₁ hzB).1 hzC).elim
          · exact (hxC hzC).elim
          · exact (hyC hzC).elim
          · have hmem : z ∈ ({u₁, u₂} : Set V) := hzU_C z hzU hzC
            rwa [hpair_eq] at hmem
        have havoid : ∀ v₁ ∈ S_all, ∀ v₂ ∈ S_all, s(v₁, v₂) ∉ cycleEdgeSet C := by
          intro v₁ hv₁ v₂ hv₂ he
          obtain ⟨i, hi, heq⟩ := (mem_cycleEdgeSet_iff_exists_getElem C _).mp he
          have hne_e : v₁ ≠ v₂ := by
            have := (hC.2.2 i hi).ne; rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [this, this.symm]
          have hv₁C : v₁ ∈ C := by
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact List.getElem_mem _
          have hv₂C : v₂ ∈ C := by
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact List.getElem_mem _
          rcases hS_C v₁ hv₁ hv₁C with rfl | rfl <;> rcases hS_C v₂ hv₂ hv₂C with rfl | rfl
          exacts [hne_e rfl, hceP hr₂P hr₁P he, hceP hr₁P hr₂P he, hne_e rfl]
        have hbr : IsAdjustableBridge G C r₂ r₁ S_all :=
          ⟨h2'.deleteEdges_of_avoid havoid, hPC r₂ hr₂P, hPC r₁ hr₁P, hS_C⟩
        obtain ⟨ir₂, hir₂, rfl⟩ := List.mem_iff_getElem.mp (hPC r₂ hr₂P)
        obtain ⟨ir₁, hir₁, rfl⟩ := List.mem_iff_getElem.mp (hPC r₁ hr₁P)
        exact hG.2.1 (leBridge_adjustable_even_span hC hCeven hbr hir₂ hir₁ rfl rfl
          (hspanP hir₂ hir₁ hr₂P hr₁P))
      rcases ha_cases with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩
      · exact (hbuild ((qW 0).copy ha0 rfl) ((qW 1).copy ha1 rfl)
          ((Walk.isPath_copy ..).mpr hq0_path) ((Walk.isPath_copy ..).mpr hq1_path)
          hb_mem.1 hb_mem.2.1 hb_mem.2.2
          (fun z hz ↦ hq_mem 0 z (by rwa [Walk.support_copy] at hz))
          (fun z hz ↦ hq_mem 1 z (by rwa [Walk.support_copy] at hz))
          (fun z hz0 hz1 ↦ hq_disj z (by rwa [Walk.support_copy] at hz0)
            (by rwa [Walk.support_copy] at hz1))).elim
      · exact (hbuild ((qW 1).copy ha1 rfl) ((qW 0).copy ha0 rfl)
          ((Walk.isPath_copy ..).mpr hq1_path) ((Walk.isPath_copy ..).mpr hq0_path)
          hb_mem.2.1 hb_mem.1 hb_mem.2.2.symm
          (fun z hz ↦ hq_mem 1 z (by rwa [Walk.support_copy] at hz))
          (fun z hz ↦ hq_mem 0 z (by rwa [Walk.support_copy] at hz))
          (fun z hz1 hz0 ↦ hq_disj z (by rwa [Walk.support_copy] at hz0)
            (by rwa [Walk.support_copy] at hz1))).elim
    · push Not at hsep2
      obtain ⟨S, hS_sep, hS_lt⟩ := hsep2
      have hex_walk_avoid_C : ∀ (u : V) (huU : u ∈ U),
          u ∈ compNeighbors G {v : V | v ∈ C} B₁ →
          ∃ (a₀ : U) (w : H.Walk a₀ ⟨u, huU⟩), a₀ ∈ A ∧
            ∀ z ∈ w.support, z.1 ∈ C → z.1 = u := by
        intro u huU huN
        obtain ⟨w₀, hw₀B₁, hw₀u⟩ := huN.2
        obtain ⟨b₀, hb₀B⟩ := hb₀_ex
        obtain ⟨p_b⟩ :=
          (connected_induce_compVerts G {v : V | v ∈ C} B₁).preconnected ⟨b₀, hBsubB₁ hb₀B⟩
            ⟨w₀, hw₀B₁⟩
        let p_G : G.Walk b₀ w₀ := liftInduceWalk p_b
        have hp_B1 : ∀ z ∈ p_G.support, z ∈ compVerts G {v : V | v ∈ C} B₁ :=
          fun z hz ↦ liftInduceWalk_mem p_b hz
        have hw₀_notB : w₀ ∉ compVerts G {x, y} B := fun hB ↦ by
          rcases mem_compVerts_or_mem_of_adj hB hw₀u with huB | rfl | rfl
          exacts [(hBsubB₁ huB).1 huN.1, hxC huN.1, hyC huN.1]
        obtain ⟨s, t, q, hq, hs_inB, ht_eq, hq_sub, hq_B, _⟩ := exists_path_last_to_first p_G
          (A := compVerts G {x, y} B) (B := ({w₀} : Set V)) hb₀B rfl
        have htw₀ : t = w₀ := Set.mem_singleton_iff.mp ht_eq
        subst htw₀
        cases q with
        | nil => exact (hw₀_notB hs_inB).elim
        | @cons _ a_v _ hsa r_tail =>
          have ha_notB : a_v ∉ compVerts G {x, y} B := fun hB ↦
            hsa.ne.symm (hq_B a_v (List.mem_cons_of_mem _ (Walk.start_mem_support r_tail)) hB)
          have ha_xy : a_v = x ∨ a_v = y :=
            (mem_compVerts_or_mem_of_adj hs_inB hsa).resolve_left ha_notB
          have hr_B1 : ∀ z ∈ r_tail.support,
              z ∈ compVerts G {v : V | v ∈ C} B₁ \ compVerts G {x, y} B := fun z hz ↦ by
            have hz_in_q : z ∈ (Walk.cons hsa r_tail).support := List.mem_cons_of_mem _ hz
            refine ⟨hp_B1 z (hq_sub z hz_in_q), fun hzB ↦ ?_⟩
            have hzs : z = s := hq_B z hz_in_q hzB
            subst hzs
            have hnod := hq.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnod
            exact hnod.1 hz
          have hr_U : ∀ z ∈ (r_tail.append (Walk.cons hw₀u Walk.nil)).support, z ∈ U := by
            intro z hz
            rcases (Walk.mem_support_append_iff _ _).mp hz with h1 | h2
            · exact Or.inl (hr_B1 z h1)
            · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at h2
              rcases h2 with rfl | rfl
              · exact Or.inl ⟨hw₀B₁, hw₀_notB⟩
              · exact huU
          let w_H : H.Walk ⟨a_v, Or.inl (hr_B1 a_v (Walk.start_mem_support r_tail))⟩ ⟨u, huU⟩ :=
            (r_tail.append (Walk.cons hw₀u Walk.nil)).induce U hr_U
          have ha_A : (⟨a_v, Or.inl (hr_B1 a_v (Walk.start_mem_support r_tail))⟩ : U) ∈ A := by
            rcases ha_xy with rfl | rfl
            exacts [Or.inl rfl, Or.inr rfl]
          refine ⟨_, w_H, ha_A, fun z hz hzC ↦ ?_⟩
          have hz_G : z.1 ∈ (r_tail.append (Walk.cons hw₀u Walk.nil)).support :=
            mem_support_of_induce _ hr_U hz
          rcases (Walk.mem_support_append_iff _ _).mp hz_G with h1 | h2
          · exact ((hr_B1 z.1 h1).1.1 hzC).elim
          · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at h2
            exact h2.resolve_left fun hzw ↦ hw₀B₁.1 (hzw ▸ hzC)
      obtain ⟨a₁, w₁, ha₁A, hw₁C⟩ := hex_walk_avoid_C u₁ (Or.inr (Or.inl rfl)) hu₁NP.1
      obtain ⟨a₂, w₂, ha₂A, hw₂C⟩ := hex_walk_avoid_C u₂ (Or.inr (Or.inr rfl)) hu₂NP.1
      have hle1 : S.ncard ≤ 1 := by omega
      rcases (Set.ncard_le_one_iff_eq (hs := Set.toFinite S)).mp hle1 with hSe | ⟨s₀, hSe⟩
      · obtain ⟨z, _, hzS⟩ := hS_sep ha₁A (Or.inl rfl) w₁
        rw [hSe] at hzS; exact hzS.elim
      · obtain ⟨z₁, hz₁w, hz₁S⟩ := hS_sep ha₁A (Or.inl rfl) w₁
        obtain ⟨z₂, hz₂w, hz₂S⟩ := hS_sep ha₂A (Or.inr rfl) w₂
        rw [hSe, Set.mem_singleton_iff] at hz₁S hz₂S
        rw [hz₁S] at hz₁w; rw [hz₂S] at hz₂w
        have hs₀_notC : s₀.1 ∉ C := fun hsC ↦
          hu12 ((hw₁C s₀ hz₁w hsC).symm.trans (hw₂C s₀ hz₂w hsC))
        have hs₀_B1 : s₀.1 ∈ compVerts G {v : V | v ∈ C} B₁ ∧ s₀.1 ∉ compVerts G {x, y} B := by
          rcases s₀.2 with h | h | h
          exacts [h, (hs₀_notC (h ▸ hu₁NP.1.1)).elim, (hs₀_notC (h ▸ hu₂NP.1.1)).elim]
        refine ⟨s₀.1, hs₀_B1.1, hs₀_B1.2, fun b hbB p hpP w hwQ ↦ ?_⟩
        obtain ⟨b_last, v_end, q, hq_path, hb_inB, hvend_eq, hq_sub, hq_B, hq_C⟩ :=
          exists_path_last_to_first w (A := compVerts G {x, y} B) (B := {v : V | v ∈ C})
            hbB (hPC p hpP)
        have hvend_NP : v_end ∈ ({u₁, u₂} : Set V) := by
          cases q with
          | nil => exact ((hBsubB₁ hb_inB).1 hvend_eq).elim
          | cons hadj_q r_q =>
            let q0 := Walk.cons hadj_q r_q
            have hq_B1 : ∀ k < q0.length,
                q0.getVert k ∈ compVerts G {v : V | v ∈ C} B₁ := by
              intro k hk
              induction k with
              | zero => exact hBsubB₁ hb_inB
              | succ k ih =>
                refine (mem_compVerts_or_mem_of_adj (ih (by omega))
                  (q0.adj_getVert_succ (by omega))).resolve_right fun hzC ↦ ?_
                have hzeq := hq_C _ (Walk.getVert_mem_support q0 (k + 1)) hzC
                have hnod := hq_path.getVert_injOn
                  (by simp only [Set.mem_ofPred_eq]; dsimp only [q0] at hk ⊢; omega)
                  (by simp only [Set.mem_ofPred_eq]; dsimp only [q0] at hk ⊢; omega)
                  (hzeq.trans q0.getVert_length.symm)
                omega
            have hlen_pos : 1 ≤ q0.length := by simp [q0]
            have hadj_end := q0.adj_getVert_succ (i := q0.length - 1) (by omega)
            rw [Nat.sub_add_cancel hlen_pos, Walk.getVert_length] at hadj_end
            have hvend_P : v_end ∈ P := ((hpart v_end).mp hvend_eq).resolve_right
              (hwQ v_end (hq_sub v_end (Walk.end_mem_support q0)))
            rw [← hNP]
            exact ⟨⟨hvend_eq, _, hq_B1 _ (by omega), hadj_end⟩, hvend_P⟩
        cases q with
        | nil => exact ((hBsubB₁ hb_inB).1 hvend_eq).elim
        | @cons _ a_step _ hadj_step r_step =>
          have ha_notB : a_step ∉ compVerts G {x, y} B := fun hB ↦
            hadj_step.ne.symm
              (hq_B a_step (List.mem_cons_of_mem _ (Walk.start_mem_support r_step)) hB)
          have ha_xy : a_step = x ∨ a_step = y :=
            (mem_compVerts_or_mem_of_adj hb_inB hadj_step).resolve_left ha_notB
          have hr_U : ∀ z ∈ r_step.support, z ∈ U := by
            intro z hz
            have hzq : z ∈ (Walk.cons hadj_step r_step).support := List.mem_cons_of_mem _ hz
            by_cases hzC : z ∈ C
            · have hzv : z = v_end := hq_C z hzq hzC
              exact Or.inr (hzv ▸ hvend_NP)
            · refine Or.inl ⟨all_outside_C_in_B1 hG B₀ hcut B D hBD hB₀sub hmax
                hC hCeven hCG1 hBsubB₁ hCmax hzC, fun hzB ↦ ?_⟩
              have hzb := hq_B z hzq hzB
              subst hzb
              have hnod := hq_path.support_nodup
              simp only [Walk.support_cons, List.nodup_cons] at hnod
              exact hnod.1 hz
          let r_H : H.Walk ⟨a_step, hr_U _ (Walk.start_mem_support r_step)⟩
              ⟨v_end, Or.inr hvend_NP⟩ := r_step.induce U hr_U
          have ha_A : (⟨a_step, hr_U _ (Walk.start_mem_support r_step)⟩ : U) ∈ A := by
            rcases ha_xy with rfl | rfl; exacts [Or.inl rfl, Or.inr rfl]
          have hv_T : (⟨v_end, Or.inr hvend_NP⟩ : U) ∈ T := by
            rcases hvend_NP with rfl | rfl; exacts [Or.inl rfl, Or.inr rfl]
          obtain ⟨z_hit, hz_hit_s, hz_hit_S⟩ := hS_sep ha_A hv_T r_H
          rw [hSe, Set.mem_singleton_iff] at hz_hit_S
          rw [hz_hit_S] at hz_hit_s
          exact hq_sub s₀.1 (List.mem_cons_of_mem _ (mem_support_of_induce r_step hr_U hz_hit_s))

/-- When $N_C(B_1) \cap P = \{u_1, u_2\}$ ($u_1 \ne u_2$), $x \notin C$, and every walk from $B$ to
$Q$ in $G - P$ passes through $y$, Menger's theorem produces two internally-disjoint simple paths
from $x$ to $u_1, u_2$ inside $(B_1 \setminus (B \cup \{y\})) \cup \{x, u_1, u_2\}$ (`main.tex`
lines 472–474, 494–498). -/
lemma exists_two_paths_from_cut_to_two_part {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x₀ y₀ : V} (B₀ : (G.induce ({x₀, y₀}ᶜ : Set V)).ConnectedComponent)
    {x y : V} (hcut : IsGoodCut G x y)
    (B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) (hBD : B ≠ D)
    (hB₀sub : compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x, y} B)
    (hmax : ∀ (x' y' : V), IsGoodCut G x' y' →
      x' ∉ compVerts G {x₀, y₀} B₀ → y' ∉ compVerts G {x₀, y₀} B₀ →
      ∀ (B' : (G.induce ({x', y'}ᶜ : Set V)).ConnectedComponent),
      compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x', y'} B' →
      (compVerts G {x', y'} B').ncard ≤ (compVerts G {x, y} B).ncard)
    {C : List V} (hC : IsCycleList G C) (hCeven : Even C.length)
    (hCG1 : ∀ v ∈ C, v ∈ compVerts G {x, y} D ∪ {x, y})
    {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁)
    (hCmax : ∀ (C' : List V), IsCycleList G C' → Even C'.length →
      (∀ v ∈ C', v ∈ compVerts G {x, y} D ∪ {x, y}) →
      ∀ (B₁' : (G.induce {v : V | v ∈ C'}ᶜ).ConnectedComponent),
        compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C'} B₁' →
        (compVerts G {v : V | v ∈ C'} B₁').ncard ≤ (compVerts G {v : V | v ∈ C} B₁).ncard)
    {P Q : Set V} (hpart : ∀ v, v ∈ C ↔ v ∈ P ∨ v ∈ Q) (hdisjPQ : Disjoint P Q)
    {u₁ u₂ : V} (hu12 : u₁ ≠ u₂)
    (hNP : compNeighbors G {v : V | v ∈ C} B₁ ∩ P = {u₁, u₂})
    (hxC : x ∉ C) (hyP : y ∉ P)
    (hy_sepQ : ∀ b ∈ compVerts G {x, y} B, ∀ q ∈ Q, ∀ w : G.Walk b q,
      (∀ v ∈ w.support, v ∉ P) → y ∈ w.support) :
    ∃ (π₁ : G.Walk x u₁) (π₂ : G.Walk x u₂),
      π₁.IsPath ∧ π₂.IsPath ∧ 1 ≤ π₁.length ∧ 1 ≤ π₂.length ∧
      (∀ z ∈ π₁.support, z ∈ π₂.support → z = x) ∧
      (∀ z ∈ π₁.support,
        (z ∈ compVerts G {v : V | v ∈ C} B₁ ∧ z ∉ compVerts G {x, y} B ∧ z ≠ y) ∨ z = u₁) ∧
      (∀ z ∈ π₂.support,
        (z ∈ compVerts G {v : V | v ∈ C} B₁ ∧ z ∉ compVerts G {x, y} B ∧ z ≠ y) ∨ z = u₂) := by
  classical
  have h2 := clTwoConnected hG
  have h6 := six_le_length_of_even_isCycleList hG.2.1 hC hCeven
  have hPC : ∀ v ∈ P, v ∈ C := fun v hv ↦ (hpart v).mpr (Or.inl hv)
  have hu₁NP : u₁ ∈ compNeighbors G {v : V | v ∈ C} B₁ ∩ P := hNP ▸ Or.inl rfl
  have hu₂NP : u₂ ∈ compNeighbors G {v : V | v ∈ C} B₁ ∩ P := hNP ▸ Or.inr rfl
  let W : Set V := {z : V | z ∈ compVerts G {v : V | v ∈ C} B₁ ∧
    z ∉ compVerts G {x, y} B ∧ z ≠ x ∧ z ≠ y} ∪ {u₁, u₂}
  let H : SimpleGraph W := G.induce W
  let A : Set W := {w : W | G.Adj x w.1}
  let u₁W : W := ⟨u₁, Or.inr (Or.inl rfl)⟩
  let u₂W : W := ⟨u₂, Or.inr (Or.inr rfl)⟩
  let T : Set W := {u₁W, u₂W}
  have hW_props : ∀ w : W, w.1 ≠ x ∧ w.1 ≠ y ∧ w.1 ∉ compVerts G {x, y} B := by
    rintro ⟨z, ⟨_, hzB, hzx, hzy⟩ | rfl | rfl⟩
    · exact ⟨hzx, hzy, hzB⟩
    · exact ⟨fun h ↦ hxC (h ▸ hu₁NP.1.1), fun h ↦ hyP (h ▸ hu₁NP.2),
        fun hB ↦ (hBsubB₁ hB).1 hu₁NP.1.1⟩
    · exact ⟨fun h ↦ hxC (h ▸ hu₂NP.1.1), fun h ↦ hyP (h ▸ hu₂NP.2),
        fun hB ↦ (hBsubB₁ hB).1 hu₂NP.1.1⟩
  have hsep2 : ∀ S : Set W, H.IsABSeparator A T S → 2 ≤ S.ncard := by
    intro S hS; by_contra hlt
    have hle1 : S.ncard ≤ 1 := by omega
    obtain ⟨b₀, hb₀B, hxb₀⟩ := exists_adj_mem_compVerts_left h2 hcut.1.1 B
    have hkill_z : ∀ (z₀ : V), z₀ ≠ x → z₀ ≠ y → z₀ ∉ compVerts G {x, y} B →
        (∀ a ∈ A, ∀ t ∈ T, ∀ p : H.Walk a t, ∃ z ∈ p.support, z.1 = z₀) → False := by
      intro z₀ hz₀x hz₀y hz₀B hhit
      have hsep_BC : ∀ b ∈ compVerts G {x, y} B, ∀ c ∈ C, ∀ w : G.Walk b c,
          ∃ z ∈ w.support, z ∈ ({z₀, y} : Set V) := by
        intro b hbB c hcC w
        obtain ⟨b_l, c_f, q, hq, hb_inB, hc_inC, hq_sub, hq_B, hq_C⟩ :=
          exists_path_last_to_first w (A := compVerts G {x, y} B) (B := {v : V | v ∈ C}) hbB hcC
        rcases (hpart c_f).mp hc_inC with hcfP | hcfQ
        · cases q with
          | nil => exact ((hBsubB₁ hb_inB).1 hc_inC).elim
          | @cons _ a_st _ hadj_st r_st =>
            have ha_notB : a_st ∉ compVerts G {x, y} B := fun hB ↦
              hadj_st.ne.symm
                (hq_B a_st (List.mem_cons_of_mem _ (Walk.start_mem_support r_st)) hB)
            rcases (mem_compVerts_or_mem_of_adj hb_inB hadj_st).resolve_left ha_notB with hax | hay
            · subst hax
              cases r_st with
              | nil => exact (hxC hc_inC).elim
              | @cons _ w_st _ hadj_xw r_tail =>
                by_cases hy_in : y ∈ (Walk.cons hadj_xw r_tail).support
                · exact ⟨y, hq_sub y (List.mem_cons_of_mem _ hy_in), Or.inr rfl⟩
                · have hcf_NP : c_f ∈ ({u₁, u₂} : Set V) := by
                    let q0 := Walk.cons hadj_st (Walk.cons hadj_xw r_tail)
                    have hq0_B1 : ∀ k < q0.length,
                        q0.getVert k ∈ compVerts G {v : V | v ∈ C} B₁ := by
                      intro k hk; induction k with
                      | zero => exact hBsubB₁ hb_inB
                      | succ k ih =>
                        refine (mem_compVerts_or_mem_of_adj (ih (by omega))
                          (q0.adj_getVert_succ (by omega))).resolve_right fun hzC ↦ ?_
                        have hzeq := hq_C _ (Walk.getVert_mem_support q0 (k + 1)) hzC
                        have hinj : k + 1 = q0.length := hq.getVert_injOn
                          (by simp only [Set.mem_ofPred_eq]; dsimp only [q0] at hk ⊢; omega)
                          (by simp only [Set.mem_ofPred_eq]; dsimp only [q0] at hk ⊢; omega)
                          (hzeq.trans q0.getVert_length.symm)
                        omega
                    have hlen_pos : 1 ≤ q0.length := by simp [q0]
                    have hadj_end := q0.adj_getVert_succ (i := q0.length - 1) (by omega)
                    rw [Nat.sub_add_cancel hlen_pos, Walk.getVert_length] at hadj_end
                    rw [← hNP]; exact ⟨⟨hc_inC, _, hq0_B1 _ (by omega), hadj_end⟩, hcfP⟩
                  have hr_W : ∀ z ∈ r_tail.support, z ∈ W := by
                    intro z hz
                    have hzr : z ∈ (Walk.cons hadj_xw r_tail).support := List.mem_cons_of_mem _ hz
                    have hzq : z ∈ (Walk.cons hadj_st (Walk.cons hadj_xw r_tail)).support :=
                      List.mem_cons_of_mem _ hzr
                    by_cases hzC : z ∈ C
                    · exact Or.inr ((hq_C z hzq hzC) ▸ hcf_NP)
                    · refine Or.inl ⟨all_outside_C_in_B1 hG B₀ hcut B D hBD hB₀sub hmax
                        hC hCeven hCG1 hBsubB₁ hCmax hzC, fun hzB ↦ ?_, fun hzx ↦ ?_,
                        fun hzy ↦ hy_in (hzy ▸ hzr)⟩
                      · have hzb := hq_B z hzq hzB; subst hzb
                        have hnod := hq.support_nodup
                        simp only [Walk.support_cons, List.nodup_cons] at hnod
                        exact hnod.1 hzr
                      · subst hzx
                        have hnod := hq.support_nodup
                        simp only [Walk.support_cons, List.nodup_cons] at hnod
                        exact hnod.2.1 hz
                  let r_H : H.Walk ⟨w_st, hr_W _ (Walk.start_mem_support r_tail)⟩
                      ⟨c_f, Or.inr hcf_NP⟩ := r_tail.induce W hr_W
                  have hw_A : (⟨w_st, hr_W _ (Walk.start_mem_support r_tail)⟩ : W) ∈ A := hadj_xw
                  have hcf_T : (⟨c_f, Or.inr hcf_NP⟩ : W) ∈ T := by
                    rcases hcf_NP with rfl | rfl; exacts [Or.inl rfl, Or.inr rfl]
                  obtain ⟨z_h, hz_hs, hz_heq⟩ := hhit _ hw_A _ hcf_T r_H
                  have hz₀_in_r : z₀ ∈ r_tail.support :=
                    hz_heq ▸ mem_support_of_induce r_tail hr_W hz_hs
                  exact ⟨z₀, hq_sub z₀ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz₀_in_r)),
                    Or.inl rfl⟩
            · exact ⟨a_st, hq_sub a_st (List.mem_cons_of_mem _ (Walk.start_mem_support r_st)),
                Or.inr hay⟩
        · have hq_noP : ∀ v ∈ q.support, v ∉ P := fun v hv hvP ↦ by
            have hv_cf := hq_C v hv (hPC v hvP)
            exact Set.disjoint_left.mp hdisjPQ (hv_cf ▸ hvP) hcfQ
          exact ⟨y, hq_sub y (hy_sepQ b_l hb_inB c_f hcfQ q hq_noP), Or.inr rfl⟩
      obtain ⟨⟨B', hB'eq⟩, _⟩ := sep_B_from_C_implies hG B₀ hcut B D hBD hB₀sub hmax hC h6 hz₀y
        hz₀B (fun h ↦ h.1 (Or.inr rfl)) hsep_BC
      have hb₀B' : b₀ ∈ compVerts G {z₀, y} B' := hB'eq.symm ▸ hb₀B
      have hx_not_pair : x ∉ ({z₀, y} : Set V) := by
        rintro (rfl | rfl); exacts [hz₀x rfl, hcut.1.1 rfl]
      have hxB' : x ∈ compVerts G {z₀, y} B' :=
        (mem_compVerts_or_mem_of_adj hb₀B' hxb₀.symm).resolve_right hx_not_pair
      exact (hB'eq ▸ hxB').1 (Or.inl rfl)
    rcases (Set.ncard_le_one_iff_eq (hs := Set.toFinite S)).mp hle1 with hSe | ⟨s₀, hSe⟩
    · exact hkill_z u₁ (hW_props u₁W).1 (hW_props u₁W).2.1 (hW_props u₁W).2.2
        fun a ha t ht p ↦ by
          obtain ⟨z, _, hzs⟩ := hS ha ht p; rw [hSe] at hzs; exact hzs.elim
    · exact hkill_z s₀.1 (hW_props s₀).1 (hW_props s₀).2.1 (hW_props s₀).2.2
        fun a ha t ht p ↦ by
          obtain ⟨z, hz, hzs⟩ := hS ha ht p
          rw [hSe, Set.mem_singleton_iff] at hzs
          exact ⟨z, hz, congrArg Subtype.val hzs⟩
  obtain ⟨a, b, p, ha, hb, hp, hdisj⟩ := exists_disjoint_paths_menger H A T 2 hsep2
  have hb_ne : b 0 ≠ b 1 := fun h ↦
    hdisj 0 1 (by decide) (b 0) (Walk.end_mem_support (p 0))
      (by rw [h]; exact Walk.end_mem_support (p 1))
  let qW : ∀ i : Fin 2, G.Walk (a i).1 (b i).1 := fun i ↦ liftInduceWalk (p i)
  have hadj_a : ∀ i : Fin 2, G.Adj x (a i).1 := fun i ↦ ha i
  let leg : ∀ i : Fin 2, G.Walk x (b i).1 := fun i ↦ Walk.cons (hadj_a i) (qW i)
  have hmk_leg : ∀ i : Fin 2,
      (leg i).IsPath ∧ 1 ≤ (leg i).length ∧
      ∀ z ∈ (leg i).support,
        (z ∈ compVerts G {v : V | v ∈ C} B₁ ∧ z ∉ compVerts G {x, y} B ∧ z ≠ y) ∨
          z = (b i).1 := by
    intro i
    have hpi_path : (qW i).IsPath := liftInduceWalk_isPath (hp i)
    have hx_not_pi : x ∉ (qW i).support := fun hm ↦ by
      dsimp only [qW] at hm
      rw [liftInduceWalk_support, List.mem_map] at hm
      obtain ⟨w, _, heq⟩ := hm; exact (hW_props w).1 heq
    refine ⟨Walk.IsPath.cons hpi_path hx_not_pi, by simp [leg], fun z hz ↦ ?_⟩
    rcases List.mem_cons.mp hz with rfl | hzp
    · exact Or.inl ⟨all_outside_C_in_B1 hG B₀ hcut B D hBD hB₀sub hmax
        hC hCeven hCG1 hBsubB₁ hCmax hxC, fun h ↦ h.1 (Or.inl rfl), hcut.1.1⟩
    · dsimp only [qW] at hzp
      rw [liftInduceWalk_support, List.mem_map] at hzp
      obtain ⟨w, hws, rfl⟩ := hzp
      rcases w.2 with ⟨hwB₁, hwB, _, hwy⟩ | hw1 | hw2
      · exact Or.inl ⟨hwB₁, hwB, hwy⟩
      · have hw_eq : w = b i := by
          have hw_u1 : w = u₁W := Subtype.ext hw1
          rcases hb i with hbi | hbi
          · exact hw_u1.trans hbi.symm
          · exfalso
            have hb_other : ∃ j : Fin 2, j ≠ i ∧ b j = u₁W := by
              fin_cases i
              · exact ⟨1, by decide, (hb 1).resolve_right fun h1 ↦ hb_ne (hbi.trans h1.symm)⟩
              · exact ⟨0, by decide, (hb 0).resolve_right fun h0 ↦ hb_ne (h0.trans hbi.symm)⟩
            obtain ⟨j, hij, hbj⟩ := hb_other
            exact hdisj i j hij.symm w hws
              (by rw [hw_u1, ← hbj]; exact Walk.end_mem_support (p j))
        exact Or.inr (congrArg Subtype.val hw_eq)
      · have hw_eq : w = b i := by
          have hw_u2 : w = u₂W := Subtype.ext hw2
          rcases hb i with hbi | hbi
          · exfalso
            have hb_other : ∃ j : Fin 2, j ≠ i ∧ b j = u₂W := by
              fin_cases i
              · exact ⟨1, by decide, (hb 1).resolve_left fun h1 ↦ hb_ne (hbi.trans h1.symm)⟩
              · exact ⟨0, by decide, (hb 0).resolve_left fun h0 ↦ hb_ne (h0.trans hbi.symm)⟩
            obtain ⟨j, hij, hbj⟩ := hb_other
            exact hdisj i j hij.symm w hws
              (by rw [hw_u2, ← hbj]; exact Walk.end_mem_support (p j))
          · exact hw_u2.trans hbi.symm
        exact Or.inr (congrArg Subtype.val hw_eq)
  have hleg_inter : ∀ z ∈ (leg 0).support, z ∈ (leg 1).support → z = x := by
    intro z hz0 hz1
    rcases List.mem_cons.mp hz0 with rfl | hz0'
    · rfl
    · rcases List.mem_cons.mp hz1 with rfl | hz1'
      · rfl
      · dsimp only [qW] at hz0' hz1'
        rw [liftInduceWalk_support, List.mem_map] at hz0' hz1'
        obtain ⟨w0, hw0s, rfl⟩ := hz0'; obtain ⟨w1, hw1s, heq⟩ := hz1'
        obtain rfl : w0 = w1 := Subtype.ext heq.symm
        exact (hdisj 0 1 (by decide) w0 hw0s hw1s).elim
  obtain ⟨hp0, hl0, hm0⟩ := hmk_leg 0
  obtain ⟨hp1, hl1, hm1⟩ := hmk_leg 1
  rcases hb 0 with hb0 | hb0
  · have hb1 : b 1 = u₂W := (hb 1).resolve_left fun h1 ↦ hb_ne (hb0.trans h1.symm)
    have he0 : (b 0).1 = u₁ := congrArg Subtype.val hb0
    have he1 : (b 1).1 = u₂ := congrArg Subtype.val hb1
    exact ⟨(leg 0).copy rfl he0, (leg 1).copy rfl he1,
      (Walk.isPath_copy ..).mpr hp0, (Walk.isPath_copy ..).mpr hp1,
      by rwa [Walk.length_copy], by rwa [Walk.length_copy],
      fun z h0 h1 ↦ hleg_inter z (by rwa [Walk.support_copy] at h0)
        (by rwa [Walk.support_copy] at h1),
      fun z h0 ↦ (hm0 z (by rwa [Walk.support_copy] at h0)).imp_right (·.trans he0),
      fun z h1 ↦ (hm1 z (by rwa [Walk.support_copy] at h1)).imp_right (·.trans he1)⟩
  · have hb1 : b 1 = u₁W := (hb 1).resolve_right fun h1 ↦ hb_ne (hb0.trans h1.symm)
    have he0 : (b 0).1 = u₂ := congrArg Subtype.val hb0
    have he1 : (b 1).1 = u₁ := congrArg Subtype.val hb1
    exact ⟨(leg 1).copy rfl he1, (leg 0).copy rfl he0,
      (Walk.isPath_copy ..).mpr hp1, (Walk.isPath_copy ..).mpr hp0,
      by rwa [Walk.length_copy], by rwa [Walk.length_copy],
      fun z h1 h0 ↦ hleg_inter z (by rwa [Walk.support_copy] at h0)
        (by rwa [Walk.support_copy] at h1),
      fun z h1 ↦ (hm1 z (by rwa [Walk.support_copy] at h1)).imp_right (·.trans he1),
      fun z h0 ↦ (hm0 z (by rwa [Walk.support_copy] at h0)).imp_right (·.trans he0)⟩

end MengerHelpers

/-! ### 2. Subclaim 5.4 -/

section SubclaimOneNeighbor

/-- **Subclaim 5.4**: either $|N_X(B_1)| = 1$ or $|N_Y(B_1)| = 1$. -/
theorem clOneNeighbor {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x₀ y₀ : V} (B₀ : (G.induce ({x₀, y₀}ᶜ : Set V)).ConnectedComponent)
    {x y : V} (hcut : IsGoodCut G x y)
    (B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) (hBD : B ≠ D)
    (hB₀sub : compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x, y} B)
    (hmax : ∀ (x' y' : V), IsGoodCut G x' y' →
      x' ∉ compVerts G {x₀, y₀} B₀ → y' ∉ compVerts G {x₀, y₀} B₀ →
      ∀ (B' : (G.induce ({x', y'}ᶜ : Set V)).ConnectedComponent),
      compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x', y'} B' →
      (compVerts G {x', y'} B').ncard ≤ (compVerts G {x, y} B).ncard)
    {C : List V} (hC : IsCycleList G C) (hCeven : Even C.length)
    (hCG1 : ∀ v ∈ C, v ∈ compVerts G {x, y} D ∪ {x, y})
    {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁)
    (hCmax : ∀ (C' : List V), IsCycleList G C' → Even C'.length →
      (∀ v ∈ C', v ∈ compVerts G {x, y} D ∪ {x, y}) →
      ∀ (B₁' : (G.induce {v : V | v ∈ C'}ᶜ).ConnectedComponent),
        compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C'} B₁' →
        (compVerts G {v : V | v ∈ C'} B₁').ncard ≤ (compVerts G {v : V | v ∈ C} B₁).ncard) :
    (compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C).ncard = 1 ∨
      (compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartY C).ncard = 1 := by
  classical
  have h2 := clTwoConnected hG
  have h6 := six_le_length_of_even_isCycleList hG.2.1 hC hCeven
  obtain ⟨⟨hX1, hX2⟩, ⟨hY1, hY2⟩⟩ := clTwoNeighbor hG hcut hBD hC hCeven hCG1 hBsubB₁
  by_contra hnot
  push Not at hnot
  have hXeq2 : (compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C).ncard = 2 := by omega
  have hYeq2 : (compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartY C).ncard = 2 := by omega
  obtain ⟨x₁, x₂, hx12, hNX⟩ := eq_pair_of_ncard_eq_two hXeq2
  obtain ⟨y₁, y₂, hy12, hNY⟩ := eq_pair_of_ncard_eq_two hYeq2
  have hspX : ∀ {i j : ℕ} (hi : i < C.length) (hj : j < C.length),
      C[i]'hi ∈ cyclePartX C → C[j]'hj ∈ cyclePartX C → Even (cycleSpan C i j) :=
    fun hi hj h1 h2 ↦ (even_cycleSpan_iff_same_part hC hCeven hi hj).mpr (Or.inl ⟨h1, h2⟩)
  have hspY : ∀ {i j : ℕ} (hi : i < C.length) (hj : j < C.length),
      C[i]'hi ∈ cyclePartY C → C[j]'hj ∈ cyclePartY C → Even (cycleSpan C i j) :=
    fun hi hj h1 h2 ↦ (even_cycleSpan_iff_same_part hC hCeven hi hj).mpr (Or.inr ⟨h1, h2⟩)
  have hceX : ∀ {u v : V}, u ∈ cyclePartX C → v ∈ cyclePartX C → s(u, v) ∉ cycleEdgeSet C :=
    fun h1 h2 ↦ not_mem_cycleEdgeSet_of_same_part hC hCeven (Or.inl ⟨h1, h2⟩)
  have hceY : ∀ {u v : V}, u ∈ cyclePartY C → v ∈ cyclePartY C → s(u, v) ∉ cycleEdgeSet C :=
    fun h1 h2 ↦ not_mem_cycleEdgeSet_of_same_part hC hCeven (Or.inr ⟨h1, h2⟩)
  have hdisjXY := disjoint_cyclePartX_cyclePartY hC
  obtain ⟨x', hx'B₁, hx'B, hx'_sep⟩ := exists_sep_in_G_minus_Q_of_two_mem_part
    hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁ hCmax
    mem_C_iff_mem_X_or_Y hdisjXY hspX hceX hx12 hNX
  obtain ⟨y', hy'B₁, hy'B, hy'_sep⟩ := exists_sep_in_G_minus_Q_of_two_mem_part
    hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁ hCmax
    (fun v ↦ (mem_C_iff_mem_X_or_Y v).trans or_comm) hdisjXY.symm hspY hceY hy12 hNY
  have hsep_BC : ∀ b ∈ compVerts G {x, y} B, ∀ c ∈ C, ∀ w : G.Walk b c,
      ∃ z ∈ w.support, z ∈ ({x', y'} : Set V) := by
    intro b hbB c hcC w
    obtain ⟨c₀, q, _, hc₀C, hq_sub, hq_first⟩ :=
      exists_path_first_mem w (T := {v : V | v ∈ C}) ⟨c, Walk.end_mem_support w, hcC⟩
    rcases (mem_C_iff_mem_X_or_Y c₀).mp hc₀C with hc₀X | hc₀Y
    · have hnoY : ∀ v ∈ q.support, v ∉ cyclePartY C := fun v hv hvY ↦
        Set.disjoint_left.mp hdisjXY
          ((hq_first v hv ((mem_C_iff_mem_X_or_Y v).mpr (Or.inr hvY))) ▸ hc₀X) hvY
      exact ⟨x', hq_sub x' (hx'_sep b hbB c₀ hc₀X q hnoY), Or.inl rfl⟩
    · have hnoX : ∀ v ∈ q.support, v ∉ cyclePartX C := fun v hv hvX ↦
        Set.disjoint_left.mp hdisjXY hvX
          ((hq_first v hv ((mem_C_iff_mem_X_or_Y v).mpr (Or.inl hvX))) ▸ hc₀Y)
      exact ⟨y', hq_sub y' (hy'_sep b hbB c₀ hc₀Y q hnoX), Or.inr rfl⟩
  have hxy'_ne : x' ≠ y' := fun heq ↦ by
    subst heq
    obtain ⟨b₀, hb₀B⟩ := compVerts_nonempty G {x, y} B
    have hc₀_ex : ∃ c₀ ∈ C, c₀ ≠ x' := ⟨C[0]'hC.pos_length, List.getElem_mem _,
      fun h ↦ hx'B₁.1 (h ▸ List.getElem_mem _)⟩
    obtain ⟨c₀, hc₀C, hc₀ne⟩ := hc₀_ex
    exact not_sep_of_ncard_le_one h2 (A := compVerts G {x, y} B) (B := {v : V | v ∈ C})
      (T := {x'}) ⟨b₀, hb₀B, fun h ↦ hx'B (h ▸ hb₀B)⟩ ⟨c₀, hc₀C, hc₀ne⟩
      (by simp) fun a b ha hb p ↦ by
        obtain ⟨z, hz, hzpair⟩ := hsep_BC a ha b hb p
        exact ⟨z, hz, by rcases hzpair with rfl | rfl <;> rfl⟩
  obtain ⟨_, hxy_cases⟩ := sep_B_from_C_implies hG B₀ hcut B D hBD hB₀sub hmax hC h6 hxy'_ne
    hx'B hy'B hsep_BC
  -- Finish symmetrically for (x' = x ∧ y' = y) or (x' = y ∧ y' = x) via a helper parameterized
  -- by (X, Y) vs (Y, X)!
  have hfinish : ∀ {P Q : Set V},
      (∀ v, v ∈ C ↔ v ∈ P ∨ v ∈ Q) → Disjoint P Q →
      (∀ {i j : ℕ} (hi : i < C.length) (hj : j < C.length),
        C[i]'hi ∈ P → C[j]'hj ∈ P → Even (cycleSpan C i j)) →
      (∀ {i j : ℕ} (hi : i < C.length) (hj : j < C.length),
        C[i]'hi ∈ Q → C[j]'hj ∈ Q → Even (cycleSpan C i j)) →
      ∀ {p₁ p₂ q₁ q₂ : V}, p₁ ≠ p₂ → q₁ ≠ q₂ →
      compNeighbors G {v : V | v ∈ C} B₁ ∩ P = {p₁, p₂} →
      compNeighbors G {v : V | v ∈ C} B₁ ∩ Q = {q₁, q₂} →
      (∀ b ∈ compVerts G {x, y} B, ∀ p ∈ P, ∀ w : G.Walk b p,
        (∀ v ∈ w.support, v ∉ Q) → x ∈ w.support) →
      (∀ b ∈ compVerts G {x, y} B, ∀ q ∈ Q, ∀ w : G.Walk b q,
        (∀ v ∈ w.support, v ∉ P) → y ∈ w.support) → False := by
    intro P Q hp hd hsP hsQ p₁ p₂ q₁ q₂ hp12 hq12 hNP' hNQ' hx_s hy_s
    have hx_notC : x ∉ C := by rcases hxy_cases with ⟨rfl, _⟩ | ⟨_, rfl⟩; exacts [hx'B₁.1, hy'B₁.1]
    have hy_notC : y ∉ C := by rcases hxy_cases with ⟨_, rfl⟩ | ⟨rfl, _⟩; exacts [hy'B₁.1, hx'B₁.1]
    have hy_notP : y ∉ P := fun h ↦ hy_notC ((hp y).mpr (Or.inl h))
    have hx_notQ : x ∉ Q := fun h ↦ hx_notC ((hp x).mpr (Or.inr h))
    obtain ⟨πx₁, πx₂, hπx₁, hπx₂, hlx₁, hlx₂, hdx, hmx₁, hmx₂⟩ :=
      exists_two_paths_from_cut_to_two_part hG B₀ hcut B D hBD hB₀sub hmax
        hC hCeven hCG1 hBsubB₁ hCmax hp hd hp12 hNP' hx_notC hy_notP hy_s
    -- For y: swap (x, y) via exists_comp_eq_of_adj_closed!
    have hdisjB : Disjoint (compVerts G {x, y} B) ({y, x} : Set V) :=
      Set.disjoint_right.mpr fun z hz hB ↦ hB.1 ((Set.pair_comm y x) ▸ hz)
    have hdisjD : Disjoint (compVerts G {x, y} D) ({y, x} : Set V) :=
      Set.disjoint_right.mpr fun z hz hD ↦ hD.1 ((Set.pair_comm y x) ▸ hz)
    obtain ⟨B_sw, hB_sw⟩ := exists_comp_eq_of_adj_closed (compVerts_nonempty G {x, y} B)
      (connected_induce_compVerts G {x, y} B).preconnected hdisjB
      fun u hu v huv ↦ (mem_compVerts_or_mem_of_adj hu huv).imp_right
        fun hxy ↦ (Set.pair_comm x y) ▸ hxy
    obtain ⟨D_sw, hD_sw⟩ := exists_comp_eq_of_adj_closed (compVerts_nonempty G {x, y} D)
      (connected_induce_compVerts G {x, y} D).preconnected hdisjD
      fun u hu v huv ↦ (mem_compVerts_or_mem_of_adj hu huv).imp_right
        fun hxy ↦ (Set.pair_comm x y) ▸ hxy
    have hBD_sw : B_sw ≠ D_sw := fun h ↦ by
      obtain ⟨b₀, hb₀⟩ := compVerts_nonempty G {x, y} B
      exact Set.disjoint_left.mp (disjoint_compVerts_of_ne hBD) hb₀ (hD_sw ▸ h ▸ hB_sw.symm ▸ hb₀)
    obtain ⟨πy₁, πy₂, hπy₁, hπy₂, hly₁, hly₂, hdy, hmy₁, hmy₂⟩ :=
      exists_two_paths_from_cut_to_two_part hG B₀ (IsGoodCut.symm.mp hcut) B_sw D_sw hBD_sw
        (hB_sw ▸ hB₀sub)
        (fun x'' y'' hg'' hx0 hy0 B'' hsub'' ↦ hB_sw ▸ hmax x'' y'' hg'' hx0 hy0 B'' hsub'')
        hC hCeven
        (fun v hv ↦ (hCG1 v hv).imp (hD_sw.symm ▸ ·) ((Set.pair_comm x y) ▸ ·))
        (hB_sw.symm ▸ hBsubB₁)
        (fun C' h1 h2 h3 B₁' h4 ↦ hCmax C' h1 h2
          (fun v hv ↦ (h3 v hv).imp (hD_sw ▸ ·) ((Set.pair_comm y x) ▸ ·)) B₁' (hB_sw ▸ h4))
        (fun v ↦ (hp v).trans or_comm) hd.symm hq12 hNQ' hy_notC hx_notQ
        (fun b hb p hp' w hw ↦ hx_s b (hB_sw ▸ hb) p hp' w hw)
    have hp₁P : p₁ ∈ P := ((hNP'.symm ▸ Or.inl rfl : p₁ ∈ compNeighbors G {v : V | v ∈ C} B₁ ∩ P)).2
    have hp₂P : p₂ ∈ P := ((hNP'.symm ▸ Or.inr rfl : p₂ ∈ compNeighbors G {v : V | v ∈ C} B₁ ∩ P)).2
    have hq₁Q : q₁ ∈ Q := ((hNQ'.symm ▸ Or.inl rfl : q₁ ∈ compNeighbors G {v : V | v ∈ C} B₁ ∩ Q)).2
    have hq₂Q : q₂ ∈ Q := ((hNQ'.symm ▸ Or.inr rfl : q₂ ∈ compNeighbors G {v : V | v ∈ C} B₁ ∩ Q)).2
    -- Notice πx₁ ∪ πx₂ and πy₁ ∪ πy₂ are vertex-disjoint!
    have hdisj_xy : ∀ z, (z ∈ πx₁.support ∨ z ∈ πx₂.support) →
        (z ∈ πy₁.support ∨ z ∈ πy₂.support) → False := by
      intro z hzx hzy
      have hz_notC : z ∉ C := fun hzC ↦ by
        have hzp : z ∈ P := by
          rcases hzx with hzx1 | hzx2
          · rcases hmx₁ z hzx1 with ⟨hB₁, _, _⟩ | rfl; exacts [(hB₁.1 hzC).elim, hp₁P]
          · rcases hmx₂ z hzx2 with ⟨hB₁, _, _⟩ | rfl; exacts [(hB₁.1 hzC).elim, hp₂P]
        have hzq : z ∈ Q := by
          rcases hzy with hzy1 | hzy2
          · rcases hmy₁ z hzy1 with ⟨hB₁, _, _⟩ | rfl; exacts [(hB₁.1 hzC).elim, hq₁Q]
          · rcases hmy₂ z hzy2 with ⟨hB₁, _, _⟩ | rfl; exacts [(hB₁.1 hzC).elim, hq₂Q]
        exact Set.disjoint_left.mp hd hzp hzq
      have hget_x : ∃ wx : G.Walk x z,
          ∀ v ∈ wx.support, v ∈ compVerts G {v : V | v ∈ C} B₁ ∧ v ≠ y := by
        have hsub_x : ∀ {p : V} (π : G.Walk x p), π.IsPath → p ∈ P →
            (∀ v ∈ π.support,
              (v ∈ compVerts G {v : V | v ∈ C} B₁ ∧ v ∉ compVerts G {x, y} B ∧ v ≠ y) ∨ v = p) →
            z ∈ π.support → ∃ wx : G.Walk x z,
              ∀ v ∈ wx.support, v ∈ compVerts G {v : V | v ∈ C} B₁ ∧ v ≠ y := by
          intro p π hπ hpP hm hzπ
          have hpC : p ∈ C := (hp p).mpr (Or.inl hpP)
          obtain ⟨wx, wxR, _, _, _, hwx_s, _, _, _, hspl⟩ := walk_split_at hπ hzπ
          refine ⟨wx, fun v hv ↦ ?_⟩
          rcases hm v (hwx_s v hv) with ⟨hB₁, _, hvy⟩ | rfl
          · exact ⟨hB₁, hvy⟩
          · exact (hz_notC (hspl v hv (Walk.end_mem_support wxR) ▸ hpC)).elim
        rcases hzx with hzx1 | hzx2
        · exact hsub_x πx₁ hπx₁ hp₁P hmx₁ hzx1
        · exact hsub_x πx₂ hπx₂ hp₂P hmx₂ hzx2
      have hget_y : ∃ q ∈ Q, ∃ wy : G.Walk z q,
          ∀ v ∈ wy.support, (v ∈ compVerts G {v : V | v ∈ C} B₁ ∨ v = q) ∧ v ≠ y := by
        have hsub_y : ∀ {q : V} (π : G.Walk y q), π.IsPath → q ∈ Q →
            (∀ v ∈ π.support,
              (v ∈ compVerts G {v : V | v ∈ C} B₁ ∧ v ∉ compVerts G {y, x} B_sw ∧ v ≠ x) ∨ v = q) →
            z ∈ π.support → ∃ wy : G.Walk z q,
              ∀ v ∈ wy.support, (v ∈ compVerts G {v : V | v ∈ C} B₁ ∨ v = q) ∧ v ≠ y := by
          intro q π hπ _ hm hzπ
          have hzy_ne : z ≠ y := by
            obtain ⟨wx, hwx⟩ := hget_x
            exact (hwx z (Walk.end_mem_support wx)).2
          obtain ⟨wyL, wy, _, _, _, _, hwy_s, _, _, hspl⟩ := walk_split_at hπ hzπ
          refine ⟨wy, fun v hv ↦
            ⟨?_, fun hvy ↦ hzy_ne (hspl y (Walk.start_mem_support wyL) (hvy ▸ hv)).symm⟩⟩
          rcases hm v (hwy_s v hv) with ⟨hB₁, _, _⟩ | rfl
          · exact Or.inl hB₁
          · exact Or.inr rfl
        rcases hzy with hzy1 | hzy2
        · obtain ⟨wy, hwy⟩ := hsub_y πy₁ hπy₁ hq₁Q hmy₁ hzy1
          exact ⟨q₁, hq₁Q, wy, hwy⟩
        · obtain ⟨wy, hwy⟩ := hsub_y πy₂ hπy₂ hq₂Q hmy₂ hzy2
          exact ⟨q₂, hq₂Q, wy, hwy⟩
      obtain ⟨wx, hwx⟩ := hget_x
      obtain ⟨q, hqQ, wy, hwy⟩ := hget_y
      obtain ⟨b₀, hb₀B, hxb₀⟩ := exists_adj_mem_compVerts_left h2 hcut.1.1 B
      let w_full : G.Walk b₀ q := Walk.cons hxb₀.symm (wx.append wy)
      have hw_noP : ∀ v ∈ w_full.support, v ∉ P := fun v hv hvP ↦ by
        have hvC : v ∈ C := (hp v).mpr (Or.inl hvP)
        rcases List.mem_cons.mp hv with rfl | hvw
        · exact (hBsubB₁ hb₀B).1 hvC
        · rcases (Walk.mem_support_append_iff wx wy).mp hvw with hvx | hvy
          · exact (hwx v hvx).1.1 hvC
          · rcases (hwy v hvy).1 with hvB₁ | rfl
            · exact hvB₁.1 hvC
            · exact Set.disjoint_left.mp hd hvP hqQ
      have hy_mem := hy_s b₀ hb₀B q hqQ w_full hw_noP
      rcases List.mem_cons.mp hy_mem with rfl | hyw
      · exact hb₀B.1 (Or.inr rfl)
      · rcases (Walk.mem_support_append_iff wx wy).mp hyw with hyx | hyy
        · exact (hwx y hyx).2 rfl
        · exact (hwy y hyy).2 rfl
    -- Build the two bridges P_x = πx₁.reverse.append πx₂ and P_y = πy₁.reverse.append πy₂
    have hp₁C : p₁ ∈ C := (hp p₁).mpr (Or.inl hp₁P)
    have hp₂C : p₂ ∈ C := (hp p₂).mpr (Or.inl hp₂P)
    have hq₁C : q₁ ∈ C := (hp q₁).mpr (Or.inr hq₁Q)
    have hq₂C : q₂ ∈ C := (hp q₂).mpr (Or.inr hq₂Q)
    let Px : G.Walk p₁ p₂ := πx₁.reverse.append πx₂
    let Py : G.Walk q₁ q₂ := πy₁.reverse.append πy₂
    have hPx_path : Px.IsPath := isPath_append_of_support_inter hπx₁.reverse hπx₂
      fun z hz1 hz2 ↦ hdx z (by simpa using hz1) hz2
    have hPy_path : Py.IsPath := isPath_append_of_support_inter hπy₁.reverse hπy₂
      fun z hz1 hz2 ↦ hdy z (by simpa using hz1) hz2
    have hPx_len : 2 ≤ Px.length := by
      dsimp only [Px]; rw [Walk.length_append, Walk.length_reverse]; omega
    have hPy_len : 2 ≤ Py.length := by
      dsimp only [Py]; rw [Walk.length_append, Walk.length_reverse]; omega
    have hPx_C : ∀ z ∈ Px.support, z ∈ C → z = p₁ ∨ z = p₂ := fun z hz hzC ↦ by
      rcases (Walk.mem_support_append_iff πx₁.reverse πx₂).mp hz with hz1 | hz2
      · rw [Walk.support_reverse, List.mem_reverse] at hz1
        exact Or.inl ((hmx₁ z hz1).resolve_left fun h ↦ h.1.1 hzC)
      · exact Or.inr ((hmx₂ z hz2).resolve_left fun h ↦ h.1.1 hzC)
    have hPy_C : ∀ z ∈ Py.support, z ∈ C → z = q₁ ∨ z = q₂ := fun z hz hzC ↦ by
      rcases (Walk.mem_support_append_iff πy₁.reverse πy₂).mp hz with hz1 | hz2
      · rw [Walk.support_reverse, List.mem_reverse] at hz1
        exact Or.inl ((hmy₁ z hz1).resolve_left fun h ↦ h.1.1 hzC)
      · exact Or.inr ((hmy₂ z hz2).resolve_left fun h ↦ h.1.1 hzC)
    have hPx_br : IsCycleBridge G C Px :=
      IsCycleBridge.of_two_le_length hPx_path hPx_len hp₁C hp₂C hp12 hPx_C
    have hPy_br : IsCycleBridge G C Py :=
      IsCycleBridge.of_two_le_length hPy_path hPy_len hq₁C hq₂C hq12 hPy_C
    have hdisj_PxPy : ∀ z ∈ Px.support, z ∉ Py.support := fun z hz1 hz2 ↦ by
      have h1 : z ∈ πx₁.support ∨ z ∈ πx₂.support :=
        ((Walk.mem_support_append_iff πx₁.reverse πx₂).mp hz1).imp_left
          fun h ↦ by simpa using h
      have h2 : z ∈ πy₁.support ∨ z ∈ πy₂.support :=
        ((Walk.mem_support_append_iff πy₁.reverse πy₂).mp hz2).imp_left
          fun h ↦ by simpa using h
      exact hdisj_xy z h1 h2
    obtain ⟨ip₁, hip₁, hep₁⟩ := List.mem_iff_getElem.mp hp₁C
    obtain ⟨ip₂, hip₂, hep₂⟩ := List.mem_iff_getElem.mp hp₂C
    obtain ⟨iq₁, hiq₁, heq₁⟩ := List.mem_iff_getElem.mp hq₁C
    obtain ⟨iq₂, hiq₂, heq₂⟩ := List.mem_iff_getElem.mp hq₂C
    have hspan_Px : Even (cycleSpan C ip₁ ip₂) :=
      hsP hip₁ hip₂ (hep₁.symm ▸ hp₁P) (hep₂.symm ▸ hp₂P)
    have hspan_Py : Even (cycleSpan C iq₁ iq₂) :=
      hsQ hiq₁ hiq₂ (heq₁.symm ▸ hq₁Q) (heq₂.symm ▸ hq₂Q)
    have hR := hcut.exists_adjustablePath h2 B
    have hx_Px : x ∈ Px.support :=
      (Walk.mem_support_append_iff πx₁.reverse πx₂).mpr (Or.inr (Walk.start_mem_support πx₂))
    have hy_Py : y ∈ Py.support :=
      (Walk.mem_support_append_iff πy₁.reverse πy₂).mpr (Or.inr (Walk.start_mem_support πy₂))
    refine hG.2.1 (leBridgeAdjustablePath hC hCeven hPx_br hPy_br hdisj_PxPy
      hip₁ hip₂ hiq₁ hiq₂ hep₁ hep₂ heq₁ heq₂ hspan_Px hspan_Py hR
      hx_Px (fun h ↦ hx_notC (h ▸ hp₁C)) (fun h ↦ hx_notC (h ▸ hp₂C))
      hy_Py (fun h ↦ hy_notC (h ▸ hq₁C)) (fun h ↦ hy_notC (h ▸ hq₂C))
      ?_ ?_ ?_)
    · intro z hzS hzC
      rcases hzS with hzB | rfl | rfl
      · exact (hBsubB₁ hzB).1 hzC
      · exact hx_notC hzC
      · exact hy_notC hzC
    · intro z hzS hzPx
      have hzC_not : z ∉ C := by
        rcases hzS with hzB | rfl | rfl
        · exact (hBsubB₁ hzB).1
        · exact hx_notC
        · exact hy_notC
      rcases hzS with hzB | rfl | rfl
      · exfalso
        rcases (Walk.mem_support_append_iff πx₁.reverse πx₂).mp hzPx with hz1 | hz2
        · rw [Walk.support_reverse, List.mem_reverse] at hz1
          rcases hmx₁ z hz1 with ⟨_, hnB, _⟩ | rfl; exacts [hnB hzB, hzC_not hp₁C]
        · rcases hmx₂ z hz2 with ⟨_, hnB, _⟩ | rfl; exacts [hnB hzB, hzC_not hp₂C]
      · rfl
      · exfalso
        rcases (Walk.mem_support_append_iff πx₁.reverse πx₂).mp hzPx with hz1 | hz2
        · rw [Walk.support_reverse, List.mem_reverse] at hz1
          rcases hmx₁ z hz1 with ⟨_, _, hny⟩ | rfl; exacts [hny rfl, hzC_not hp₁C]
        · rcases hmx₂ z hz2 with ⟨_, _, hny⟩ | rfl; exacts [hny rfl, hzC_not hp₂C]
    · intro z hzS hzPy
      have hzC_not : z ∉ C := by
        rcases hzS with hzB | rfl | rfl
        · exact (hBsubB₁ hzB).1
        · exact hx_notC
        · exact hy_notC
      rcases hzS with hzB | rfl | rfl
      · exfalso
        have hzB_sw : z ∈ compVerts G {y, x} B_sw := hB_sw.symm ▸ hzB
        rcases (Walk.mem_support_append_iff πy₁.reverse πy₂).mp hzPy with hz1 | hz2
        · rw [Walk.support_reverse, List.mem_reverse] at hz1
          rcases hmy₁ z hz1 with ⟨_, hnB, _⟩ | rfl; exacts [hnB hzB_sw, hzC_not hq₁C]
        · rcases hmy₂ z hz2 with ⟨_, hnB, _⟩ | rfl; exacts [hnB hzB_sw, hzC_not hq₂C]
      · exfalso
        rcases (Walk.mem_support_append_iff πy₁.reverse πy₂).mp hzPy with hz1 | hz2
        · rw [Walk.support_reverse, List.mem_reverse] at hz1
          rcases hmy₁ z hz1 with ⟨_, _, hnx⟩ | rfl; exacts [hnx rfl, hzC_not hq₁C]
        · rcases hmy₂ z hz2 with ⟨_, _, hnx⟩ | rfl; exacts [hnx rfl, hzC_not hq₂C]
      · rfl
  rcases hxy_cases with ⟨hx'_eq, hy'_eq⟩ | ⟨hx'_eq, hy'_eq⟩
  · exact hfinish mem_C_iff_mem_X_or_Y hdisjXY hspX hspY hx12 hy12 hNX hNY
      (hx'_eq ▸ hx'_sep) (hy'_eq ▸ hy'_sep)
  · exact hfinish (fun v ↦ (mem_C_iff_mem_X_or_Y v).trans or_comm) hdisjXY.symm hspY hspX
      hy12 hx12 hNY hNX (hy'_eq ▸ hy'_sep) (hx'_eq ▸ hx'_sep)

end SubclaimOneNeighbor

end Papers.arxiv_2312_09999
