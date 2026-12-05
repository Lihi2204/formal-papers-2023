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

public import Papers.arxiv_2312_09999.BipartiteBound
public import Papers.arxiv_2312_09999.PlanarFaces
public import Papers.arxiv_2312_09999.KuratowskiSwitch
public import Papers.arxiv_2312_09999.Prelim

import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.FiniteMenger

/-!
# Minimal Counterexample Structure, Claims 1–4, Good Cuts, and $T_1$/$T_2$ Constructions

Formalizes the minimal counterexample framework and Claims 1–4 from Section 3 of
Győri–Li–Salia–Tompkins–Varga–Zhu (`arXiv:2312.09999v1`), together with the definitions and
structural properties of good $2$-cuts and the constructions $T_1(x, y)$ and $T_2(x, y)$ (Figure 5).

## Main declarations

* `floor_nineteen_twelfths_eq`, `floor_three_halves_eq`, `IsMinCounterexample` (`_def`,
  `.lt_card_edgeFinset_nat`, `.ih_graph`, `.ih_graph_nat`, `.ih_induce_nat`, `.twoCutSwitch`):
  minimal counterexample predicate on a finite $(0 \bmod 4)$-cycle-free graph of order $n \ge 8$,
  universe-polymorphic induction hypothesis transfer, and invariance under two-cut switching.
* `clTwoConnected`: every minimal counterexample is $2$-vertex-connected.
* `incidentEdgeCount`, `card_edgeFinset_induce_compl_add_incidentEdgeCount`, `clSubsetU`,
  `clSubsetU_nat`, `two_le_degree`, `not_adj_of_degree_two`: every nonempty
  proper vertex subset $U \subset V(G)$ satisfies $\rho(U) > \lfloor \frac{3}{2} |U| \rfloor$,
  hence $\delta(G) \ge 2$ and no two vertices of degree $2$ are adjacent.
* `compVerts`, `IsTwoCut`, `clOddCycle`,
  `exists_adjustablePath_of_oddCycle_in_comp`, `exists_evenPath_in_comp`, `clTwoComponent`,
  `exists_unique_two_components_of_isTwoCut`: every nontrivial
  component of $G - \{x, y\}$ produces an odd cycle and an adjustable $(x, y)$-path, every
  component produces an even $(x, y)$-path, and $G - \{x, y\}$ has exactly two components.
* `IsGoodCut` (`.symm`, `isGoodCut_iff_adj_or_nontrivial`, `.exists_adjustablePath`),
  `IsT1Construction` (`.symm`, `.card_eq_one`, `.incidentEdgeCount_eq_two`,
  `.exists_paths_len_one_two`, `.isAdjustablePath`), `IsT2Construction`, and `IsT2UpToSwitch`
  (`.symm`, `.card_eq_four`, `.not_adj`, `.incidentEdgeCount_eq_seven`,
  `.exists_paths_len_three_four`, `.isAdjustablePath`).

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 3 (lines 337–407):
  minimal counterexample setup and switching remark (lines 339–345), Claim 1
  (`\label{ClTwoConnected}`, lines 347–357), Claim 2 (`\label{ClSubsetU}`, lines 359–374), Claim 3
  (`\label{ClOddCycle}`, lines 376–386), Claim 4 (`\label{ClTwoComponent}`, lines 388–394), good
  cuts and $T_1(x, y), T_2(x, y)$ (lines 396–407, Figure 5).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Floor Equivalences and Minimal Counterexample Setup -/

section MinCounterexampleSetup

private lemma floor_nat_div_eq {a b : ℕ} (hb : 0 < b) :
    ⌊(a : ℚ) / (b : ℚ)⌋ = ((a / b : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff, Int.cast_natCast]
  have hb' : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have h1q : (b : ℚ) * ((a / b : ℕ) : ℚ) ≤ (a : ℚ) := by exact_mod_cast Nat.mul_div_le a b
  have h2 : a < b * (a / b + 1) := Nat.lt_mul_div_succ a hb
  have h2q : (a : ℚ) < (b : ℚ) * (((a / b : ℕ) : ℚ) + 1) := by exact_mod_cast h2
  exact ⟨(le_div_iff₀ hb').mpr (by linarith), (div_lt_iff₀ hb').mpr (by linarith)⟩

/-- For every natural number $n \ge 1$, $\lfloor \frac{19}{12}(n - 1) \rfloor = 19 (n - 1) / 12$. -/
theorem floor_nineteen_twelfths_eq {n : ℕ} (hn : 1 ≤ n) :
    ⌊(19 : ℚ) / 12 * ((n : ℚ) - 1)⌋ = ((19 * (n - 1) / 12 : ℕ) : ℤ) := by
  have hq : (19 : ℚ) / 12 * ((n : ℚ) - 1) = ((19 * (n - 1) : ℕ) : ℚ) / (12 : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_sub hn]; push_cast; ring
  rw [hq]; exact floor_nat_div_eq (by decide)

/-- For every natural number $k$, $\lfloor \frac{3}{2} k \rfloor = 3 k / 2$. -/
theorem floor_three_halves_eq (k : ℕ) :
    ⌊(3 : ℚ) / 2 * (k : ℚ)⌋ = ((3 * k / 2 : ℕ) : ℤ) := by
  have hq : (3 : ℚ) / 2 * (k : ℚ) = ((3 * k : ℕ) : ℚ) / (2 : ℕ) := by push_cast; ring
  rw [hq]; exact floor_nat_div_eq (by decide)

/-- A finite simple graph $G$ of order $n \ge 8$ is a minimal counterexample to Theorem 1 if $G$
contains no $(0 \bmod 4)$-cycle, strictly exceeds $\lfloor \frac{19}{12}(n - 1) \rfloor$ edges,
and every nonempty $(0 \bmod 4)$-cycle-free graph of order $1 \le m < n$ satisfies the bound. -/
def IsMinCounterexample {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  8 ≤ Fintype.card V ∧
  ¬ HasCycleDivFour G ∧
  ⌊(19 : ℚ) / 12 * ((Fintype.card V : ℚ) - 1)⌋ < (G.edgeFinset.card : ℤ) ∧
  ∀ (m : ℕ), 1 ≤ m → m < Fintype.card V →
    ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj], ¬ HasCycleDivFour H →
      (H.edgeFinset.card : ℤ) ≤ ⌊(19 : ℚ) / 12 * ((m : ℚ) - 1)⌋

lemma isMinCounterexample_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsMinCounterexample G =
      (8 ≤ Fintype.card V ∧
      ¬ HasCycleDivFour G ∧
      ⌊(19 : ℚ) / 12 * ((Fintype.card V : ℚ) - 1)⌋ < (G.edgeFinset.card : ℤ) ∧
      ∀ (m : ℕ), 1 ≤ m → m < Fintype.card V →
        ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj], ¬ HasCycleDivFour H →
          (H.edgeFinset.card : ℤ) ≤ ⌊(19 : ℚ) / 12 * ((m : ℚ) - 1)⌋) := rfl

/-- Natural-number form of the strict edge lower bound on a minimal counterexample. -/
theorem IsMinCounterexample.lt_card_edgeFinset_nat {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G) :
    19 * (Fintype.card V - 1) / 12 < G.edgeFinset.card := by
  have h := hG.2.2.1; have h8 := hG.1
  rw [floor_nineteen_twelfths_eq (by omega)] at h
  exact Int.ofNat_lt.mp h

/-- Universe-polymorphic induction hypothesis transfer: every nonempty finite $(0 \bmod 4)$-cycle-
free graph of order strictly smaller than $|V|$ satisfies the rational-floor edge bound. -/
theorem IsMinCounterexample.ih_graph {V W : Type*} [Fintype V] [Fintype W] [Nonempty W]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W < Fintype.card V) (hcyc : ¬ HasCycleDivFour H) :
    (H.edgeFinset.card : ℤ) ≤ ⌊(19 : ℚ) / 12 * ((Fintype.card W : ℚ) - 1)⌋ := by
  classical
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H' : SimpleGraph (Fin (Fintype.card W)) :=
    { Adj := fun i j ↦ H.Adj (e.symm i) (e.symm j)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h.ne rfl⟩ }
  let iso : H ≃g H' := { toEquiv := e, map_rel_iff' := fun {u v} ↦ by simp [H'] }
  have hcard_eq : H.edgeFinset.card = H'.edgeFinset.card :=
    Finset.card_bij (fun x _ ↦ Sym2.map e x)
      (fun x hx ↦ Sym2.ind (fun u v hx ↦ by rw [mem_edgeFinset] at hx ⊢; simpa [H'] using hx) x hx)
      (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h)
      (fun y hy ↦ Sym2.ind (fun i j hy ↦
        ⟨s(e.symm i, e.symm j),
          mem_edgeFinset.mpr (show H.Adj (e.symm i) (e.symm j) from mem_edgeFinset.mp hy),
          by simp⟩) y hy)
  rw [hcard_eq]
  exact hG.2.2.2 (Fintype.card W) Fintype.card_pos hcard H'
    (fun h ↦ hcyc ((Iso.hasCycleDivFour_iff iso).mpr h))

/-- Natural-number form of `IsMinCounterexample.ih_graph`. -/
theorem IsMinCounterexample.ih_graph_nat {V W : Type*} [Fintype V] [Fintype W] [Nonempty W]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W < Fintype.card V) (hcyc : ¬ HasCycleDivFour H) :
    H.edgeFinset.card ≤ 19 * (Fintype.card W - 1) / 12 := by
  have h := hG.ih_graph H hcard hcyc
  rw [floor_nineteen_twelfths_eq Fintype.card_pos] at h
  exact Int.ofNat_le.mp h

/-- Natural-number induction hypothesis specialized to nonempty proper induced subgraphs. -/
theorem IsMinCounterexample.ih_induce_nat {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    (S : Set V) [DecidablePred (· ∈ S)] (hSne : S.Nonempty)
    (hSlt : Fintype.card S < Fintype.card V) :
    (G.induce S).edgeFinset.card ≤ 19 * (Fintype.card S - 1) / 12 := by
  have _ : Nonempty S := hSne.to_subtype
  exact hG.ih_graph_nat (G.induce S) hSlt (fun h ↦ hG.2.1 h.of_induce)

/-- Switching invariance (`main.tex` line 344): any two-cut switching of a minimal counterexample
along a separated vertex subset $H$ is again a minimal counterexample. -/
theorem IsMinCounterexample.twoCutSwitch {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x y : V} {H : Set V} (hxH : x ∉ H) (hyH : y ∉ H)
    (hcut : ∀ u ∈ H, ∀ v, G.Adj u v → v ∈ H ∨ v = x ∨ v = y)
    [DecidableRel (twoCutSwitch G x y H).Adj] :
    IsMinCounterexample (twoCutSwitch G x y H) :=
  ⟨hG.1, (hasCycleDivFour_twoCutSwitch_iff hxH hyH hcut).not.mpr hG.2.1,
    (card_edgeFinset_twoCutSwitch G x y H).symm ▸ hG.2.2.1, hG.2.2.2⟩

end MinCounterexampleSetup

/-! ### 2. Claim 1: 2-Vertex-Connectivity -/

section ClaimOne

private lemma card_filter_all_mem_eq_induce {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [DecidablePred (· ∈ S)]
    [DecidablePred fun e : Sym2 V ↦ ∀ v ∈ e, v ∈ S] :
    (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S).card = (G.induce S).edgeFinset.card := by
  symm
  refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_
    (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) ?_
  · intro e he; induction e using Sym2.ind with | _ a b =>
    simp only [Finset.mem_filter, mem_edgeFinset] at he ⊢
    exact ⟨he, fun v hv ↦ (Sym2.mem_iff.mp hv).elim (· ▸ a.2) (· ▸ b.2)⟩
  · intro e he; simp only [Finset.mem_filter, mem_edgeFinset] at he
    induction e using Sym2.ind with | _ a b =>
    exact ⟨s(⟨a, he.2 a (Sym2.mem_mk_left a b)⟩, ⟨b, he.2 b (Sym2.mem_mk_right a b)⟩),
      mem_edgeFinset.mpr he.1, rfl⟩

private lemma card_edgeFinset_union_of_no_cross {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S₁ S₂ : Set V}
    [DecidablePred (· ∈ S₁)] [DecidablePred (· ∈ S₂)]
    (hcover : ∀ a b, G.Adj a b → (a ∈ S₁ ∧ b ∈ S₁) ∨ (a ∈ S₂ ∧ b ∈ S₂))
    (hinter : ∀ a b, a ∈ S₁ → b ∈ S₁ → a ∈ S₂ → b ∈ S₂ → ¬ G.Adj a b) :
    G.edgeFinset.card =
      (G.induce S₁).edgeFinset.card + (G.induce S₂).edgeFinset.card := by
  classical
  let E₁ := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S₁
  let E₂ := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S₂
  have hdisj : Disjoint E₁ E₂ := Finset.disjoint_filter.mpr fun e he h1 h2 ↦
    Sym2.ind (fun a b he h1 h2 ↦ hinter a b (h1 a (Sym2.mem_mk_left a b))
      (h1 b (Sym2.mem_mk_right a b)) (h2 a (Sym2.mem_mk_left a b)) (h2 b (Sym2.mem_mk_right a b))
      (mem_edgeFinset.mp he)) e he h1 h2
  have hunion : E₁ ∪ E₂ = G.edgeFinset := by
    ext e; simp only [E₁, E₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun he ↦ ?_⟩
    induction e using Sym2.ind with | _ a b =>
    rcases hcover a b (mem_edgeFinset.mp he) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨he, fun v hv ↦ (Sym2.mem_iff.mp hv).elim (· ▸ ha) (· ▸ hb)⟩
    · exact Or.inr ⟨he, fun v hv ↦ (Sym2.mem_iff.mp hv).elim (· ▸ ha) (· ▸ hb)⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj,
    card_filter_all_mem_eq_induce G S₁, card_filter_all_mem_eq_induce G S₂]

/-- **Claim 1**: every minimal counterexample is $2$-vertex-connected. -/
theorem clTwoConnected {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinCounterexample G) : G.IsVertexConnected 2 := by
  classical
  by_contra h2
  rw [isVertexConnected_iff] at h2
  have hcardE : (2 : ℕ∞) + 1 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast (by have := hG.1; omega : 3 ≤ Fintype.card V)
  have hnot_pre : ¬ ∀ ⦃s : Set V⦄, s.encard < 2 → (G.induce sᶜ).Preconnected :=
    fun h ↦ h2 ⟨hcardE, h⟩
  push Not at hnot_pre
  obtain ⟨s, hs_lt, hs_not⟩ := hnot_pre
  have hgt := hG.lt_card_edgeFinset_nat
  rcases Set.encard_le_one_iff_eq.mp (Order.le_of_lt_add_one hs_lt) with rfl | ⟨x, rfl⟩
  · have hnotG : ¬ G.Preconnected := fun hp ↦ hs_not fun ⟨u, _⟩ ⟨v, _⟩ ↦
      (hp u v).elim fun w ↦ ⟨w.induce (∅ᶜ : Set V) fun _ _ ↦ by simp⟩
    rw [Preconnected] at hnotG; push Not at hnotG
    obtain ⟨u, v, huv⟩ := hnotG
    let S₁f : Finset V := Finset.univ.filter (G.Reachable u)
    let S₂f : Finset V := S₁fᶜ
    obtain ⟨S₁, hS₁⟩ : ∃ S : Set V, S = (S₁f : Set V) := ⟨(S₁f : Set V), rfl⟩
    obtain ⟨S₂, hS₂⟩ : ∃ S : Set V, S = (S₂f : Set V) := ⟨(S₂f : Set V), rfl⟩
    have hcover : ∀ a b, G.Adj a b → (a ∈ S₁ ∧ b ∈ S₁) ∨ (a ∈ S₂ ∧ b ∈ S₂) := fun a b hab ↦
      (em (G.Reachable u a)).elim
        (fun ha ↦ Or.inl ⟨by simp [hS₁, S₁f, ha], by simp [hS₁, S₁f, ha.trans hab.reachable]⟩)
        (fun ha ↦ Or.inr ⟨by simp [hS₂, S₂f, S₁f, ha], by
          simp only [hS₂, S₂f, S₁f, Finset.mem_coe, Finset.mem_compl, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact fun hb ↦ ha (hb.trans hab.symm.reachable)⟩)
    have hinter : ∀ a b, a ∈ S₁ → b ∈ S₁ → a ∈ S₂ → b ∈ S₂ → ¬ G.Adj a b := fun _ _ ha _ ha2 _ _ ↦
      (Finset.mem_compl.mp (by rwa [hS₂, Finset.mem_coe] at ha2))
        (by rwa [hS₁, Finset.mem_coe] at ha)
    have hpos₁ : 0 < S₁f.card := Finset.card_pos.mpr ⟨u, by simp [S₁f]⟩
    have hpos₂ : 0 < S₂f.card := Finset.card_pos.mpr ⟨v, by simp [S₂f, S₁f, huv]⟩
    have hsum : S₁f.card + S₂f.card = Fintype.card V := by
      rw [Finset.card_compl]; have := S₁f.card_le_univ; omega
    have hc1 : Fintype.card S₁ = S₁f.card := Fintype.card_of_subtype S₁f (fun _ ↦ by simp [hS₁])
    have hc2 : Fintype.card S₂ = S₂f.card := Fintype.card_of_subtype S₂f (fun _ ↦ by simp [hS₂])
    have hIH1 := hG.ih_induce_nat S₁ ⟨u, by simp [hS₁, S₁f]⟩ (by omega)
    have hIH2 := hG.ih_induce_nat S₂ ⟨v, by simp [hS₂, S₂f, S₁f, huv]⟩ (by omega)
    rw [hc1] at hIH1; rw [hc2] at hIH2
    have heqE := card_edgeFinset_union_of_no_cross hcover hinter
    omega
  · rw [Preconnected] at hs_not; push Not at hs_not
    obtain ⟨u, v, huv⟩ := hs_not
    let C : Finset V := Finset.univ.filter fun w ↦
      ∃ hw : w ∈ ({x}ᶜ : Set V), (G.induce ({x}ᶜ : Set V)).Reachable u ⟨w, hw⟩
    let S₁f : Finset V := insert x C
    let S₂f : Finset V := Cᶜ
    obtain ⟨S₁, hS₁⟩ : ∃ S : Set V, S = (S₁f : Set V) := ⟨(S₁f : Set V), rfl⟩
    obtain ⟨S₂, hS₂⟩ : ∃ S : Set V, S = (S₂f : Set V) := ⟨(S₂f : Set V), rfl⟩
    have hxC : x ∉ C := by simp [C]
    have hno_cross : ∀ a b, a ∈ C → b ∈ S₂f → b ≠ x → ¬ G.Adj a b := fun a b ha hb hbx hab ↦ by
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨ha', hra⟩ := ha
      exact (Finset.mem_compl.mp hb) (by
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hbx, hra.trans (show (G.induce ({x}ᶜ : Set V)).Adj ⟨a, ha'⟩ ⟨b, hbx⟩ from
          hab).reachable⟩)
    have hcover : ∀ a b, G.Adj a b → (a ∈ S₁ ∧ b ∈ S₁) ∨ (a ∈ S₂ ∧ b ∈ S₂) := fun a b hab ↦ by
      simp only [hS₁, hS₂, Finset.mem_coe]
      by_cases ha : a ∈ C
      · refine Or.inl ⟨Finset.mem_insert_of_mem ha, ?_⟩
        by_cases hbx : b = x
        · exact hbx ▸ Finset.mem_insert_self x C
        · by_contra hb
          exact hno_cross a b ha (Finset.mem_compl.mpr fun hc ↦ hb (Finset.mem_insert_of_mem hc))
            hbx hab
      · by_cases hb : b ∈ C
        · refine Or.inl ⟨?_, Finset.mem_insert_of_mem hb⟩
          by_cases hax : a = x
          · exact hax ▸ Finset.mem_insert_self x C
          · exact (hno_cross b a hb (Finset.mem_compl.mpr ha) hax hab.symm).elim
        · exact Or.inr ⟨Finset.mem_compl.mpr ha, Finset.mem_compl.mpr hb⟩
    have hinter : ∀ a b, a ∈ S₁ → b ∈ S₁ → a ∈ S₂ → b ∈ S₂ → ¬ G.Adj a b := fun a b ha1 hb1 ha2
        hb2 hab ↦ by
      simp only [hS₁, hS₂, Finset.mem_coe] at ha1 hb1 ha2 hb2
      rcases Finset.mem_insert.mp ha1 with rfl | haC
      · rcases Finset.mem_insert.mp hb1 with rfl | hbC
        · exact G.irrefl hab
        · exact (Finset.mem_compl.mp hb2) hbC
      · exact (Finset.mem_compl.mp ha2) haC
    have huC : u.1 ∈ C := by
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨u.2, .rfl⟩
    have hvS₂ : v.1 ∈ S₂f := Finset.mem_compl.mpr fun h ↦ by
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact huv h.2
    have hcardS₁ : S₁f.card = C.card + 1 := Finset.card_insert_of_notMem hxC
    have hposC : 0 < C.card := Finset.card_pos.mpr ⟨u.1, huC⟩
    have hcardS₂_ge : 2 ≤ S₂f.card := Finset.one_lt_card.mpr
      ⟨v.1, hvS₂, x, Finset.mem_compl.mpr hxC, v.2⟩
    have hsum : S₁f.card + S₂f.card = Fintype.card V + 1 := by
      rw [hcardS₁, Finset.card_compl]; have := C.card_le_univ; omega
    have hc1 : Fintype.card S₁ = S₁f.card := Fintype.card_of_subtype S₁f (fun _ ↦ by simp [hS₁])
    have hc2 : Fintype.card S₂ = S₂f.card := Fintype.card_of_subtype S₂f (fun _ ↦ by simp [hS₂])
    have hIH1 := hG.ih_induce_nat S₁ ⟨x, by simp [hS₁, S₁f]⟩ (by omega)
    have hIH2 := hG.ih_induce_nat S₂ ⟨x, by simp [hS₂, S₂f, hxC]⟩ (by omega)
    rw [hc1] at hIH1; rw [hc2] at hIH2
    have heqE := card_edgeFinset_union_of_no_cross hcover hinter
    omega

end ClaimOne

/-! ### 3. Incident Edge Count and Claim 2 -/

section ClaimTwo

/-- The number $\rho(U)$ of edges of $G$ incident to at least one vertex in $U$. -/
def incidentEdgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  (G.edgeFinset.filter (fun e ↦ ∃ u ∈ U, u ∈ e)).card

lemma incidentEdgeCount_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    incidentEdgeCount G U = (G.edgeFinset.filter (fun e ↦ ∃ u ∈ U, u ∈ e)).card := rfl

/-- Partition of $E(G)$ into edges inside $V \setminus U$ and edges incident to $U$:
$e(G - U) + \rho(U) = e(G)$. -/
theorem card_edgeFinset_induce_compl_add_incidentEdgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    (G.induce (Uᶜ : Set V)).edgeFinset.card + incidentEdgeCount G U = G.edgeFinset.card := by
  classical
  let E_out := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ (Uᶜ : Set V)
  let E_in := G.edgeFinset.filter fun e ↦ ∃ u ∈ U, u ∈ e
  have hdisj : Disjoint E_out E_in := Finset.disjoint_filter.mpr fun _ _ hout ⟨u, huU, hue⟩ ↦
    hout u hue huU
  have hunion : E_out ∪ E_in = G.edgeFinset := by
    ext e; simp only [E_out, E_in, Finset.mem_union, Finset.mem_filter, Set.mem_compl_iff,
      Finset.mem_coe]
    refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun he ↦ ?_⟩
    by_cases h : ∃ u ∈ U, u ∈ e
    · exact Or.inr ⟨he, h⟩
    · exact Or.inl ⟨he, fun v hv hvU ↦ h ⟨v, hvU, hv⟩⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, incidentEdgeCount_def,
    card_filter_all_mem_eq_induce G (Uᶜ : Set V)]

/-- For a singleton $\{v\}$, the incident edge count equals the degree of $v$. -/
theorem incidentEdgeCount_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    incidentEdgeCount G {v} = G.degree v := by
  rw [incidentEdgeCount_def, ← card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij (fun u _ ↦ s(v, u)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, mem_edgeFinset, Finset.mem_singleton]
    exact ⟨(mem_neighborFinset G v u).mp hu, v, rfl, Sym2.mem_mk_left v u⟩
  · intro _ _ _ _ h; rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro e he
    simp only [Finset.mem_filter, mem_edgeFinset, Finset.mem_singleton] at he
    induction e using Sym2.ind with | _ a b =>
    rcases he with ⟨hab, u, rfl, hve⟩
    rcases Sym2.mem_iff.mp hve with h1 | h2
    · subst h1; exact ⟨b, (mem_neighborFinset G u b).mpr hab, rfl⟩
    · subst h2; exact ⟨a, (mem_neighborFinset G u a).mpr hab.symm, Sym2.eq_swap⟩

/-- For an adjacent pair $uv \in E(G)$, $\rho(\{u, v\}) + 1 = d(u) + d(v)$. -/
theorem incidentEdgeCount_pair_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    incidentEdgeCount G {u, v} + 1 = G.degree u + G.degree v := by
  let Eu := G.edgeFinset.filter (fun e ↦ ∃ w ∈ ({u} : Finset V), w ∈ e)
  let Ev := G.edgeFinset.filter (fun e ↦ ∃ w ∈ ({v} : Finset V), w ∈ e)
  have hunion : G.edgeFinset.filter (fun e ↦ ∃ w ∈ ({u, v} : Finset V), w ∈ e) = Eu ∪ Ev := by
    ext e; simp only [Eu, Ev, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨he, w, rfl | rfl, hw⟩
      · exact Or.inl ⟨he, w, rfl, hw⟩
      · exact Or.inr ⟨he, w, rfl, hw⟩
    · rintro (⟨he, w, rfl, hw⟩ | ⟨he, w, rfl, hw⟩)
      · exact ⟨he, w, Or.inl rfl, hw⟩
      · exact ⟨he, w, Or.inr rfl, hw⟩
  have hinter : Eu ∩ Ev = {s(u, v)} := by
    ext e; simp only [Eu, Ev, Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
    refine ⟨by rintro ⟨⟨_, w₁, rfl, hw₁⟩, ⟨_, w₂, rfl, hw₂⟩⟩
               induction e using Sym2.ind with | _ a b =>
               rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;>
                 rcases Sym2.mem_iff.mp hw₂ with h | h <;>
                 first | exact (huv.ne h.symm).elim
                       | (subst h; rfl) | (subst h; exact Sym2.eq_swap),
      by rintro rfl; exact ⟨⟨mem_edgeFinset.mpr huv, u, rfl, Sym2.mem_mk_left u v⟩,
        ⟨mem_edgeFinset.mpr huv, v, rfl, Sym2.mem_mk_right u v⟩⟩⟩
  have hcard := Finset.card_union_add_card_inter Eu Ev
  rw [← hunion, hinter, Finset.card_singleton] at hcard
  simpa only [incidentEdgeCount_def, Eu, Ev, ← incidentEdgeCount_singleton] using hcard

/-- If every neighbor of a vertex in $U$ lies in $S \supseteq U$, then $\rho(U) \le e(G[S])$. -/
theorem incidentEdgeCount_le_card_edgeFinset_induce {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {S : Set V} [DecidablePred (· ∈ S)]
    (hUS : (U : Set V) ⊆ S) (hsep : ∀ u ∈ U, ∀ v, G.Adj u v → v ∈ S) :
    incidentEdgeCount G U ≤ (G.induce S).edgeFinset.card := by
  classical
  rw [incidentEdgeCount_def, ← card_filter_all_mem_eq_induce G S]
  refine Finset.card_le_card fun e he ↦ ?_
  simp only [Finset.mem_filter, mem_edgeFinset] at he ⊢
  induction e using Sym2.ind with | _ a b =>
  refine ⟨he.1, fun w hw ↦ ?_⟩
  obtain ⟨u, huU, hue⟩ := he.2
  rcases Sym2.mem_iff.mp hue with h1 | h1 <;> rcases Sym2.mem_iff.mp hw with h2 | h2
  · exact h2 ▸ h1 ▸ hUS huU
  · exact h2 ▸ hsep u huU b (h1 ▸ he.1)
  · exact h2 ▸ hsep u huU a (h1 ▸ he.1.symm)
  · exact h2 ▸ h1 ▸ hUS huU

/-- **Claim 2 (`\label{ClSubsetU}`, natural-number form)**: in a minimal counterexample $G$, every
nonempty proper subset $U \subset V(G)$ satisfies $3 |U| / 2 < \rho(U)$. -/
theorem clSubsetU_nat {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {U : Finset V} (hUne : U.Nonempty) (hUprop : U ⊂ Finset.univ) :
    3 * U.card / 2 < incidentEdgeCount G U := by
  have hUpos : 0 < U.card := hUne.card_pos
  have hUlt : U.card < Fintype.card V := by
    simpa [Finset.card_univ] using Finset.card_lt_card hUprop
  have hUc_card : Fintype.card (Uᶜ : Set V) = Fintype.card V - U.card := by
    have h1 := Fintype.card_subtype_compl (· ∈ U)
    change Fintype.card (Uᶜ : Set V) = Fintype.card V - Fintype.card {x : V // x ∈ U} at h1
    rwa [Fintype.card_coe] at h1
  have hUc_ne : (Uᶜ : Set V).Nonempty := by
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Uᶜ : Set V) by omega)
    exact ⟨x.1, x.2⟩
  have hIH := hG.ih_induce_nat (Uᶜ : Set V) hUc_ne (by omega)
  have hpart := card_edgeFinset_induce_compl_add_incidentEdgeCount G U
  have hgt := hG.lt_card_edgeFinset_nat
  rw [hUc_card] at hIH; omega

/-- **Claim 2**: in a minimal counterexample $G$, every nonempty proper
subset $U \subset V(G)$ satisfies $\lfloor \frac{3}{2} |U| \rfloor < \rho(U)$. -/
theorem clSubsetU {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {U : Finset V} (hUne : U.Nonempty) (hUprop : U ⊂ Finset.univ) :
    ⌊(3 : ℚ) / 2 * (U.card : ℚ)⌋ < (incidentEdgeCount G U : ℤ) := by
  rw [floor_three_halves_eq U.card, Int.ofNat_lt]
  exact clSubsetU_nat hG hUne hUprop

/-- Every vertex of a minimal counterexample has degree at least $2$. -/
theorem two_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinCounterexample G) (v : V) : 2 ≤ G.degree v := by
  classical
  have hprop : ({v} : Finset V) ⊂ Finset.univ :=
    (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr <|
      Finset.exists_mem_notMem_of_card_lt_card
        (by simp only [Finset.card_singleton, Finset.card_univ]; have := hG.1; omega)
  have h := clSubsetU_nat hG (Finset.singleton_nonempty v) hprop
  rw [Finset.card_singleton, incidentEdgeCount_singleton] at h
  omega

/-- No two vertices of degree $2$ are adjacent in a minimal counterexample (`main.tex` line 374). -/
theorem not_adj_of_degree_two {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinCounterexample G) {u v : V} (hu : G.degree u = 2) (hv : G.degree v = 2) :
    ¬ G.Adj u v := by
  classical
  intro hadj
  have hcard2 : ({u, v} : Finset V).card = 2 := Finset.card_pair hadj.ne
  have hprop : ({u, v} : Finset V) ⊂ Finset.univ :=
    (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr <|
      Finset.exists_mem_notMem_of_card_lt_card
        (by rw [hcard2, Finset.card_univ]; have := hG.1; omega)
  have h := clSubsetU_nat hG (Finset.insert_nonempty u {v}) hprop
  have hpair := incidentEdgeCount_pair_of_adj hadj
  rw [hcard2] at h; omega

end ClaimTwo

/-! ### 4. Two-Cuts, Components, Claim 3, and Claim 4 -/

section TwoCutsAndClaimsThreeFour

/-- The vertex subset of $V$ corresponding to a connected component $c$ of $G - S = G[S^c]$. -/
def compVerts {V : Type*} (G : SimpleGraph V) (S : Set V)
    (c : (G.induce Sᶜ).ConnectedComponent) : Set V :=
  {v : V | ∃ h : v ∉ S, (G.induce Sᶜ).connectedComponentMk ⟨v, h⟩ = c}

lemma compVerts_def {V : Type*} (G : SimpleGraph V) (S : Set V)
    (c : (G.induce Sᶜ).ConnectedComponent) :
    compVerts G S c = {v : V | ∃ h : v ∉ S, (G.induce Sᶜ).connectedComponentMk ⟨v, h⟩ = c} := rfl

@[simp, grind =]
lemma mem_compVerts_iff {V : Type*} {G : SimpleGraph V} {S : Set V}
    {c : (G.induce Sᶜ).ConnectedComponent} {v : V} :
    v ∈ compVerts G S c ↔ ∃ h : v ∉ S, (G.induce Sᶜ).connectedComponentMk ⟨v, h⟩ = c := Iff.rfl

/-- Vertices of a component of $G - S$ do not belong to $S$. -/
lemma notMem_of_mem_compVerts {V : Type*} {G : SimpleGraph V} {S : Set V}
    {c : (G.induce Sᶜ).ConnectedComponent} {v : V} (hv : v ∈ compVerts G S c) : v ∉ S := hv.1

/-- Every component of $G - S$ is disjoint from $S$. -/
lemma compVerts_disjoint_cut {V : Type*} (G : SimpleGraph V) (S : Set V)
    (c : (G.induce Sᶜ).ConnectedComponent) : Disjoint (compVerts G S c) S :=
  Set.disjoint_left.mpr fun _ hv ↦ hv.1

/-- Every component of $G - S$ is nonempty. -/
lemma compVerts_nonempty {V : Type*} (G : SimpleGraph V) (S : Set V)
    (c : (G.induce Sᶜ).ConnectedComponent) : (compVerts G S c).Nonempty := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := c.exists_rep; exact ⟨v, hv, rfl⟩

/-- Distinct components of $G - S$ have disjoint vertex sets. -/
lemma disjoint_compVerts_of_ne {V : Type*} {G : SimpleGraph V} {S : Set V}
    {c₁ c₂ : (G.induce Sᶜ).ConnectedComponent} (hne : c₁ ≠ c₂) :
    Disjoint (compVerts G S c₁) (compVerts G S c₂) :=
  Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2)

/-- The union of all component vertex sets of $G - S$ equals $S^c$. -/
lemma iUnion_compVerts {V : Type*} (G : SimpleGraph V) (S : Set V) :
    (⋃ c : (G.induce Sᶜ).ConnectedComponent, compVerts G S c) = Sᶜ := by
  ext v; simp only [Set.mem_iUnion, mem_compVerts_iff, Set.mem_compl_iff]
  exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨(G.induce Sᶜ).connectedComponentMk ⟨v, hv⟩, hv, rfl⟩⟩

/-- Every neighbor of a vertex in a component $c$ of $G - S$ lies either in $c$ or in $S$. -/
lemma mem_compVerts_or_mem_of_adj {V : Type*} {G : SimpleGraph V} {S : Set V}
    {c : (G.induce Sᶜ).ConnectedComponent} {u v : V}
    (hu : u ∈ compVerts G S c) (hadj : G.Adj u v) : v ∈ compVerts G S c ∨ v ∈ S :=
  (em (v ∈ S)).elim Or.inr fun hv ↦ Or.inl ⟨hv,
    (ConnectedComponent.eq.mpr
      (show (G.induce Sᶜ).Adj ⟨u, hu.1⟩ ⟨v, hv⟩ from hadj).symm.reachable).trans hu.2⟩

/-- The induced subgraph of $G$ on a component vertex set `compVerts G S c` is connected. -/
lemma connected_induce_compVerts {V : Type*} (G : SimpleGraph V) (S : Set V)
    (c : (G.induce Sᶜ).ConnectedComponent) : (G.induce (compVerts G S c)).Connected := by
  classical
  have _ : Nonempty (compVerts G S c) := (compVerts_nonempty G S c).to_subtype
  refine Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_
  obtain ⟨w⟩ := ConnectedComponent.exact (hu.2.trans hv.2.symm)
  refine ⟨(w.map (Embedding.induce Sᶜ).toHom).induce (compVerts G S c) fun z hz ↦ ?_⟩
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨⟨z', hz'S⟩, hz'w, rfl⟩ := hz
  exact ⟨hz'S, (ConnectedComponent.eq.mpr ⟨(w.takeUntil ⟨z', hz'S⟩ hz'w).reverse⟩).trans hu.2⟩

private def inducePairComplIso {V : Type*} (G : SimpleGraph V) (x y : V) :
    G.induce ({x, y}ᶜ : Set V) ≃g G.induce ({y, x}ᶜ : Set V) where
  toFun v := ⟨v.1, by rw [Set.pair_comm]; exact v.2⟩
  invFun v := ⟨v.1, by rw [Set.pair_comm]; exact v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma mem_compVerts_pair_comm {V : Type*} {G : SimpleGraph V} {x y v : V}
    {c : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent}
    (hv : v ∈ compVerts G {y, x} (c.map (inducePairComplIso G x y).toHom)) :
    v ∈ compVerts G {x, y} c := by
  refine ⟨by rw [Set.pair_comm]; exact hv.1, ?_⟩
  obtain ⟨⟨u, hu⟩, rfl⟩ := c.exists_rep
  exact ConnectedComponent.sound
    ((ConnectedComponent.exact hv.2).map (inducePairComplIso G x y).symm.toHom)

private lemma exists_walk_to_cut_in_compVerts {V : Type*} {G : SimpleGraph V} {S : Set V}
    {c : (G.induce Sᶜ).ConnectedComponent} {u v : V}
    (hu : u ∈ compVerts G S c) (hv : v ∈ S) (p : G.Walk u v) :
    ∃ (t : V) (q : G.Walk u t), t ∈ S ∧
      (∀ z ∈ q.support, z ∈ p.support) ∧
      (∀ z ∈ q.support, z ∈ compVerts G S c ∨ z = t) := by
  induction p with
  | nil => exact (hu.1 hv).elim
  | @cons a b d hab p' ih =>
    by_cases hbS : b ∈ S
    · refine ⟨b, Walk.cons hab Walk.nil, hbS, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact Walk.start_mem_support _
        · rw [Walk.support_nil, List.mem_singleton] at hz'; subst hz'
          exact List.mem_cons_of_mem a (Walk.start_mem_support p')
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact Or.inl hu
        · rw [Walk.support_nil, List.mem_singleton] at hz'; exact Or.inr hz'
    · obtain ⟨t, q', htS, hq'sub, hq'mem⟩ :=
        ih ((mem_compVerts_or_mem_of_adj hu hab).resolve_right hbS) hv
      refine ⟨t, Walk.cons hab q', htS, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · rcases List.mem_cons.mp hz with rfl | h
        · exact Walk.start_mem_support _
        · exact List.mem_cons_of_mem a (hq'sub z h)
      · rcases List.mem_cons.mp hz with rfl | h
        · exact Or.inl hu
        · exact hq'mem z h

/-- In a $2$-connected graph, $x$ has a neighbor in every component of
$G - \{x, y\}$ ($x \ne y$). -/
lemma exists_adj_mem_compVerts_left {V : Type*} {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y)
    (c : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) :
    ∃ u ∈ compVerts G {x, y} c, G.Adj x u := by
  obtain ⟨u₀, hu₀⟩ := compVerts_nonempty G {x, y} c
  have hu₀y : u₀ ∈ ({y}ᶜ : Set V) :=
    Set.mem_compl_singleton_iff.mpr fun h ↦ hu₀.1 (Set.mem_insert_of_mem x h)
  have hxy' : x ∈ ({y}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr hxy
  have hpre : (G.induce ({y}ᶜ : Set V)).Preconnected := (isVertexConnected_iff.mp h2).2 (by simp)
  obtain ⟨p_sub⟩ := hpre ⟨u₀, hu₀y⟩ ⟨x, hxy'⟩
  let p : G.Walk u₀ x := p_sub.map (⟨Subtype.val, fun h ↦ h⟩ : G.induce ({y}ᶜ : Set V) →g G)
  have hp_ny : ∀ z ∈ p.support, z ≠ y := fun z hz ↦ by
    dsimp only [p] at hz; rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨⟨_, hz'⟩, _, rfl⟩ := hz; exact Set.mem_compl_singleton_iff.mp hz'
  obtain ⟨t, q, htS, hqsub, hqmem⟩ :=
    exists_walk_to_cut_in_compVerts hu₀ (Set.mem_insert x {y}) p
  have htx : t = x := htS.resolve_right fun hty ↦ hp_ny t (hqsub t (Walk.end_mem_support q)) hty
  have hqlen : 1 ≤ q.length := by
    cases q with | nil => exact (hu₀.1 htS).elim | cons _ _ => simp
  have hadj := q.adj_getVert_succ (i := q.length - 1) (by omega)
  rw [Nat.sub_add_cancel hqlen, Walk.getVert_length] at hadj
  exact ⟨q.getVert (q.length - 1),
    (hqmem _ (Walk.getVert_mem_support q _)).resolve_right hadj.ne, htx ▸ hadj.symm⟩

/-- In a $2$-connected graph, $y$ has a neighbor in every component of $G - \{x, y\}$
($x \ne y$). -/
lemma exists_adj_mem_compVerts_right {V : Type*} {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y)
    (c : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) :
    ∃ v ∈ compVerts G {x, y} c, G.Adj y v := by
  obtain ⟨v, hv, hadj⟩ :=
    exists_adj_mem_compVerts_left h2 hxy.symm (c.map (inducePairComplIso G x y).toHom)
  exact ⟨v, mem_compVerts_pair_comm hv, hadj⟩

/-- A pair of distinct vertices $\{x, y\}$ is a *$2$-cut* of $G$ if $G - \{x, y\}$ is not
connected. -/
def IsTwoCut {V : Type*} (G : SimpleGraph V) (x y : V) : Prop :=
  x ≠ y ∧ ¬ (G.induce ({x, y}ᶜ : Set V)).Connected

lemma isTwoCut_def {V : Type*} (G : SimpleGraph V) (x y : V) :
    IsTwoCut G x y = (x ≠ y ∧ ¬ (G.induce ({x, y}ᶜ : Set V)).Connected) := rfl

@[simp, grind =]
lemma isTwoCut_iff {V : Type*} (G : SimpleGraph V) (x y : V) :
    IsTwoCut G x y ↔ x ≠ y ∧ ¬ (G.induce ({x, y}ᶜ : Set V)).Connected := Iff.rfl

private lemma isTwoCut_symm_aux {V : Type*} {G : SimpleGraph V} {x y : V}
    (h : IsTwoCut G x y) : IsTwoCut G y x := by
  refine ⟨h.1.symm, fun hc ↦ h.2 ?_⟩
  let e := inducePairComplIso G y x
  have _ : Nonempty ({x, y}ᶜ : Set V) := ⟨e hc.nonempty.some⟩
  exact Connected.mk fun u v ↦
    ((hc.preconnected (e.symm u) (e.symm v)).map e.toHom).elim fun w ↦
      ⟨w.copy (e.apply_symm_apply u) (e.apply_symm_apply v)⟩

/-- Symmetry of `IsTwoCut` in its two vertices. -/
theorem IsTwoCut.symm {V : Type*} {G : SimpleGraph V} {x y : V} :
    IsTwoCut G x y ↔ IsTwoCut G y x := ⟨isTwoCut_symm_aux, isTwoCut_symm_aux⟩

/-- **Claim 3**: if $\{x, y\}$ is a $2$-cut of a minimal counterexample $G$
and $c$ is a nontrivial component of $G - \{x, y\}$, then $G[V(c) \cup \{x, y\}]$ contains an odd
cycle. -/
theorem clOddCycle {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinCounterexample G) {x y : V} (hcut : IsTwoCut G x y)
    (c : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent)
    (hnontriv : 2 ≤ (compVerts G {x, y} c).ncard) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ Odd w.length ∧
      ∀ u ∈ w.support, u ∈ compVerts G {x, y} c ∨ u = x ∨ u = y := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : Finset V, (U : Set V) = compVerts G {x, y} c :=
    ⟨(compVerts G {x, y} c).toFinset, Set.coe_toFinset _⟩
  let Sfin : Finset V := insert x (insert y U)
  obtain ⟨S, hS⟩ : ∃ S : Set V, S = (Sfin : Set V) := ⟨(Sfin : Set V), rfl⟩
  have hUcard : U.card = (compVerts G {x, y} c).ncard := by
    rw [← hU, Set.ncard_coe_finset]
  have hxU : x ∉ U := fun h ↦ (hU ▸ h : x ∈ compVerts G {x, y} c).1 (Or.inl rfl)
  have hyU : y ∉ U := fun h ↦ (hU ▸ h : y ∈ compVerts G {x, y} c).1 (Or.inr rfl)
  have hScard : Fintype.card S = U.card + 2 := by
    have h1 : Fintype.card S = Sfin.card :=
      Fintype.card_of_subtype Sfin (fun z ↦ by simp [hS])
    rw [h1, Finset.card_insert_of_notMem (by simp [hcut.1, hxU]), Finset.card_insert_of_notMem hyU]
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  have hUprop : U ⊂ Finset.univ :=
    (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr ⟨x, Finset.mem_univ x, hxU⟩
  have hrho_gt : 3 * U.card / 2 < incidentEdgeCount G U := clSubsetU_nat hG hUne hUprop
  have hrho_le : incidentEdgeCount G U ≤ (G.induce S).edgeFinset.card :=
    incidentEdgeCount_le_card_edgeFinset_induce (fun z hz ↦ by simp [hS, Sfin, hz])
      fun u hu v huv ↦ by
        have hu' : u ∈ compVerts G {x, y} c := hU ▸ hu
        rcases mem_compVerts_or_mem_of_adj hu' huv with hv | rfl | rfl
        · have hvU : v ∈ U := by rwa [← Finset.mem_coe, hU]
          simp [hS, Sfin, hvU]
        · simp [hS, Sfin]
        · simp [hS, Sfin]
  by_contra hno_odd
  have hno_odd_ind : ¬ ∃ (v : S) (w : (G.induce S).Walk v v), w.IsCycle ∧ Odd w.length := by
    rintro ⟨v, w, hw, hodd⟩
    let ιS : G.induce S →g G := ⟨Subtype.val, fun h ↦ h⟩
    refine hno_odd ⟨v.1, w.map ιS, hw.map Subtype.val_injective,
      by simpa [Walk.length_map] using hodd, fun u hu ↦ ?_⟩
    rw [Walk.support_map, List.mem_map] at hu
    obtain ⟨⟨z, hz⟩, _, rfl⟩ := hu
    rw [hS] at hz
    simp only [Sfin, Finset.mem_coe, Finset.mem_insert] at hz
    rcases hz with rfl | rfl | h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (hU ▸ h)
  have hle_bip := leBipartite_nat (by omega : 4 ≤ Fintype.card S)
    (colorable_two_iff_not_exists_odd_isCycle.mpr hno_odd_ind) (fun h ↦ hG.2.1 h.of_induce)
  rw [hScard] at hle_bip; omega

private lemma walk_exists_first_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {S : Set V} (h : ∃ z ∈ p.support, z ∈ S) :
    ∃ (x : V) (hx : x ∈ p.support), x ∈ S ∧
      ∀ y ∈ (p.takeUntil x hx).support, y ∈ S → y = x := by
  induction p with
  | @nil a =>
    obtain ⟨z, hz, hzS⟩ := h; rw [Walk.support_nil, List.mem_singleton] at hz; subst hz
    exact ⟨z, Walk.start_mem_support _, hzS, fun y hy _ ↦ by simpa using hy⟩
  | @cons a b c hab q ih =>
    by_cases haS : a ∈ S
    · exact ⟨a, Walk.start_mem_support _, haS,
        fun y hy _ ↦ by simpa [Walk.takeUntil_first] using hy⟩
    · have hq : ∃ z ∈ q.support, z ∈ S := by
        obtain ⟨z, hz, hzS⟩ := h
        exact (List.mem_cons.mp hz).elim
          (fun hza ↦ (haS (hza ▸ hzS)).elim) (fun hzq ↦ ⟨z, hzq, hzS⟩)
      obtain ⟨x, hxq, hxS, hfirst⟩ := ih hq
      have hne : a ≠ x := fun hax ↦ haS (hax ▸ hxS)
      refine ⟨x, List.mem_cons_of_mem a hxq, hxS, fun y hy hyS ↦ ?_⟩
      rw [Walk.takeUntil_cons hxq hne] at hy
      exact (List.mem_cons.mp hy).elim
        (fun hya ↦ (haS (hya ▸ hyS)).elim) (fun hyq ↦ hfirst y hyq hyS)

private lemma mem_support_of_mem_support_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : V} (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ S) {z : S}
    (hz : z ∈ (p.induce S hp).support) : z.1 ∈ p.support := by
  induction p with
  | nil =>
    simp only [Walk.induce, Walk.support_nil, List.mem_singleton] at hz ⊢
    exact congrArg Subtype.val hz
  | cons _ p' ih =>
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact Walk.start_mem_support _
    · exact List.mem_cons_of_mem _ (ih _ hz')

/-- If $G$ is $2$-connected, $\{x, y\}$ is a $2$-cut, and $G[V(c) \cup \{x, y\}]$ contains an odd
cycle for a component $c$ of $G - \{x, y\}$, then $G[V(c) \cup \{x, y\}]$ contains an adjustable
$(x, y)$-path (`main.tex` line 386). -/
theorem exists_adjustablePath_of_oddCycle_in_comp {V : Type*} [Finite V]
    {G : SimpleGraph V} (h2 : G.IsVertexConnected 2)
    {x y : V} (hcut : IsTwoCut G x y)
    (c : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent)
    (hodd : ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ Odd w.length ∧
      ∀ u ∈ w.support, u ∈ compVerts G {x, y} c ∨ u = x ∨ u = y) :
    IsAdjustablePath G x y (compVerts G {x, y} c ∪ {x, y}) := by
  classical
  obtain ⟨v₀, cyc, hcyc, hcyc_odd, hcyc_supp⟩ := hodd
  let U : Set V := compVerts G {x, y} c
  let S : Set V := U ∪ {x, y}
  let H : SimpleGraph S := G.induce S
  let xS : S := ⟨x, Or.inr (Set.mem_insert x {y})⟩
  let yS : S := ⟨y, Or.inr (Set.mem_insert_of_mem x rfl)⟩
  let A : Set S := {xS, yS}
  let B : Set S := {z : S | z.1 ∈ cyc.support}
  have hcyc_in_S : ∀ z ∈ cyc.support, z ∈ S := fun z hz ↦
    (hcyc_supp z hz).elim Or.inl fun h ↦ Or.inr (h.elim (· ▸ Or.inl rfl) (· ▸ Or.inr rfl))
  have hcyc_tail_card : 3 ≤ cyc.support.tail.toFinset.card := by
    rw [List.toFinset_card_of_nodup hcyc.support_nodup]
    have hlen : cyc.support.tail.length = cyc.length := by
      have := cyc.length_support; cases cyc <;> simp_all
    rw [hlen]; exact hcyc.three_le_length
  have hex_in_U : ∃ z₀ ∈ cyc.support, z₀ ∈ U := by
    obtain ⟨z₀, hz₀, hz₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt Finset.card_le_two (by omega : 2 < cyc.support.tail.toFinset.card))
    have hz₀_supp : z₀ ∈ cyc.support := List.mem_of_mem_tail (List.mem_toFinset.mp hz₀)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz₀_not
    rcases hcyc_supp z₀ hz₀_supp with h | h | h
    · exact ⟨z₀, hz₀_supp, h⟩
    · exact (hz₀_not.1 h).elim
    · exact (hz₀_not.2 h).elim
  let embU : G.induce U →g H := ⟨fun z ↦ ⟨z.1, Or.inl z.2⟩, fun h ↦ h⟩
  have hwalk_from : ∀ (a : S) (b : V), a.1 ≠ b → b ∈ ({x, y} : Set V) → (∃ u ∈ U, G.Adj a.1 u) →
      ∃ p : H.Walk a ⟨hex_in_U.choose, Or.inl hex_in_U.choose_spec.2⟩,
        ∀ z ∈ p.support, z.1 ≠ b := by
    intro a b hab hbS ⟨u, huU, hau⟩
    obtain ⟨q⟩ := (connected_induce_compVerts G {x, y} c).preconnected ⟨u, huU⟩
      ⟨hex_in_U.choose, hex_in_U.choose_spec.2⟩
    refine ⟨Walk.cons (show H.Adj a ⟨u, Or.inl huU⟩ from hau) (q.map embU), fun z hz hzb ↦ ?_⟩
    rcases List.mem_cons.mp hz with rfl | hzq
    · exact hab hzb
    · rw [Walk.support_map, List.mem_map] at hzq
      obtain ⟨⟨z', hz'U⟩, _, rfl⟩ := hzq
      change z' = b at hzb
      exact hz'U.1 (hzb ▸ hbS)
  have hwalk_x :=
    hwalk_from xS y hcut.1 (Set.mem_insert_of_mem x rfl) (exists_adj_mem_compVerts_left h2 hcut.1 c)
  have hwalk_y :=
    hwalk_from yS x hcut.1.symm (Set.mem_insert x {y}) (exists_adj_mem_compVerts_right h2 hcut.1 c)
  have hsep : ∀ T : Set S, H.IsABSeparator A B T → 2 ≤ T.ncard := by
    intro T hT; by_contra hlt
    have hle1 : T.ncard ≤ 1 := by omega
    rcases (Set.ncard_le_one_iff_eq (hs := Set.toFinite T)).mp hle1 with rfl | ⟨w, rfl⟩
    · obtain ⟨p, _⟩ := hwalk_x
      exact (hT (Or.inl rfl) hex_in_U.choose_spec.1 p).choose_spec.2
    · by_cases hwx : w = xS
      · subst hwx; obtain ⟨p, hp⟩ := hwalk_y
        obtain ⟨z, hz, hzw⟩ := hT (Or.inr rfl) hex_in_U.choose_spec.1 p
        exact hp z hz (congrArg Subtype.val (Set.mem_singleton_iff.mp hzw))
      · by_cases hwy : w = yS
        · subst hwy; obtain ⟨p, hp⟩ := hwalk_x
          obtain ⟨z, hz, hzw⟩ := hT (Or.inl rfl) hex_in_U.choose_spec.1 p
          exact hp z hz (congrArg Subtype.val (Set.mem_singleton_iff.mp hzw))
        · by_cases hxB : x ∈ cyc.support
          · obtain ⟨z, hz, hzw⟩ := hT (Or.inl rfl) hxB Walk.nil
            exact hwx ((by simpa using hz : z = xS) ▸ (Set.mem_singleton_iff.mp hzw).symm)
          · by_cases hyB : y ∈ cyc.support
            · obtain ⟨z, hz, hzw⟩ := hT (Or.inr rfl) hyB Walk.nil
              exact hwy ((by simpa using hz : z = yS) ▸ (Set.mem_singleton_iff.mp hzw).symm)
            · obtain ⟨z₀, hz₀, hz₀w⟩ := Finset.exists_mem_notMem_of_card_lt_card
                (by simp only [Finset.card_singleton]; omega :
                  ({w.1} : Finset V).card < cyc.support.tail.toFinset.card)
              have hz₀_supp : z₀ ∈ cyc.support := List.mem_of_mem_tail (List.mem_toFinset.mp hz₀)
              have hz₀_ne_w : z₀ ∈ ({w.1}ᶜ : Set V) :=
                Set.mem_compl_singleton_iff.mpr (Finset.notMem_singleton.mp hz₀w)
              have hx_ne_w : x ∈ ({w.1}ᶜ : Set V) :=
                Set.mem_compl_singleton_iff.mpr (fun h ↦ hwx (Subtype.ext h.symm))
              have hz₀U : z₀ ∈ U := by
                rcases hcyc_supp z₀ hz₀_supp with h | rfl | rfl
                · exact h
                · exact (hxB hz₀_supp).elim
                · exact (hyB hz₀_supp).elim
              have hpre : (G.induce ({w.1}ᶜ : Set V)).Preconnected :=
                (isVertexConnected_iff.mp h2).2 (by simp)
              obtain ⟨p_sub⟩ := hpre ⟨z₀, hz₀_ne_w⟩ ⟨x, hx_ne_w⟩
              let p : G.Walk z₀ x :=
                p_sub.map (⟨Subtype.val, fun h ↦ h⟩ : G.induce ({w.1}ᶜ : Set V) →g G)
              have hp_nw : ∀ z ∈ p.support, z ≠ w.1 := fun z hz ↦ by
                dsimp only [p] at hz; rw [Walk.support_map, List.mem_map] at hz
                obtain ⟨⟨_, hz'⟩, _, rfl⟩ := hz; exact Set.mem_compl_singleton_iff.mp hz'
              obtain ⟨t, q, htS, hqsub, hqmem⟩ :=
                exists_walk_to_cut_in_compVerts hz₀U (Set.mem_insert x {y}) p
              have htA : (⟨t, Or.inr htS⟩ : S) ∈ A := htS.elim (fun h ↦ Or.inl (Subtype.ext h))
                (fun h ↦ Or.inr (Subtype.ext h))
              let qH : H.Walk ⟨t, Or.inr htS⟩ ⟨z₀, Or.inl hz₀U⟩ :=
                q.reverse.induce S fun z hz ↦
                  (hqmem z (by simpa using hz)).elim Or.inl (fun h ↦ Or.inr (h ▸ htS))
              obtain ⟨z, hz, hzw⟩ := hT htA hz₀_supp qH
              have hz_q : z.1 ∈ q.support := by
                simpa using mem_support_of_mem_support_induce q.reverse _ hz
              exact hp_nw z.1 (hqsub z.1 hz_q) (congrArg Subtype.val (Set.mem_singleton_iff.mp hzw))
  obtain ⟨a, b, p, ha, hb, hp, hdisj⟩ := exists_disjoint_paths_menger H A B 2 hsep
  have ha01 : a 0 ≠ a 1 := fun h ↦ hdisj 0 1 (by decide) (a 0)
    (Walk.start_mem_support (p 0)) (by rw [h]; exact Walk.start_mem_support (p 1))
  simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  have hex_pair : ∃ (b₁ b₂ : S) (q₁ : H.Walk xS b₁) (q₂ : H.Walk yS b₂),
      b₁ ∈ B ∧ b₂ ∈ B ∧ q₁.IsPath ∧ q₂.IsPath ∧ ∀ z ∈ q₁.support, z ∉ q₂.support := by
    rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1
    · exact (ha01 (h0.trans h1.symm)).elim
    · exact ⟨b 0, b 1, (p 0).copy h0 rfl, (p 1).copy h1 rfl, hb 0, hb 1,
        (Walk.isPath_copy ..).mpr (hp 0), (Walk.isPath_copy ..).mpr (hp 1),
        fun z hz1 hz2 ↦ hdisj 0 1 (by decide) z
          (by rwa [Walk.support_copy] at hz1) (by rwa [Walk.support_copy] at hz2)⟩
    · exact ⟨b 1, b 0, (p 1).copy h1 rfl, (p 0).copy h0 rfl, hb 1, hb 0,
        (Walk.isPath_copy ..).mpr (hp 1), (Walk.isPath_copy ..).mpr (hp 0),
        fun z hz1 hz2 ↦ hdisj 1 0 (by decide) z
          (by rwa [Walk.support_copy] at hz1) (by rwa [Walk.support_copy] at hz2)⟩
    · exact (ha01 (h0.trans h1.symm)).elim
  obtain ⟨b₁, b₂, q₁, q₂, hb₁, hb₂, hq₁, hq₂, hqdisj⟩ := hex_pair
  obtain ⟨u₁, hu₁_supp, hu₁B, hu₁_first⟩ :=
    walk_exists_first_mem q₁ ⟨b₁, Walk.end_mem_support q₁, hb₁⟩
  obtain ⟨u₂, hu₂_supp, hu₂B, hu₂_first⟩ :=
    walk_exists_first_mem q₂ ⟨b₂, Walk.end_mem_support q₂, hb₂⟩
  let r₁H := q₁.takeUntil u₁ hu₁_supp
  let r₂H := q₂.takeUntil u₂ hu₂_supp
  let ι : H →g G := (Embedding.induce S).toHom
  have hmem_map : ∀ {a' b' : S} (w : H.Walk a' b') {z : V},
      z ∈ (w.map ι).support → ∃ h : z ∈ S, ⟨z, h⟩ ∈ w.support := fun w z hz ↦ by
    rw [Walk.support_map, List.mem_map] at hz; obtain ⟨⟨z', hz'⟩, hw, rfl⟩ := hz; exact ⟨hz', hw⟩
  have hmem_rev : ∀ {z : V}, z ∈ (r₂H.map ι).reverse.support → z ∈ (r₂H.map ι).support := by
    intro z hz; rwa [Walk.support_reverse, List.mem_reverse] at hz
  refine ⟨u₁.1, u₂.1, cyc.rotate u₁.1 hu₁B, r₁H.map ι, (r₂H.map ι).reverse,
    hcyc.rotate hu₁B, by simpa [Walk.length_rotate] using hcyc_odd,
    (Walk.mem_support_rotate_iff cyc u₁.1 hu₁B).mpr hu₂B,
    (hq₁.takeUntil hu₁_supp).map Subtype.val_injective,
    ((hq₂.takeUntil hu₂_supp).map Subtype.val_injective).reverse, ?_, ?_, ?_,
    fun z hzc ↦ hcyc_in_S z ((Walk.mem_support_rotate_iff cyc u₁.1 hu₁B).mp hzc),
    fun z hz ↦ (hmem_map r₁H hz).1, fun z hz ↦ (hmem_map r₂H (hmem_rev hz)).1⟩
  · intro z hz1 hzc
    obtain ⟨hzS, hz1'⟩ := hmem_map r₁H hz1
    exact congrArg Subtype.val
      (hu₁_first ⟨z, hzS⟩ hz1' ((Walk.mem_support_rotate_iff cyc u₁.1 hu₁B).mp hzc))
  · intro z hz2 hzc
    obtain ⟨hzS, hz2'⟩ := hmem_map r₂H (hmem_rev hz2)
    exact congrArg Subtype.val
      (hu₂_first ⟨z, hzS⟩ hz2' ((Walk.mem_support_rotate_iff cyc u₁.1 hu₁B).mp hzc))
  · intro z hz1 hz2
    obtain ⟨hzS, hz1'⟩ := hmem_map r₁H hz1
    obtain ⟨_, hz2'⟩ := hmem_map r₂H (hmem_rev hz2)
    exact hqdisj ⟨z, hzS⟩ (Walk.support_takeUntil_subset_support q₁ hu₁_supp hz1')
      (Walk.support_takeUntil_subset_support q₂ hu₂_supp hz2')

/-- In a minimal counterexample $G$, for every $2$-cut $\{x, y\}$ and every component $c$ of
$G - \{x, y\}$, there exists a simple even $(x, y)$-path of length at least $2$ whose internal
vertices all lie in `compVerts G {x, y} c`. -/
theorem exists_evenPath_in_comp {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinCounterexample G) {x y : V} (hcut : IsTwoCut G x y)
    (c : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) :
    ∃ p : G.Walk x y, p.IsPath ∧ Even p.length ∧ 2 ≤ p.length ∧
      ∀ z ∈ p.support, z ∈ compVerts G {x, y} c ∨ z = x ∨ z = y := by
  have h2 := clTwoConnected hG
  by_cases hnontriv : 2 ≤ (compVerts G {x, y} c).ncard
  · obtain ⟨pe, _, hpe, _, heven, _, hpeS, _⟩ :=
      (exists_adjustablePath_of_oddCycle_in_comp h2 hcut c
        (clOddCycle hG hcut c hnontriv)).exists_even_and_odd_path
    have hpe2 : 2 ≤ pe.length := by
      have h1 : 1 ≤ pe.length := by
        cases pe with | nil => exact (hcut.1 rfl).elim | cons _ _ => simp
      rw [Nat.even_iff] at heven; omega
    exact ⟨pe, hpe, heven, hpe2, fun z hz ↦
      (hpeS z hz).elim Or.inl fun h ↦ Or.inr (h.elim Or.inl Or.inr)⟩
  · have hle1 : (compVerts G {x, y} c).ncard ≤ 1 := by omega
    rcases (Set.ncard_le_one_iff_eq (hs := Set.toFinite _)).mp hle1 with hemp | ⟨z, hz_eq⟩
    · exact ((compVerts_nonempty G {x, y} c).ne_empty hemp).elim
    · obtain ⟨u, hu, hxu⟩ := exists_adj_mem_compVerts_left h2 hcut.1 c
      obtain ⟨v, hv, hyv⟩ := exists_adj_mem_compVerts_right h2 hcut.1 c
      have huz : u = z := Set.mem_singleton_iff.mp (hz_eq ▸ hu)
      have hvz : v = z := Set.mem_singleton_iff.mp (hz_eq ▸ hv)
      rw [huz] at hxu hu; rw [hvz] at hyv
      refine ⟨Walk.cons hxu (Walk.cons hyv.symm Walk.nil),
        Walk.IsPath.mk' (by simp [hxu.ne, hcut.1, hyv.ne.symm]), ⟨1, rfl⟩, le_rfl, fun w hw ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hu
      · exact Or.inr (Or.inr rfl)

/-- Every $2$-cut $\{x, y\}$ of a minimal counterexample separates $G - \{x, y\}$ into two unique
distinct components $c_1 \ne c_2$. -/
theorem exists_unique_two_components_of_isTwoCut {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x y : V} (hcut : IsTwoCut G x y) :
    ∃ c₁ c₂ : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent,
      c₁ ≠ c₂ ∧ ∀ c, c = c₁ ∨ c = c₂ := by
  classical
  have hcompl_ne : ({x, y}ᶜ : Set V).Nonempty := by
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by have := Finset.card_le_two (a := x) (b := y); rw [Finset.card_univ]; have := hG.1; omega :
        ({x, y} : Finset V).card < (Finset.univ : Finset V).card)
    exact ⟨w, by simpa using hw⟩
  have _ : Nonempty ({x, y}ᶜ : Set V) := hcompl_ne.to_subtype
  have hnot_pre : ¬ (G.induce ({x, y}ᶜ : Set V)).Preconnected := fun hp ↦ hcut.2 (Connected.mk hp)
  rw [Preconnected] at hnot_pre; push Not at hnot_pre
  obtain ⟨u, v, huv⟩ := hnot_pre
  let c₁ := (G.induce ({x, y}ᶜ : Set V)).connectedComponentMk u
  let c₂ := (G.induce ({x, y}ᶜ : Set V)).connectedComponentMk v
  have hc12 : c₁ ≠ c₂ := fun h ↦ huv (ConnectedComponent.exact h)
  refine ⟨c₁, c₂, hc12, fun c₃ ↦ ?_⟩
  by_contra hneither; push Not at hneither; obtain ⟨hc31, hc32⟩ := hneither
  obtain ⟨p₁, hp₁, he₁, _, hs₁⟩ := exists_evenPath_in_comp hG hcut c₁
  obtain ⟨p₂, hp₂, he₂, _, hs₂⟩ := exists_evenPath_in_comp hG hcut c₂
  obtain ⟨p₃, hp₃, he₃, _, hs₃⟩ := exists_evenPath_in_comp hG hcut c₃
  have hdisj : ∀ {a b : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent} {pa pb : G.Walk x y},
      a ≠ b → (∀ z ∈ pa.support, z ∈ compVerts G {x, y} a ∨ z = x ∨ z = y) →
      (∀ z ∈ pb.support, z ∈ compVerts G {x, y} b ∨ z = x ∨ z = y) →
      ∀ z ∈ pa.support, z ∈ pb.support → z = x ∨ z = y := fun hab hsa hsb z hza hzb ↦
    (hsa z hza).elim (fun ha ↦ (hsb z hzb).elim
      (fun hb ↦ (Set.disjoint_left.mp (disjoint_compVerts_of_ne hab) ha hb).elim) id) id
  exact hG.2.1 (hasCycleDivFour_of_thetaEven hcut.1 hp₁ hp₂ hp₃ he₁ he₂ he₃
    (hdisj hc12 hs₁ hs₂) (hdisj hc32.symm hs₂ hs₃) (hdisj hc31.symm hs₁ hs₃))

/-- **Claim 4**: if $\{x, y\}$ is a $2$-cut of a minimal counterexample
$G$, then $G - \{x, y\}$ has exactly two connected components. -/
theorem clTwoComponent {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinCounterexample G) {x y : V} (hcut : IsTwoCut G x y) :
    Nat.card (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent = 2 := by
  classical
  obtain ⟨c₁, c₂, hne, hall⟩ := exists_unique_two_components_of_isTwoCut hG hcut
  let _ : Fintype (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent := Fintype.ofFinite _
  have huniv :
      (Finset.univ : Finset (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) = {c₁, c₂} := by
    ext c; simp [hall c]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, huniv, Finset.card_pair hne]

end TwoCutsAndClaimsThreeFour

/-! ### 5. Good Cuts and the Constructions $T_1(x, y)$ and $T_2(x, y)$ -/

section GoodCutsAndConstructions

private lemma isCycle_triangle {V : Type*} {G : SimpleGraph V} {a b c : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c a) :
    (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨Walk.IsPath.mk' (by simp [h2.ne, h3.ne, h1.ne.symm]), ?_⟩
  simp [h1.ne, h2.ne, h1.ne.symm, h3.ne.symm]

/-- A $2$-cut $\{x, y\}$ of $G$ is *good* if for every connected component $c$ of $G - \{x, y\}$,
the induced subgraph on $V(c) \cup \{x, y\}$ contains an odd cycle (`main.tex` line 396). -/
def IsGoodCut {V : Type*} (G : SimpleGraph V) (x y : V) : Prop :=
  IsTwoCut G x y ∧
  ∀ c : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent,
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ Odd w.length ∧
      ∀ u ∈ w.support, u ∈ compVerts G {x, y} c ∨ u = x ∨ u = y

lemma isGoodCut_def {V : Type*} (G : SimpleGraph V) (x y : V) :
    IsGoodCut G x y = (IsTwoCut G x y ∧
      ∀ c : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent,
        ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ Odd w.length ∧
          ∀ u ∈ w.support, u ∈ compVerts G {x, y} c ∨ u = x ∨ u = y) := rfl

private lemma isGoodCut_symm_aux {V : Type*} {G : SimpleGraph V} {x y : V}
    (h : IsGoodCut G x y) : IsGoodCut G y x := by
  refine ⟨IsTwoCut.symm.mp h.1, fun c ↦ ?_⟩
  obtain ⟨v, w, hw, hodd, hsupp⟩ := h.2 (c.map (inducePairComplIso G y x).toHom)
  exact ⟨v, w, hw, hodd, fun u hu ↦
    (hsupp u hu).elim (fun hc ↦ Or.inl (mem_compVerts_pair_comm hc))
      fun hxy ↦ Or.inr hxy.symm⟩

/-- Symmetry of `IsGoodCut` in its two vertices. -/
theorem IsGoodCut.symm {V : Type*} {G : SimpleGraph V} {x y : V} :
    IsGoodCut G x y ↔ IsGoodCut G y x := ⟨isGoodCut_symm_aux, isGoodCut_symm_aux⟩

/-- Every component of a good cut in a $2$-connected finite graph admits an adjustable
$(x, y)$-path. -/
theorem IsGoodCut.exists_adjustablePath {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {x y : V} (hgood : IsGoodCut G x y)
    (c : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) :
    IsAdjustablePath G x y (compVerts G {x, y} c ∪ {x, y}) :=
  exists_adjustablePath_of_oddCycle_in_comp h2 hgood.1 c (hgood.2 c)

/-- Characterization of good $2$-cuts in a minimal counterexample (`main.tex` line 396): a $2$-cut
$\{x, y\}$ is good if and only if $xy \in E(G)$ or every component of $G - \{x, y\}$ is
nontrivial. -/
theorem isGoodCut_iff_adj_or_nontrivial {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x y : V} (hcut : IsTwoCut G x y) :
    IsGoodCut G x y ↔ G.Adj x y ∨
      ∀ c : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent,
        2 ≤ (compVerts G {x, y} c).ncard := by
  classical
  constructor
  · intro hgood
    by_cases hadj : G.Adj x y
    · exact Or.inl hadj
    · refine Or.inr fun c ↦ ?_; by_contra hlt
      have hle1 : (compVerts G {x, y} c).ncard ≤ 1 := by omega
      rcases (Set.ncard_le_one_iff_eq (hs := Set.toFinite _)).mp hle1 with hemp | ⟨z, hz_eq⟩
      · exact ((compVerts_nonempty G {x, y} c).ne_empty hemp).elim
      · obtain ⟨v, w, hw, _, hsupp⟩ := hgood.2 c
        have hlen3 : 3 ≤ w.length := hw.three_le_length
        have hsub : w.support.tail.toFinset ⊆ ({z, x, y} : Finset V) := fun u hu ↦ by
          rcases hsupp u (List.mem_of_mem_tail (List.mem_toFinset.mp hu)) with h | rfl | rfl
          · simp [Set.mem_singleton_iff.mp (hz_eq ▸ h)]
          · simp
          · simp
        have hcard_le : w.length ≤ 3 := by
          have htlen : w.support.tail.length = w.length := by
            have := w.length_support; cases w <;> simp_all
          have h1 : w.length = w.support.tail.toFinset.card := by
            rw [List.toFinset_card_of_nodup hw.support_nodup, htlen]
          have h2 := Finset.card_le_card hsub
          have h3 : ({z, x, y} : Finset V).card ≤ 3 :=
            (Finset.card_insert_le ..).trans
              (by have := Finset.card_le_two (a := x) (b := y); omega)
          omega
        have hlen_eq : w.length = 3 := by omega
        match w, hlen_eq, hw, hsupp with
        | .cons (v := v₂) h1 (.cons (v := v₃) h2 (.cons h3 .nil)), _, hw, hsupp =>
          have hnd : [v₂, v₃, v].Nodup := by simpa using hw.support_nodup
          obtain ⟨⟨h23, h21⟩, h31⟩ := nodup_three_iff.mp hnd
          have hmem : ∀ a ∈ ([v₂, v₃, v] : List V), a = z ∨ a = x ∨ a = y := fun a ha ↦ by
            have ha' : a ∈ (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))).support := by
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at ha ⊢; tauto
            exact (hsupp a ha').imp (fun h ↦ Set.mem_singleton_iff.mp (hz_eq ▸ h)) id
          rcases hmem v₂ (by simp) with rfl | rfl | rfl <;>
            rcases hmem v₃ (by simp) with rfl | rfl | rfl <;>
            rcases hmem v (by simp) with rfl | rfl | rfl <;>
            first | exact (h23 rfl).elim | exact (h21 rfl).elim | exact (h31 rfl).elim
                  | exact hadj h1 | exact hadj h1.symm
                  | exact hadj h2 | exact hadj h2.symm
                  | exact hadj h3 | exact hadj h3.symm
  · rintro (hadj | hall)
    · refine ⟨hcut, fun c ↦ ?_⟩
      by_cases hnontriv : 2 ≤ (compVerts G {x, y} c).ncard
      · exact clOddCycle hG hcut c hnontriv
      · have hle1 : (compVerts G {x, y} c).ncard ≤ 1 := by omega
        rcases (Set.ncard_le_one_iff_eq (hs := Set.toFinite _)).mp hle1 with hemp | ⟨z, hz_eq⟩
        · exact ((compVerts_nonempty G {x, y} c).ne_empty hemp).elim
        · have h2 := clTwoConnected hG
          obtain ⟨u, hu, hxu⟩ := exists_adj_mem_compVerts_left h2 hcut.1 c
          obtain ⟨v, hv, hyv⟩ := exists_adj_mem_compVerts_right h2 hcut.1 c
          have huz : u = z := Set.mem_singleton_iff.mp (hz_eq ▸ hu)
          have hvz : v = z := Set.mem_singleton_iff.mp (hz_eq ▸ hv)
          rw [huz] at hxu hu; rw [hvz] at hyv
          refine ⟨x, Walk.cons hxu (Walk.cons hyv.symm (Walk.cons hadj.symm Walk.nil)),
            isCycle_triangle hxu hyv.symm hadj.symm, ⟨1, rfl⟩, fun a ha ↦ ?_⟩
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hu
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
    · exact ⟨hcut, fun c ↦ clOddCycle hG hcut c (hall c)⟩

/-- The construction $T_1(x, y)$: $D = \{w\}$ together with $\{x, y\}$ forms a triangle on three
distinct vertices (`main.tex` line 396). -/
def IsT1Construction {V : Type*} (G : SimpleGraph V) (x y : V) (D : Set V) : Prop :=
  ∃ w : V, [x, y, w].Nodup ∧ D = {w} ∧ G.Adj x y ∧ G.Adj x w ∧ G.Adj y w

lemma isT1Construction_def {V : Type*} (G : SimpleGraph V) (x y : V) (D : Set V) :
    IsT1Construction G x y D =
      (∃ w : V, [x, y, w].Nodup ∧ D = {w} ∧ G.Adj x y ∧ G.Adj x w ∧ G.Adj y w) := rfl

/-- Symmetry of $T_1(x, y)$ in $x$ and $y$. -/
theorem IsT1Construction.symm {V : Type*} {G : SimpleGraph V} {x y : V} {D : Set V} :
    IsT1Construction G x y D ↔ IsT1Construction G y x D := by
  constructor <;> rintro ⟨w, hnod, hD, hxy, hxw, hyw⟩ <;>
    (obtain ⟨⟨h1, h2⟩, h3⟩ := nodup_three_iff.mp hnod
     exact ⟨w, nodup_three_iff.mpr ⟨⟨h1.symm, h3⟩, h2⟩, hD, hxy.symm, hyw, hxw⟩)

/-- In $T_1(x, y)$, the component vertex set $D$ has cardinality $1$. -/
theorem IsT1Construction.card_eq_one {V : Type*} {G : SimpleGraph V} {x y : V} {D : Set V}
    (h : IsT1Construction G x y D) : D.ncard = 1 :=
  let ⟨w, _, hD, _, _, _⟩ := h; hD ▸ Set.ncard_singleton w

/-- In $T_1(x, y)$, if $D$ has no edges leaving $D \cup \{x, y\}$, then $\rho(D) = 2$. -/
theorem IsT1Construction.incidentEdgeCount_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {D : Set V}
    (h : IsT1Construction G x y D) {U : Finset V} (hU : (U : Set V) = D)
    (hsep : ∀ u ∈ D, ∀ v, G.Adj u v → v ∈ D ∨ v = x ∨ v = y) :
    incidentEdgeCount G U = 2 := by
  rcases h with ⟨w, hnod, rfl, _, hxw, hyw⟩
  obtain ⟨⟨hxy, _⟩, _⟩ := nodup_three_iff.mp hnod
  have hUeq : U = {w} := by ext u; simpa using Set.ext_iff.mp hU u
  rw [hUeq, incidentEdgeCount_singleton, ← card_neighborFinset_eq_degree]
  have hnb : G.neighborFinset w = {x, y} := by
    ext u; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hwu ↦ ?_, fun hu ↦ hu.elim (· ▸ hxw.symm) (· ▸ hyw.symm)⟩
    rcases hsep w (Set.mem_singleton w) u hwu with huw | rfl | rfl
    · exact (hwu.ne (Set.mem_singleton_iff.mp huw).symm).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [hnb, Finset.card_pair hxy]

/-- $T_1(x, y)$ contains a simple $(x, y)$-path of length $1$ and one of length $2$ in
$D \cup \{x, y\}$. -/
theorem IsT1Construction.exists_paths_len_one_two {V : Type*} {G : SimpleGraph V}
    {x y : V} {D : Set V} (h : IsT1Construction G x y D) :
    ∃ (p₁ p₂ : G.Walk x y), p₁.IsPath ∧ p₂.IsPath ∧ p₁.length = 1 ∧ p₂.length = 2 ∧
      (∀ z ∈ p₁.support, z ∈ D ∨ z = x ∨ z = y) ∧
      (∀ z ∈ p₂.support, z ∈ D ∨ z = x ∨ z = y) := by
  rcases h with ⟨w, hnod, rfl, hxy, hxw, hyw⟩
  obtain ⟨⟨hxy_ne, hxw_ne⟩, hyw_ne⟩ := nodup_three_iff.mp hnod
  refine ⟨Walk.cons hxy Walk.nil, Walk.cons hxw (Walk.cons hyw.symm Walk.nil),
    Walk.IsPath.mk' (by simp [hxy_ne]), Walk.IsPath.mk' (by simp [hxw_ne, hxy_ne, hyw_ne.symm]),
    rfl, rfl, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> simp
  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> simp

/-- $T_1(x, y)$ contains an adjustable $(x, y)$-path supported in $D \cup \{x, y\}$. -/
theorem IsT1Construction.isAdjustablePath {V : Type*} {G : SimpleGraph V}
    {x y : V} {D : Set V} (h : IsT1Construction G x y D) :
    IsAdjustablePath G x y (D ∪ {x, y}) := by
  rcases h with ⟨w, hnod, rfl, hxy, hxw, hyw⟩
  obtain ⟨⟨hxy_ne, _⟩, _⟩ := nodup_three_iff.mp hnod
  let cyc : G.Walk x x := Walk.cons hxw (Walk.cons hyw.symm (Walk.cons hxy.symm Walk.nil))
  refine ⟨x, y, cyc, Walk.nil, Walk.nil, isCycle_triangle hxw hyw.symm hxy.symm, ⟨1, rfl⟩,
    by simp [cyc], Walk.IsPath.nil, Walk.IsPath.nil, fun _ hz _ ↦ by simpa using hz,
    fun _ hz _ ↦ by simpa using hz, fun _ hz1 hz2 ↦ by
      simp only [Walk.support_nil, List.mem_singleton] at hz1 hz2
      exact hxy_ne (hz1.symm.trans hz2),
    fun z hz ↦ by
      simp only [cyc, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> simp,
    fun _ hz ↦ by simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; simp,
    fun _ hz ↦ by simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; simp⟩

/-- The construction $T_2(x, y)$ (`main.tex` line 396, Figure 5): a $6$-cycle $x - a - b - y - c -
d - x$ with the even-span chord $ad$ adjacent to $x$. -/
def IsT2Construction {V : Type*} (G : SimpleGraph V) (x y : V) (D : Set V) : Prop :=
  ∃ a b c d : V, [x, y, a, b, c, d].Nodup ∧ D = {a, b, c, d} ∧
    ∀ u ∈ ({x, y, a, b, c, d} : Set V), ∀ v ∈ ({x, y, a, b, c, d} : Set V),
      G.Adj u v ↔
        s(u, v) ∈ ({s(x, a), s(x, d), s(a, b), s(d, c), s(b, y), s(c, y), s(a, d)} : Set (Sym2 V))

lemma isT2Construction_def {V : Type*} (G : SimpleGraph V) (x y : V) (D : Set V) :
    IsT2Construction G x y D =
      (∃ a b c d : V, [x, y, a, b, c, d].Nodup ∧ D = {a, b, c, d} ∧
        ∀ u ∈ ({x, y, a, b, c, d} : Set V), ∀ v ∈ ({x, y, a, b, c, d} : Set V),
          G.Adj u v ↔
            s(u, v) ∈
              ({s(x, a), s(x, d), s(a, b), s(d, c), s(b, y), s(c, y), s(a, d)} : Set (Sym2 V))) :=
  rfl

/-- $T_2(x, y)$ up to switching at $\{x, y\}$ (`main.tex` Claim 5). -/
def IsT2UpToSwitch {V : Type*} (G : SimpleGraph V) (x y : V) (D : Set V) : Prop :=
  IsT2Construction G x y D ∨ IsT2Construction G y x D

lemma isT2UpToSwitch_def {V : Type*} (G : SimpleGraph V) (x y : V) (D : Set V) :
    IsT2UpToSwitch G x y D = (IsT2Construction G x y D ∨ IsT2Construction G y x D) := rfl

/-- Symmetry of `IsT2UpToSwitch` in $x$ and $y$. -/
theorem IsT2UpToSwitch.symm {V : Type*} {G : SimpleGraph V} {x y : V} {D : Set V} :
    IsT2UpToSwitch G x y D ↔ IsT2UpToSwitch G y x D := or_comm

private def t2Map {V : Type*} (x y a b c d : V) : Fin 6 → V
  | 0 => x | 1 => y | 2 => a | 3 => b | 4 => c | 5 => d

private lemma t2Map_injective {V : Type*} {x y a b c d : V}
    (hnod : [x, y, a, b, c, d].Nodup) : Function.Injective (t2Map x y a b c d) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnod
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [t2Map]

private def t2EdgesFin6 : Finset (Sym2 (Fin 6)) :=
  {s(0, 2), s(0, 5), s(2, 3), s(5, 4), s(3, 1), s(4, 1), s(2, 5)}

private lemma card_t2EdgesFin6 : t2EdgesFin6.card = 7 := by decide

private lemma IsT2Construction.card_eq_four {V : Type*} {G : SimpleGraph V}
    {x y : V} {D : Set V} (h : IsT2Construction G x y D) : D.ncard = 4 := by
  rcases h with ⟨a, b, c, d, hnod, rfl, _⟩
  have hImg : ({a, b, c, d} : Set V) = (t2Map x y a b c d) '' ({2, 3, 4, 5} : Set (Fin 6)) := by
    ext z; simp [t2Map]
  rw [hImg, Set.ncard_image_of_injective _ (t2Map_injective hnod),
    show ({2, 3, 4, 5} : Set (Fin 6)) = (({2, 3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) by
      ext i; simp, Set.ncard_coe_finset]
  decide

/-- In $T_2(x, y)$ up to switch, the component vertex set $D$ has cardinality $4$. -/
theorem IsT2UpToSwitch.card_eq_four {V : Type*} {G : SimpleGraph V}
    {x y : V} {D : Set V} (h : IsT2UpToSwitch G x y D) : D.ncard = 4 :=
  h.elim IsT2Construction.card_eq_four IsT2Construction.card_eq_four

private lemma IsT2Construction.not_adj {V : Type*} {G : SimpleGraph V}
    {x y : V} {D : Set V} (h : IsT2Construction G x y D) : ¬ G.Adj x y := by
  classical
  rcases h with ⟨a, b, c, d, hnod, _, hadj⟩
  intro hxy
  let f := t2Map x y a b c d
  have hmem : Sym2.map f s(0, 1) ∈ t2EdgesFin6.image (Sym2.map f) := by
    have h7 := (hadj x (by simp) y (by simp)).mp hxy
    simp only [t2EdgesFin6, Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
      Finset.mem_singleton, Sym2.map_mk, f, t2Map]
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h7
  obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hmem
  have : s((0 : Fin 6), 1) ∈ t2EdgesFin6 :=
    Sym2.map.injective (t2Map_injective hnod) heq ▸ he
  exact (by decide : s((0 : Fin 6), 1) ∉ t2EdgesFin6) this

/-- In $T_2(x, y)$ up to switch, $x$ and $y$ are nonadjacent. -/
theorem IsT2UpToSwitch.not_adj {V : Type*} {G : SimpleGraph V}
    {x y : V} {D : Set V} (h : IsT2UpToSwitch G x y D) : ¬ G.Adj x y :=
  h.elim IsT2Construction.not_adj (fun h' hadj ↦ h'.not_adj hadj.symm)

private lemma IsT2Construction.incidentEdgeCount_eq_seven {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {D : Set V}
    (h : IsT2Construction G x y D) {U : Finset V} (hU : (U : Set V) = D)
    (hsep : ∀ u ∈ D, ∀ v, G.Adj u v → v ∈ D ∨ v = x ∨ v = y) :
    incidentEdgeCount G U = 7 := by
  rcases h with ⟨a, b, c, d, hnod, rfl, hadj⟩
  let f := t2Map x y a b c d
  let E7 : Finset (Sym2 V) := t2EdgesFin6.image (Sym2.map f)
  have hE7_eq : E7 = {s(x, a), s(x, d), s(a, b), s(d, c), s(b, y), s(c, y), s(a, d)} := by
    simp [E7, t2EdgesFin6, f, t2Map]
  have hfilt : G.edgeFinset.filter (fun e ↦ ∃ u ∈ U, u ∈ e) = E7 := by
    rw [hE7_eq]; ext e; induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_filter, mem_edgeFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨huv, w, hwU, hwe⟩
      have hwD : w ∈ ({a, b, c, d} : Set V) := hU ▸ hwU
      have hpair : u ∈ ({x, y, a, b, c, d} : Set V) ∧ v ∈ ({x, y, a, b, c, d} : Set V) := by
        rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · refine ⟨by rcases hwD with rfl | rfl | rfl | rfl <;> simp, ?_⟩
          rcases hsep w hwD v huv with (rfl | rfl | rfl | rfl) | rfl | rfl <;> simp
        · refine ⟨?_, by rcases hwD with rfl | rfl | rfl | rfl <;> simp⟩
          rcases hsep w hwD u huv.symm with (rfl | rfl | rfl | rfl) | rfl | rfl <;> simp
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
        (hadj u hpair.1 v hpair.2).mp huv
    · intro h7
      have hUmem : ∀ z ∈ ({a, b, c, d} : Set V), z ∈ U := fun z hz ↦ by
        simpa [← Finset.mem_coe, hU] using hz
      have hmk : ∀ {p q : V}, p ∈ ({x, y, a, b, c, d} : Set V) → q ∈ ({x, y, a, b, c, d} : Set V) →
          s(p, q) ∈ ({s(x, a), s(x, d), s(a, b), s(d, c), s(b, y), s(c, y), s(a, d)} :
            Set (Sym2 V)) →
          (p ∈ ({a, b, c, d} : Set V) ∨ q ∈ ({a, b, c, d} : Set V)) → s(u, v) = s(p, q) →
          G.Adj u v ∧ ∃ w ∈ U, w ∈ s(u, v) := fun {p q} hp hq hmem hpq heq ↦ by
        have hadjpq : G.Adj p q := (hadj p hp q hq).mpr hmem
        refine ⟨by rw [← mem_edgeSet, heq, mem_edgeSet]; exact hadjpq, ?_⟩
        rw [heq]
        exact hpq.elim (fun h ↦ ⟨p, hUmem p h, Sym2.mem_mk_left p q⟩)
          (fun h ↦ ⟨q, hUmem q h, Sym2.mem_mk_right p q⟩)
      rcases h7 with h7 | h7 | h7 | h7 | h7 | h7 | h7
      · exact hmk (by simp) (by simp) (by simp) (Or.inr (by simp)) h7
      · exact hmk (by simp) (by simp) (by simp) (Or.inr (by simp)) h7
      · exact hmk (by simp) (by simp) (by simp) (Or.inl (by simp)) h7
      · exact hmk (by simp) (by simp) (by simp) (Or.inl (by simp)) h7
      · exact hmk (by simp) (by simp) (by simp) (Or.inl (by simp)) h7
      · exact hmk (by simp) (by simp) (by simp) (Or.inl (by simp)) h7
      · exact hmk (by simp) (by simp) (by simp) (Or.inl (by simp)) h7
  rw [incidentEdgeCount_def, hfilt, Finset.card_image_of_injective _
    (Sym2.map.injective (t2Map_injective hnod)), card_t2EdgesFin6]

/-- In $T_2(x, y)$ up to switch, if $D$ has no edges leaving $D \cup \{x, y\}$, then
$\rho(D) = 7$. -/
theorem IsT2UpToSwitch.incidentEdgeCount_eq_seven {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {D : Set V}
    (h : IsT2UpToSwitch G x y D) {U : Finset V} (hU : (U : Set V) = D)
    (hsep : ∀ u ∈ D, ∀ v, G.Adj u v → v ∈ D ∨ v = x ∨ v = y) :
    incidentEdgeCount G U = 7 :=
  h.elim (fun h1 ↦ h1.incidentEdgeCount_eq_seven hU hsep)
    (fun h2 ↦ h2.incidentEdgeCount_eq_seven hU fun u hu v huv ↦
      (hsep u hu v huv).imp_right Or.symm)

private lemma IsT2Construction.exists_paths_len_three_four {V : Type*} {G : SimpleGraph V}
    {x y : V} {D : Set V} (h : IsT2Construction G x y D) :
    ∃ (p₃ p₄ : G.Walk x y), p₃.IsPath ∧ p₄.IsPath ∧ p₃.length = 3 ∧ p₄.length = 4 ∧
      (∀ z ∈ p₃.support, z ∈ D ∨ z = x ∨ z = y) ∧
      (∀ z ∈ p₄.support, z ∈ D ∨ z = x ∨ z = y) := by
  rcases h with ⟨a, b, c, d, hnod, rfl, hadj⟩
  have hxa : G.Adj x a := (hadj x (by simp) a (by simp)).mpr (by simp)
  have hxd : G.Adj x d := (hadj x (by simp) d (by simp)).mpr (by simp)
  have hda : G.Adj d a := (hadj d (by simp) a (by simp)).mpr (by simp [Sym2.eq_swap])
  have hab : G.Adj a b := (hadj a (by simp) b (by simp)).mpr (by simp)
  have hby : G.Adj b y := (hadj b (by simp) y (by simp)).mpr (by simp)
  have hne : ∀ i j : Fin 6, i ≠ j → t2Map x y a b c d i ≠ t2Map x y a b c d j :=
    fun _ _ hij ↦ (t2Map_injective hnod).ne hij
  refine ⟨Walk.cons hxa (Walk.cons hab (Walk.cons hby Walk.nil)),
    Walk.cons hxd (Walk.cons hda (Walk.cons hab (Walk.cons hby Walk.nil))), ?_, ?_, rfl, rfl,
    fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · simp only [Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hne 0 2 (by decide), hne 0 3 (by decide), hne 0 1 (by decide)⟩,
      ⟨hne 2 3 (by decide), hne 2 1 (by decide)⟩, hne 3 1 (by decide)⟩
  · simp only [Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hne 0 5 (by decide), hne 0 2 (by decide), hne 0 3 (by decide), hne 0 1 (by decide)⟩,
      ⟨hne 5 2 (by decide), hne 5 3 (by decide), hne 5 1 (by decide)⟩,
      ⟨hne 2 3 (by decide), hne 2 1 (by decide)⟩, hne 3 1 (by decide)⟩
  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp
  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp

/-- $T_2(x, y)$ up to switch contains a simple $(x, y)$-path of length $3$ and one of length $4$
with all internal vertices in $D$. -/
theorem IsT2UpToSwitch.exists_paths_len_three_four {V : Type*} {G : SimpleGraph V}
    {x y : V} {D : Set V} (h : IsT2UpToSwitch G x y D) :
    ∃ (p₃ p₄ : G.Walk x y), p₃.IsPath ∧ p₄.IsPath ∧ p₃.length = 3 ∧ p₄.length = 4 ∧
      (∀ z ∈ p₃.support, z ∈ D ∨ z = x ∨ z = y) ∧
      (∀ z ∈ p₄.support, z ∈ D ∨ z = x ∨ z = y) := by
  rcases h with h1 | h2
  · exact h1.exists_paths_len_three_four
  · obtain ⟨p₃, p₄, hp₃, hp₄, hl₃, hl₄, hs₃, hs₄⟩ := h2.exists_paths_len_three_four
    exact ⟨p₃.reverse, p₄.reverse, hp₃.reverse, hp₄.reverse, by simpa using hl₃, by simpa using hl₄,
      fun z hz ↦ (hs₃ z (by simpa using hz)).imp_right Or.symm,
      fun z hz ↦ (hs₄ z (by simpa using hz)).imp_right Or.symm⟩

private lemma IsT2Construction.isAdjustablePath {V : Type*} {G : SimpleGraph V}
    {x y : V} {D : Set V} (h : IsT2Construction G x y D) :
    IsAdjustablePath G x y (D ∪ {x, y}) := by
  rcases h with ⟨a, b, c, d, hnod, rfl, hadj⟩
  have hxa : G.Adj x a := (hadj x (by simp) a (by simp)).mpr (by simp)
  have had : G.Adj a d := (hadj a (by simp) d (by simp)).mpr (by simp)
  have hdx : G.Adj d x := (hadj d (by simp) x (by simp)).mpr (by simp [Sym2.eq_swap])
  have hab : G.Adj a b := (hadj a (by simp) b (by simp)).mpr (by simp)
  have hby : G.Adj b y := (hadj b (by simp) y (by simp)).mpr (by simp)
  have hne : ∀ i j : Fin 6, i ≠ j → t2Map x y a b c d i ≠ t2Map x y a b c d j :=
    fun _ _ hij ↦ (t2Map_injective hnod).ne hij
  let cyc : G.Walk x x := Walk.cons hxa (Walk.cons had (Walk.cons hdx Walk.nil))
  let p₂ : G.Walk a y := Walk.cons hab (Walk.cons hby Walk.nil)
  refine ⟨x, a, cyc, Walk.nil, p₂, isCycle_triangle hxa had hdx, ⟨1, rfl⟩, by simp [cyc],
    Walk.IsPath.nil, ?_, fun _ hz _ ↦ by simpa using hz, ?_, ?_, ?_,
    fun _ hz ↦ by simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; simp, ?_⟩
  · simp only [p₂, Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    exact ⟨⟨hne 2 3 (by decide), hne 2 1 (by decide)⟩, hne 3 1 (by decide)⟩
  · intro z hz2 hzc
    simp only [p₂, cyc, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz2 hzc
    rcases hz2 with rfl | rfl | rfl
    · rfl
    · rcases hzc with h | h | h | h
      · exact (hne 3 0 (by decide) h).elim
      · exact (hne 3 2 (by decide) h).elim
      · exact (hne 3 5 (by decide) h).elim
      · exact (hne 3 0 (by decide) h).elim
    · rcases hzc with h | h | h | h
      · exact (hne 1 0 (by decide) h).elim
      · exact (hne 1 2 (by decide) h).elim
      · exact (hne 1 5 (by decide) h).elim
      · exact (hne 1 0 (by decide) h).elim
  · intro z hz1 hz2
    simp only [Walk.support_nil, List.mem_singleton] at hz1; subst hz1
    simp only [p₂, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz2
    rcases hz2 with h | h | h
    · exact hne 0 2 (by decide) h
    · exact hne 0 3 (by decide) h
    · exact hne 0 1 (by decide) h
  · intro z hz
    simp only [cyc, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp
  · intro z hz
    simp only [p₂, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    rcases hz with rfl | rfl | rfl <;> simp

/-- $T_2(x, y)$ up to switch contains an adjustable $(x, y)$-path supported in $D \cup \{x, y\}$. -/
theorem IsT2UpToSwitch.isAdjustablePath {V : Type*} {G : SimpleGraph V}
    {x y : V} {D : Set V} (h : IsT2UpToSwitch G x y D) :
    IsAdjustablePath G x y (D ∪ {x, y}) :=
  h.elim IsT2Construction.isAdjustablePath fun h2 ↦ by
    have := h2.isAdjustablePath.symm; rwa [Set.pair_comm] at this

end GoodCutsAndConstructions

end Papers.arxiv_2312_09999
