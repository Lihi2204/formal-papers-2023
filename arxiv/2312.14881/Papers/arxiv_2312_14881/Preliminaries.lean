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

public import PaperLib.Combinatorics.EdgeColoring.KernelListColoring
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.IntervalEdgeColoring.Forests
public import PaperLib.Combinatorics.IntervalEdgeColoring.ImproprietyBounds
public import PaperLib.Combinatorics.IntervalEdgeColoring.ImproprietyPillar

import Papers.arxiv_2312_14881.Defs

/-!
# Preliminaries on Chromatic Index and Interval Coloring Impropriety (`arXiv:2312.14881`, Section 2)

Formalizes the preliminary definitions and foundational theorems in Section 2 of
`arXiv:2312.14881v2` (`May_30_Interval_Coloring.tex:136-202`):
- Class 1 and Class 2 edge-coloring predicates (`IsEdgeClassOne`, `IsEdgeClassTwo`),
- Vizing's theorem (`vizing_chromaticNumber_lineGraph`),
- König's edge-coloring theorem for bipartite graphs (`konig_isEdgeClassOne_of_isBipartite`),
- Asratian--Kamalian's Class-1 necessity for interval colorability
  (`isEdgeClassOne_of_isIntervalColorable`, `two_le_intervalColoringImpropriety_of_isEdgeClassTwo`),
- Casselgren--Petrosyan's classification of regular graphs of Class `i ∈ {1, 2}`
  (`intervalColoringImpropriety_eq_one_of_isRegularOfDegree_isEdgeClassOne`,
  `intervalColoringImpropriety_eq_two_of_isRegularOfDegree_isEdgeClassTwo`) together with its
  even/odd corollaries for complete graphs and cycle graphs,
- Casselgren--Petrosyan's `Δ(G) ≤ 5` theorem,
- Kamalian's theorem on interval colorability of forests,
- Casselgren--Petrosyan's classification of wheel graphs `W_n` on `n ≥ 4` vertices.

## Source correspondence

Corresponds to Section 2 (`May_30_Interval_Coloring.tex:136-202`) of `arXiv:2312.14881v2`:
- Vizing's Theorem (`May_30_Interval_Coloring.tex:158-160`):
  `vizing_chromaticNumber_lineGraph`, `isEdgeClassOne_or_isEdgeClassTwo`.
- König's Edge Coloring Theorem (`May_30_Interval_Coloring.tex:164-166`):
  `konig_isEdgeClassOne_of_isBipartite`.
- Asratian--Kamalian Class-1 necessity (`May_30_Interval_Coloring.tex:170-174`):
  `isEdgeClassOne_of_isIntervalColorable`,
  `isEdgeClassOne_of_intervalColoringImpropriety_eq_one`,
  `two_le_intervalColoringImpropriety_of_isEdgeClassTwo`.
- Regular graphs of Class `i ∈ {1, 2}` and complete/cycle corollaries
  (`May_30_Interval_Coloring.tex:176-180`):
  `intervalColoringImpropriety_eq_one_of_isRegularOfDegree_isEdgeClassOne`,
  `intervalColoringImpropriety_eq_two_of_isRegularOfDegree_isEdgeClassTwo`,
  `intervalColoringImpropriety_completeGraph_of_even`,
  `intervalColoringImpropriety_completeGraph_of_odd`,
  `intervalColoringImpropriety_cycleGraph_of_even`,
  `intervalColoringImpropriety_cycleGraph_of_odd`.
- `\label{thm:delta5}` (`May_30_Interval_Coloring.tex:184-187`):
  `intervalColoringImpropriety_le_two_of_maxDegree_le_five_prelim`.
- `\label{thm:forest}` (`May_30_Interval_Coloring.tex:192-195`):
  `isIntervalColorable_of_isAcyclic`, `intervalColoringImpropriety_eq_one_of_isAcyclic`.
- `\label{thm:wheels}` (`May_30_Interval_Coloring.tex:197-201`):
  `intervalColoringImpropriety_wheelGraph_order_eq_one_iff`,
  `intervalColoringImpropriety_wheelGraph_order_eq_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_14881

open SimpleGraph

/-! ### Edge-coloring classes and Vizing / König / Asratian--Kamalian theorems -/

section EdgeClasses

/-- A finite simple graph `G` is **Class 1** if its chromatic index `G.lineGraph.chromaticNumber`
equals its maximum degree `G.maxDegree`. -/
def IsEdgeClassOne {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.lineGraph.chromaticNumber = (G.maxDegree : ℕ∞)

lemma isEdgeClassOne_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsEdgeClassOne G = (G.lineGraph.chromaticNumber = (G.maxDegree : ℕ∞)) := by
  unfold IsEdgeClassOne
  rfl

@[simp]
theorem isEdgeClassOne_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsEdgeClassOne G ↔ G.lineGraph.chromaticNumber = (G.maxDegree : ℕ∞) := by
  unfold IsEdgeClassOne
  rfl

/-- A finite simple graph `G` is **Class 2** if its chromatic index `G.lineGraph.chromaticNumber`
equals `G.maxDegree + 1`. -/
def IsEdgeClassTwo {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.lineGraph.chromaticNumber = (G.maxDegree : ℕ∞) + 1

lemma isEdgeClassTwo_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsEdgeClassTwo G = (G.lineGraph.chromaticNumber = (G.maxDegree : ℕ∞) + 1) := by
  unfold IsEdgeClassTwo
  rfl

@[simp]
theorem isEdgeClassTwo_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsEdgeClassTwo G ↔ G.lineGraph.chromaticNumber = (G.maxDegree : ℕ∞) + 1 := by
  unfold IsEdgeClassTwo
  rfl

/-- **Vizing's Theorem**: for every finite simple graph `G`, its chromatic index
`G.lineGraph.chromaticNumber` equals either `G.maxDegree` or `G.maxDegree + 1`. -/
theorem vizing_chromaticNumber_lineGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.lineGraph.chromaticNumber = (G.maxDegree : ℕ∞) ∨
      G.lineGraph.chromaticNumber = (G.maxDegree : ℕ∞) + 1 := by
  have hlo : (G.maxDegree : ℕ∞) ≤ G.lineGraph.chromaticNumber :=
    maxDegree_le_chromaticNumber_lineGraph G
  have hhi : G.lineGraph.chromaticNumber ≤ (G.maxDegree : ℕ∞) + 1 :=
    chromaticNumber_lineGraph_le_maxDegree_add_one G
  rcases eq_or_lt_of_le hlo with heq | hlt
  · exact Or.inl heq.symm
  · refine Or.inr (le_antisymm hhi ?_)
    exact (ENat.add_one_le_iff (ENat.natCast_ne_top G.maxDegree)).mpr hlt

/-- Every finite simple graph is either Class 1 or Class 2. -/
theorem isEdgeClassOne_or_isEdgeClassTwo {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsEdgeClassOne G ∨ IsEdgeClassTwo G :=
  vizing_chromaticNumber_lineGraph G

/-- **König's Edge Coloring Theorem**: every finite bipartite simple graph is Class 1. -/
theorem konig_isEdgeClassOne_of_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsBipartite) :
    IsEdgeClassOne G :=
  hG.chromaticNumber_lineGraph_eq_maxDegree

/-- **Asratian--Kamalian Theorem**: every finite interval-colorable simple graph is Class 1. -/
theorem isEdgeClassOne_of_isIntervalColorable {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsIntervalColorable) :
    IsEdgeClassOne G :=
  hG.chromaticNumber_lineGraph_eq_maxDegree

/-- Every finite simple graph with `G.intervalColoringImpropriety = 1` is Class 1. -/
theorem isEdgeClassOne_of_intervalColoringImpropriety_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hμ : G.intervalColoringImpropriety = 1) :
    IsEdgeClassOne G :=
  isEdgeClassOne_of_isIntervalColorable (intervalColoringImpropriety_eq_one_iff.mp hμ)

private lemma bot_edge_elim {V : Type*} (e : (⊥ : SimpleGraph V).edgeSet) : False := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ a b =>
  exact hs

private lemma ne_bot_of_isEdgeClassTwo {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : IsEdgeClassTwo G) : G ≠ ⊥ := by
  intro hbot
  subst hbot
  rw [isEdgeClassTwo_iff] at h2
  have hcol0 : (⊥ : SimpleGraph V).lineGraph.Colorable 0 :=
    ⟨Coloring.mk (fun e ↦ False.elim (bot_edge_elim e)) fun {e} _ _ ↦ False.elim (bot_edge_elim e)⟩
  have hle0 : (⊥ : SimpleGraph V).lineGraph.chromaticNumber ≤ 0 :=
    (chromaticNumber_le_iff_colorable (n := 0)).mpr hcol0
  rw [h2] at hle0
  exact absurd hle0 (by simp)

/-- Every finite Class-2 simple graph fails to be interval colorable and satisfies
`2 ≤ G.intervalColoringImpropriety`. -/
theorem two_le_intervalColoringImpropriety_of_isEdgeClassTwo {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h2 : IsEdgeClassTwo G) :
    ¬ G.IsIntervalColorable ∧ 2 ≤ G.intervalColoringImpropriety := by
  have hne : G.lineGraph.chromaticNumber ≠ (G.maxDegree : ℕ∞) := by
    rw [(isEdgeClassTwo_iff G).mp h2]
    intro heq
    have hle : G.maxDegree + 1 ≤ G.maxDegree := by exact_mod_cast heq.le
    omega
  refine ⟨fun hcol ↦ hne hcol.chromaticNumber_lineGraph_eq_maxDegree,
    two_le_intervalColoringImpropriety_of_chromaticNumber_lineGraph_ne
      (ne_bot_of_isEdgeClassTwo h2) hne⟩

end EdgeClasses

/-! ### Regular graphs of Class `i ∈ {1, 2}` and complete/cycle corollaries -/

section RegularAndCorollaries

/-- Every nonempty finite `r`-regular Class-1 simple graph with `0 < r` has interval coloring
impropriety `1`. -/
theorem intervalColoringImpropriety_eq_one_of_isRegularOfDegree_isEdgeClassOne
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 0 < r) (h1 : IsEdgeClassOne G) :
    G.intervalColoringImpropriety = 1 :=
  hreg.intervalColoringImpropriety_eq_one hr h1

/-- Every finite `r`-regular Class-2 simple graph has interval coloring impropriety `2`. -/
theorem intervalColoringImpropriety_eq_two_of_isRegularOfDegree_isEdgeClassTwo
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (h2 : IsEdgeClassTwo G) :
    G.intervalColoringImpropriety = 2 := by
  have hne : G ≠ ⊥ := ne_bot_of_isEdgeClassTwo h2
  have _ : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hne (Subsingleton.elim G ⊥)
  have hr : 0 < r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    subst hr_eq
    apply hne
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    have hd : G.degree u = 0 := hreg u
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero] at hd
    exact Finset.notMem_empty v (hd ▸ (G.mem_neighborFinset u v).mpr huv)
  exact hreg.intervalColoringImpropriety_eq_two hr h2

private lemma card_colorClass_le_half_verts {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {C : G.EdgeLabeling (Fin m)} (hC : G.IsProperEdgeColoring C)
    (c : Fin m) [DecidablePred fun e : G.edgeSet ↦ C e = c] :
    2 * (Finset.univ.filter fun e : G.edgeSet ↦ C e = c).card ≤ Fintype.card V := by
  classical
  let S : Finset G.edgeSet := Finset.univ.filter fun e : G.edgeSet ↦ C e = c
  have hdisj : (S : Set G.edgeSet).PairwiseDisjoint (fun e ↦ e.1.toFinset) := by
    intro e₁ he₁ e₂ he₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have h₁ : C e₁ = c := (Finset.mem_filter.mp he₁).2
    have h₂ : C e₂ = c := (Finset.mem_filter.mp he₂).2
    have hadj : G.lineGraph.Adj e₁ e₂ :=
      lineGraph_adj_iff_exists.mpr ⟨hne, v, Sym2.mem_toFinset.mp hv₁, Sym2.mem_toFinset.mp hv₂⟩
    exact hC hadj (h₁.trans h₂.symm)
  have hcard2 : ∀ e ∈ S, e.1.toFinset.card = 2 := by
    rintro ⟨s, hs⟩ _
    induction s using Sym2.ind with | _ a b =>
    rw [Sym2.toFinset_mk_eq, Finset.card_pair (G.ne_of_adj hs)]
  have hbi : (S.biUnion fun e ↦ e.1.toFinset).card = 2 * S.card := by
    rw [Finset.card_biUnion (fun x hx y hy hxy ↦ hdisj hx hy hxy)]
    rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]
  calc
    2 * S.card = (S.biUnion fun e ↦ e.1.toFinset).card := hbi.symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

private lemma not_colorable_lineGraph_of_odd_regular {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 0 < r)
    (hodd : Odd (Fintype.card V)) :
    ¬ G.lineGraph.Colorable r := by
  classical
  rintro ⟨C₀⟩
  obtain ⟨C, hC⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp ⟨C₀⟩
  obtain ⟨k, hk⟩ := hodd
  have hsum_deg := G.sum_degrees_eq_twice_card_edges
  have hdeg_tot : ∑ v : V, G.degree v = (2 * k + 1) * r := by
    rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, Finset.card_univ, hk, smul_eq_mul]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun e : G.edgeSet ↦ C e) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)
  have hcard_edge : Fintype.card G.edgeSet = G.edgeFinset.card := by
    rw [← edgeFinset_card]
  have hfib_sum :
      (∑ c : Fin r, (Finset.univ.filter fun e : G.edgeSet ↦ C e = c).card) =
        G.edgeFinset.card := by
    rw [← hcard_edge, ← Finset.card_univ, hpart]
    refine Finset.sum_congr rfl fun c _ ↦ congrArg Finset.card ?_
    ext e
    simp
  have hle_each : ∀ c : Fin r,
      (Finset.univ.filter fun e : G.edgeSet ↦ C e = c).card ≤ k := fun c ↦ by
    have h2 := card_colorClass_le_half_verts hC c
    omega
  have hsum_le :
      (∑ c : Fin r, (Finset.univ.filter fun e : G.edgeSet ↦ C e = c).card) ≤ r * k := by
    calc
      ∑ c : Fin r, (Finset.univ.filter fun e : G.edgeSet ↦ C e = c).card
          ≤ ∑ _c : Fin r, k := Finset.sum_le_sum fun c _ ↦ hle_each c
      _ = r * k := by simp
  rw [hfib_sum] at hsum_le
  have hmul : 2 * G.edgeFinset.card ≤ 2 * (r * k) := Nat.mul_le_mul_left 2 hsum_le
  have hodd_pos : (2 * k + 1) * r = 2 * (r * k) + r := by ring
  omega

private lemma mod_eq_of_lt_two_mul {d a b : ℕ} (ha : a < 2 * d) (hb : b < 2 * d)
    (heq : a % d = b % d) :
    a = b ∨ a + d = b ∨ b + d = a := by
  by_cases ha1 : a < d <;> by_cases hb1 : b < d
  · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at heq
    exact Or.inl heq
  · have hb_mod : b % d = b - d := by
      have hbd : b = b - d + d := by omega
      conv_lhs => rw [hbd]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt ha1, hb_mod] at heq
    omega
  · have ha_mod : a % d = a - d := by
      have had : a = a - d + d := by omega
      conv_lhs => rw [had]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [ha_mod, Nat.mod_eq_of_lt hb1] at heq
    omega
  · have ha_mod : a % d = a - d := by
      have had : a = a - d + d := by omega
      conv_lhs => rw [had]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hb_mod : b % d = b - d := by
      have hbd : b = b - d + d := by omega
      conv_lhs => rw [hbd]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [ha_mod, hb_mod] at heq
    omega

/-- Every even-order complete graph `completeGraph (Fin n)` with `2 ≤ n` is interval colorable and
satisfies `(completeGraph (Fin n)).intervalColoringImpropriety = 1`. -/
theorem intervalColoringImpropriety_completeGraph_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (completeGraph (Fin n)).IsIntervalColorable ∧
      (completeGraph (Fin n)).intervalColoringImpropriety = 1 := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 1 ≤ m := by omega
  let d : ℕ := 2 * m - 1
  have hd_pos : 0 < d := by omega
  let _ : Nonempty (Fin (m + m)) := ⟨⟨0, by omega⟩⟩
  have hreg : (completeGraph (Fin (m + m))).IsRegularOfDegree d := fun v ↦ by
    change (⊤ : SimpleGraph (Fin (m + m))).degree v = d
    rw [(IsRegularOfDegree.top (V := Fin (m + m))) v, Fintype.card_fin]
    omega
  have hmax : (completeGraph (Fin (m + m))).maxDegree = d := hreg.maxDegree_eq
  let colFun : Fin (m + m) → Fin (m + m) → Fin d := fun u v ↦
    if u.val = d then ⟨(2 * v.val) % d, Nat.mod_lt _ hd_pos⟩
    else if v.val = d then ⟨(2 * u.val) % d, Nat.mod_lt _ hd_pos⟩
    else ⟨(u.val + v.val) % d, Nat.mod_lt _ hd_pos⟩
  have hsymm : ∀ (u v : Fin (m + m))
      (_ : (completeGraph (Fin (m + m))).Adj u v), colFun v u = colFun u v := by
    intro u v hadj
    have hne : u.val ≠ v.val := fun h ↦ hadj (Fin.ext h)
    dsimp only [colFun]
    by_cases hu : u.val = d <;> by_cases hv : v.val = d
    · exact False.elim (hne (hu.trans hv.symm))
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv, add_comm]
  let C : (completeGraph (Fin (m + m))).EdgeLabeling (Fin d) :=
    EdgeLabeling.mk (fun u v _ ↦ colFun u v) hsymm
  have hprop : (completeGraph (Fin (m + m))).IsProperEdgeColoring C := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro w u₁ u₂ h₁ h₂ heq
    rw [← EdgeLabeling.get_eq C w u₁ h₁, ← EdgeLabeling.get_eq C w u₂ h₂] at heq
    change colFun w u₁ = colFun w u₂ at heq
    have hval := congrArg Fin.val heq
    have hw_lt : w.val < m + m := w.isLt
    have hu₁_lt : u₁.val < m + m := u₁.isLt
    have hu₂_lt : u₂.val < m + m := u₂.isLt
    have hwu₁ : w.val ≠ u₁.val := fun h ↦ h₁ (Fin.ext h)
    have hwu₂ : w.val ≠ u₂.val := fun h ↦ h₂ (Fin.ext h)
    by_cases hw : w.val = d
    · simp only [colFun, hw, ↓reduceIte] at hval
      rcases mod_eq_of_lt_two_mul (by omega) (by omega) hval with h | h | h <;>
        exact Fin.ext (by dsimp only [d] at *; omega)
    · by_cases hu₁ : u₁.val = d <;> by_cases hu₂ : u₂.val = d
      · exact Fin.ext (hu₁.trans hu₂.symm)
      · simp only [colFun, hw, hu₁, hu₂, ↓reduceIte] at hval
        rcases mod_eq_of_lt_two_mul (by omega) (by omega) hval with h | h | h <;>
          exact False.elim (by dsimp only [d] at *; omega)
      · simp only [colFun, hw, hu₁, hu₂, ↓reduceIte] at hval
        rcases mod_eq_of_lt_two_mul (by omega) (by omega) hval with h | h | h <;>
          exact False.elim (by dsimp only [d] at *; omega)
      · simp only [colFun, hw, hu₁, hu₂, ↓reduceIte] at hval
        rcases mod_eq_of_lt_two_mul (by omega) (by omega) hval with h | h | h <;>
          exact Fin.ext (by dsimp only [d] at *; omega)
  have hcol : (completeGraph (Fin (m + m))).lineGraph.Colorable d :=
    colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr ⟨C, hprop⟩
  have hχ : (completeGraph (Fin (m + m))).lineGraph.chromaticNumber =
      ((completeGraph (Fin (m + m))).maxDegree : ℕ∞) := by
    refine le_antisymm ?_ (maxDegree_le_chromaticNumber_lineGraph _)
    rw [hmax]
    exact (chromaticNumber_le_iff_colorable (n := d)).mpr hcol
  have hμ : (completeGraph (Fin (m + m))).intervalColoringImpropriety = 1 :=
    hreg.intervalColoringImpropriety_eq_one hd_pos hχ
  exact ⟨intervalColoringImpropriety_eq_one_iff.mp hμ, hμ⟩

/-- Every odd-order complete graph `completeGraph (Fin n)` with `3 ≤ n` has interval coloring
impropriety `2`. -/
theorem intervalColoringImpropriety_completeGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (completeGraph (Fin n)).intervalColoringImpropriety = 2 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hreg : (completeGraph (Fin n)).IsRegularOfDegree (n - 1) := fun v ↦ by
    change (⊤ : SimpleGraph (Fin n)).degree v = n - 1
    rw [(IsRegularOfDegree.top (V := Fin n)) v, Fintype.card_fin]
  have hmax : (completeGraph (Fin n)).maxDegree = n - 1 := hreg.maxDegree_eq
  have hodd' : Odd (Fintype.card (Fin n)) := by simpa using hodd
  have hnot : ¬ (completeGraph (Fin n)).lineGraph.Colorable (n - 1) :=
    not_colorable_lineGraph_of_odd_regular hreg (by omega) hodd'
  have hnot1 : ¬ IsEdgeClassOne (completeGraph (Fin n)) := by
    rw [isEdgeClassOne_iff, hmax]
    intro heq
    exact hnot ((chromaticNumber_le_iff_colorable (n := n - 1)).mp heq.le)
  have h2 : IsEdgeClassTwo (completeGraph (Fin n)) :=
    (isEdgeClassOne_or_isEdgeClassTwo (completeGraph (Fin n))).resolve_left hnot1
  exact intervalColoringImpropriety_eq_two_of_isRegularOfDegree_isEdgeClassTwo hreg h2

private lemma isRegularOfDegree_two_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsRegularOfDegree 2 := by
  let _ : NeZero n := ⟨by omega⟩
  intro v
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hadj_iff : ∀ u : Fin n, (cycleGraph n).Adj v u ↔ u = v + 1 ∨ v = u + 1 := by
    intro u
    rw [cycleGraph_adj']
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with h | h
      · right; exact (eq_add_of_sub_eq (Fin.ext (h.trans h1.symm))).trans (add_comm 1 u)
      · left; exact (eq_add_of_sub_eq (Fin.ext (h.trans h1.symm))).trans (add_comm 1 v)
    · rcases h with rfl | rfl <;> [right; left] <;> rw [add_sub_cancel_left, h1]
  have hnb : (cycleGraph n).neighborFinset v = {v + 1, v - 1} := by
    ext u
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, hadj_iff]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (add_sub_cancel_right u 1).symm
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (sub_add_cancel v 1).symm
  have hne : v + 1 ≠ v - 1 := by
    intro heq
    have h2 : (1 : Fin n) + 1 = 0 := add_left_cancel (calc
      v + ((1 : Fin n) + 1) = (v + 1) + 1 := (add_assoc v 1 1).symm
      _ = (v - 1) + 1 := by rw [heq]
      _ = v + 0 := by rw [sub_add_cancel, add_zero])
    have hv := congrArg Fin.val h2
    rw [Fin.val_add, Fin.val_zero, h1, Nat.mod_eq_of_lt (by omega : 1 + 1 < n)] at hv
    omega
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_pair hne]

/-- Every even-order cycle graph `cycleGraph n` with `4 ≤ n` is interval colorable and satisfies
`(cycleGraph n).intervalColoringImpropriety = 1`. -/
theorem intervalColoringImpropriety_cycleGraph_of_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (cycleGraph n).IsIntervalColorable ∧
      (cycleGraph n).intervalColoringImpropriety = 1 := by
  let _ : NeZero n := ⟨by omega⟩
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hreg : (cycleGraph n).IsRegularOfDegree 2 := isRegularOfDegree_two_cycleGraph (by omega)
  have hbip : (cycleGraph n).IsBipartite := by
    obtain ⟨m, rfl⟩ := heven
    refine ⟨Coloring.mk (fun i : Fin (m + m) ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
    intro u v hadj
    rw [cycleGraph_adj'] at hadj
    have h1 : (1 : Fin (m + m)).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hu := u.isLt
    have hv := v.isLt
    intro heq
    have hmod := congrArg Fin.val heq
    dsimp only at hmod
    rcases hadj with hd | hd
    · have hsub : u = v + 1 :=
        (eq_add_of_sub_eq (Fin.ext (hd.trans h1.symm))).trans (add_comm 1 v)
      subst hsub
      rw [Fin.val_add, h1] at hmod
      by_cases htop : v.val + 1 < m + m
      · rw [Nat.mod_eq_of_lt htop] at hmod; omega
      · have hveq : v.val + 1 = m + m := by omega
        rw [hveq, Nat.mod_self] at hmod; omega
    · have hsub : v = u + 1 :=
        (eq_add_of_sub_eq (Fin.ext (hd.trans h1.symm))).trans (add_comm 1 u)
      subst hsub
      rw [Fin.val_add, h1] at hmod
      by_cases htop : u.val + 1 < m + m
      · rw [Nat.mod_eq_of_lt htop] at hmod; omega
      · have hueq : u.val + 1 = m + m := by omega
        rw [hueq, Nat.mod_self] at hmod; omega
  have hμ : (cycleGraph n).intervalColoringImpropriety = 1 :=
    hreg.intervalColoringImpropriety_eq_one (by decide)
      (konig_isEdgeClassOne_of_isBipartite hbip)
  exact ⟨intervalColoringImpropriety_eq_one_iff.mp hμ, hμ⟩

/-- Every odd-order cycle graph `cycleGraph n` with `3 ≤ n` has interval coloring impropriety `2`.
-/
theorem intervalColoringImpropriety_cycleGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (cycleGraph n).intervalColoringImpropriety = 2 := by
  have hreg : (cycleGraph n).IsRegularOfDegree 2 := isRegularOfDegree_two_cycleGraph hn
  have hmax : (cycleGraph n).maxDegree = 2 := by
    let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact hreg.maxDegree_eq
  have hodd' : Odd (Fintype.card (Fin n)) := by simpa using hodd
  have hnot : ¬ (cycleGraph n).lineGraph.Colorable 2 :=
    not_colorable_lineGraph_of_odd_regular hreg (by decide) hodd'
  have hnot1 : ¬ IsEdgeClassOne (cycleGraph n) := by
    rw [isEdgeClassOne_iff, hmax]
    intro heq
    exact hnot ((chromaticNumber_le_iff_colorable (n := 2)).mp heq.le)
  have h2 : IsEdgeClassTwo (cycleGraph n) :=
    (isEdgeClassOne_or_isEdgeClassTwo (cycleGraph n)).resolve_left hnot1
  exact intervalColoringImpropriety_eq_two_of_isRegularOfDegree_isEdgeClassTwo hreg h2

end RegularAndCorollaries

/-! ### Bounded-degree (`Δ ≤ 5`), forest, and wheel theorems -/

section BoundedDegreeForestsWheels

/-- **Casselgren--Petrosyan `Δ ≤ 5` Theorem**: every finite simple graph `G` with `G.maxDegree ≤ 5`
satisfies `G.intervalColoringImpropriety ≤ 2`. -/
theorem intervalColoringImpropriety_le_two_of_maxDegree_le_five_prelim
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 5) :
    G.intervalColoringImpropriety ≤ 2 :=
  intervalColoringImpropriety_le_two_of_maxDegree_le_five hΔ

/-- **Kamalian's Forest Theorem**: every nonempty finite acyclic simple graph (forest) is interval
colorable. -/
theorem isIntervalColorable_of_isAcyclic {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsAcyclic) (hne : T ≠ ⊥) :
    T.IsIntervalColorable :=
  hT.isIntervalColorable_of_ne_bot hne

/-- Every nonempty finite forest `T` has `T.intervalColoringImpropriety = 1` (and every finite
forest satisfies `T.intervalColoringImpropriety ≤ 1`). -/
theorem intervalColoringImpropriety_eq_one_of_isAcyclic {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsAcyclic) (hne : T ≠ ⊥) :
    T.intervalColoringImpropriety = 1 :=
  hT.intervalColoringImpropriety_eq_one_of_ne_bot hne

/-- **Casselgren--Petrosyan Wheel Classification**: for the wheel graph `W_n` on `n ≥ 4` vertices
(represented canonically as `wheelGraph (n - 1)` on `Option (Fin (n - 1))`, which has `n`
vertices), `(wheelGraph (n - 1)).intervalColoringImpropriety = 1` if and only if
`n = 4 ∨ n = 7 ∨ n = 10`. -/
theorem intervalColoringImpropriety_wheelGraph_order_eq_one_iff {n : ℕ} (hn : 4 ≤ n) :
    (wheelGraph (n - 1)).intervalColoringImpropriety = 1 ↔ n = 4 ∨ n = 7 ∨ n = 10 := by
  rw [intervalColoringImpropriety_wheelGraph_eq_one_iff (by omega : 3 ≤ n - 1)]
  omega

/-- For every `n ≥ 4` with `n ∉ {4, 7, 10}`, the `n`-vertex wheel graph `wheelGraph (n - 1)`
satisfies `(wheelGraph (n - 1)).intervalColoringImpropriety = 2`. -/
theorem intervalColoringImpropriety_wheelGraph_order_eq_two {n : ℕ} (hn : 4 ≤ n)
    (h4 : n ≠ 4) (h7 : n ≠ 7) (h10 : n ≠ 10) :
    (wheelGraph (n - 1)).intervalColoringImpropriety = 2 :=
  intervalColoringImpropriety_wheelGraph_eq_two (by omega) (by omega) (by omega) (by omega)

end BoundedDegreeForestsWheels

end Papers.arxiv_2312_14881
