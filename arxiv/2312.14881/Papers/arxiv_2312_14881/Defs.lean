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

public import PaperLib.Combinatorics.IntervalEdgeColoring.Impropriety

import Mathlib.Order.Interval.Set.OrdConnectedLinear

/-!
# Shared Interval-Coloring and Extension Helpers for `arXiv:2312.14881`

Provides paper-level helper lemmas on canonical `SimpleGraph` and
`SimpleGraph.IsImproperIntervalColoring` carriers.

## Main declarations

- `Papers.arxiv_2312_14881.incidentColorSet_eq_Icc_of_finite`: closed-interval description of
  local incident color spectra at non-isolated vertices.
- `Papers.arxiv_2312_14881.ncard_incidentColorSet_le_degree`,
  `Papers.arxiv_2312_14881.edge_color_diff_le_degree_sub_one`,
  `Papers.arxiv_2312_14881.degree_le_mul_ncard_incidentColorSet`: degree bounds relating local
  color span and multiplicity.
- `Papers.arxiv_2312_14881.intervalColoringImpropriety_le_of_int`,
  `Papers.arxiv_2312_14881.intervalColoringImpropriety_le_of_extend_deg_two`: lifting `ℤ`-valued
  improper interval colorings and extending across deletion of a degree-`2` vertex.

## Source correspondence

Supports the constructions and degree-`2` extension steps throughout
`May_30_Interval_Coloring.tex` (`arXiv:2312.14881v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_14881

open SimpleGraph

section SpectrumHelpers

/-- Under a `k`-improper interval coloring of a finite graph, the incident color set at any
non-isolated vertex `v` equals `Set.Icc (C.minIncidentColor v) (C.maxIncidentColor v)`. -/
lemma incidentColorSet_eq_Icc_of_finite {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsImproperIntervalColoring k C) {v : V}
    (hv : ¬ G.IsIsolated v) :
    C.incidentColorSet v = Set.Icc (C.minIncidentColor v) (C.maxIncidentColor v) := by
  classical
  have := Fintype.ofFinite V
  have hne : (C.incidentColorSet v).Nonempty := (C.incidentColorSet_nonempty_iff v).mpr hv
  have hfin : (C.incidentColorSet v).Finite := C.finite_incidentColorSet v
  rw [EdgeLabeling.minIncidentColor_def, EdgeLabeling.maxIncidentColor_def]
  exact (hne.ordConnected_iff_of_bdd (OrderBot.bddBelow _) hfin.bddAbove).mp
    (hC.ordConnected_incidentColorSet v)

/-- The cardinality of the incident color set at `v` under any `ℕ`-labeling is at most `G.degree v`.
-/
lemma ncard_incidentColorSet_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : G.EdgeLabeling ℕ) (v : V) :
    (C.incidentColorSet v).ncard ≤ G.degree v := by
  classical
  let imgs : Finset ℕ := (G.neighborFinset v).attach.image
    fun u ↦ C.get v u.1 ((G.mem_neighborFinset v u.1).mp u.2)
  have hsub : C.incidentColorSet v ⊆ (imgs : Set ℕ) := by
    intro c hc
    obtain ⟨u, hu, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc
    simp only [imgs, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
      true_and, Subtype.exists, mem_neighborFinset]
    exact ⟨u, hu, rfl⟩
  calc
    (C.incidentColorSet v).ncard
        ≤ (imgs : Set ℕ).ncard := Set.ncard_le_ncard hsub imgs.finite_toSet
    _ = imgs.card := Set.ncard_coe_finset imgs
    _ ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
    _ = G.degree v := by rw [Finset.card_attach, G.card_neighborFinset_eq_degree]

/-- Difference of any two incident colors at `x` under a `k`-improper interval coloring is at most
`G.degree x - 1`. -/
lemma edge_color_diff_le_degree_sub_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {C : G.EdgeLabeling ℕ}
    (hC : G.IsImproperIntervalColoring k C) {x y₁ y₂ : V}
    (h₁ : G.Adj x y₁) (h₂ : G.Adj x y₂) :
    (C.get x y₁ h₁ : ℤ) - (C.get x y₂ h₂ : ℤ) ≤ (G.degree x : ℤ) - 1 := by
  have hx : ¬ G.IsIsolated x := fun h ↦ h y₁ h₁
  have hicc := incidentColorSet_eq_Icc_of_finite hC hx
  have hnc_le : (C.incidentColorSet x).ncard ≤ G.degree x := ncard_incidentColorSet_le_degree C x
  have hIcc_card : (C.incidentColorSet x).ncard =
      C.maxIncidentColor x + 1 - C.minIncidentColor x := by
    rw [hicc, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  have hfin : (C.incidentColorSet x).Finite := C.finite_incidentColorSet x
  have hm1 := C.minIncidentColor_le_of_adj h₁
  have hM1 := C.le_maxIncidentColor_of_adj h₁ hfin
  have hm2 := C.minIncidentColor_le_of_adj h₂
  have hM2 := C.le_maxIncidentColor_of_adj h₂ hfin
  omega

/-- Under a `k`-improper interval coloring of a finite graph, the degree at `v` is at most
`k * (C.incidentColorSet v).ncard`. -/
lemma degree_le_mul_ncard_incidentColorSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {C : G.EdgeLabeling ℕ}
    (hC : G.IsImproperIntervalColoring k C) (v : V) :
    G.degree v ≤ k * (C.incidentColorSet v).ncard := by
  classical
  have hfin : (C.incidentColorSet v).Finite := C.finite_incidentColorSet v
  let colors : Finset ℕ := hfin.toFinset
  have hcover : (G.neighborFinset v : Set V) ⊆
      ⋃ c ∈ (colors : Set ℕ), C.incidentColorNeighbors v c := by
    intro u hu
    have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    exact Set.mem_iUnion₂.mpr ⟨C.get v u hadj,
      hfin.mem_toFinset.mpr (C.mem_incidentColorSet_of_adj hadj),
      EdgeLabeling.mem_incidentColorNeighbors_iff.mpr ⟨hadj, rfl⟩⟩
  have hbi_le : ∀ s : Finset ℕ,
      (⋃ c ∈ (s : Set ℕ), C.incidentColorNeighbors v c).ncard ≤
        ∑ c ∈ s, (C.incidentColorNeighbors v c).ncard := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert c s hcs ih =>
      rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert hcs]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
  have hdeg_le : G.degree v ≤ ∑ c ∈ colors, (C.incidentColorNeighbors v c).ncard := by
    calc
      G.degree v = (G.neighborFinset v).card := (G.card_neighborFinset_eq_degree v).symm
      _ = (G.neighborFinset v : Set V).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ (⋃ c ∈ (colors : Set ℕ), C.incidentColorNeighbors v c).ncard :=
        Set.ncard_le_ncard hcover
          (colors.finite_toSet.biUnion fun c _ ↦ hC.finite_incidentColorNeighbors v c)
      _ ≤ ∑ c ∈ colors, (C.incidentColorNeighbors v c).ncard := hbi_le colors
  calc
    G.degree v ≤ ∑ c ∈ colors, (C.incidentColorNeighbors v c).ncard := hdeg_le
    _ ≤ ∑ _c ∈ colors, k := Finset.sum_le_sum fun c _ ↦ hC.ncard_incidentColorNeighbors_le v c
    _ = k * colors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = k * (C.incidentColorSet v).ncard := by rw [Set.ncard_eq_toFinset_card _ hfin]

end SpectrumHelpers

section IntExtension

/-- On a finite simple graph, any `ℤ`-valued edge labeling with order-connected local spectra and
multiplicities at most `k` shifts to an `ℕ`-valued `k`-improper interval coloring. -/
lemma intervalColoringImpropriety_le_of_int {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (C : G.EdgeLabeling ℤ) (hord : ∀ v : V, Set.OrdConnected (C.incidentColorSet v))
    (hmult : ∀ (v : V) (c : ℤ),
      (C.incidentColorNeighbors v c).Finite ∧ (C.incidentColorNeighbors v c).ncard ≤ k) :
    G.intervalColoringImpropriety ≤ k := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hbd : ∃ m : ℤ, ∀ e : G.edgeSet, m ≤ C e := by
    rcases isEmpty_or_nonempty G.edgeSet with hEmpty | hNE
    · exact ⟨0, fun e ↦ isEmptyElim e⟩
    · obtain ⟨e₀⟩ := hNE
      let S : Finset ℤ := Finset.univ.image C
      have hSne : S.Nonempty := ⟨C e₀, Finset.mem_image_of_mem C (Finset.mem_univ e₀)⟩
      exact ⟨S.min' hSne, fun e ↦ Finset.min'_le S (C e)
        (Finset.mem_image_of_mem C (Finset.mem_univ e))⟩
  obtain ⟨m, hm⟩ := hbd
  exact intervalColoringImpropriety_le (IsImproperIntervalColoring.of_int C m hm hord hmult)

/-- Under a `k`-improper interval coloring `C₀` of `G - v` (`{x : V | x ≠ v}`), lifts `C₀` to a
`ℤ`-valued coloring on `G` by assigning `cu` to `{v, u}` and `cw` to `{v, w}`, where `u ≠ w` are
the sole two neighbors of `v` in `G`. -/
lemma intervalColoringImpropriety_le_of_extend_deg_two {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (v u w : V) (hu : G.Adj v u) (hw : G.Adj v w)
    (hne : u ≠ w) (honly : ∀ y : V, G.Adj v y → y = u ∨ y = w)
    {C₀ : (G.induce {x : V | x ≠ v}).EdgeLabeling ℕ}
    (hC₀ : (G.induce {x : V | x ≠ v}).IsImproperIntervalColoring k C₀)
    (cu cw : ℤ) (hdiff_v : cu - cw ≤ 1 ∧ cw - cu ≤ 1)
    (hmult_v : cu = cw → 2 ≤ k) (hk1 : 1 ≤ k)
    (hord_u : Set.OrdConnected (insert cu (Nat.cast '' C₀.incidentColorSet ⟨u, hu.symm.ne⟩)))
    (hord_w : Set.OrdConnected (insert cw (Nat.cast '' C₀.incidentColorSet ⟨w, hw.symm.ne⟩)))
    (hmult_u : ∀ n : ℕ, cu = (n : ℤ) →
        (C₀.incidentColorNeighbors ⟨u, hu.symm.ne⟩ n).ncard < k)
    (hmult_w : ∀ n : ℕ, cw = (n : ℤ) →
        (C₀.incidentColorNeighbors ⟨w, hw.symm.ne⟩ n).ncard < k) :
    G.intervalColoringImpropriety ≤ k := by
  classical
  have huv : u ≠ v := hu.symm.ne
  have hwv : w ≠ v := hw.symm.ne
  let f : ∀ a b : V, G.Adj a b → ℤ := fun a b h ↦
    if ha : a = v then (if b = u then cu else cw)
    else if hb : b = v then (if a = u then cu else cw)
    else (C₀.get ⟨a, ha⟩ ⟨b, hb⟩ h : ℤ)
  have hf_symm : ∀ (a b : V) (h : G.Adj a b), f b a h.symm = f a b h := by
    intro a b h
    dsimp only [f]
    by_cases ha : a = v <;> by_cases hb : b = v
    · subst ha hb; exact False.elim (G.loopless.irrefl _ h)
    · simp [ha, hb]
    · simp [ha, hb]
    · simp only [ha, hb, ↓reduceDIte]
      exact congrArg Nat.cast (C₀.get_comm ⟨a, ha⟩ ⟨b, hb⟩
        (show (G.induce {x : V | x ≠ v}).Adj ⟨b, hb⟩ ⟨a, ha⟩ from h.symm))
  let C : G.EdgeLabeling ℤ := EdgeLabeling.mk f hf_symm
  have hget_vu : C.get v u hu = cu := by change f v u hu = cu; simp [f]
  have hget_vw : C.get v w hw = cw := by change f v w hw = cw; simp [f, hne.symm]
  have hget_uv : C.get u v hu.symm = cu := by change f u v hu.symm = cu; simp [f, huv]
  have hget_wv : C.get w v hw.symm = cw := by
    change f w v hw.symm = cw; simp [f, hwv, hne.symm]
  have hget_old : ∀ {a b : V} (ha : a ≠ v) (hb : b ≠ v) (h : G.Adj a b),
      C.get a b h = (C₀.get ⟨a, ha⟩ ⟨b, hb⟩ h : ℤ) := fun {a b} ha hb h ↦ by
    change f a b h = _
    simp [f, ha, hb]
  refine intervalColoringImpropriety_le_of_int C ?_ ?_
  · intro x
    by_cases hx : x = v
    · rw [hx]
      have hset : C.incidentColorSet v = {cu, cw} := by
        ext c
        simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        refine ⟨fun ⟨y, hy, hc⟩ ↦ ?_, ?_⟩
        · rcases honly y hy with rfl | rfl
          · left; rw [← hc, hget_vu]
          · right; rw [← hc, hget_vw]
        · rintro (rfl | rfl)
          · exact ⟨u, hu, hget_vu⟩
          · exact ⟨w, hw, hget_vw⟩
      rw [hset, Set.ordConnected_def]
      rcases hdiff_v with ⟨hd1, hd2⟩
      intro a ha b hb z hz
      rcases Set.mem_Icc.mp hz with ⟨hza, hzb⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact Or.inl (by omega)
      · by_cases hzu : z = cu
        · exact Or.inl hzu
        · exact Or.inr (by omega)
      · by_cases hzu : z = cu
        · exact Or.inl hzu
        · exact Or.inr (by omega)
      · exact Or.inr (by omega)
    · have hset_other : ∀ {x₀ : V} (hx₀ : x₀ ≠ v), x₀ ≠ u → x₀ ≠ w →
          C.incidentColorSet x₀ = Nat.cast '' C₀.incidentColorSet ⟨x₀, hx₀⟩ := by
        intro x₀ hx₀ hxu hxw
        ext c
        simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_image, Subtype.exists]
        refine ⟨fun ⟨y, hy, hc⟩ ↦ ?_, fun ⟨n, ⟨y, hy, h, hc1⟩, hc2⟩ ↦ ?_⟩
        · have hyv : y ≠ v := fun heq ↦ by
            subst heq
            rcases honly x₀ hy.symm with rfl | rfl
            · exact hxu rfl
            · exact hxw rfl
          refine ⟨C₀.get ⟨x₀, hx₀⟩ ⟨y, hyv⟩ hy, ⟨y, hyv, hy, rfl⟩, ?_⟩
          rw [← hc, hget_old hx₀ hyv hy]
        · refine ⟨y, h, ?_⟩
          rw [hget_old hx₀ hy h, hc1, hc2]
      by_cases hxu : x = u
      · rw [hxu]
        have hset_u : C.incidentColorSet u =
            insert cu (Nat.cast '' C₀.incidentColorSet ⟨u, huv⟩) := by
          ext c
          simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_insert_iff, Set.mem_image,
            Subtype.exists]
          refine ⟨fun ⟨y, hy, hc⟩ ↦ ?_, ?_⟩
          · rcases eq_or_ne y v with rfl | hyv
            · left; rw [← hc, hget_uv]
            · right; refine ⟨C₀.get ⟨u, huv⟩ ⟨y, hyv⟩ hy, ⟨y, hyv, hy, rfl⟩, ?_⟩
              rw [← hc, hget_old huv hyv hy]
          · rintro (rfl | ⟨n, ⟨y, hy, h, hc1⟩, hc2⟩)
            · exact ⟨v, hu.symm, hget_uv⟩
            · exact ⟨y, h, by rw [hget_old huv hy h, hc1, hc2]⟩
        rw [hset_u]; exact hord_u
      · by_cases hxw : x = w
        · rw [hxw]
          have hset_w : C.incidentColorSet w =
              insert cw (Nat.cast '' C₀.incidentColorSet ⟨w, hwv⟩) := by
            ext c
            simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_insert_iff, Set.mem_image,
              Subtype.exists]
            refine ⟨fun ⟨y, hy, hc⟩ ↦ ?_, ?_⟩
            · rcases eq_or_ne y v with rfl | hyv
              · left; rw [← hc, hget_wv]
              · right; refine ⟨C₀.get ⟨w, hwv⟩ ⟨y, hyv⟩ hy, ⟨y, hyv, hy, rfl⟩, ?_⟩
                rw [← hc, hget_old hwv hyv hy]
            · rintro (rfl | ⟨n, ⟨y, hy, h, hc1⟩, hc2⟩)
              · exact ⟨v, hw.symm, hget_wv⟩
              · exact ⟨y, h, by rw [hget_old hwv hy h, hc1, hc2]⟩
          rw [hset_w]; exact hord_w
        · rw [hset_other hx hxu hxw]
          rw [Set.ordConnected_def]
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hza, hzb⟩
          lift z to ℕ using by omega
          exact ⟨z, (hC₀.ordConnected_incidentColorSet ⟨x, hx⟩).out ha hb
            ⟨by exact_mod_cast hza, by exact_mod_cast hzb⟩, rfl⟩
  · intro x c
    refine ⟨C.finite_incidentColorNeighbors_of_finite x c, ?_⟩
    by_cases hx : x = v
    · rw [hx]
      have hsub : C.incidentColorNeighbors v c ⊆ ({u, w} : Set V) := fun y hy ↦ by
        obtain ⟨hadj, _⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hy
        exact honly y hadj
      by_cases hc : c = cu ∧ c = cw
      · calc
          (C.incidentColorNeighbors v c).ncard
              ≤ ({u, w} : Set V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ ({u} : Set V).ncard + ({w} : Set V).ncard := by
            rw [← Set.singleton_union]
            exact Set.ncard_union_le ({u} : Set V) ({w} : Set V)
          _ ≤ 2 := by simp
          _ ≤ k := hmult_v (hc.1.symm.trans hc.2)
      · have hsubsing : (C.incidentColorNeighbors v c).Subsingleton := by
          intro y₁ hy₁ y₂ hy₂
          obtain ⟨h₁, he₁⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hy₁
          obtain ⟨h₂, he₂⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hy₂
          rcases honly y₁ h₁ with rfl | rfl <;> rcases honly y₂ h₂ with rfl | rfl
          · rfl
          · rw [hget_vu] at he₁; rw [hget_vw] at he₂
            exact False.elim (hc ⟨he₁.symm, he₂.symm⟩)
          · rw [hget_vw] at he₁; rw [hget_vu] at he₂
            exact False.elim (hc ⟨he₂.symm, he₁.symm⟩)
          · rfl
        exact ((Set.ncard_le_one (C.finite_incidentColorNeighbors_of_finite v c)).mpr
          hsubsing).trans hk1
    · have hother_le : ∀ {x₀ : V} (hx₀ : x₀ ≠ v),
          (Subtype.val '' (match c with
            | Int.ofNat n => C₀.incidentColorNeighbors ⟨x₀, hx₀⟩ n
            | Int.negSucc _ => ∅)).ncard ≤ k := by
        intro x₀ hx₀
        cases c with
        | ofNat n =>
          exact (Set.ncard_image_le (hC₀.finite_incidentColorNeighbors ⟨x₀, hx₀⟩ n)).trans
            (hC₀.ncard_incidentColorNeighbors_le ⟨x₀, hx₀⟩ n)
        | negSucc _ => simp
      by_cases hxu : x = u
      · rw [hxu]
        by_cases hc : c = cu
        · rw [hc]
          rcases cu with n | m
          · have hlt := hmult_u n rfl
            have hsub : C.incidentColorNeighbors u (Int.ofNat n) ⊆
                insert v (Subtype.val '' C₀.incidentColorNeighbors ⟨u, huv⟩ n) := by
              intro y hy
              obtain ⟨hadj, heq⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hy
              by_cases hyv : y = v
              · exact Or.inl hyv
              · right
                refine ⟨⟨y, hyv⟩, EdgeLabeling.mem_incidentColorNeighbors_iff.mpr ⟨hadj, ?_⟩, rfl⟩
                have heq' : (C₀.get ⟨u, huv⟩ ⟨y, hyv⟩ hadj : ℤ) = (n : ℤ) := by
                  rw [← hget_old huv hyv hadj, heq]; rfl
                exact Nat.cast_injective heq'
            have hfin := ((hC₀.finite_incidentColorNeighbors ⟨u, huv⟩ n).image Subtype.val).insert v
            have hle := (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_insert_le _ _)
            have himg := (Set.ncard_image_le (f := Subtype.val)
              (hC₀.finite_incidentColorNeighbors ⟨u, huv⟩ n)).trans_lt hlt
            omega
          · have hsub : C.incidentColorNeighbors u (Int.negSucc m) ⊆ ({v} : Set V) := by
              intro y hy
              obtain ⟨hadj, heq⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hy
              by_cases hyv : y = v
              · exact hyv
              · rw [hget_old huv hyv hadj] at heq; simp at heq
            exact ((Set.ncard_le_ncard hsub (Set.finite_singleton v)).trans (by simp)).trans hk1
        · have hsub : C.incidentColorNeighbors u c ⊆
              Subtype.val '' (match c with
                | Int.ofNat n => C₀.incidentColorNeighbors ⟨u, huv⟩ n
                | Int.negSucc _ => ∅) := by
            intro y hy
            obtain ⟨hadj, heq⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hy
            rcases eq_or_ne y v with rfl | hyv
            · rw [hget_uv] at heq; exact False.elim (hc heq.symm)
            · rw [hget_old huv hyv hadj] at heq
              cases c with
              | ofNat n =>
                refine ⟨⟨y, hyv⟩, EdgeLabeling.mem_incidentColorNeighbors_iff.mpr
                  ⟨hadj, Nat.cast_injective heq⟩, rfl⟩
              | negSucc _ => simp at heq
          have hfin : (Subtype.val '' (match c with
              | Int.ofNat n => C₀.incidentColorNeighbors ⟨u, huv⟩ n
              | Int.negSucc _ => ∅)).Finite := by
            cases c with
            | ofNat n => exact (hC₀.finite_incidentColorNeighbors ⟨u, huv⟩ n).image _
            | negSucc _ => simp
          exact (Set.ncard_le_ncard hsub hfin).trans (hother_le huv)
      · by_cases hxw : x = w
        · rw [hxw]
          by_cases hc : c = cw
          · rw [hc]
            rcases cw with n | m
            · have hlt := hmult_w n rfl
              have hsub : C.incidentColorNeighbors w (Int.ofNat n) ⊆
                  insert v (Subtype.val '' C₀.incidentColorNeighbors ⟨w, hwv⟩ n) := by
                intro y hy
                obtain ⟨hadj, heq⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hy
                by_cases hyv : y = v
                · exact Or.inl hyv
                · right
                  refine ⟨⟨y, hyv⟩, EdgeLabeling.mem_incidentColorNeighbors_iff.mpr ⟨hadj, ?_⟩, rfl⟩
                  have heq' : (C₀.get ⟨w, hwv⟩ ⟨y, hyv⟩ hadj : ℤ) = (n : ℤ) := by
                    rw [← hget_old hwv hyv hadj, heq]; rfl
                  exact Nat.cast_injective heq'
              have hfin :=
                ((hC₀.finite_incidentColorNeighbors ⟨w, hwv⟩ n).image Subtype.val).insert v
              have hle := (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_insert_le _ _)
              have himg := (Set.ncard_image_le (f := Subtype.val)
                (hC₀.finite_incidentColorNeighbors ⟨w, hwv⟩ n)).trans_lt hlt
              omega
            · have hsub : C.incidentColorNeighbors w (Int.negSucc m) ⊆ ({v} : Set V) := by
                intro y hy
                obtain ⟨hadj, heq⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hy
                by_cases hyv : y = v
                · exact hyv
                · rw [hget_old hwv hyv hadj] at heq; simp at heq
              exact ((Set.ncard_le_ncard hsub (Set.finite_singleton v)).trans (by simp)).trans hk1
          · have hsub : C.incidentColorNeighbors w c ⊆
                Subtype.val '' (match c with
                  | Int.ofNat n => C₀.incidentColorNeighbors ⟨w, hwv⟩ n
                  | Int.negSucc _ => ∅) := by
              intro y hy
              obtain ⟨hadj, heq⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hy
              rcases eq_or_ne y v with rfl | hyv
              · rw [hget_wv] at heq; exact False.elim (hc heq.symm)
              · rw [hget_old hwv hyv hadj] at heq
                cases c with
                | ofNat n =>
                  refine ⟨⟨y, hyv⟩, EdgeLabeling.mem_incidentColorNeighbors_iff.mpr
                    ⟨hadj, Nat.cast_injective heq⟩, rfl⟩
                | negSucc _ => simp at heq
            have hfin : (Subtype.val '' (match c with
                | Int.ofNat n => C₀.incidentColorNeighbors ⟨w, hwv⟩ n
                | Int.negSucc _ => ∅)).Finite := by
              cases c with
              | ofNat n => exact (hC₀.finite_incidentColorNeighbors ⟨w, hwv⟩ n).image _
              | negSucc _ => simp
            exact (Set.ncard_le_ncard hsub hfin).trans (hother_le hwv)
        · have hsub : C.incidentColorNeighbors x c ⊆
              Subtype.val '' (match c with
                | Int.ofNat n => C₀.incidentColorNeighbors ⟨x, hx⟩ n
                | Int.negSucc _ => ∅) := by
            intro y hy
            obtain ⟨hadj, heq⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hy
            have hyv : y ≠ v := fun heq' ↦ by
              subst heq'
              rcases honly x hadj.symm with rfl | rfl
              · exact hxu rfl
              · exact hxw rfl
            rw [hget_old hx hyv hadj] at heq
            cases c with
            | ofNat n =>
              refine ⟨⟨y, hyv⟩, EdgeLabeling.mem_incidentColorNeighbors_iff.mpr
                ⟨hadj, Nat.cast_injective heq⟩, rfl⟩
            | negSucc _ => simp at heq
          have hfin : (Subtype.val '' (match c with
              | Int.ofNat n => C₀.incidentColorNeighbors ⟨x, hx⟩ n
              | Int.negSucc _ => ∅)).Finite := by
            cases c with
            | ofNat n => exact (hC₀.finite_incidentColorNeighbors ⟨x, hx⟩ n).image _
            | negSucc _ => simp
          exact (Set.ncard_le_ncard hsub hfin).trans (hother_le hx)

/-- Inserting `c ∈ {y - 1, y, y + 1}` into an order-connected integer set `S` containing `y`
preserves `Set.OrdConnected`. -/
lemma ordConnected_insert_of_mem_step {S : Set ℤ} (hS : Set.OrdConnected S) {y c : ℤ}
    (hy : y ∈ S) (hc : c = y - 1 ∨ c = y ∨ c = y + 1) :
    Set.OrdConnected (insert c S) := by
  rw [Set.ordConnected_def]
  intro a ha b hb z ⟨hza, hzb⟩
  rcases ha with rfl | ha <;> rcases hb with hcb | hb
  · exact Or.inl (by omega)
  · by_cases hza_eq : z = a
    · exact Or.inl hza_eq
    · exact Or.inr (hS.out hy hb ⟨by rcases hc with rfl | rfl | rfl <;> omega, hzb⟩)
  · by_cases hzb_eq : z = b
    · exact Or.inl (hzb_eq.trans hcb)
    · exact Or.inr (hS.out ha hy ⟨hza, by subst hcb; rcases hc with rfl | rfl | rfl <;> omega⟩)
  · exact Or.inr (hS.out ha hb ⟨hza, hzb⟩)

/-- Multiplicity of an integer color `c : ℤ` among edges incident with `v` under an `ℕ`-valued
edge labeling `C` (`0` for negative integers). -/
noncomputable def intColorMult {V : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling ℕ) (v : V) (c : ℤ) : ℕ :=
  match c with
  | Int.ofNat n => (C.incidentColorNeighbors v n).ncard
  | Int.negSucc _ => 0

@[simp]
lemma intColorMult_natCast {V : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling ℕ) (v : V) (n : ℕ) :
    intColorMult C v (n : ℤ) = (C.incidentColorNeighbors v n).ncard := by
  unfold intColorMult
  rfl

lemma ncard_lt_of_intColorMult_lt {V : Type*} {G : SimpleGraph V}
    {C : G.EdgeLabeling ℕ} {v : V} {c : ℤ} {k : ℕ} (h : intColorMult C v c < k) :
    ∀ n : ℕ, c = (n : ℤ) → (C.incidentColorNeighbors v n).ncard < k := by
  intro n hn
  subst hn
  exact h

lemma mem_image_incidentColorSet_of_pos_intColorMult {V : Type*} [Finite V] {G : SimpleGraph V}
    {C : G.EdgeLabeling ℕ} {v : V} {c : ℤ} (h : 0 < intColorMult C v c) :
    c ∈ Nat.cast '' C.incidentColorSet v := by
  cases c with
  | ofNat n =>
    change 0 < (C.incidentColorNeighbors v n).ncard at h
    obtain ⟨u, hu⟩ := (Set.ncard_pos (C.finite_incidentColorNeighbors_of_finite v n)).mp h
    obtain ⟨hadj, heq⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hu
    exact ⟨n, ⟨u, hadj, heq⟩, rfl⟩
  | negSucc m =>
    change 0 < 0 at h
    omega

/-- Over any finite set of integer colors `T : Finset ℤ`, the sum of `intColorMult C v c` is at
most `G.degree v`. -/
lemma sum_intColorMult_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : G.EdgeLabeling ℕ) (v : V) (T : Finset ℤ) :
    ∑ c ∈ T, intColorMult C v c ≤ G.degree v := by
  classical
  let f : G.neighborFinset v → ℤ := fun u ↦
    (C.get v u.1 ((G.mem_neighborFinset v u.1).mp u.2) : ℤ)
  have hterm : ∀ c : ℤ,
      intColorMult C v c = (Finset.univ.filter fun u : G.neighborFinset v ↦ f u = c).card := by
    intro c
    cases c with
    | ofNat n =>
      change (C.incidentColorNeighbors v n).ncard = _
      have himg : C.incidentColorNeighbors v n =
          Subtype.val '' ((Finset.univ.filter fun u : G.neighborFinset v ↦ f u = (n : ℤ)) :
            Set (G.neighborFinset v)) := by
        ext u
        simp only [EdgeLabeling.mem_incidentColorNeighbors_iff, Set.mem_image, Finset.mem_coe,
          Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists, mem_neighborFinset, f]
        refine ⟨fun ⟨hadj, heq⟩ ↦ ⟨u, hadj, by exact_mod_cast heq, rfl⟩,
          fun ⟨w, hadj, heq, hwu⟩ ↦ ?_⟩
        subst hwu
        exact ⟨hadj, Nat.cast_injective heq⟩
      rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
      rfl
    | negSucc m =>
      change 0 = _
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ heq
      dsimp only [f] at heq
      omega
  calc
    ∑ c ∈ T, intColorMult C v c
        = ∑ c ∈ T, (Finset.univ.filter fun u : G.neighborFinset v ↦ f u = c).card :=
          Finset.sum_congr rfl fun c _ ↦ hterm c
    _ = ∑ u : G.neighborFinset v, ∑ c ∈ T, (if f u = c then 1 else 0) := by
          simp only [Finset.card_filter]
          exact Finset.sum_comm
    _ = ∑ u : G.neighborFinset v, (if f u ∈ T then 1 else 0) :=
          Finset.sum_congr rfl fun u _ ↦ by simp [eq_comm]
    _ ≤ ∑ u : G.neighborFinset v, 1 :=
          Finset.sum_le_sum fun u _ ↦ by split_ifs <;> omega
    _ = G.degree v := by simp [G.card_neighborFinset_eq_degree]

end IntExtension

end Papers.arxiv_2312_14881
