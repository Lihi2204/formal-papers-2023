module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Trygub, "Full Characterization of
   Color Degree Sequences in Complete Graphs Without Tricolored Triangles", arXiv:2304.14579,
   https://arxiv.org/abs/2304.14579. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.GallaiColoring
public import PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Papers.arxiv_2304_14579.Setup
import PaperLib.Combinatorics.Digraph.Tournament
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Positivity
import Papers.arxiv_2304_14579.MainInequality

/-!
# Maximum Color-Degree Lemma and Necessity (`arXiv:2304.14579`)

Formalizes Section 4 of Anton Trygub's paper *Full Characterization of Color Degree Sequences in
Complete Graphs Without Tricolored Triangles* (`arXiv:2304.14579`): the complete characterization
of color degrees when one vertex attains maximum color degree `n - 1` (Lemma 4.1) and the
necessity direction of the main characterization (Theorem 1.3).

## Main declarations

- `Papers.arxiv_2304_14579.colorDegree_perm_of_exists_eq_card_sub_one` (Lemma 4.1)
- `Papers.arxiv_2304_14579.exists_ne_colorDegree_eq_card_sub_one` (second maximum-degree vertex)
- `Papers.arxiv_2304_14579.tail_sum_inv_two_pow_ge_one` (Theorem 1.3, integer exponent)
- `Papers.arxiv_2304_14579.tail_sum_inv_two_pow_nat_ge_one` (Theorem 1.3, `ℕ` exponent)

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.14579v1`):
- Lemma 4.1 (L345–L358): `colorDegree_perm_of_exists_eq_card_sub_one`
- Theorem 1.3 (L219–L226, proof L360–L379): `tail_sum_inv_two_pow_ge_one`
-/

public section

namespace Papers.arxiv_2304_14579

open SimpleGraph

section MaxCase

/-- **Maximum Color-Degree Lemma** (Lemma 4.1): if a Gallai coloring of `Kₙ` (`n ≥ 2`) has a
vertex of color degree `n - 1`, then the color degrees of the vertices are
`1, 2, ..., n - 2, n - 1, n - 1` in some order, i.e., there exists a bijection `e : Fin n ≃ V`
with `C.colorDegree (e i) = min (i.1 + 1) (n - 1)` for all `i`. -/
theorem colorDegree_perm_of_exists_eq_card_sub_one {V K : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) {C : TopEdgeLabeling V K} (hC : C.IsGallaiColoring)
    (hmax : ∃ v₀ : V, C.colorDegree v₀ = Fintype.card V - 1) :
    ∃ e : Fin (Fintype.card V) ≃ V, ∀ i : Fin (Fintype.card V),
      C.colorDegree (e i) = min (i.1 + 1) (Fintype.card V - 1) := by
  classical
  obtain ⟨v₀, hv₀⟩ := hmax
  let V' := {x : V // x ≠ v₀}
  have hcardV' : Fintype.card V' = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  let col : V' → K := fun x ↦ C.get x.1 v₀ x.2
  have hrange : (Finset.univ.image col : Set K) = C.incidentColorSet v₀ := by
    ext c
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
      EdgeLabeling.mem_incidentColorSet_iff, top_adj]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2.symm, EdgeLabeling.get_comm x.1 v₀ x.2.symm⟩
    · rintro ⟨u, huv, rfl⟩
      exact ⟨⟨u, huv.symm⟩, EdgeLabeling.get_comm v₀ u huv.symm⟩
  have hinj_col : Function.Injective col := by
    have hcard_img : (Finset.univ.image col).card = (Finset.univ : Finset V').card := by
      rw [← Set.ncard_coe_finset, hrange, ← EdgeLabeling.colorDegree_def, hv₀,
        Finset.card_univ, hcardV']
    have hinjOn := Finset.card_image_iff.mp hcard_img
    intro x y hxy
    exact hinjOn (Finset.mem_univ x) (Finset.mem_univ y) hxy
  have hedge_or : ∀ (x y : V') (hxy : x.1 ≠ y.1),
      C.get x.1 y.1 hxy = col x ∨ C.get x.1 y.1 hxy = col y := by
    intro x y hxy
    have htri := TopEdgeLabeling.isGallaiColoring_iff.mp hC hxy y.2 x.2.symm
    rw [EdgeLabeling.get_comm x.1 v₀ x.2.symm] at htri
    rcases htri with h | h | h
    · exact Or.inr h
    · exact absurd (hinj_col h.symm) (fun heq ↦ hxy (congrArg Subtype.val heq))
    · exact Or.inl h.symm
  let D : Digraph V' := ⟨fun x y ↦ ∃ hxy : x.1 ≠ y.1, C.get x.1 y.1 hxy = col x⟩
  have hD : D.IsTournament := by
    rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨fun x ⟨h, _⟩ ↦ h rfl, fun x y hxy ↦ ?_⟩
    have hxy' : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hxy
    constructor
    · rintro ⟨_, h1⟩ ⟨_, h2⟩
      rw [EdgeLabeling.get_comm x.1 y.1 hxy'.symm] at h2
      exact hxy (hinj_col (h1.symm.trans h2))
    · intro hnot
      refine ⟨hxy', ?_⟩
      rcases hedge_or x y hxy' with h | h
      · exact h
      · exfalso
        exact hnot ⟨hxy'.symm, (EdgeLabeling.get_comm x.1 y.1 hxy'.symm).trans h⟩
  have htrans : IsTrans V' D.Adj := by
    refine ⟨fun x y z hxy hyz ↦ ?_⟩
    rcases hxy with ⟨hxy', hcxy⟩
    rcases hyz with ⟨hyz', hcyz⟩
    have hxz : x ≠ z := by
      intro h
      subst h
      have hcyx : C.get x.1 y.1 hxy' = col y :=
        (EdgeLabeling.get_comm y.1 x.1 hxy').trans hcyz
      exact hxy' (congrArg Subtype.val (hinj_col (hcxy.symm.trans hcyx)))
    have hxz' : x.1 ≠ z.1 := Subtype.coe_ne_coe.mpr hxz
    rcases hD.adj_or_adj hxz with hdir | hrev
    · exact hdir
    · rcases hrev with ⟨_, hczx⟩
      exfalso
      have htri := TopEdgeLabeling.isGallaiColoring_iff.mp hC hxy' hyz' hxz'.symm
      rw [hcxy, hcyz, hczx] at htri
      rcases htri with h | h | h
      · exact hxy' (congrArg Subtype.val (hinj_col h))
      · exact hyz' (congrArg Subtype.val (hinj_col h))
      · exact hxz'.symm (congrArg Subtype.val (hinj_col h))
  let lin : LinearOrder V' := hD.toLinearOrder htrans
  let e' : Fin (Fintype.card V - 1) ≃o V' :=
    @Fintype.orderIsoFinOfCardEq V' lin _ _ hcardV'
  have hlt_col : ∀ {a b : Fin (Fintype.card V - 1)} (hab : a < b),
      C.get (e' a).1 (e' b).1 (Subtype.coe_ne_coe.mpr (e'.injective.ne hab.ne)) = col (e' a) := by
    intro a b hab
    have hlt : @LT.lt V' lin.toLT (e' a) (e' b) := e'.strictMono hab
    have hadj : D.Adj (e' a) (e' b) := (hD.toLinearOrder_lt htrans (e' a) (e' b)).mp hlt
    rcases hadj with ⟨_, hcol⟩
    exact hcol
  have hdeg_e' : ∀ b : Fin (Fintype.card V - 1), C.colorDegree (e' b).1 = b.1 + 1 := by
    intro b
    have hset : C.incidentColorSet (e' b).1 =
        ((Finset.Iic b).image (fun a ↦ col (e' a)) : Set K) := by
      ext c
      simp only [EdgeLabeling.mem_incidentColorSet_iff, top_adj, Finset.coe_image,
        Set.mem_image, Finset.mem_coe, Finset.mem_Iic]
      constructor
      · rintro ⟨w, hw, rfl⟩
        by_cases hwv : w = v₀
        · subst hwv
          exact ⟨b, le_refl b, rfl⟩
        · let a := e'.symm ⟨w, hwv⟩
          have ha_eq : (e' a).1 = w := congrArg Subtype.val (e'.apply_symm_apply ⟨w, hwv⟩)
          have hba : b ≠ a := fun h ↦ hw (by rw [← ha_eq, ← h])
          rcases lt_or_gt_of_ne hba with hlt | hgt
          · refine ⟨b, le_refl b, ?_⟩
            have hget := hlt_col hlt
            have hEq : C.get (e' b).1 w hw = C.get (e' b).1 (e' a).1
                (Subtype.coe_ne_coe.mpr (e'.injective.ne hlt.ne)) := by
              congr 1; exact ha_eq.symm
            exact (hEq.trans hget).symm
          · refine ⟨a, hgt.le, ?_⟩
            have hget := hlt_col hgt
            have hEq : C.get (e' b).1 w hw = C.get (e' a).1 (e' b).1
                (Subtype.coe_ne_coe.mpr (e'.injective.ne hgt.ne)) := by
              rw [EdgeLabeling.get_comm w (e' b).1 hw]
              congr 1; exact ha_eq.symm
            exact (hEq.trans hget).symm
      · rintro ⟨a, hab, rfl⟩
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact ⟨v₀, (e' a).2, rfl⟩
        · refine ⟨(e' a).1, Subtype.coe_ne_coe.mpr (e'.injective.ne hlt.ne'), ?_⟩
          rw [EdgeLabeling.get_comm (e' a).1 (e' b).1]
          exact hlt_col hlt
    rw [EdgeLabeling.colorDegree_def, hset, Set.ncard_coe_finset,
      Finset.card_image_of_injective _ (fun a₁ a₂ h ↦ e'.injective (hinj_col h))]
    simp [Fin.card_Iic]
  let n := Fintype.card V
  let toFun : Fin n → V := fun i ↦
    if h : i.1 < n - 1 then (e' ⟨i.1, h⟩).1 else v₀
  let invFun : V → Fin n := fun v ↦
    if h : v = v₀ then ⟨n - 1, by omega⟩
    else ⟨(e'.symm ⟨v, h⟩).1, by have := (e'.symm ⟨v, h⟩).2; omega⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro i
    by_cases h : i.1 < n - 1
    · have hne : (e' ⟨i.1, h⟩).1 ≠ v₀ := (e' ⟨i.1, h⟩).2
      simp only [toFun, invFun, dite_eq_left, h, dite_eq_right, hne, not_false_eq_true,
        Subtype.coe_eta, OrderIso.symm_apply_apply]
    · have hi : i.1 = n - 1 := by omega
      simp only [toFun, invFun, dite_eq_right, h, not_false_eq_true, dite_eq_left]
      exact Fin.ext hi.symm
  have hright : Function.RightInverse invFun toFun := by
    intro v
    by_cases h : v = v₀
    · subst h
      simp [invFun, toFun]
    · have hlt : (e'.symm ⟨v, h⟩).1 < n - 1 := (e'.symm ⟨v, h⟩).2
      simp only [invFun, toFun, dite_eq_right, h, not_false_eq_true, dite_eq_left, hlt,
        Fin.eta, OrderIso.apply_symm_apply]
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun i ↦ ?_⟩
  change C.colorDegree (toFun i) = min (i.1 + 1) (n - 1)
  by_cases h : i.1 < n - 1
  · simp only [toFun, dite_eq_left, h]
    rw [hdeg_e' ⟨i.1, h⟩]
    dsimp only
    omega
  · simp only [toFun, dite_eq_right, h, not_false_eq_true]
    rw [hv₀]
    omega

/-- Corollary of Lemma 4.1: in a Gallai coloring of `Kₙ` (`n ≥ 2`), if vertex `v₀` has color
degree `n - 1`, then there is another vertex `v₁ ≠ v₀` that also has color degree `n - 1`. -/
theorem exists_ne_colorDegree_eq_card_sub_one {V K : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) {C : TopEdgeLabeling V K} (hC : C.IsGallaiColoring)
    {v₀ : V} (hv₀ : C.colorDegree v₀ = Fintype.card V - 1) :
    ∃ v₁ : V, v₁ ≠ v₀ ∧ C.colorDegree v₁ = Fintype.card V - 1 := by
  obtain ⟨e, he⟩ := colorDegree_perm_of_exists_eq_card_sub_one hcard hC ⟨v₀, hv₀⟩
  let i₁ : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
  let i₂ : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  have h12 : i₁ ≠ i₂ := by
    intro h
    have := congrArg Fin.val h
    simp only [i₁, i₂] at this
    omega
  have hd1 : C.colorDegree (e i₁) = Fintype.card V - 1 := by
    rw [he i₁]
    simp only [i₁]
    omega
  have hd2 : C.colorDegree (e i₂) = Fintype.card V - 1 := by
    rw [he i₂]
    simp only [i₂]
    omega
  by_cases h : e i₁ = v₀
  · refine ⟨e i₂, fun h2 ↦ h12 (e.injective (h.trans h2.symm)), hd2⟩
  · exact ⟨e i₁, h, hd1⟩

end MaxCase

section Necessity

private lemma cross_colors_ncard_le {n : ℕ} {K : Type*}
    {C : TopEdgeLabeling (Fin n) K} (hC : C.IsGallaiColoring)
    (hmono : Monotone C.colorDegree) {k i : Fin n} (hk : 0 < k.1) (hki : k ≤ i) :
    ({c : K | ∃ j : Fin n, ∃ hjk : j < k,
      C.get i j (ne_of_gt (lt_of_lt_of_le hjk hki)) = c}).ncard ≤
      prevDegree C.colorDegree k := by
  classical
  let S : Set K := {c : K | ∃ j : Fin n, ∃ hjk : j < k,
    C.get i j (ne_of_gt (lt_of_lt_of_le hjk hki)) = c}
  have hS_sub : S ⊆ C.incidentColorSet i := by
    rintro c ⟨j, hjk, rfl⟩
    exact EdgeLabeling.mem_incidentColorSet_of_adj (ne_of_gt (lt_of_lt_of_le hjk hki))
  have hS_fin : S.Finite := (C.finite_incidentColorSet_of_finite i).subset hS_sub
  by_cases hS_ne : S.Nonempty
  · let SF : Finset K := hS_fin.toFinset
    have hcardSF : SF.card = S.ncard := by
      rw [← Set.ncard_coe_finset, hS_fin.coe_toFinset]
    have hchoose : ∀ c ∈ SF, ∃ j : Fin n, ∃ hjk : j < k,
        C.get i j (ne_of_gt (lt_of_lt_of_le hjk hki)) = c := fun c hc ↦
      hS_fin.mem_toFinset.mp hc
    let v : K → Fin n := fun c ↦
      if hc : c ∈ SF then (hchoose c hc).choose else i
    have hv_lt : ∀ c (hc : c ∈ SF), v c < k := fun c hc ↦ by
      simp only [v, dite_eq_left, hc]
      exact (hchoose c hc).choose_spec.1
    have hv_col : ∀ c (hc : c ∈ SF),
        C.get i (v c) (ne_of_gt (lt_of_lt_of_le (hv_lt c hc) hki)) = c := fun c hc ↦ by
      have hspec := (hchoose c hc).choose_spec.2
      have hv_eq : v c = (hchoose c hc).choose := by simp only [v, dite_eq_left, hc]
      convert hspec using 2
    have hv_inj : Set.InjOn v (SF : Set K) := by
      intro c₁ hc₁ c₂ hc₂ heq
      have h1 := hv_col c₁ hc₁
      have h2 := hv_col c₂ hc₂
      rw [← h1, ← h2]
      congr 1
    let U : Finset (Fin n) := insert i (SF.image v)
    have hi_notin : i ∉ SF.image v := by
      intro hi_mem
      rcases Finset.mem_image.mp hi_mem with ⟨c, hc, hvc⟩
      exact absurd (lt_of_lt_of_le (hv_lt c hc) hki) (by rw [hvc]; exact lt_irrefl i)
    have hcardU : Fintype.card U = SF.card + 1 := by
      rw [Fintype.card_coe, Finset.card_insert_of_notMem hi_notin,
        Finset.card_image_of_injOn hv_inj]
    have hSF_pos : 1 ≤ SF.card := by
      rw [hcardSF]
      exact (Set.ncard_pos hS_fin).mpr hS_ne
    let C_U : TopEdgeLabeling U K := C.pullback (Function.Embedding.subtype _)
    have hC_U : C_U.IsGallaiColoring := hC.pullback _
    let iU : U := ⟨i, Finset.mem_insert_self i _⟩
    have hiU_set : C_U.incidentColorSet iU = (SF : Set K) := by
      ext c
      simp only [EdgeLabeling.mem_incidentColorSet_iff, top_adj, Finset.mem_coe]
      constructor
      · rintro ⟨⟨u1, hu2⟩, hu, rfl⟩
        have hu_mem : u1 ∈ SF.image v :=
          (Finset.mem_insert.mp hu2).resolve_left (Subtype.coe_ne_coe.mpr hu.symm)
        rcases Finset.mem_image.mp hu_mem with ⟨c', hc', hvc'⟩
        subst hvc'
        have hEq : C_U.get iU ⟨v c', hu2⟩ hu = c' := hv_col c' hc'
        rw [hEq]
        exact hc'
      · intro hc
        have hvcU : v c ∈ U := Finset.mem_insert_of_mem (Finset.mem_image_of_mem v hc)
        have hne : iU ≠ ⟨v c, hvcU⟩ := fun h ↦
          ne_of_gt (lt_of_lt_of_le (hv_lt c hc) hki) (congrArg Subtype.val h)
        refine ⟨⟨v c, hvcU⟩, hne, ?_⟩
        exact hv_col c hc
    have hiU_deg : C_U.colorDegree iU = Fintype.card U - 1 := by
      rw [EdgeLabeling.colorDegree_def, hiU_set, Set.ncard_coe_finset, hcardU]
      omega
    obtain ⟨u, hu_ne, hu_deg⟩ :=
      exists_ne_colorDegree_eq_card_sub_one (by omega) hC_U hiU_deg
    have hu_img : u.1 ∈ SF.image v :=
      (Finset.mem_insert.mp u.2).resolve_left (Subtype.coe_ne_coe.mpr hu_ne)
    rcases Finset.mem_image.mp hu_img with ⟨c', hc', hvc'⟩
    have hu_lt : u.1 < k := hvc' ▸ hv_lt c' hc'
    cases n with
    | zero => exact k.elim0
    | succ m =>
      have hk_pos : k ≠ 0 := fun h ↦ by simp [h] at hk
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk_pos
      rw [prevDegree_succ]
      have hu_le : u.1 ≤ j.castSucc := by
        change u.1.1 ≤ j.1
        have : u.1.1 < j.1 + 1 := hu_lt
        omega
      have hpull : C_U.colorDegree u ≤ C.colorDegree u.1 :=
        C.colorDegree_pullback_hom_le
          ⟨Function.Embedding.subtype _, by simp⟩
          (C.finite_incidentColorSet_of_finite u.1)
      calc S.ncard = SF.card := hcardSF.symm
        _ = Fintype.card U - 1 := by omega
        _ = C_U.colorDegree u := hu_deg.symm
        _ ≤ C.colorDegree u.1 := hpull
        _ ≤ C.colorDegree j.castSucc := hmono hu_le
  · change S.ncard ≤ prevDegree C.colorDegree k
    rw [Set.not_nonempty_iff_eq_empty.mp hS_ne, Set.ncard_empty]
    exact Nat.zero_le _

/-- **Necessity of the Color-Degree Characterization** (Theorem 1.3, `ℕ`-exponent form): if
`d(0) ≤ d(1) ≤ ⋯ ≤ d(n - 1)` is the sorted color degree sequence of a Gallai coloring of `Kₙ`,
then for every `k : Fin n`,
`∑ i ∈ Finset.Ici k, 1 / 2 ^ (d i - prevDegree d k) ≥ 1`. -/
theorem tail_sum_inv_two_pow_nat_ge_one {n : ℕ} {K : Type*}
    {C : TopEdgeLabeling (Fin n) K} (hC : C.IsGallaiColoring)
    (hmono : Monotone C.colorDegree) (k : Fin n) :
    (1 : ℝ) ≤ ∑ i ∈ Finset.Ici k,
      (1 : ℝ) / (2 : ℝ) ^ (C.colorDegree i - prevDegree C.colorDegree k) := by
  classical
  by_cases hk0 : k.1 = 0
  · cases n with
    | zero => exact k.elim0
    | succ m =>
      have hk_eq : k = 0 := Fin.ext hk0
      subst hk_eq
      have hIci : Finset.Ici (0 : Fin (m + 1)) = Finset.univ := by
        ext i
        simp
      rw [hIci]
      simpa only [prevDegree_zero, Nat.sub_zero] using sum_inv_two_pow_colorDegree_ge_one hC
  · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero hk0
    let H := {i : Fin n // k ≤ i}
    let C_H : TopEdgeLabeling H K := C.pullback (Function.Embedding.subtype _)
    have hC_H : C_H.IsGallaiColoring := hC.pullback _
    have : Nonempty H := ⟨⟨k, le_refl k⟩⟩
    have hH_sum : (1 : ℝ) ≤ ∑ i : H, (1 : ℝ) / (2 : ℝ) ^ C_H.colorDegree i :=
      sum_inv_two_pow_colorDegree_ge_one hC_H
    have hdeg_bound : ∀ i : H,
        C.colorDegree i.1 - prevDegree C.colorDegree k ≤ C_H.colorDegree i := by
      intro i
      let S : Set K := {c : K | ∃ j : Fin n, ∃ hjk : j < k,
        C.get i.1 j (ne_of_gt (lt_of_lt_of_le hjk i.2)) = c}
      have hsub : C.incidentColorSet i.1 ⊆ C_H.incidentColorSet i ∪ S := by
        rintro c hc
        rcases EdgeLabeling.mem_incidentColorSet_iff.mp hc with ⟨j, hij, rfl⟩
        by_cases hkj : k ≤ j
        · left
          exact EdgeLabeling.mem_incidentColorSet_iff.mpr
            ⟨⟨j, hkj⟩, fun h ↦ hij (congrArg Subtype.val h), rfl⟩
        · right
          exact ⟨j, lt_of_not_ge hkj, rfl⟩
      have hS_fin : S.Finite := (C.finite_incidentColorSet_of_finite i.1).subset (by
        rintro c ⟨j, hjk, rfl⟩
        exact EdgeLabeling.mem_incidentColorSet_of_adj (ne_of_gt (lt_of_lt_of_le hjk i.2)))
      have hle_sum : C.colorDegree i.1 ≤ C_H.colorDegree i + S.ncard := by
        rw [EdgeLabeling.colorDegree_def, EdgeLabeling.colorDegree_def]
        calc (C.incidentColorSet i.1).ncard
            ≤ (C_H.incidentColorSet i ∪ S).ncard :=
              Set.ncard_le_ncard hsub ((C_H.finite_incidentColorSet_of_finite i).union hS_fin)
          _ ≤ (C_H.incidentColorSet i).ncard + S.ncard := Set.ncard_union_le _ _
      have hS_le : S.ncard ≤ prevDegree C.colorDegree k :=
        cross_colors_ncard_le hC hmono hk_pos i.2
      omega
    have hbij : ∑ i : H, (1 : ℝ) / (2 : ℝ) ^ (C.colorDegree i.1 - prevDegree C.colorDegree k) =
        ∑ i ∈ Finset.Ici k,
          (1 : ℝ) / (2 : ℝ) ^ (C.colorDegree i - prevDegree C.colorDegree k) := by
      refine Finset.sum_nbij (fun i : H ↦ i.1) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_Ici.mpr i.2
      · intro x _ y _ hxy; exact Subtype.ext hxy
      · intro i hi; exact ⟨⟨i, Finset.mem_Ici.mp hi⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [← hbij]
    refine hH_sum.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (hdeg_bound i)

/-- **Necessity of the Color-Degree Characterization** (Theorem 1.3): if
`d(0) ≤ d(1) ≤ ⋯ ≤ d(n - 1)` is the sorted color degree sequence of a Gallai coloring of `Kₙ`
(with `d(-1) = 0` via `prevDegree`), then for every `k : Fin n`,
`∑ i ∈ Finset.Ici k, 1 / 2 ^ ((d i : ℤ) - (prevDegree d k : ℤ)) ≥ 1`. -/
theorem tail_sum_inv_two_pow_ge_one {n : ℕ} {K : Type*}
    {C : TopEdgeLabeling (Fin n) K} (hC : C.IsGallaiColoring)
    (hmono : Monotone C.colorDegree) (k : Fin n) :
    (1 : ℝ) ≤ ∑ i ∈ Finset.Ici k,
      (1 : ℝ) / (2 : ℝ) ^ ((C.colorDegree i : ℤ) - (prevDegree C.colorDegree k : ℤ)) := by
  have h := tail_sum_inv_two_pow_nat_ge_one hC hmono k
  refine h.trans_eq (Finset.sum_congr rfl fun i hi ↦ ?_)
  have hle : prevDegree C.colorDegree k ≤ C.colorDegree i :=
    prevDegree_le_of_monotone hmono (Finset.mem_Ici.mp hi)
  congr 1
  rw [← zpow_natCast, Nat.cast_sub hle]

end Necessity

end Papers.arxiv_2304_14579
