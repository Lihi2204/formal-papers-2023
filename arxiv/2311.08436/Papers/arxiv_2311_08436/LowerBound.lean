module

/- Source paper attribution (adapted work):
   Adapted from: Ruth Raistrick, "Dependence of the coarse wiring profile on the choice of
   parameter", arXiv:2311.08436 (v1), https://arxiv.org/abs/2311.08436. Copyright (c) 2023 Ruth
   Raistrick, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author is implied.
-/

public import Papers.arxiv_2311_08436.Defs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Lower Bounds for `(f(n) - 1)`-Wirings

This module establishes the superpolynomial (double-exponential) volume lower bound for
coarse `(f(n) - 1)`-wirings from the component graph $X_n$ into $Y = \bigsqcup_{m=1}^\infty Y_m$,
and deduces the quadratic lower bound on the `(f(n) - 1)`-wiring profile $\mathrm{wir}^{f(n)-1}_{X
\to Y}(\mathrm{vol}_X(n))$ whenever $f(n) \ge 2$ (equivalently $n \ne 1$).

## Main declarations

- `Papers.arxiv_2311_08436.volume_ge_of_isCoarse_graphXn`,
  `Papers.arxiv_2311_08436.volume_ge_of_isCoarse_graphXn_of_ne_one`: every coarse
  `(f n - 1)`-wiring of `graphXn f n` into `graphY f` has volume at least
  `2 * twoExpTower (2 * n + 1) + 1`.
- `Papers.arxiv_2311_08436.minWiringVolume_graphXn_ge`: extended lower bound on
  `SimpleGraph.minWiringVolume (f n - 1) (graphXn f n) (graphY f)`.
- `Papers.arxiv_2311_08436.minWiringVolume_graphXn_le_wiringProfile_volX`: embedding of
  `graphXn f n` as a `volX f n`-vertex subgraph of `graphX f`.
- `Papers.arxiv_2311_08436.wiringProfile_pred_volX_ge_two_mul_add_one`,
  `Papers.arxiv_2311_08436.wiringProfile_pred_volX_ge_twoExpTower`,
  `Papers.arxiv_2311_08436.wiringProfile_pred_volX_ge_twoExpTower_of_ne_one`: lower
  bounds on `SimpleGraph.wiringProfile (f n - 1) (graphX f) (graphY f) (volX f n)`.
- `Papers.arxiv_2311_08436.ennreal_sq_div_volX_le_wiringProfile_pred`,
  `Papers.arxiv_2311_08436.ennreal_sq_div_volX_le_wiringProfile_pred_of_ne_one`,
  `Papers.arxiv_2311_08436.real_sq_div_volX_le_of_wiringProfile_pred_eq`,
  `Papers.arxiv_2311_08436.real_sq_div_volX_le_of_wiringProfile_pred_eq_of_ne_one`:
  quadratic lower bounds in `ℝ≥0∞` and `ℝ` matching
  $\mathrm{wir}^{f(n)-1}_{X \to Y}(\mathrm{vol}_X(n)) \ge
  (\mathrm{vol}_X(n) / (f(n)(f(n)+1)))^2$.

## Source correspondence

- `main.tex` (`arXiv:2311.08436v1`, Section 3, Lemma at
  lines 177–182): `volume_ge_of_isCoarse_graphXn`, `minWiringVolume_graphXn_ge`,
  `wiringProfile_pred_volX_ge_twoExpTower`, `ennreal_sq_div_volX_le_wiringProfile_pred`,
  `real_sq_div_volX_le_of_wiringProfile_pred_eq`.
-/

@[expose] public section

open scoped ENNReal
open SimpleGraph

namespace Papers.arxiv_2311_08436

section GirthAndDegree

private lemma cycle_two_neighbors_mem {V : Type*} {G : SimpleGraph V}
    {u₀ v : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) (hv : v ∈ c.support) :
    ∃ a b : V, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ a ∈ c.support ∧ b ∈ c.support := by
  classical
  let c' := c.rotate v hv
  have hc' : c'.IsCycle := hc.rotate hv
  refine ⟨c'.snd, c'.penultimate, hc'.snd_ne_penultimate, c'.adj_snd hc'.not_nil,
    (c'.adj_penultimate hc'.not_nil).symm, ?_, ?_⟩
  · rw [← c.mem_support_rotate_iff v hv]
    exact c'.getVert_mem_support 1
  · rw [← c.mem_support_rotate_iff v hv]
    exact c'.getVert_mem_support (c'.length - 1)

private lemma subdividedGridGraph_cycle_column_chain {w L : ℕ}
    {u₀ : Fin w × Fin (L * w + 1)} {c : (subdividedGridGraph w L).Walk u₀ u₀}
    (hc : c.IsCycle) (i : Fin w) {jMin : ℕ} (hdvd : L ∣ jMin)
    {hj0 : jMin < L * w + 1} (h0 : (i, ⟨jMin, hj0⟩) ∈ c.support)
    {hj1 : jMin + 1 < L * w + 1} (h1 : (i, ⟨jMin + 1, hj1⟩) ∈ c.support) :
    ∀ t ≤ L, ∃ ht : jMin + t < L * w + 1, (i, ⟨jMin + t, ht⟩) ∈ c.support := by
  classical
  intro t htL
  induction t with
  | zero => exact ⟨hj0, by simpa using h0⟩
  | succ t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · exact ⟨hj1, by simpa using h1⟩
    · obtain ⟨ht', hmem⟩ := ih (by omega)
      have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
      have hndvd : ¬ L ∣ (jMin + t) := fun hsum ↦
        absurd (Nat.le_of_dvd ht_pos ((Nat.dvd_add_right hdvd).mp hsum)) (by omega)
      obtain ⟨a, b, hab, hadja, hadjb, ha, hb⟩ := cycle_two_neighbors_mem hc hmem
      have hstep : ∀ u, (subdividedGridGraph w L).Adj (i, ⟨jMin + t, ht'⟩) u →
          (u.1 = i ∧ (u.2 : ℕ) = jMin + (t + 1)) ∨
            (u.1 = i ∧ (u.2 : ℕ) + 1 = jMin + t) := by
        intro u hadj
        rw [subdividedGridGraph_adj] at hadj
        rcases hadj with ⟨hi, hj | hj⟩ | ⟨_, hdvdu, _⟩
        · left; exact ⟨hi.symm, by dsimp only at hj; omega⟩
        · right; exact ⟨hi.symm, by dsimp only at hj; omega⟩
        · exact absurd hdvdu hndvd
      rcases hstep a hadja with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
      · exact ⟨ha2 ▸ a.2.isLt, by
          have hEq : (i, ⟨jMin + (t + 1), ha2 ▸ a.2.isLt⟩) = a :=
            Prod.ext ha1.symm (Fin.ext ha2.symm)
          rwa [hEq]⟩
      · rcases hstep b hadjb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
        · exact ⟨hb2 ▸ b.2.isLt, by
            have hEq : (i, ⟨jMin + (t + 1), hb2 ▸ b.2.isLt⟩) = b :=
              Prod.ext hb1.symm (Fin.ext hb2.symm)
            rwa [hEq]⟩
        · exfalso
          exact hab (Prod.ext (ha1.trans hb1.symm) (Fin.ext (by omega)))

private lemma subdividedGridGraph_cycle_card_ge {w L : ℕ}
    {u₀ : Fin w × Fin (L * w + 1)} {c : (subdividedGridGraph w L).Walk u₀ u₀}
    (hc : c.IsCycle) :
    2 * L + 2 ≤ c.support.toFinset.card := by
  classical
  let S := c.support.toFinset
  have hS : S.Nonempty := ⟨u₀, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨v₀, hv₀S, hjMin⟩ := S.exists_min_image (fun v ↦ (v.2 : ℕ)) hS
  let jMin := (v₀.2 : ℕ)
  let SMin := S.filter fun v ↦ (v.2 : ℕ) = jMin
  have hSMin : SMin.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨hv₀S, rfl⟩⟩
  obtain ⟨vL, hvL_SMin, hvL_min⟩ := SMin.exists_min_image (fun v ↦ (v.1 : ℕ)) hSMin
  obtain ⟨vR, hvR_SMin, hvR_max⟩ := SMin.exists_max_image (fun v ↦ (v.1 : ℕ)) hSMin
  have hvL_S : vL ∈ S := (Finset.mem_filter.mp hvL_SMin).1
  have hvL_j : (vL.2 : ℕ) = jMin := (Finset.mem_filter.mp hvL_SMin).2
  have hvR_S : vR ∈ S := (Finset.mem_filter.mp hvR_SMin).1
  have hvR_j : (vR.2 : ℕ) = jMin := (Finset.mem_filter.mp hvR_SMin).2
  have hvL_step : ∀ u ∈ S, (subdividedGridGraph w L).Adj vL u →
      (u.1 = vL.1 ∧ (u.2 : ℕ) = jMin + 1) ∨
        (L ∣ jMin ∧ (u.1 : ℕ) = (vL.1 : ℕ) + 1 ∧ (u.2 : ℕ) = jMin) := by
    intro u huS hadj
    have hu_ge : jMin ≤ (u.2 : ℕ) := hjMin u huS
    rw [subdividedGridGraph_adj] at hadj
    rcases hadj with ⟨hi, hj | hj⟩ | ⟨hj, hdvdu, hi | hi⟩
    · left; exact ⟨hi.symm, by omega⟩
    · exfalso; omega
    · right; exact ⟨hvL_j ▸ hdvdu, by omega, by omega⟩
    · exfalso
      have hu_col := hvL_min u (Finset.mem_filter.mpr ⟨huS, by omega⟩)
      omega
  obtain ⟨a, b, hab, hadja, hadjb, ha, hb⟩ :=
    cycle_two_neighbors_mem hc (List.mem_toFinset.mp hvL_S)
  have haS : a ∈ S := List.mem_toFinset.mpr ha
  have hbS : b ∈ S := List.mem_toFinset.mpr hb
  have hL_data : L ∣ jMin ∧ (∃ hj1 : jMin + 1 < L * w + 1,
      (vL.1, ⟨jMin + 1, hj1⟩) ∈ c.support) ∧ vL.1 ≠ vR.1 := by
    rcases hvL_step a haS hadja with ⟨ha1, ha2⟩ | ⟨hdvd, ha1, ha2⟩
    · rcases hvL_step b hbS hadjb with ⟨hb1, hb2⟩ | ⟨hdvd, hb1, hb2⟩
      · exact absurd (Prod.ext (ha1.trans hb1.symm) (Fin.ext (by omega))) hab
      · have hle := hvR_max b (Finset.mem_filter.mpr ⟨hbS, hb2⟩)
        have hEq : (vL.1, ⟨jMin + 1, ha2 ▸ a.2.isLt⟩) = a :=
          Prod.ext ha1.symm (Fin.ext ha2.symm)
        exact ⟨hdvd, ⟨ha2 ▸ a.2.isLt, by rwa [hEq]⟩,
          fun h ↦ by have := congrArg Fin.val h; omega⟩
    · rcases hvL_step b hbS hadjb with ⟨hb1, hb2⟩ | ⟨_, hb1, hb2⟩
      · have hle := hvR_max a (Finset.mem_filter.mpr ⟨haS, ha2⟩)
        have hEq : (vL.1, ⟨jMin + 1, hb2 ▸ b.2.isLt⟩) = b :=
          Prod.ext hb1.symm (Fin.ext hb2.symm)
        exact ⟨hdvd, ⟨hb2 ▸ b.2.isLt, by rwa [hEq]⟩,
          fun h ↦ by have := congrArg Fin.val h; omega⟩
      · exact absurd (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))) hab
  obtain ⟨hdvd, ⟨_, hL1_mem⟩, hLR_ne⟩ := hL_data
  have hvR_step : ∀ u ∈ S, (subdividedGridGraph w L).Adj vR u →
      (u.1 = vR.1 ∧ (u.2 : ℕ) = jMin + 1) ∨
        ((u.1 : ℕ) + 1 = (vR.1 : ℕ) ∧ (u.2 : ℕ) = jMin) := by
    intro u huS hadj
    have hu_ge : jMin ≤ (u.2 : ℕ) := hjMin u huS
    rw [subdividedGridGraph_adj] at hadj
    rcases hadj with ⟨hi, hj | hj⟩ | ⟨hj, _, hi | hi⟩
    · left; exact ⟨hi.symm, by omega⟩
    · exfalso; omega
    · exfalso
      have hu_col := hvR_max u (Finset.mem_filter.mpr ⟨huS, by omega⟩)
      omega
    · right; exact ⟨by omega, by omega⟩
  obtain ⟨a', b', hab', hadja', hadjb', ha', hb'⟩ :=
    cycle_two_neighbors_mem hc (List.mem_toFinset.mp hvR_S)
  have hR1_data : ∃ hj1R : jMin + 1 < L * w + 1, (vR.1, ⟨jMin + 1, hj1R⟩) ∈ c.support := by
    rcases hvR_step a' (List.mem_toFinset.mpr ha') hadja' with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
    · exact ⟨ha2 ▸ a'.2.isLt, by
        have hEq : (vR.1, ⟨jMin + 1, ha2 ▸ a'.2.isLt⟩) = a' :=
          Prod.ext ha1.symm (Fin.ext ha2.symm)
        rwa [hEq]⟩
    · rcases hvR_step b' (List.mem_toFinset.mpr hb') hadjb' with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
      · exact ⟨hb2 ▸ b'.2.isLt, by
          have hEq : (vR.1, ⟨jMin + 1, hb2 ▸ b'.2.isLt⟩) = b' :=
            Prod.ext hb1.symm (Fin.ext hb2.symm)
          rwa [hEq]⟩
      · exact absurd (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))) hab'
  obtain ⟨_, hR1_mem⟩ := hR1_data
  have hL0_mem : (vL.1, ⟨jMin, hvL_j ▸ vL.2.isLt⟩) ∈ c.support := by
    have hEq : (vL.1, ⟨jMin, hvL_j ▸ vL.2.isLt⟩) = vL := Prod.ext rfl (Fin.ext hvL_j.symm)
    rw [hEq]; exact List.mem_toFinset.mp hvL_S
  have hR0_mem : (vR.1, ⟨jMin, hvR_j ▸ vR.2.isLt⟩) ∈ c.support := by
    have hEq : (vR.1, ⟨jMin, hvR_j ▸ vR.2.isLt⟩) = vR := Prod.ext rfl (Fin.ext hvR_j.symm)
    rw [hEq]; exact List.mem_toFinset.mp hvR_S
  have hchainL := subdividedGridGraph_cycle_column_chain hc vL.1 hdvd hL0_mem hL1_mem
  have hchainR := subdividedGridGraph_cycle_column_chain hc vR.1 hdvd hR0_mem hR1_mem
  let fMap : Bool × Fin (L + 1) → S := fun p ↦
    match p.1 with
    | false =>
      let h := hchainL p.2.1 (Nat.lt_succ_iff.mp p.2.isLt)
      ⟨(vL.1, ⟨jMin + p.2.1, h.choose⟩), List.mem_toFinset.mpr h.choose_spec⟩
    | true =>
      let h := hchainR p.2.1 (Nat.lt_succ_iff.mp p.2.isLt)
      ⟨(vR.1, ⟨jMin + p.2.1, h.choose⟩), List.mem_toFinset.mpr h.choose_spec⟩
  have hfMap_inj : Function.Injective fMap := by
    rintro ⟨b₁, t₁⟩ ⟨b₂, t₂⟩ hEq
    have hval := congrArg Subtype.val hEq
    cases b₁ <;> cases b₂
    · have h2 := congrArg (Fin.val ∘ Prod.snd) hval
      dsimp only [fMap, Function.comp_apply] at h2
      exact congrArg (false, ·) (Fin.ext (by omega))
    · exact absurd (congrArg Prod.fst hval) hLR_ne
    · exact absurd (congrArg Prod.fst hval).symm hLR_ne
    · have h2 := congrArg (Fin.val ∘ Prod.snd) hval
      dsimp only [fMap, Function.comp_apply] at h2
      exact congrArg (true, ·) (Fin.ext (by omega))
  have hcard := Fintype.card_le_of_injective fMap hfMap_inj
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe] at hcard
  omega

private lemma subdividedGridGraph_hasMaxDegreeLE_four (w L : ℕ) :
    (subdividedGridGraph w L).HasMaxDegreeLE 4 := by
  classical
  rw [SimpleGraph.hasMaxDegreeLE_iff_degree_le]
  intro v
  let dir : Fin w × Fin (L * w + 1) → Fin 4 := fun u ↦
    if u.1 = v.1 ∧ (v.2 : ℕ) + 1 = (u.2 : ℕ) then 0
    else if u.1 = v.1 ∧ (u.2 : ℕ) + 1 = (v.2 : ℕ) then 1
    else if u.2 = v.2 ∧ (v.1 : ℕ) + 1 = (u.1 : ℕ) then 2
    else 3
  have hinj : Set.InjOn dir ((subdividedGridGraph w L).neighborFinset v : Set _) := by
    intro u₁ hu₁ u₂ hu₂ hdir
    rw [Finset.mem_coe, mem_neighborFinset, subdividedGridGraph_adj] at hu₁ hu₂
    dsimp only [dir] at hdir
    split_ifs at hdir with h1 h2 h3 h4 h5 h6 h7 h8 <;>
      rcases hu₁ with ⟨h1a, h1b | h1b⟩ | ⟨h1a, _, h1b | h1b⟩ <;>
      rcases hu₂ with ⟨h2a, h2b | h2b⟩ | ⟨h2a, _, h2b | h2b⟩ <;>
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  rw [← card_neighborFinset_eq_degree]
  calc ((subdividedGridGraph w L).neighborFinset v).card
      ≤ (Finset.univ : Finset (Fin 4)).card :=
        Finset.card_le_card_of_injOn dir (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = 4 := Fintype.card_fin 4

end GirthAndDegree

section TreeCutContradiction

private noncomputable def treePath {VT : Type*} {T : SimpleGraph VT} (htree : T.IsTree)
    (x y : VT) : T.Walk x y :=
  (htree.existsUnique_path x y).choose

private lemma treePath_isPath {VT : Type*} {T : SimpleGraph VT} (htree : T.IsTree) (x y : VT) :
    (treePath htree x y).IsPath :=
  (htree.existsUnique_path x y).choose_spec.1

private lemma treePath_eq_of_isPath {VT : Type*} {T : SimpleGraph VT} (htree : T.IsTree)
    {x y : VT} {p : T.Walk x y} (hp : p.IsPath) :
    p = treePath htree x y :=
  (htree.existsUnique_path x y).choose_spec.2 p hp

private def InBranch {VT : Type*} {T : SimpleGraph VT} (htree : T.IsTree)
    (w₁ w₂ z : VT) : Prop :=
  w₂ ∉ (treePath htree z w₁).support

private lemma inBranch_path_eq {VT : Type*} {T : SimpleGraph VT} (htree : T.IsTree)
    {w₁ w₂ z : VT} (hadj : T.Adj w₁ w₂) (hIn : InBranch htree w₁ w₂ z) :
    treePath htree z w₂ = (treePath htree z w₁).concat hadj := by
  have hp : ((treePath htree z w₁).concat hadj).IsPath :=
    (treePath_isPath htree z w₁).concat hIn hadj
  exact (treePath_eq_of_isPath htree hp).symm

private lemma inBranch_mem_edges {VT : Type*} {T : SimpleGraph VT} (htree : T.IsTree)
    {w₁ w₂ z : VT} (hadj : T.Adj w₁ w₂) (hIn : InBranch htree w₁ w₂ z) :
    s(w₁, w₂) ∈ (treePath htree z w₂).edges := by
  rw [inBranch_path_eq htree hadj hIn, Walk.edges_concat]
  simp

private lemma not_inBranch_swap_of_inBranch {VT : Type*} {T : SimpleGraph VT} (htree : T.IsTree)
    {w₁ w₂ z : VT} (hadj : T.Adj w₁ w₂) (hIn : InBranch htree w₁ w₂ z) :
    ¬ InBranch htree w₂ w₁ z := by
  intro hSwap
  apply hSwap
  rw [inBranch_path_eq htree hadj hIn, Walk.support_concat]
  exact List.mem_append_left _ (Walk.end_mem_support _)

private lemma inBranch_swap_iff {VT : Type*} {T : SimpleGraph VT} (htree : T.IsTree)
    {w₁ w₂ z : VT} (hadj : T.Adj w₁ w₂) :
    InBranch htree w₂ w₁ z ↔ ¬ InBranch htree w₁ w₂ z := by
  classical
  refine ⟨fun hSwap hIn ↦ not_inBranch_swap_of_inBranch htree hadj hIn hSwap, fun hNot ↦ ?_⟩
  have hmem : w₂ ∈ (treePath htree z w₁).support := not_not.mp hNot
  let q := (treePath htree z w₁).takeUntil w₂ hmem
  have hq : q.IsPath := (treePath_isPath htree z w₁).takeUntil hmem
  have hnot : w₁ ∉ q.support :=
    Walk.endpoint_notMem_support_takeUntil (treePath_isPath htree z w₁) hmem hadj.ne
  change w₁ ∉ (treePath htree z w₂).support
  rwa [← treePath_eq_of_isPath htree hq]

private lemma inBranch_iff_of_adj_ne {VT : Type*} {T : SimpleGraph VT} (htree : T.IsTree)
    {w₁ w₂ u v : VT} (hadj : T.Adj w₁ w₂) (huv : T.Adj u v) (hne : s(u, v) ≠ s(w₁, w₂)) :
    InBranch htree w₁ w₂ u ↔ InBranch htree w₁ w₂ v := by
  classical
  have hdir : ∀ a b, T.Adj a b → s(a, b) ≠ s(w₁, w₂) →
      InBranch htree w₁ w₂ a → InBranch htree w₁ w₂ b := by
    intro a b hab hne' hInA
    by_contra hNotB
    have hSwapB : InBranch htree w₂ w₁ b := (inBranch_swap_iff htree hadj).mpr hNotB
    have hmem_e : s(w₁, w₂) ∉ (treePath htree b w₂).edges := fun he ↦
      hSwapB (Walk.fst_mem_support_of_mem_edges _ he)
    let Q := (Walk.cons hab (treePath htree b w₂)).bypass
    have hQ_eq : Q = treePath htree a w₂ := treePath_eq_of_isPath htree (Walk.bypass_isPath _)
    have he_Q : s(w₁, w₂) ∈ Q.edges := hQ_eq ▸ inBranch_mem_edges htree hadj hInA
    have he_cons := Walk.edges_bypass_subset_edges _ he_Q
    rw [Walk.edges_cons, List.mem_cons] at he_cons
    rcases he_cons with hEq | he_tail
    · exact hne' hEq.symm
    · exact hmem_e he_tail
  exact ⟨hdir u v huv hne, hdir v u huv.symm (by rwa [Sym2.eq_swap])⟩

private lemma mem_edges_of_inBranch_of_not_inBranch {VT : Type*} {T : SimpleGraph VT}
    (htree : T.IsTree) {w₁ w₂ a b : VT} (hadj : T.Adj w₁ w₂) (q : T.Walk a b)
    (ha : InBranch htree w₁ w₂ a) (hb : ¬ InBranch htree w₁ w₂ b) :
    s(w₁, w₂) ∈ q.edges := by
  induction q with
  | nil => exact absurd ha hb
  | @cons u v _ huv q' ih =>
    rw [Walk.edges_cons, List.mem_cons]
    by_cases hEq : s(u, v) = s(w₁, w₂)
    · exact Or.inl hEq.symm
    · exact Or.inr (ih ((inBranch_iff_of_adj_ne htree hadj huv hEq).mp ha) hb)

private lemma exists_adj_inBranch_of_ne {VT : Type*} {T : SimpleGraph VT} (htree : T.IsTree)
    {wStar z : VT} (hne : z ≠ wStar) :
    ∃ w : VT, T.Adj w wStar ∧ InBranch htree w wStar z := by
  let p := treePath htree z wStar
  have hp : p.IsPath := treePath_isPath htree z wStar
  have hnotNil : ¬ p.Nil := fun hn ↦ hne hn.eq
  let w := p.penultimate
  have hadj : T.Adj w wStar := p.adj_penultimate hnotNil
  have hconcat : p.dropLast.concat hadj = p := Walk.concat_dropLast hadj
  rw [← hconcat] at hp
  have hdrop : p.dropLast.IsPath ∧ wStar ∉ p.dropLast.support :=
    (Walk.isPath_concat hadj).mp hp
  have hdrop_eq : p.dropLast = treePath htree z w := treePath_eq_of_isPath htree hdrop.1
  refine ⟨w, hadj, ?_⟩
  change wStar ∉ (treePath htree z w).support
  rw [← hdrop_eq]
  exact hdrop.2

private lemma unique_parent_of_dist {VT : Type*} {T : SimpleGraph VT} (htree : T.IsTree)
    {u₀ v w₁ w₂ : VT} (h1 : T.Adj w₁ v) (h2 : T.Adj w₂ v)
    (hd1 : T.dist u₀ v = T.dist u₀ w₁ + 1) (hd2 : T.dist u₀ v = T.dist u₀ w₂ + 1) :
    w₁ = w₂ := by
  classical
  have step : ∀ w : VT, T.Adj w v → T.dist u₀ v = T.dist u₀ w + 1 →
      (treePath htree u₀ v).penultimate = w := by
    intro w hadj hd
    obtain ⟨q, hq, hqlen⟩ := (htree.connected u₀ w).exists_path_of_dist
    have hv_not : v ∉ q.support := by
      intro hv
      have hle : T.dist u₀ v ≤ (q.takeUntil v hv).length := SimpleGraph.dist_le _
      have htake : (q.takeUntil v hv).length ≤ q.length := q.length_takeUntil_le_length hv
      omega
    have hEq := treePath_eq_of_isPath htree (hq.concat hv_not hadj)
    rw [← hEq, Walk.penultimate_concat]
  exact (step w₁ h1 hd1).symm.trans (step w₂ h2 hd2)

private lemma exists_sink_in_tree {VT : Type*} [Finite VT] {T : SimpleGraph VT}
    (htree : T.IsTree) (Dir : VT → VT → Prop)
    (hAdj : ∀ u v, Dir u v → T.Adj u v)
    (hXor : ∀ u v, T.Adj u v → (Dir u v ↔ ¬ Dir v u)) :
    ∃ wStar : VT, ∀ w : VT, T.Adj w wStar → Dir w wStar := by
  classical
  let _ : Fintype VT := Fintype.ofFinite VT
  by_contra hNo
  push Not at hNo
  have hOut : ∀ u : VT, ∃ w : VT, Dir u w := by
    intro u
    obtain ⟨w, hadj, hnot⟩ := hNo u
    exact ⟨w, (hXor u w hadj.symm).mpr hnot⟩
  let next : VT → VT := fun u ↦ (hOut u).choose
  have hnext : ∀ u : VT, Dir u (next u) := fun u ↦ (hOut u).choose_spec
  let u₀ : VT := htree.connected.nonempty.some
  let seq : ℕ → VT := Nat.rec u₀ (fun _ u ↦ next u)
  have hseq_dir : ∀ t : ℕ, Dir (seq t) (seq (t + 1)) := fun t ↦ hnext (seq t)
  have hseq_adj : ∀ t : ℕ, T.Adj (seq t) (seq (t + 1)) := fun t ↦ hAdj _ _ (hseq_dir t)
  have hno_back : ∀ t : ℕ, seq (t + 2) ≠ seq t := by
    intro t hEq
    exact ((hXor _ _ (hseq_adj t)).mp (hseq_dir t)) (hEq ▸ hseq_dir (t + 1))
  have hdist : ∀ t : ℕ, T.dist u₀ (seq t) = t := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      rcases t with _ | _ | m
      · change T.dist u₀ u₀ = 0; simp
      · change T.dist u₀ (seq 1) = 1
        exact dist_eq_one_iff_adj.mpr (hseq_adj 0)
      · have ih1 := ih (m + 1) (by omega)
        have ih0 := ih m (by omega)
        rcases htree.dist_eq_dist_add_one_of_adj u₀ (hseq_adj (m + 1)) with hdec | hinc
        · exfalso
          have hEq := unique_parent_of_dist htree (u₀ := u₀) (hseq_adj m) (hseq_adj (m + 1)).symm
            (by omega) (by omega)
          exact hno_back m hEq.symm
        · omega
  have hinj : Function.Injective seq := fun a b hab ↦ by
    have h := congrArg (T.dist u₀) hab
    rwa [hdist a, hdist b] at h
  have hle := Fintype.card_le_of_injective (fun i : Fin (Fintype.card VT + 1) ↦ seq i.1)
    (fun a b hab ↦ Fin.ext (hinj hab))
  rw [Fintype.card_fin] at hle
  omega

private lemma discrete_ivt {m : ℕ} (P : ℕ → Prop) (h0 : ∃ j ≤ m, P j)
    (h1 : ∃ j ≤ m, ¬ P j) : ∃ j < m, ¬ (P j ↔ P (j + 1)) := by
  by_contra hNone
  push Not at hNone
  have hconst : ∀ j ≤ m, P j ↔ P 0 := fun j hj ↦ by
    induction j with
    | zero => exact Iff.rfl
    | succ j ih => exact (hNone j hj).symm.trans (ih (by omega))
  obtain ⟨a, ha, hPa⟩ := h0
  obtain ⟨b, hb, hPb⟩ := h1
  exact hPb ((hconst b hb).mpr ((hconst a ha).mp hPa))

private def colSet (k L : ℕ) (i : Fin k) : Set (Fin k × Fin (L * k + 1)) :=
  {x | x.1 = i}

private def rowSet (k L : ℕ) (u : Fin (k + 1)) : Set (Fin k × Fin (L * k + 1)) :=
  {x | (x.2 : ℕ) = L * (u : ℕ)}

private def IsSmallCut (k L : ℕ) (A : Set (Fin k × Fin (L * k + 1))) : Prop :=
  (∀ i : Fin k, ¬ (colSet k L i ⊆ A)) ∧ (∀ u : Fin (k + 1), ¬ (rowSet k L u ⊆ A))

private noncomputable def colsMeet (k L : ℕ) (A : Set (Fin k × Fin (L * k + 1))) :
    Finset (Fin k) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun i ↦ ∃ j : Fin (L * k + 1), (i, j) ∈ A

private noncomputable def rowsMeet (k L : ℕ) (A : Set (Fin k × Fin (L * k + 1))) :
    Finset (Fin (k + 1)) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun u ↦ ∃ i : Fin k, ∃ h : L * u.1 < L * k + 1, (i, ⟨L * u.1, h⟩) ∈ A

private noncomputable def bdryEdges (k L : ℕ) (A : Set (Fin k × Fin (L * k + 1))) :
    Finset (subdividedGridGraph k L).edgeSet :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun e ↦
    (edgeFst _ e ∈ A ∧ edgeSnd _ e ∉ A) ∨ (edgeFst _ e ∉ A ∧ edgeSnd _ e ∈ A)

private lemma mem_colsMeet_iff {k L : ℕ} {A : Set (Fin k × Fin (L * k + 1))} {i : Fin k} :
    i ∈ colsMeet k L A ↔ ∃ j : Fin (L * k + 1), (i, j) ∈ A := by
  classical
  simp [colsMeet]

private lemma mem_rowsMeet_iff {k L : ℕ} {A : Set (Fin k × Fin (L * k + 1))}
    {u : Fin (k + 1)} :
    u ∈ rowsMeet k L A ↔ ∃ i : Fin k, ∃ h : L * u.1 < L * k + 1, (i, ⟨L * u.1, h⟩) ∈ A := by
  classical
  simp [rowsMeet]

private lemma mem_bdryEdges_iff {k L : ℕ} {A : Set (Fin k × Fin (L * k + 1))}
    {e : (subdividedGridGraph k L).edgeSet} :
    e ∈ bdryEdges k L A ↔
      (edgeFst _ e ∈ A ∧ edgeSnd _ e ∉ A) ∨ (edgeFst _ e ∉ A ∧ edgeSnd _ e ∈ A) := by
  classical
  simp [bdryEdges]

private lemma exists_vert_bdryEdge {k L : ℕ} {A : Set (Fin k × Fin (L * k + 1))} {i : Fin k}
    (hin : ∃ j : Fin (L * k + 1), (i, j) ∈ A)
    (hout : ∃ j : Fin (L * k + 1), (i, j) ∉ A) :
    ∃ e ∈ bdryEdges k L A, (edgeFst _ e).1 = i ∧ (edgeSnd _ e).1 = i := by
  obtain ⟨j₀, hj₀⟩ := hin
  obtain ⟨j₁, hj₁⟩ := hout
  let P : ℕ → Prop := fun j ↦ ∃ hj : j < L * k + 1, (i, ⟨j, hj⟩) ∈ A
  obtain ⟨j, hj_lt, hj_chg⟩ := discrete_ivt P
    ⟨j₀.1, Nat.lt_succ_iff.mp j₀.isLt, j₀.isLt, hj₀⟩
    ⟨j₁.1, Nat.lt_succ_iff.mp j₁.isLt, fun ⟨_, h⟩ ↦ hj₁ h⟩
  have hj_succ : j + 1 < L * k + 1 := by omega
  have hadj := adj_vert_succ (w := k) (L := L) i hj_succ
  let e : (subdividedGridGraph k L).edgeSet :=
    ⟨s((i, ⟨j, Nat.lt_of_succ_lt hj_succ⟩), (i, ⟨j + 1, hj_succ⟩)),
      (subdividedGridGraph k L).mem_edgeSet.mpr hadj⟩
  have hmk : s(edgeFst _ e, edgeSnd _ e) =
      s((i, ⟨j, Nat.lt_of_succ_lt hj_succ⟩), (i, ⟨j + 1, hj_succ⟩)) :=
    mk_edgeFst_edgeSnd (subdividedGridGraph k L) e
  rw [Sym2.eq_iff] at hmk
  have hP_iff : ∀ (j' : ℕ) (hj' : j' < L * k + 1), P j' ↔ (i, ⟨j', hj'⟩) ∈ A :=
    fun _ _ ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨_, h⟩⟩
  have hdiff : ((i, ⟨j, Nat.lt_of_succ_lt hj_succ⟩) ∈ A ∧ (i, ⟨j + 1, hj_succ⟩) ∉ A) ∨
      ((i, ⟨j, Nat.lt_of_succ_lt hj_succ⟩) ∉ A ∧ (i, ⟨j + 1, hj_succ⟩) ∈ A) := by
    rw [← hP_iff j (Nat.lt_of_succ_lt hj_succ), ← hP_iff (j + 1) hj_succ]
    tauto
  refine ⟨e, mem_bdryEdges_iff.mpr ?_, ?_⟩
  · rcases hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> tauto
  · rcases hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> exact ⟨rfl, rfl⟩

private lemma exists_horiz_bdryEdge {k L : ℕ} (hk : 1 ≤ k) {A : Set (Fin k × Fin (L * k + 1))}
    {u : Fin (k + 1)}
    (hin : ∃ i : Fin k, ∃ h : L * u.1 < L * k + 1, (i, ⟨L * u.1, h⟩) ∈ A)
    (hout : ∃ i : Fin k, ∃ h : L * u.1 < L * k + 1, (i, ⟨L * u.1, h⟩) ∉ A) :
    ∃ e ∈ bdryEdges k L A, (edgeFst _ e).2.1 = L * u.1 ∧ (edgeFst _ e).1 ≠ (edgeSnd _ e).1 := by
  obtain ⟨i₀, h0, hi₀⟩ := hin
  obtain ⟨i₁, _, hi₁⟩ := hout
  let ju : Fin (L * k + 1) := ⟨L * u.1, h0⟩
  let P : ℕ → Prop := fun i ↦ ∃ hi : i < k, (⟨i, hi⟩, ju) ∈ A
  obtain ⟨i, hi_lt, hi_chg⟩ := discrete_ivt (m := k - 1) P
    ⟨i₀.1, Nat.le_sub_one_of_lt i₀.isLt, i₀.isLt, hi₀⟩
    ⟨i₁.1, Nat.le_sub_one_of_lt i₁.isLt, fun ⟨_, h⟩ ↦ hi₁ h⟩
  have hi_succ : i + 1 < k := by omega
  have hadj := adj_horiz_succ (w := k) (L := L) hi_succ ju (dvd_mul_right L u.1)
  let e : (subdividedGridGraph k L).edgeSet :=
    ⟨s((⟨i, Nat.lt_of_succ_lt hi_succ⟩, ju), (⟨i + 1, hi_succ⟩, ju)),
      (subdividedGridGraph k L).mem_edgeSet.mpr hadj⟩
  have hmk : s(edgeFst _ e, edgeSnd _ e) =
      s((⟨i, Nat.lt_of_succ_lt hi_succ⟩, ju), (⟨i + 1, hi_succ⟩, ju)) :=
    mk_edgeFst_edgeSnd (subdividedGridGraph k L) e
  rw [Sym2.eq_iff] at hmk
  have hP_iff : ∀ (i' : ℕ) (hi' : i' < k), P i' ↔ (⟨i', hi'⟩, ju) ∈ A :=
    fun _ _ ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨_, h⟩⟩
  have hdiff : ((⟨i, Nat.lt_of_succ_lt hi_succ⟩, ju) ∈ A ∧ (⟨i + 1, hi_succ⟩, ju) ∉ A) ∨
      ((⟨i, Nat.lt_of_succ_lt hi_succ⟩, ju) ∉ A ∧ (⟨i + 1, hi_succ⟩, ju) ∈ A) := by
    rw [← hP_iff i (Nat.lt_of_succ_lt hi_succ), ← hP_iff (i + 1) hi_succ]
    tauto
  refine ⟨e, mem_bdryEdges_iff.mpr ?_, ?_⟩
  · rcases hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> tauto
  · rcases hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact ⟨rfl, fun hEq ↦ by simp only [Fin.mk.injEq] at hEq; omega⟩
    · exact ⟨rfl, fun hEq ↦ by simp only [Fin.mk.injEq] at hEq; omega⟩

private lemma card_add_card_le_bdryEdges {k L : ℕ} (hk : 1 ≤ k) (hL : 1 ≤ L)
    (A : Set (Fin k × Fin (L * k + 1))) (C : Finset (Fin k)) (R : Finset (Fin (k + 1)))
    (hC : ∀ i ∈ C, (∃ j : Fin (L * k + 1), (i, j) ∈ A) ∧ (∃ j : Fin (L * k + 1), (i, j) ∉ A))
    (hR : ∀ u ∈ R,
      (∃ i : Fin k, ∃ h : L * u.1 < L * k + 1, (i, ⟨L * u.1, h⟩) ∈ A) ∧
      (∃ i : Fin k, ∃ h : L * u.1 < L * k + 1, (i, ⟨L * u.1, h⟩) ∉ A)) :
    C.card + R.card ≤ (bdryEdges k L A).card := by
  classical
  have hvEdge : ∀ i ∈ C, ∃ e ∈ bdryEdges k L A, (edgeFst _ e).1 = i ∧ (edgeSnd _ e).1 = i :=
    fun i hi ↦ exists_vert_bdryEdge (hC i hi).1 (hC i hi).2
  have hhEdge : ∀ u ∈ R, ∃ e ∈ bdryEdges k L A,
      (edgeFst _ e).2.1 = L * u.1 ∧ (edgeFst _ e).1 ≠ (edgeSnd _ e).1 :=
    fun u hu ↦ exists_horiz_bdryEdge hk (hR u hu).1 (hR u hu).2
  let fSum : C ⊕ R → bdryEdges k L A := fun x ↦
    match x with
    | Sum.inl i => ⟨(hvEdge i.1 i.2).choose, (hvEdge i.1 i.2).choose_spec.1⟩
    | Sum.inr u => ⟨(hhEdge u.1 u.2).choose, (hhEdge u.1 u.2).choose_spec.1⟩
  have hfSum_inj : Function.Injective fSum := by
    rintro (⟨i₁, hi₁⟩ | ⟨u₁, hu₁⟩) (⟨i₂, hi₂⟩ | ⟨u₂, hu₂⟩) hEq
    · have h1 := (hvEdge i₁ hi₁).choose_spec.2.1
      have h2 := (hvEdge i₂ hi₂).choose_spec.2.1
      have he : (hvEdge i₁ hi₁).choose = (hvEdge i₂ hi₂).choose := congrArg Subtype.val hEq
      exact congrArg Sum.inl (Subtype.ext (h1.symm.trans (he ▸ h2)))
    · have h1 := (hvEdge i₁ hi₁).choose_spec.2
      have h2 := (hhEdge u₂ hu₂).choose_spec.2.2
      have he : (hvEdge i₁ hi₁).choose = (hhEdge u₂ hu₂).choose := congrArg Subtype.val hEq
      rw [← he] at h2
      exact absurd (h1.1.trans h1.2.symm) h2
    · have h1 := (hhEdge u₁ hu₁).choose_spec.2.2
      have h2 := (hvEdge i₂ hi₂).choose_spec.2
      have he : (hvEdge i₂ hi₂).choose = (hhEdge u₁ hu₁).choose := (congrArg Subtype.val hEq).symm
      rw [← he] at h1
      exact absurd (h2.1.trans h2.2.symm) h1
    · have h1 := (hhEdge u₁ hu₁).choose_spec.2.1
      have h2 := (hhEdge u₂ hu₂).choose_spec.2.1
      have he : (hhEdge u₁ hu₁).choose = (hhEdge u₂ hu₂).choose := congrArg Subtype.val hEq
      have hmul : L * u₁.1 = L * u₂.1 := h1.symm.trans (he ▸ h2)
      exact congrArg Sum.inr (Subtype.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left hL hmul)))
  simpa only [Fintype.card_sum, Fintype.card_coe] using Fintype.card_le_of_injective fSum hfSum_inj

private lemma card_colsMeet_add_card_rowsMeet_le {k L : ℕ} (hk : 1 ≤ k) (hL : 1 ≤ L)
    {A : Set (Fin k × Fin (L * k + 1))} (hsmall : IsSmallCut k L A) :
    (colsMeet k L A).card + (rowsMeet k L A).card ≤ (bdryEdges k L A).card := by
  refine card_add_card_le_bdryEdges hk hL A (colsMeet k L A) (rowsMeet k L A) ?_ ?_
  · intro i hi
    refine ⟨mem_colsMeet_iff.mp hi, ?_⟩
    by_contra hAll
    push Not at hAll
    exact hsmall.1 i fun ⟨i', j⟩ hx ↦ by
      change i' = i at hx
      subst hx
      exact hAll j
  · intro u hu
    refine ⟨mem_rowsMeet_iff.mp hu, ?_⟩
    have hlt : L * u.1 < L * k + 1 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left L (Nat.lt_succ_iff.mp u.isLt)) (Nat.lt_succ_self _)
    by_contra hAll
    push Not at hAll
    exact hsmall.2 u fun ⟨i, j⟩ hx ↦ by
      change (j : ℕ) = L * u.1 at hx
      have hj_eq : j = ⟨L * u.1, hlt⟩ := Fin.ext hx
      rw [hj_eq]
      exact hAll i hlt

private lemma isSmallCut_xor_compl {k L : ℕ} (hk : 2 ≤ k) (hL : 1 ≤ L)
    {A : Set (Fin k × Fin (L * k + 1))} (hbd : (bdryEdges k L A).card ≤ k - 1) :
    IsSmallCut k L A ↔ ¬ IsSmallCut k L Aᶜ := by
  have hk1 : 1 ≤ k := by omega
  have hnot_both : ¬ (IsSmallCut k L A ∧ IsSmallCut k L Aᶜ) := by
    rintro ⟨hA, hAc⟩
    have hsum := (card_colsMeet_add_card_rowsMeet_le hk1 hL hA).trans hbd
    have hcol : (colsMeet k L A).card < Fintype.card (Fin k) := by
      rw [Fintype.card_fin]; omega
    obtain ⟨i, _, hi_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcol
    apply hAc.1 i
    rintro ⟨i', j⟩ hx hmem
    change i' = i at hx
    subst hx
    exact hi_not (mem_colsMeet_iff.mpr ⟨j, hmem⟩)
  have hex_one : IsSmallCut k L A ∨ IsSmallCut k L Aᶜ := by
    by_contra hneither
    rw [not_or] at hneither
    rcases hneither with ⟨hnotA, hnotAc⟩
    have hcase : (∃ i₀ : Fin k, colSet k L i₀ ⊆ A) ∨
        (∃ u₀ : Fin (k + 1), rowSet k L u₀ ⊆ A) := by
      by_contra h; push Not at h; exact hnotA h
    have hcaseC : (∃ i₁ : Fin k, colSet k L i₁ ⊆ Aᶜ) ∨
        (∃ u₁ : Fin (k + 1), rowSet k L u₁ ⊆ Aᶜ) := by
      by_contra h; push Not at h; exact hnotAc h
    rcases hcase with ⟨i₀, hi₀⟩ | ⟨u₀, hu₀⟩ <;> rcases hcaseC with ⟨i₁, hi₁⟩ | ⟨u₁, hu₁⟩
    · have hrows : (Finset.univ : Finset (Fin (k + 1))).card ≤ (bdryEdges k L A).card := by
        simpa using card_add_card_le_bdryEdges hk1 hL A ∅ Finset.univ
          (fun _ h ↦ absurd h (Finset.notMem_empty _))
          (fun u _ ↦
            have hlt : L * u.1 < L * k + 1 :=
              lt_of_le_of_lt (Nat.mul_le_mul_left L (Nat.lt_succ_iff.mp u.isLt))
                (Nat.lt_succ_self _)
            ⟨⟨i₀, hlt, hi₀ rfl⟩, ⟨i₁, hlt, hi₁ rfl⟩⟩)
      rw [Finset.card_univ, Fintype.card_fin] at hrows
      omega
    · have hlt : L * u₁.1 < L * k + 1 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left L (Nat.lt_succ_iff.mp u₁.isLt)) (Nat.lt_succ_self _)
      exact hu₁ (a := (i₀, ⟨L * u₁.1, hlt⟩)) rfl (hi₀ rfl)
    · have hlt : L * u₀.1 < L * k + 1 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left L (Nat.lt_succ_iff.mp u₀.isLt)) (Nat.lt_succ_self _)
      exact hi₁ (a := (i₁, ⟨L * u₀.1, hlt⟩)) rfl (hu₀ rfl)
    · have hcols : (Finset.univ : Finset (Fin k)).card ≤ (bdryEdges k L A).card := by
        simpa using card_add_card_le_bdryEdges hk1 hL A Finset.univ ∅
          (fun i _ ↦
            have hlt0 : L * u₀.1 < L * k + 1 :=
              lt_of_le_of_lt (Nat.mul_le_mul_left L (Nat.lt_succ_iff.mp u₀.isLt))
                (Nat.lt_succ_self _)
            have hlt1 : L * u₁.1 < L * k + 1 :=
              lt_of_le_of_lt (Nat.mul_le_mul_left L (Nat.lt_succ_iff.mp u₁.isLt))
                (Nat.lt_succ_self _)
            ⟨⟨⟨L * u₀.1, hlt0⟩, hu₀ rfl⟩, ⟨⟨L * u₁.1, hlt1⟩, hu₁ rfl⟩⟩)
          (fun _ h ↦ absurd h (Finset.notMem_empty _))
      rw [Finset.card_univ, Fintype.card_fin] at hcols
      omega
  tauto

private lemma no_tree_cut_wiring {k L : ℕ} (hk : 2 ≤ k) (hL : 1 ≤ L)
    {VT : Type*} [Finite VT] [DecidableEq VT] {T : SimpleGraph VT}
    (htree : T.IsTree) (hdeg : T.HasMaxDegreeLE 4)
    (φ : Fin k × Fin (L * k + 1) → VT)
    (hφ : ∀ w : VT, (Finset.univ.filter fun x ↦ φ x = w).card ≤ k - 1)
    (edgePath : ∀ e : (subdividedGridGraph k L).edgeSet,
      T.Walk (φ (edgeFst _ e)) (φ (edgeSnd _ e)))
    (hedge : ∀ e' : Sym2 VT, (Finset.univ.filter fun e ↦ e' ∈ (edgePath e).edges).card ≤ k - 1) :
    False := by
  classical
  let _ : Fintype VT := Fintype.ofFinite VT
  let A : VT → VT → Set (Fin k × Fin (L * k + 1)) := fun w₁ w₂ ↦
    {x | InBranch htree w₁ w₂ (φ x)}
  have hA_compl : ∀ {w₁ w₂ : VT}, T.Adj w₁ w₂ → A w₂ w₁ = (A w₁ w₂)ᶜ := by
    intro w₁ w₂ hadj; ext x; exact inBranch_swap_iff htree hadj
  have hA_bdry : ∀ {w₁ w₂ : VT}, T.Adj w₁ w₂ → (bdryEdges k L (A w₁ w₂)).card ≤ k - 1 := by
    intro w₁ w₂ hadj
    have hsub : bdryEdges k L (A w₁ w₂) ⊆
        Finset.univ.filter fun e ↦ s(w₁, w₂) ∈ (edgePath e).edges := by
      intro e he
      rw [mem_bdryEdges_iff] at he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases he with ⟨hfst, hsnd⟩ | ⟨hfst, hsnd⟩
      · exact mem_edges_of_inBranch_of_not_inBranch htree hadj (edgePath e) hfst hsnd
      · have hfst' : InBranch htree w₂ w₁ (φ (edgeFst _ e)) :=
          (inBranch_swap_iff htree hadj).mpr hfst
        have hsnd' : ¬ InBranch htree w₂ w₁ (φ (edgeSnd _ e)) := fun h ↦
          not_inBranch_swap_of_inBranch htree hadj hsnd h
        have hmem := mem_edges_of_inBranch_of_not_inBranch htree hadj.symm (edgePath e) hfst' hsnd'
        rwa [Sym2.eq_swap] at hmem
    exact (Finset.card_le_card hsub).trans (hedge s(w₁, w₂))
  let Dir : VT → VT → Prop := fun w₁ w₂ ↦ T.Adj w₁ w₂ ∧ IsSmallCut k L (A w₁ w₂)
  have hDir_xor : ∀ w₁ w₂, T.Adj w₁ w₂ → (Dir w₁ w₂ ↔ ¬ Dir w₂ w₁) := by
    intro w₁ w₂ hadj
    have hiff := isSmallCut_xor_compl hk hL (hA_bdry hadj)
    rw [← hA_compl hadj] at hiff
    simp only [Dir, hadj, hadj.symm, true_and]
    exact hiff
  obtain ⟨wStar, hwStar⟩ := exists_sink_in_tree htree Dir (fun _ _ h ↦ h.1) hDir_xor
  let nbStar : Finset VT := Finset.univ.filter fun w ↦ T.Adj w wStar
  have hnbStar_card : nbStar.card ≤ 4 := by
    have hcoe : (nbStar : Set VT) = T.neighborSet wStar := by
      ext w
      simp [nbStar, adj_comm]
    have henc := (SimpleGraph.hasMaxDegreeLE_iff T 4).mp hdeg wStar
    rw [← hcoe, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at henc
    exact henc
  have hsmall_in : ∀ w ∈ nbStar, IsSmallCut k L (A w wStar) := by
    intro w hw
    exact (hwStar w (Finset.mem_filter.mp hw).2).2
  let junc : Fin k × Fin (k + 1) → Fin k × Fin (L * k + 1) := fun ⟨i, u⟩ ↦
    (i, ⟨L * u.1, lt_of_le_of_lt (Nat.mul_le_mul_left L (Nat.lt_succ_iff.mp u.2))
      (Nat.lt_succ_self _)⟩)
  have hjunc_inj : Function.Injective junc := by
    rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩ hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg (Fin.val ∘ Prod.snd) hEq
    dsimp only [junc, Function.comp_apply] at h1 h2
    exact Prod.ext h1 (Fin.ext (Nat.eq_of_mul_eq_mul_left hL h2))
  let S₀ : Finset (Fin k × Fin (k + 1)) := Finset.univ.filter fun p ↦ φ (junc p) = wStar
  let Sw : VT → Finset (Fin k × Fin (k + 1)) := fun w ↦
    Finset.univ.filter fun p ↦ InBranch htree w wStar (φ (junc p))
  have hcov : (Finset.univ : Finset (Fin k × Fin (k + 1))) ⊆ S₀ ∪ nbStar.biUnion Sw := by
    intro p _
    by_cases hp : φ (junc p) = wStar
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    · obtain ⟨w, hadj, hIn⟩ := exists_adj_inBranch_of_ne htree hp
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, ?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIn⟩
  have hS₀_card : S₀.card ≤ k - 1 := by
    have hsub : S₀.image junc ⊆ Finset.univ.filter fun x ↦ φ x = wStar := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    rw [← Finset.card_image_of_injective S₀ hjunc_inj]
    exact (Finset.card_le_card hsub).trans (hφ wStar)
  have hSw_card : ∀ w ∈ nbStar, 4 * (Sw w).card ≤ (k - 1) ^ 2 := by
    intro w hw
    have hadj : T.Adj w wStar := (Finset.mem_filter.mp hw).2
    have hcr := (card_colsMeet_add_card_rowsMeet_le (by omega) hL (hsmall_in w hw)).trans
      (hA_bdry hadj)
    have hsub : Sw w ⊆ colsMeet k L (A w wStar) ×ˢ rowsMeet k L (A w wStar) := by
      rintro ⟨i, u⟩ hmem
      have hIn : junc (i, u) ∈ A w wStar := (Finset.mem_filter.mp hmem).2
      have hlt : L * u.1 < L * k + 1 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left L (Nat.lt_succ_iff.mp u.2)) (Nat.lt_succ_self _)
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact mem_colsMeet_iff.mpr ⟨⟨L * u.1, hlt⟩, hIn⟩
      · exact mem_rowsMeet_iff.mpr ⟨i, hlt, hIn⟩
    have hprod : (Sw w).card ≤
        (colsMeet k L (A w wStar)).card * (rowsMeet k L (A w wStar)).card := by
      simpa only [Finset.card_product] using Finset.card_le_card hsub
    set c := (colsMeet k L (A w wStar)).card
    set r := (rowsMeet k L (A w wStar)).card
    have hamgm : 4 * (c * r) ≤ (c + r) ^ 2 := by
      rcases le_total c r with hle | hle <;> nlinarith
    have hsq : (c + r) ^ 2 ≤ (k - 1) ^ 2 := Nat.pow_le_pow_left hcr 2
    omega
  have htotal : k * (k + 1) ≤ S₀.card + ∑ w ∈ nbStar, (Sw w).card := by
    calc k * (k + 1)
        = (Finset.univ : Finset (Fin k × Fin (k + 1))).card := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      _ ≤ (S₀ ∪ nbStar.biUnion Sw).card := Finset.card_le_card hcov
      _ ≤ S₀.card + (nbStar.biUnion Sw).card := Finset.card_union_le _ _
      _ ≤ S₀.card + ∑ w ∈ nbStar, (Sw w).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
  have hmul4 : 4 * (k * (k + 1)) ≤ 4 * (k - 1) + 4 * (k - 1) ^ 2 := by
    calc 4 * (k * (k + 1))
        ≤ 4 * (S₀.card + ∑ w ∈ nbStar, (Sw w).card) := Nat.mul_le_mul_left 4 htotal
      _ = 4 * S₀.card + ∑ w ∈ nbStar, 4 * (Sw w).card := by
          rw [Nat.mul_add, Finset.mul_sum]
      _ ≤ 4 * (k - 1) + ∑ _w ∈ nbStar, (k - 1) ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul_left 4 hS₀_card)
            (Finset.sum_le_sum fun w hw ↦ hSw_card w hw)
      _ = 4 * (k - 1) + nbStar.card * (k - 1) ^ 2 := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 4 * (k - 1) + 4 * (k - 1) ^ 2 :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hnbStar_card) _
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hmul4
  nlinarith

end TreeCutContradiction

section SigmaDescent

private def inclGraphYn (f : ℕ+ → ℕ) (m : ℕ+) : graphYn f m →g graphY f where
  toFun v := ⟨m, v⟩
  map_rel' h := by
    rw [graphY_def]
    exact (sigmaGraph_adj (graphYn f) _ _).mpr h

private lemma inclGraphYn_injective (f : ℕ+ → ℕ) (m : ℕ+) :
    Function.Injective (inclGraphYn f m) := by
  intro a b hab
  cases hab
  rfl

private def walkGraphYToComp (f : ℕ+ → ℕ) (m : ℕ+) :
    ∀ {x y : Σ k, VertY f k}, (graphY f).Walk x y →
      ∀ (hx : x.1 = m) (hy : y.1 = m), (graphYn f m).Walk (hx ▸ x.2) (hy ▸ y.2)
  | _, _, .nil, _, _ => .nil
  | ⟨i, a⟩, _, .cons (v := ⟨j, b⟩) hadj q, hx, hy =>
    have hadj_sig : (sigmaGraph (graphYn f)).Adj ⟨i, a⟩ ⟨j, b⟩ := by
      rwa [← graphY_def]
    have hj : j = m := (sigmaGraph_adj_fst_eq hadj_sig).symm.trans hx
    have hadj' : (graphYn f m).Adj (hx ▸ a) (hj ▸ b) := by
      dsimp only at hx hj
      subst hx hj
      exact (sigmaGraph_adj (graphYn f) a b).mp hadj_sig
    .cons hadj' (walkGraphYToComp f m q hj hy)

private lemma sigma_mk_cast {ι : Type*} {V : ι → Type*} {m : ι} (z : Σ i, V i)
    (hz : z.1 = m) : (⟨m, hz ▸ z.2⟩ : Σ i, V i) = z := by
  rcases z with ⟨i, y⟩
  dsimp only at hz
  subst hz
  rfl

private lemma map_walkGraphYToComp (f : ℕ+ → ℕ) (m : ℕ+) :
    ∀ {x y : Σ k, VertY f k} (p : (graphY f).Walk x y) (hx : x.1 = m) (hy : y.1 = m),
      (walkGraphYToComp f m p hx hy).map (inclGraphYn f m) =
        p.copy (sigma_mk_cast x hx).symm (sigma_mk_cast y hy).symm
  | ⟨_, _⟩, _, .nil, rfl, rfl => rfl
  | ⟨i, a⟩, y, .cons (v := ⟨j, b⟩) hadj q, hx, hy => by
    have hadj_sig : (sigmaGraph (graphYn f)).Adj ⟨i, a⟩ ⟨j, b⟩ := by
      rwa [← graphY_def]
    have hj : j = m := (sigmaGraph_adj_fst_eq hadj_sig).symm.trans hx
    have ih := map_walkGraphYToComp f m q hj hy
    dsimp only at hx
    subst hx
    cases hj
    cases y
    dsimp only at hy
    subst hy
    rw [walkGraphYToComp, Walk.map_cons, ih]
    change Walk.cons _ (q.copy rfl rfl) = (Walk.cons hadj q).copy rfl rfl
    rw [Walk.copy_rfl_rfl, Walk.copy_rfl_rfl]

private lemma reachable_imageSubgraph_of_adj {V W : Type*} {Γ : SimpleGraph V} {Z : SimpleGraph W}
    (h : SimpleGraph.Wiring Γ Z) {a b : V} (hab : Γ.Adj a b) :
    h.imageSubgraph.coe.Reachable
      ⟨h.vertexMap a, h.vertexMap_mem_imageVerts a⟩
      ⟨h.vertexMap b, h.vertexMap_mem_imageVerts b⟩ := by
  let e : Γ.edgeSet := ⟨s(a, b), Γ.mem_edgeSet.mpr hab⟩
  have hedges : ∀ e' ∈ (h.edgeWalk e).edges, e' ∈ h.imageEdges :=
    fun e' he' ↦ SimpleGraph.Wiring.mem_imageEdges_iff.mpr ⟨e, he'⟩
  obtain ⟨q, _⟩ := SimpleGraph.liftWalkToSubgraph h (h.edgeWalk e)
    (h.vertexMap_mem_imageVerts _) (h.vertexMap_mem_imageVerts _) hedges
  have hmk : s(edgeFst _ e, edgeSnd _ e) = s(a, b) := mk_edgeFst_edgeSnd Γ e
  rw [Sym2.eq_iff] at hmk
  rcases hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨q.copy (Subtype.ext (congrArg h.vertexMap h1)) (Subtype.ext (congrArg h.vertexMap h2))⟩
  · exact ⟨q.reverse.copy (Subtype.ext (congrArg h.vertexMap h2))
      (Subtype.ext (congrArg h.vertexMap h1))⟩

private lemma reachable_imageSubgraph_of_walk {V W : Type*} {Γ : SimpleGraph V} {Z : SimpleGraph W}
    (h : SimpleGraph.Wiring Γ Z) {a b : V} (q : Γ.Walk a b) :
    h.imageSubgraph.coe.Reachable
      ⟨h.vertexMap a, h.vertexMap_mem_imageVerts a⟩
      ⟨h.vertexMap b, h.vertexMap_mem_imageVerts b⟩ := by
  induction q with
  | nil => exact Reachable.refl _
  | cons hadj _ ih => exact (reachable_imageSubgraph_of_adj h hadj).trans ih

private lemma connected_imageSubgraph_of_connected {V W : Type*} {Γ : SimpleGraph V}
    {Z : SimpleGraph W} (hΓ : Γ.Connected) (h : SimpleGraph.Wiring Γ Z) :
    h.imageSubgraph.coe.Connected := by
  classical
  obtain ⟨v₀⟩ := hΓ.nonempty
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨h.vertexMap v₀, h.vertexMap_mem_imageVerts v₀⟩, ?_⟩
  rintro ⟨w, hw⟩
  rcases SimpleGraph.Wiring.mem_imageVerts_iff.mp hw with ⟨x, rfl⟩ | ⟨e, he⟩
  · obtain ⟨q⟩ := hΓ v₀ x
    exact reachable_imageSubgraph_of_walk h q
  · obtain ⟨q₀⟩ := hΓ v₀ (edgeFst _ e)
    have h0 := reachable_imageSubgraph_of_walk h q₀
    have hedges : ∀ e' ∈ ((h.edgeWalk e).takeUntil w he).edges, e' ∈ h.imageEdges :=
      fun e' he' ↦ SimpleGraph.Wiring.mem_imageEdges_iff.mpr
        ⟨e, (h.edgeWalk e).edges_takeUntil_subset_edges he he'⟩
    obtain ⟨q₁, _⟩ := SimpleGraph.liftWalkToSubgraph h ((h.edgeWalk e).takeUntil w he)
      (h.vertexMap_mem_imageVerts _) hw hedges
    exact h0.trans ⟨q₁⟩

private lemma descend_wiring_graphY {f : ℕ+ → ℕ} (hf : IsParamFunc f) {n : ℕ+}
    (g : SimpleGraph.Wiring (graphXn f n) (graphY f)) (hg : g.IsCoarse (f n - 1)) :
    ∃ m : ℕ+, ∃ h : SimpleGraph.Wiring (graphXn f n) (graphYn f m),
      h.IsCoarse (f n - 1) ∧ h.volume ≤ g.volume := by
  classical
  let g₁ := g.toPath
  have hg₁_coarse : g₁.IsCoarse (f n - 1) := g.toPath_isCoarse hg
  let v₀ : VertX f n := (⟨0, hf.pos n⟩, ⟨0, Nat.succ_pos _⟩)
  let m : ℕ+ := (g₁.vertexMap v₀).1
  have hcomp_vert : ∀ x : VertX f n, (g₁.vertexMap x).1 = m := by
    intro x
    obtain ⟨q⟩ := connected_graphXn hf n v₀ x
    have hwalk : (sigmaGraph (graphYn f)).Walk (g₁.vertexMap v₀) (g₁.vertexMap x) := by
      rw [← graphY_def]
      exact SimpleGraph.mapWalk g₁ q
    exact (sigma_walk_fst_eq hwalk).symm
  let h : SimpleGraph.Wiring (graphXn f n) (graphYn f m) :=
    { vertexMap := fun x ↦ (hcomp_vert x) ▸ (g₁.vertexMap x).2
      edgeWalk := fun e ↦ walkGraphYToComp f m (g₁.edgeWalk e) (hcomp_vert _) (hcomp_vert _) }
  have hmap_vert : ∀ x : VertX f n, inclGraphYn f m (h.vertexMap x) = g₁.vertexMap x :=
    fun x ↦ sigma_mk_cast (g₁.vertexMap x) (hcomp_vert x)
  have hmap_walk : ∀ e : (graphXn f n).edgeSet,
      (h.edgeWalk e).map (inclGraphYn f m) =
        (g₁.edgeWalk e).copy (hmap_vert _).symm (hmap_vert _).symm :=
    fun e ↦ map_walkGraphYToComp f m (g₁.edgeWalk e) (hcomp_vert _) (hcomp_vert _)
  have hh_coarse : h.IsCoarse (f n - 1) := by
    refine ⟨fun w ↦ ?_, fun e' ↦ ?_⟩
    · have hsub : h.vertexMap ⁻¹' {w} ⊆ g₁.vertexMap ⁻¹' {inclGraphYn f m w} := by
        intro x hx
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
        rw [← hmap_vert x, hx]
      exact (Set.encard_le_encard hsub).trans (hg₁_coarse.1 _)
    · have hsub : {e | e' ∈ (h.edgeWalk e).edges} ⊆
          {e | Sym2.map (inclGraphYn f m) e' ∈ (g₁.edgeWalk e).edges} := by
        intro e he
        change e' ∈ (h.edgeWalk e).edges at he
        have he1 : Sym2.map (inclGraphYn f m) e' ∈ ((h.edgeWalk e).map (inclGraphYn f m)).edges :=
          Walk.edges_map (inclGraphYn f m) (h.edgeWalk e) ▸ List.mem_map.mpr ⟨e', he, rfl⟩
        rwa [hmap_walk e, Walk.edges_copy] at he1
      exact (Set.encard_le_encard hsub).trans (hg₁_coarse.2 _)
  have hh_vol : h.volume ≤ g.volume := by
    have hsub : inclGraphYn f m '' h.imageVerts ⊆ g₁.imageVerts := by
      rintro y ⟨w, hw, rfl⟩
      rcases SimpleGraph.Wiring.mem_imageVerts_iff.mp hw with ⟨x, rfl⟩ | ⟨e, he⟩
      · rw [hmap_vert x]
        exact g₁.vertexMap_mem_imageVerts x
      · have he1 : inclGraphYn f m w ∈ ((h.edgeWalk e).map (inclGraphYn f m)).support :=
          Walk.support_map (inclGraphYn f m) (h.edgeWalk e) ▸ List.mem_map.mpr ⟨w, he, rfl⟩
        rw [hmap_walk e, Walk.support_copy] at he1
        exact SimpleGraph.Wiring.mem_imageVerts_iff.mpr (Or.inr ⟨e, he1⟩)
    have hle : h.volume ≤ g₁.volume := by
      rw [h.volume_def, g₁.volume_def,
        ← Set.ncard_image_of_injective h.imageVerts (inclGraphYn_injective f m)]
      exact Set.ncard_le_ncard hsub g₁.imageVerts_finite
    exact hle.trans g.toPath_volume_le
  exact ⟨m, h, hh_coarse, hh_vol⟩

private lemma component_le_of_isCoarse_graphYn {f : ℕ+ → ℕ} (hf : IsParamFunc f) {n m : ℕ+}
    (h : SimpleGraph.Wiring (graphXn f n) (graphYn f m)) (hh : h.IsCoarse (f n - 1)) :
    n ≤ m := by
  classical
  by_contra hlt_nm
  push Not at hlt_nm
  have hcard : Fintype.card (VertX f n) =
      ∑ y : VertY f m, (Finset.univ.filter fun x : VertX f n ↦ h.vertexMap x = y).card := by
    simpa using Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (VertX f n)))
      (t := (Finset.univ : Finset (VertY f m)))
      (f := h.vertexMap) (fun _ _ ↦ Finset.mem_univ _)
  have hle_fib : ∀ y : VertY f m,
      (Finset.univ.filter fun x : VertX f n ↦ h.vertexMap x = y).card ≤ f n - 1 := by
    intro y
    rw [← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
    have hset : ((Finset.univ.filter fun x : VertX f n ↦ h.vertexMap x = y : Finset _) :
        Set (VertX f n)) = h.vertexMap ⁻¹' {y} := by
      ext x; simp
    exact hset ▸ hh.1 y
  have hsum_le : Fintype.card (VertX f n) ≤ Fintype.card (VertY f m) * (f n - 1) := by
    calc Fintype.card (VertX f n)
        = ∑ y : VertY f m,
            (Finset.univ.filter fun x : VertX f n ↦ h.vertexMap x = y).card := hcard
      _ ≤ ∑ _y : VertY f m, (f n - 1) := Finset.sum_le_sum fun y _ ↦ hle_fib y
      _ = Fintype.card (VertY f m) * (f n - 1) := by simp
  rw [card_vertX, card_vertY, mul_comm] at hsum_le
  exact absurd hsum_le (not_le_of_gt (pred_mul_volY_lt_volX hf hlt_nm))

private def graphYnIsoSubdivided (f : ℕ+ → ℕ) (m : ℕ+) :
    graphYn f m ≃g subdividedGridGraph (f m) (twoExpTower (2 * (m : ℕ) + 1)) where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by rw [graphYn_def]; rfl

private def subdividedIsoGraphXn (f : ℕ+ → ℕ) (n : ℕ+) :
    subdividedGridGraph (f n) (twoExpTower (2 * (n : ℕ))) ≃g graphXn f n where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by rw [graphXn_def]; rfl

private lemma imageSubgraph_isTree_of_vol_le {f : ℕ+ → ℕ} (hf : IsParamFunc f) {n m : ℕ+}
    (hnm : n ≤ m) (h : SimpleGraph.Wiring (graphXn f n) (graphYn f m))
    (hh_vol : h.volume ≤ 2 * twoExpTower (2 * (n : ℕ) + 1)) :
    h.imageSubgraph.coe.IsTree := by
  classical
  refine ⟨connected_imageSubgraph_of_connected (connected_graphXn hf n) h, fun u c hc ↦ ?_⟩
  let φY := (graphYnIsoSubdivided f m).toHom.comp h.imageSubgraph.hom
  have hφY_inj : Function.Injective φY :=
    (graphYnIsoSubdivided f m).injective.comp h.imageSubgraph.hom_injective
  have hc_grid : (c.map φY).IsCycle := hc.map hφY_inj
  have hcard_c : 2 * twoExpTower (2 * (m : ℕ) + 1) + 2 ≤ (c.map φY).support.toFinset.card :=
    subdividedGridGraph_cycle_card_ge hc_grid
  have hsub : ((c.map φY).support.toFinset : Set (VertY f m)) ⊆ h.imageVerts := by
    intro y hy
    rw [Finset.mem_coe, List.mem_toFinset, Walk.support_map, List.mem_map] at hy
    obtain ⟨v, _, rfl⟩ := hy
    exact v.2
  have hle_vol : (c.map φY).support.toFinset.card ≤ h.volume := by
    rw [h.volume_def, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub h.imageVerts_finite
  have htower : twoExpTower (2 * (n : ℕ) + 1) ≤ twoExpTower (2 * (m : ℕ) + 1) := by
    apply twoExpTower_mono
    have hnm_nat : (n : ℕ) ≤ (m : ℕ) := hnm
    omega
  have hbd := hcard_c.trans (hle_vol.trans hh_vol)
  omega

end SigmaDescent

section LowerBounds

/-- Any coarse `(f n - 1)`-wiring of `graphXn f n` into `graphY f` has volume at least
`2 * twoExpTower (2 * n + 1) + 1` whenever `f` is a parameter function and `2 ≤ f n`. -/
theorem volume_ge_of_isCoarse_graphXn {f : ℕ+ → ℕ} (hf : IsParamFunc f) {n : ℕ+}
    (hfn : 2 ≤ f n) (g : SimpleGraph.Wiring (graphXn f n) (graphY f))
    (hg : g.IsCoarse (f n - 1)) :
    2 * twoExpTower (2 * (n : ℕ) + 1) + 1 ≤ g.volume := by
  classical
  by_contra hlt
  push Not at hlt
  have hg_vol : g.volume ≤ 2 * twoExpTower (2 * (n : ℕ) + 1) := by omega
  obtain ⟨m, h, hh_coarse, hh_vol⟩ := descend_wiring_graphY hf g hg
  have hh_vol' : h.volume ≤ 2 * twoExpTower (2 * (n : ℕ) + 1) := hh_vol.trans hg_vol
  have hnm : n ≤ m := component_le_of_isCoarse_graphYn hf h hh_coarse
  have htree : h.imageSubgraph.coe.IsTree := imageSubgraph_isTree_of_vol_le hf hnm h hh_vol'
  have hfinVT : Finite h.imageSubgraph.verts := by
    rw [h.imageSubgraph_verts]; exact h.imageVerts_finite
  let _ : Fintype h.imageSubgraph.verts := Fintype.ofFinite _
  have hdegY : (graphYn f m).HasMaxDegreeLE 4 := by
    intro v
    have hle := (subdividedGridGraph_hasMaxDegreeLE_four (f m)
      (twoExpTower (2 * (m : ℕ) + 1))) ((graphYnIsoSubdivided f m) v)
    have himg : ((graphYnIsoSubdivided f m) '' (graphYn f m).neighborSet v) =
        (subdividedGridGraph (f m) (twoExpTower (2 * (m : ℕ) + 1))).neighborSet
          ((graphYnIsoSubdivided f m) v) := by
      ext w
      simp only [Set.mem_image, mem_neighborSet]
      refine ⟨?_, fun hw ↦ ⟨w, ?_, rfl⟩⟩
      · rintro ⟨u, hu, rfl⟩
        exact (graphYnIsoSubdivided f m).map_rel_iff.mpr hu
      · exact (graphYnIsoSubdivided f m).map_rel_iff.mp hw
    rwa [← himg, (graphYnIsoSubdivided f m).injective.encard_image] at hle
  have hdeg : h.imageSubgraph.coe.HasMaxDegreeLE 4 := hdegY.subgraph h.imageSubgraph
  let φ : Fin (f n) × Fin (twoExpTower (2 * (n : ℕ)) * f n + 1) → h.imageSubgraph.verts :=
    fun x ↦ ⟨h.vertexMap ((subdividedIsoGraphXn f n) x), h.vertexMap_mem_imageVerts _⟩
  have hφ : ∀ w : h.imageSubgraph.verts, (Finset.univ.filter fun x ↦ φ x = w).card ≤ f n - 1 := by
    intro w
    rw [← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
    have hsub : ((Finset.univ.filter fun x ↦ φ x = w : Finset _) : Set _) ⊆
        h.vertexMap ⁻¹' {w.1} := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      exact congrArg Subtype.val hx.2
    exact (Set.encard_le_encard hsub).trans (hh_coarse.1 w.1)
  let embE := (subdividedIsoGraphXn f n).toEmbedding.mapEdgeSet
  have hLift : ∀ e : (subdividedGridGraph (f n) (twoExpTower (2 * (n : ℕ)))).edgeSet,
      ∃ q : h.imageSubgraph.coe.Walk (φ (edgeFst _ e)) (φ (edgeSnd _ e)),
        ∀ eSub ∈ q.edges, Sym2.map Subtype.val eSub ∈ (h.edgeWalk (embE e)).edges := by
    intro e
    have hmk : s(edgeFst _ (embE e), edgeSnd _ (embE e)) =
        s((subdividedIsoGraphXn f n) (edgeFst _ e), (subdividedIsoGraphXn f n) (edgeSnd _ e)) := by
      rw [mk_edgeFst_edgeSnd]
      change Sym2.map (subdividedIsoGraphXn f n) e.1 = _
      rw [← mk_edgeFst_edgeSnd _ e, Sym2.map_mk]
    obtain ⟨q, hq⟩ := SimpleGraph.liftWalkToSubgraph h (h.edgeWalk (embE e))
      (h.vertexMap_mem_imageVerts _) (h.vertexMap_mem_imageVerts _)
      (fun _ heY ↦ SimpleGraph.Wiring.mem_imageEdges_iff.mpr ⟨embE e, heY⟩)
    rw [Sym2.eq_iff] at hmk
    rcases hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨q.copy (Subtype.ext (congrArg h.vertexMap h1))
        (Subtype.ext (congrArg h.vertexMap h2)), fun eSub heSub ↦ ?_⟩
      rw [Walk.edges_copy] at heSub
      exact hq eSub heSub
    · refine ⟨q.reverse.copy (Subtype.ext (congrArg h.vertexMap h2))
        (Subtype.ext (congrArg h.vertexMap h1)), fun eSub heSub ↦ ?_⟩
      rw [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse] at heSub
      exact hq eSub heSub
  let edgePath : ∀ e : (subdividedGridGraph (f n) (twoExpTower (2 * (n : ℕ)))).edgeSet,
      h.imageSubgraph.coe.Walk (φ (edgeFst _ e)) (φ (edgeSnd _ e)) :=
    fun e ↦ (hLift e).choose
  have hedge : ∀ e' : Sym2 h.imageSubgraph.verts,
      (Finset.univ.filter fun e ↦ e' ∈ (edgePath e).edges).card ≤ f n - 1 := by
    intro e'
    rw [← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
    have hsub : embE '' ((Finset.univ.filter fun e ↦ e' ∈ (edgePath e).edges : Finset _) :
          Set _) ⊆ {e | Sym2.map Subtype.val e' ∈ (h.edgeWalk e).edges} := by
      rintro eX ⟨e, he, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter] at he
      exact (hLift e).choose_spec e' he.2
    rw [← embE.injective.encard_image]
    exact (Set.encard_le_encard hsub).trans (hh_coarse.2 (Sym2.map Subtype.val e'))
  exact no_tree_cut_wiring hfn (one_le_twoExpTower _) htree hdeg φ hφ edgePath hedge

/-- Convenience form of the component wiring volume lower bound using `n ≠ 1` in place of
`2 ≤ f n`. -/
theorem volume_ge_of_isCoarse_graphXn_of_ne_one {f : ℕ+ → ℕ} (hf : IsParamFunc f) {n : ℕ+}
    (hn : n ≠ 1) (g : SimpleGraph.Wiring (graphXn f n) (graphY f))
    (hg : g.IsCoarse (f n - 1)) :
    2 * twoExpTower (2 * (n : ℕ) + 1) + 1 ≤ g.volume :=
  volume_ge_of_isCoarse_graphXn hf (hf.two_le_of_ne_one hn) g hg

/-- Minimal extended volume lower bound for coarse `(f n - 1)`-wirings of `graphXn f n` into
`graphY f` when `2 ≤ f n`. -/
theorem minWiringVolume_graphXn_ge {f : ℕ+ → ℕ} (hf : IsParamFunc f) {n : ℕ+}
    (hfn : 2 ≤ f n) :
    ((2 * twoExpTower (2 * (n : ℕ) + 1) + 1 : ℕ) : ℕ∞) ≤
      SimpleGraph.minWiringVolume (f n - 1) (graphXn f n) (graphY f) := by
  refine le_iInf₂ fun g hg ↦ ?_
  rw [g.evolume_eq_volume]
  exact Nat.cast_le.mpr (volume_ge_of_isCoarse_graphXn hf hfn g hg)

private def componentHomX (f : ℕ+ → ℕ) (n : ℕ+) : graphXn f n →g graphX f where
  toFun v := ⟨n, v⟩
  map_rel' h := by
    rw [graphX_def]
    exact (sigmaGraph_adj (graphXn f) _ _).mpr h

private lemma componentHomX_injective (f : ℕ+ → ℕ) (n : ℕ+) :
    Function.Injective (componentHomX f n) := by
  intro a b hab
  cases hab
  rfl

private def componentSubgraphX (f : ℕ+ → ℕ) (n : ℕ+) : (graphX f).Subgraph :=
  (⊤ : (graphXn f n).Subgraph).map (componentHomX f n)

private lemma componentSubgraphX_verts_eq (f : ℕ+ → ℕ) (n : ℕ+) :
    (componentSubgraphX f n).verts = Set.range (componentHomX f n) := by
  simp [componentSubgraphX]

private lemma componentSubgraphX_verts_finite (f : ℕ+ → ℕ) (n : ℕ+) :
    (componentSubgraphX f n).verts.Finite := by
  rw [componentSubgraphX_verts_eq]
  exact Set.finite_range (componentHomX f n)

private lemma componentSubgraphX_verts_ncard (f : ℕ+ → ℕ) (n : ℕ+) :
    (componentSubgraphX f n).verts.ncard = volX f n := by
  rw [componentSubgraphX_verts_eq, Set.ncard_range_of_injective (componentHomX_injective f n),
    Nat.card_eq_fintype_card, card_vertX]

/-- Embedding `graphXn f n` as a `volX f n`-vertex subgraph of `graphX f` yields a lower bound on
the `k`-wiring profile of `graphX f` into `graphY f` at `volX f n`. -/
theorem minWiringVolume_graphXn_le_wiringProfile_volX (k : ℕ) (f : ℕ+ → ℕ) (n : ℕ+) :
    SimpleGraph.minWiringVolume k (graphXn f n) (graphY f) ≤
      SimpleGraph.wiringProfile k (graphX f) (graphY f) (volX f n) := by
  let H := componentSubgraphX f n
  have hfin : H.verts.Finite := componentSubgraphX_verts_finite f n
  have hcard : H.verts.ncard ≤ volX f n := (componentSubgraphX_verts_ncard f n).le
  have hiso : graphXn f n ≃g H.coe :=
    isoMapTopOfInjectiveHom (componentHomX f n) (componentHomX_injective f n)
  rw [SimpleGraph.minWiringVolume_iso k hiso (RelIso.refl _)]
  exact le_iSup_of_le H (le_iSup_of_le hfin (le_iSup_of_le hcard le_rfl))

/-- Lower bound `2 * twoExpTower (2 * n + 1) + 1 ≤ wiringProfile (f n - 1) (graphX f) (graphY f)
(volX f n)` when `2 ≤ f n`. -/
theorem wiringProfile_pred_volX_ge_two_mul_add_one {f : ℕ+ → ℕ} (hf : IsParamFunc f) {n : ℕ+}
    (hfn : 2 ≤ f n) :
    ((2 * twoExpTower (2 * (n : ℕ) + 1) + 1 : ℕ) : ℕ∞) ≤
      SimpleGraph.wiringProfile (f n - 1) (graphX f) (graphY f) (volX f n) :=
  (minWiringVolume_graphXn_ge hf hfn).trans
    (minWiringVolume_graphXn_le_wiringProfile_volX (f n - 1) f n)

/-- Double-exponential lower bound `twoExpTower (2 * n + 1) ≤ wiringProfile (f n - 1) (graphX f)
(graphY f) (volX f n)` when `2 ≤ f n`. -/
theorem wiringProfile_pred_volX_ge_twoExpTower {f : ℕ+ → ℕ} (hf : IsParamFunc f) {n : ℕ+}
    (hfn : 2 ≤ f n) :
    ((twoExpTower (2 * (n : ℕ) + 1) : ℕ) : ℕ∞) ≤
      SimpleGraph.wiringProfile (f n - 1) (graphX f) (graphY f) (volX f n) := by
  have hle : ((twoExpTower (2 * (n : ℕ) + 1) : ℕ) : ℕ∞) ≤
      ((2 * twoExpTower (2 * (n : ℕ) + 1) + 1 : ℕ) : ℕ∞) :=
    Nat.cast_le.mpr (by omega)
  exact hle.trans (wiringProfile_pred_volX_ge_two_mul_add_one hf hfn)

/-- Convenience form of the double-exponential wiring-profile lower bound using `n ≠ 1`. -/
theorem wiringProfile_pred_volX_ge_twoExpTower_of_ne_one {f : ℕ+ → ℕ} (hf : IsParamFunc f)
    {n : ℕ+} (hn : n ≠ 1) :
    ((twoExpTower (2 * (n : ℕ) + 1) : ℕ) : ℕ∞) ≤
      SimpleGraph.wiringProfile (f n - 1) (graphX f) (graphY f) (volX f n) :=
  wiringProfile_pred_volX_ge_twoExpTower hf (hf.two_le_of_ne_one hn)

/-- Extended-nonnegative-real quadratic lower bound on the `(f n - 1)`-wiring profile from
`graphX f` to `graphY f` at `volX f n` when `2 ≤ f n`. -/
theorem ennreal_sq_div_volX_le_wiringProfile_pred {f : ℕ+ → ℕ} (hf : IsParamFunc f) {n : ℕ+}
    (hfn : 2 ≤ f n) :
    ENNReal.ofReal (((volX f n : ℝ) / ((f n : ℝ) * ((f n : ℝ) + 1))) ^ 2) ≤
      (SimpleGraph.wiringProfile (f n - 1) (graphX f) (graphY f) (volX f n) : ℝ≥0∞) := by
  have hreal : ((volX f n : ℝ) / ((f n : ℝ) * ((f n : ℝ) + 1))) ^ 2 ≤
      (twoExpTower (2 * (n : ℕ) + 1) : ℝ) :=
    real_div_sq_volX_le_twoExpTower (by omega : 1 ≤ f n)
  calc ENNReal.ofReal (((volX f n : ℝ) / ((f n : ℝ) * ((f n : ℝ) + 1))) ^ 2)
      ≤ ENNReal.ofReal (twoExpTower (2 * (n : ℕ) + 1) : ℝ) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ((twoExpTower (2 * (n : ℕ) + 1) : ℕ) : ℝ≥0∞) := ENNReal.ofReal_natCast _
    _ = (((twoExpTower (2 * (n : ℕ) + 1) : ℕ) : ℕ∞) : ℝ≥0∞) := (ENat.toENNReal_coe _).symm
    _ ≤ (SimpleGraph.wiringProfile (f n - 1) (graphX f) (graphY f) (volX f n) : ℝ≥0∞) :=
        ENat.toENNReal_mono (wiringProfile_pred_volX_ge_twoExpTower hf hfn)

/-- Convenience form of the `ℝ≥0∞` quadratic wiring-profile lower bound using `n ≠ 1`. -/
theorem ennreal_sq_div_volX_le_wiringProfile_pred_of_ne_one {f : ℕ+ → ℕ} (hf : IsParamFunc f)
    {n : ℕ+} (hn : n ≠ 1) :
    ENNReal.ofReal (((volX f n : ℝ) / ((f n : ℝ) * ((f n : ℝ) + 1))) ^ 2) ≤
      (SimpleGraph.wiringProfile (f n - 1) (graphX f) (graphY f) (volX f n) : ℝ≥0∞) :=
  ennreal_sq_div_volX_le_wiringProfile_pred hf (hf.two_le_of_ne_one hn)

/-- Real-valued quadratic lower bound on the `(f n - 1)`-wiring profile from `graphX f` to
`graphY f` at `volX f n`, whenever `2 ≤ f n` and the profile takes a finite natural-number
value `m`. -/
theorem real_sq_div_volX_le_of_wiringProfile_pred_eq {f : ℕ+ → ℕ} (hf : IsParamFunc f)
    {n : ℕ+} (hfn : 2 ≤ f n) {m : ℕ}
    (hm : SimpleGraph.wiringProfile (f n - 1) (graphX f) (graphY f) (volX f n) = (m : ℕ∞)) :
    ((volX f n : ℝ) / ((f n : ℝ) * ((f n : ℝ) + 1))) ^ 2 ≤ (m : ℝ) := by
  have hle_enat := wiringProfile_pred_volX_ge_twoExpTower hf hfn
  rw [hm, Nat.cast_le] at hle_enat
  have hle_real : (twoExpTower (2 * (n : ℕ) + 1) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hle_enat
  exact (real_div_sq_volX_le_twoExpTower (by omega : 1 ≤ f n)).trans hle_real

/-- Convenience form of the real-valued quadratic wiring-profile lower bound using `n ≠ 1`. -/
theorem real_sq_div_volX_le_of_wiringProfile_pred_eq_of_ne_one {f : ℕ+ → ℕ} (hf : IsParamFunc f)
    {n : ℕ+} (hn : n ≠ 1) {m : ℕ}
    (hm : SimpleGraph.wiringProfile (f n - 1) (graphX f) (graphY f) (volX f n) = (m : ℕ∞)) :
    ((volX f n : ℝ) / ((f n : ℝ) * ((f n : ℝ) + 1))) ^ 2 ≤ (m : ℝ) :=
  real_sq_div_volX_le_of_wiringProfile_pred_eq hf (hf.two_le_of_ne_one hn) hm

end LowerBounds

end Papers.arxiv_2311_08436

end
