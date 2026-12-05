module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Friggstad, Ramin Mousavi, "An
   $O(\log k)$-Approximation for Directed Steiner Tree in Planar Graphs", arXiv:2302.04747,
   https://arxiv.org/abs/2302.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04747.PolyTimeRec

import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Soundness and Approximation Guarantees for Explicit-Stack Algorithm 1 (Lemmas 8 & 13)

This module proves soundness (`algo1Scheme_sound`) and exact approximation guarantees for the
computable explicit-stack recursion scheme `algo1Scheme`:

* `algo1Scheme_approx_single` (**Polynomial-Time Lemma 8**):
  for single-rooted planar DST with positive integer edge costs and `M.optCost ≤ W.est`,
  `algo1Scheme false` evaluates to `some mask` representing a feasible solution `F` of cost at most
  `(6 · ⌈log₂ k⌉ + 1) · M.optCost`.
* `algo1Scheme_approx_multi` (**Polynomial-Time Lemma 13**):
  for multi-rooted planar MR-DST with `R` roots, positive integer edge costs, and
  `M.optCost ≤ W.est`, `algo1Scheme true` evaluates to `some mask` representing a feasible solution
  `F` of cost at most `(8 · (R + ⌈log₂ k⌉) + 1) · M.optCost`.

## Main results

* `Papers.arxiv_2302_04747.algo1Scheme_sound`
* `Papers.arxiv_2302_04747.algo1Scheme_approx_single`
* `Papers.arxiv_2302_04747.algo1Scheme_approx_multi`
-/

public section

namespace Papers.arxiv_2302_04747

open Cslib.Algorithms.StackRecursion Cslib.Algorithms.StackRecursion.Scheme
  Cslib.Complexity Cslib.Complexity.Graph
open scoped Cslib.Complexity List

/-! ### Helper Lemmas for `pickCheaperMask`, Option-`orMask` Folding, and Integer OPT -/

/-- Any `some m` returned by `pickCheaperMask` comes from either the left or the right option. -/
theorem pickCheaperMask_mem {costs : List ℕ} {s₁ s₂ : Option (List Bool)} {m : List Bool}
    (h : pickCheaperMask costs s₁ s₂ = some m) : s₁ = some m ∨ s₂ = some m := by
  cases s₁ with
  | none => rw [pickCheaperMask_none_left] at h; exact Or.inr h
  | some m₁ =>
    cases s₂ with
    | none =>
      rw [pickCheaperMask_some_none, Option.some.injEq] at h
      exact Or.inl (congrArg some h)
    | some m₂ =>
      rw [pickCheaperMask_some_some] at h
      split_ifs at h <;> injection h with hm <;> subst hm
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- When the left candidate of `pickCheaperMask` is `some m₁`, the result is `some m` with cost at
most `maskCost costs m₁`. -/
theorem pickCheaperMask_le_left {costs : List ℕ} {s₁ s₂ : Option (List Bool)} {m₁ : List Bool}
    (h₁ : s₁ = some m₁) :
    ∃ m, pickCheaperMask costs s₁ s₂ = some m ∧ maskCost costs m ≤ maskCost costs m₁ := by
  subst h₁
  cases s₂ with
  | none => exact ⟨m₁, pickCheaperMask_some_none _ _, le_rfl⟩
  | some m₂ =>
    rw [pickCheaperMask_some_some]
    split_ifs with hle
    · exact ⟨m₁, rfl, le_rfl⟩
    · exact ⟨m₂, rfl, by omega⟩

/-- When the right candidate of `pickCheaperMask` is `some m₂`, the result is `some m` with cost at
most `maskCost costs m₂`. -/
theorem pickCheaperMask_le_right {costs : List ℕ} {s₁ s₂ : Option (List Bool)} {m₂ : List Bool}
    (h₂ : s₂ = some m₂) :
    ∃ m, pickCheaperMask costs s₁ s₂ = some m ∧ maskCost costs m ≤ maskCost costs m₂ := by
  subst h₂
  cases s₁ with
  | none => exact ⟨m₂, pickCheaperMask_none_left _ _, le_rfl⟩
  | some m₁ =>
    rw [pickCheaperMask_some_some]
    split_ifs with hle
    · exact ⟨m₁, rfl, hle⟩
    · exact ⟨m₂, rfl, le_rfl⟩

/-- Folding option-`orMask` starting from `none` always yields `none`. -/
private theorem foldl_option_orMask_none (ys : List (Option (List Bool))) :
    ys.foldl (fun acc my =>
      acc.elim none fun m => my.elim none fun m' => some (orMask m m')) none = none := by
  induction ys with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- If folding option-`orMask` over `ys` from `some init` yields `some res`, then every entry of
`ys` is `some (masks.getD i [])` and `res = masks.foldl orMask init`. -/
private theorem foldl_option_orMask_some (ys : List (Option (List Bool))) (init res : List Bool)
    (h : ys.foldl (fun acc my =>
      acc.elim none fun m => my.elim none fun m' => some (orMask m m')) (some init) = some res) :
    ∃ masks : List (List Bool),
      masks.length = ys.length ∧
      (∀ i < ys.length, ys.getD i none = some (masks.getD i [])) ∧
      res = masks.foldl orMask init := by
  induction ys generalizing init with
  | nil =>
    simp only [List.foldl_nil, Option.some.injEq] at h
    exact ⟨[], rfl, (fun _ hi => by cases hi), h.symm⟩
  | cons y rest ih =>
    simp only [List.foldl_cons, Option.elim_some] at h
    cases y with
    | none =>
      simp only [Option.elim_none] at h
      rw [foldl_option_orMask_none] at h
      cases h
    | some m₀ =>
      simp only [Option.elim_some] at h
      obtain ⟨masks, hlen, hget, hres⟩ := ih (orMask init m₀) h
      refine ⟨m₀ :: masks, by simp [hlen], fun i hi => ?_, by simpa [List.foldl_cons] using hres⟩
      cases i with
      | zero => rfl
      | succ j => exact hget j (Nat.lt_of_succ_lt_succ hi)

/-- Converse of `foldl_option_orMask_some`: if every entry of `ys` matches `masks`, folding
option-`orMask` yields `some (masks.foldl orMask init)`. -/
private theorem foldl_option_orMask_eq_some (ys : List (Option (List Bool)))
    (masks : List (List Bool)) (init : List Bool)
    (hlen : masks.length = ys.length)
    (hget : ∀ i < ys.length, ys.getD i none = some (masks.getD i [])) :
    ys.foldl (fun acc my =>
      acc.elim none fun m => my.elim none fun m' => some (orMask m m')) (some init) =
        some (masks.foldl orMask init) := by
  induction ys generalizing masks init with
  | nil =>
    cases masks with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons y rest ih =>
    cases masks with
    | nil => simp at hlen
    | cons m₀ mrest =>
      have hy0 : y = some m₀ := hget 0 (Nat.succ_pos _)
      subst hy0
      simp only [List.foldl_cons, Option.elim_some]
      exact ih mrest (orMask init m₀) (by simpa using hlen) fun j hj =>
        hget (j + 1) (Nat.succ_lt_succ hj)

/-- Every feasible `WorkInst` has an integer `optCost` (and `≥ 1` when all edges have cost `≥ 1`
and `W.terminals ≠ []`). -/
private theorem workInst_optCost_nat (W : WorkInst) (hwf : W.WellFormed)
    (hF : (W.toMRDSTInstance hwf).Feasible) :
    ∃ optNat : ℕ, (W.toMRDSTInstance hwf).optCost = (optNat : ℝ) ∧
      ((∀ e ∈ W.edges, 1 ≤ e.2.1) → W.terminals ≠ [] → 1 ≤ optNat) := by
  let M := W.toMRDSTInstance hwf
  obtain ⟨F_opt, hF_opt, hopt_eq⟩ := M.exists_opt_solution hF
  let optNat : ℕ :=
    ∑ e ∈ F_opt, (W.edges[e.val]'(by
      rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact e.isLt)).2.1
  have hcast : M.optCost = (optNat : ℝ) := by
    rw [← hopt_eq, edgeSetCost_eq_sum]
    dsimp only [optNat]
    rw [Nat.cast_sum]
    rfl
  refine ⟨optNat, hcast, fun hpos hTne => ?_⟩
  obtain ⟨t, htW⟩ := List.exists_mem_of_ne_nil W.terminals hTne
  have htM : t ∈ M.terminals := List.mem_toFinset.mpr htW
  obtain ⟨r, hrM, hreach⟩ := (MRDSTInstance.isFeasible_iff M F_opt).mp hF_opt t htM
  have hrt : r ≠ t := fun h => by
    subst h
    exact hwf.2.2.2.2.2.2.2 r (List.mem_toFinset.mp hrM) htW
  obtain ⟨p, hp⟩ := reachable_iff_exists_isDipath.mp hreach
  cases p with
  | nil =>
    have := isDiwalk_nil.mp hp.isDiwalk
    exact (hrt this).elim
  | cons e es =>
    have heF : e ∈ F_opt := (isDiwalk_cons.mp hp.isDiwalk).1
    have he_lt : e.val < W.edges.length := by
      rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact e.isLt
    have hge1 : 1 ≤ (W.edges[e.val]'he_lt).2.1 := hpos _ (List.getElem_mem he_lt)
    have hle_sum : (W.edges[e.val]'he_lt).2.1 ≤ optNat :=
      Finset.single_le_sum (f := fun x : Fin M.graph.edges.length =>
        (W.edges[x.val]'(by
          rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact x.isLt)).2.1)
        (fun _ _ => Nat.zero_le _) heF
    omega

/-- Terminal halving drops `Nat.clog 2` by at least `1`. -/
private theorem clog_two_sub_le {k k' : ℕ} (hk : 2 ≤ k) (h2 : 2 * k' ≤ k) :
    Nat.clog 2 k' + 1 ≤ Nat.clog 2 k := by
  have hℓ1 : 1 ≤ Nat.clog 2 k := by
    by_contra h0
    have hc0 : Nat.clog 2 k = 0 := by omega
    have hle := Nat.le_pow_clog (by decide : 1 < 2) k
    rw [hc0, pow_zero] at hle
    omega
  have hk_pow : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by decide : 1 < 2) k
  have hk'_pow : k' ≤ 2 ^ (Nat.clog 2 k - 1) := by
    have hpow : 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k - 1) := by
      conv_lhs => rw [show Nat.clog 2 k = (Nat.clog 2 k - 1) + 1 by omega, pow_succ']
    omega
  have hclog' : Nat.clog 2 k' ≤ Nat.clog 2 k - 1 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hk'_pow
  omega

/-- Updating only `est` preserves `WorkInst.WellFormed`, `WorkInst.OrigIdsValid`, `toMRDSTInstance`,
and `MaskRepresents`. -/
private theorem withEst_toMRDSTInstance (W : WorkInst) (hwf : W.WellFormed) (e' : ℕ) :
    ({ W with est := e' }).WellFormed ∧
      ({ W with est := e' }).toMRDSTInstance hwf = W.toMRDSTInstance hwf :=
  ⟨hwf, rfl⟩

/-! ### Soundness of `algo1Scheme` (Both Single-Rooted and Multi-Rooted Modes) -/

/-- **Soundness of explicit-stack Algorithm 1**: on any well-formed planar `WorkInst` with valid
original edge IDs (and a single root when `isMulti = false`), whenever `algo1Scheme isMulti`
evaluates to `some mask`, `mask` represents a genuine feasible solution `F` of `W`. -/
theorem algo1Scheme_sound (isMulti : Bool) (costs : List ℕ) (W₀ : WorkInst) :
    ∀ (W : WorkInst) (hwf : W.WellFormed),
      W.OrigIdsValid costs →
      IsPlanar (W.toMRDSTInstance hwf).graph →
      (isMulti = false → ∃ r₀, W.roots = [r₀]) →
      ∀ {mask : List Bool} {N H : ℕ},
        (algo1Scheme isMulti).Eval (algo1Inv costs W₀) (costs, W) (some mask) N H →
        ∃ F : Finset (Fin (W.toMRDSTInstance hwf).graph.edges.length),
          MaskRepresents W hwf costs.length mask F ∧ (W.toMRDSTInstance hwf).IsFeasible F := by
  intro W
  induction hm : W.est + W.terminals.length using Nat.strong_induction_on generalizing W with
  | _ m ih =>
    intro hwf hids hP hR mask N H he
    by_cases hleaf : algo1IsLeaf (costs, W) = true
    · have hval : some mask = algo1Leaf (costs, W) := by
        rcases he with ⟨-, -, ⟨-, heq, -, -⟩ | ⟨hf, -, -, -, -, -, -, -⟩⟩
        · exact heq
        · change algo1IsLeaf (costs, W) = false at hf
          rw [hleaf] at hf; cases hf
      have hleaf_eq : algo1Leaf (costs, W) = some mask := hval.symm
      obtain ⟨hle1, ids, hs, rfl⟩ := algo1Leaf_eq_some_iff.mp hleaf_eq
      obtain ⟨F, hrep, hfeas, -, -⟩ := (singleTermIds_spec W hwf costs hids hle1).1 ids hs
      exact ⟨F, hrep, hfeas⟩
    · have hnl : algo1IsLeaf (costs, W) = false := Bool.eq_false_iff.mpr hleaf
      obtain ⟨he_pos, hk_gt1⟩ := (algo1IsLeaf_eq_false_iff (costs, W)).mp hnl
      dsimp only at he_pos hk_gt1
      have hk_ge2 : 2 ≤ W.terminals.length := hk_gt1
      obtain ⟨y₁, N₁, H₁, hy₁_eval, hbody⟩ := algo1Scheme_eval_nonleaf he hnl
      let W₁ : WorkInst := { W with est := W.est / 2 }
      have hW₁_lt : W₁.est + W₁.terminals.length < m := by
        change W.est / 2 + W.terminals.length < m
        omega
      have hfrom_y1 : y₁ = some mask →
          ∃ F : Finset (Fin (W.toMRDSTInstance hwf).graph.edges.length),
            MaskRepresents W hwf costs.length mask F ∧ (W.toMRDSTInstance hwf).IsFeasible F := by
        intro hy1
        rw [hy1] at hy₁_eval
        exact ih (W₁.est + W₁.terminals.length) hW₁_lt W₁ rfl hwf hids hP hR hy₁_eval
      cases hpr : pruneWorkInst W with
      | none =>
        rw [hpr] at hbody
        dsimp only at hbody
        rcases pickCheaperMask_mem hbody.symm with h1 | h2
        · exact hfrom_y1 h1
        · cases h2
      | some W' =>
        rw [hpr] at hbody
        dsimp only at hbody
        obtain ⟨hwf', hW'R, hW'T, hW'est, hP'fn, hdist', hlift_pr, -⟩ :=
          (pruneWorkInst_spec W hwf).1 W' hpr
        have hP' : IsPlanar (W'.toMRDSTInstance hwf').graph := hP'fn hP
        have hW'_sub := pruneWorkInst_subOf he.1.2 hpr
        have hids' : W'.OrigIdsValid costs := hW'_sub.2.2.2.2 costs hids
        cases hsep : algo1Sep isMulti W' with
        | none =>
          rw [hsep] at hbody
          dsimp only at hbody
          rcases pickCheaperMask_mem hbody.symm with h1 | h2
          · exact hfrom_y1 h1
          · cases h2
        | some res =>
          rcases res with ⟨Tverts, ⟨Tids, rT⟩⟩
          rw [hsep] at hbody
          dsimp only at hbody
          obtain ⟨ys, hylen, hyeval, hpick⟩ := hbody
          rcases pickCheaperMask_mem hpick.symm with h1 | h2
          · exact hfrom_y1 h1
          · obtain ⟨masks, hmlen, hmget, hmask_eq⟩ :=
              foldl_option_orMask_some ys (maskOfIds costs.length Tids) mask h2
            let subs := buildSubInsts W' Tverts rT
            have hsep_data : rT ∈ Tverts ∧
                ∃ arbEdges : Finset (Fin (W'.toMRDSTInstance hwf').graph.edges.length),
                  (∀ e ∈ arbEdges,
                    ((W'.toMRDSTInstance hwf').graph.edges[e]).1 ∈ Tverts ∧
                    ((W'.toMRDSTInstance hwf').graph.edges[e]).2 ∈ Tverts) ∧
                  (∀ v ∈ Tverts,
                    ∃ r ∈ (W'.toMRDSTInstance hwf').roots,
                      Reachable (W'.toMRDSTInstance hwf').graph arbEdges r v) ∧
                  MaskRepresents W' hwf' costs.length (maskOfIds costs.length Tids) arbEdges ∧
                  (∀ s ∈ subs,
                    ∃ hwf_s : s.WellFormed,
                      IsPlanar (s.toMRDSTInstance hwf_s).graph ∧
                      (isMulti = false → ∃ r₀, s.roots = [r₀])) := by
              cases isMulti with
              | false =>
                obtain ⟨r₀, hR0⟩ := hR rfl
                have hR0' : W'.roots = [r₀] := hW'R.trans hR0
                obtain ⟨Tv', Ti', T, hfs, hTv_eq, hTmask, -, -⟩ :=
                  findSingleRootSep_spec W' hwf' costs hids' hR0' hP'
                    (fun v hv => by rw [hW'est]; exact hdist' v hv)
                have heq_res : (Tverts, (Tids, rT)) = (Tv', (Ti', r₀)) := by
                  have h1' : findSingleRootSep W' = some (Tverts, (Tids, rT)) := hsep
                  rw [hfs] at h1'; injection h1' with h; exact h.symm
                obtain ⟨rfl, h2'⟩ := Prod.mk.inj heq_res
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
                have hrTTv : rT ∈ Tverts := List.mem_toFinset.mp (hTv_eq.symm ▸ T.root_mem)
                refine ⟨hrTTv, T.edges, fun e he => ?_, fun v hv => ?_, hTmask, fun s hs => ?_⟩
                · exact ⟨List.mem_toFinset.mp (hTv_eq.symm ▸ (T.edges_in e he).1),
                    List.mem_toFinset.mp (hTv_eq.symm ▸ (T.edges_in e he).2)⟩
                · exact ⟨rT, List.mem_toFinset.mpr (by simp [hR0']),
                    T.reachable v (hTv_eq ▸ List.mem_toFinset.mpr hv)⟩
                · obtain ⟨hwf_s, hPs, hRs⟩ :=
                    buildSubInsts_isPlanar_single W' hwf' hR0' hP' T Tverts hTv_eq s hs
                  exact ⟨hwf_s, hPs, fun _ => ⟨rT, hRs⟩⟩
              | true =>
                obtain ⟨Tv', Ti', rT', T, hfm, hrT'T, hTv_eq, hTmask, -, -⟩ :=
                  findMultiRootSep_spec W' hwf' costs hids' hP'
                    (fun v hv => by rw [hW'est]; exact hdist' v hv)
                have heq_res : (Tverts, (Tids, rT)) = (Tv', (Ti', rT')) := by
                  have h1' : findMultiRootSep W' = some (Tverts, (Tids, rT)) := hsep
                  rw [hfm] at h1'; injection h1' with h; exact h.symm
                obtain ⟨rfl, h2'⟩ := Prod.mk.inj heq_res
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
                have hrTTv : rT ∈ Tverts := List.mem_toFinset.mp (hTv_eq.symm ▸ hrT'T)
                refine ⟨hrTTv, T.arbEdges, fun e he => ?_, fun v hv => ?_, hTmask, fun s hs => ?_⟩
                · obtain ⟨r, hrU, her⟩ := T.mem_arbEdges_iff.mp he
                  exact ⟨List.mem_toFinset.mp (hTv_eq.symm ▸
                      T.mem_verts_iff.mpr ⟨r, hrU, ((T.comp r hrU).edges_in e her).1⟩),
                    List.mem_toFinset.mp (hTv_eq.symm ▸
                      T.mem_verts_iff.mpr ⟨r, hrU, ((T.comp r hrU).edges_in e her).2⟩)⟩
                · obtain ⟨r, hrU, hreach⟩ :=
                    T.reachable_in_arbEdges (hTv_eq ▸ List.mem_toFinset.mpr hv)
                  exact ⟨r, T.usedRoots_sub hrU, hreach⟩
                · obtain ⟨hwf_s, hPs, -⟩ :=
                    buildSubInsts_isPlanar_multi W' hwf' hP' T Tverts rT hTv_eq hrT'T s hs
                  exact ⟨hwf_s, hPs, fun h => by cases h⟩
            obtain ⟨hrT_T, arbEdges, harb_in, harb_reach, hTmask, hsubs_P⟩ := hsep_data
            have huncond : rT ∈ W'.verts ∧ rT ∈ Tverts ∧
                ∀ s ∈ subs, 2 * s.terminals.length ≤ W'.terminals.length := by
              cases isMulti
              · exact findSingleRootSep_uncond hsep
              · exact findMultiRootSep_uncond hsep
            have hsubs_subOf := buildSubInsts_subOf hW'_sub.1 huncond.1 hrT_T hwf'.2.1
            have hmerge := (buildSubInsts_merge_spec W' hwf' costs hids' Tverts Tids rT hrT_T
              arbEdges harb_in harb_reach hTmask).1 masks (hmlen.trans hylen) fun i hi => by
              let s := subs[i]'hi
              have hs_mem : s ∈ subs := List.getElem_mem hi
              obtain ⟨hwf_s, hPs, hRs⟩ := hsubs_P s hs_mem
              have hids_s : s.OrigIdsValid costs := (hsubs_subOf.1 s hs_mem).2.2.2 costs hids'
              have hs_est : s.est = W.est := (hsubs_subOf.1 s hs_mem).2.2.1.trans hW'est
              have hs_half : 2 * s.terminals.length ≤ W.terminals.length := by
                rw [← hW'T]; exact huncond.2.2 s hs_mem
              have hs_lt : s.est + s.terminals.length < m := by omega
              obtain ⟨Ni, Hi, hev_i⟩ := hyeval i hi
              rw [hmget i (hylen.symm ▸ hi)] at hev_i
              exact ih (s.est + s.terminals.length) hs_lt s rfl hwf_s hids_s hPs hRs hev_i
            obtain ⟨Fmerged, hrep_m, hfeas_m, -⟩ := hmerge
            rw [← hmask_eq] at hrep_m
            obtain ⟨F, hrepF, hfeasF, -⟩ := hlift_pr costs.length mask Fmerged hids.1 hrep_m
            exact ⟨F, hrepF, hfeasF hfeas_m⟩

/-! ### Polynomial-Time Lemma 8 (Single-Rooted Planar DST) -/

/-- **Polynomial-Time Lemma 8**:
on any well-formed, planar, single-rooted `WorkInst` `W` with `W.SubOf W₀`, valid original edge IDs,
positive integer edge costs `≥ 1`, nonempty terminal set, and `M.optCost ≤ W.est`, `algo1Scheme
false` evaluates to `some mask` representing a feasible solution `F` of cost at most
`(6 · ⌈log₂ k⌉ + 1) · M.optCost`. -/
theorem algo1Scheme_approx_single (costs : List ℕ) (W₀ : WorkInst) :
    ∀ (W : WorkInst) (hwf : W.WellFormed) {r₀ : ℕ},
      W.SubOf W₀ →
      W.OrigIdsValid costs →
      W.roots = [r₀] →
      IsPlanar (W.toMRDSTInstance hwf).graph →
      (∀ e ∈ W.edges, 1 ≤ e.2.1) →
      W.terminals ≠ [] →
      (W.toMRDSTInstance hwf).Feasible →
      (W.toMRDSTInstance hwf).optCost ≤ (W.est : ℝ) →
      ∀ {y : Option (List Bool)} {N H : ℕ},
        (algo1Scheme false).Eval (algo1Inv costs W₀) (costs, W) y N H →
        ∃ (mask : List Bool) (F : Finset (Fin (W.toMRDSTInstance hwf).graph.edges.length)),
          y = some mask ∧
          MaskRepresents W hwf costs.length mask F ∧
          (W.toMRDSTInstance hwf).IsFeasible F ∧
          (maskCost costs mask : ℝ) ≤
            (6 * (Nat.clog 2 W.terminals.length : ℝ) + 1) * (W.toMRDSTInstance hwf).optCost := by
  intro W
  induction hm : W.est + W.terminals.length using Nat.strong_induction_on generalizing W with
  | _ m ih =>
    intro hwf r₀ hsub hids hR hP hpos hTne hF hopt y N H he
    let M := W.toMRDSTInstance hwf
    obtain ⟨optNat, hoptEq, hoptPosFn⟩ := workInst_optCost_nat W hwf hF
    have hoptPos : 1 ≤ optNat := hoptPosFn hpos hTne
    have he_pos : 1 ≤ W.est := by
      rw [hoptEq] at hopt
      have hle : optNat ≤ W.est := Nat.cast_le.mp hopt
      omega
    by_cases hk1 : W.terminals.length ≤ 1
    · have hleaf : algo1IsLeaf (costs, W) = true :=
        (algo1IsLeaf_eq_true_iff (costs, W)).mpr (Or.inr hk1)
      have hy_eq : y = algo1Leaf (costs, W) := by
        rcases he with ⟨-, -, ⟨-, heq, -, -⟩ | ⟨hf, -, -, -, -, -, -, -⟩⟩
        · exact heq
        · change algo1IsLeaf (costs, W) = false at hf; rw [hleaf] at hf; cases hf
      obtain ⟨ids, hst⟩ := (singleTermIds_spec W hwf costs hids hk1).2 hF hopt
      obtain ⟨F, hrep, hfeas, -, hle_opt⟩ := (singleTermIds_spec W hwf costs hids hk1).1 ids hst
      refine ⟨maskOfIds costs.length ids, F, ?_, hrep, hfeas, ?_⟩
      · rw [hy_eq, algo1Leaf_of_le_one hk1, hst]; rfl
      · rw [maskCost_eq_edgeSetCost_of_represents hids hrep]
        have hnn : 0 ≤ M.optCost := M.optCost_nonneg
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 W.terminals.length)]
    · have hk_ge2 : 2 ≤ W.terminals.length := by omega
      have hnl : algo1IsLeaf (costs, W) = false :=
        (algo1IsLeaf_eq_false_iff (costs, W)).mpr ⟨he_pos, hk_ge2⟩
      obtain ⟨y₁, N₁, H₁, hy₁_eval, hbody⟩ := algo1Scheme_eval_nonleaf he hnl
      let W₁ : WorkInst := { W with est := W.est / 2 }
      have hW₁_lt : W₁.est + W₁.terminals.length < m := by
        change W.est / 2 + W.terminals.length < m; omega
      by_cases hhalf : M.optCost ≤ ((W.est / 2 : ℕ) : ℝ)
      · -- Subcase 1: `M.optCost ≤ W.est / 2` — left recursive call succeeds with the exact bound.
        obtain ⟨m₁, -, hm₁_eq, -, -, hm₁_cost⟩ :=
          ih (W₁.est + W₁.terminals.length) hW₁_lt W₁ rfl hwf (hsub.withEst (Nat.div_le_self _ 2))
            hids hR hP hpos hTne hF hhalf hy₁_eval
        have hpick_left : ∃ mask, y = some mask ∧ maskCost costs mask ≤ maskCost costs m₁ := by
          cases hpr : pruneWorkInst W with
          | none =>
            rw [hpr] at hbody; dsimp only at hbody
            obtain ⟨mask, hpm, hle⟩ := pickCheaperMask_le_left (s₂ := none) hm₁_eq
            exact ⟨mask, hbody.trans hpm, hle⟩
          | some W' =>
            rw [hpr] at hbody; dsimp only at hbody
            cases hsep : algo1Sep false W' with
            | none =>
              rw [hsep] at hbody; dsimp only at hbody
              obtain ⟨mask, hpm, hle⟩ := pickCheaperMask_le_left (s₂ := none) hm₁_eq
              exact ⟨mask, hbody.trans hpm, hle⟩
            | some res =>
              rcases res with ⟨Tverts, ⟨Tids, rT⟩⟩
              rw [hsep] at hbody; dsimp only at hbody
              obtain ⟨ys, -, -, hpick⟩ := hbody
              obtain ⟨mask, hpm, hle⟩ := pickCheaperMask_le_left hm₁_eq
              exact ⟨mask, hpick.trans hpm, hle⟩
        obtain ⟨mask, hym, hm_le⟩ := hpick_left
        rw [hym] at he
        obtain ⟨F, hrepF, hfeasF⟩ :=
          algo1Scheme_sound false costs W₀ W hwf hids hP (fun _ => ⟨r₀, hR⟩) he
        exact ⟨mask, F, hym, hrepF, hfeasF, (Nat.cast_le.mpr hm_le).trans hm₁_cost⟩
      · -- Subcase 2: `W.est / 2 < M.optCost` — integer OPT gives `W.est ≤ 2 · M.optCost`.
        have hest_le_2opt : (W.est : ℝ) ≤ 2 * M.optCost := by
          rw [hoptEq] at hhalf ⊢
          have hlt : W.est / 2 < optNat := Nat.cast_lt.mp (not_le.mp hhalf)
          have hnat : W.est ≤ 2 * optNat := by omega
          exact_mod_cast hnat
        obtain ⟨W', hpr⟩ := (pruneWorkInst_spec W hwf).2 hF hopt
        rw [hpr] at hbody; dsimp only at hbody
        obtain ⟨hwf', hW'R, hW'T, hW'est, hP'fn, hdist', -, hpr_opt⟩ :=
          (pruneWorkInst_spec W hwf).1 W' hpr
        have hP' : IsPlanar (W'.toMRDSTInstance hwf').graph := hP'fn hP
        have hW'_sub := pruneWorkInst_subOf hsub hpr
        have hids' : W'.OrigIdsValid costs := hW'_sub.2.2.2.2 costs hids
        obtain ⟨hF', hopt'⟩ := hpr_opt hF hopt
        have hR' : W'.roots = [r₀] := hW'R.trans hR
        have hpos' : ∀ e ∈ W'.edges, 1 ≤ e.2.1 := fun e heW' =>
          hpos e (pruneWorkInst_edges_sub hpr e heW')
        obtain ⟨Tverts, Tids, T, hfs, hTv_eq, hTmask, hTcost, -⟩ :=
          findSingleRootSep_spec W' hwf' costs hids' hR' hP'
            (fun v hv => by rw [hW'est]; exact hdist' v hv)
        have hsep : algo1Sep false W' = some (Tverts, (Tids, r₀)) := hfs
        rw [hsep] at hbody; dsimp only at hbody
        obtain ⟨ys, hylen, hyeval, hpick⟩ := hbody
        let subs := buildSubInsts W' Tverts r₀
        have hr0_T : r₀ ∈ Tverts := List.mem_toFinset.mp (hTv_eq.symm ▸ T.root_mem)
        have huncond := findSingleRootSep_uncond hfs
        have hsubs_subOf := buildSubInsts_subOf hW'_sub.1 huncond.1 hr0_T hwf'.2.1
        have hmerge_full := buildSubInsts_merge_spec W' hwf' costs hids' Tverts Tids r₀ hr0_T
          T.edges
          (fun e he => ⟨List.mem_toFinset.mp (hTv_eq.symm ▸ (T.edges_in e he).1),
            List.mem_toFinset.mp (hTv_eq.symm ▸ (T.edges_in e he).2)⟩)
          (fun v hv => ⟨r₀, List.mem_toFinset.mpr (by simp [hR']),
            T.reachable v (hTv_eq ▸ List.mem_toFinset.mpr hv)⟩)
          hTmask
        obtain ⟨hsub_feas, hsub_opt_sum⟩ := hmerge_full.2 hF'
        -- Apply IH to every subinstance `subs[i]`.
        have hsub_ih : ∀ (i : ℕ) (hi : i < subs.length),
            let hwf_i := buildSubInsts_wellFormed hwf' hr0_T (List.getElem_mem hi)
            ∃ (m_i : List Bool)
              (F_i : Finset (Fin ((subs[i]'hi).toMRDSTInstance hwf_i).graph.edges.length)),
              ys.getD i none = some m_i ∧
              MaskRepresents (subs[i]'hi) hwf_i costs.length m_i F_i ∧
              ((subs[i]'hi).toMRDSTInstance hwf_i).IsFeasible F_i ∧
              (maskCost costs m_i : ℝ) ≤
                (6 * ((Nat.clog 2 W.terminals.length : ℝ) - 1) + 1) *
                  ((subs[i]'hi).toMRDSTInstance hwf_i).optCost := by
          intro i hi hwf_i
          let s := subs[i]'hi
          have hs_mem : s ∈ subs := List.getElem_mem hi
          have hs_sub := hsubs_subOf.1 s hs_mem
          obtain ⟨hwf_s', hPs, hRs⟩ :=
            buildSubInsts_isPlanar_single W' hwf' hR' hP' T Tverts hTv_eq s hs_mem
          have hs_est : s.est = W.est := hs_sub.2.2.1.trans hW'est
          have hs_half : 2 * s.terminals.length ≤ W.terminals.length := by
            rw [← hW'T]; exact huncond.2.2 s hs_mem
          have hs_lt : s.est + s.terminals.length < m := by omega
          have hs_Tne : s.terminals ≠ [] := by
            have := hs_sub.2.1; intro h0; rw [h0] at this; simp at this
          have hs_pos : ∀ e ∈ s.edges, 1 ≤ e.2.1 := by
            intro e he_s
            obtain ⟨C, -, hCeq⟩ := List.mem_map.mp hs_mem
            rw [← hCeq, buildOneSubInst_edges] at he_s
            obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he_s
            exact hpos' e₀ (List.mem_filter.mp he₀).1
          have hs_opt_le : (s.toMRDSTInstance hwf_i).optCost ≤ (s.est : ℝ) := by
            have hle_sum : (s.toMRDSTInstance hwf_i).optCost ≤
                ∑ j : Fin subs.length,
                  ((subs[j.val]'j.isLt).toMRDSTInstance
                    (buildSubInsts_wellFormed hwf' hr0_T (List.getElem_mem j.isLt))).optCost :=
              Finset.single_le_sum (f := fun j : Fin subs.length =>
                ((subs[j.val]'j.isLt).toMRDSTInstance
                  (buildSubInsts_wellFormed hwf' hr0_T (List.getElem_mem j.isLt))).optCost)
                (fun j _ => ((subs[j.val]'j.isLt).toMRDSTInstance _).optCost_nonneg)
                (Finset.mem_univ (⟨i, hi⟩ : Fin subs.length))
            rw [hs_est]
            exact hle_sum.trans (hsub_opt_sum.trans (hopt'.trans hopt))
          obtain ⟨Ni, Hi, hev_i⟩ := hyeval i hi
          obtain ⟨m_i, F_i, hys_i, hrep_i, hfeas_i, hcost_i⟩ :=
            ih (s.est + s.terminals.length) hs_lt s rfl hwf_i hs_sub.1
              (hs_sub.2.2.2 costs hids') hRs hPs hs_pos hs_Tne (hsub_feas i hi) hs_opt_le hev_i
          refine ⟨m_i, F_i, hys_i, hrep_i, hfeas_i, hcost_i.trans ?_⟩
          have hcl := clog_two_sub_le hk_ge2 hs_half
          have hclR : (Nat.clog 2 s.terminals.length : ℝ) ≤
              (Nat.clog 2 W.terminals.length : ℝ) - 1 := by
            have : ((Nat.clog 2 s.terminals.length + 1 : ℕ) : ℝ) ≤
                (Nat.clog 2 W.terminals.length : ℝ) := Nat.cast_le.mpr hcl
            push_cast at this; linarith
          have hnn := (s.toMRDSTInstance hwf_i).optCost_nonneg
          nlinarith
        let masks : List (List Bool) :=
          (List.finRange subs.length).map fun i => (ys.getD i.val none).getD []
        have hmlen : masks.length = subs.length := by simp [masks]
        have hmget_at : ∀ (i : ℕ) (hi : i < subs.length) (m_i : List Bool),
            ys.getD i none = some m_i → masks.getD i [] = m_i := by
          intro i hi m_i hm_i
          rw [List.getD_eq_getElem _ _ (by rw [hmlen]; exact hi)]
          simp only [masks, List.getElem_map, List.getElem_finRange, Fin.val_cast, hm_i,
            Option.getD_some]
        have hmget : ∀ (i : ℕ) (hi : i < ys.length), ys.getD i none = some (masks.getD i []) := by
          intro i hi
          have hi' : i < subs.length := hylen ▸ hi
          obtain ⟨m_i, -, hm_i, -, -, -⟩ := hsub_ih i hi'
          rw [hmget_at i hi' m_i hm_i, hm_i]
        have hfold_eq := foldl_option_orMask_eq_some ys masks (maskOfIds costs.length Tids)
          (hmlen.trans hylen.symm) hmget
        obtain ⟨Fmerged, -, -, hmerged_cost⟩ := hmerge_full.1 masks hmlen fun i hi => by
          obtain ⟨m_i, F_i, hm_i, hrep_i, hfeas_i, -⟩ := hsub_ih i hi
          rw [hmget_at i hi m_i hm_i]
          exact ⟨F_i, hrep_i, hfeas_i⟩
        -- Sum the IH bounds across all subinstances.
        have hsum_masks : (masks.map fun bm => (maskCost costs bm : ℝ)).sum ≤
            (6 * ((Nat.clog 2 W.terminals.length : ℝ) - 1) + 1) * M.optCost := by
          have hlist_eq : (masks.map fun bm => (maskCost costs bm : ℝ)) =
              List.ofFn (fun i : Fin subs.length =>
                (maskCost costs (masks.getD i.val []) : ℝ)) := by
            apply List.ext_getElem (by simp [hmlen])
            intro k hk1 hk2
            have hk' : k < subs.length := by simpa [hmlen] using hk1
            simp only [List.getElem_map, List.getElem_ofFn]
            rw [List.getD_eq_getElem _ _ (by omega)]
          rw [hlist_eq, List.sum_ofFn]
          have hsum_le : ∑ i : Fin subs.length, (maskCost costs (masks.getD i.val []) : ℝ) ≤
              ∑ i : Fin subs.length,
                (6 * ((Nat.clog 2 W.terminals.length : ℝ) - 1) + 1) *
                  ((subs[i.val]'i.isLt).toMRDSTInstance
                    (buildSubInsts_wellFormed hwf' hr0_T (List.getElem_mem i.isLt))).optCost := by
            refine Finset.sum_le_sum fun i _ => ?_
            obtain ⟨m_i, -, hm_i, -, -, hcost_i⟩ := hsub_ih i.val i.isLt
            rw [hmget_at i.val i.isLt m_i hm_i]
            exact hcost_i
          rw [← Finset.mul_sum] at hsum_le
          have hclog1 : (1 : ℝ) ≤ (Nat.clog 2 W.terminals.length : ℝ) := by
            have h1 : 1 ≤ Nat.clog 2 W.terminals.length := by
              by_contra h0
              have hc0 : Nat.clog 2 W.terminals.length = 0 := by omega
              have hle := Nat.le_pow_clog (by decide : 1 < 2) W.terminals.length
              rw [hc0, pow_zero] at hle; omega
            exact_mod_cast h1
          have hcoeff_nn : 0 ≤ 6 * ((Nat.clog 2 W.terminals.length : ℝ) - 1) + 1 := by linarith
          exact hsum_le.trans (mul_le_mul_of_nonneg_left (hsub_opt_sum.trans hopt') hcoeff_nn)
        have hmerged_bound :
            (maskCost costs (masks.foldl orMask (maskOfIds costs.length Tids)) : ℝ) ≤
              (6 * (Nat.clog 2 W.terminals.length : ℝ) + 1) * M.optCost := by
          rw [hW'est] at hTcost
          linarith
        rw [hfold_eq] at hpick
        obtain ⟨mask, hpm, hm_le⟩ := pickCheaperMask_le_right (s₁ := y₁) rfl
        have hym : y = some mask := hpick.trans hpm
        rw [hym] at he
        obtain ⟨F, hrepF, hfeasF⟩ :=
          algo1Scheme_sound false costs W₀ W hwf hids hP (fun _ => ⟨r₀, hR⟩) he
        exact ⟨mask, F, hym, hrepF, hfeasF, (Nat.cast_le.mpr hm_le).trans hmerged_bound⟩

/-! ### Polynomial-Time Lemma 13 (Multi-Rooted Planar MR-DST) -/

/-- **Polynomial-Time Lemma 13**:
on any well-formed, planar, multi-rooted `WorkInst` `W` with `W.SubOf W₀`, valid original edge IDs,
positive integer edge costs `≥ 1`, nonempty terminal set, and `M.optCost ≤ W.est`, `algo1Scheme
true` evaluates to `some mask` representing a feasible solution `F` of cost at most
`(8 · (R + ⌈log₂ k⌉) + 1) · M.optCost`. -/
theorem algo1Scheme_approx_multi (costs : List ℕ) (W₀ : WorkInst) :
    ∀ (W : WorkInst) (hwf : W.WellFormed),
      W.SubOf W₀ →
      W.OrigIdsValid costs →
      IsPlanar (W.toMRDSTInstance hwf).graph →
      (∀ e ∈ W.edges, 1 ≤ e.2.1) →
      W.terminals ≠ [] →
      (W.toMRDSTInstance hwf).Feasible →
      (W.toMRDSTInstance hwf).optCost ≤ (W.est : ℝ) →
      ∀ {y : Option (List Bool)} {N H : ℕ},
        (algo1Scheme true).Eval (algo1Inv costs W₀) (costs, W) y N H →
        ∃ (mask : List Bool) (F : Finset (Fin (W.toMRDSTInstance hwf).graph.edges.length)),
          y = some mask ∧
          MaskRepresents W hwf costs.length mask F ∧
          (W.toMRDSTInstance hwf).IsFeasible F ∧
          (maskCost costs mask : ℝ) ≤
            (8 * ((W.roots.length : ℝ) + (Nat.clog 2 W.terminals.length : ℝ)) + 1) *
              (W.toMRDSTInstance hwf).optCost := by
  intro W
  induction hm : W.est + W.terminals.length using Nat.strong_induction_on generalizing W with
  | _ m ih =>
    intro hwf hsub hids hP hpos hTne hF hopt y N H he
    let M := W.toMRDSTInstance hwf
    obtain ⟨optNat, hoptEq, hoptPosFn⟩ := workInst_optCost_nat W hwf hF
    have hoptPos : 1 ≤ optNat := hoptPosFn hpos hTne
    have he_pos : 1 ≤ W.est := by
      rw [hoptEq] at hopt
      have hle : optNat ≤ W.est := Nat.cast_le.mp hopt
      omega
    by_cases hk1 : W.terminals.length ≤ 1
    · have hleaf : algo1IsLeaf (costs, W) = true :=
        (algo1IsLeaf_eq_true_iff (costs, W)).mpr (Or.inr hk1)
      have hy_eq : y = algo1Leaf (costs, W) := by
        rcases he with ⟨-, -, ⟨-, heq, -, -⟩ | ⟨hf, -, -, -, -, -, -, -⟩⟩
        · exact heq
        · change algo1IsLeaf (costs, W) = false at hf; rw [hleaf] at hf; cases hf
      obtain ⟨ids, hst⟩ := (singleTermIds_spec W hwf costs hids hk1).2 hF hopt
      obtain ⟨F, hrep, hfeas, -, hle_opt⟩ := (singleTermIds_spec W hwf costs hids hk1).1 ids hst
      refine ⟨maskOfIds costs.length ids, F, ?_, hrep, hfeas, ?_⟩
      · rw [hy_eq, algo1Leaf_of_le_one hk1, hst]; rfl
      · rw [maskCost_eq_edgeSetCost_of_represents hids hrep]
        have hnn : 0 ≤ M.optCost := M.optCost_nonneg
        nlinarith [Nat.cast_nonneg (α := ℝ) W.roots.length,
          Nat.cast_nonneg (α := ℝ) (Nat.clog 2 W.terminals.length)]
    · have hk_ge2 : 2 ≤ W.terminals.length := by omega
      have hnl : algo1IsLeaf (costs, W) = false :=
        (algo1IsLeaf_eq_false_iff (costs, W)).mpr ⟨he_pos, hk_ge2⟩
      obtain ⟨y₁, N₁, H₁, hy₁_eval, hbody⟩ := algo1Scheme_eval_nonleaf he hnl
      let W₁ : WorkInst := { W with est := W.est / 2 }
      have hW₁_lt : W₁.est + W₁.terminals.length < m := by
        change W.est / 2 + W.terminals.length < m; omega
      by_cases hhalf : M.optCost ≤ ((W.est / 2 : ℕ) : ℝ)
      · obtain ⟨m₁, -, hm₁_eq, -, -, hm₁_cost⟩ :=
          ih (W₁.est + W₁.terminals.length) hW₁_lt W₁ rfl hwf (hsub.withEst (Nat.div_le_self _ 2))
            hids hP hpos hTne hF hhalf hy₁_eval
        have hpick_left : ∃ mask, y = some mask ∧ maskCost costs mask ≤ maskCost costs m₁ := by
          cases hpr : pruneWorkInst W with
          | none =>
            rw [hpr] at hbody; dsimp only at hbody
            obtain ⟨mask, hpm, hle⟩ := pickCheaperMask_le_left (s₂ := none) hm₁_eq
            exact ⟨mask, hbody.trans hpm, hle⟩
          | some W' =>
            rw [hpr] at hbody; dsimp only at hbody
            cases hsep : algo1Sep true W' with
            | none =>
              rw [hsep] at hbody; dsimp only at hbody
              obtain ⟨mask, hpm, hle⟩ := pickCheaperMask_le_left (s₂ := none) hm₁_eq
              exact ⟨mask, hbody.trans hpm, hle⟩
            | some res =>
              rcases res with ⟨Tverts, ⟨Tids, rT⟩⟩
              rw [hsep] at hbody; dsimp only at hbody
              obtain ⟨ys, -, -, hpick⟩ := hbody
              obtain ⟨mask, hpm, hle⟩ := pickCheaperMask_le_left hm₁_eq
              exact ⟨mask, hpick.trans hpm, hle⟩
        obtain ⟨mask, hym, hm_le⟩ := hpick_left
        rw [hym] at he
        obtain ⟨F, hrepF, hfeasF⟩ :=
          algo1Scheme_sound true costs W₀ W hwf hids hP (fun h => by cases h) he
        exact ⟨mask, F, hym, hrepF, hfeasF, (Nat.cast_le.mpr hm_le).trans hm₁_cost⟩
      · have hest_le_2opt : (W.est : ℝ) ≤ 2 * M.optCost := by
          rw [hoptEq] at hhalf ⊢
          have hlt : W.est / 2 < optNat := Nat.cast_lt.mp (not_le.mp hhalf)
          have hnat : W.est ≤ 2 * optNat := by omega
          exact_mod_cast hnat
        obtain ⟨W', hpr⟩ := (pruneWorkInst_spec W hwf).2 hF hopt
        rw [hpr] at hbody; dsimp only at hbody
        obtain ⟨hwf', hW'R, hW'T, hW'est, hP'fn, hdist', -, hpr_opt⟩ :=
          (pruneWorkInst_spec W hwf).1 W' hpr
        have hP' : IsPlanar (W'.toMRDSTInstance hwf').graph := hP'fn hP
        have hW'_sub := pruneWorkInst_subOf hsub hpr
        have hids' : W'.OrigIdsValid costs := hW'_sub.2.2.2.2 costs hids
        obtain ⟨hF', hopt'⟩ := hpr_opt hF hopt
        have hpos' : ∀ e ∈ W'.edges, 1 ≤ e.2.1 := fun e heW' =>
          hpos e (pruneWorkInst_edges_sub hpr e heW')
        obtain ⟨Tverts, Tids, rT, T, hfm, hrTT, hTv_eq, hTmask, hTcost, -⟩ :=
          findMultiRootSep_spec W' hwf' costs hids' hP'
            (fun v hv => by rw [hW'est]; exact hdist' v hv)
        have hsep : algo1Sep true W' = some (Tverts, (Tids, rT)) := hfm
        rw [hsep] at hbody; dsimp only at hbody
        obtain ⟨ys, hylen, hyeval, hpick⟩ := hbody
        let subs := buildSubInsts W' Tverts rT
        have hrT_T : rT ∈ Tverts := List.mem_toFinset.mp (hTv_eq.symm ▸ hrTT)
        have huncond := findMultiRootSep_uncond hfm
        have hsubs_subOf := buildSubInsts_subOf hW'_sub.1 huncond.1 hrT_T hwf'.2.1
        have hU_le_R : T.usedRoots.card ≤ W.roots.length := by
          have hcardR : (W'.toMRDSTInstance hwf').roots.card = W.roots.length := by
            change W'.roots.toFinset.card = W.roots.length
            rw [hW'R, List.toFinset_card_of_nodup hwf.2.2.2.2.1]
          exact (Finset.card_le_card T.usedRoots_sub).trans_eq hcardR
        have hmerge_full := buildSubInsts_merge_spec W' hwf' costs hids' Tverts Tids rT hrT_T
          T.arbEdges
          (fun e he => by
            obtain ⟨r, hrU, her⟩ := T.mem_arbEdges_iff.mp he
            exact ⟨List.mem_toFinset.mp (hTv_eq.symm ▸
                T.mem_verts_iff.mpr ⟨r, hrU, ((T.comp r hrU).edges_in e her).1⟩),
              List.mem_toFinset.mp (hTv_eq.symm ▸
                T.mem_verts_iff.mpr ⟨r, hrU, ((T.comp r hrU).edges_in e her).2⟩)⟩)
          (fun v hv => by
            obtain ⟨r, hrU, hreach⟩ := T.reachable_in_arbEdges (hTv_eq ▸ List.mem_toFinset.mpr hv)
            exact ⟨r, T.usedRoots_sub hrU, hreach⟩)
          hTmask
        obtain ⟨hsub_feas, hsub_opt_sum⟩ := hmerge_full.2 hF'
        -- Apply IH to every subinstance `subs[i]`.
        have hsub_ih : ∀ (i : ℕ) (hi : i < subs.length),
            let hwf_i := buildSubInsts_wellFormed hwf' hrT_T (List.getElem_mem hi)
            ∃ (m_i : List Bool)
              (F_i : Finset (Fin ((subs[i]'hi).toMRDSTInstance hwf_i).graph.edges.length)),
              ys.getD i none = some m_i ∧
              MaskRepresents (subs[i]'hi) hwf_i costs.length m_i F_i ∧
              ((subs[i]'hi).toMRDSTInstance hwf_i).IsFeasible F_i ∧
              (maskCost costs m_i : ℝ) ≤
                (8 * ((W.roots.length : ℝ) + (Nat.clog 2 W.terminals.length : ℝ) -
                    (T.usedRoots.card : ℝ)) + 1) *
                  ((subs[i]'hi).toMRDSTInstance hwf_i).optCost := by
          intro i hi hwf_i
          let s := subs[i]'hi
          have hs_mem : s ∈ subs := List.getElem_mem hi
          have hs_sub := hsubs_subOf.1 s hs_mem
          obtain ⟨hwf_s', hPs, hRle⟩ :=
            buildSubInsts_isPlanar_multi W' hwf' hP' T Tverts rT hTv_eq hrTT s hs_mem
          rw [hW'R] at hRle
          have hs_est : s.est = W.est := hs_sub.2.2.1.trans hW'est
          have hs_half : 2 * s.terminals.length ≤ W.terminals.length := by
            rw [← hW'T]; exact huncond.2.2 s hs_mem
          have hs_lt : s.est + s.terminals.length < m := by omega
          have hs_Tne : s.terminals ≠ [] := by
            have := hs_sub.2.1; intro h0; rw [h0] at this; simp at this
          have hs_pos : ∀ e ∈ s.edges, 1 ≤ e.2.1 := by
            intro e he_s
            obtain ⟨C, -, hCeq⟩ := List.mem_map.mp hs_mem
            rw [← hCeq, buildOneSubInst_edges] at he_s
            obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he_s
            exact hpos' e₀ (List.mem_filter.mp he₀).1
          have hs_opt_le : (s.toMRDSTInstance hwf_i).optCost ≤ (s.est : ℝ) := by
            have hle_sum : (s.toMRDSTInstance hwf_i).optCost ≤
                ∑ j : Fin subs.length,
                  ((subs[j.val]'j.isLt).toMRDSTInstance
                    (buildSubInsts_wellFormed hwf' hrT_T (List.getElem_mem j.isLt))).optCost :=
              Finset.single_le_sum (f := fun j : Fin subs.length =>
                ((subs[j.val]'j.isLt).toMRDSTInstance
                  (buildSubInsts_wellFormed hwf' hrT_T (List.getElem_mem j.isLt))).optCost)
                (fun j _ => ((subs[j.val]'j.isLt).toMRDSTInstance _).optCost_nonneg)
                (Finset.mem_univ (⟨i, hi⟩ : Fin subs.length))
            rw [hs_est]
            exact hle_sum.trans (hsub_opt_sum.trans (hopt'.trans hopt))
          obtain ⟨Ni, Hi, hev_i⟩ := hyeval i hi
          obtain ⟨m_i, F_i, hys_i, hrep_i, hfeas_i, hcost_i⟩ :=
            ih (s.est + s.terminals.length) hs_lt s rfl hwf_i hs_sub.1
              (hs_sub.2.2.2 costs hids') hPs hs_pos hs_Tne (hsub_feas i hi) hs_opt_le hev_i
          refine ⟨m_i, F_i, hys_i, hrep_i, hfeas_i, hcost_i.trans ?_⟩
          have hcl := clog_two_sub_le hk_ge2 hs_half
          have hR_R : (s.roots.length : ℝ) ≤ (W.roots.length : ℝ) - (T.usedRoots.card : ℝ) + 1 := by
            have h1 : (s.roots.length : ℝ) ≤
                ((W.roots.length - T.usedRoots.card + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hRle
            rw [Nat.cast_add, Nat.cast_sub hU_le_R, Nat.cast_one] at h1
            exact h1
          have hclR : (Nat.clog 2 s.terminals.length : ℝ) ≤
              (Nat.clog 2 W.terminals.length : ℝ) - 1 := by
            have : ((Nat.clog 2 s.terminals.length + 1 : ℕ) : ℝ) ≤
                (Nat.clog 2 W.terminals.length : ℝ) := Nat.cast_le.mpr hcl
            push_cast at this; linarith
          have hnn := (s.toMRDSTInstance hwf_i).optCost_nonneg
          nlinarith
        let masks : List (List Bool) :=
          (List.finRange subs.length).map fun i => (ys.getD i.val none).getD []
        have hmlen : masks.length = subs.length := by simp [masks]
        have hmget_at : ∀ (i : ℕ) (hi : i < subs.length) (m_i : List Bool),
            ys.getD i none = some m_i → masks.getD i [] = m_i := by
          intro i hi m_i hm_i
          rw [List.getD_eq_getElem _ _ (by rw [hmlen]; exact hi)]
          simp only [masks, List.getElem_map, List.getElem_finRange, Fin.val_cast, hm_i,
            Option.getD_some]
        have hmget : ∀ (i : ℕ) (hi : i < ys.length), ys.getD i none = some (masks.getD i []) := by
          intro i hi
          have hi' : i < subs.length := hylen ▸ hi
          obtain ⟨m_i, -, hm_i, -, -, -⟩ := hsub_ih i hi'
          rw [hmget_at i hi' m_i hm_i, hm_i]
        have hfold_eq := foldl_option_orMask_eq_some ys masks (maskOfIds costs.length Tids)
          (hmlen.trans hylen.symm) hmget
        obtain ⟨Fmerged, -, -, hmerged_cost⟩ := hmerge_full.1 masks hmlen fun i hi => by
          obtain ⟨m_i, F_i, hm_i, hrep_i, hfeas_i, -⟩ := hsub_ih i hi
          rw [hmget_at i hi m_i hm_i]
          exact ⟨F_i, hrep_i, hfeas_i⟩
        have hsum_masks : (masks.map fun bm => (maskCost costs bm : ℝ)).sum ≤
            (8 * ((W.roots.length : ℝ) + (Nat.clog 2 W.terminals.length : ℝ) -
              (T.usedRoots.card : ℝ)) + 1) * M.optCost := by
          have hlist_eq : (masks.map fun bm => (maskCost costs bm : ℝ)) =
              List.ofFn (fun i : Fin subs.length =>
                (maskCost costs (masks.getD i.val []) : ℝ)) := by
            apply List.ext_getElem (by simp [hmlen])
            intro k hk1 hk2
            have hk' : k < subs.length := by simpa [hmlen] using hk1
            simp only [List.getElem_map, List.getElem_ofFn]
            rw [List.getD_eq_getElem _ _ (by omega)]
          rw [hlist_eq, List.sum_ofFn]
          have hsum_le : ∑ i : Fin subs.length, (maskCost costs (masks.getD i.val []) : ℝ) ≤
              ∑ i : Fin subs.length,
                (8 * ((W.roots.length : ℝ) + (Nat.clog 2 W.terminals.length : ℝ) -
                    (T.usedRoots.card : ℝ)) + 1) *
                  ((subs[i.val]'i.isLt).toMRDSTInstance
                    (buildSubInsts_wellFormed hwf' hrT_T (List.getElem_mem i.isLt))).optCost := by
            refine Finset.sum_le_sum fun i _ => ?_
            obtain ⟨m_i, -, hm_i, -, -, hcost_i⟩ := hsub_ih i.val i.isLt
            rw [hmget_at i.val i.isLt m_i hm_i]
            exact hcost_i
          rw [← Finset.mul_sum] at hsum_le
          have hU_R : (T.usedRoots.card : ℝ) ≤ (W.roots.length : ℝ) := Nat.cast_le.mpr hU_le_R
          have hcoeff_nn : 0 ≤ 8 * ((W.roots.length : ℝ) + (Nat.clog 2 W.terminals.length : ℝ) -
              (T.usedRoots.card : ℝ)) + 1 := by
            linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 W.terminals.length)]
          exact hsum_le.trans (mul_le_mul_of_nonneg_left (hsub_opt_sum.trans hopt') hcoeff_nn)
        have hmerged_bound :
            (maskCost costs (masks.foldl orMask (maskOfIds costs.length Tids)) : ℝ) ≤
              (8 * ((W.roots.length : ℝ) + (Nat.clog 2 W.terminals.length : ℝ)) + 1) *
                M.optCost := by
          rw [hW'est] at hTcost
          have hTcost2 : edgeSetCost (W'.toMRDSTInstance hwf').cost T.arbEdges ≤
              8 * (T.usedRoots.card : ℝ) * M.optCost := by
            have hU_nn : (0 : ℝ) ≤ (T.usedRoots.card : ℝ) := Nat.cast_nonneg _
            nlinarith
          linarith
        rw [hfold_eq] at hpick
        obtain ⟨mask, hpm, hm_le⟩ := pickCheaperMask_le_right (s₁ := y₁) rfl
        have hym : y = some mask := hpick.trans hpm
        rw [hym] at he
        obtain ⟨F, hrepF, hfeasF⟩ :=
          algo1Scheme_sound true costs W₀ W hwf hids hP (fun h => by cases h) he
        exact ⟨mask, F, hym, hrepF, hfeasF, (Nat.cast_le.mpr hm_le).trans hmerged_bound⟩

end Papers.arxiv_2302_04747
