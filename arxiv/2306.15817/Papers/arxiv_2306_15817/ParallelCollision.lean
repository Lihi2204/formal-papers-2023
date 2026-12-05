module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, Wei Zhan, "Randomized vs.
   Deterministic Separation in Time-Space Tradeoffs of Multi-Output Functions",
   arXiv:2306.15817, https://arxiv.org/abs/2306.15817. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15817.ParallelCollisionDefs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallelized Divide-and-Conquer Set Collision (Algorithm 3)

This module proves correctness, output-sensitivity, space, and step bounds for `alg3Machine`
(`ParallelCollisionDefs.lean`), implementing Algorithm 3 (`main.tex:374-400, 422`) of Yu and Zhan
(`arXiv:2306.15817`) under standard Lean axioms.

## Main results

* `exists_alg3_dyadic_machine`: given oblivious deterministic decision branching programs `P h` of
  space `S₀` and time `Tlev h` computing `ListDistinctness` on all `2 ^ h`-slices (`1 ≤ h ≤ K / 2`),
  `alg3Machine` outputs `m = min k |setCollision A B|` distinct collisions in space
  `O(p · (K² + S₀) + log |E|)` and at most
  `(nG² + (K / 2) · (m / p + 1)) · (8 p + ∑_{h=1}^{K/2} (Tlev h · g · 2^(K/2 - h) + 1))` steps.
-/

public section

namespace Papers.arxiv_2306_15817

open PaperLib

private theorem alg3_batch_zero_spec {K k p S₀ Tmax : ℕ} {E : Type}
    [DecidableEq E] [Nonempty E]
    (hK : 2 ≤ K) (hp : 1 ≤ p) (hBp : 4 * p ≤ 2 ^ K)
    (Tlev : ℕ → ℕ) (hTlev : ∀ h, 1 ≤ h → h ≤ K / 2 → Tlev h ≤ Tmax)
    (P : (h : ℕ) → DecisionBranchingProgram (Fin (2 ^ h) ⊕ Fin (2 ^ h)) E)
    (hPTS : ∀ h, 1 ≤ h → h ≤ K / 2 → (P h).HasTimeSpace S₀ (Tlev h))
    (hPobl : ∀ h, 1 ≤ h → h ≤ K / 2 → (P h).IsOblivious)
    (A B : Fin (2 ^ K) → E) :
    let prm := alg3_params hK hp hBp
    let g := 2 * Nat.sqrt p
    let M₀ := 2 ^ (K - K / 2)
    let nG := (M₀ + g - 1) / g
    let startOf : (h : ℕ) → 1 ≤ h → h ≤ K / 2 → Fin (2 ^ S₀) := fun h h1 h2 ↦
      ((P h).start).castLE (((TerminalBranchingProgram.hasTimeSpace_iff _).mp (hPTS h h1 h2)).2 0)
    let M := alg3Machine (k := k) hK hp hBp Tlev hTlev P hPTS hPobl
    let localCost : ℕ → ℕ :=
      fun r ↦ if r = 0 then 2 * (4 * p) else Tlev r * (g * 2 ^ (K / 2 - r)) + 1
    ∀ (hh2 : 0 ≤ K / 2) (grp : Fin (nG * nG))
      (qLen qPos : Fin (K / 2 + 1) → Fin (4 * (4 * p) + 1))
      (qBuf : Fin (K / 2 + 1) → Fin (4 * (4 * p)) → Fin (2 ^ K) × Fin (2 ^ K))
      (_hclean : ∀ i : Fin (K / 2 + 1), i.val ≤ 0 →
        qLen i = 0 ∧ qPos i = 0 ∧ qBuf i = fun _ ↦ (⟨0, prm.1⟩, ⟨0, prm.1⟩))
      (bLen : Fin (4 * p + 1)) (_hbpos : 1 ≤ bLen.val)
      (bBuf : Fin (4 * p) → Fin (2 ^ K) × Fin (2 ^ K))
      (_hvalid : ∀ r : Fin (4 * p), r.val < bLen.val → alg3ValidPt K p nG grp 0 (bBuf r))
      (_hinj : ∀ r₁ r₂ : Fin (4 * p), r₁.val < bLen.val → r₂.val < bLen.val →
        bBuf r₁ = bBuf r₂ → r₁ = r₂)
      (c : Fin (k + 1)) (_hc : c.val < k),
      let Cbatch :=
        (Finset.univ.filter fun r : Fin (4 * p) ↦ r.val < bLen.val).biUnion fun r ↦
          alg3PtColl p nG A B grp 0 (bBuf r)
      let m := min (k - c.val) Cbatch.card
      ∃ (t : ℕ) (out : List (Fin (2 ^ K) × Fin (2 ^ K) × E)) (fullC partC : ℕ → ℕ),
        M.runSteps (Sum.elim A B) t (alg3Enter prm.2.1 prm.1 (Nat.two_pow_pos S₀) startOf grp
          ⟨0, Nat.lt_succ_of_le hh2⟩ qLen qPos qBuf bLen bBuf c) =
          (alg3Exit prm.2.2.2.2.2.2.2.2.2.2.1 prm.2.1 prm.1 (Nat.two_pow_pos S₀) M₀ g
            prm.2.2.2.2.2.2.2.1 prm.2.2.2.2.2.1 startOf grp ⟨0, Nat.lt_succ_of_le hh2⟩
            qLen qPos qBuf ⟨c.val + m, by omega⟩, out) ∧
        out.Nodup ∧
        out.toFinset ⊆ Cbatch ∧
        out.length = m ∧
        fullC 0 + partC 0 = 1 ∧
        (∀ r < 0,
          p * fullC r ≤ (if c.val + m < k then m else m + p) ∧
          partC r ≤ fullC (r + 1) + partC (r + 1)) ∧
        t ≤ ∑ r ∈ Finset.range (0 + 1), (fullC r + partC r) * localCost r := by
  intro prm g M₀ nG startOf M localCost
  let N := 2 ^ K
  let W := 2 ^ S₀
  let Bcap := 4 * p
  let h₀ := K / 2
  have hN : 0 < N := prm.1
  have hB : 0 < Bcap := prm.2.1
  have hW : 0 < W := Nat.two_pow_pos S₀
  have hgB : g * g ≤ Bcap := prm.2.2.2.2.2.1
  have hgN : g ≤ N := prm.2.2.2.2.2.2.2.1
  have hnG2 : 0 < nG * nG := prm.2.2.2.2.2.2.2.2.2.2.1
  let span : ℕ → ℕ := fun h ↦ g * 2 ^ (h₀ - h)
  let σ := Alg3State (nG * nG) h₀ Bcap N W k Tmax E
  let x := Sum.elim A B
  let validPt := alg3ValidPt K p nG
  let ptColl := alg3PtColl p nG A B
  have hpt_bounds : ∀ grp {h} (hh : h ≤ h₀) {pt}, validPt grp h pt →
      ((grp.val / nG) * span h + pt.1.val) * 2 ^ h + 2 ^ h ≤ N ∧
      ((grp.val % nG) * span h + pt.2.val) * 2 ^ h + 2 ^ h ≤ N :=
    fun _ _ hh _ hv ↦ alg3Pt_bounds hh hv
  have hpt_disj : ∀ grp h {p₁ p₂}, p₁ ≠ p₂ → Disjoint (ptColl grp h p₁) (ptColl grp h p₂) :=
    fun grp h _ _ hne ↦ alg3Pt_disj p nG A B grp h hne
  intro hh2 grp qLen qPos qBuf _ bLen hbpos bBuf hvalid hinj c hc Cbatch m
  let curH : Fin (h₀ + 1) := ⟨0, Nat.lt_succ_of_le hh2⟩
  have hb_le : bLen.val ≤ Bcap := Nat.le_of_lt_succ bLen.isLt
  have hdisj0 : ∀ r₁ r₂ : Fin Bcap, r₁.val < bLen.val → r₂.val < bLen.val → r₁ ≠ r₂ →
      Disjoint (ptColl grp 0 (bBuf r₁)) (ptColl grp 0 (bBuf r₂)) :=
    fun r₁ r₂ h1 h2 hne ↦ hpt_disj grp 0 fun e ↦ hne (hinj r₁ r₂ h1 h2 e)
  -- Prefix loop across `u = 0, ..., bLen.val` leaves!
  have hleaf : ∀ (u : ℕ) (hu : u ≤ bLen.val),
      let Cu := (Finset.univ.filter fun r : Fin Bcap ↦ r.val < u).biUnion fun r ↦
        ptColl grp 0 (bBuf r)
      let mu := min (k - c.val) Cu.card
      ∃ (tu : ℕ) (outu : List (Fin N × Fin N × E)),
        M.runSteps x tu
          (alg3Enter hB hN hW startOf grp curH qLen qPos qBuf bLen bBuf c) =
          ((if c.val + mu = k then alg3Halt hnG2 hB hN hW ⟨k, Nat.lt_succ_self k⟩
            else if hu' : u < bLen.val then
              (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, (fun _ ↦ ⟨0, hW⟩),
                ⟨c.val + mu, by omega⟩, Sum.inl ⟨u, lt_of_lt_of_le hu' hb_le⟩)
            else
              alg3Exit hnG2 hB hN hW M₀ g hgN hgB startOf grp curH qLen qPos qBuf
                ⟨c.val + mu, by omega⟩), outu) ∧
        outu.Nodup ∧
        outu.toFinset ⊆ Cu ∧
        outu.length = mu ∧
        tu ≤ 2 * u := by
    intro u
    induction u with
    | zero =>
      intro _ Cu mu
      have hmu : mu = 0 := by simp [mu, Cu]
      have hnk : c.val + mu ≠ k := by omega
      refine ⟨0, [], ?_, List.nodup_nil, Finset.empty_subset _, by simp [hmu], le_rfl⟩
      have h0lt : 0 < bLen.val := hbpos
      have hcf : (⟨c.val + mu, by omega⟩ : Fin (k + 1)) = c := Fin.ext (by simp [hmu])
      rw [AdaptiveQueryMachine.runSteps_zero, ite_eq_right hnk, dite_eq_left h0lt, hcf]
      exact Prod.ext (alg3Enter_zero hB hN hW startOf grp qLen qPos qBuf bLen bBuf c) rfl
    | succ u ihu =>
      intro hu Cu1 mu1
      have hu' : u < bLen.val := hu
      let ru : Fin Bcap := ⟨u, lt_of_lt_of_le hu' hb_le⟩
      let Cu := (Finset.univ.filter fun r : Fin Bcap ↦ r.val < u).biUnion fun r ↦
        ptColl grp 0 (bBuf r)
      let mu := min (k - c.val) Cu.card
      obtain ⟨tu, outu, hrunu, hndu, hsubu, hlenu, htu⟩ := ihu hu'.le
      have hCu1 : Cu1 = Cu ∪ ptColl grp 0 (bBuf ru) := by
        dsimp only [Cu1, Cu]
        have hf : (Finset.univ.filter fun r : Fin Bcap ↦ r.val < u + 1) =
            insert ru (Finset.univ.filter fun r : Fin Bcap ↦ r.val < u) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Fin.ext_iff, ru]; omega
        rw [hf, Finset.biUnion_insert, Finset.union_comm]
      have hd_u : Disjoint Cu (ptColl grp 0 (bBuf ru)) :=
        disj_biUnion_left fun r hr ↦
          hdisj0 r ru ((Finset.mem_filter.mp hr).2.trans hu') hu' fun e ↦ by
            have := (Finset.mem_filter.mp hr).2; rw [e] at this; exact Nat.lt_irrefl u this
      have hcard1 : Cu1.card = Cu.card + (ptColl grp 0 (bBuf ru)).card := by
        rw [hCu1, Finset.card_union_of_disjoint hd_u]
      by_cases hhit : c.val + mu = k
      · have hmu1 : mu1 = mu := by dsimp [mu1, mu] at hhit ⊢; rw [hcard1]; omega
        refine ⟨tu, outu, ?_, hndu,
          hsubu.trans (by rw [hCu1]; exact Finset.subset_union_left),
          hlenu.trans hmu1.symm, htu.trans (by omega)⟩
        rw [hrunu, ite_eq_left hhit, ite_eq_left (hmu1 ▸ hhit)]
      · have hlt_k : c.val + mu < k := by dsimp [mu] at hhit ⊢; omega
        have hmu_eq : mu = Cu.card := by dsimp [mu] at hlt_k ⊢; omega
        have hv := hvalid ru hu'
        have hb0 := hpt_bounds grp hh2 hv
        let s := (grp.val / nG) * span 0 + (bBuf ru).1.val
        let s' := (grp.val % nG) * span 0 + (bBuf ru).2.val
        have hs : s < N := by simp only [pow_zero, mul_one] at hb0; omega
        have hs' : s' < N := by simp only [pow_zero, mul_one] at hb0; omega
        have hpt1 : ptColl grp 0 (bBuf ru) =
            if A ⟨s, hs⟩ = B ⟨s', hs'⟩ then {(⟨s, hs⟩, ⟨s', hs'⟩, A ⟨s, hs⟩)} else ∅ := by
          change squareCollisions A B (2 ^ 0)
            (((grp.val / nG) * (2 * Nat.sqrt p * 2 ^ (K / 2 - 0)) + (bBuf ru).1.val) * 2 ^ 0)
            (((grp.val % nG) * (2 * Nat.sqrt p * 2 ^ (K / 2 - 0)) + (bBuf ru).2.val) * 2 ^ 0) =
            _
          simpa [pow_zero, s, s', span, g, h₀] using squareCollisions_one A B hs hs'
        let st_u : σ := (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf,
          (fun _ ↦ ⟨0, hW⟩), ⟨c.val + mu, by omega⟩, Sum.inl ru)
        by_cases heq : A ⟨s, hs⟩ = B ⟨s', hs'⟩
        · have hmu1 : mu1 = mu + 1 := by
            dsimp [mu1]; rw [hcard1, hpt1, ite_eq_left heq, Finset.card_singleton, ← hmu_eq]
            omega
          let triple : Fin N × Fin N × E := (⟨s, hs⟩, ⟨s', hs'⟩, A ⟨s, hs⟩)
          have h2step : M.runSteps x 2 st_u =
              ((if c.val + mu1 = k then alg3Halt hnG2 hB hN hW ⟨k, Nat.lt_succ_self k⟩
                else if hu1 : u + 1 < bLen.val then
                  (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, (fun _ ↦ ⟨0, hW⟩),
                    ⟨c.val + mu1, by omega⟩, Sum.inl ⟨u + 1, lt_of_lt_of_le hu1 hb_le⟩)
                else alg3Exit hnG2 hB hN hW M₀ g hgN hgB startOf grp curH qLen qPos qBuf
                  ⟨c.val + mu1, by omega⟩), [triple]) := by
            have hraw := alg3Machine_leaf_step2_eq (k := k) (Tmax := Tmax) hK hp hBp Tlev hTlev
              P hPTS hPobl A B grp qLen qPos qBuf bLen bBuf (lt_of_lt_of_le hu' hb_le) hlt_k
              hs hs' heq
            have hc1 : c.val + mu + 1 = c.val + mu1 := by omega
            have hfin : (⟨c.val + mu + 1, Nat.lt_succ_of_le hlt_k⟩ : Fin (k + 1)) =
                ⟨c.val + mu1, by omega⟩ := Fin.ext hc1
            refine hraw.trans (Prod.ext ?_ rfl)
            by_cases hk1 : c.val + mu1 = k
            · rw [ite_eq_left (hc1.trans hk1), ite_eq_left hk1]
            · rw [ite_eq_right (hc1.symm ▸ hk1), ite_eq_right hk1]
              split_ifs <;> rw [hfin]
          refine ⟨tu + 2, outu ++ [triple], ?_, ?_, ?_,
            by rw [List.length_append, hlenu, List.length_singleton, hmu1], by omega⟩
          · rw [AdaptiveQueryMachine.runSteps_add, hrunu]
            dsimp only
            rw [ite_eq_right hhit, dite_eq_left hu', h2step]
          · refine List.nodup_append.mpr
              ⟨hndu, List.nodup_singleton _, fun a hau b hbt hab ↦ ?_⟩
            subst hab
            rw [List.mem_singleton] at hbt; subst hbt
            refine Finset.disjoint_left.mp hd_u (hsubu (List.mem_toFinset.mpr hau)) ?_
            rw [hpt1, ite_eq_left heq]; exact Finset.mem_singleton_self _
          · rw [List.toFinset_append, hCu1, hpt1, ite_eq_left heq]
            exact Finset.union_subset_union hsubu fun z hz ↦
              Finset.mem_singleton.mpr (List.mem_singleton.mp (List.mem_toFinset.mp hz))
        · have hmu1 : mu1 = mu := by
            dsimp [mu1]; rw [hcard1, hpt1, ite_eq_right heq, Finset.card_empty, add_zero]
          have h2step : M.runSteps x 2 st_u =
              ((if hu1 : u + 1 < bLen.val then
                  (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, (fun _ ↦ ⟨0, hW⟩),
                    ⟨c.val + mu, by omega⟩, Sum.inl ⟨u + 1, lt_of_lt_of_le hu1 hb_le⟩)
                else alg3Exit hnG2 hB hN hW M₀ g hgN hgB startOf grp curH qLen qPos qBuf
                  ⟨c.val + mu, by omega⟩), []) :=
            alg3Machine_leaf_step2_ne (k := k) (Tmax := Tmax) hK hp hBp Tlev hTlev P hPTS
              hPobl A B grp qLen qPos qBuf bLen bBuf (lt_of_lt_of_le hu' hb_le) hlt_k hs hs'
              heq
          refine ⟨tu + 2, outu, ?_, hndu,
            hsubu.trans (by rw [hCu1]; exact Finset.subset_union_left),
            hlenu.trans hmu1.symm, by omega⟩
          rw [AdaptiveQueryMachine.runSteps_add, hrunu]
          dsimp only
          have hcf : (⟨c.val + mu, by omega⟩ : Fin (k + 1)) = ⟨c.val + mu1, by omega⟩ :=
            Fin.ext (congrArg (c.val + ·) hmu1.symm)
          rw [ite_eq_right hhit, dite_eq_left hu', h2step, List.append_nil,
            ite_eq_right (hmu1 ▸ hhit)]
          congr 1
          split_ifs <;> rw [hcf]
  obtain ⟨tb, outb, hrunb, hndb, hsubb, hlenb, htb⟩ := hleaf bLen.val le_rfl
  let fullC : ℕ → ℕ := fun r ↦ if r = 0 ∧ bLen.val = Bcap then 1 else 0
  let partC : ℕ → ℕ := fun r ↦ if r = 0 ∧ bLen.val < Bcap then 1 else 0
  have hfp1 : fullC 0 + partC 0 = 1 := by
    dsimp [fullC, partC]
    by_cases he : bLen.val = Bcap
    · simp [he]
    · have : bLen.val < Bcap := by omega
      simp [he, this]
  refine ⟨tb, outb, fullC, partC, ?_, hndb, hsubb, hlenb, hfp1,
    fun r hr ↦ (Nat.not_lt_zero r hr).elim, ?_⟩
  · rw [hrunb]
    congr 1
    by_cases hhit : c.val + m = k
    · rw [ite_eq_left hhit, alg3Exit_of_eq (c := ⟨c.val + m, by omega⟩) hnG2 hB hN hW M₀ g hgN
        hgB startOf grp curH qLen qPos qBuf hhit]
    · have hnb : ¬(bLen.val < bLen.val) := Nat.lt_irrefl _
      rw [ite_eq_right hhit, dite_eq_right hnb]
  · rw [Finset.range_one, Finset.sum_singleton, hfp1, one_mul]
    dsimp only [localCost]
    rw [ite_eq_left rfl]
    exact htb.trans (Nat.mul_le_mul_left 2 hb_le)

private theorem alg3_batch_spec {K k p S₀ Tmax : ℕ} {E : Type}
    [DecidableEq E] [Nonempty E]
    (hK : 2 ≤ K) (hp : 1 ≤ p) (hBp : 4 * p ≤ 2 ^ K)
    (Tlev : ℕ → ℕ) (hTlev : ∀ h, 1 ≤ h → h ≤ K / 2 → Tlev h ≤ Tmax)
    (P : (h : ℕ) → DecisionBranchingProgram (Fin (2 ^ h) ⊕ Fin (2 ^ h)) E)
    (hPTS : ∀ h, 1 ≤ h → h ≤ K / 2 → (P h).HasTimeSpace S₀ (Tlev h))
    (hPobl : ∀ h, 1 ≤ h → h ≤ K / 2 → (P h).IsOblivious)
    (A B : Fin (2 ^ K) → E)
    (hP_ok : ∀ (h s s' : ℕ) (hs : s + 2 ^ h ≤ 2 ^ K) (hs' : s' + 2 ^ h ≤ 2 ^ K),
      1 ≤ h → h ≤ K / 2 →
      (P h).eval (subSliceInput (Sum.elim A B) (2 ^ h) s s' hs hs') =
        listDistinctness (subSliceInput (Sum.elim A B) (2 ^ h) s s' hs hs')) :
    let prm := alg3_params hK hp hBp
    let N := 2 ^ K
    let h₀ := K / 2
    let M₀ := 2 ^ (K - h₀)
    let Bcap := 4 * p
    let g := 2 * Nat.sqrt p
    let nG := (M₀ + g - 1) / g
    let W := 2 ^ S₀
    let hN : 0 < N := prm.1
    let hB : 0 < Bcap := prm.2.1
    let hW : 0 < W := Nat.two_pow_pos S₀
    let hgB : g * g ≤ Bcap := prm.2.2.2.2.2.1
    let hgN : g ≤ N := prm.2.2.2.2.2.2.2.1
    let hnG2 : 0 < nG * nG := prm.2.2.2.2.2.2.2.2.2.2.1
    let span : ℕ → ℕ := fun h ↦ g * 2 ^ (h₀ - h)
    let startOf : (h : ℕ) → 1 ≤ h → h ≤ h₀ → Fin W := fun h h1 h2 ↦
      ((P h).start).castLE (((TerminalBranchingProgram.hasTimeSpace_iff _).mp (hPTS h h1 h2)).2 0)
    let M := alg3Machine (k := k) hK hp hBp Tlev hTlev P hPTS hPobl
    let frameClean : ℕ →
        (Fin (h₀ + 1) → Fin (4 * Bcap + 1)) →
        (Fin (h₀ + 1) → Fin (4 * Bcap + 1)) →
        (Fin (h₀ + 1) → Fin (4 * Bcap) → Fin N × Fin N) → Prop :=
      fun h qLen qPos qBuf ↦
        ∀ i : Fin (h₀ + 1), i.val ≤ h →
          qLen i = 0 ∧ qPos i = 0 ∧ qBuf i = fun _ ↦ (⟨0, hN⟩, ⟨0, hN⟩)
    let localCost : ℕ → ℕ := fun r ↦ if r = 0 then 2 * Bcap else Tlev r * span r + 1
    ∀ (h : ℕ) (hh2 : h ≤ h₀) (grp : Fin (nG * nG))
      (qLen qPos : Fin (h₀ + 1) → Fin (4 * Bcap + 1))
      (qBuf : Fin (h₀ + 1) → Fin (4 * Bcap) → Fin N × Fin N)
      (_hclean : frameClean h qLen qPos qBuf)
      (bLen : Fin (Bcap + 1)) (_hbpos : 1 ≤ bLen.val)
      (bBuf : Fin Bcap → Fin N × Fin N)
      (_hvalid : ∀ r : Fin Bcap, r.val < bLen.val → alg3ValidPt K p nG grp h (bBuf r))
      (_hinj : ∀ r₁ r₂ : Fin Bcap, r₁.val < bLen.val → r₂.val < bLen.val →
        bBuf r₁ = bBuf r₂ → r₁ = r₂)
      (c : Fin (k + 1)) (_hc : c.val < k),
      let Cbatch :=
        (Finset.univ.filter fun r : Fin Bcap ↦ r.val < bLen.val).biUnion fun r ↦
          alg3PtColl p nG A B grp h (bBuf r)
      let m := min (k - c.val) Cbatch.card
      ∃ (t : ℕ) (out : List (Fin N × Fin N × E)) (fullC partC : ℕ → ℕ),
        M.runSteps (Sum.elim A B) t (alg3Enter hB hN hW startOf grp ⟨h, Nat.lt_succ_of_le hh2⟩
          qLen qPos qBuf bLen bBuf c) =
          (alg3Exit hnG2 hB hN hW M₀ g hgN hgB startOf grp ⟨h, Nat.lt_succ_of_le hh2⟩
            qLen qPos qBuf ⟨c.val + m, by omega⟩, out) ∧
        out.Nodup ∧
        out.toFinset ⊆ Cbatch ∧
        out.length = m ∧
        fullC h + partC h = 1 ∧
        (∀ r < h,
          p * fullC r ≤ (if c.val + m < k then m else m + p) ∧
          partC r ≤ fullC (r + 1) + partC (r + 1)) ∧
        t ≤ ∑ r ∈ Finset.range (h + 1), (fullC r + partC r) * localCost r := by
  intro prm N h₀ M₀ Bcap g nG W hN hB hW hgB hgN hnG2 span startOf M frameClean localCost
  have hPT : ∀ h, 1 ≤ h → h ≤ h₀ → (P h).time ≤ Tlev h :=
    fun h h1 h2 ↦ ((TerminalBranchingProgram.hasTimeSpace_iff _).mp (hPTS h h1 h2)).1
  let σ := Alg3State (nG * nG) h₀ Bcap N W k Tmax E
  let x := Sum.elim A B
  let validPt := alg3ValidPt K p nG
  let ptColl := alg3PtColl p nG A B
  have hpt_disj : ∀ grp h {p₁ p₂}, p₁ ≠ p₂ → Disjoint (ptColl grp h p₁) (ptColl grp h p₂) :=
    fun grp h _ _ hne ↦ alg3Pt_disj p nG A B grp h hne
  have hchild_pt := fun grp {h} (hh : h + 1 ≤ h₀) {pt} (hv : validPt grp (h + 1) pt) (q : Fin 4) ↦
    alg3Child_pt hK hp hBp A B grp hh hv q
  have hrun_parLD := alg3_run_parLD (k := k) hK hp hBp Tlev hTlev P hPTS hPobl A B hP_ok
  intro h
  induction h with
  | zero =>
    exact alg3_batch_zero_spec (k := k) (Tmax := Tmax) hK hp hBp Tlev hTlev P hPTS hPobl A B
  | succ h ih =>
    intro hh2 grp qLen qPos qBuf hclean bLen hbpos bBuf hvalid hinj c hc Cbatch m
    let curH : Fin (h₀ + 1) := ⟨h + 1, Nat.lt_succ_of_le hh2⟩
    have hh1 : 1 ≤ curH.val := Nat.succ_le_succ (Nat.zero_le h)
    have hb_le : bLen.val ≤ Bcap := Nat.le_of_lt_succ bLen.isLt
    obtain ⟨parEnd, hrunLD, hparEnd⟩ :=
      hrun_parLD grp curH hh1 qLen qPos qBuf bLen bBuf c hvalid
    let hits : List (Fin Bcap) := (List.finRange Bcap).filter fun r ↦
      r.val < bLen.val ∧ (P (h + 1)).outputUniform W false (parEnd r) = true
    have hmem_hits : ∀ r : Fin Bcap,
        r ∈ hits ↔ r.val < bLen.val ∧ (ptColl grp (h + 1) (bBuf r)).Nonempty := by
      intro r
      simp only [hits, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨hr, hout⟩
        rw [hparEnd r hr, decide_eq_true_eq] at hout
        exact ⟨hr, hout⟩
      · rintro ⟨hr, hne⟩
        exact ⟨hr, by rw [hparEnd r hr, decide_eq_true_eq]; exact hne⟩
    have hhits_nd : hits.Nodup := (List.nodup_finRange Bcap).filter _
    have hhits_le : hits.length ≤ Bcap :=
      (List.length_filter_le _ _).trans_eq List.length_finRange
    let ch := alg3MkChildren P (h + 1) bLen bBuf parEnd
    have hch_len : ch.length = 4 * hits.length :=
      length_alg3MkChildren P (h + 1) bLen bBuf parEnd
    have hclen_lt : ch.length < 4 * Bcap + 1 := by omega
    -- Characterization of `ch[idx]` for `idx < 4 * hits.length`: parent `hits[idx / 4]`,
    -- quadrant `⟨idx % 4, _⟩`!
    let childPair : Fin Bcap → Fin 4 → Fin N × Fin N := fun r q ↦
      let a' := 2 * (bBuf r).1.val + quadRow q
      let b' := 2 * (bBuf r).2.val + quadCol q
      (if ha : a' < N then ⟨a', ha⟩ else ⟨0, hN⟩,
       if hb : b' < N then ⟨b', hb⟩ else ⟨0, hN⟩)
    have hch_get : ∀ (idx : ℕ) (hidx : idx < ch.length),
        ch[idx] = childPair (hits[idx / 4]'(by omega)) ⟨idx % 4,
          Nat.mod_lt idx (by norm_num)⟩ :=
      fun idx hidx ↦ getElem_alg3MkChildren P (h + 1) bLen bBuf parEnd hidx
    have hchild_valid : ∀ idx (hidx : idx < ch.length), validPt grp h (ch[idx]) := by
      intro idx hidx
      rw [hch_get idx hidx]
      have hr_mem : hits[idx / 4]'(by omega) ∈ hits := List.getElem_mem _
      have hv := hvalid _ ((hmem_hits _).mp hr_mem).1
      obtain ⟨ha, hb, hvp, _⟩ := hchild_pt grp hh2 hv ⟨idx % 4, Nat.mod_lt _ (by norm_num)⟩
      dsimp only [childPair, N]
      rw [dite_eq_left ha, dite_eq_left hb]
      exact hvp
    have hchild_four : ∀ (j : ℕ) (hj : j < hits.length),
        (Finset.univ.biUnion fun q : Fin 4 ↦
          ptColl grp h (ch[4 * j + q.val]'(by omega))) =
          ptColl grp (h + 1) (bBuf (hits[j])) := by
      intro j hj
      have hr_mem : hits[j] ∈ hits := List.getElem_mem _
      have hv := hvalid _ ((hmem_hits _).mp hr_mem).1
      change (Finset.univ.biUnion fun q : Fin 4 ↦ ptColl grp h (ch[4 * j + q.val]'(by omega))) =
        squareCollisions A B (2 ^ (h + 1))
          (((grp.val / nG) * (2 * Nat.sqrt p * 2 ^ (K / 2 - (h + 1))) +
            (bBuf hits[j]).1.val) * 2 ^ (h + 1))
          (((grp.val % nG) * (2 * Nat.sqrt p * 2 ^ (K / 2 - (h + 1))) +
            (bBuf hits[j]).2.val) * 2 ^ (h + 1))
      rw [pow_succ' 2 h, squareCollisions_two_mul]
      refine Finset.biUnion_congr rfl fun q _ ↦ ?_
      rw [hch_get (4 * j + q.val) (by omega)]
      have hdiv : (4 * j + q.val) / 4 = j := by omega
      have hmod : (⟨(4 * j + q.val) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = q :=
        Fin.ext (by change (4 * j + q.val) % 4 = q.val; omega)
      simp only [hdiv, hmod]
      obtain ⟨ha, hb, _, hpc⟩ := hchild_pt grp hh2 hv q
      dsimp only [childPair, N]
      rw [dite_eq_left ha, dite_eq_left hb]
      simpa [pow_succ' 2 h] using hpc
    have hchild_inj : ∀ i₁ i₂ (h1 : i₁ < ch.length) (h2 : i₂ < ch.length),
        ch[i₁] = ch[i₂] → i₁ = i₂ := by
      intro i₁ i₂ h1 h2 heq
      rw [hch_get i₁ h1, hch_get i₂ h2] at heq
      set r₁ := hits[i₁ / 4]'(by omega)
      set r₂ := hits[i₂ / 4]'(by omega)
      set q₁ : Fin 4 := ⟨i₁ % 4, Nat.mod_lt _ (by norm_num)⟩
      set q₂ : Fin 4 := ⟨i₂ % 4, Nat.mod_lt _ (by norm_num)⟩
      obtain ⟨ha1, hb1, _, _⟩ := hchild_pt grp hh2
        (hvalid r₁ ((hmem_hits r₁).mp (List.getElem_mem _)).1) q₁
      obtain ⟨ha2, hb2, _, _⟩ := hchild_pt grp hh2
        (hvalid r₂ ((hmem_hits r₂).mp (List.getElem_mem _)).1) q₂
      dsimp only [childPair, N] at heq
      rw [dite_eq_left ha1, dite_eq_left hb1, dite_eq_left ha2, dite_eq_left hb2] at heq
      simp only [Prod.mk.injEq, Fin.ext_iff] at heq
      have hqr1 : quadRow q₁ < 2 := Nat.div_lt_of_lt_mul (by exact Fin.isLt _)
      have hqr2 : quadRow q₂ < 2 := Nat.div_lt_of_lt_mul (by exact Fin.isLt _)
      have hqc1 : quadCol q₁ < 2 := Nat.mod_lt _ (by norm_num)
      have hqc2 : quadCol q₂ < 2 := Nat.mod_lt _ (by norm_num)
      have hbeq : bBuf r₁ = bBuf r₂ :=
        Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have hreq : r₁ = r₂ := hinj r₁ r₂ ((hmem_hits r₁).mp (List.getElem_mem _)).1
        ((hmem_hits r₂).mp (List.getElem_mem _)).1 hbeq
      have hdiv : i₁ / 4 = i₂ / 4 := (List.Nodup.getElem_inj_iff hhits_nd).mp hreq
      have hqeq : i₁ % 4 = i₂ % 4 := by
        have : quadRow q₁ = quadRow q₂ ∧ quadCol q₁ = quadCol q₂ := ⟨by omega, by omega⟩
        change (i₁ % 4) / 2 = (i₂ % 4) / 2 ∧ (i₁ % 4) % 2 = (i₂ % 4) % 2 at this; omega
      omega
    -- Union of `ptColl grp h ch[idx]` over all `idx < ch.length` equals `Cbatch`!
    have hCbatch_eq : Cbatch =
        (Finset.range ch.length).biUnion fun idx ↦
          if hidx : idx < ch.length then ptColl grp h (ch[idx]) else ∅ := by
      have hhits_only : Cbatch =
          (Finset.range hits.length).biUnion fun j ↦
            if hj : j < hits.length then ptColl grp (h + 1) (bBuf (hits[j])) else ∅ := by
        ext t
        simp only [Cbatch, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨r, hr, ht⟩
          have hrm : r ∈ hits := (hmem_hits r).mpr ⟨hr, ⟨t, ht⟩⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrm
          exact ⟨j, hj, by simpa [hj] using ht⟩
        · rintro ⟨j, hj, ht⟩
          rw [dite_eq_left hj] at ht
          exact ⟨hits[j], ((hmem_hits _).mp (List.getElem_mem _)).1, ht⟩
      rw [hhits_only]
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, ht⟩
        rw [dite_eq_left hj, ← hchild_four j hj, Finset.mem_biUnion] at ht
        rcases ht with ⟨q, _, hq⟩
        have hidx : 4 * j + q.val < ch.length := by omega
        exact ⟨4 * j + q.val, hidx, by simpa [hidx] using hq⟩
      · rintro ⟨idx, hidx, ht⟩
        rw [dite_eq_left hidx] at ht
        have hj : idx / 4 < hits.length := by omega
        refine ⟨idx / 4, hj, ?_⟩
        rw [dite_eq_left hj, ← hchild_four (idx / 4) hj, Finset.mem_biUnion]
        refine ⟨⟨idx % 4, Nat.mod_lt _ (by norm_num)⟩, Finset.mem_univ _, ?_⟩
        have he : 4 * (idx / 4) + idx % 4 = idx := Nat.div_add_mod idx 4
        simpa [he] using ht
    -- Local cost variables for level `h + 1`.
    let fullTop : ℕ → ℕ := fun r ↦ if r = h + 1 ∧ bLen.val = Bcap then 1 else 0
    let partTop : ℕ → ℕ := fun r ↦ if r = h + 1 ∧ bLen.val < Bcap then 1 else 0
    have htop1 : fullTop (h + 1) + partTop (h + 1) = 1 := by
      dsimp [fullTop, partTop]
      by_cases he : bLen.val = Bcap
      · simp [he]
      · have hltb : bLen.val < Bcap := by have := bLen.isLt; omega
        simp [he, hltb]
    have hPT_cost : (P (h + 1)).time * span (h + 1) + 1 ≤ localCost (h + 1) := by
      dsimp only [localCost]
      rw [ite_eq_right (Nat.succ_ne_zero h)]
      exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (hPT (h + 1) hh1 hh2))
    set stPost : σ := (false, grp, curH, qLen, qPos, qBuf, bLen, bBuf, parEnd, c,
      Sum.inr (Sum.inr (⟨(P (h + 1)).time,
        Nat.lt_succ_of_le ((hPT (h + 1) hh1 hh2).trans (hTlev (h + 1) hh1 hh2))⟩, ⟨0, hN⟩)))
    have hnτ : ¬((P (h + 1)).time < (P (h + 1)).time) := Nat.lt_irrefl _
    by_cases hpos : 0 < ch.length
    · -- At least one colliding parent: chunk `ch` into `nChunks = ⌈hits.length / p⌉` batches!
      have hhits_pos : 1 ≤ hits.length := by omega
      let nChunks : ℕ := (hits.length + p - 1) / p
      have hnC_cover : ch.length ≤ nChunks * Bcap := by
        have hdm : p * nChunks + (hits.length + p - 1) % p = hits.length + p - 1 :=
          Nat.div_add_mod (hits.length + p - 1) p
        have hmod : (hits.length + p - 1) % p < p := Nat.mod_lt _ hp
        rw [mul_comm p nChunks] at hdm
        have : hits.length ≤ nChunks * p := by omega
        have h4 := Nat.mul_le_mul_left 4 this
        calc ch.length = 4 * hits.length := hch_len
          _ ≤ 4 * (nChunks * p) := h4
          _ = nChunks * Bcap := by dsimp [Bcap]; ring
      have hnC_lb : ∀ u < nChunks, u * Bcap < ch.length := by
        intro u hu
        have hdm : nChunks * p ≤ hits.length + p - 1 :=
          Nat.div_mul_le_self (hits.length + p - 1) p
        have h1 : (u + 1) * p ≤ nChunks * p := Nat.mul_le_mul_right p hu
        rw [add_mul, one_mul] at h1
        have hup : u * p < hits.length := by omega
        calc u * Bcap = 4 * (u * p) := by dsimp [Bcap]; ring
          _ < 4 * hits.length := Nat.mul_lt_mul_of_pos_left hup (by norm_num)
          _ = ch.length := hch_len.symm
      have hnC_pos : 1 ≤ nChunks :=
        Nat.pos_of_ne_zero fun hz ↦ by
          rw [hz, zero_mul] at hnC_cover
          exact Nat.not_lt_zero 0 (lt_of_lt_of_le hpos hnC_cover)
      let qBufH := listToQueue (Bcap := Bcap) hN ch
      let qLen' := Function.update qLen curH ⟨ch.length, hclen_lt⟩
      let qBuf' := Function.update qBuf curH qBufH
      have hclean_h : ∀ posv, frameClean h qLen' (Function.update qPos curH posv) qBuf' := by
        intro posv i hi
        have hne : i ≠ curH := fun e ↦ by have := congrArg Fin.val e; dsimp [curH] at this; omega
        simp only [qLen', qBuf', Function.update_of_ne hne]
        exact hclean i (hi.trans (Nat.le_succ h))
      let posAt : ℕ → ℕ := fun u ↦ min ch.length (u * Bcap)
      let szAt : ℕ → ℕ := fun u ↦ min Bcap (ch.length - posAt u)
      -- Single dispatch step transitions `stPost` to chunk `0`!
      have hdispatch : M.runSteps x 1 stPost =
          (alg3Enter hB hN hW startOf grp ⟨h, Nat.lt_succ_of_le (Nat.le_of_succ_le hh2)⟩
            qLen' (Function.update qPos curH ⟨szAt 0,
              Nat.lt_succ_of_le ((min_le_left _ _).trans (by omega))⟩) qBuf'
            ⟨szAt 0, Nat.lt_succ_of_le (min_le_left _ _)⟩ (sliceQueue hN qBufH 0 (szAt 0)) c,
          []) := by
        have hd := alg3Machine_dispatch (k := k) (Tmax := Tmax) hK hp hBp Tlev hTlev P hPTS hPobl
          A B hh2 grp qLen qPos qBuf bLen bBuf parEnd c
        dsimp only at hd
        rw [hd, ite_eq_left hpos]
        simp [szAt, posAt, qLen', qBuf', qBufH, curH, Bcap, ch]
        rfl
      -- Prefix induction across chunks `u = 0, ..., nChunks - 1` (parameterized by `v = u + 1`)!
      let Cpref : ℕ → Finset (Fin N × Fin N × E) := fun idxMax ↦
        (Finset.range idxMax).biUnion fun idx ↦
          if hidx : idx < ch.length then ptColl grp h (ch[idx]) else ∅
      have hchunks : ∀ (u : ℕ) (hu : u < nChunks),
          let Cu := Cpref (posAt (u + 1))
          let mu := min (k - c.val) Cu.card
          ∃ (tu : ℕ) (outu : List (Fin N × Fin N × E)) (fC pC : ℕ → ℕ),
            M.runSteps x tu
              (alg3Enter hB hN hW startOf grp ⟨h, Nat.lt_succ_of_le (Nat.le_of_succ_le hh2)⟩
                qLen' (Function.update qPos curH ⟨szAt 0,
                  Nat.lt_succ_of_le ((min_le_left _ _).trans (by omega))⟩) qBuf'
                ⟨szAt 0, Nat.lt_succ_of_le (min_le_left _ _)⟩
                (sliceQueue hN qBufH 0 (szAt 0)) c) =
            (alg3Exit hnG2 hB hN hW M₀ g hgN hgB startOf grp
              ⟨h, Nat.lt_succ_of_le (Nat.le_of_succ_le hh2)⟩ qLen'
              (Function.update qPos curH ⟨posAt (u +
                1), lt_of_le_of_lt (min_le_left _ _) hclen_lt⟩) qBuf'
              ⟨c.val + mu, by omega⟩, outu) ∧
            outu.Nodup ∧
            outu.toFinset ⊆ Cu ∧
            outu.length = mu ∧
            p * fC h ≤ (if c.val + mu < k then mu else mu + p) ∧
            pC h ≤ (if posAt (u + 1) = ch.length then 1 else 0) ∧
            (∀ r < h,
              p * fC r ≤ (if c.val + mu < k then mu else mu + p) ∧
              pC r ≤ fC (r + 1) + pC (r + 1)) ∧
            tu ≤ ∑ r ∈ Finset.range (h + 1), (fC r + pC r) * localCost r := by
        -- Helper validating and executing a single chunk `u < nChunks` from count `cu < k`!
        have hone_chunk : ∀ (u : ℕ) (hu : u < nChunks) (cu : Fin (k + 1)) (hcu : cu.val < k),
            let pu := posAt u
            let sz := szAt u
            have hpu_eq : pu = u * Bcap := min_eq_right (hnC_lb u hu).le
            have hsz_pos : 1 ≤ sz := by have := hnC_lb u hu; dsimp [sz, szAt, pu]; omega
            have hnext_pos : pu + sz = posAt (u + 1) := by
              have hle_c : pu ≤ ch.length := min_le_left _ _
              have hadd_min : pu + min Bcap (ch.length - pu) = min ch.length (pu + Bcap) := by
                omega
              change pu + min Bcap (ch.length - pu) = min ch.length ((u + 1) * Bcap)
              rw [hadd_min, hpu_eq, Nat.succ_mul]
            let bBufu := sliceQueue hN qBufH pu sz
            let Cch := (Finset.univ.filter fun r : Fin Bcap ↦ r.val < sz).biUnion fun r ↦
              ptColl grp h (bBufu r)
            let mc := min (k - cu.val) Cch.card
            ∃ (tc : ℕ) (outc : List (Fin N × Fin N × E)) (fc pc : ℕ → ℕ),
              M.runSteps x tc
                (alg3Enter hB hN hW startOf grp ⟨h, Nat.lt_succ_of_le (Nat.le_of_succ_le hh2)⟩
                  qLen' (Function.update qPos curH ⟨posAt (u +
                    1), lt_of_le_of_lt (min_le_left _ _) hclen_lt⟩)
                  qBuf' ⟨sz, Nat.lt_succ_of_le (min_le_left _ _)⟩ bBufu cu) =
              (alg3Exit hnG2 hB hN hW M₀ g hgN hgB startOf grp
                ⟨h, Nat.lt_succ_of_le (Nat.le_of_succ_le hh2)⟩ qLen'
                (Function.update qPos curH ⟨posAt (u +
                  1), lt_of_le_of_lt (min_le_left _ _) hclen_lt⟩) qBuf'
                ⟨cu.val + mc, by omega⟩, outc) ∧
              outc.Nodup ∧ outc.toFinset ⊆ Cch ∧ outc.length = mc ∧
              (sz = Bcap → p ≤ Cch.card) ∧
              Cch = ((Finset.Ico pu (posAt (u + 1))).biUnion fun idx ↦
                if hidx : idx < ch.length then ptColl grp h (ch[idx]) else ∅) ∧
              fc h + pc h = 1 ∧
              (∀ r < h, p * fc r ≤ (if cu.val + mc < k then mc else mc + p) ∧
                pc r ≤ fc (r + 1) + pc (r + 1)) ∧
              tc ≤ ∑ r ∈ Finset.range (h + 1), (fc r + pc r) * localCost r := by
          intro u hu cu hcu pu sz hpu_eq hsz_pos hnext_pos bBufu Cch mc
          have hget_u : ∀ (r : Fin Bcap) (hr : r.val < sz),
              ∃ hidx : pu + r.val < ch.length, bBufu r = ch[pu + r.val] := by
            intro r hr
            have hidx : pu + r.val < ch.length := by dsimp [sz, szAt] at hr; omega
            refine ⟨hidx, ?_⟩
            have h4 : pu + r.val < 4 * Bcap := lt_of_lt_of_le hidx (by omega)
            exact sliceQueue_listToQueue_of_lt hN ch hr h4 hidx
          have hv_u : ∀ r : Fin Bcap, r.val < sz → validPt grp h (bBufu r) := fun r hr ↦ by
            obtain ⟨hidx, heq⟩ := hget_u r hr; rw [heq]; exact hchild_valid _ hidx
          have hinj_u : ∀ r₁ r₂ : Fin Bcap, r₁.val < sz → r₂.val < sz →
              bBufu r₁ = bBufu r₂ → r₁ = r₂ := fun r₁ r₂ h1 h2 heq ↦ by
            obtain ⟨i1, e1⟩ := hget_u r₁ h1
            obtain ⟨i2, e2⟩ := hget_u r₂ h2
            rw [e1, e2] at heq
            have := hchild_inj _ _ i1 i2 heq
            exact Fin.ext (by omega)
          obtain ⟨tc, outc, fc, pc, hrc, hndc, hsubc, hlenc, hfpc, hcrc, htc⟩ :=
            ih (Nat.le_of_succ_le hh2) grp qLen'
              (Function.update qPos curH ⟨posAt (u +
                1), lt_of_le_of_lt (min_le_left _ _) hclen_lt⟩) qBuf'
              (hclean_h _) ⟨sz, Nat.lt_succ_of_le (min_le_left _ _)⟩ hsz_pos bBufu
              hv_u hinj_u cu hcu
          have hCch_eq : Cch = (Finset.Ico pu (posAt (u + 1))).biUnion fun idx ↦
              if hidx : idx < ch.length then ptColl grp h (ch[idx]) else ∅ := by
            ext t
            simp only [Cch, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_Ico]
            constructor
            · rintro ⟨r, hr, ht⟩
              obtain ⟨hidx, heq⟩ := hget_u r hr
              rw [heq] at ht
              exact ⟨pu + r.val, ⟨by omega, by omega⟩, by simpa [hidx] using ht⟩
            · rintro ⟨idx, ⟨h1, h2⟩, ht⟩
              have hr : idx - pu < sz := by omega
              let r : Fin Bcap := ⟨idx - pu, lt_of_lt_of_le hr (min_le_left _ _)⟩
              obtain ⟨hidx, heq⟩ := hget_u r hr
              have hadd : pu + r.val = idx := by dsimp [r]; omega
              have hidx' : idx < ch.length := hadd ▸ hidx
              rw [dite_eq_left hidx'] at ht
              have hceq : ch[pu + r.val] = ch[idx] := by congr 1
              exact ⟨r, hr, (heq.trans hceq).symm ▸ ht⟩
          -- Crucial full-batch bound: when `sz = Bcap = 4 * p`, `Cch` covers `p` pairwise
          -- disjoint colliding parent squares `hits[u * p .. (u + 1) * p)`, so `p ≤ Cch.card`!
          have hfull_lb : sz = Bcap → p ≤ Cch.card := by
            intro hfull
            have hup_le : u * p + p ≤ hits.length := by
              have h1 : pu + Bcap ≤ ch.length := by dsimp [sz, szAt] at hfull; omega
              rw [hpu_eq, hch_len] at h1
              have h4eq : u * Bcap + Bcap = 4 * (u * p + p) := by dsimp [Bcap]; ring
              rw [h4eq] at h1; omega
            have hupj : ∀ j : Fin p, u * p + j.val < hits.length := fun j ↦
              lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) hup_le
            let parColl : Fin p → Finset (Fin N × Fin N × E) := fun j ↦
              ptColl grp (h + 1) (bBuf (hits[u * p + j.val]'(hupj j)))
            have hpar_sub : (Finset.univ.biUnion parColl) ⊆ Cch := by
              rw [hCch_eq]
              intro t ht
              rcases Finset.mem_biUnion.mp ht with ⟨j, _, htj⟩
              dsimp only [parColl] at htj
              rw [← hchild_four (u * p + j.val) (hupj j), Finset.mem_biUnion] at htj
              rcases htj with ⟨q, _, htq⟩
              let idx := 4 * (u * p + j.val) + q.val
              have hidx_lt : idx < ch.length := by
                have h1 := hupj j; have h2 := q.isLt; rw [hch_len]; dsimp [idx]; omega
              have hmem_Ico : idx ∈ Finset.Ico pu (posAt (u + 1)) := by
                rw [Finset.mem_Ico, ← hnext_pos, hfull, hpu_eq]
                have hj := j.isLt; have hq := q.isLt
                have hrew : idx = u * Bcap + (4 * j.val + q.val) := by
                  dsimp [idx, Bcap]; ring
                have hB4 : Bcap = 4 * p := rfl
                rw [hrew]; constructor <;> [omega; (rw [hB4]; omega)]
              exact Finset.mem_biUnion.mpr ⟨idx, hmem_Ico, by simpa [hidx_lt] using htq⟩
            have hpar_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin p)) parColl := by
              intro j₁ _ j₂ _ hne
              refine hpt_disj grp (h + 1) fun hbe ↦ hne ?_
              have hr1 := ((hmem_hits _).mp (List.getElem_mem (hupj j₁))).1
              have hr2 := ((hmem_hits _).mp (List.getElem_mem (hupj j₂))).1
              have hre := hinj _ _ hr1 hr2 hbe
              have hidx_eq := (List.Nodup.getElem_inj_iff hhits_nd).mp hre
              exact Fin.ext (by omega)
            calc p = ∑ _j : Fin p, 1 := by simp
              _ ≤ ∑ j : Fin p, (parColl j).card := Finset.sum_le_sum fun j _ ↦
                  Finset.card_pos.mpr
                    ((hmem_hits _).mp (List.getElem_mem (hupj j))).2
              _ = (Finset.univ.biUnion parColl).card :=
                  (Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ hpar_disj trivial trivial hne).symm
              _ ≤ Cch.card := Finset.card_le_card hpar_sub
          exact ⟨tc, outc, fc, pc, hrc, hndc, hsubc, hlenc, hfull_lb, hCch_eq, hfpc, hcrc, htc⟩
        intro u
        induction u with
        | zero =>
          intro hu Cu mu
          obtain ⟨tc, outc, fc, pc, hrc, hndc, hsubc, hlenc, hflb, hCeq, hfpc, hcrc, htc⟩ :=
            hone_chunk 0 hu c hc
          have hpos0 : posAt 0 = 0 := by simp [posAt]
          have hsz0 : posAt 1 = szAt 0 := by
            change min ch.length (1 * Bcap) = min Bcap (ch.length - posAt 0)
            rw [one_mul, hpos0, Nat.sub_zero]; exact min_comm _ _
          have hCu_eq : Cpref (posAt 1) =
              (Finset.Ico (posAt 0) (posAt 1)).biUnion fun idx ↦
                if hidx : idx < ch.length then ptColl grp h (ch[idx]) else ∅ := by
            simp [Cpref, hpos0]
          have hC0_eq : ((Finset.univ.filter fun r : Fin Bcap ↦ r.val < szAt 0).biUnion fun r ↦
              ptColl grp h (sliceQueue hN qBufH (posAt 0) (szAt 0) r)) = Cu :=
            hCeq.trans hCu_eq.symm
          rw [hC0_eq] at hsubc hlenc hflb hcrc
          let fC : ℕ → ℕ := fun r ↦ if r = h then (if szAt 0 = Bcap then 1 else 0) else fc r
          let pC : ℕ → ℕ := fun r ↦ if r = h then (if szAt 0 < Bcap then 1 else 0) else pc r
          have hfp_eq : ∀ r, fC r + pC r = fc r + pc r := by
            intro r
            by_cases hrh : r = h
            · subst hrh
              simp only [fC, pC, ↓reduceIte, hfpc]
              have : szAt 0 ≤ Bcap := min_le_left _ _
              by_cases he : szAt 0 = Bcap
              · simp [he]
              · have hlt0 : szAt 0 < Bcap := by omega
                simp [he, hlt0]
            · simp [fC, pC, hrh]
          refine ⟨tc, outc, fC, pC, ?_, hndc, hsubc, hlenc, ?_, ?_, ?_, ?_⟩
          · have hf_sz : (⟨posAt 1, lt_of_le_of_lt (min_le_left _ _) hclen_lt⟩ : Fin (4 * Bcap +
            1)) =
                ⟨szAt 0, Nat.lt_succ_of_le ((min_le_left _ _).trans (by omega))⟩ := Fin.ext hsz0
            have hsl : sliceQueue hN qBufH (posAt 0) (szAt 0) =
                sliceQueue hN qBufH 0 (szAt 0) := by rw [hpos0]
            have hf_mc : (⟨c.val + min (k - c.val)
                ((Finset.univ.filter fun r : Fin Bcap ↦ r.val < szAt 0).biUnion fun r ↦
                  ptColl grp h (sliceQueue hN qBufH (posAt 0) (szAt 0) r)).card,
                by omega⟩ : Fin (k + 1)) = ⟨c.val + mu, by omega⟩ :=
              Fin.ext (congrArg (fun S ↦ c.val + min (k - c.val) S.card) hC0_eq)
            rw [← hf_sz, ← hsl, hrc, hf_mc]
          · dsimp only [fC]; rw [ite_eq_left rfl]
            by_cases hfull : szAt 0 = Bcap
            · rw [ite_eq_left hfull, mul_one]
              have hpC : p ≤ Cu.card := hflb hfull
              by_cases hlt : c.val + mu < k
              · rw [ite_eq_left hlt]; dsimp [mu] at hlt ⊢; omega
              · rw [ite_eq_right hlt]; omega
            · simp [hfull]
          · dsimp only [pC]; rw [ite_eq_left rfl]
            by_cases hltB : szAt 0 < Bcap
            · have hend : posAt 1 = ch.length := by dsimp [szAt, posAt] at hltB ⊢; omega
              simp [hltB, hend]
            · simp [hltB]
          · intro r hr
            have hne : r ≠ h := ne_of_lt hr
            refine ⟨by simpa [fC, hne] using (hcrc r hr).1, ?_⟩
            rw [hfp_eq (r + 1)]; simpa [pC, hne] using (hcrc r hr).2
          · simp_rw [hfp_eq]; exact htc
        | succ u ihu =>
          intro hu Cu1 mu1
          obtain ⟨tu, outu, fCu, pCu, hrunu, hndu, hsubu, hlenu, hfhu, hphu, hcru, htu⟩ :=
            ihu (Nat.lt_of_succ_lt hu)
          let Cu := Cpref (posAt (u + 1))
          let mu := min (k - c.val) Cu.card
          have hpu1_lt : posAt (u + 1) < ch.length := by
            have hlt := hnC_lb (u + 1) hu
            dsimp only [posAt]; rwa [min_eq_right hlt.le]
          have hpu1_ne : posAt (u + 1) ≠ ch.length := ne_of_lt hpu1_lt
          have hphu0 : pCu h = 0 := by
            have := hphu; rw [ite_eq_right hpu1_ne] at this; omega
          let Cnext := (Finset.Ico (posAt (u + 1)) (posAt (u + 2))).biUnion fun idx ↦
            if hidx : idx < ch.length then ptColl grp h (ch[idx]) else ∅
          have hpos_mono : posAt (u + 1) ≤ posAt (u + 2) :=
            min_le_min_left _ (Nat.mul_le_mul_right Bcap (Nat.le_succ _))
          have hCu1_eq : Cu1 = Cu ∪ Cnext := by
            ext t
            simp only [Cu1, Cu, Cpref, Cnext, Finset.mem_union, Finset.mem_biUnion,
              Finset.mem_range, Finset.mem_Ico]
            constructor
            · rintro ⟨idx, hidx, ht⟩
              by_cases h1 : idx < posAt (u + 1)
              · exact Or.inl ⟨idx, h1, ht⟩
              · exact Or.inr ⟨idx, ⟨by omega, hidx⟩, ht⟩
            · rintro (⟨idx, hidx, ht⟩ | ⟨idx, ⟨_, hidx⟩, ht⟩)
              · exact ⟨idx, lt_of_lt_of_le hidx hpos_mono, ht⟩
              · exact ⟨idx, hidx, ht⟩
          have hdisj_c : Disjoint Cu Cnext := by
            refine disj_biUnion_left fun i₁ hi₁ ↦
              disj_biUnion_right fun i₂ hi₂ ↦ ?_
            rw [Finset.mem_range] at hi₁
            rw [Finset.mem_Ico] at hi₂
            split_ifs with h1 h2
            · exact hpt_disj grp h fun he ↦ (by omega : i₁ ≠ i₂) (hchild_inj _ _ h1 h2 he)
            · exact Finset.disjoint_empty_right _
            · exact Finset.disjoint_empty_left _
            · exact Finset.disjoint_empty_left _
          have hcard1 : Cu1.card = Cu.card + Cnext.card := by
            rw [hCu1_eq, Finset.card_union_of_disjoint hdisj_c]
          by_cases hhit : c.val + mu = k
          · have hmu1 : mu1 = mu := by dsimp [mu1, mu] at hhit ⊢; rw [hcard1]; omega
            refine ⟨tu, outu, fCu, pCu, ?_, hndu,
              hsubu.trans (by rw [hCu1_eq]; exact Finset.subset_union_left),
              hlenu.trans hmu1.symm, by rwa [hmu1], by rw [hphu0]; exact Nat.zero_le _,
              fun r hr ↦ ⟨by rw [hmu1]; exact (hcru r hr).1, (hcru r hr).2⟩, htu⟩
            have hcf_hit : (⟨c.val + mu, by omega⟩ : Fin (k + 1)) =
                ⟨c.val + mu1, by omega⟩ := Fin.ext (congrArg (c.val + ·) hmu1.symm)
            have hhit1 : c.val + mu1 = k := hmu1 ▸ hhit
            rw [hrunu, hcf_hit, alg3Exit_of_eq (c := ⟨c.val + mu1, by omega⟩) hnG2 hB hN hW M₀ g
              hgN hgB startOf grp _ _ _ _ hhit1,
              alg3Exit_of_eq (c := ⟨c.val + mu1, by omega⟩) hnG2 hB hN hW M₀ g hgN hgB startOf
                grp _ _ _ _ hhit1]
          · -- Unwind pops chunk `u + 1`!
            have hlt_k : c.val + mu < k := by dsimp [mu] at hhit ⊢; omega
            have hmu_eq : mu = Cu.card := by dsimp [mu] at hlt_k ⊢; omega
            have hnext_eq : posAt (u + 1) + szAt (u + 1) = posAt (u + 2) := by
              have hlt := hnC_lb (u + 1) hu
              have hp1 : posAt (u + 1) = (u + 1) * Bcap := min_eq_right hlt.le
              have hsz1 : szAt (u + 1) = min Bcap (ch.length - (u + 1) * Bcap) := by
                dsimp [szAt]; rw [hp1]
              have hp2 : posAt (u + 2) = min ch.length ((u + 1) * Bcap + Bcap) := by
                dsimp [posAt]; rw [show u + 2 = (u + 1) + 1 from rfl, Nat.succ_mul]
              rw [hp1, hsz1, hp2]; omega
            have hpu2_le : posAt (u + 2) < 4 * Bcap + 1 :=
              lt_of_le_of_lt (min_le_left _ _) hclen_lt
            have c_mu : c.val + mu < k + 1 := Nat.lt_succ_of_le hlt_k.le
            have hunwind : alg3Exit (Tmax := Tmax) (E := E) hnG2 hB hN hW M₀ g hgN hgB startOf grp
                ⟨h, Nat.lt_succ_of_le (Nat.le_of_succ_le hh2)⟩ qLen'
                (Function.update qPos curH ⟨posAt (u + 1),
                  lt_of_le_of_lt (min_le_left _ _) hclen_lt⟩) qBuf'
                ⟨c.val + mu, c_mu⟩ =
                alg3Enter (Tmax := Tmax) (E := E) hB hN hW startOf grp
                  ⟨h, Nat.lt_succ_of_le (Nat.le_of_succ_le hh2)⟩
                  qLen' (Function.update qPos curH ⟨posAt (u + 2), hpu2_le⟩)
                  qBuf' ⟨szAt (u + 1), Nat.lt_succ_of_le (min_le_left _ _)⟩
                  (sliceQueue hN qBufH (posAt (u + 1)) (szAt (u + 1)))
                  ⟨c.val + mu, c_mu⟩ :=
              alg3Exit_pop_chunk (k := k) (Tmax := Tmax) (E := E) hnG2 hB hN hW M₀ g hgN hgB
                startOf grp hh2 qLen qPos qBuf qBufH hclen_lt hpu1_lt hnext_eq hpu2_le
                (c := (⟨c.val + mu, c_mu⟩ : Fin (k + 1))) hhit
            obtain ⟨tc, outc, fc, pc, hrc, hndc, hsubc, hlenc, hflb, hCeq, hfpc, hcrc, htc⟩ :=
              hone_chunk (u + 1) hu ⟨c.val + mu, by omega⟩ hlt_k
            rw [hCeq] at hsubc hlenc hflb hcrc
            change outc.toFinset ⊆ Cnext at hsubc
            set mc := min (k - (c.val + mu)) Cnext.card
            have hm_add : mu + mc = mu1 := by dsimp [mu1, mc]; rw [hcard1, hmu_eq]; omega
            let fC : ℕ → ℕ := fun r ↦
              fCu r + if r = h then (if szAt (u + 1) = Bcap then 1 else 0) else fc r
            let pC : ℕ → ℕ := fun r ↦
              pCu r + if r = h then (if szAt (u + 1) < Bcap then 1 else 0) else pc r
            have hfp_add : ∀ r, fC r + pC r = (fCu r + pCu r) + (fc r + pc r) := by
              intro r
              dsimp only [fC, pC]
              by_cases hrh : r = h
              · rw [ite_eq_left hrh, ite_eq_left hrh, hrh, hfpc]
                have : szAt (u + 1) ≤ Bcap := min_le_left _ _
                split_ifs <;> omega
              · rw [ite_eq_right hrh, ite_eq_right hrh]; omega
            refine ⟨tu + tc, outu ++ outc, fC, pC, ?_, ?_, ?_,
              by rw [List.length_append, hlenu, hlenc, hm_add], ?_, ?_, ?_, ?_⟩
            · rw [AdaptiveQueryMachine.runSteps_add, hrunu]
              dsimp only; rw [hunwind, hrc]; dsimp only
              have hf_mc :
                  (⟨c.val + mu +
                      min (k - (c.val + mu))
                        ((Finset.univ.filter fun r : Fin Bcap ↦ r.val < szAt (u + 1)).biUnion
                          fun r ↦ ptColl grp h
                            (sliceQueue hN qBufH (posAt (u + 1)) (szAt (u + 1)) r)).card,
                    by omega⟩ : Fin (k + 1)) =
                  ⟨c.val + mu1, by omega⟩ := by
                apply Fin.ext
                dsimp only
                rw [hCeq]
                exact (add_assoc c.val mu mc).trans (congrArg (c.val + ·) hm_add)
              rw [hf_mc]
            · refine List.nodup_append.mpr ⟨hndu, hndc, fun a hau b hbc hab ↦ ?_⟩
              subst hab
              exact Finset.disjoint_left.mp hdisj_c
                (hsubu (List.mem_toFinset.mpr hau)) (hsubc (List.mem_toFinset.mpr hbc))
            · rw [List.toFinset_append, hCu1_eq]
              exact Finset.union_subset_union hsubu hsubc
            · dsimp only [fC]; rw [ite_eq_left rfl, mul_add]
              have h1 : p * fCu h ≤ mu := by rwa [ite_eq_left hlt_k] at hfhu
              by_cases hfull : szAt (u + 1) = Bcap
              · rw [ite_eq_left hfull, mul_one]
                have hpC : p ≤ Cnext.card := hflb hfull
                by_cases hlt1 : c.val + mu1 < k
                · rw [ite_eq_left hlt1]
                  have hmc : mc = Cnext.card := by dsimp [mc]; omega
                  omega
                · rw [ite_eq_right hlt1]; omega
              · rw [ite_eq_right hfull, mul_zero, add_zero]
                split_ifs <;> omega
            · dsimp only [pC]; rw [hphu0, zero_add, ite_eq_left rfl]
              by_cases hltB : szAt (u + 1) < Bcap
              · have hend : posAt (u + 2) = ch.length := by
                  rw [← hnext_eq]; dsimp [szAt] at hltB ⊢; omega
                simp [hltB, hend]
              · simp [hltB]
            · intro r hr
              have hne : r ≠ h := ne_of_lt hr
              refine ⟨?_, ?_⟩
              · dsimp only [fC]; rw [ite_eq_right hne, mul_add]
                have h1 : p * fCu r ≤ mu := by
                  have := (hcru r hr).1; rwa [ite_eq_left hlt_k] at this
                have h2 := (hcrc r hr).1
                rw [show c.val + mu + mc = c.val + mu1 by omega] at h2
                by_cases hlt1 : c.val + mu1 < k
                · rw [ite_eq_left hlt1] at h2 ⊢; omega
                · rw [ite_eq_right hlt1] at h2 ⊢; omega
              · dsimp only [pC]; rw [ite_eq_right hne, hfp_add (r + 1)]
                have := (hcru r hr).2; have := (hcrc r hr).2; omega
            · have hsum_split :
                  (∑ r ∈ Finset.range (h + 1), (fC r + pC r) * localCost r) =
                    (∑ r ∈ Finset.range (h + 1), (fCu r + pCu r) * localCost r) +
                      ∑ r ∈ Finset.range (h + 1), (fc r + pc r) * localCost r := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun r _ ↦ by rw [hfp_add r, add_mul]
              rw [hsum_split]
              exact Nat.add_le_add htu htc
      -- Extract full chunk sequence at `u = nChunks - 1` (`posAt nChunks = ch.length`)!
      obtain ⟨tall, outall, fC, pC, hrun_all, hnd_all, hsub_all, hlen_all, hfh, hph, hcr,
        htall⟩ :=
        hchunks (nChunks - 1) (by omega)
      have hlast_idx : nChunks - 1 + 1 = nChunks := by omega
      have hpos_end : posAt nChunks = ch.length := min_eq_left hnC_cover
      have hpos_end' : posAt (nChunks - 1 + 1) = ch.length :=
        (congrArg posAt hlast_idx).trans hpos_end
      have hCend : Cpref ch.length = Cbatch := hCbatch_eq.symm
      have hCend' : Cpref (posAt (nChunks - 1 + 1)) = Cbatch :=
        (congrArg Cpref hpos_end').trans hCend
      have hf_pend : (⟨posAt (nChunks - 1 + 1),
          lt_of_le_of_lt (min_le_left _ _) hclen_lt⟩ : Fin (4 * Bcap + 1)) =
          ⟨ch.length, hclen_lt⟩ := Fin.ext hpos_end'
      have hf_mend : (⟨c.val + min (k - c.val) (Cpref (posAt (nChunks - 1 + 1))).card,
          by omega⟩ : Fin (k + 1)) =
          ⟨c.val + m, lt_of_le_of_lt (by dsimp [m]; omega) (Nat.lt_succ_self k)⟩ :=
        Fin.ext (congrArg (fun S ↦ c.val + min (k - c.val) S.card) hCend')
      rw [hf_pend, hf_mend] at hrun_all
      rw [hpos_end'] at hph
      rw [hCend'] at hsub_all hlen_all hfh hcr
      change outall.length = m at hlen_all
      -- Unwinding from `pos = ch.length = len` zeroes frame `curH`, restoring `(qLen, qPos,
      -- qBuf)`!
      have cm_lt : c.val + m < k + 1 :=
        Nat.lt_succ_of_le
          ((Nat.add_le_add_left (min_le_left (k - c.val) Cbatch.card) c.val).trans
            (Nat.add_sub_of_le hc.le).le)
      have hexit_end : alg3Exit (Tmax := Tmax) (E := E) hnG2 hB hN hW M₀ g hgN hgB startOf grp
          ⟨h, Nat.lt_succ_of_le (Nat.le_of_succ_le hh2)⟩ qLen'
          (Function.update qPos curH ⟨ch.length, hclen_lt⟩) qBuf'
          ⟨c.val + m, cm_lt⟩ =
          alg3Exit hnG2 hB hN hW M₀ g hgN hgB startOf grp curH qLen qPos qBuf
            ⟨c.val + m, cm_lt⟩ := by
        rcases hclean curH le_rfl with ⟨hqL0, hqP0, hqB0⟩
        exact alg3Exit_finish_chunks (k := k) (Tmax := Tmax) (E := E) hnG2 hB hN hW M₀ g hgN hgB
          startOf grp hh2 qLen qPos qBuf qBufH hclen_lt hqL0 hqP0 hqB0
          (⟨c.val + m, cm_lt⟩ : Fin (k + 1))
      let fullAll : ℕ → ℕ := fun r ↦ if r = h + 1 then fullTop (h + 1) else fC r
      let partAll : ℕ → ℕ := fun r ↦ if r = h + 1 then partTop (h + 1) else pC r
      refine ⟨(P (h + 1)).time * span (h + 1) + 1 + tall, outall, fullAll, partAll,
        ?_, hnd_all, hsub_all, hlen_all, by simpa [fullAll, partAll] using htop1, ?_, ?_⟩
      · rw [AdaptiveQueryMachine.runSteps_add, AdaptiveQueryMachine.runSteps_add, hrunLD]
        dsimp only [List.nil_append]
        rw [hdispatch]
        dsimp only [List.nil_append]
        rw [hrun_all, hexit_end]
      · intro r hr
        have hne : r ≠ h + 1 := ne_of_lt hr
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · have hneh : r ≠ h := ne_of_lt hlt
          simpa [fullAll, partAll, hne, hneh, m] using hcr r hlt
        · simp only [fullAll, partAll, hne, ↓reduceIte, htop1]
          exact ⟨hfh, by simpa using hph⟩
      · rw [Finset.sum_range_succ]
        have hrest : (∑ r ∈ Finset.range (h + 1), (fullAll r + partAll r) * localCost r) =
            ∑ r ∈ Finset.range (h + 1), (fC r + pC r) * localCost r :=
          Finset.sum_congr rfl fun r hr ↦ by
            have hne : r ≠ h + 1 := ne_of_lt (Finset.mem_range.mp hr)
            simp [fullAll, partAll, hne]
        rw [hrest]
        simp only [fullAll, partAll, ↓reduceIte, htop1, one_mul]
        omega
    · -- `ch.length = 0`: NO square in the batch contains a collision (`Cbatch = ∅`, `m = 0`)!
      have hch0 : ch.length = 0 := by omega
      have hC0 : Cbatch = ∅ := by simp [hCbatch_eq, hch0]
      have hm0 : m = 0 := by simp [m, hC0]
      have hdispatch0 : M.runSteps x 1 stPost =
          (alg3Exit hnG2 hB hN hW M₀ g hgN hgB startOf grp curH qLen qPos qBuf c, []) := by
        have hd := alg3Machine_dispatch (k := k) (Tmax := Tmax) hK hp hBp Tlev hTlev P hPTS hPobl
          A B hh2 grp qLen qPos qBuf bLen bBuf parEnd c
        dsimp only at hd
        rw [hd, ite_eq_right hpos]
      refine ⟨(P (h + 1)).time * span (h + 1) + 1, [], fullTop, partTop, ?_,
        List.nodup_nil, Finset.empty_subset _, by simp [hm0], htop1, ?_, ?_⟩
      · rw [AdaptiveQueryMachine.runSteps_add, hrunLD]
        dsimp only [List.nil_append]
        have hcf0 : (⟨c.val + m, by omega⟩ : Fin (k + 1)) = c := Fin.ext (by simp [hm0])
        rw [hdispatch0, hcf0]
      · intro r hr
        have hne : r ≠ h + 1 := ne_of_lt hr
        simp [fullTop, partTop, hne]
      · rw [Finset.sum_range_succ]
        have hz : (∑ r ∈ Finset.range (h + 1), (fullTop r + partTop r) * localCost r) = 0 :=
          Finset.sum_eq_zero fun r hr ↦ by
            have hne : r ≠ h + 1 := ne_of_lt (Finset.mem_range.mp hr)
            simp [fullTop, partTop, hne]
        rw [hz, zero_add, htop1, one_mul]; exact hPT_cost

/-- **Core Algorithm 3 Parallelized Machine on Dyadic Lists (`\label{alg3}`, `main.tex:374-400`).**
Given `K ≥ 2`, quota `k ≥ 1`, batch-quarter parameter `p ≥ 1` with `Bcap = 4 * p ≤ 2 ^ K`, and
for each height `1 ≤ h ≤ h₀ = K / 2` an **oblivious** deterministic decision branching program
`P h` of space `S₀` and time `Tlev h ≤ Tmax` computing `ListDistinctness` on all `2 ^ h`-slices of
`(A, B : Fin (2 ^ K) → E)`, constructs an explicit finite-state `AdaptiveQueryMachine` with space
`O(p · (K² + S₀) + log |E|)` that emits `m = min k |setCollision A B|` distinct collisions in at
most `((nG² + h₀ · (m / p + 1)) · (8 · p + ∑_{h=1}^{h₀} (Tlev h · g · 2^(h₀ - h) + 1)))` steps,
where `g = 2 · ⌊√p⌋` and `nG = ⌈2^(K - h₀) / g⌉`. -/
theorem exists_alg3_dyadic_machine {K k p S₀ Tmax : ℕ} {E : Type}
    [Fintype E] [DecidableEq E] [Nonempty E]
    (hK : 2 ≤ K) (hk : 1 ≤ k) (hp : 1 ≤ p) (hBp : 4 * p ≤ 2 ^ K)
    (Tlev : ℕ → ℕ) (hTlev : ∀ h, 1 ≤ h → h ≤ K / 2 → Tlev h ≤ Tmax)
    (P : (h : ℕ) → DecisionBranchingProgram (Fin (2 ^ h) ⊕ Fin (2 ^ h)) E)
    (hPTS : ∀ h, 1 ≤ h → h ≤ K / 2 → (P h).HasTimeSpace S₀ (Tlev h))
    (hPobl : ∀ h, 1 ≤ h → h ≤ K / 2 → (P h).IsOblivious) :
    let N := 2 ^ K
    let h₀ := K / 2
    let M₀ := 2 ^ (K - h₀)
    let Bcap := 4 * p
    let g := 2 * Nat.sqrt p
    let nG := (M₀ + g - 1) / g
    ∃ (σ : Type) (_ : Fintype σ)
      (M : AdaptiveQueryMachine σ (Fin N ⊕ Fin N) E (Fin N × Fin N × E)),
      Fintype.card σ =
        2 * (nG * nG) * (h₀ + 1) * (4 * Bcap + 1) ^ (2 * (h₀ + 1)) *
          N ^ (8 * Bcap * (h₀ + 1)) * (Bcap + 1) * N ^ (2 * Bcap) *
          (2 ^ S₀) ^ Bcap * (k + 1) *
          (Bcap + Bcap * Fintype.card E + (Tmax + 1) * N) ∧
      ∀ (A B : Fin N → E),
        (∀ (h s s' : ℕ) (hs : s + 2 ^ h ≤ N) (hs' : s' + 2 ^ h ≤ N),
          1 ≤ h → h ≤ h₀ →
          (P h).eval (subSliceInput (Sum.elim A B) (2 ^ h) s s' hs hs') =
            listDistinctness (subSliceInput (Sum.elim A B) (2 ^ h) s s' hs hs')) →
        let m := min k (setCollision A B).card
        let Cmax := nG * nG + h₀ * (m / p + 1)
        ∃ (t : ℕ) (sf : σ) (out : List (Fin N × Fin N × E)),
          M.runSteps (Sum.elim A B) t M.init = (sf, out) ∧
          M.halted sf = true ∧
          out.Nodup ∧
          out.toFinset ⊆ setCollision A B ∧
          out.length = m ∧
          t ≤ Cmax * (2 * Bcap +
            ∑ h ∈ Finset.Icc 1 h₀, (Tlev h * (g * 2 ^ (h₀ - h)) + 1)) := by
  intro N h₀ M₀ Bcap g nG
  obtain ⟨hN, hB, _, _, hg_pos, hgB, _, hgN, hnG_cover, hnG_pos, hnG2, hG_lt_M₀⟩ :=
    alg3_params hK hp hBp
  have hnG2_pos : 0 < nG * nG := hnG2
  let W : ℕ := 2 ^ S₀
  have hW : 0 < W := Nat.two_pow_pos S₀
  let span : ℕ → ℕ := fun h ↦ g * 2 ^ (h₀ - h)
  have hblocks_mul : ∀ h ≤ h₀, 2 ^ (K - h) * 2 ^ h = N := fun _ hh ↦ by
    rw [← pow_add, Nat.sub_add_cancel (hh.trans (Nat.div_le_self K 2))]
  have hPW : ∀ h, 1 ≤ h → h ≤ h₀ → ∀ τ, (P h).width τ ≤ W :=
    fun h h1 h2 τ ↦ ((TerminalBranchingProgram.hasTimeSpace_iff _).mp (hPTS h h1 h2)).2 τ
  have hPT : ∀ h, 1 ≤ h → h ≤ h₀ → (P h).time ≤ Tlev h :=
    fun h h1 h2 ↦ ((TerminalBranchingProgram.hasTimeSpace_iff _).mp (hPTS h h1 h2)).1
  let startOf : (h : ℕ) → 1 ≤ h → h ≤ h₀ → Fin W := fun h h1 h2 ↦
    ((P h).start).castLE (hPW h h1 h2 0)
  let σ := Alg3State (nG * nG) h₀ Bcap N W k Tmax E
  let M := alg3Machine (k := k) hK hp hBp Tlev hTlev P hPTS hPobl
  refine ⟨σ, inferInstance, M, card_alg3State _ _ _ _ _ _ _ E, fun A B hP_ok ↦ ?_⟩
  let x := Sum.elim A B
  let validPt := alg3ValidPt K p nG
  let ptColl := alg3PtColl p nG A B
  let localCost : ℕ → ℕ := fun r ↦
    if r = 0 then 2 * Bcap else Tlev r * span r + 1
  have hbatch := alg3_batch_spec (k := k) (Tmax := Tmax) hK hp hBp Tlev hTlev P hPTS hPobl
    A B hP_ok
  -- Step 3: Chain `hbatch` at top height `h = h₀` across all `grp = 0, ..., nG * nG - 1`!
  let grpColl : Fin (nG * nG) → Finset (Fin N × Fin N × E) := fun grp ↦
    let initL := groupInitList hN M₀ g (grp.val / nG) (grp.val % nG) hgN
    (Finset.univ.filter fun r : Fin Bcap ↦ r.val < initL.length).biUnion fun r ↦
      ptColl grp h₀ (listToBatch hN initL r)
  have hgrp_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin (nG * nG))) grpColl := by
    intro g₁ _ g₂ _ hne
    refine disj_biUnion_left fun r₁ hr₁ ↦
      disj_biUnion_right fun r₂ hr₂ ↦ ?_
    have hl1 : r₁.val < (groupInitList hN M₀ g (g₁.val / nG) (g₁.val % nG) hgN).length :=
      (Finset.mem_filter.mp hr₁).2
    have hl2 : r₂.val < (groupInitList hN M₀ g (g₂.val / nG) (g₂.val % nG) hgN).length :=
      (Finset.mem_filter.mp hr₂).2
    set p₁ := (groupInitList hN M₀ g (g₁.val / nG) (g₁.val % nG) hgN)[r₁.val]
    set p₂ := (groupInitList hN M₀ g (g₂.val / nG) (g₂.val % nG) hgN)[r₂.val]
    have hm1 := (mem_groupInitList_iff hN M₀ g _ _ hgN p₁).mp (List.getElem_mem hl1)
    have hm2 := (mem_groupInitList_iff hN M₀ g _ _ hgN p₂).mp (List.getElem_mem hl2)
    have hb1 : listToBatch hN _ r₁ = p₁ := listToBatch_of_lt hN _ hl1
    have hb2 : listToBatch hN _ r₂ = p₂ := listToBatch_of_lt hN _ hl2
    rw [hb1, hb2]
    refine Finset.disjoint_left.mpr fun t ht1 ht2 ↦ hne ?_
    rcases (Finset.mem_filter.mp ht1).2 with ⟨a1, a2, a3, a4⟩
    rcases (Finset.mem_filter.mp ht2).2 with ⟨c1, c2, c3, c4⟩
    have hsp0 : 2 * Nat.sqrt p * 2 ^ (K / 2 - h₀) = g := by dsimp [g, h₀]; simp
    rw [hsp0] at a1 a2 a3 a4 c1 c2 c3 c4
    have hrow : (g₁.val / nG) * g + p₁.1.val = (g₂.val / nG) * g + p₂.1.val := by
      by_contra hrn
      rcases lt_or_gt_of_ne hrn with hlt | hlt
      · have hle := Nat.mul_le_mul_right (2 ^ h₀) hlt; rw [Nat.succ_mul] at hle; omega
      · have hle := Nat.mul_le_mul_right (2 ^ h₀) hlt; rw [Nat.succ_mul] at hle; omega
    have hcol : (g₁.val % nG) * g + p₁.2.val = (g₂.val % nG) * g + p₂.2.val := by
      by_contra hcn
      rcases lt_or_gt_of_ne hcn with hlt | hlt
      · have hle := Nat.mul_le_mul_right (2 ^ h₀) hlt; rw [Nat.succ_mul] at hle; omega
      · have hle := Nat.mul_le_mul_right (2 ^ h₀) hlt; rw [Nat.succ_mul] at hle; omega
    have hd_eq : g₁.val / nG = g₂.val / nG := by
      have e1 : ((g₁.val / nG) * g + p₁.1.val) / g = g₁.val / nG := by
        rw [mul_comm _ g, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hm1.1, add_zero]
      have e2 : ((g₂.val / nG) * g + p₂.1.val) / g = g₂.val / nG := by
        rw [mul_comm _ g, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hm2.1, add_zero]
      exact e1.symm.trans ((congrArg (· / g) hrow).trans e2)
    have hm_eq : g₁.val % nG = g₂.val % nG := by
      have e1 : ((g₁.val % nG) * g + p₁.2.val) / g = g₁.val % nG := by
        rw [mul_comm _ g, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hm1.2.1, add_zero]
      have e2 : ((g₂.val % nG) * g + p₂.2.val) / g = g₂.val % nG := by
        rw [mul_comm _ g, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hm2.2.1, add_zero]
      exact e1.symm.trans ((congrArg (· / g) hcol).trans e2)
    have hdm1 := Nat.div_add_mod g₁.val nG
    have hdm2 := Nat.div_add_mod g₂.val nG
    exact Fin.ext (by rw [← hdm1, ← hdm2, hd_eq, hm_eq])
  have hgrp_union : Finset.univ.biUnion grpColl = setCollision A B := by
    ext ⟨i, j, d⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨grp, hmem⟩
      rcases Finset.mem_biUnion.mp hmem with ⟨r, _, hpt⟩
      exact (Finset.mem_filter.mp hpt).1
    · intro hmem
      have hLpos : 0 < 2 ^ h₀ := Nat.two_pow_pos h₀
      let bi := i.val / 2 ^ h₀
      let bj := j.val / 2 ^ h₀
      have hbi : bi < M₀ :=
        (Nat.div_lt_iff_lt_mul hLpos).mpr (by rw [hblocks_mul h₀ le_rfl]; exact i.isLt)
      have hbj : bj < M₀ :=
        (Nat.div_lt_iff_lt_mul hLpos).mpr (by rw [hblocks_mul h₀ le_rfl]; exact j.isLt)
      let G₁ := bi / g
      let G₂ := bj / g
      have hG₁ : G₁ < nG := (Nat.div_lt_iff_lt_mul (by omega)).mpr (hbi.trans_le hnG_cover)
      have hG₂ : G₂ < nG := (Nat.div_lt_iff_lt_mul (by omega)).mpr (hbj.trans_le hnG_cover)
      have hgrp_lt : G₁ * nG + G₂ < nG * nG := by
        have h1 : (G₁ + 1) * nG ≤ nG * nG := Nat.mul_le_mul_right nG hG₁
        rw [add_mul, one_mul] at h1; omega
      let grp : Fin (nG * nG) := ⟨G₁ * nG + G₂, hgrp_lt⟩
      have hdivG : grp.val / nG = G₁ := by
        dsimp [grp]; rw [mul_comm G₁ nG, Nat.mul_add_div hnG_pos, Nat.div_eq_of_lt hG₂, add_zero]
      have hmodG : grp.val % nG = G₂ := by
        dsimp [grp]; rw [mul_comm G₁ nG, Nat.mul_add_mod, Nat.mod_eq_of_lt hG₂]
      let ai : Fin N := ⟨bi % g, lt_of_lt_of_le (Nat.mod_lt bi (by omega)) hgN⟩
      let aj : Fin N := ⟨bj % g, lt_of_lt_of_le (Nat.mod_lt bj (by omega)) hgN⟩
      have hia : G₁ * g + ai.val = bi := by
        dsimp [G₁, ai]; rw [mul_comm _ g]; exact Nat.div_add_mod bi g
      have hja : G₂ * g + aj.val = bj := by
        dsimp [G₂, aj]; rw [mul_comm _ g]; exact Nat.div_add_mod bj g
      have hmemL : (ai, aj) ∈ groupInitList hN M₀ g (grp.val / nG) (grp.val % nG) hgN := by
        rw [mem_groupInitList_iff, hdivG, hmodG, hia, hja]
        exact ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), hbi, hbj⟩
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmemL
      have hidxB : idx < Bcap :=
        lt_of_lt_of_le hidx ((length_groupInitList_le hN M₀ g _ _ hgN).trans hgB)
      refine ⟨grp, Finset.mem_biUnion.mpr ⟨⟨idx, hidxB⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩, ?_⟩⟩
      have hlb : listToBatch hN _ (⟨idx, hidxB⟩ : Fin Bcap) = (ai, aj) :=
        (listToBatch_of_lt hN _ hidx).trans hget
      rw [hlb]
      have hsp0 : 2 * Nat.sqrt p * 2 ^ (K / 2 - h₀) = g := by dsimp [g, h₀]; simp
      refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
      simp only [hsp0, hdivG, hmodG, hia, hja]
      have di := Nat.div_add_mod i.val (2 ^ h₀)
      have mi := Nat.mod_lt i.val hLpos
      have dj := Nat.div_add_mod j.val (2 ^ h₀)
      have mj := Nat.mod_lt j.val hLpos
      rw [mul_comm (2 ^ h₀) bi] at di
      rw [mul_comm (2 ^ h₀) bj] at dj
      exact ⟨by omega, by omega, by omega, by omega⟩
  -- Prefix induction across groups `u = 0, ..., nG * nG - 1`!
  have hgroups : ∀ (u : ℕ) (hu : u < nG * nG),
      let Gu := (Finset.univ.filter fun grp : Fin (nG * nG) ↦ grp.val < u + 1).biUnion grpColl
      let mu := min k Gu.card
      ∃ (tu : ℕ) (outu : List (Fin N × Fin N × E)) (fG pG : ℕ → ℕ),
        M.runSteps x tu M.init =
          ((if mu = k then alg3Halt hnG2 hB hN hW ⟨k, Nat.lt_succ_self k⟩
            else if hu1 : u + 1 < nG * nG then
              alg3EnterGroup hB hN hW M₀ g hgN hgB startOf ⟨u + 1, hu1⟩ ⟨mu, by omega⟩
            else alg3Halt hnG2 hB hN hW ⟨mu, by omega⟩), outu) ∧
        outu.Nodup ∧
        outu.toFinset ⊆ Gu ∧
        outu.length = mu ∧
        fG h₀ + pG h₀ ≤ u + 1 ∧
        (∀ r < h₀,
          p * fG r ≤ (if mu < k then mu else mu + p) ∧
          pG r ≤ fG (r + 1) + pG (r + 1)) ∧
        tu ≤ ∑ r ∈ Finset.range (h₀ + 1), (fG r + pG r) * localCost r := by
    have hone_grp : ∀ (grp : Fin (nG * nG)) (cg : Fin (k + 1)) (hcg : cg.val < k),
        let mg := min (k - cg.val) (grpColl grp).card
        ∃ (tg : ℕ) (outg : List (Fin N × Fin N × E)) (fg pg : ℕ → ℕ),
          M.runSteps x tg (alg3EnterGroup hB hN hW M₀ g hgN hgB startOf grp cg) =
            ((if cg.val + mg = k then alg3Halt hnG2 hB hN hW ⟨k, Nat.lt_succ_self k⟩
              else if hn1 : grp.val + 1 < nG * nG then
                alg3EnterGroup hB hN hW M₀ g hgN hgB startOf ⟨grp.val + 1, hn1⟩
                  ⟨cg.val + mg, by omega⟩
              else alg3Halt hnG2 hB hN hW ⟨cg.val + mg, by omega⟩), outg) ∧
          outg.Nodup ∧ outg.toFinset ⊆ grpColl grp ∧ outg.length = mg ∧
          fg h₀ + pg h₀ = 1 ∧
          (∀ r < h₀, p * fg r ≤ (if cg.val + mg < k then mg else mg + p) ∧
            pg r ≤ fg (r + 1) + pg (r + 1)) ∧
          tg ≤ ∑ r ∈ Finset.range (h₀ + 1), (fg r + pg r) * localCost r := by
      intro grp cg hcg mg
      let initL := groupInitList hN M₀ g (grp.val / nG) (grp.val % nG) hgN
      have hG₁ : grp.val / nG < nG := Nat.div_lt_of_lt_mul grp.isLt
      have hG₂ : grp.val % nG < nG := Nat.mod_lt grp.val hnG_pos
      have hl_pos : 1 ≤ initL.length :=
        length_groupInitList_pos hN (by omega) hgN (hG_lt_M₀ _ hG₁) (hG_lt_M₀ _ hG₂)
      have hl_le : initL.length ≤ Bcap :=
        (length_groupInitList_le hN M₀ g _ _ hgN).trans hgB
      have hvg : ∀ r : Fin Bcap, r.val < initL.length →
          validPt grp h₀ (listToBatch hN initL r) := fun r hr ↦ by
        rw [listToBatch_of_lt hN initL hr]
        have hm := (mem_groupInitList_iff hN M₀ g _ _ hgN _).mp (List.getElem_mem hr)
        change initL[r.val].1.val < 2 * Nat.sqrt p * 2 ^ (K / 2 - h₀) ∧
          initL[r.val].2.val < 2 * Nat.sqrt p * 2 ^ (K / 2 - h₀) ∧
          (grp.val / nG) * (2 * Nat.sqrt p * 2 ^ (K / 2 - h₀)) + initL[r.val].1.val <
            2 ^ (K - h₀) ∧
          (grp.val % nG) * (2 * Nat.sqrt p * 2 ^ (K / 2 - h₀)) + initL[r.val].2.val <
            2 ^ (K - h₀)
        simpa [g, h₀, M₀] using hm
      have hinjg : ∀ r₁ r₂ : Fin Bcap, r₁.val < initL.length → r₂.val < initL.length →
          listToBatch hN initL r₁ = listToBatch hN initL r₂ → r₁ = r₂ :=
        fun r₁ r₂ h1 h2 heq ↦ by
          rw [listToBatch_of_lt hN initL h1, listToBatch_of_lt hN initL h2] at heq
          exact Fin.ext
            ((List.Nodup.getElem_inj_iff (nodup_groupInitList hN M₀ g _ _ hgN)).mp heq)
      obtain ⟨tg, outg, fg, pg, hrg, hndg, hsubg, hleng, hfpg, hcrg, htg⟩ :=
        hbatch h₀ le_rfl grp (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ (⟨0, hN⟩, ⟨0, hN⟩))
          (fun _ _ ↦ ⟨rfl, rfl, rfl⟩) ⟨initL.length, Nat.lt_succ_of_le hl_le⟩ hl_pos
          (listToBatch hN initL) hvg hinjg cg hcg
      refine ⟨tg, outg, fg, pg, ?_, hndg, hsubg, hleng, hfpg, hcrg, htg⟩
      change M.runSteps x tg (alg3Enter hB hN hW startOf grp ⟨h₀, Nat.lt_succ_self h₀⟩
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ (⟨0, hN⟩, ⟨0, hN⟩))
        ⟨initL.length, Nat.lt_succ_of_le hl_le⟩ (listToBatch hN initL) cg) = _
      rw [hrg]
      congr 1
      by_cases hhit : cg.val + mg = k
      · rw [ite_eq_left hhit, alg3Exit_of_eq (c := ⟨cg.val + mg, by omega⟩) hnG2 hB hN hW M₀ g hgN
          hgB startOf grp _ _ _ _ hhit]
      · rw [ite_eq_right hhit, alg3Exit_top_of_ne (c := ⟨cg.val + mg, by omega⟩) hnG2 hB hN hW M₀ g
          hgN hgB startOf grp _ _ _ hhit]
    intro u
    induction u with
    | zero =>
      intro hu G0 m0
      have hG0 : G0 = grpColl ⟨0, hnG2⟩ := by
        dsimp only [G0]
        have hf : (Finset.univ.filter fun grp : Fin (nG * nG) ↦ grp.val < 1) = {⟨0, hnG2⟩} := by
          ext grp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        rw [hf, Finset.singleton_biUnion]
      obtain ⟨tg, outg, fg, pg, hrg, hndg, hsubg, hleng, hfpg, hcrg, htg⟩ :=
        hone_grp ⟨0, hnG2⟩ 0 hk
      have hm0_eq : min (k - (0 : Fin (k + 1)).val) (grpColl ⟨0, hnG2⟩).card = m0 := by
        rw [Fin.val_zero, Nat.sub_zero, ← hG0]
      rw [← hG0] at hsubg
      rw [hm0_eq] at hleng
      have hcrg' : ∀ r < h₀,
          p * fg r ≤ (if m0 < k then m0 else m0 + p) ∧ pg r ≤ fg (r + 1) + pg (r + 1) := by
        intro r hr
        obtain ⟨c1, c2⟩ := hcrg r hr
        have hcond : (if (0 : Fin (k + 1)).val +
              min (k - (0 : Fin (k + 1)).val) (grpColl ⟨0, hnG2⟩).card < k
            then min (k - (0 : Fin (k + 1)).val) (grpColl ⟨0, hnG2⟩).card
            else min (k - (0 : Fin (k + 1)).val) (grpColl ⟨0, hnG2⟩).card + p) =
            (if m0 < k then m0 else m0 + p) := by
          rw [hm0_eq, Fin.val_zero, zero_add]
        exact ⟨hcond ▸ c1, c2⟩
      refine ⟨tg, outg, fg, pg, ?_, hndg, hsubg, hleng, hfpg.le, hcrg', htg⟩
      have hinit : M.init = alg3EnterGroup hB hN hW M₀ g hgN hgB startOf ⟨0, hnG2⟩ 0 :=
        alg3Machine_init hK hp hBp Tlev hTlev P hPTS hPobl
      rw [hinit, hrg]; congr 1
      by_cases hm0k : m0 = k
      · have h0k : (0 : Fin (k + 1)).val +
            min (k - (0 : Fin (k + 1)).val) (grpColl ⟨0, hnG2⟩).card = k :=
          (zero_add _).trans (hm0_eq.trans hm0k)
        rw [ite_eq_left h0k, ite_eq_left hm0k]
      · have h0nk : (0 : Fin (k + 1)).val +
            min (k - (0 : Fin (k + 1)).val) (grpColl ⟨0, hnG2⟩).card ≠ k := fun e ↦
          hm0k (hm0_eq.symm.trans ((zero_add _).symm.trans e))
        have hcf0 : (⟨(0 : Fin (k + 1)).val +
            min (k - (0 : Fin (k + 1)).val) (grpColl ⟨0, hnG2⟩).card, by omega⟩ :
            Fin (k + 1)) = ⟨m0, by omega⟩ :=
          Fin.ext ((zero_add _).trans hm0_eq)
        rw [ite_eq_right h0nk, ite_eq_right hm0k]
        by_cases h1 : 1 < nG * nG
        · simp only [show (⟨0, hnG2⟩ : Fin (nG * nG)).val + 1 = 1 from rfl,
            h1, ↓reduceDIte, hcf0]
        · simp only [show (⟨0, hnG2⟩ : Fin (nG * nG)).val + 1 = 1 from rfl,
            h1, ↓reduceDIte, hcf0]
    | succ u ihu =>
      intro hu Gu1 mu1
      obtain ⟨tu, outu, fGu, pGu, hrunu, hndu, hsubu, hlenu, hfhu, hcru, htu⟩ :=
        ihu (Nat.lt_of_succ_lt hu)
      let grpu : Fin (nG * nG) := ⟨u + 1, hu⟩
      let Gu := (Finset.univ.filter fun grp : Fin (nG * nG) ↦ grp.val < u + 1).biUnion grpColl
      let mu := min k Gu.card
      have hGu1 : Gu1 = Gu ∪ grpColl grpu := by
        dsimp only [Gu1, Gu]
        have hf : (Finset.univ.filter fun grp : Fin (nG * nG) ↦ grp.val < u + 1 + 1) =
            insert grpu (Finset.univ.filter fun grp : Fin (nG * nG) ↦ grp.val < u + 1) := by
          ext grp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, grpu]; omega
        rw [hf, Finset.biUnion_insert, Finset.union_comm]
      have hd_g : Disjoint Gu (grpColl grpu) :=
        disj_biUnion_left fun grp hg ↦ hgrp_disj trivial trivial fun e ↦ by
          have := (Finset.mem_filter.mp hg).2; rw [e] at this; exact Nat.lt_irrefl _ this
      have hcard1 : Gu1.card = Gu.card + (grpColl grpu).card := by
        rw [hGu1, Finset.card_union_of_disjoint hd_g]
      by_cases hhit : mu = k
      · have hmu1 : mu1 = mu := by dsimp [mu1, mu] at hhit ⊢; rw [hcard1]; omega
        refine ⟨tu, outu, fGu, pGu, ?_, hndu,
          hsubu.trans (by rw [hGu1]; exact Finset.subset_union_left),
          hlenu.trans hmu1.symm, hfhu.trans (Nat.le_succ _),
          fun r hr ↦ ⟨by rw [hmu1]; exact (hcru r hr).1, (hcru r hr).2⟩, htu⟩
        rw [hrunu, ite_eq_left hhit, ite_eq_left (hmu1 ▸ hhit)]
      · have hlt_k : mu < k := by dsimp [mu] at hhit ⊢; omega
        have hmu_eq : mu = Gu.card := by dsimp [mu] at hlt_k ⊢; omega
        obtain ⟨tg, outg, fg, pg, hrg, hndg, hsubg, hleng, hfpg, hcrg, htg⟩ :=
          hone_grp grpu ⟨mu, by omega⟩ hlt_k
        set mg := min (k - mu) (grpColl grpu).card
        have hm_add : mu + mg = mu1 := by dsimp [mu1, mg]; rw [hcard1, hmu_eq]; omega
        refine ⟨tu + tg, outu ++ outg, (fun r ↦ fGu r + fg r), (fun r ↦ pGu r + pg r),
          ?_, ?_, ?_, by rw [List.length_append, hlenu, hleng, hm_add], by dsimp; omega, ?_, ?_⟩
        · rw [AdaptiveQueryMachine.runSteps_add, hrunu]
          dsimp only; rw [ite_eq_right hhit, dite_eq_left hu, hrg]
          congr 1
          by_cases h1 : mu1 = k
          · have h1' : (⟨mu, by omega⟩ : Fin (k + 1)).val + mg = k := hm_add.trans h1
            rw [ite_eq_left h1', ite_eq_left h1]
          · have h1' : (⟨mu, by omega⟩ : Fin (k + 1)).val + mg ≠ k := hm_add.symm ▸ h1
            have hfin : (⟨mu + mg, by omega⟩ : Fin (k + 1)) = ⟨mu1, by omega⟩ := Fin.ext hm_add
            rw [ite_eq_right h1', ite_eq_right h1]
            dsimp only [grpu]
            split_ifs <;> rw [hfin]
        · refine List.nodup_append.mpr ⟨hndu, hndg, fun a hau b hbg hab ↦ ?_⟩
          subst hab
          exact Finset.disjoint_left.mp hd_g
            (hsubu (List.mem_toFinset.mpr hau)) (hsubg (List.mem_toFinset.mpr hbg))
        · rw [List.toFinset_append, hGu1]; exact Finset.union_subset_union hsubu hsubg
        · intro r hr
          refine ⟨?_, by dsimp; have := (hcru r hr).2; have := (hcrg r hr).2; omega⟩
          rw [mul_add]
          have h1 : p * fGu r ≤ mu := by have := (hcru r hr).1; rwa [ite_eq_left hlt_k] at this
          have h2 := (hcrg r hr).1
          dsimp only at h2
          rw [hm_add] at h2
          by_cases hlt1 : mu1 < k
          · rw [ite_eq_left hlt1] at h2 ⊢; omega
          · rw [ite_eq_right hlt1] at h2 ⊢; omega
        · have hsum : (∑ r ∈ Finset.range (h₀ + 1),
              ((fGu r + fg r) + (pGu r + pg r)) * localCost r) =
              (∑ r ∈ Finset.range (h₀ + 1), (fGu r + pGu r) * localCost r) +
              (∑ r ∈ Finset.range (h₀ + 1), (fg r + pg r) * localCost r) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          rw [hsum]; omega
  -- Finish: evaluate `hgroups` at `u = nG * nG - 1` and bound total calls at every level by `Cmax`!
  obtain ⟨t, out, fG, pG, hrun, hnd, hsub, hlen, hfh₀, hcr, ht⟩ :=
    hgroups (nG * nG - 1) (by omega)
  have hlast : nG * nG - 1 + 1 = nG * nG := by omega
  have hGall : ((Finset.univ.filter fun grp : Fin (nG * nG) ↦ grp.val < nG * nG).biUnion
      grpColl) = setCollision A B := by
    rw [← hgrp_union]
    exact congrArg (fun S ↦ S.biUnion grpColl)
      (Finset.filter_eq_self.mpr fun grp _ ↦ grp.isLt)
  set m := min k (setCollision A B).card
  have hm_all : min k
      ((Finset.univ.filter fun grp : Fin (nG * nG) ↦ grp.val < nG * nG - 1 + 1).biUnion
        grpColl).card = m := by
    rw [hlast, hGall]
  rw [hlast] at hfh₀
  rw [hlast, hGall] at hsub hlen hcr
  let Cmax : ℕ := nG * nG + h₀ * (m / p + 1)
  have htot_le : ∀ r ≤ h₀, fG r + pG r ≤ nG * nG + (h₀ - r) * (m / p + 1) := by
    intro r hr
    obtain ⟨d, rfl⟩ : ∃ d, r = h₀ - d := ⟨h₀ - r, by omega⟩
    induction d with
    | zero => simpa using hfh₀
    | succ d ihd =>
      by_cases hlt : d < h₀
      · have hr_lt : h₀ - (d + 1) < h₀ := by omega
        have hr1 : h₀ - (d + 1) + 1 = h₀ - d := by omega
        obtain ⟨hf_le, hp_le⟩ := hcr (h₀ - (d + 1)) hr_lt
        have hf_div : fG (h₀ - (d + 1)) ≤ m / p + 1 := by
          have h1 : p * fG (h₀ - (d + 1)) ≤ m + p := hf_le.trans (by split_ifs <;> omega)
          have h2 : fG (h₀ - (d + 1)) ≤ (m + p) / p := (Nat.le_div_iff_mul_le hp).mpr (by linarith)
          rwa [Nat.add_div_right m hp] at h2
        rw [hr1] at hp_le
        have hprev := ihd (by omega)
        have hsub1 : h₀ - (h₀ - (d + 1)) = h₀ - (h₀ - d) + 1 := by omega
        rw [hsub1, Nat.succ_mul]
        omega
      · have heq : h₀ - (d + 1) = h₀ - d := by omega
        simpa [heq] using ihd (by omega)
  have hcalls_Cmax : ∀ r ≤ h₀, fG r + pG r ≤ Cmax := fun r hr ↦
    (htot_le r hr).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le h₀ r)) _)
  let sf : σ := if m = k then alg3Halt hnG2 hB hN hW ⟨k, Nat.lt_succ_self k⟩
    else alg3Halt hnG2 hB hN hW ⟨m, by omega⟩
  refine ⟨t, sf, out, ?_, by
    dsimp [sf]; split_ifs <;> exact alg3Machine_halted_halt hK hp hBp Tlev hTlev P hPTS hPobl _,
    hnd, hsub, hlen, ?_⟩
  · rw [hrun]; congr 1
    by_cases hmk : m = k
    · rw [ite_eq_left (hm_all.trans hmk)]; dsimp only [sf]; rw [ite_eq_left hmk]
    · have hnn : ¬(nG * nG - 1 + 1 < nG * nG) := by omega
      rw [ite_eq_right (hm_all.symm ▸ hmk), dite_eq_right hnn]
      dsimp only [sf]; rw [ite_eq_right hmk]
      congr 1; exact Fin.ext hm_all
  · calc t ≤ ∑ r ∈ Finset.range (h₀ + 1), Cmax * localCost r :=
          ht.trans (Finset.sum_le_sum fun r hr ↦
            Nat.mul_le_mul_right _ (hcalls_Cmax r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))))
      _ = Cmax * ∑ r ∈ Finset.range (h₀ + 1), localCost r := (Finset.mul_sum _ _ _).symm
      _ = Cmax * (2 * Bcap + ∑ h ∈ Finset.Icc 1 h₀, (Tlev h * (g * 2 ^ (h₀ - h)) + 1)) := by
          congr 1
          have hsplit : Finset.range (h₀ + 1) = insert 0 (Finset.Icc 1 h₀) := by
            ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          congr 1
          refine Finset.sum_congr rfl fun h hh ↦ ?_
          have hne : h ≠ 0 := by have := (Finset.mem_Icc.mp hh).1; omega
          simp [localCost, hne, span]

end Papers.arxiv_2306_15817
