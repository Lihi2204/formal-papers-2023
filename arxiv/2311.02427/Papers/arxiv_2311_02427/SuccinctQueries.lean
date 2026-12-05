module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Girish Balakrishnan, Sankardeep
   Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane, "Succinct Data Structure for
   Graphs with $d$-Dimensional $t$-Representation", arXiv:2311.02427,
   https://arxiv.org/abs/2311.02427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02427.SuccinctAdj

import Mathlib.Tactic.Ring

/-!
# General Adjacency, `neighbor(u)` Queries & Step 3 Counterexample (Theorem 3)

This module builds on `SuccinctAdj` to complete the Word-RAM query suite of Theorem 3
(`thm:tdintervalub`, `main.tex:157-164, 379-420`):

1. **`adjGeneralCode` (`O(t^2 * d)` instructions)**: general adjacency test for every
   `R : IntTDRep n t d` without `IsAxis1Separated`.
2. **`neighborScanCode` / `neighborScanGeneralCode`**: scans `v ∈ Fin n` writing duplicate-free
   neighbors of `u` into a disjoint output buffer in `O(d * t * n)` (`IsAxis1Separated`) or
   `O(d * t^2 * n)` (general) Word-RAM instructions.
3. **`d = 1` `neighbor1D` (`neighbor1DReport`, `neighbor1D_exec_bounds`)**: combines
   `decodeIntervalCode`, `rsRankCode` (`O(log log (2 * t))`), `tdRMQ_intervalReport_spec`
   (`≤ 2 * deg u + 3` RMQ calls per `(p, q)`), and `permInvCode` (`O(f)`) to report all neighbors of
   `u` in `O(t^2 * (f + log log (2 * t)) * (deg u + 1))` Word-RAM work.
4. **`adj_step3_left_advance_counterexample`**: concrete `d = 2, t = 2, n = 2` axis-1-separated
   `IntTDRep` proving that literal `main.tex:384` left-endpoint advance misses a valid edge.

## Main definitions

* `Papers.arxiv_2311_02427.adjGeneralCode`, `neighborScanCode`, `neighborScanGeneralCode`:
  Word-RAM query programs.
* `Papers.arxiv_2311_02427.neighbor1DReport`: `d = 1` RMQ-based neighbor reporting procedure.
* `Papers.arxiv_2311_02427.leftAdvanceCounterexampleRep`, `paperAdjLeftAdvance`: Step 3
  counterexample.

## Main results

* `Papers.arxiv_2311_02427.adjGeneralCode_exec`, `neighborScanCode_exec`,
  `neighborScanGeneralCode_exec`: worst-case Word-RAM execution bounds and exactness.
* `Papers.arxiv_2311_02427.neighbor1D_exec_bounds`: `d = 1` Word-RAM neighbor reporting bounds.
* `Papers.arxiv_2311_02427.adj_step3_left_advance_counterexample`: disproof of literal Step 3.
-/

public section

namespace Papers.arxiv_2311_02427

open Cslib.WordRAM

private def noopCode {r : ℕ} (reg : Fin r) : Code .standard r := .op (.copy reg reg)

private lemma execWithin_noop {r w : ℕ} {reg : Fin r} {x : Data r} :
    ExecWithin w (noopCode reg) x x 1 := by
  have h : x.set reg (x.regs reg) = x := by
    cases x; simp [Data.set, Function.update_eq_self]
  simpa [noopCode, h] using
    (ExecWithin.copy (B := .standard) (w := w) (d := reg) (s := reg) (x := x))

private lemma extend_lt {m k K : ℕ} {f : Fin m → Fin k} (hf : ∀ i, K ≤ (f i).val)
    (w1 : Data m) (u : Data k) (r : Fin k) (hr : r.val < K) :
    (w1.extend f u).regs r = u.regs r := by
  dsimp [Data.extend]
  rw [Function.extend_apply']
  rintro ⟨i, hi⟩
  have := hf i; rw [hi] at this; omega

/-! ### `O(t^2 * d)` General Adjacency Program `adjGeneralCode` -/

/-- Fixed `O(t^2 * d)`-time Word-RAM `adj(u, v)` program valid for EVERY `R : IntTDRep n t d`
without requiring `IsAxis1Separated`. -/
def adjGeneralCode : Code .standard 116 :=
  open AdjReg in
  let init : Code .standard 116 := ram[
    rZero ← #0; rOne ← #1; t1 ← base + rOne; rT ← *t1; rP ← #0; out ← #0]
  let innerBody : Code .standard 116 :=
    (ram[cBase ← base; cU ← rUIn; cV ← rVIn; cP ← rP; cQ ← rQ]).seq <|
    (checkBoxCode.rename chkMap).seq <|
    (ram[hit ← cOut]).seq <|
    (Code.branch (.lt rZero hit) (ram[out ← #1]) (noopCode out)).seq <|
    (ram[rQ ← rQ + rOne])
  let outerBody : Code .standard 116 :=
    (ram[rQ ← #0]).seq <| (Code.loop (.lt rQ rT) innerBody).seq (ram[rP ← rP + rOne])
  .branch (.eq rUIn rVIn) (ram[out ← #0]) (init.seq (.loop (.lt rP rT) outerBody))

/-- **General `adj(u, v)` without `IsAxis1Separated`**:
`adjGeneralCode` decides `R.toGraph.Adj u v` in at most `t * t * (291,000 * d + 40) + 20 * t + 30`
(`O(t^2 * d)`) Word-RAM instructions for EVERY `R : IntTDRep n t d`. -/
theorem adjGeneralCode_exec {n t d addr w f : ℕ} {R : IntTDRep n t d} {x : Data 116}
    (u v : Fin n)
    (hfits : SuccinctGraphFits addr w f R) (hlayout : SuccinctGraphAt addr w f R x.mem)
    (hbase : x.regs AdjReg.base = addr) (hu : x.regs AdjReg.rUIn = u.val)
    (hv : x.regs AdjReg.rVIn = v.val) :
    ∃ y, ExecWithin w adjGeneralCode x y (t * t * (291000 * d + 40) + 20 * t + 30) ∧
      (y.regs AdjReg.out = 1 ↔ R.toGraph.Adj u v) ∧
      (y.regs AdjReg.out = 0 ∨ y.regs AdjReg.out = 1) ∧
      y.regs AdjReg.base = addr ∧ y.regs AdjReg.rUIn = u.val ∧
      y.regs AdjReg.rVIn = v.val ∧ y.mem = x.mem := by
  classical
  have ⟨hw5, hfitTot, _, _, hfit2T, _, _, _, _, _, _, _, _, _⟩ := hfits
  have ⟨_, hmT, _, _, _, _, _, _, _, _, _⟩ := hlayout
  have hf0 : Fits w 0 := Nat.two_pow_pos w
  have hf1 : Fits w 1 := lt_of_le_of_lt (by omega) hfitTot
  have hfa1 : Fits w (addr + 1) := lt_of_le_of_lt (by omega) hfitTot
  unfold adjGeneralCode
  by_cases huv : u = v
  · subst huv
    have hret : ∃ y, ExecWithin w (open AdjReg in (ram[out ← #0] : Code .standard 116)) x y 1 ∧
        y.regs AdjReg.out = 0 ∧ y.regs AdjReg.base = addr ∧
        y.regs AdjReg.rUIn = u.val ∧ y.regs AdjReg.rVIn = u.val ∧ y.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [hf0]; wram_simp [hbase, hu, hv]
    rcases hret with ⟨y, hy, hyo, hyb, hyu, hyv, hym⟩
    exact ⟨y, (hy.branch_pos (cond := .eq AdjReg.rUIn AdjReg.rVIn)
        (by change x.regs _ = x.regs _; rw [hu, hv])).mono (by omega),
      by simp [hyo], Or.inl hyo, hyb, hyu, hyv, hym⟩
  · have huv_val : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
    set innerBody : Code .standard 116 := open AdjReg in
      (ram[cBase ← base; cU ← rUIn; cV ← rVIn; cP ← rP; cQ ← rQ]).seq <|
      (checkBoxCode.rename chkMap).seq <|
      (ram[hit ← cOut]).seq <|
      (Code.branch (.lt rZero hit) (ram[out ← #1]) (noopCode out)).seq <|
      (ram[rQ ← rQ + rOne])
    set outerBody : Code .standard 116 := open AdjReg in
      (ram[rQ ← #0]).seq <| (Code.loop (.lt rQ rT) innerBody).seq (ram[rP ← rP + rOne])
    have hinit : ∃ s0, ExecWithin w (open AdjReg in (ram[
        rZero ← #0; rOne ← #1; t1 ← base + rOne; rT ← *t1; rP ← #0; out ← #0] : Code .standard 116))
        x s0 6 ∧ s0.regs AdjReg.base = addr ∧ s0.regs AdjReg.rUIn = u.val ∧
        s0.regs AdjReg.rVIn = v.val ∧ s0.regs AdjReg.rT = t ∧ s0.regs AdjReg.rP = 0 ∧
        s0.regs AdjReg.out = 0 ∧ s0.regs AdjReg.rZero = 0 ∧ s0.regs AdjReg.rOne = 1 ∧
        s0.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [hbase, hmT, hf0, hf1, hfa1]
      wram_simp [hbase, hu, hv, hmT]
    rcases hinit with ⟨s0, hs0, h0b, h0u, h0v, h0T, h0p, h0out, h0z, h0o, h0m⟩
    have hinnerStep : ∀ (p0 q0 : Fin t) (cur : Data 116) (acc : Bool),
        cur.regs AdjReg.base = addr → cur.regs AdjReg.rUIn = u.val →
        cur.regs AdjReg.rVIn = v.val → cur.regs AdjReg.rT = t →
        cur.regs AdjReg.rP = p0.val → cur.regs AdjReg.rQ = q0.val →
        cur.regs AdjReg.out = (if acc then 1 else 0) →
        cur.regs AdjReg.rZero = 0 → cur.regs AdjReg.rOne = 1 → cur.mem = x.mem →
        ∃ nxt, ExecWithin w innerBody cur nxt (291000 * d + 35) ∧
          nxt.regs AdjReg.base = addr ∧ nxt.regs AdjReg.rUIn = u.val ∧
          nxt.regs AdjReg.rVIn = v.val ∧ nxt.regs AdjReg.rT = t ∧
          nxt.regs AdjReg.rP = p0.val ∧ nxt.regs AdjReg.rQ = q0.val + 1 ∧
          nxt.regs AdjReg.out =
            (if (acc || decide (R.boxIntersects u p0 v q0)) then 1 else 0) ∧
          nxt.regs AdjReg.rZero = 0 ∧ nxt.regs AdjReg.rOne = 1 ∧ nxt.mem = x.mem := by
      intro p0 q0 cur acc hcb hcu hcv hcT hcp hcq hcout hcz hco hcm
      have hfQ1 : Fits w (q0.val + 1) := lt_of_le_of_lt (by have := q0.isLt; omega) hfit2T
      have hp1 : ∃ z1, ExecWithin w (open AdjReg in (ram[
          cBase ← base; cU ← rUIn; cV ← rVIn; cP ← rP; cQ ← rQ] : Code .standard 116)) cur z1 5 ∧
          z1.regs AdjReg.base = addr ∧ z1.regs AdjReg.rUIn = u.val ∧ z1.regs AdjReg.rVIn = v.val ∧
          z1.regs AdjReg.rT = t ∧ z1.regs AdjReg.rP = p0.val ∧ z1.regs AdjReg.rQ = q0.val ∧
          z1.regs AdjReg.out = (if acc then 1 else 0) ∧ z1.regs AdjReg.rZero = 0 ∧
          z1.regs AdjReg.rOne = 1 ∧ z1.regs AdjReg.cBase = addr ∧ z1.regs AdjReg.cU = u.val ∧
          z1.regs AdjReg.cV = v.val ∧ z1.regs AdjReg.cP = p0.val ∧ z1.regs AdjReg.cQ = q0.val ∧
          z1.mem = x.mem := by
        refine WP.exists_execWithin ?_; wram_exec [hcb, hcu, hcv, hcp, hcq]
        wram_simp [hcb, hcu, hcv, hcT, hcp, hcq, hcout, hcz, hco, hcm]
      rcases hp1 with ⟨z1, hz1, h1b, h1u, h1v, h1T, h1p, h1q, h1out, h1z, h1o,
        h1cb, h1cu, h1cv, h1cp, h1cq, h1m⟩
      rcases checkBoxCode_exec u v p0 q0 hfits (h1m ▸ hlayout)
          (x := z1.comap AdjReg.chkMap) h1cb h1cu h1cv h1cp h1cq with
        ⟨w1, hw1, hw1o, hw1b, _, _, _, _, _, hw1m⟩
      set z2 := w1.extend AdjReg.chkMap z1
      have hz2 : ExecWithin w (checkBoxCode.rename AdjReg.chkMap) z1 z2 (291000 * d + 20) :=
        hw1.rename AdjReg.chkMap_inj
      have hk : ∀ r : Fin 116, r.val < 20 → z2.regs r = z1.regs r :=
        extend_lt (fun k ↦ by rw [AdjReg.chkMap_val]; omega) w1 z1
      have h2o : z2.regs AdjReg.cOut = (if R.boxIntersects u p0 v q0 then 1 else 0) := by
        change Function.extend AdjReg.chkMap w1.regs z1.regs (AdjReg.chkMap CheckReg.out) = _
        rw [AdjReg.chkMap_inj.extend_apply]
        by_cases hb : R.boxIntersects u p0 v q0
        · simp [hb, hw1o.mpr hb]
        · rcases hw1b with h0 | h1
          · simp [hb, h0]
          · exact (hb (hw1o.mp h1)).elim
      have h2m : z2.mem = x.mem := hw1m.trans h1m
      have hp2 : ∃ z3, ExecWithin w (open AdjReg in (ram[hit ← cOut] : Code .standard 116))
          z2 z3 1 ∧ z3.regs AdjReg.base = addr ∧ z3.regs AdjReg.rUIn = u.val ∧
          z3.regs AdjReg.rVIn = v.val ∧ z3.regs AdjReg.rT = t ∧ z3.regs AdjReg.rP = p0.val ∧
          z3.regs AdjReg.rQ = q0.val ∧ z3.regs AdjReg.out = (if acc then 1 else 0) ∧
          z3.regs AdjReg.rZero = 0 ∧ z3.regs AdjReg.rOne = 1 ∧
          z3.regs AdjReg.hit = (if R.boxIntersects u p0 v q0 then 1 else 0) ∧ z3.mem = x.mem := by
        refine WP.exists_execWithin ?_; wram_exec [h2o]
        wram_simp [h2o, (hk _ (by decide)).trans h1b, (hk _ (by decide)).trans h1u,
          (hk _ (by decide)).trans h1v, (hk _ (by decide)).trans h1T,
          (hk _ (by decide)).trans h1p, (hk _ (by decide)).trans h1q,
          (hk _ (by decide)).trans h1out, (hk _ (by decide)).trans h1z,
          (hk _ (by decide)).trans h1o, h2m]
      rcases hp2 with ⟨z3, hz3, h3b, h3u, h3v, h3T, h3p, h3q, h3out, h3z, h3o, h3hit, h3m⟩
      have hbr : ∃ z4, ExecWithin w (open AdjReg in
          (Code.branch (.lt rZero hit) (ram[out ← #1]) (noopCode out) : Code .standard 116))
          z3 z4 3 ∧
          z4.regs AdjReg.base = addr ∧ z4.regs AdjReg.rUIn = u.val ∧ z4.regs AdjReg.rVIn = v.val ∧
          z4.regs AdjReg.rT = t ∧ z4.regs AdjReg.rP = p0.val ∧ z4.regs AdjReg.rQ = q0.val ∧
          z4.regs AdjReg.out =
            (if (acc || decide (R.boxIntersects u p0 v q0)) then 1 else 0) ∧
          z4.regs AdjReg.rZero = 0 ∧ z4.regs AdjReg.rOne = 1 ∧ z4.mem = x.mem := by
        by_cases hb : R.boxIntersects u p0 v q0
        · have hset : ∃ z4, ExecWithin w (open AdjReg in (ram[out ← #1] : Code .standard 116))
              z3 z4 1 ∧ z4.regs AdjReg.base = addr ∧ z4.regs AdjReg.rUIn = u.val ∧
              z4.regs AdjReg.rVIn = v.val ∧ z4.regs AdjReg.rT = t ∧ z4.regs AdjReg.rP = p0.val ∧
              z4.regs AdjReg.rQ = q0.val ∧ z4.regs AdjReg.out = 1 ∧ z4.regs AdjReg.rZero = 0 ∧
              z4.regs AdjReg.rOne = 1 ∧ z4.mem = x.mem := by
            refine WP.exists_execWithin ?_; wram_exec [hf1]
            wram_simp [h3b, h3u, h3v, h3T, h3p, h3q, h3z, h3o, h3m]
          rcases hset with ⟨z4, hz4, h4b, h4u, h4v, h4T, h4p, h4q, h4out, h4z, h4o, h4m⟩
          exact ⟨z4, (hz4.branch_pos (cond := .lt AdjReg.rZero AdjReg.hit)
              (by change z3.regs _ < z3.regs _; rw [h3z, h3hit]; simp [hb])).mono (by omega),
            h4b, h4u, h4v, h4T, h4p, h4q, by simp [hb, h4out], h4z, h4o, h4m⟩
        · exact ⟨z3, (execWithin_noop.branch_neg (cond := .lt AdjReg.rZero AdjReg.hit)
              (by change ¬ z3.regs _ < z3.regs _; rw [h3z, h3hit]; simp [hb])).mono
              (by omega), h3b, h3u, h3v, h3T, h3p, h3q, by simp [hb, h3out], h3z, h3o, h3m⟩
      rcases hbr with ⟨z4, hz4, h4b, h4u, h4v, h4T, h4p, h4q, h4out, h4z, h4o, h4m⟩
      have hinc : ∃ nxt, ExecWithin w (open AdjReg in (ram[rQ ← rQ + rOne] : Code .standard 116))
          z4 nxt 1 ∧ nxt.regs AdjReg.base = addr ∧ nxt.regs AdjReg.rUIn = u.val ∧
          nxt.regs AdjReg.rVIn = v.val ∧ nxt.regs AdjReg.rT = t ∧ nxt.regs AdjReg.rP = p0.val ∧
          nxt.regs AdjReg.rQ = q0.val + 1 ∧
          nxt.regs AdjReg.out =
            (if (acc || decide (R.boxIntersects u p0 v q0)) then 1 else 0) ∧
          nxt.regs AdjReg.rZero = 0 ∧ nxt.regs AdjReg.rOne = 1 ∧ nxt.mem = x.mem := by
        refine WP.exists_execWithin ?_; wram_exec [h4q, h4o, hfQ1]
        wram_simp [h4b, h4u, h4v, h4T, h4p, h4q, h4out, h4z, h4o, h4m]
      rcases hinc with ⟨nxt, hnxt, hnb, hnu, hnv, hnT, hnp, hnq, hnout, hnz, hno, hnm⟩
      exact ⟨nxt, (hz1.seq (hz2.seq (hz3.seq (hz4.seq hnxt)))).mono (by omega),
        hnb, hnu, hnv, hnT, hnp, hnq, hnout, hnz, hno, hnm⟩
    have hinnerLoop : ∀ (m q0 : ℕ) (p0 : Fin t) (cur : Data 116) (acc0 : Bool), m + q0 = t →
        cur.regs AdjReg.base = addr → cur.regs AdjReg.rUIn = u.val →
        cur.regs AdjReg.rVIn = v.val → cur.regs AdjReg.rT = t →
        cur.regs AdjReg.rP = p0.val → cur.regs AdjReg.rQ = q0 →
        cur.regs AdjReg.out =
          (if (acc0 = true ∨ ∃ q1 : Fin t, q1.val < q0 ∧ R.boxIntersects u p0 v q1) then 1 else 0) →
        cur.regs AdjReg.rZero = 0 → cur.regs AdjReg.rOne = 1 → cur.mem = x.mem →
        ∃ z, ExecWithin w (.loop (.lt AdjReg.rQ AdjReg.rT) innerBody) cur z
            (m * (291000 * d + 40) + 2) ∧
          z.regs AdjReg.base = addr ∧ z.regs AdjReg.rUIn = u.val ∧
          z.regs AdjReg.rVIn = v.val ∧ z.regs AdjReg.rT = t ∧ z.regs AdjReg.rP = p0.val ∧
          z.regs AdjReg.out =
            (if (acc0 = true ∨ ∃ q1 : Fin t, R.boxIntersects u p0 v q1) then 1 else 0) ∧
          z.regs AdjReg.rZero = 0 ∧ z.regs AdjReg.rOne = 1 ∧ z.mem = x.mem := by
      intro m
      induction m with
      | zero =>
        intro q0 p0 cur acc0 hmq hcb hcu hcv hcT hcp hcq hcout hcz hco hcm
        have hexit := ExecWithin.loop_exit (w := w) (cond := .lt AdjReg.rQ AdjReg.rT)
          (body := innerBody) (by change ¬ cur.regs _ < cur.regs _; rw [hcq, hcT]; omega)
        refine ⟨cur, hexit.mono (by omega), hcb, hcu, hcv, hcT, hcp, ?_, hcz, hco, hcm⟩
        rw [hcout]; congr 1; apply propext
        exact ⟨fun h ↦ h.imp id fun ⟨q1, _, hb⟩ ↦ ⟨q1, hb⟩,
          fun h ↦ h.imp id fun ⟨q1, hb⟩ ↦ ⟨q1, by have := q1.isLt; omega, hb⟩⟩
      | succ m ih =>
        intro q0 p0 cur acc0 hmq hcb hcu hcv hcT hcp hcq hcout hcz hco hcm
        have hq0_lt : q0 < t := by omega
        set acc : Bool :=
          decide (acc0 = true ∨ ∃ q1 : Fin t, q1.val < q0 ∧ R.boxIntersects u p0 v q1)
        have hcout' : cur.regs AdjReg.out = (if acc then 1 else 0) := by
          rw [hcout]
          by_cases h : acc0 = true ∨ ∃ q1 : Fin t, q1.val < q0 ∧ R.boxIntersects u p0 v q1 <;>
            simp [acc, h]
        rcases hinnerStep p0 ⟨q0, hq0_lt⟩ cur acc hcb hcu hcv hcT hcp hcq hcout' hcz hco hcm with
          ⟨nxt, hnxt, hnb, hnu, hnv, hnT, hnp, hnq, hnout, hnz, hno, hnm⟩
        have hnout' : nxt.regs AdjReg.out =
            (if (acc0 = true ∨ ∃ q1 : Fin t, q1.val < q0 + 1 ∧ R.boxIntersects u p0 v q1)
              then 1 else 0) := by
          rw [hnout]
          have hiff : (acc || decide (R.boxIntersects u p0 v ⟨q0, hq0_lt⟩)) = true ↔
              (acc0 = true ∨ ∃ q1 : Fin t, q1.val < q0 + 1 ∧ R.boxIntersects u p0 v q1) := by
            simp only [acc, Bool.or_eq_true, decide_eq_true_eq]
            constructor
            · rintro ((h | ⟨q1, h1, h2⟩) | h)
              · exact Or.inl h
              · exact Or.inr ⟨q1, by omega, h2⟩
              · exact Or.inr ⟨⟨q0, hq0_lt⟩, Nat.lt_succ_self q0, h⟩
            · rintro (h | ⟨q1, h1, h2⟩)
              · exact Or.inl (Or.inl h)
              · rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | heq
                · exact Or.inl (Or.inr ⟨q1, hlt, h2⟩)
                · exact Or.inr ((Fin.ext heq : q1 = ⟨q0, hq0_lt⟩) ▸ h2)
          by_cases h : acc0 = true ∨ ∃ q1 : Fin t, q1.val < q0 + 1 ∧ R.boxIntersects u p0 v q1
          · rw [hiff.mpr h]; exact (ite_eq_left_iff.mpr fun hc ↦ (hc h).elim).symm
          · have hf : (acc || decide (R.boxIntersects u p0 v ⟨q0, hq0_lt⟩)) = false := by
              cases hval : (acc || decide (R.boxIntersects u p0 v ⟨q0, hq0_lt⟩))
              · rfl
              · exact (h (hiff.mp hval)).elim
            rw [hf]; exact (ite_eq_right_iff.mpr fun hc ↦ (h hc).elim).symm
        rcases ih (q0 + 1) p0 nxt acc0 (by omega) hnb hnu hnv hnT hnp hnq hnout' hnz hno hnm with
          ⟨z, hz, hzb, hzu, hzv, hzT, hzp, hzout, hzz, hzo, hzm⟩
        have hiter := ExecWithin.loop_iter
          (by change cur.regs _ < cur.regs _; rw [hcq, hcT]; omega) hnxt hz
        have hbd : (291000 * d + 35) + (m * (291000 * d + 40) + 2) + 2 ≤
            (m + 1) * (291000 * d + 40) + 2 := by
          have : (m + 1) * (291000 * d + 40) = m * (291000 * d + 40) + (291000 * d + 40) := by ring
          omega
        exact ⟨z, hiter.mono hbd, hzb, hzu, hzv, hzT, hzp, hzout, hzz, hzo, hzm⟩
    have houterLoop : ∀ (m p0 : ℕ) (cur : Data 116), m + p0 = t →
        cur.regs AdjReg.base = addr → cur.regs AdjReg.rUIn = u.val →
        cur.regs AdjReg.rVIn = v.val → cur.regs AdjReg.rT = t →
        cur.regs AdjReg.rP = p0 →
        cur.regs AdjReg.out =
          (if (∃ p1 : Fin t, p1.val < p0 ∧ ∃ q1 : Fin t, R.boxIntersects u p1 v q1) then 1 else 0) →
        cur.regs AdjReg.rZero = 0 → cur.regs AdjReg.rOne = 1 → cur.mem = x.mem →
        ∃ y, ExecWithin w (.loop (.lt AdjReg.rP AdjReg.rT) outerBody) cur y
            (m * (t * (291000 * d + 40) + 10) + 2) ∧
          y.regs AdjReg.out = (if (∃ p1 q1 : Fin t, R.boxIntersects u p1 v q1) then 1 else 0) ∧
          y.regs AdjReg.base = addr ∧ y.regs AdjReg.rUIn = u.val ∧
          y.regs AdjReg.rVIn = v.val ∧ y.mem = x.mem := by
      intro m
      induction m with
      | zero =>
        intro p0 cur hmp hcb hcu hcv hcT hcp hcout _ _ hcm
        have hexit := ExecWithin.loop_exit (w := w) (cond := .lt AdjReg.rP AdjReg.rT)
          (body := outerBody) (by change ¬ cur.regs _ < cur.regs _; rw [hcp, hcT]; omega)
        refine ⟨cur, hexit.mono (by omega), ?_, hcb, hcu, hcv, hcm⟩
        rw [hcout]; congr 1; apply propext
        exact ⟨fun ⟨p1, _, h⟩ ↦ ⟨p1, h⟩, fun ⟨p1, h⟩ ↦ ⟨p1, by have := p1.isLt; omega, h⟩⟩
      | succ m ih =>
        intro p0 cur hmp hcb hcu hcv hcT hcp hcout hcz hco hcm
        have hp0_lt : p0 < t := by omega
        have hfP1 : Fits w (p0 + 1) := lt_of_le_of_lt (by omega) hfit2T
        set acc0 : Bool :=
          decide (∃ p1 : Fin t, p1.val < p0 ∧ ∃ q1 : Fin t, R.boxIntersects u p1 v q1)
        have hq0 : ∃ z1,
            ExecWithin w (open AdjReg in (ram[rQ ← #0] : Code .standard 116)) cur z1 1 ∧
            z1.regs AdjReg.base = addr ∧ z1.regs AdjReg.rUIn = u.val ∧ z1.regs AdjReg.rVIn = v.val ∧
            z1.regs AdjReg.rT = t ∧ z1.regs AdjReg.rP = p0 ∧ z1.regs AdjReg.rQ = 0 ∧
            z1.regs AdjReg.out =
              (if (acc0 = true ∨ ∃ q1 : Fin t, q1.val < 0 ∧ R.boxIntersects u ⟨p0, hp0_lt⟩ v q1)
                then 1 else 0) ∧
            z1.regs AdjReg.rZero = 0 ∧ z1.regs AdjReg.rOne = 1 ∧ z1.mem = x.mem := by
          refine WP.exists_execWithin ?_; wram_exec [hf0]
          have h1 : cur.regs AdjReg.out =
              (if (acc0 = true ∨ ∃ q1 : Fin t, q1.val < 0 ∧ R.boxIntersects u ⟨p0, hp0_lt⟩ v q1)
                then 1 else 0) := by
            rw [hcout]
            by_cases h : ∃ p1 : Fin t, p1.val < p0 ∧ ∃ q1 : Fin t, R.boxIntersects u p1 v q1 <;>
              simp [acc0, h]
          wram_simp [hcb, hcu, hcv, hcT, hcp, h1, hcz, hco, hcm]
        rcases hq0 with ⟨z1, hz1, h1b, h1u, h1v, h1T, h1p, h1q, h1out, h1z, h1o, h1m⟩
        rcases hinnerLoop t 0 ⟨p0, hp0_lt⟩ z1 acc0 (by omega) h1b h1u h1v h1T h1p h1q h1out
            h1z h1o h1m with ⟨z2, hz2, h2b, h2u, h2v, h2T, h2p, h2out, h2z, h2o, h2m⟩
        have hinc : ∃ nxt, ExecWithin w (open AdjReg in (ram[rP ← rP + rOne] : Code .standard 116))
            z2 nxt 1 ∧ nxt.regs AdjReg.base = addr ∧ nxt.regs AdjReg.rUIn = u.val ∧
            nxt.regs AdjReg.rVIn = v.val ∧ nxt.regs AdjReg.rT = t ∧ nxt.regs AdjReg.rP = p0 + 1 ∧
            nxt.regs AdjReg.out =
              (if (∃ p1 : Fin t, p1.val < p0 + 1 ∧ ∃ q1 : Fin t, R.boxIntersects u p1 v q1)
                then 1 else 0) ∧
            nxt.regs AdjReg.rZero = 0 ∧ nxt.regs AdjReg.rOne = 1 ∧ nxt.mem = x.mem := by
          refine WP.exists_execWithin ?_; wram_exec [h2p, h2o, hfP1]
          have h2out' : z2.regs AdjReg.out =
              (if (∃ p1 : Fin t, p1.val < p0 + 1 ∧ ∃ q1 : Fin t, R.boxIntersects u p1 v q1)
                then 1 else 0) := by
            rw [h2out]; congr 1; apply propext
            simp only [acc0, decide_eq_true_eq]
            constructor
            · rintro (⟨p1, h1, h2⟩ | h)
              · exact ⟨p1, by omega, h2⟩
              · exact ⟨⟨p0, hp0_lt⟩, Nat.lt_succ_self p0, h⟩
            · rintro ⟨p1, h1, h2⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | heq
              · exact Or.inl ⟨p1, hlt, h2⟩
              · exact Or.inr ((Fin.ext heq : p1 = ⟨p0, hp0_lt⟩) ▸ h2)
          wram_simp [h2b, h2u, h2v, h2T, h2p, h2out', h2z, h2o, h2m]
        rcases hinc with ⟨nxt, hnxt, hnb, hnu, hnv, hnT, hnp, hnout, hnz, hno, hnm⟩
        rcases ih (p0 + 1) nxt (by omega) hnb hnu hnv hnT hnp hnout hnz hno hnm with
          ⟨y, hy, hyo, hyb, hyu, hyv, hym⟩
        have hiter := ExecWithin.loop_iter
          (by change cur.regs _ < cur.regs _; rw [hcp, hcT]; omega) (hz1.seq (hz2.seq hnxt)) hy
        have hbd : 1 + (t * (291000 * d + 40) + 2 + 1) +
            (m * (t * (291000 * d + 40) + 10) + 2) + 2 ≤
            (m + 1) * (t * (291000 * d + 40) + 10) + 2 := by
          have : (m + 1) * (t * (291000 * d + 40) + 10) =
              m * (t * (291000 * d + 40) + 10) + (t * (291000 * d + 40) + 10) := by ring
          omega
        exact ⟨y, hiter.mono hbd, hyo, hyb, hyu, hyv, hym⟩
    rcases houterLoop t 0 s0 (by omega) h0b h0u h0v h0T h0p (by simp [h0out]) h0z h0o h0m with
      ⟨y, hy, hyo, hyb, hyu, hyv, hym⟩
    have hadj_iff : R.toGraph.Adj u v ↔ ∃ p1 q1 : Fin t, R.boxIntersects u p1 v q1 := by
      rw [R.toGraph_adj]; simp [huv]
    have hbd : 6 + (t * (t * (291000 * d + 40) + 10) + 2) + 2 ≤
        t * t * (291000 * d + 40) + 20 * t + 30 := by
      have : t * (t * (291000 * d + 40) + 10) = t * t * (291000 * d + 40) + 10 * t := by ring
      omega
    refine ⟨y, ((hs0.seq hy).branch_neg (cond := .eq AdjReg.rUIn AdjReg.rVIn)
        (by change x.regs _ ≠ x.regs _; rw [hu, hv]; exact huv_val)).mono hbd,
      ?_, ?_, hyb, hyu, hyv, hym⟩
    · rw [hyo, hadj_iff]; split_ifs with h <;> simp [h]
    · rw [hyo]; split_ifs <;> simp

/-! ### `O(d * t * n)` / `O(d * t^2 * n)` Word-RAM `neighbor(u)` Scan Programs -/

namespace NbrReg
/-- Base address register of the `SuccinctGraphAt` structure. -/
@[expose] def base : Fin 132 := 0
/-- Input vertex register `u`. -/
@[expose] def rUIn : Fin 132 := 1
/-- Output buffer base address register. -/
@[expose] def rOutBuf : Fin 132 := 2
/-- Output count register for reported neighbors. -/
@[expose] def outCnt : Fin 132 := 3
/-- Register caching graph order `n`. -/
@[expose] def rN : Fin 132 := 4
/-- Loop register iterating over candidate vertex `v`. -/
@[expose] def rVIn : Fin 132 := 5
/-- Constant-zero register. -/
@[expose] def rZero : Fin 132 := 6
/-- Constant-one register. -/
@[expose] def rOne : Fin 132 := 7
/-- Scratch register `t1`. -/
@[expose] def t1 : Fin 132 := 8
/-- Register embedding of the `Fin 116` adjacency subroutine into `Fin 132`. -/
@[expose] def adjMap : Fin 116 → Fin 132 := fun k ↦ ⟨16 + k.val, by omega⟩
/-- `adjMap` is injective. -/
theorem adjMap_inj : Function.Injective adjMap := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [adjMap] at this; omega
/-- Embedded `AdjReg.base` register. -/
@[expose] def aBase : Fin 132 := adjMap AdjReg.base
/-- Embedded `AdjReg.rUIn` register. -/
@[expose] def aU : Fin 132 := adjMap AdjReg.rUIn
/-- Embedded `AdjReg.rVIn` register. -/
@[expose] def aV : Fin 132 := adjMap AdjReg.rVIn
/-- Embedded `AdjReg.out` register. -/
@[expose] def aOut : Fin 132 := adjMap AdjReg.out
end NbrReg

/-- Generic Word-RAM `neighbor(u)` scan parameterized by any `Fin 116` adjacency program. -/
def neighborScanWith (adjCode : Code .standard 116) : Code .standard 132 :=
  open NbrReg in
  let init : Code .standard 132 := ram[
    rN ← *base; rVIn ← #0; outCnt ← #0; rZero ← #0; rOne ← #1]
  let body : Code .standard 132 :=
    (ram[aBase ← base; aU ← rUIn; aV ← rVIn]).seq <|
    (adjCode.rename adjMap).seq <|
    (Code.branch (.lt rZero aOut)
      (ram[t1 ← rOutBuf + outCnt; *t1 ← rVIn; outCnt ← outCnt + rOne]) (noopCode outCnt)).seq <|
    (ram[rVIn ← rVIn + rOne])
  init.seq (.loop (.lt rVIn rN) body)

/-- `O(d * t * n)` Word-RAM `neighbor(u)` program for `IsAxis1Separated` representations. -/
def neighborScanCode : Code .standard 132 := neighborScanWith adjSweepCode

/-- `O(d * t^2 * n)` Word-RAM `neighbor(u)` program for general `IntTDRep` representations. -/
def neighborScanGeneralCode : Code .standard 132 := neighborScanWith adjGeneralCode

private theorem neighborScanWith_exec {n t d addr w f outBuf T : ℕ} {R : IntTDRep n t d}
    {adjCode : Code .standard 116} {x : Data 132} (u : Fin n)
    [Fintype (R.toGraph.neighborSet u)]
    (hfits : SuccinctGraphFits addr w f R)
    (hfitOut : Fits w (outBuf + n + 8))
    (hdisj : outBuf + n ≤ addr ∨ addr + succinctGraphWords w f R ≤ outBuf)
    (hadj : ∀ (v : Fin n) (s : Data 116),
      SuccinctGraphAt addr w f R s.mem →
      s.regs AdjReg.base = addr → s.regs AdjReg.rUIn = u.val → s.regs AdjReg.rVIn = v.val →
      ∃ y, ExecWithin w adjCode s y T ∧
        (y.regs AdjReg.out = 1 ↔ R.toGraph.Adj u v) ∧
        (y.regs AdjReg.out = 0 ∨ y.regs AdjReg.out = 1) ∧
        y.regs AdjReg.base = addr ∧ y.regs AdjReg.rUIn = u.val ∧ y.regs AdjReg.rVIn = v.val ∧
        y.mem = s.mem)
    (hlayout : SuccinctGraphAt addr w f R x.mem)
    (hbase : x.regs NbrReg.base = addr) (hu : x.regs NbrReg.rUIn = u.val)
    (houtBuf : x.regs NbrReg.rOutBuf = outBuf) :
    ∃ y, ExecWithin w (neighborScanWith adjCode) x y (n * (T + 20) + 16) ∧
      y.regs NbrReg.outCnt = R.toGraph.degree u ∧
      (∀ k₁ k₂, k₁ < k₂ → k₂ < y.regs NbrReg.outCnt →
        y.mem (outBuf + k₁) < y.mem (outBuf + k₂)) ∧
      (∀ v : Fin n, (∃ k < y.regs NbrReg.outCnt, y.mem (outBuf + k) = v.val) ↔
        R.toGraph.Adj u v) ∧
      (∀ a, a < outBuf ∨ outBuf + n ≤ a → y.mem a = x.mem a) := by
  classical
  have ⟨_, hfitTot, _, _, _, hfitN, _, _, _, _, _, _, _, _⟩ := hfits
  have ⟨hmN, _, _, _, _, _, _, _, _, _, _⟩ := hlayout
  have hmN0 : x.mem addr = n := by simpa using hmN
  have hf0 : Fits w 0 := Nat.two_pow_pos w
  have hf1 : Fits w 1 := lt_of_le_of_lt (by omega) hfitTot
  unfold neighborScanWith
  set body : Code .standard 132 := open NbrReg in
    (ram[aBase ← base; aU ← rUIn; aV ← rVIn]).seq <|
    (adjCode.rename adjMap).seq <|
    (Code.branch (.lt rZero aOut)
      (ram[t1 ← rOutBuf + outCnt; *t1 ← rVIn; outCnt ← outCnt + rOne]) (noopCode outCnt)).seq <|
    (ram[rVIn ← rVIn + rOne])
  have hinit : ∃ s0, ExecWithin w (open NbrReg in (ram[
      rN ← *base; rVIn ← #0; outCnt ← #0; rZero ← #0; rOne ← #1] : Code .standard 132)) x s0 5 ∧
      s0.regs NbrReg.base = addr ∧ s0.regs NbrReg.rUIn = u.val ∧ s0.regs NbrReg.rOutBuf = outBuf ∧
      s0.regs NbrReg.rN = n ∧ s0.regs NbrReg.rVIn = 0 ∧ s0.regs NbrReg.outCnt = 0 ∧
      s0.regs NbrReg.rZero = 0 ∧ s0.regs NbrReg.rOne = 1 ∧ s0.mem = x.mem := by
    refine WP.exists_execWithin ?_; wram_exec [hbase, hmN0, hf0, hf1]
    wram_simp [hbase, hu, houtBuf, hmN0]
  rcases hinit with ⟨s0, hs0, h0b, h0u, h0ob, h0N, h0v, h0c, h0z, h0o, h0m⟩
  have hloop : ∀ (m v0 cnt0 : ℕ) (cur : Data 132), m + v0 = n → cnt0 ≤ v0 →
      cur.regs NbrReg.base = addr → cur.regs NbrReg.rUIn = u.val →
      cur.regs NbrReg.rOutBuf = outBuf → cur.regs NbrReg.rN = n →
      cur.regs NbrReg.rVIn = v0 → cur.regs NbrReg.outCnt = cnt0 →
      cur.regs NbrReg.rZero = 0 → cur.regs NbrReg.rOne = 1 →
      (∀ a, a < outBuf ∨ outBuf + n ≤ a → cur.mem a = x.mem a) →
      (∀ k < cnt0, cur.mem (outBuf + k) < v0) →
      (∀ k₁ k₂, k₁ < k₂ → k₂ < cnt0 → cur.mem (outBuf + k₁) < cur.mem (outBuf + k₂)) →
      (∀ v : Fin n, v.val < v0 →
        ((∃ k < cnt0, cur.mem (outBuf + k) = v.val) ↔ R.toGraph.Adj u v)) →
      ∃ y, ExecWithin w (.loop (.lt NbrReg.rVIn NbrReg.rN) body) cur y (m * (T + 20) + 2) ∧
        (∀ a, a < outBuf ∨ outBuf + n ≤ a → y.mem a = x.mem a) ∧
        (∀ k₁ k₂, k₁ < k₂ → k₂ < y.regs NbrReg.outCnt →
          y.mem (outBuf + k₁) < y.mem (outBuf + k₂)) ∧
        (∀ v : Fin n, (∃ k < y.regs NbrReg.outCnt, y.mem (outBuf + k) = v.val) ↔
          R.toGraph.Adj u v) ∧
        (∀ k < y.regs NbrReg.outCnt, y.mem (outBuf + k) < n) := by
    intro m
    induction m with
    | zero =>
      intro v0 cnt0 cur hmv _ _ _ _ hcN hcv hcc _ _ hmemOut hltV hmono hcov
      have hexit := ExecWithin.loop_exit (w := w) (cond := .lt NbrReg.rVIn NbrReg.rN)
        (body := body) (by change ¬ cur.regs _ < cur.regs _; rw [hcv, hcN]; omega)
      refine ⟨cur, hexit.mono (by omega), hmemOut, ?_, ?_, ?_⟩
      · rw [hcc]; exact hmono
      · intro v; rw [hcc]; exact hcov v (by have := v.isLt; omega)
      · rw [hcc]; intro k hk; have := hltV k hk; omega
    | succ m ih =>
      intro v0 cnt0 cur hmv hcv_le hcb hcu hcob hcN hcv hcc hcz hco hmemOut hltV hmono hcov
      have hv0_lt : v0 < n := by omega
      have hfV1 : Fits w (v0 + 1) := lt_of_le_of_lt (by omega) hfitN
      have hfOC : Fits w (outBuf + cnt0) := lt_of_le_of_lt (by omega) hfitOut
      have hfC1 : Fits w (cnt0 + 1) := lt_of_le_of_lt (by omega) hfitN
      have hcurLayout : SuccinctGraphAt addr w f R cur.mem :=
        succinctGraphAt_of_eq_on hlayout fun a ha1 ha2 ↦
          hmemOut a (by rcases hdisj with h | h <;> omega)
      have hp1 : ∃ z1, ExecWithin w (open NbrReg in (ram[
          aBase ← base; aU ← rUIn; aV ← rVIn] : Code .standard 132)) cur z1 3 ∧
          z1.regs NbrReg.base = addr ∧ z1.regs NbrReg.rUIn = u.val ∧
          z1.regs NbrReg.rOutBuf = outBuf ∧ z1.regs NbrReg.rN = n ∧
          z1.regs NbrReg.rVIn = v0 ∧ z1.regs NbrReg.outCnt = cnt0 ∧
          z1.regs NbrReg.rZero = 0 ∧ z1.regs NbrReg.rOne = 1 ∧
          z1.regs NbrReg.aBase = addr ∧ z1.regs NbrReg.aU = u.val ∧
          z1.regs NbrReg.aV = v0 ∧ z1.mem = cur.mem := by
        refine WP.exists_execWithin ?_; wram_exec [hcb, hcu, hcv]
        wram_simp [hcb, hcu, hcob, hcN, hcv, hcc, hcz, hco]
      rcases hp1 with ⟨z1, hz1, h1b, h1u, h1ob, h1N, h1v, h1c, h1z, h1o, h1ab, h1au, h1av, h1m⟩
      rcases hadj ⟨v0, hv0_lt⟩ (z1.comap NbrReg.adjMap) (h1m ▸ hcurLayout) h1ab h1au h1av with
        ⟨w1, hw1, hw1o, hw1b, _, _, _, hw1m⟩
      set z2 := w1.extend NbrReg.adjMap z1
      have hz2 : ExecWithin w (adjCode.rename NbrReg.adjMap) z1 z2 T :=
        hw1.rename NbrReg.adjMap_inj
      have hk : ∀ r : Fin 132, r.val < 16 → z2.regs r = z1.regs r :=
        extend_lt (fun _ ↦ by dsimp [NbrReg.adjMap]; omega) w1 z1
      have h2o : z2.regs NbrReg.aOut = (if R.toGraph.Adj u ⟨v0, hv0_lt⟩ then 1 else 0) := by
        change Function.extend NbrReg.adjMap w1.regs z1.regs (NbrReg.adjMap AdjReg.out) = _
        rw [NbrReg.adjMap_inj.extend_apply]
        by_cases ha : R.toGraph.Adj u ⟨v0, hv0_lt⟩
        · simp [ha, hw1o.mpr ha]
        · rcases hw1b with h0 | h1
          · simp [ha, h0]
          · exact (ha (hw1o.mp h1)).elim
      have h2m : z2.mem = cur.mem := hw1m.trans h1m
      by_cases hAdj : R.toGraph.Adj u ⟨v0, hv0_lt⟩
      · have hstore : ∃ z3, ExecWithin w (open NbrReg in (ram[
            t1 ← rOutBuf + outCnt; *t1 ← rVIn; outCnt ← outCnt + rOne] : Code .standard 132))
            z2 z3 3 ∧ z3.regs NbrReg.base = addr ∧ z3.regs NbrReg.rUIn = u.val ∧
            z3.regs NbrReg.rOutBuf = outBuf ∧ z3.regs NbrReg.rN = n ∧
            z3.regs NbrReg.rVIn = v0 ∧ z3.regs NbrReg.outCnt = cnt0 + 1 ∧
            z3.regs NbrReg.rZero = 0 ∧ z3.regs NbrReg.rOne = 1 ∧
            z3.mem = Function.update cur.mem (outBuf + cnt0) v0 := by
          refine WP.exists_execWithin ?_
          wram_exec [(hk _ (by decide)).trans h1ob, (hk _ (by decide)).trans h1c,
            (hk _ (by decide)).trans h1v, (hk _ (by decide)).trans h1o, hfOC, hfC1]
          wram_simp [(hk _ (by decide)).trans h1b, (hk _ (by decide)).trans h1u,
            (hk _ (by decide)).trans h1ob, (hk _ (by decide)).trans h1N,
            (hk _ (by decide)).trans h1v, (hk _ (by decide)).trans h1c,
            (hk _ (by decide)).trans h1z, (hk _ (by decide)).trans h1o, h2m]
        rcases hstore with ⟨z3, hz3, h3b, h3u, h3ob, h3N, h3v, h3c, h3z, h3o, h3m⟩
        have hinc : ∃ nxt,
            ExecWithin w (open NbrReg in (ram[rVIn ← rVIn + rOne] : Code .standard 132))
            z3 nxt 1 ∧ nxt.regs NbrReg.base = addr ∧ nxt.regs NbrReg.rUIn = u.val ∧
            nxt.regs NbrReg.rOutBuf = outBuf ∧ nxt.regs NbrReg.rN = n ∧
            nxt.regs NbrReg.rVIn = v0 + 1 ∧ nxt.regs NbrReg.outCnt = cnt0 + 1 ∧
            nxt.regs NbrReg.rZero = 0 ∧ nxt.regs NbrReg.rOne = 1 ∧
            nxt.mem = Function.update cur.mem (outBuf + cnt0) v0 := by
          refine WP.exists_execWithin ?_; wram_exec [h3v, h3o, hfV1]
          wram_simp [h3b, h3u, h3ob, h3N, h3v, h3c, h3z, h3o, h3m]
        rcases hinc with ⟨nxt, hnxt, hnb, hnu, hnob, hnN, hnv, hnc, hnz, hno, hnm⟩
        have hbr : ExecWithin w (open NbrReg in
            (Code.branch (.lt rZero aOut)
              (ram[t1 ← rOutBuf + outCnt; *t1 ← rVIn; outCnt ← outCnt + rOne])
              (noopCode outCnt) : Code .standard 132)) z2 z3 4 :=
          hz3.branch_pos (cond := .lt NbrReg.rZero NbrReg.aOut)
            (by change z2.regs _ < z2.regs _
                rw [(hk _ (by decide)).trans h1z, h2o]; simp [hAdj])
        have hmemOut' : ∀ a, a < outBuf ∨ outBuf + n ≤ a → nxt.mem a = x.mem a := by
          intro a ha; rw [hnm, Function.update_of_ne (by omega)]; exact hmemOut a ha
        have hltV' : ∀ k < cnt0 + 1, nxt.mem (outBuf + k) < v0 + 1 := by
          intro k hk; rw [hnm]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · rw [Function.update_of_ne (by omega)]; have := hltV k hlt; omega
          · rw [Function.update_self]; omega
        have hmono' : ∀ k₁ k₂, k₁ < k₂ → k₂ < cnt0 + 1 →
            nxt.mem (outBuf + k₁) < nxt.mem (outBuf + k₂) := by
          intro k₁ k₂ h12 h2; rw [hnm]
          rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | rfl
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hmono k₁ k₂ h12 hlt
          · rw [Function.update_of_ne (by omega), Function.update_self]; exact hltV k₁ h12
        have hcov' : ∀ v : Fin n, v.val < v0 + 1 →
            ((∃ k < cnt0 + 1, nxt.mem (outBuf + k) = v.val) ↔ R.toGraph.Adj u v) := by
          intro v hv; rw [hnm]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | heq
          · rw [← hcov v hlt]; constructor
            · rintro ⟨k, hk, hkv⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
              · rw [Function.update_of_ne (by omega)] at hkv; exact ⟨k, hk', hkv⟩
              · rw [Function.update_self] at hkv; omega
            · rintro ⟨k, hk, hkv⟩
              exact ⟨k, by omega, by rw [Function.update_of_ne (by omega)]; exact hkv⟩
          · have hv_eq : v = ⟨v0, hv0_lt⟩ := Fin.ext heq
            rw [hv_eq]; simp only [hAdj, iff_true]
            exact ⟨cnt0, by omega, by rw [Function.update_self]⟩
        rcases ih (v0 + 1) (cnt0 + 1) nxt (by omega) (by omega) hnb hnu hnob hnN hnv hnc hnz hno
            hmemOut' hltV' hmono' hcov' with ⟨y, hy, hym1, hym2, hym3, hym4⟩
        have hiter := ExecWithin.loop_iter
          (by change cur.regs _ < cur.regs _; rw [hcv, hcN]; omega)
          (hz1.seq (hz2.seq (hbr.seq hnxt))) hy
        have hbd : 3 + (T + (4 + 1)) + (m * (T + 20) + 2) + 2 ≤ (m + 1) * (T + 20) + 2 := by
          have : (m + 1) * (T + 20) = m * (T + 20) + (T + 20) := by ring
          omega
        exact ⟨y, hiter.mono hbd, hym1, hym2, hym3, hym4⟩
      · have hinc : ∃ nxt,
            ExecWithin w (open NbrReg in (ram[rVIn ← rVIn + rOne] : Code .standard 132))
            z2 nxt 1 ∧ nxt.regs NbrReg.base = addr ∧ nxt.regs NbrReg.rUIn = u.val ∧
            nxt.regs NbrReg.rOutBuf = outBuf ∧ nxt.regs NbrReg.rN = n ∧
            nxt.regs NbrReg.rVIn = v0 + 1 ∧ nxt.regs NbrReg.outCnt = cnt0 ∧
            nxt.regs NbrReg.rZero = 0 ∧ nxt.regs NbrReg.rOne = 1 ∧ nxt.mem = cur.mem := by
          refine WP.exists_execWithin ?_
          wram_exec [(hk _ (by decide)).trans h1v, (hk _ (by decide)).trans h1o, hfV1]
          wram_simp [(hk _ (by decide)).trans h1b, (hk _ (by decide)).trans h1u,
            (hk _ (by decide)).trans h1ob, (hk _ (by decide)).trans h1N,
            (hk _ (by decide)).trans h1v, (hk _ (by decide)).trans h1c,
            (hk _ (by decide)).trans h1z, (hk _ (by decide)).trans h1o, h2m]
        rcases hinc with ⟨nxt, hnxt, hnb, hnu, hnob, hnN, hnv, hnc, hnz, hno, hnm⟩
        have hbr : ExecWithin w (open NbrReg in
            (Code.branch (.lt rZero aOut)
              (ram[t1 ← rOutBuf + outCnt; *t1 ← rVIn; outCnt ← outCnt + rOne])
              (noopCode outCnt) : Code .standard 132)) z2 z2 3 :=
          execWithin_noop.branch_neg (cond := .lt NbrReg.rZero NbrReg.aOut)
            (by change ¬ z2.regs _ < z2.regs _
                rw [(hk _ (by decide)).trans h1z, h2o]; simp [hAdj])
        have hcov' : ∀ v : Fin n, v.val < v0 + 1 →
            ((∃ k < cnt0, nxt.mem (outBuf + k) = v.val) ↔ R.toGraph.Adj u v) := by
          intro v hv; rw [hnm]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | heq
          · exact hcov v hlt
          · have hv_eq : v = ⟨v0, hv0_lt⟩ := Fin.ext heq
            rw [hv_eq]; simp only [hAdj, iff_false, not_exists, not_and]
            intro k hk hkv; have := hltV k hk; omega
        rcases ih (v0 + 1) cnt0 nxt (by omega) (by omega) hnb hnu hnob hnN hnv hnc hnz hno
            (by rw [hnm]; exact hmemOut)
            (fun k hk ↦ by rw [hnm]; have := hltV k hk; omega)
            (by rw [hnm]; exact hmono) hcov' with ⟨y, hy, hym1, hym2, hym3, hym4⟩
        have hiter := ExecWithin.loop_iter
          (by change cur.regs _ < cur.regs _; rw [hcv, hcN]; omega)
          (hz1.seq (hz2.seq (hbr.seq hnxt))) hy
        have hbd : 3 + (T + (3 + 1)) + (m * (T + 20) + 2) + 2 ≤ (m + 1) * (T + 20) + 2 := by
          have : (m + 1) * (T + 20) = m * (T + 20) + (T + 20) := by ring
          omega
        exact ⟨y, hiter.mono hbd, hym1, hym2, hym3, hym4⟩
  rcases hloop n 0 0 s0 (by omega) le_rfl h0b h0u h0ob h0N h0v h0c h0z h0o
      (fun a _ ↦ by rw [h0m]) (fun _ hk ↦ by omega) (fun _ _ _ h ↦ by omega)
      (fun _ hv ↦ by omega) with ⟨y, hy, hymOut, hymMono, hymCov, hymLt⟩
  -- Deduce `y.regs NbrReg.outCnt = R.toGraph.degree u` via `Fin outCnt → neighborFinset u`.
  have hdeg : y.regs NbrReg.outCnt = R.toGraph.degree u := by
    set c := y.regs NbrReg.outCnt
    let fOut : Fin c → Fin n := fun k ↦ ⟨y.mem (outBuf + k.val), hymLt k.val k.isLt⟩
    have hinj : Function.Injective fOut := by
      intro k₁ k₂ heq
      have hval : y.mem (outBuf + k₁.val) = y.mem (outBuf + k₂.val) := congrArg Fin.val heq
      rcases lt_trichotomy k₁.val k₂.val with hlt | hEq | hgt
      · have := hymMono k₁.val k₂.val hlt k₂.isLt; omega
      · exact Fin.ext hEq
      · have := hymMono k₂.val k₁.val hgt k₁.isLt; omega
    have himg : Finset.univ.image fOut = R.toGraph.neighborFinset u := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      rw [← hymCov v]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨k.val, k.isLt, rfl⟩
      · rintro ⟨k, hk, hkv⟩; exact ⟨⟨k, hk⟩, Fin.ext hkv⟩
    have hcard := Finset.card_image_of_injective Finset.univ hinj
    rw [Finset.card_fin, himg, SimpleGraph.card_neighborFinset_eq_degree] at hcard
    exact hcard.symm
  exact ⟨y, (hs0.seq hy).mono (by omega), hdeg, hymMono, hymCov, hymOut⟩

/-- **Theorem 3 (`thm:tdintervalub`) `neighbor(u)` via scan (`O(d * t * n)` time)**:
for every `R.IsAxis1Separated hd`, `neighborScanCode` writes all neighbors of `u` into `[outBuf,
outBuf + deg u)` in strictly increasing order within `O(d * t * n)` Word-RAM instructions. -/
theorem neighborScanCode_exec {n t d addr w f outBuf : ℕ} {R : IntTDRep n t d} {x : Data 132}
    (hd : 0 < d) (hsep : R.IsAxis1Separated hd) (u : Fin n) [Fintype (R.toGraph.neighborSet u)]
    (hfits : SuccinctGraphFits addr w f R) (hfitOut : Fits w (outBuf + n + 8))
    (hdisj : outBuf + n ≤ addr ∨ addr + succinctGraphWords w f R ≤ outBuf)
    (hlayout : SuccinctGraphAt addr w f R x.mem)
    (hbase : x.regs NbrReg.base = addr) (hu : x.regs NbrReg.rUIn = u.val)
    (houtBuf : x.regs NbrReg.rOutBuf = outBuf) :
    ∃ y, ExecWithin w neighborScanCode x y
        (n * ((2 * t + 2) * (291000 * d + 291000) + 70) + 16) ∧
      y.regs NbrReg.outCnt = R.toGraph.degree u ∧
      (∀ k₁ k₂, k₁ < k₂ → k₂ < y.regs NbrReg.outCnt →
        y.mem (outBuf + k₁) < y.mem (outBuf + k₂)) ∧
      (∀ v : Fin n, (∃ k < y.regs NbrReg.outCnt, y.mem (outBuf + k) = v.val) ↔
        R.toGraph.Adj u v) ∧
      (∀ a, a < outBuf ∨ outBuf + n ≤ a → y.mem a = x.mem a) :=
  neighborScanWith_exec u hfits hfitOut hdisj
    (fun v _ hl hb hu' hv' ↦ adjSweepCode_exec hd hsep u v hfits hl hb hu' hv')
    hlayout hbase hu houtBuf

/-- **General `neighbor(u)` via scan (`O(d * t^2 * n)` time, no `IsAxis1Separated`)**:
for every `R : IntTDRep n t d`, `neighborScanGeneralCode` writes all neighbors of `u` in strictly
increasing order within `O(d * t^2 * n)` Word-RAM instructions. -/
theorem neighborScanGeneralCode_exec {n t d addr w f outBuf : ℕ} {R : IntTDRep n t d}
    {x : Data 132} (u : Fin n) [Fintype (R.toGraph.neighborSet u)]
    (hfits : SuccinctGraphFits addr w f R) (hfitOut : Fits w (outBuf + n + 8))
    (hdisj : outBuf + n ≤ addr ∨ addr + succinctGraphWords w f R ≤ outBuf)
    (hlayout : SuccinctGraphAt addr w f R x.mem)
    (hbase : x.regs NbrReg.base = addr) (hu : x.regs NbrReg.rUIn = u.val)
    (houtBuf : x.regs NbrReg.rOutBuf = outBuf) :
    ∃ y, ExecWithin w neighborScanGeneralCode x y
        (n * (t * t * (291000 * d + 40) + 20 * t + 50) + 16) ∧
      y.regs NbrReg.outCnt = R.toGraph.degree u ∧
      (∀ k₁ k₂, k₁ < k₂ → k₂ < y.regs NbrReg.outCnt →
        y.mem (outBuf + k₁) < y.mem (outBuf + k₂)) ∧
      (∀ v : Fin n, (∃ k < y.regs NbrReg.outCnt, y.mem (outBuf + k) = v.val) ↔
        R.toGraph.Adj u v) ∧
      (∀ a, a < outBuf ∨ outBuf + n ≤ a → y.mem a = x.mem a) :=
  neighborScanWith_exec u hfits hfitOut hdisj
    (fun v _ hl hb hu' hv' ↦ adjGeneralCode_exec u v hfits hl hb hu' hv')
    hlayout hbase hu houtBuf

/-! ### 1D (`d = 1`) Output-Sensitive `neighbor(u)` Reporting (`main.tex:403-418`) -/

/-- Exact `d = 1` output-sensitive `neighbor(u)` algorithm of Section 4.2 (`main.tex:403-418`):
for each `(p, q) ∈ Fin t × Fin t`, computes `c = strRank S_0 (2 * q) r^u_p` and `s = l^u_p`,
runs `intervalReport (tdRMQArr R q) c s`, maps each reported left-endpoint rank `k` back to vertex
`v = (tdLeftPerm R q 0).symm k`, filters `v ≠ u`, and deduplicates. -/
noncomputable def neighbor1DReport {n t : ℕ} (R : IntTDRep n t 1) (u : Fin n) : List (Fin n) :=
  ((List.finRange t).flatMap fun p ↦
    (List.finRange t).flatMap fun q ↦
      let c := strRank (tdString R 0) (2 * q.val) (R.right u p 0).val
      let s := (R.left u p 0).val
      ((intervalReport (tdRMQArr R q) c s).1.pmap
        (fun k (hk : k < n) ↦ (tdLeftPerm R q 0).symm ⟨k, hk⟩)
        (fun k hk ↦ by
          classical
          have h := ((tdRMQ_intervalReport_spec R u p q).2.1 k).mp hk
          exact h.1)).filter (· != u)).dedup

/-- Exactness of `neighbor1DReport`: `v ∈ neighbor1DReport R u ↔ R.toGraph.Adj u v`, with no
duplicate vertices. -/
theorem neighbor1DReport_spec {n t : ℕ} (R : IntTDRep n t 1) (u : Fin n) :
    (neighbor1DReport R u).Nodup ∧
    ∀ v : Fin n, v ∈ neighbor1DReport R u ↔ R.toGraph.Adj u v := by
  classical
  refine ⟨List.nodup_dedup _, fun v ↦ ?_⟩
  simp only [neighbor1DReport, List.mem_dedup, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_filter, bne_iff_ne, List.mem_pmap]
  rw [R.toGraph_adj]
  constructor
  · rintro ⟨p, q, ⟨k, hk_mem, rfl⟩, hv_ne⟩
    obtain ⟨hk_lt, hax⟩ := ((tdRMQ_intervalReport_spec R u p q).2.1 k).mp hk_mem
    refine ⟨Ne.symm hv_ne, p, q, R.boxIntersects_iff.mpr fun j ↦ ?_⟩
    have hj : j = 0 := Subsingleton.elim j 0
    rw [hj]; exact hax
  · rintro ⟨huv, p, q, hbox⟩
    have hax : R.axisIntersects u p v q 0 := (R.boxIntersects_iff.mp hbox) 0
    set k := (tdLeftPerm R q 0 v).val
    have hk_lt : k < n := (tdLeftPerm R q 0 v).isLt
    have hsymm : (tdLeftPerm R q 0).symm ⟨k, hk_lt⟩ = v := by
      have : (⟨k, hk_lt⟩ : Fin n) = tdLeftPerm R q 0 v := Fin.eta _ _
      rw [this, Equiv.symm_apply_apply]
    have hk_mem : k ∈ (intervalReport (tdRMQArr R q)
        (strRank (tdString R 0) (2 * q.val) (R.right u p 0).val) (R.left u p 0).val).1 :=
      ((tdRMQ_intervalReport_spec R u p q).2.1 k).mpr ⟨hk_lt, hsymm ▸ hax⟩
    exact ⟨p, q, ⟨k, hk_mem, hsymm⟩, Ne.symm huv⟩

/-- **Theorem 3 (`thm:tdintervalub`) `d = 1` output-sensitive `neighbor(u)` Word-RAM bounds**:
on `SuccinctGraphAt addr w f R mem` (`1 ≤ f`), every elementary operation of `neighbor1DReport R u`
executes directly on the packed Word-RAM layout with:
1. Each `[l^u_p, r^u_p]` is decoded in `≤ 145,000` (`O(1)`) instructions (`decodeIntervalCode`);
2. Each `c_{p,q} = rank_{2q}(r^u_p, S_0)` computed in `O(log log (2 * t))` Word-RAM instructions
   (`rsRankCode`);
3. Each `(p, q)` interval report performs at most `2 * deg(u) + 3` RMQ calls (`RMQAt`, `≤ 6`
   candidates each) and reports at most `deg(u) + 1` ranks;
4. Each non-identity rank `k` (`q ≠ 0`) is inverted to `v = π_{(q,0)}^{-1}(k)` in `≤ 260 + 140 * f`
   (`O(f)`) Word-RAM instructions (`permInvCode`), while `q = 0` is the identity (`O(1)`).
Summing over all `t^2` pairs `(p, q)` yields total Word-RAM work
`O(t^2 * (f + log log (2 * t)) * (deg(u) + 1))`. -/
theorem neighbor1D_exec_bounds {n t addr w f : ℕ} {R : IntTDRep n t 1} {mem : ℕ → ℕ}
    (hf1 : 1 ≤ f) (u : Fin n) [Fintype (R.toGraph.neighborSet u)]
    (hfits : SuccinctGraphFits addr w f R) (hlayout : SuccinctGraphAt addr w f R mem) :
    -- (1) Exact duplicate-free neighbor set
    ((neighbor1DReport R u).Nodup ∧ ∀ v : Fin n, v ∈ neighbor1DReport R u ↔ R.toGraph.Adj u v) ∧
    -- (2) Total RMQ evaluations across all `t^2` pairs `(p, q)` is `≤ t^2 * (2 * deg u + 3)`
    ((∑ p : Fin t, ∑ q : Fin t,
        (intervalReport (tdRMQArr R q)
          (strRank (tdString R 0) (2 * q.val) (R.right u p 0).val) (R.left u p 0).val).2) ≤
      t * t * (2 * R.toGraph.degree u + 3)) ∧
    -- (3) Every `(p, q)` `rank` query runs in `O(log log (2 * t))` Word-RAM instructions
    (∀ (p q : Fin t) (x : Data 58), x.mem = mem →
      x.regs RSReg.base = sgSAddr addr w R 0 →
      x.regs RSReg.arg1 = 2 * q.val →
      x.regs RSReg.arg2 = (R.right u p 0).val →
      ∃ y, ExecWithin w rsRankCode x y
          (42000 + 180 * (Nat.log 2 (r3XFastBits (2 * t)) + 2) +
            45 * (Nat.log 2 (r3SampleStep (2 * t)) + 2)) ∧
        y.regs RSReg.out = strRank (tdString R 0) (2 * q.val) (R.right u p 0).val ∧
        y.mem = mem) ∧
    -- (4) Every reported rank `k` at `q ≠ 0` is inverted in `≤ 260 + 140 * f` Word-RAM instructions
    (∀ (q : Fin t), q.val ≠ 0 → ∀ (k : Fin n) (x : Data 32), x.mem = mem →
      x.regs PermInvReg.base = sgPiAddr addr w f R q.val →
      x.regs PermInvReg.target = k.val →
      ∃ y, ExecWithin w permInvCode x y (260 + 140 * f) ∧
        y.regs PermInvReg.out = ((tdLeftPerm R q 0).symm k).val ∧
        y.mem = mem) := by
  obtain ⟨hw5, _, _, _, _, _, _, hbwN, hrb, hws, hwb, hRSFit, hPiFit, _⟩ := hfits
  obtain ⟨_, _, _, _, _, _, _, hS, hPi, _, _⟩ := hlayout
  refine ⟨neighbor1DReport_spec R u, ?_, ?_, ?_⟩
  · calc (∑ p : Fin t, ∑ q : Fin t,
          (intervalReport (tdRMQArr R q)
            (strRank (tdString R 0) (2 * q.val) (R.right u p 0).val) (R.left u p 0).val).2)
        ≤ ∑ _p : Fin t, ∑ _q : Fin t, (2 * R.toGraph.degree u + 3) :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦
            (tdRMQ_intervalReport_spec R u p q).2.2
      _ = t * t * (2 * R.toGraph.degree u + 3) := by
          simp [Finset.sum_const, smul_eq_mul, mul_assoc]
  · intro p q x hm hb ha1 ha2
    rcases rsRankCode_exec (hRSFit 0) (by have := q.isLt; omega)
        (by rw [tdString_length]; exact le_of_lt (R.right u p 0).isLt)
        (hm ▸ (hS 0).2) hb ha1 ha2 with ⟨y, hy, hyo, _, _, _, hym⟩
    exact ⟨y, hy, hyo, hym.trans hm⟩
  · intro q hq0 k x hm hb htgt
    have hidx : (0 : Fin 1).val * t + q.val = q.val := by simp
    have hpiAt : PermAt (sgPiAddr addr w f R q.val) w (tdLeftPerm R q 0) f mem := by
      have h := (hPi 0 q).2 (by simpa [hidx] using hq0)
      simpa [hidx] using h
    have hpiFit : Fits w (sgPiAddr addr w f R q.val + permRankOffset w (tdLeftPerm R q 0) f +
        (buildBinRankData (permShortcutBits (tdLeftPerm R q 0) f)).bits.length +
        (buildPermData (tdLeftPerm R q 0) f).arrBits.length + 32) := by
      have h := hPiFit 0 q (by simpa [hidx] using hq0)
      simpa [hidx] using h
    rcases permInvCode_exec hf1 hw5 hpiFit hbwN hrb hws hwb k.isLt (hm ▸ hpiAt) hb htgt with
      ⟨y, hy, hyo, _, _, hym⟩
    exact ⟨y, hy, hyo, hym.trans hm⟩

/-! ### Counterexample to Literal Step 3 Left-Endpoint Advance (`main.tex:384`) -/

/-- Concrete `d = 2, t = 2, n = 2` axis-1-separated `IntTDRep`:
* Vertex `0`: box `0` = `[0, 5] × [0, 2]`, box `1` = `[6, 7] × [4, 5]`.
* Vertex `1`: box `0` = `[1, 2] × [6, 7]`, box `1` = `[3, 4] × [1, 3]`.
Box `(0, 0)` and box `(1, 1)` intersect (`[3, 4] × [1, 2]`), so `Adj 0 1` holds. -/
def leftAdvanceCounterexampleRep : IntTDRep 2 2 2 where
  left v p j :=
    match v.val, p.val, j.val with
    | 0, 0, 0 => ⟨0, by omega⟩
    | 0, 1, 0 => ⟨6, by omega⟩
    | 1, 0, 0 => ⟨1, by omega⟩
    | 1, 1, 0 => ⟨3, by omega⟩
    | 0, 0, 1 => ⟨0, by omega⟩
    | 0, 1, 1 => ⟨4, by omega⟩
    | 1, 0, 1 => ⟨6, by omega⟩
    | _, _, _ => ⟨1, by omega⟩
  right v p j :=
    match v.val, p.val, j.val with
    | 0, 0, 0 => ⟨5, by omega⟩
    | 0, 1, 0 => ⟨7, by omega⟩
    | 1, 0, 0 => ⟨2, by omega⟩
    | 1, 1, 0 => ⟨4, by omega⟩
    | 0, 0, 1 => ⟨2, by omega⟩
    | 0, 1, 1 => ⟨5, by omega⟩
    | 1, 0, 1 => ⟨7, by omega⟩
    | _, _, _ => ⟨3, by omega⟩
  lt_right := by decide
  endpoints_distinct := by
    intro j a₁ a₂
    fin_cases j <;> revert a₁ a₂ <;> decide
  pairwise_disjoint := by decide
  first_left_strictMono := by
    intro _ _ u v huv
    fin_cases u <;> fin_cases v <;> simp_all

/-- Faithful simulation of `main.tex:384` Step 3 left-endpoint advance (`l^u_{p,1} < l^v_{q,1}`,
otherwise `q+1`) over `2 * t` steps. -/
def paperAdjLeftAdvance {n t d : ℕ} (hd : 0 < d) (R : IntTDRep n t d) (u v : Fin n) : Bool :=
  let rec go (fuel p q : ℕ) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      if hp : p < t then
        if hq : q < t then
          let p' : Fin t := ⟨p, hp⟩
          let q' : Fin t := ⟨q, hq⟩
          if (List.finRange d).all (fun j ↦
              decide ((R.left u p' j).val ≤ (R.right v q' j).val ∧
                (R.left v q' j).val ≤ (R.right u p' j).val)) then
            true
          else if (R.left u p' ⟨0, hd⟩).val < (R.left v q' ⟨0, hd⟩).val then
            go fuel (p + 1) q
          else
            go fuel p (q + 1)
        else false
      else false
  if u = v then false else go (2 * t) 0 0

/-- **Disproof of literal `main.tex:384` Step 3 left-endpoint advance**:
On the axis-1-separated representation `leftAdvanceCounterexampleRep`, vertices `0` and `1` are
adjacent (box `(0, 0) = [0, 5] × [0, 2]` intersects box `(1, 1) = [3, 4] × [1, 3]`), yet the
left-endpoint advance rule `l^u_{p,1} < l^v_{q,1} → p := p + 1` skips `(0, 0) → (1, 0) → (1, 1)`
and returns `false` (whereas right-endpoint advance `adjSweepCode` returns `1`). -/
theorem adj_step3_left_advance_counterexample :
    leftAdvanceCounterexampleRep.IsAxis1Separated (by omega) ∧
    leftAdvanceCounterexampleRep.toGraph.Adj 0 1 ∧
    paperAdjLeftAdvance (by omega) leftAdvanceCounterexampleRep 0 1 = false := by
  refine ⟨?_, ?_, ?_⟩
  · rw [IntTDRep.isAxis1Separated_iff]
    decide
  · rw [IntTDRep.toGraph_adj]
    refine ⟨by decide, 0, 1, leftAdvanceCounterexampleRep.boxIntersects_iff.mpr fun j ↦ ?_⟩
    rw [IntTDRep.axisIntersects_iff]
    fin_cases j <;> decide
  · decide

end Papers.arxiv_2311_02427
