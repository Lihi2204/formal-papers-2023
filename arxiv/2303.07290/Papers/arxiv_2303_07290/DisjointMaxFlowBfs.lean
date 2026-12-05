module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Andrés López Martínez, Frits
   Spieksma, "Finding Diverse Minimum s-t Cuts", arXiv:2303.07290,
   https://arxiv.org/abs/2303.07290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07290.DisjointSweepProg
public import Papers.arxiv_2303_07290.DisjointMaxFlowDef
import Mathlib.Tactic.Linarith

/-!
# CSR Unit-Capacity Max-Flow BFS Round Invariants and Complexity

Proves exact residual-graph BFS reachability, parent-tree acyclicity (`kp < k`), queue-size bound
`qT - 1 ≤ 2 * m`, and `≤ 5 + 30 * m` memory-operation cost for one timestamped BFS round of
`unitMaxFlowCore` (defined in `DisjointMaxFlowDef.lean`), supporting `DisjointMaxFlowProg.lean`.

## Main definitions

* `Papers.arxiv_2303_07290.MFCtxMatch`: agreement between `MFCtx` and `(G, s, t)`.
* `Papers.arxiv_2303_07290.MFBfsCore`, `MFBfsInv`: timestamped BFS tree invariants.

## Main results

* `Papers.arxiv_2303_07290.mfBfsLoop_spec`: exact BFS termination, parent-tree invariants,
  `qT - 1 ≤ 2 * m`, `memoryCost ≤ 5 + 30 * m`, and unreachability certificate when `vis[t] ≠ round`.
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Part 1: Context Matching, Degree Bounds, and BFS Tree Core Invariant -/

/-- Agreement between `MFCtx` fields and a digraph `(G, s, t)` on `Fin n`. -/
structure MFCtxMatch {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : MFCtx) : Prop where
  hn : c.n = n
  hm : c.m = (arcSet G).card
  hs : c.s = s.1
  ht : c.t = t.1
  hsat : 7 + 2 * n + 3 * (arcSet G).card ≤ c.satBase

/-- Total CSR forward + reverse degree of vertex `u` in memory `mem`. -/
def mfDeg (n : ℕ) (mem : ℕ → ℕ) (u : ℕ) : ℕ :=
  (mem (csrFwdOffBase + (u + 1)) - mem (csrFwdOffBase + u)) +
  (mem (csrRevOffBase n + (u + 1)) - mem (csrRevOffBase n + u))

private theorem mfDeg_pos_of_arcDst {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem : ℕ → ℕ} (hcsr : CSRValid G s t mem) {e : ℕ}
    (hem : e < (arcSet G).card) :
    1 ≤ mfDeg n mem (mem (csrArcDstBase n (arcSet G).card + e)) := by
  have hv_lt : mem (csrArcDstBase n (arcSet G).card + e) < n := (hcsr.harc_lt e hem).2
  set v : Fin n := ⟨mem (csrArcDstBase n (arcSet G).card + e), hv_lt⟩
  obtain ⟨j, hjm, hj_eq⟩ := hcsr.hrevArc_surj e hem
  have hr := (hcsr.hrev_range v j hjm).mpr (by rw [hj_eq])
  dsimp only [v] at hr
  unfold mfDeg
  omega

private theorem mfDeg_pos_of_arcSrc {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem : ℕ → ℕ} (hcsr : CSRValid G s t mem) {e : ℕ}
    (hem : e < (arcSet G).card) :
    1 ≤ mfDeg n mem (mem (csrArcSrcBase n (arcSet G).card + e)) := by
  have hw_lt : mem (csrArcSrcBase n (arcSet G).card + e) < n := (hcsr.harc_lt e hem).1
  set w : Fin n := ⟨mem (csrArcSrcBase n (arcSet G).card + e), hw_lt⟩
  have hr := (hcsr.hfwd_range w e hem).mpr rfl
  dsimp only [w] at hr
  unfold mfDeg
  omega

private theorem sum_mfDeg_queue_le {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem : ℕ → ℕ} (hcsr : CSRValid G s t mem) {q : ℕ → ℕ} {qT : ℕ}
    (hq_lt : ∀ k < qT, q k < n)
    (hq_inj : ∀ k₁ k₂, k₁ < qT → k₂ < qT → q k₁ = q k₂ → k₁ = k₂) :
    ∑ k ∈ Finset.range qT, mfDeg n mem (q k) ≤ 2 * (arcSet G).card := by
  have hinj : Set.InjOn q (Finset.range qT : Set ℕ) := fun k₁ h₁ k₂ h₂ heq =>
    hq_inj k₁ k₂ (Finset.mem_range.mp h₁) (Finset.mem_range.mp h₂) heq
  have hsub : (Finset.range qT).image q ⊆ Finset.range n := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (hq_lt k (Finset.mem_range.mp hk))
  have hfwd : ∑ u ∈ Finset.range n,
      (mem (csrFwdOffBase + (u + 1)) - mem (csrFwdOffBase + u)) ≤ (arcSet G).card := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact hcsr.sum_fwdDeg_le Finset.univ
  have hrev : ∑ u ∈ Finset.range n,
      (mem (csrRevOffBase n + (u + 1)) - mem (csrRevOffBase n + u)) ≤ (arcSet G).card := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact hcsr.sum_revDeg_le Finset.univ
  calc ∑ k ∈ Finset.range qT, mfDeg n mem (q k)
      = ∑ u ∈ (Finset.range qT).image q, mfDeg n mem u := (Finset.sum_image hinj).symm
    _ ≤ ∑ u ∈ Finset.range n, mfDeg n mem u :=
        Finset.sum_le_sum_of_subset hsub
    _ = (∑ u ∈ Finset.range n, (mem (csrFwdOffBase + (u + 1)) - mem (csrFwdOffBase + u))) +
        (∑ u ∈ Finset.range n,
          (mem (csrRevOffBase n + (u + 1)) - mem (csrRevOffBase n + u))) := by
        unfold mfDeg; exact Finset.sum_add_distrib
    _ ≤ (arcSet G).card + (arcSet G).card := Nat.add_le_add hfwd hrev
    _ = 2 * (arcSet G).card := by omega

private theorem qT_sub_one_le_two_mul_m {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem : ℕ → ℕ} (hcsr : CSRValid G s t mem) {q : ℕ → ℕ} {qT : ℕ}
    (hq_lt : ∀ k < qT, q k < n)
    (hq_inj : ∀ k₁ k₂, k₁ < qT → k₂ < qT → q k₁ = q k₂ → k₁ = k₂)
    (hq_deg : ∀ k, 1 ≤ k → k < qT → 1 ≤ mfDeg n mem (q k)) :
    qT - 1 ≤ 2 * (arcSet G).card := by
  have h1 : qT - 1 = ∑ _k ∈ Finset.Ico 1 qT, 1 := by simp
  have h2 : ∑ _k ∈ Finset.Ico 1 qT, 1 ≤ ∑ k ∈ Finset.Ico 1 qT, mfDeg n mem (q k) :=
    Finset.sum_le_sum fun k hk => hq_deg k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
  have h3 : ∑ k ∈ Finset.Ico 1 qT, mfDeg n mem (q k) ≤
      ∑ k ∈ Finset.range qT, mfDeg n mem (q k) :=
    Finset.sum_le_sum_of_subset (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
  have h4 := sum_mfDeg_queue_le hcsr hq_lt hq_inj
  omega

/-- Core BFS memory invariant for one timestamped round `round` of `unitMaxFlowCore`. -/
structure MFBfsCore {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : MFCtx) (F : Finset (Fin n × Fin n)) (round qT : ℕ)
    (mem : ℕ → ℕ) : Prop where
  hround : 1 ≤ round
  hcsr : CSRValid G s t mem
  hflow : hcsr.flowSet c.satBase = F
  hvis_le : ∀ v : Fin n, mem (mfVisBase c + v.1) ≤ round
  hqT_pos : 1 ≤ qT
  hqT_le : qT ≤ n
  hq0 : mem (mfQBase c + 0) = s.1
  hq_lt : ∀ k < qT, mem (mfQBase c + k) < n
  hq_inj : ∀ k₁ k₂, k₁ < qT → k₂ < qT →
    mem (mfQBase c + k₁) = mem (mfQBase c + k₂) → k₁ = k₂
  hq_deg : ∀ k, 1 ≤ k → k < qT → 1 ≤ mfDeg n mem (mem (mfQBase c + k))
  hq_iff : ∀ v : Fin n,
    mem (mfVisBase c + v.1) = round ↔ ∃ k < qT, mem (mfQBase c + k) = v.1
  hpar : ∀ k (hk : k < qT), 1 ≤ k →
    let v : Fin n := ⟨mem (mfQBase c + k), hq_lt k hk⟩
    ∃ kp, ∃ hkp : kp < k,
      mem (mfParVBase c + v.1) = mem (mfQBase c + kp) ∧
      ∃ he : mem (mfParEBase c + v.1) < (arcSet G).card,
        let u : Fin n := ⟨mem (mfQBase c + kp), hq_lt kp (lt_trans hkp hk)⟩
        if mem (mfParDirBase c + v.1) ≠ 0 then
          hcsr.arcAt ⟨mem (mfParEBase c + v.1), he⟩ = (u, v) ∧
          hcsr.arcAt ⟨mem (mfParEBase c + v.1), he⟩ ∉ F
        else
          hcsr.arcAt ⟨mem (mfParEBase c + v.1), he⟩ = (v, u) ∧
          hcsr.arcAt ⟨mem (mfParEBase c + v.1), he⟩ ∈ F

private theorem MFBfsCore.qT_lt_of_unvisited {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : MFCtx} {F : Finset (Fin n × Fin n)} {round qT : ℕ} {mem : ℕ → ℕ}
    (core : MFBfsCore G s t c F round qT mem) {v : Fin n}
    (hvis : mem (mfVisBase c + v.1) ≠ round) : qT < n := by
  have hnot : v.1 ∉ (Finset.range qT).image (fun k => mem (mfQBase c + k)) := by
    intro hmem
    obtain ⟨k, hk, hqk⟩ := Finset.mem_image.mp hmem
    exact hvis ((core.hq_iff v).mpr ⟨k, Finset.mem_range.mp hk, hqk⟩)
  have hsub : (Finset.range qT).image (fun k => mem (mfQBase c + k)) ⊂ Finset.range n := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨v.1, Finset.mem_range.mpr v.2, hnot⟩
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (core.hq_lt k (Finset.mem_range.mp hk))
  have hcard : ((Finset.range qT).image (fun k => mem (mfQBase c + k))).card = qT := by
    rw [Finset.card_image_of_injOn (fun k₁ h₁ k₂ h₂ heq =>
      core.hq_inj k₁ k₂ (Finset.mem_range.mp h₁) (Finset.mem_range.mp h₂) heq),
      Finset.card_range]
  have hlt := Finset.card_lt_card hsub
  rw [hcard, Finset.card_range] at hlt
  exact hlt

private theorem MFBfsCore.push {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : MFCtx} (hcm : MFCtxMatch G s t c) {F : Finset (Fin n × Fin n)}
    {round qH qT : ℕ} {mem : ℕ → ℕ} (core : MFBfsCore G s t c F round qT mem)
    (hqH_lt : qH < qT) {u v : Fin n} (hu_eq : mem (mfQBase c + qH) = u.1)
    (hvis : mem (mfVisBase c + v.1) ≠ round) (hdeg : 1 ≤ mfDeg n mem v.1)
    (e : Fin (arcSet G).card) (dir : ℕ)
    (harc : if dir ≠ 0 then core.hcsr.arcAt e = (u, v) ∧ core.hcsr.arcAt e ∉ F
      else core.hcsr.arcAt e = (v, u) ∧ core.hcsr.arcAt e ∈ F) :
    let mem' :=
      Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update mem (mfVisBase c + v.1) round)
              (mfQBase c + qT) v.1)
            (mfParVBase c + v.1) u.1)
          (mfParEBase c + v.1) e.1)
        (mfParDirBase c + v.1) dir
    ∃ core' : MFBfsCore G s t c F round (qT + 1) mem',
      (∀ a < mfVisBase c, mem' a = mem a) ∧
      (∀ idx : Fin (arcSet G).card, core'.hcsr.arcAt idx = core.hcsr.arcAt idx) ∧
      (∀ k < qT, mem' (mfQBase c + k) = mem (mfQBase c + k)) ∧
      (∀ w : Fin n, mem' (mfVisBase c + w.1) =
        if w = v then round else mem (mfVisBase c + w.1)) ∧
      (∀ w : Fin n, mem (mfVisBase c + w.1) = round → mem' (mfVisBase c + w.1) = round) := by
  dsimp only
  have hqT_lt : qT < n := core.qT_lt_of_unvisited hvis
  have hn := hcm.hn; have hm := hcm.hm; have hsat := hcm.hsat
  set mem' :=
    Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update mem (mfVisBase c + v.1) round)
            (mfQBase c + qT) v.1)
          (mfParVBase c + v.1) u.1)
        (mfParEBase c + v.1) e.1)
      (mfParDirBase c + v.1) dir
  have hpre : ∀ a < mfVisBase c, mem' a = mem a := fun a ha => by
    dsimp only [mem'] at ha ⊢; simp only [mfCtx_addrs] at ha ⊢
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hcsr' : CSRValid G s t mem' :=
    core.hcsr.of_mem_eq fun a ha1 ha2 => hpre a (by simp only [mfCtx_addrs]; omega)
  have harc_eq : ∀ idx : Fin (arcSet G).card, hcsr'.arcAt idx = core.hcsr.arcAt idx := fun idx => by
    apply Prod.ext <;> apply Fin.ext
    · exact hpre _ (by simp only [mfCtx_addrs, csrArc_addrs]; omega)
    · exact hpre _ (by simp only [mfCtx_addrs, csrArc_addrs]; omega)
  have hflow' : hcsr'.flowSet c.satBase = F :=
    (core.hcsr.flowSet_congr hcsr' c.satBase harc_eq
      fun idx hidx => hpre _ (by simp only [mfCtx_addrs]; omega)).trans core.hflow
  have hq_old : ∀ k < qT, mem' (mfQBase c + k) = mem (mfQBase c + k) := fun k hk => by
    dsimp only [mem']; simp only [mfCtx_addrs]
    have hv := v.2
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hq_new : mem' (mfQBase c + qT) = v.1 := by
    dsimp only [mem']; simp only [mfCtx_addrs]
    have hv := v.2
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self]
  have hvis_eq : ∀ w : Fin n,
      mem' (mfVisBase c + w.1) = if w = v then round else mem (mfVisBase c + w.1) := fun w => by
    dsimp only [mem']; simp only [mfCtx_addrs]
    have hv := v.2; have hw := w.2
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    by_cases hwv : w = v
    · subst hwv; rw [ite_eq_left rfl, Function.update_self]
    · rw [ite_eq_right hwv, Function.update_of_ne (by intro h; exact hwv (Fin.ext (by omega)))]
  have hvis_pres : ∀ w : Fin n,
      mem (mfVisBase c + w.1) = round → mem' (mfVisBase c + w.1) = round := fun w hw => by
    rw [hvis_eq w]; split_ifs <;> [rfl; exact hw]
  have hparV_eq : ∀ w : Fin n,
      mem' (mfParVBase c + w.1) = if w = v then u.1 else mem (mfParVBase c + w.1) := fun w => by
    dsimp only [mem']; simp only [mfCtx_addrs]
    have hv := v.2; have hw := w.2
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    by_cases hwv : w = v
    · subst hwv; rw [ite_eq_left rfl, Function.update_self]
    · rw [ite_eq_right hwv, Function.update_of_ne (by intro h; exact hwv (Fin.ext (by omega))),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hparE_eq : ∀ w : Fin n,
      mem' (mfParEBase c + w.1) = if w = v then e.1 else mem (mfParEBase c + w.1) := fun w => by
    dsimp only [mem']; simp only [mfCtx_addrs]
    have hv := v.2; have hw := w.2
    rw [Function.update_of_ne (by omega)]
    by_cases hwv : w = v
    · subst hwv; rw [ite_eq_left rfl, Function.update_self]
    · rw [ite_eq_right hwv, Function.update_of_ne (by intro h; exact hwv (Fin.ext (by omega))),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
  have hparDir_eq : ∀ w : Fin n,
      mem' (mfParDirBase c + w.1) = if w = v then dir else mem (mfParDirBase c + w.1) := fun w => by
    dsimp only [mem']; simp only [mfCtx_addrs]
    have hv := v.2; have hw := w.2
    by_cases hwv : w = v
    · subst hwv; rw [ite_eq_left rfl, Function.update_self]
    · rw [ite_eq_right hwv, Function.update_of_ne (by intro h; exact hwv (Fin.ext (by omega))),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hdeg_eq : ∀ w < n, mfDeg n mem' w = mfDeg n mem w := fun w hw => by
    unfold mfDeg
    rw [hpre _ (by simp only [mfCtx_addrs, csrFwdOff_addr]; omega),
      hpre _ (by simp only [mfCtx_addrs, csrFwdOff_addr]; omega),
      hpre _ (by simp only [mfCtx_addrs, csrRev_addrs]; omega),
      hpre _ (by simp only [mfCtx_addrs, csrRev_addrs]; omega)]
  have hne_old : ∀ k < qT, mem (mfQBase c + k) ≠ v.1 := fun k hk heq =>
    hvis ((core.hq_iff v).mpr ⟨k, hk, heq⟩)
  refine ⟨{ hround := core.hround
            hcsr := hcsr'
            hflow := hflow'
            hvis_le := fun w => by
              rw [hvis_eq w]; by_cases hwv : w = v
              · rw [ite_eq_left hwv]
              · rw [ite_eq_right hwv]; exact core.hvis_le w
            hqT_pos := by omega
            hqT_le := by omega
            hq0 := (hq_old 0 (by have := core.hqT_pos; omega)).trans core.hq0
            hq_lt := fun k hk => by
              by_cases hkq : k < qT
              · rw [hq_old k hkq]; exact core.hq_lt k hkq
              · have hk' : k = qT := by omega
                subst k; rw [hq_new]; exact v.2
            hq_inj := fun k₁ k₂ h₁ h₂ heq => by
              by_cases hk₁ : k₁ < qT <;> by_cases hk₂ : k₂ < qT
              · rw [hq_old k₁ hk₁, hq_old k₂ hk₂] at heq; exact core.hq_inj k₁ k₂ hk₁ hk₂ heq
              · have hk₂' : k₂ = qT := by omega
                subst k₂; rw [hq_old k₁ hk₁, hq_new] at heq
                exact absurd heq (hne_old k₁ hk₁)
              · have hk₁' : k₁ = qT := by omega
                subst k₁; rw [hq_new, hq_old k₂ hk₂] at heq
                exact absurd heq.symm (hne_old k₂ hk₂)
              · omega
            hq_deg := fun k hk1 hk => by
              by_cases hkq : k < qT
              · rw [hq_old k hkq, hdeg_eq _ (core.hq_lt k hkq)]; exact core.hq_deg k hk1 hkq
              · have hk' : k = qT := by omega
                subst k; rw [hq_new, hdeg_eq _ v.2]; exact hdeg
            hq_iff := fun w => by
              rw [hvis_eq w]
              by_cases hwv : w = v
              · subst hwv; simp only [↓reduceIte, true_iff]
                exact ⟨qT, Nat.lt_succ_self _, hq_new⟩
              · rw [ite_eq_right hwv, core.hq_iff w]
                constructor
                · rintro ⟨k, hk, hqk⟩; exact ⟨k, by omega, (hq_old k hk).trans hqk⟩
                · rintro ⟨k, hk, hqk⟩
                  by_cases hkq : k < qT
                  · rw [hq_old k hkq] at hqk; exact ⟨k, hkq, hqk⟩
                  · have hk' : k = qT := by omega
                    subst k; rw [hq_new] at hqk; exact absurd (Fin.ext hqk.symm) hwv
            hpar := fun k hk hk1 => by
              by_cases hkq : k < qT
              · set wk : Fin n := ⟨mem (mfQBase c + k), core.hq_lt k hkq⟩
                have hwk_ne : wk ≠ v := fun h => hne_old k hkq (congrArg Fin.val h)
                have hq_k : mem' (mfQBase c + k) = wk.1 := hq_old k hkq
                obtain ⟨kp, hkp_lt, hpV, he_old, hdir_old⟩ := core.hpar k hkq hk1
                have hq_kp : mem' (mfQBase c + kp) = mem (mfQBase c + kp) :=
                  hq_old kp (by omega)
                refine ⟨kp, hkp_lt, ?_, ?_, ?_⟩
                · dsimp only; rw [hq_k, hparV_eq wk, ite_eq_right hwk_ne, hq_kp]; exact hpV
                · dsimp only; rw [hq_k, hparE_eq wk, ite_eq_right hwk_ne]; exact he_old
                · dsimp only at hdir_old ⊢
                  have hwk_eq :
                      (⟨mem' (mfQBase c + k), by rw [hq_old k hkq]; exact core.hq_lt k hkq⟩ :
                        Fin n) = wk := Fin.ext hq_k
                  have hkp_eq :
                      (⟨mem' (mfQBase c + kp),
                        by rw [hq_old kp (by omega)]; exact core.hq_lt kp (by omega)⟩ : Fin n) =
                      ⟨mem (mfQBase c + kp), core.hq_lt kp (by omega)⟩ := Fin.ext hq_kp
                  have hpE' : mem' (mfParEBase c + mem' (mfQBase c + k)) =
                      mem (mfParEBase c + wk.1) := by
                    rw [hq_k, hparE_eq wk, ite_eq_right hwk_ne]
                  have hpD' : mem' (mfParDirBase c + mem' (mfQBase c + k)) =
                      mem (mfParDirBase c + wk.1) := by
                    rw [hq_k, hparDir_eq wk, ite_eq_right hwk_ne]
                  have harc_idx : hcsr'.arcAt ⟨mem' (mfParEBase c + mem' (mfQBase c + k)),
                      by rw [hpE']; exact he_old⟩ =
                      core.hcsr.arcAt ⟨mem (mfParEBase c + wk.1), he_old⟩ := by
                    rw [harc_eq]; congr 1; exact Fin.ext hpE'
                  rw [hpD', harc_idx, hwk_eq, hkp_eq]
                  exact hdir_old
              · have hk' : k = qT := by omega
                subst k
                have hq_qH : mem' (mfQBase c + qH) = u.1 := (hq_old qH hqH_lt).trans hu_eq
                refine ⟨qH, hqH_lt, ?_, ?_, ?_⟩
                · dsimp only; rw [hq_new, hparV_eq v, ite_eq_left rfl, hq_qH]
                · dsimp only; rw [hq_new, hparE_eq v, ite_eq_left rfl]; exact e.2
                · dsimp only
                  have hv_eq : (⟨mem' (mfQBase c + qT), by rw [hq_new]; exact v.2⟩ : Fin n) = v :=
                    Fin.ext hq_new
                  have hu_eq' :
                      (⟨mem' (mfQBase c + qH), by rw [hq_qH]; exact u.2⟩ : Fin n) = u :=
                    Fin.ext hq_qH
                  have hpE' : mem' (mfParEBase c + mem' (mfQBase c + qT)) = e.1 := by
                    rw [hq_new, hparE_eq v, ite_eq_left rfl]
                  have hpD' : mem' (mfParDirBase c + mem' (mfQBase c + qT)) = dir := by
                    rw [hq_new, hparDir_eq v, ite_eq_left rfl]
                  have harc_idx : hcsr'.arcAt ⟨mem' (mfParEBase c + mem' (mfQBase c + qT)),
                      by rw [hpE']; exact e.2⟩ = core.hcsr.arcAt e := by
                    rw [harc_eq]; congr 1; exact Fin.ext hpE'
                  rw [hpD', harc_idx, hv_eq, hu_eq']
                  exact harc },
    hpre, harc_eq, hq_old, hvis_eq, hvis_pres⟩

/-! ### Part 2: BFS Forward/Reverse Scan and Round Loop Specification -/

private structure MFFwdInv {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : MFCtx) (F : Finset (Fin n × Fin n))
    (round qH eStart eEnd e qT : ℕ) (u : Fin n) (mem : ℕ → ℕ) : Prop where
  core : MFBfsCore G s t c F round qT mem
  hqH_lt : qH < qT
  hu_eq : mem (mfQBase c + qH) = u.1
  he_range : eStart ≤ e ∧ e ≤ eEnd ∧
    eStart = mem (csrFwdOffBase + u.1) ∧ eEnd = mem (csrFwdOffBase + (u.1 + 1))
  hpopped : ∀ k (hk : k < qH), ∀ v : Fin n,
    resRelFlow G F ⟨mem (mfQBase c + k), core.hq_lt k (by omega)⟩ v →
    mem (mfVisBase c + v.1) = round
  hfwd_done : ∀ idx (hidx : idx < (arcSet G).card), eStart ≤ idx → idx < e →
    core.hcsr.arcAt ⟨idx, hidx⟩ ∉ F →
    mem (mfVisBase c + (core.hcsr.arcAt ⟨idx, hidx⟩).2.1) = round

private structure MFRevInv {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : MFCtx) (F : Finset (Fin n × Fin n))
    (round qH jStart jEnd j qT : ℕ) (u : Fin n) (mem : ℕ → ℕ) : Prop where
  core : MFBfsCore G s t c F round qT mem
  hqH_lt : qH < qT
  hu_eq : mem (mfQBase c + qH) = u.1
  hj_range : jStart ≤ j ∧ j ≤ jEnd ∧
    jStart = mem (csrRevOffBase n + u.1) ∧ jEnd = mem (csrRevOffBase n + (u.1 + 1))
  hpopped : ∀ k (hk : k < qH), ∀ v : Fin n,
    resRelFlow G F ⟨mem (mfQBase c + k), core.hq_lt k (by omega)⟩ v →
    mem (mfVisBase c + v.1) = round
  hfwd_all : ∀ v : Fin n, G.Adj u v → (u, v) ∉ F → mem (mfVisBase c + v.1) = round
  hrev_done : ∀ jj, jj < (arcSet G).card → jStart ≤ jj → jj < j →
    ∀ (he : mem (csrRevArcBase n + jj) < (arcSet G).card),
      core.hcsr.arcAt ⟨mem (csrRevArcBase n + jj), he⟩ ∈ F →
      mem (mfVisBase c + (core.hcsr.arcAt ⟨mem (csrRevArcBase n + jj), he⟩).1.1) = round

/-- Full BFS loop invariant for one timestamped round `round` of `unitMaxFlowCore`. -/
structure MFBfsInv {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : MFCtx) (F : Finset (Fin n × Fin n))
    (round qH qT : ℕ) (mem : ℕ → ℕ) : Prop where
  core : MFBfsCore G s t c F round qT mem
  hqH_le : qH ≤ qT
  hpopped : ∀ k (hk : k < qH), ∀ v : Fin n,
    resRelFlow G F ⟨mem (mfQBase c + k), core.hq_lt k (by omega)⟩ v →
    mem (mfVisBase c + v.1) = round

private theorem mfFwdStep_preserves {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : MFCtx} (hcm : MFCtxMatch G s t c) {F : Finset (Fin n × Fin n)}
    {round qH eStart eEnd e qT : ℕ} {u : Fin n} {st : Memory.State}
    (inv : MFFwdInv G s t c F round qH eStart eEnd e qT u st.mem) (he_lt : e < eEnd) :
    let d := ((c, (round, eEnd)), (e, qT))
    let res := (Memory.spec 0).clientResult st (mfFwdStep d)
    let st' := (Memory.spec 0).clientState st (mfFwdStep d)
    res.1 = e + 1 ∧ qT ≤ res.2 ∧
    MFFwdInv G s t c F round qH eStart eEnd (e + 1) res.2 u st'.mem ∧
    (∀ k < qT, st'.mem (mfQBase c + k) = st.mem (mfQBase c + k)) := by
  dsimp only
  set m := (arcSet G).card
  have heE_le : eEnd ≤ m :=
    (inv.he_range.2.2.2 ▸ csr_fwdOff_mono_le inv.core.hcsr u.2 le_rfl).trans
      (by rw [inv.core.hcsr.hfwd_end])
  have hem : e < m := by omega
  have hsrc_e : st.mem (csrArcSrcBase n m + e) = u.1 :=
    (inv.core.hcsr.hfwd_range u e hem).mp
      ⟨inv.he_range.2.2.1 ▸ inv.he_range.1, inv.he_range.2.2.2 ▸ he_lt⟩
  have hdst_lt : st.mem (csrArcDstBase n m + e) < n := (inv.core.hcsr.harc_lt e hem).2
  set v : Fin n := ⟨st.mem (csrArcDstBase n m + e), hdst_lt⟩
  have harc_e : inv.core.hcsr.arcAt ⟨e, hem⟩ = (u, v) := Prod.ext (Fin.ext hsrc_e) rfl
  have hmemF : inv.core.hcsr.arcAt ⟨e, hem⟩ ∈ F ↔ st.mem (c.satBase + e) ≠ 0 := by
    have hf := inv.core.hflow
    simpa [hf] using inv.core.hcsr.mem_flowSet_iff c.satBase ⟨e, hem⟩
  have hm : c.m = m := hcm.hm
  obtain ⟨hev_new, hev_seen, hev_sat⟩ :=
    mfFwdStep_eval (c := c) (r := round) (eE := eEnd) (e := e) (qT := qT) (st := st)
  rw [hcm.hn, hm] at hev_new hev_seen
  by_cases hsat0 : st.mem (c.satBase + e) = 0
  · have he_notF : inv.core.hcsr.arcAt ⟨e, hem⟩ ∉ F := hmemF.not.mpr (not_not.mpr hsat0)
    by_cases hvis : st.mem (mfVisBase c + st.mem (csrArcDstBase n m + e)) ≠ round
    · have hqT_lt : qT < n := inv.core.qT_lt_of_unvisited (v := v) hvis
      have hsrc_lt : st.mem (csrArcSrcBase n m + e) < n := by rw [hsrc_e]; exact u.2
      obtain ⟨hres_s, hst_s⟩ := hev_new hsat0 hdst_lt hvis hqT_lt hsrc_lt
      rw [hres_s, hst_s]
      dsimp only
      rw [hsrc_e]
      obtain ⟨core', hpre, harc_eq, hq_old, hvis_eq, hvis_pres⟩ :=
        inv.core.push hcm inv.hqH_lt inv.hu_eq (v := v) hvis
          (mfDeg_pos_of_arcDst inv.core.hcsr hem) ⟨e, hem⟩ 1
          (by rw [ite_eq_left (by omega)]; exact ⟨harc_e, he_notF⟩)
      have hsat := hcm.hsat
      refine ⟨rfl, Nat.le_succ _, ?_, hq_old⟩
      refine
        { core := core'
          hqH_lt := by have := inv.hqH_lt; omega
          hu_eq := (hq_old qH inv.hqH_lt).trans inv.hu_eq
          he_range := ⟨by have := inv.he_range.1; omega, by omega,
            inv.he_range.2.2.1.trans
              (hpre _ (by simp only [mfCtx_addrs, csrFwdOff_addr]; have := u.2; omega)).symm,
            inv.he_range.2.2.2.trans
              (hpre _ (by simp only [mfCtx_addrs, csrFwdOff_addr]; have := u.2; omega)).symm⟩
          hpopped := fun k hk w hr => by
            have hqk := hq_old k (by have := inv.hqH_lt; omega)
            exact hvis_pres w (inv.hpopped k hk w (by convert hr using 1; exact Fin.ext hqk.symm))
          hfwd_done := fun idx hidx hge hlt hnotF => by
            rw [harc_eq ⟨idx, hidx⟩] at hnotF ⊢
            by_cases hidx_lt : idx < e
            · exact hvis_pres _ (inv.hfwd_done idx hidx hge hidx_lt hnotF)
            · have hidx_eq : idx = e := by omega
              subst hidx_eq
              have hdst_eq : (inv.core.hcsr.arcAt ⟨idx, hidx⟩).2 = v := congrArg Prod.snd harc_e
              rw [hdst_eq, hvis_eq v, ite_eq_left rfl] }
    · have hv_vis : st.mem (mfVisBase c + v.1) = round := not_not.mp hvis
      obtain ⟨hres_s, hst_s⟩ := hev_seen hsat0 hdst_lt hv_vis
      rw [hres_s, hst_s]
      dsimp only
      refine ⟨rfl, le_rfl, ?_, fun _ _ => rfl⟩
      refine
        { inv with
          he_range := ⟨by have := inv.he_range.1; omega, by omega, inv.he_range.2.2.1,
            inv.he_range.2.2.2⟩
          hfwd_done := fun idx hidx hge hlt hnotF => by
            by_cases hidx_lt : idx < e
            · exact inv.hfwd_done idx hidx hge hidx_lt hnotF
            · have hidx_eq : idx = e := by omega
              subst hidx_eq
              have hdst_eq : (inv.core.hcsr.arcAt ⟨idx, hidx⟩).2 = v := congrArg Prod.snd harc_e
              rw [hdst_eq]; exact hv_vis }
  · have he_inF : inv.core.hcsr.arcAt ⟨e, hem⟩ ∈ F := hmemF.mpr hsat0
    obtain ⟨hres_s, hst_s⟩ := hev_sat hsat0
    rw [hres_s, hst_s]
    dsimp only
    refine ⟨rfl, le_rfl, ?_, fun _ _ => rfl⟩
    refine
      { inv with
        he_range := ⟨by have := inv.he_range.1; omega, by omega, inv.he_range.2.2.1,
          inv.he_range.2.2.2⟩
        hfwd_done := fun idx hidx hge hlt hnotF => by
          by_cases hidx_lt : idx < e
          · exact inv.hfwd_done idx hidx hge hidx_lt hnotF
          · have hidx_eq : idx = e := by omega
            subst hidx_eq; exact absurd he_inF hnotF }

private theorem mfRevStep_preserves {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : MFCtx} (hcm : MFCtxMatch G s t c) {F : Finset (Fin n × Fin n)}
    {round qH jStart jEnd j qT : ℕ} {u : Fin n} {st : Memory.State}
    (inv : MFRevInv G s t c F round qH jStart jEnd j qT u st.mem) (hj_lt : j < jEnd) :
    let d := ((c, (round, jEnd)), (j, qT))
    let res := (Memory.spec 0).clientResult st (mfRevStep d)
    let st' := (Memory.spec 0).clientState st (mfRevStep d)
    res.1 = j + 1 ∧ qT ≤ res.2 ∧
    MFRevInv G s t c F round qH jStart jEnd (j + 1) res.2 u st'.mem ∧
    (∀ k < qT, st'.mem (mfQBase c + k) = st.mem (mfQBase c + k)) := by
  dsimp only
  set m := (arcSet G).card
  have hjE_le : jEnd ≤ m :=
    (inv.hj_range.2.2.2 ▸ csr_revOff_mono_le inv.core.hcsr u.2 le_rfl).trans
      (by rw [inv.core.hcsr.hrev_end])
  have hjm : j < m := by omega
  set e := st.mem (csrRevArcBase n + j)
  have hem : e < m := inv.core.hcsr.hrevArc_lt j hjm
  have hdst_e : st.mem (csrArcDstBase n m + e) = u.1 :=
    (inv.core.hcsr.hrev_range u j hjm).mp
      ⟨inv.hj_range.2.2.1 ▸ inv.hj_range.1, inv.hj_range.2.2.2 ▸ hj_lt⟩
  have hsrc_lt : st.mem (csrArcSrcBase n m + e) < n := (inv.core.hcsr.harc_lt e hem).1
  set w : Fin n := ⟨st.mem (csrArcSrcBase n m + e), hsrc_lt⟩
  have harc_e : inv.core.hcsr.arcAt ⟨e, hem⟩ = (w, u) := Prod.ext rfl (Fin.ext hdst_e)
  have hmemF : inv.core.hcsr.arcAt ⟨e, hem⟩ ∈ F ↔ st.mem (c.satBase + e) ≠ 0 := by
    have hf := inv.core.hflow
    simpa [hf] using inv.core.hcsr.mem_flowSet_iff c.satBase ⟨e, hem⟩
  have hm : c.m = m := hcm.hm
  obtain ⟨hev_new, hev_seen, hev_unsat⟩ :=
    mfRevStep_eval (c := c) (r := round) (jE := jEnd) (j := j) (qT := qT) (st := st)
      (by rw [hcm.hn, hm]; exact hem)
  rw [hcm.hn, hm] at hev_new hev_seen
  rw [hcm.hn] at hev_unsat
  by_cases hsat : st.mem (c.satBase + e) ≠ 0
  · have he_inF : inv.core.hcsr.arcAt ⟨e, hem⟩ ∈ F := hmemF.mpr hsat
    by_cases hvis : st.mem (mfVisBase c + st.mem (csrArcSrcBase n m + e)) ≠ round
    · have hqT_lt : qT < n := inv.core.qT_lt_of_unvisited (v := w) hvis
      have hdst_lt : st.mem (csrArcDstBase n m + e) < n := by rw [hdst_e]; exact u.2
      obtain ⟨hres_s, hst_s⟩ := hev_new hsat hsrc_lt hvis hqT_lt hdst_lt
      rw [hres_s, hst_s]
      dsimp only
      rw [hdst_e]
      obtain ⟨core', hpre, harc_eq, hq_old, hvis_eq, hvis_pres⟩ :=
        inv.core.push hcm inv.hqH_lt inv.hu_eq (v := w) hvis
          (mfDeg_pos_of_arcSrc inv.core.hcsr hem) ⟨e, hem⟩ 0
          (by rw [ite_eq_right (not_not.mpr rfl)]; exact ⟨harc_e, he_inF⟩)
      have hsat' := hcm.hsat
      refine ⟨rfl, Nat.le_succ _, ?_, hq_old⟩
      refine
        { core := core'
          hqH_lt := by have := inv.hqH_lt; omega
          hu_eq := (hq_old qH inv.hqH_lt).trans inv.hu_eq
          hj_range := ⟨by have := inv.hj_range.1; omega, by omega,
            inv.hj_range.2.2.1.trans
              (hpre _ (by simp only [mfCtx_addrs, csrRev_addrs]; have := u.2; omega)).symm,
            inv.hj_range.2.2.2.trans
              (hpre _ (by simp only [mfCtx_addrs, csrRev_addrs]; have := u.2; omega)).symm⟩
          hpopped := fun k hk z hr => by
            have hqk := hq_old k (by have := inv.hqH_lt; omega)
            exact hvis_pres z (inv.hpopped k hk z (by convert hr using 1; exact Fin.ext hqk.symm))
          hfwd_all := fun z hadj hnotF => hvis_pres z (inv.hfwd_all z hadj hnotF)
          hrev_done := fun jj hjj hge hlt he' hF => by
            have hrev_eq := hpre (csrRevArcBase n + jj)
              (by simp only [mfCtx_addrs, csrRev_addrs]; omega)
            have he'' : st.mem (csrRevArcBase n + jj) < m := hrev_eq ▸ he'
            have harc' : core'.hcsr.arcAt ⟨_, he'⟩ =
                inv.core.hcsr.arcAt ⟨st.mem (csrRevArcBase n + jj), he''⟩ := by
              rw [harc_eq]; congr 1; exact Fin.ext hrev_eq
            rw [harc'] at hF ⊢
            by_cases hjj_lt : jj < j
            · exact hvis_pres _ (inv.hrev_done jj hjj hge hjj_lt he'' hF)
            · have hjj_eq : jj = j := by omega
              subst hjj_eq
              have hsrc_eq : (inv.core.hcsr.arcAt ⟨st.mem (csrRevArcBase n + jj), he''⟩).1 = w :=
                congrArg Prod.fst harc_e
              rw [hsrc_eq, hvis_eq w, ite_eq_left rfl] }
    · have hw_vis : st.mem (mfVisBase c + w.1) = round := not_not.mp hvis
      obtain ⟨hres_s, hst_s⟩ := hev_seen hsat hsrc_lt hw_vis
      rw [hres_s, hst_s]
      dsimp only
      refine ⟨rfl, le_rfl, ?_, fun _ _ => rfl⟩
      refine
        { inv with
          hj_range := ⟨by have := inv.hj_range.1; omega, by omega, inv.hj_range.2.2.1,
            inv.hj_range.2.2.2⟩
          hrev_done := fun jj hjj hge hlt he' hF => by
            by_cases hjj_lt : jj < j
            · exact inv.hrev_done jj hjj hge hjj_lt he' hF
            · have hjj_eq : jj = j := by omega
              subst hjj_eq
              have hsrc_eq : (inv.core.hcsr.arcAt ⟨st.mem (csrRevArcBase n + jj), he'⟩).1 = w :=
                congrArg Prod.fst harc_e
              rw [hsrc_eq]; exact hw_vis }
  · have he_notF : inv.core.hcsr.arcAt ⟨e, hem⟩ ∉ F := hmemF.not.mpr hsat
    obtain ⟨hres_s, hst_s⟩ := hev_unsat (not_not.mp hsat)
    rw [hres_s, hst_s]
    dsimp only
    refine ⟨rfl, le_rfl, ?_, fun _ _ => rfl⟩
    refine
      { inv with
        hj_range := ⟨by have := inv.hj_range.1; omega, by omega, inv.hj_range.2.2.1,
          inv.hj_range.2.2.2⟩
        hrev_done := fun jj hjj hge hlt he' hF => by
          by_cases hjj_lt : jj < j
          · exact inv.hrev_done jj hjj hge hjj_lt he' hF
          · have hjj_eq : jj = j := by omega
            subst hjj_eq; exact absurd hF he_notF }

private theorem mfBfsStep_spec {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : MFCtx} (hcm : MFCtxMatch G s t c) {F : Finset (Fin n × Fin n)}
    {round qH qT : ℕ} {st : Memory.State}
    (inv : MFBfsInv G s t c F round qH qT st.mem) (hqH_lt : qH < qT) :
    let res := (Memory.spec 0).clientResult st (mfBfsStep ((c, round), (qH, qT)))
    let st' := (Memory.spec 0).clientState st (mfBfsStep ((c, round), (qH, qT)))
    res.1 = qH + 1 ∧ qT ≤ res.2 ∧
    MFBfsInv G s t c F round (qH + 1) res.2 st'.mem ∧
    (∀ k < qT, st'.mem (mfQBase c + k) = st.mem (mfQBase c + k)) ∧
    memoryCost (mfBfsStep ((c, round), (qH, qT))) st ≤
      5 + 10 * mfDeg n st.mem (st.mem (mfQBase c + qH)) := by
  dsimp only
  set m := (arcSet G).card
  have hu_lt : st.mem (mfQBase c + qH) < n := inv.core.hq_lt qH hqH_lt
  set u : Fin n := ⟨st.mem (mfQBase c + qH), hu_lt⟩
  set eS := st.mem (csrFwdOffBase + u.1)
  set eE := st.mem (csrFwdOffBase + (u.1 + 1))
  have heS_le_eE : eS ≤ eE := csr_fwdOff_mono_le inv.core.hcsr (Nat.le_succ u.1) u.2
  have heE_le_m : eE ≤ m :=
    (csr_fwdOff_mono_le inv.core.hcsr u.2 le_rfl).trans (by rw [inv.core.hcsr.hfwd_end])
  have hfwd0 : MFFwdInv G s t c F round qH eS eE eS qT u st.mem :=
    { core := inv.core
      hqH_lt := hqH_lt
      hu_eq := rfl
      he_range := ⟨le_rfl, heS_le_eE, rfl, rfl⟩
      hpopped := inv.hpopped
      hfwd_done := fun _ _ hge hlt => absurd (hge.trans_lt hlt) (lt_irrefl _) }
  set fwdProg := mfFwdLoop ((c, (round, eE)), (eS, qT))
  set r1 := (Memory.spec 0).clientResult st fwdProg
  set st1 := (Memory.spec 0).clientState st fwdProg
  have hfwd_exit : r1.1 = eE ∧ qT ≤ r1.2 ∧
      MFFwdInv G s t c F round qH eS eE eE r1.2 u st1.mem ∧
      (∀ k < qT, st1.mem (mfQBase c + k) = st.mem (mfQBase c + k)) := by
    have hcond : eS ≤ eE ∧ eE ≤ c.m := ⟨heS_le_eE, hcm.hm ▸ heE_le_m⟩
    have hrun := boundedWhile_range_exit Prod.fst (fun p : MFCtx × (ℕ × ℕ) => p.2.2)
      mfFwdStep (c, (round, eE))
      (fun a s_st => qT ≤ a.2 ∧ MFFwdInv G s t c F round qH eS eE a.1 a.2 u s_st.mem ∧
        ∀ k < qT, s_st.mem (mfQBase c + k) = st.mem (mfQBase c + k))
      (fun a s_st ⟨hqle, hinv, hqpres⟩ hlt => by
        obtain ⟨h1, h2, h3, h4⟩ := mfFwdStep_preserves hcm hinv hlt
        exact ⟨h1, hqle.trans h2, h1 ▸ h3, fun k hk => (h4 k (by omega)).trans (hqpres k hk)⟩)
      eE (eS, qT) st ⟨le_rfl, hfwd0, fun _ _ => rfl⟩ (by dsimp only; omega)
    dsimp only at hrun
    have hprog_eq : fwdProg =
        boundedWhile (fun d a => a.1 < d.2.2) mfFwdStep (c, (round, eE)) eE (eS, qT) :=
      mfFwdLoop_of_bounds hcond
    dsimp only [r1, st1]
    rw [hprog_eq]
    have hre1 : ((Memory.spec 0).clientResult st
        (boundedWhile (fun d a => a.1 < d.2.2) mfFwdStep (c, (round, eE)) eE (eS, qT))).1 = eE := by
      have hle := hrun.2.2.1.he_range.2.1; have hnot := hrun.1; omega
    have hinv_e := hrun.2.2.1
    rw [hre1] at hinv_e
    exact ⟨hre1, hrun.2.1, hinv_e, hrun.2.2.2⟩
  obtain ⟨_, hq1_ge, hfwd_end, hq1_pres⟩ := hfwd_exit
  have hpre1 : ∀ a < mfVisBase c, st1.mem a = st.mem a := fun a ha =>
    preservesAt_mfFwdLoop (Or.inl ha) st
  have hfwd_all : ∀ v : Fin n, G.Adj u v → (u, v) ∉ F →
      st1.mem (mfVisBase c + v.1) = round := fun v hadj hnotF => by
    obtain ⟨idx, hidx, hsrc_i, hdst_i⟩ := hfwd_end.core.hcsr.harc_surj u v hadj
    have harc_uv : hfwd_end.core.hcsr.arcAt ⟨idx, hidx⟩ = (u, v) :=
      Prod.ext (Fin.ext hsrc_i) (Fin.ext hdst_i)
    have hrange := (hfwd_end.core.hcsr.hfwd_range u idx hidx).mpr hsrc_i
    have hpos := hfwd_end.hfwd_done idx hidx
      (hfwd_end.he_range.2.2.1.symm ▸ hrange.1)
      (hfwd_end.he_range.2.2.2.symm ▸ hrange.2) (harc_uv ▸ hnotF)
    simpa [harc_uv] using hpos
  set jS := st1.mem (csrRevOffBase n + u.1)
  set jE := st1.mem (csrRevOffBase n + (u.1 + 1))
  have hjS_eq : jS = st.mem (csrRevOffBase n + u.1) :=
    hpre1 _ (by simp only [mfCtx_addrs, csrRev_addrs]; have := u.2; have := hcm.hsat; omega)
  have hjE_eq : jE = st.mem (csrRevOffBase n + (u.1 + 1)) :=
    hpre1 _ (by simp only [mfCtx_addrs, csrRev_addrs]; have := u.2; have := hcm.hsat; omega)
  have hjS_le_jE : jS ≤ jE := csr_revOff_mono_le hfwd_end.core.hcsr (Nat.le_succ u.1) u.2
  have hjE_le_m : jE ≤ m :=
    (csr_revOff_mono_le hfwd_end.core.hcsr u.2 le_rfl).trans (by rw [hfwd_end.core.hcsr.hrev_end])
  have hrev0 : MFRevInv G s t c F round qH jS jE jS r1.2 u st1.mem :=
    { core := hfwd_end.core
      hqH_lt := hfwd_end.hqH_lt
      hu_eq := hfwd_end.hu_eq
      hj_range := ⟨le_rfl, hjS_le_jE, rfl, rfl⟩
      hpopped := hfwd_end.hpopped
      hfwd_all := hfwd_all
      hrev_done := fun _ _ hge hlt _ _ => absurd (hge.trans_lt hlt) (lt_irrefl _) }
  set revProg := mfRevLoop ((c, (round, jE)), (jS, r1.2))
  set r2 := (Memory.spec 0).clientResult st1 revProg
  set st2 := (Memory.spec 0).clientState st1 revProg
  have hrev_exit : r2.1 = jE ∧ r1.2 ≤ r2.2 ∧
      MFRevInv G s t c F round qH jS jE jE r2.2 u st2.mem ∧
      (∀ k < r1.2, st2.mem (mfQBase c + k) = st1.mem (mfQBase c + k)) := by
    have hcond : jS ≤ jE ∧ jE ≤ c.m := ⟨hjS_le_jE, hcm.hm ▸ hjE_le_m⟩
    have hrun := boundedWhile_range_exit Prod.fst (fun p : MFCtx × (ℕ × ℕ) => p.2.2)
      mfRevStep (c, (round, jE))
      (fun a s_st => r1.2 ≤ a.2 ∧ MFRevInv G s t c F round qH jS jE a.1 a.2 u s_st.mem ∧
        ∀ k < r1.2, s_st.mem (mfQBase c + k) = st1.mem (mfQBase c + k))
      (fun a s_st ⟨hqle, hinv, hqpres⟩ hlt => by
        obtain ⟨h1, h2, h3, h4⟩ := mfRevStep_preserves hcm hinv hlt
        exact ⟨h1, hqle.trans h2, h1 ▸ h3, fun k hk => (h4 k (by omega)).trans (hqpres k hk)⟩)
      jE (jS, r1.2) st1 ⟨le_rfl, hrev0, fun _ _ => rfl⟩ (by dsimp only; omega)
    dsimp only at hrun
    have hprog_eq : revProg =
        boundedWhile (fun d a => a.1 < d.2.2) mfRevStep (c, (round, jE)) jE (jS, r1.2) :=
      mfRevLoop_of_bounds hcond
    dsimp only [r2, st2]
    rw [hprog_eq]
    have hre2 : ((Memory.spec 0).clientResult st1
        (boundedWhile (fun d a => a.1 < d.2.2) mfRevStep (c, (round, jE)) jE (jS, r1.2))).1 =
        jE := by
      have hle := hrun.2.2.1.hj_range.2.1; have hnot := hrun.1; omega
    have hinv_j := hrun.2.2.1
    rw [hre2] at hinv_j
    exact ⟨hre2, hrun.2.1, hinv_j, hrun.2.2.2⟩
  obtain ⟨_, hq2_ge, hrev_end, hq2_pres⟩ := hrev_exit
  have hpopped' : ∀ k (hk : k < qH + 1), ∀ v : Fin n,
      resRelFlow G F ⟨st2.mem (mfQBase c + k), hrev_end.core.hq_lt k (by omega)⟩ v →
      st2.mem (mfVisBase c + v.1) = round := by
    intro k hk v hrel
    by_cases hkl : k < qH
    · exact hrev_end.hpopped k hkl v hrel
    · have hk_eq : k = qH := by omega
      subst hk_eq
      have hqk_u : (⟨st2.mem (mfQBase c + k), hrev_end.core.hq_lt k (by omega)⟩ : Fin n) = u :=
        Fin.ext hrev_end.hu_eq
      rw [hqk_u] at hrel
      rcases resRelFlow_iff.mp hrel with ⟨hadj, hnotF⟩ | hback
      · exact hrev_end.hfwd_all v hadj hnotF
      · have hsub : F ⊆ arcSet G := by
          rw [← hrev_end.core.hflow]; exact hrev_end.core.hcsr.flowSet_subset_arcSet _
        obtain ⟨e, he, hsrc_e, hdst_e⟩ :=
          hrev_end.core.hcsr.harc_surj v u (mem_arcSet.mp (hsub hback))
        have harc_vu : hrev_end.core.hcsr.arcAt ⟨e, he⟩ = (v, u) :=
          Prod.ext (Fin.ext hsrc_e) (Fin.ext hdst_e)
        obtain ⟨jj, hjj, hrev_jj⟩ := hrev_end.core.hcsr.hrevArc_surj e he
        have he' : st2.mem (csrRevArcBase n + jj) < m := hrev_jj.symm ▸ he
        have harc_jj :
            hrev_end.core.hcsr.arcAt ⟨st2.mem (csrRevArcBase n + jj), he'⟩ = (v, u) := by
          have : (⟨st2.mem (csrRevArcBase n + jj), he'⟩ : Fin m) = ⟨e, he⟩ := Fin.ext hrev_jj
          rw [this, harc_vu]
        have hrange := (hrev_end.core.hcsr.hrev_range u jj hjj).mpr (by
          have := congrArg Prod.snd harc_jj; exact congrArg Fin.val this)
        have hpos := hrev_end.hrev_done jj hjj
          (hrev_end.hj_range.2.2.1.symm ▸ hrange.1)
          (hrev_end.hj_range.2.2.2.symm ▸ hrange.2) he' (harc_jj ▸ hback)
        simpa [harc_jj] using hpos
  obtain ⟨hres_eq, hst_eq, hcost_eq⟩ :=
    mfBfsStep_of_lt (c := c) (r := round) (qH := qH) (qT := qT) (st := st) (hcm.hn ▸ hu_lt)
  rw [hcm.hn] at hres_eq hst_eq hcost_eq
  change memoryCost (mfBfsStep ((c, round), (qH, qT))) st =
    5 + memoryCost fwdProg st + memoryCost revProg st1 at hcost_eq
  have hc1 := memoryCost_mfFwdLoop_le ((c, (round, eE)), (eS, qT)) st
  have hc2 := memoryCost_mfRevLoop_le ((c, (round, jE)), (jS, r1.2)) st1
  change memoryCost fwdProg st ≤ 9 * (eE - eS) at hc1
  change memoryCost revProg st1 ≤ 10 * (jE - jS) at hc2
  have hdeg_u : mfDeg n st.mem (st.mem (mfQBase c + qH)) = (eE - eS) + (jE - jS) := by
    unfold mfDeg; rw [hjS_eq, hjE_eq]
  rw [hres_eq, hst_eq, hcost_eq]
  refine ⟨rfl, hq1_ge.trans hq2_ge, ⟨hrev_end.core, hrev_end.hqH_lt, hpopped'⟩,
    fun k hk => (hq2_pres k (by omega)).trans (hq1_pres k hk), by omega⟩

/-- Full BFS round specification for `unitMaxFlowCore`: establishes `MFBfsInv` at termination,
`qT - 1 ≤ 2 * m`, `memoryCost ≤ 5 + 30 * m`, and residual unreachability when `vis[t] ≠ round`. -/
theorem mfBfsLoop_spec {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : MFCtx} (hcm : MFCtxMatch G s t c) {F : Finset (Fin n × Fin n)}
    {round : ℕ} {st : Memory.State}
    (inv0 : MFBfsInv G s t c F round 0 1 st.mem) :
    let prog := boundedWhile (fun _ a => a.1 < a.2) mfBfsStep (c, round) c.n (0, 1)
    let res := (Memory.spec 0).clientResult st prog
    let st' := (Memory.spec 0).clientState st prog
    res.1 = res.2 ∧
    MFBfsInv G s t c F round res.1 res.2 st'.mem ∧
    res.2 - 1 ≤ 2 * (arcSet G).card ∧
    memoryCost prog st ≤ 5 + 30 * (arcSet G).card ∧
    (st'.mem (mfVisBase c + t.1) ≠ round → ¬ Relation.ReflTransGen (resRelFlow G F) s t) := by
  have hgen : ∀ (fuel : ℕ) (qH qT : ℕ) (s0 : Memory.State),
      MFBfsInv G s t c F round qH qT s0.mem → n - qH ≤ fuel →
      let prog := boundedWhile (fun _ a => a.1 < a.2) mfBfsStep (c, round) fuel (qH, qT)
      let res := (Memory.spec 0).clientResult s0 prog
      let s1 := (Memory.spec 0).clientState s0 prog
      res.1 = res.2 ∧ qT ≤ res.2 ∧
      MFBfsInv G s t c F round res.1 res.2 s1.mem ∧
      (∀ k < qT, s1.mem (mfQBase c + k) = s0.mem (mfQBase c + k)) ∧
      memoryCost prog s0 ≤
        ∑ k ∈ Finset.Ico qH res.2, (5 + 10 * mfDeg n s1.mem (s1.mem (mfQBase c + k))) := by
    intro fuel
    induction fuel with
    | zero =>
      intro qH qT s0 ha hfuel
      have h1 := ha.core.hqT_le; have h2 := ha.hqH_le
      dsimp only
      unfold boundedWhile; rw [clientResult_pure, clientState_pure, memoryCost_pure]
      exact ⟨by omega, le_rfl, ha, fun _ _ => rfl, Nat.zero_le _⟩
    | succ fuel ih =>
      intro qH qT s0 ha hfuel
      dsimp only
      unfold boundedWhile
      by_cases hlt : qH < qT
      · rw [ite_eq_left hlt, clientResult_bind, clientState_bind, memoryCost_bind']
        obtain ⟨hinc, hq_le, ha1, hq_pres1, hcost1⟩ := mfBfsStep_spec hcm ha hlt
        set a1 := (Memory.spec 0).clientResult s0 (mfBfsStep ((c, round), (qH, qT)))
        set s1 := (Memory.spec 0).clientState s0 (mfBfsStep ((c, round), (qH, qT)))
        have ha1' : MFBfsInv G s t c F round (qH + 1) a1.2 s1.mem := ha1
        obtain ⟨heq, hq_le2, ha_end, hq_pres2, hcost_tail⟩ :=
          ih (qH + 1) a1.2 s1 ha1' (by omega)
        have ha1_eq : (qH + 1, a1.2) = a1 := Prod.ext hinc.symm rfl
        rw [ha1_eq] at heq hq_le2 ha_end hq_pres2 hcost_tail
        set prog2 := boundedWhile (fun _ a => a.1 < a.2) mfBfsStep (c, round) fuel a1
        set res2 := (Memory.spec 0).clientResult s1 prog2
        set s2 := (Memory.spec 0).clientState s1 prog2
        have hqH_eq : s2.mem (mfQBase c + qH) = s0.mem (mfQBase c + qH) :=
          (hq_pres2 qH (by omega)).trans (hq_pres1 qH hlt)
        have hpre12 : ∀ a < mfVisBase c, s2.mem a = s0.mem a := fun a ha' =>
          (preservesAt_boundedWhile _ _ _ a (fun _ => preservesAt_mfBfsStep (Or.inl ha'))
            fuel a1 s1).trans (preservesAt_mfBfsStep (Or.inl ha') s0)
        have hdeg_eq : mfDeg n s2.mem (s2.mem (mfQBase c + qH)) =
            mfDeg n s0.mem (s0.mem (mfQBase c + qH)) := by
          have hu_lt := ha.core.hq_lt qH hlt
          have hsat := hcm.hsat
          rw [hqH_eq]; unfold mfDeg
          rw [hpre12 _ (by simp only [mfCtx_addrs, csrFwdOff_addr] at hu_lt ⊢; omega),
            hpre12 _ (by simp only [mfCtx_addrs, csrFwdOff_addr] at hu_lt ⊢; omega),
            hpre12 _ (by simp only [mfCtx_addrs, csrRev_addrs] at hu_lt ⊢; omega),
            hpre12 _ (by simp only [mfCtx_addrs, csrRev_addrs] at hu_lt ⊢; omega)]
        have hsum_split :
            ∑ k ∈ Finset.Ico qH res2.2, (5 + 10 * mfDeg n s2.mem (s2.mem (mfQBase c + k))) =
              (5 + 10 * mfDeg n s2.mem (s2.mem (mfQBase c + qH))) +
              ∑ k ∈ Finset.Ico (qH + 1) res2.2,
                (5 + 10 * mfDeg n s2.mem (s2.mem (mfQBase c + k))) :=
          Finset.sum_eq_sum_Ico_succ_bot (by omega) _
        refine ⟨heq, hq_le.trans hq_le2, ha_end,
          fun k hk => (hq_pres2 k (by omega)).trans (hq_pres1 k hk), ?_⟩
        rw [hsum_split, hdeg_eq]
        omega
      · rw [ite_eq_right hlt, clientResult_pure, clientState_pure, memoryCost_pure]
        have h2 := ha.hqH_le
        exact ⟨by omega, le_rfl, ha, fun _ _ => rfl, Nat.zero_le _⟩
  obtain ⟨heq, hq1_le, hinv_end, _, hcost_sum⟩ := hgen c.n 0 1 st inv0 (by rw [hcm.hn]; omega)
  set prog := boundedWhile (fun _ a => a.1 < a.2) mfBfsStep (c, round) c.n (0, 1)
  set res := (Memory.spec 0).clientResult st prog
  set st' := (Memory.spec 0).clientState st prog
  change res.1 = res.2 at heq
  change 1 ≤ res.2 at hq1_le
  change MFBfsInv G s t c F round res.1 res.2 st'.mem at hinv_end
  change memoryCost prog st ≤
    ∑ k ∈ Finset.Ico 0 res.2, (5 + 10 * mfDeg n st'.mem (st'.mem (mfQBase c + k))) at hcost_sum
  have hqT_bound : res.2 - 1 ≤ 2 * (arcSet G).card :=
    qT_sub_one_le_two_mul_m hinv_end.core.hcsr hinv_end.core.hq_lt
      hinv_end.core.hq_inj hinv_end.core.hq_deg
  have hsum_deg := sum_mfDeg_queue_le hinv_end.core.hcsr hinv_end.core.hq_lt hinv_end.core.hq_inj
  have hcost_le : memoryCost prog st ≤ 5 + 30 * (arcSet G).card := by
    have h1 : ∑ k ∈ Finset.Ico 0 res.2,
        (5 + 10 * mfDeg n st'.mem (st'.mem (mfQBase c + k))) =
        (5 + 10 * mfDeg n st'.mem (st'.mem (mfQBase c + 0))) +
        ∑ k ∈ Finset.Ico 1 res.2,
          (5 + 10 * mfDeg n st'.mem (st'.mem (mfQBase c + k))) :=
      Finset.sum_eq_sum_Ico_succ_bot hq1_le _
    have h2 : ∑ k ∈ Finset.Ico 1 res.2,
        (5 + 10 * mfDeg n st'.mem (st'.mem (mfQBase c + k))) ≤
        ∑ k ∈ Finset.Ico 1 res.2, (15 * mfDeg n st'.mem (st'.mem (mfQBase c + k))) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hd := hinv_end.core.hq_deg k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
      omega
    have h3 : (5 + 10 * mfDeg n st'.mem (st'.mem (mfQBase c + 0))) +
        ∑ k ∈ Finset.Ico 1 res.2, (15 * mfDeg n st'.mem (st'.mem (mfQBase c + k))) ≤
        5 + ∑ k ∈ Finset.Ico 0 res.2, (15 * mfDeg n st'.mem (st'.mem (mfQBase c + k))) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot hq1_le _, Nat.zero_add]; omega
    have h4 : ∑ k ∈ Finset.Ico 0 res.2, (15 * mfDeg n st'.mem (st'.mem (mfQBase c + k))) =
        15 * ∑ k ∈ Finset.range res.2, mfDeg n st'.mem (st'.mem (mfQBase c + k)) := by
      rw [Nat.Ico_zero_eq_range, ← Finset.mul_sum]
    omega
  have hnot_reach : st'.mem (mfVisBase c + t.1) ≠ round →
      ¬ Relation.ReflTransGen (resRelFlow G F) s t := by
    intro ht_ne hreach
    have hs_vis : st'.mem (mfVisBase c + s.1) = round :=
      (hinv_end.core.hq_iff s).mpr ⟨0, hinv_end.core.hqT_pos, hinv_end.core.hq0⟩
    have hclosed : ∀ v : Fin n, Relation.ReflTransGen (resRelFlow G F) s v →
        st'.mem (mfVisBase c + v.1) = round := by
      intro v hv
      induction hv with
      | refl => exact hs_vis
      | @tail a b _ hab ih =>
        obtain ⟨k, hk, hqk⟩ := (hinv_end.core.hq_iff a).mp ih
        exact hinv_end.hpopped k (heq.symm ▸ hk) b (by convert hab using 1; exact Fin.ext hqk)
    exact ht_ne (hclosed t hreach)
  exact ⟨heq, hinv_end, hqT_bound, hcost_le, hnot_reach⟩

end Papers.arxiv_2303_07290
