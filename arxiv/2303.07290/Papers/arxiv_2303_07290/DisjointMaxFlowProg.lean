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

public import Papers.arxiv_2303_07290.DisjointMaxFlowBfs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# CSR Unit-Capacity Max-Flow Augmentation, Concrete Corollary 4.11, and Theorem 1.2 (`thm:3`)

Completes the functional correctness and `O(m * (λ + 1) + 1)` memory-operation analysis of
`unitMaxFlowProg` on top of `DisjointMaxFlowBfs.lean`, and composes it with `sweepProg` via
`corollary_4_11_disjointGeneral_of_maxFlow` to obtain unconditional `Basis.exact` Word-RAM
formalizations of:

* **Corollary 4.11** (`corollary:disjointGeneral`, `main.tex:1040-1042`) —
  `corollary_4_11_disjointGeneral`: computes `ℓ = k_max` pairwise disjoint minimum `s`–`t` cuts in
  `O(m * (λ + 1) + 1)` Word-RAM instructions at word bound `disjointWordBound n m`.
* **Theorem 1.2** (`thm:3`, `main.tex:235-237`) — `theorem_1_2_disjoint_min_cuts`: solves
  `k`-Disjoint Minimum `s`–`t` Cuts for every `k ≤ k_max` in both `O(m * (λ + 1) + 1)` and
  `O((m + 1) ^ (4 / 3) + m * λ)` Word-RAM instructions under standard Lean axioms.

## Main results

* `Papers.arxiv_2303_07290.unitMaxFlowCore_spec`, `unitMaxFlowProg_spec`: exact maximum `0/1`
  flow output and `≤ 55 * (m * (λ + 1) + 1)` memory-operation bound.
* `Papers.arxiv_2303_07290.corollary_4_11_disjointGeneral`: concrete Corollary 4.11.
* `Papers.arxiv_2303_07290.theorem_1_2_disjoint_min_cuts`: Theorem 1.2 (`thm:3`).
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Part 1: Backtrace Path Augmentation (`mfAugLoop_spec`) -/

private theorem exists_csr_transport {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {satBase : ℕ} {P : Finset (Fin n × Fin n) → Prop} {s₁ s₂ : Memory.State}
    (heq : s₁ = s₂) (h : ∃ hcsr : CSRValid G s t s₁.mem, P (hcsr.flowSet satBase)) :
    ∃ hcsr : CSRValid G s t s₂.mem, P (hcsr.flowSet satBase) := by
  subst heq; exact h

private theorem mfParE_ne_of_lt {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : MFCtx} {F : Finset (Fin n × Fin n)} {round qT : ℕ} {mem : ℕ → ℕ}
    (core : MFBfsCore G s t c F round qT mem) {k₁ k₂ : ℕ}
    (hk₁_pos : 1 ≤ k₁) (hk₁_lt : k₁ < k₂) (hk₂_lt : k₂ < qT) :
    mem (mfParEBase c + mem (mfQBase c + k₁)) ≠ mem (mfParEBase c + mem (mfQBase c + k₂)) := by
  intro heq
  obtain ⟨kp₁, hkp₁_lt, _, he₁, hdir₁⟩ := core.hpar k₁ (by omega) hk₁_pos
  obtain ⟨kp₂, hkp₂_lt, _, he₂, hdir₂⟩ := core.hpar k₂ hk₂_lt (by omega)
  dsimp only at hdir₁ hdir₂
  have harc_eq : core.hcsr.arcAt ⟨mem (mfParEBase c + mem (mfQBase c + k₁)), he₁⟩ =
      core.hcsr.arcAt ⟨mem (mfParEBase c + mem (mfQBase c + k₂)), he₂⟩ := by
    congr 1; exact Fin.ext heq
  have hne1 : mem (mfQBase c + k₁) ≠ mem (mfQBase c + k₂) := fun h =>
    Nat.ne_of_lt hk₁_lt (core.hq_inj k₁ k₂ (by omega) hk₂_lt h)
  have hne2 : mem (mfQBase c + kp₁) ≠ mem (mfQBase c + k₂) := fun h =>
    Nat.ne_of_lt (by omega : kp₁ < k₂) (core.hq_inj kp₁ k₂ (by omega) hk₂_lt h)
  split_ifs at hdir₁ hdir₂
  · have h := hdir₁.1.symm.trans (harc_eq.trans hdir₂.1)
    exact hne1 (congrArg (fun p : Fin n × Fin n => p.2.1) h)
  · exact hdir₁.2 (harc_eq ▸ hdir₂.2)
  · exact hdir₂.2 (harc_eq ▸ hdir₁.2)
  · have h := hdir₁.1.symm.trans (harc_eq.trans hdir₂.1)
    exact hne1 (congrArg (fun p : Fin n × Fin n => p.1.1) h)

private structure MFAugInv {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : MFCtx) (F : Finset (Fin n × Fin n)) (round qT kt : ℕ)
    (mem0 : ℕ → ℕ) (core : MFBfsCore G s t c F round qT mem0)
    (step : ℕ) (cur : Fin n) (kcur : ℕ) (mem : ℕ → ℕ) : Prop where
  hkcur_lt : kcur < qT
  hstep_le : step + kcur ≤ kt
  hcur_eq : mem0 (mfQBase c + kcur) = cur.1
  houtside : ∀ a, (a < c.satBase ∨ c.satBase + (arcSet G).card ≤ a) → mem a = mem0 a
  hcsr : CSRValid G s t mem
  harc_eq : ∀ idx : Fin (arcSet G).card, hcsr.arcAt idx = core.hcsr.arcAt idx
  hnet : ∀ x : Fin n,
    unitNetOut (hcsr.flowSet c.satBase) x =
      unitNetOut F x + (if x = cur then 1 else 0) - (if x = t then 1 else 0)
  hsat_orig : ∀ k (_hk : k < qT), 1 ≤ k → k ≤ kcur →
    let e := mem0 (mfParEBase c + mem0 (mfQBase c + k))
    (mem (c.satBase + e) ≠ 0 ↔ mem0 (c.satBase + e) ≠ 0)

private theorem mfAugStep_preserves {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : MFCtx} (hcm : MFCtxMatch G s t c) {F : Finset (Fin n × Fin n)}
    {round qT kt step kcur : ℕ} {cur : Fin n} {mem0 : ℕ → ℕ}
    {core : MFBfsCore G s t c F round qT mem0} {st : Memory.State}
    (hkt_lt : kt < qT) (hkcur_pos : 1 ≤ kcur)
    (inv : MFAugInv G s t c F round qT kt mem0 core step cur kcur st.mem) :
    let d := (c, ((step, 1), cur.1))
    let res := (Memory.spec 0).clientResult st (mfAugStep d)
    let st' := (Memory.spec 0).clientState st (mfAugStep d)
    ∃ kp < kcur, ∃ p : Fin n,
      res.1.1 = step + 1 ∧ res.2 = p.1 ∧
      (res.1.2 = if kp = 0 then 0 else 1) ∧
      MFAugInv G s t c F round qT kt mem0 core (step + 1) p kp st'.mem := by
  dsimp only
  set m := (arcSet G).card
  obtain ⟨kp, hkp_lt, hpV, he_lt, hdir_spec⟩ := core.hpar kcur inv.hkcur_lt hkcur_pos
  dsimp only at hpV he_lt hdir_spec
  set p : Fin n := ⟨mem0 (mfQBase c + kp), core.hq_lt kp (lt_trans hkp_lt inv.hkcur_lt)⟩
  set e : ℕ := mem0 (mfParEBase c + cur.1)
  have he_lt' : e < m := by dsimp only [e]; rw [← inv.hcur_eq]; exact he_lt
  have hcur_lt : cur.1 < c.n := hcm.hn ▸ cur.2
  have hn := hcm.hn; have hm := hcm.hm
  have hout_parV : st.mem (mfParVBase c + cur.1) = p.1 := by
    have := inv.houtside (mfParVBase c + cur.1) (Or.inr (by simp only [mfCtx_addrs]; omega))
    rw [this, ← inv.hcur_eq]; exact hpV
  have hout_parE : st.mem (mfParEBase c + cur.1) = e :=
    inv.houtside (mfParEBase c + cur.1) (Or.inr (by simp only [mfCtx_addrs]; omega))
  have hout_parDir : st.mem (mfParDirBase c + cur.1) = mem0 (mfParDirBase c + cur.1) :=
    inv.houtside (mfParDirBase c + cur.1) (Or.inr (by simp only [mfCtx_addrs]; omega))
  have horig_e : st.mem (c.satBase + e) ≠ 0 ↔ mem0 (c.satBase + e) ≠ 0 := by
    have h := inv.hsat_orig kcur inv.hkcur_lt hkcur_pos le_rfl
    dsimp only at h; rw [inv.hcur_eq] at h; exact h
  have hmemF0 : core.hcsr.arcAt ⟨e, he_lt'⟩ ∈ F ↔ mem0 (c.satBase + e) ≠ 0 := by
    have hf := core.hflow
    simpa [hf] using core.hcsr.mem_flowSet_iff c.satBase ⟨e, he_lt'⟩
  have hmemF' : inv.hcsr.arcAt ⟨e, he_lt'⟩ ∈ inv.hcsr.flowSet c.satBase ↔
      st.mem (c.satBase + e) ≠ 0 := inv.hcsr.mem_flowSet_iff c.satBase ⟨e, he_lt'⟩
  have hstep_lt : step + 1 < c.n := by
    have := inv.hstep_le; have := core.hqT_le; omega
  have hp_ne_s_iff : p.1 ≠ c.s ↔ kp ≠ 0 := by
    rw [hcm.hs, ← core.hq0]
    constructor
    · intro hne h0; subst h0; exact hne rfl
    · intro hne heq
      exact hne (core.hq_inj kp 0 (lt_trans hkp_lt inv.hkcur_lt) core.hqT_pos heq)
  have hnext_iff : (step + 1 < c.n ∧ p.1 ≠ c.s) ↔ kp ≠ 0 :=
    ⟨fun h => hp_ne_s_iff.mp h.2, fun h => ⟨hstep_lt, hp_ne_s_iff.mpr h⟩⟩
  have harc_cur : inv.hcsr.arcAt ⟨e, he_lt'⟩ =
      core.hcsr.arcAt ⟨mem0 (mfParEBase c + mem0 (mfQBase c + kcur)), he_lt⟩ := by
    rw [inv.harc_eq]; congr 1; exact Fin.ext (by dsimp only [e]; rw [inv.hcur_eq])
  have hcur_fin : (⟨mem0 (mfQBase c + kcur), core.hq_lt kcur inv.hkcur_lt⟩ : Fin n) = cur :=
    Fin.ext inv.hcur_eq
  obtain ⟨hres_aug, hst_aug⟩ :=
    mfAugStep_of_valid (c := c) (step := step) (act := 1) (cur := cur.1) (st := st)
      hcur_lt (by rw [hout_parE, hm]; exact he_lt')
  rw [hout_parV] at hres_aug
  rw [hout_parE, hout_parDir] at hst_aug
  rw [hres_aug, hst_aug]
  have hupdate_common : ∀ (val : ℕ),
      let mem' := Function.update st.mem (c.satBase + e) val
      (∀ a, (a < c.satBase ∨ c.satBase + m ≤ a) → mem' a = mem0 a) ∧
      (∃ hcsr' : CSRValid G s t mem',
        (∀ idx : Fin m, hcsr'.arcAt idx = core.hcsr.arcAt idx) ∧
        hcsr'.flowSet c.satBase =
          if val ≠ 0 then insert (inv.hcsr.arcAt ⟨e, he_lt'⟩) (inv.hcsr.flowSet c.satBase)
          else (inv.hcsr.flowSet c.satBase).erase (inv.hcsr.arcAt ⟨e, he_lt'⟩)) ∧
      (∀ k (_hk : k < qT), 1 ≤ k → k ≤ kp →
        let ek := mem0 (mfParEBase c + mem0 (mfQBase c + k))
        (mem' (c.satBase + ek) ≠ 0 ↔ mem0 (c.satBase + ek) ≠ 0)) := by
    intro val
    dsimp only
    have hout' : ∀ a, (a < c.satBase ∨ c.satBase + m ≤ a) →
        Function.update st.mem (c.satBase + e) val a = mem0 a := fun a ha => by
      rw [Function.update_of_ne (by omega)]; exact inv.houtside a ha
    have hsat_ge := hcm.hsat
    have hflow' :=
      inv.hcsr.flowSet_update_sat (val := val) (by omega : 7 + 2 * n + 3 * m ≤ c.satBase)
        ⟨e, he_lt'⟩
    dsimp only at hflow'
    set hcsr' : CSRValid G s t (Function.update st.mem (c.satBase + e) val) :=
      inv.hcsr.of_mem_eq fun a _ ha => Function.update_of_ne (by omega) _ _
    have harc' : ∀ idx : Fin m, hcsr'.arcAt idx = core.hcsr.arcAt idx := fun idx => by
      refine (Prod.ext (Fin.ext ?_) (Fin.ext ?_)).trans (inv.harc_eq idx)
      · exact Function.update_of_ne (by simp only [csrArc_addrs]; omega) _ _
      · exact Function.update_of_ne (by simp only [csrArc_addrs]; omega) _ _
    refine ⟨hout', ⟨hcsr', harc', hflow'⟩, ?_⟩
    intro k hk hk1 hkkp
    have hne : mem0 (mfParEBase c + mem0 (mfQBase c + k)) ≠ e := by
      dsimp only [e]; rw [← inv.hcur_eq]
      exact mfParE_ne_of_lt core hk1 (by omega) inv.hkcur_lt
    rw [Function.update_of_ne (by omega)]
    exact inv.hsat_orig k hk hk1 (by omega)
  by_cases hdir : mem0 (mfParDirBase c + cur.1) ≠ 0
  · have hdir' : mem0 (mfParDirBase c + mem0 (mfQBase c + kcur)) ≠ 0 := by
      rw [inv.hcur_eq]; exact hdir
    rw [ite_eq_left hdir'] at hdir_spec
    obtain ⟨harc_pu, hnotF0⟩ := hdir_spec
    rw [hcur_fin] at harc_pu
    have harc_eq_pu : inv.hcsr.arcAt ⟨e, he_lt'⟩ = (p, cur) := harc_cur.trans harc_pu
    have hnotF' : (p, cur) ∉ inv.hcsr.flowSet c.satBase := by
      rw [← harc_eq_pu, hmemF', horig_e, ← hmemF0]
      intro hmem; apply hnotF0
      convert hmem using 1; congr 1; exact Fin.ext (by dsimp only [e]; rw [inv.hcur_eq])
    obtain ⟨hout', ⟨hcsr', harc', hflow'⟩, hsat'⟩ := hupdate_common 1
    rw [ite_eq_left (by omega : (1 : ℕ) ≠ 0), harc_eq_pu] at hflow'
    rw [ite_eq_left hdir]
    by_cases hkp0 : kp = 0
    · have hnf : ¬ (step + 1 < c.n ∧ p.1 ≠ c.s) := fun h => hnext_iff.mp h hkp0
      rw [ite_eq_right hnf]
      dsimp only
      refine ⟨kp, hkp_lt, p, rfl, rfl, by simp [hkp0], ?_⟩
      refine ⟨lt_trans hkp_lt inv.hkcur_lt, by have := inv.hstep_le; omega, rfl, hout',
        hcsr', harc', ?_, hsat'⟩
      intro x; rw [hflow', unitNetOut_insert hnotF' x, inv.hnet x]
      split_ifs <;> omega
    · have hf : step + 1 < c.n ∧ p.1 ≠ c.s := hnext_iff.mpr hkp0
      rw [ite_eq_left hf]
      dsimp only
      refine ⟨kp, hkp_lt, p, rfl, rfl, by simp [hkp0], ?_⟩
      refine ⟨lt_trans hkp_lt inv.hkcur_lt, by have := inv.hstep_le; omega, rfl, hout',
        hcsr', harc', ?_, hsat'⟩
      intro x; rw [hflow', unitNetOut_insert hnotF' x, inv.hnet x]
      split_ifs <;> omega
  · have hdir' : ¬ mem0 (mfParDirBase c + mem0 (mfQBase c + kcur)) ≠ 0 := by
      rw [inv.hcur_eq]; exact hdir
    rw [ite_eq_right hdir'] at hdir_spec
    obtain ⟨harc_up, hinF0⟩ := hdir_spec
    rw [hcur_fin] at harc_up
    have harc_eq_up : inv.hcsr.arcAt ⟨e, he_lt'⟩ = (cur, p) := harc_cur.trans harc_up
    have hinF' : (cur, p) ∈ inv.hcsr.flowSet c.satBase := by
      rw [← harc_eq_up, hmemF', horig_e, ← hmemF0]
      convert hinF0 using 1; congr 1; exact Fin.ext (by dsimp only [e]; rw [inv.hcur_eq])
    obtain ⟨hout', ⟨hcsr', harc', hflow'⟩, hsat'⟩ := hupdate_common 0
    rw [ite_eq_right (not_not.mpr rfl), harc_eq_up] at hflow'
    rw [ite_eq_right hdir]
    by_cases hkp0 : kp = 0
    · have hnf : ¬ (step + 1 < c.n ∧ p.1 ≠ c.s) := fun h => hnext_iff.mp h hkp0
      rw [ite_eq_right hnf]
      dsimp only
      refine ⟨kp, hkp_lt, p, rfl, rfl, by simp [hkp0], ?_⟩
      refine ⟨lt_trans hkp_lt inv.hkcur_lt, by have := inv.hstep_le; omega, rfl, hout',
        hcsr', harc', ?_, hsat'⟩
      intro x; rw [hflow', unitNetOut_erase hinF' x, inv.hnet x]
      split_ifs <;> omega
    · have hf : step + 1 < c.n ∧ p.1 ≠ c.s := hnext_iff.mpr hkp0
      rw [ite_eq_left hf]
      dsimp only
      refine ⟨kp, hkp_lt, p, rfl, rfl, by simp [hkp0], ?_⟩
      refine ⟨lt_trans hkp_lt inv.hkcur_lt, by have := inv.hstep_le; omega, rfl, hout',
        hcsr', harc', ?_, hsat'⟩
      intro x; rw [hflow', unitNetOut_erase hinF' x, inv.hnet x]
      split_ifs <;> omega

private theorem mfAugLoop_spec {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} (hst : s ≠ t) {c : MFCtx} (hcm : MFCtxMatch G s t c)
    {F : Finset (Fin n × Fin n)} (hF : IsUnitFlow G s t F) {round qT : ℕ} {st : Memory.State}
    (core : MFBfsCore G s t c F round qT st.mem) (ht_vis : st.mem (mfVisBase c + t.1) = round) :
    let st' := (Memory.spec 0).clientState st (mfAugLoop c)
    memoryCost (mfAugLoop c) st ≤ 5 * (qT - 1) ∧
    (∀ a, (a < c.satBase ∨ c.satBase + (arcSet G).card ≤ a) → st'.mem a = st.mem a) ∧
    ∃ hcsr' : CSRValid G s t st'.mem,
      IsUnitFlow G s t (hcsr'.flowSet c.satBase) ∧
      unitFlowVal (hcsr'.flowSet c.satBase) s = unitFlowVal F s + 1 := by
  dsimp only
  obtain ⟨kt, hkt_lt, hqkt⟩ := (core.hq_iff t).mp ht_vis
  have hkt_pos : 1 ≤ kt := by
    by_contra h0
    have hkt0 : kt = 0 := by omega
    subst hkt0
    exact hst (Fin.ext (core.hq0.symm.trans hqkt))
  have hgen : ∀ (fuel : ℕ) (step kcur : ℕ) (cur : Fin n) (s_in : Memory.State),
      1 ≤ kcur → kcur ≤ fuel →
      MFAugInv G s t c F round qT kt st.mem core step cur kcur s_in.mem →
      let prog := boundedWhile (fun _ a => a.1.2 ≠ 0) mfAugStep c fuel ((step, 1), cur.1)
      let s_out := (Memory.spec 0).clientState s_in prog
      memoryCost prog s_in ≤ 5 * kcur ∧
      (∀ a, (a < c.satBase ∨ c.satBase + (arcSet G).card ≤ a) → s_out.mem a = st.mem a) ∧
      ∃ hcsr' : CSRValid G s t s_out.mem,
        IsUnitFlow G s t (hcsr'.flowSet c.satBase) ∧
        unitFlowVal (hcsr'.flowSet c.satBase) s = unitFlowVal F s + 1 := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ h1 h2 _; omega
    | succ fuel ih =>
      intro step kcur cur s_in hk1 hk_le hinv
      dsimp only
      set a1 := (Memory.spec 0).clientResult s_in (mfAugStep (c, ((step, 1), cur.1)))
      set s1 := (Memory.spec 0).clientState s_in (mfAugStep (c, ((step, 1), cur.1)))
      have hst_step :
          (Memory.spec 0).clientState s_in
            (boundedWhile (fun _ a => a.1.2 ≠ 0) mfAugStep c (fuel + 1) ((step, 1), cur.1)) =
          (Memory.spec 0).clientState s1
            (boundedWhile (fun _ a => a.1.2 ≠ 0) mfAugStep c fuel a1) := by
        conv_lhs => unfold boundedWhile
        rw [ite_eq_left (by omega : (1 : ℕ) ≠ 0), clientState_bind]
      have hmc_step :
          memoryCost
            (boundedWhile (fun _ a => a.1.2 ≠ 0) mfAugStep c (fuel + 1) ((step, 1), cur.1)) s_in =
          memoryCost (mfAugStep (c, ((step, 1), cur.1))) s_in +
          memoryCost (boundedWhile (fun _ a => a.1.2 ≠ 0) mfAugStep c fuel a1) s1 := by
        conv_lhs => unfold boundedWhile
        rw [ite_eq_left (by omega : (1 : ℕ) ≠ 0), memoryCost_bind']
      obtain ⟨kp, hkp_lt, p, hstep1, hp1, hact1, hinv1⟩ :=
        mfAugStep_preserves hcm hkt_lt hk1 hinv
      have hcost1 := memoryCost_mfAugStep_le (c, ((step, 1), cur.1)) s_in
      rw [hmc_step]
      have htail :
          memoryCost (boundedWhile (fun _ a => a.1.2 ≠ 0) mfAugStep c fuel a1) s1 ≤ 5 * kp ∧
          (∀ a, (a < c.satBase ∨ c.satBase + (arcSet G).card ≤ a) →
            ((Memory.spec 0).clientState s1
              (boundedWhile (fun _ a => a.1.2 ≠ 0) mfAugStep c fuel a1)).mem a = st.mem a) ∧
          ∃ hcsr' : CSRValid G s t
              ((Memory.spec 0).clientState s1
                (boundedWhile (fun _ a => a.1.2 ≠ 0) mfAugStep c fuel a1)).mem,
            IsUnitFlow G s t (hcsr'.flowSet c.satBase) ∧
            unitFlowVal (hcsr'.flowSet c.satBase) s = unitFlowVal F s + 1 := by
        by_cases hkp0 : kp = 0
        · have ha0 : a1.1.2 = 0 := by rw [hact1, ite_eq_left hkp0]
          have hexit : ∀ (f : ℕ),
              (Memory.spec 0).clientState s1
                (boundedWhile (fun _ a => a.1.2 ≠ 0) mfAugStep c f a1) = s1 ∧
              memoryCost (boundedWhile (fun _ a => a.1.2 ≠ 0) mfAugStep c f a1) s1 = 0 := by
            intro f; cases f with
            | zero => unfold boundedWhile; rw [clientState_pure, memoryCost_pure]; exact ⟨rfl, rfl⟩
            | succ f =>
              unfold boundedWhile
              rw [ite_eq_right (not_not.mpr ha0), clientState_pure, memoryCost_pure]
              exact ⟨rfl, rfl⟩
          obtain ⟨hs_eq, hc_eq⟩ := hexit fuel
          have hp_s : p = s := by
            apply Fin.ext; rw [← hinv1.hcur_eq, hkp0, core.hq0]
          have h1_res : ∃ hcsr' : CSRValid G s t s1.mem,
              IsUnitFlow G s t (hcsr'.flowSet c.satBase) ∧
              unitFlowVal (hcsr'.flowSet c.satBase) s = unitFlowVal F s + 1 := by
            refine ⟨hinv1.hcsr, ?_, ?_⟩
            · refine isUnitFlow_iff.mpr ⟨hinv1.hcsr.flowSet_subset_arcSet _, fun v hvs hvt => ?_⟩
              rw [hinv1.hnet v, hp_s, ite_eq_right hvs, ite_eq_right hvt, hF.conserve hvs hvt]
              omega
            · rw [unitFlowVal_eq_unitNetOut, unitFlowVal_eq_unitNetOut, hinv1.hnet s, hp_s,
                ite_eq_left rfl, ite_eq_right hst]
              omega
          exact ⟨by omega, fun a ha => by rw [hs_eq]; exact hinv1.houtside a ha,
            exists_csr_transport
              (P := fun F' => IsUnitFlow G s t F' ∧ unitFlowVal F' s = unitFlowVal F s + 1)
              hs_eq.symm h1_res⟩
        · have ha1 : a1.1.2 = 1 := by rw [hact1, ite_eq_right hkp0]
          have ha1_eq : a1 = ((step + 1, 1), p.1) := Prod.ext (Prod.ext hstep1 ha1) hp1
          rw [ha1_eq]
          exact ih (step + 1) kp p s1 (by omega) (by omega) hinv1
      obtain ⟨hct, hout, hex⟩ := htail
      exact ⟨by omega, fun a ha => by rw [hst_step]; exact hout a ha,
        exists_csr_transport
          (P := fun F' => IsUnitFlow G s t F' ∧ unitFlowVal F' s = unitFlowVal F s + 1)
          hst_step.symm hex⟩
  have hinv0 : MFAugInv G s t c F round qT kt st.mem core 0 t kt st.mem :=
    { hkcur_lt := hkt_lt
      hstep_le := by omega
      hcur_eq := hqkt
      houtside := fun _ _ => rfl
      hcsr := core.hcsr
      harc_eq := fun _ => rfl
      hnet := fun x => by rw [core.hflow]; split_ifs <;> omega
      hsat_orig := fun _ _ _ _ => Iff.rfl }
  have hts : c.t ≠ c.s := by rw [hcm.hs, hcm.ht]; intro h; exact hst (Fin.ext h.symm)
  have hloop_eq : mfAugLoop c =
      boundedWhile (fun _ a => a.1.2 ≠ 0) mfAugStep c c.n ((0, 1), t.1) := by
    rw [mfAugLoop_of_ne hts, hcm.ht]
  obtain ⟨hcost, hout, hcsr', hF', hval'⟩ :=
    hgen c.n 0 kt t st hkt_pos (by rw [hcm.hn]; have := core.hqT_le; omega) hinv0
  rw [hloop_eq]
  exact ⟨by omega, hout, hcsr', hF', hval'⟩

/-! ### Part 2: Outer Loop Specification, `unitMaxFlowProg_spec`, Corollary 4.11, and Theorem 1.2 -/

private theorem minCutSize_le_card_arcSet {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    {s t : Fin n} (hst : s ≠ t) : minCutSize G s t ≤ (arcSet G).card := by
  have hcut : IsSTCut G s t (G.outArcs {s}) :=
    isSTCut_outArcs G (Finset.mem_singleton_self s) (by simp [hst.symm])
  have hsub : G.outArcs {s} ⊆ arcSet G := fun e he =>
    mem_arcSet.mpr (Digraph.mem_outArcs.mp he).2.2
  exact (minCutSize_le_card hcut).trans (Finset.card_le_card hsub)

private theorem mfOuterStep_spec {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} (hst : s ≠ t) {c : MFCtx} (hcm : MFCtxMatch G s t c)
    {F : Finset (Fin n × Fin n)} (hF : IsUnitFlow G s t F) {round : ℕ} {st : Memory.State}
    (hround : 1 ≤ round) (hval : unitFlowVal F s = (round - 1 : ℕ))
    (hcsr : CSRValid G s t st.mem) (hflow : hcsr.flowSet c.satBase = F)
    (hvis_lt : ∀ v : Fin n, st.mem (mfVisBase c + v.1) < round) :
    let res := (Memory.spec 0).clientResult st (mfOuterStep (c, (round, 1)))
    let st' := (Memory.spec 0).clientState st (mfOuterStep (c, (round, 1)))
    memoryCost (mfOuterStep (c, (round, 1))) st ≤ 40 * (arcSet G).card + 9 ∧
    (∀ a < c.satBase, st'.mem a = st.mem a) ∧
    (∀ a, c.satBase + c.m + 5 * c.n + 1 ≤ a → st'.mem a = st.mem a) ∧
    ∃ hcsr' : CSRValid G s t st'.mem,
      (∀ v : Fin n, st'.mem (mfVisBase c + v.1) ≤ round) ∧
      if res.2 ≠ 0 then
        res.1 = round + 1 ∧ res.2 = 1 ∧
        IsUnitFlow G s t (hcsr'.flowSet c.satBase) ∧
        unitFlowVal (hcsr'.flowSet c.satBase) s = (round : ℤ)
      else
        res.2 = 0 ∧ IsMaxUnitFlow G s t (hcsr'.flowSet c.satBase) := by
  dsimp only
  set m := (arcSet G).card
  have hst_lt : c.s < c.n ∧ c.t < c.n := ⟨hcm.hs ▸ hcm.hn ▸ s.2, hcm.ht ▸ hcm.hn ▸ t.2⟩
  have hn := hcm.hn; have hm := hcm.hm; have hsat := hcm.hsat
  set mem0 := Function.update (Function.update st.mem (mfVisBase c + s.1) round) (mfQBase c) s.1
  set st0 : Memory.State := ⟨mem0, st.frontier⟩
  have hpre0 : ∀ a < mfVisBase c, mem0 a = st.mem a := fun a ha => by
    dsimp only [mem0] at ha ⊢; simp only [mfCtx_addrs] at ha ⊢
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hcsr0 : CSRValid G s t mem0 :=
    hcsr.of_mem_eq fun a ha1 ha2 => hpre0 a (by simp only [mfCtx_addrs]; omega)
  have harc0 : ∀ idx : Fin m, hcsr0.arcAt idx = hcsr.arcAt idx := fun idx => by
    apply Prod.ext <;> apply Fin.ext
    · exact hpre0 _ (by simp only [mfCtx_addrs, csrArc_addrs]; omega)
    · exact hpre0 _ (by simp only [mfCtx_addrs, csrArc_addrs]; omega)
  have hflow0 : hcsr0.flowSet c.satBase = F :=
    (hcsr.flowSet_congr hcsr0 c.satBase harc0
      fun idx hidx => hpre0 _ (by simp only [mfCtx_addrs]; omega)).trans hflow
  have hvis0_eq : ∀ v : Fin n,
      mem0 (mfVisBase c + v.1) = if v = s then round else st.mem (mfVisBase c + v.1) := fun v => by
    dsimp only [mem0]; simp only [mfCtx_addrs]
    have hv := v.2; have hs := s.2
    rw [Function.update_of_ne (by omega)]
    by_cases hvs : v = s
    · subst hvs; rw [ite_eq_left rfl, Function.update_self]
    · rw [ite_eq_right hvs, Function.update_of_ne (by intro h; exact hvs (Fin.ext (by omega)))]
  have hq0_eq : mem0 (mfQBase c + 0) = s.1 := by
    dsimp only [mem0]; rw [Nat.add_zero, Function.update_self]
  have hcore0 : MFBfsCore G s t c F round 1 mem0 :=
    { hround := hround
      hcsr := hcsr0
      hflow := hflow0
      hvis_le := fun v => by
        rw [hvis0_eq v]; by_cases hvs : v = s
        · rw [ite_eq_left hvs]
        · rw [ite_eq_right hvs]; exact (hvis_lt v).le
      hqT_pos := le_rfl
      hqT_le := Nat.succ_le_of_lt (Nat.zero_lt_of_lt s.2)
      hq0 := hq0_eq
      hq_lt := fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0; rw [hq0_eq]; exact s.2
      hq_inj := fun k₁ k₂ h₁ h₂ _ => by omega
      hq_deg := fun k hk1 hk => by omega
      hq_iff := fun v => by
        rw [hvis0_eq v]
        by_cases hvs : v = s
        · subst hvs; simp only [↓reduceIte, true_iff]; exact ⟨0, Nat.zero_lt_one, hq0_eq⟩
        · rw [ite_eq_right hvs]
          constructor
          · intro heq; exact absurd heq (Nat.ne_of_lt (hvis_lt v))
          · rintro ⟨k, hk, hqk⟩
            have hk0 : k = 0 := by omega
            subst hk0; rw [hq0_eq] at hqk; exact absurd (Fin.ext hqk.symm) hvs
      hpar := fun k hk hk1 => by omega }
  have hinv0 : MFBfsInv G s t c F round 0 1 st0.mem :=
    ⟨hcore0, Nat.zero_le 1, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  set bfsProg := boundedWhile (fun _ a => a.1 < a.2) mfBfsStep (c, round) c.n (0, 1)
  set rBfs := (Memory.spec 0).clientResult st0 bfsProg
  set st1 := (Memory.spec 0).clientState st0 bfsProg
  obtain ⟨_, hinv1, hqT_le, hcost_bfs, hnot_reach⟩ := mfBfsLoop_spec hcm hinv0
  change MFBfsInv G s t c F round rBfs.1 rBfs.2 st1.mem at hinv1
  change rBfs.2 - 1 ≤ 2 * m at hqT_le
  change memoryCost bfsProg st0 ≤ 5 + 30 * m at hcost_bfs
  change st1.mem (mfVisBase c + t.1) ≠ round →
    ¬ Relation.ReflTransGen (resRelFlow G F) s t at hnot_reach
  have hst0_eq :
      (⟨Function.update (Function.update st.mem (mfVisBase c + c.s) round) (mfQBase c) c.s,
        st.frontier⟩ : Memory.State) = st0 := by
    rw [hcm.hs]
  have hpres_lo : ∀ a < c.satBase,
      ((Memory.spec 0).clientState st (mfOuterStep (c, (round, 1)))).mem a = st.mem a :=
    fun a ha => preservesAt_mfOuterStep (Or.inl ha) st
  have hpres_hi : ∀ a, c.satBase + c.m + 5 * c.n + 1 ≤ a →
      ((Memory.spec 0).clientState st (mfOuterStep (c, (round, 1)))).mem a = st.mem a :=
    fun a ha => preservesAt_mfOuterStep (Or.inr ha) st
  obtain ⟨hcost_head, houter_aug, houter_stop⟩ :=
    mfOuterStep_eval (c := c) (r := round) (act := 1) (st := st) hst_lt
  rw [hst0_eq, hcm.ht] at hcost_head houter_aug houter_stop
  change memoryCost (mfOuterStep (c, (round, 1))) st =
    4 + memoryCost bfsProg st0 +
      (if st1.mem (mfVisBase c + t.1) = round then memoryCost (mfAugLoop c) st1 else 0)
    at hcost_head
  by_cases hvt : st1.mem (mfVisBase c + t.1) = round
  · obtain ⟨hcost_aug, hout_aug, hcsr2, hF2, hval2⟩ :=
      mfAugLoop_spec hst hcm hF hinv1.core hvt
    have hval2_eq : unitFlowVal (hcsr2.flowSet c.satBase) s = (round : ℤ) := by
      rw [hval2, hval]; omega
    have hround_le_m : round ≤ m := by
      have h1 := unitFlowVal_le_minCutSize hst hF2
      have h2 := minCutSize_le_card_arcSet G hst
      rw [hval2_eq] at h1
      omega
    have hlt_m1 : round < c.m + 1 := by rw [hm]; omega
    obtain ⟨hres_eq, hst_eq⟩ := houter_aug hvt hlt_m1
    rw [hcost_head, ite_eq_left hvt]
    refine ⟨by omega, hpres_lo, hpres_hi, ?_⟩
    rw [hres_eq, hst_eq]
    refine ⟨hcsr2, fun v => ?_, ?_⟩
    · rw [hout_aug (mfVisBase c + v.1) (Or.inr (by simp only [mfCtx_addrs]; omega))]
      exact hinv1.core.hvis_le v
    · dsimp only
      rw [ite_eq_left (by omega : (1 : ℕ) ≠ 0)]
      exact ⟨rfl, rfl, hF2, hval2_eq⟩
  · have hmax : IsMaxUnitFlow G s t F := isMaxUnitFlow_of_not_resReach hst hF (hnot_reach hvt)
    obtain ⟨hres_eq, hst_eq⟩ := houter_stop hvt
    rw [hcost_head, ite_eq_right hvt]
    refine ⟨by omega, hpres_lo, hpres_hi, ?_⟩
    rw [hres_eq, hst_eq]
    refine ⟨hinv1.core.hcsr, hinv1.core.hvis_le, ?_⟩
    dsimp only
    rw [ite_eq_right (not_not.mpr rfl)]
    exact ⟨rfl, by rw [hinv1.core.hflow]; exact hmax⟩

/-- Exact functional correctness and `O(m * (λ + 1) + 1)` memory-operation bound for
`unitMaxFlowCore`. -/
theorem unitMaxFlowCore_spec {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} (hst : s ≠ t) {c : MFCtx} (hcm : MFCtxMatch G s t c) {st : Memory.State}
    (hcsr : CSRValid G s t st.mem)
    (hsat0 : ∀ e < (arcSet G).card, st.mem (c.satBase + e) = 0)
    (hvis0 : ∀ v : Fin n, st.mem (mfVisBase c + v.1) = 0) :
    let st' := (Memory.spec 0).clientState st (unitMaxFlowCore c)
    (Memory.spec 0).clientResult st (unitMaxFlowCore c) = c.satBase ∧
    memoryCost (unitMaxFlowCore c) st ≤ (40 * (arcSet G).card + 9) * (minCutSize G s t + 1) ∧
    (∀ a < c.satBase, st'.mem a = st.mem a) ∧
    (∀ a, c.satBase + c.m + 5 * c.n + 1 ≤ a → st'.mem a = st.mem a) ∧
    ∃ hcsr' : CSRValid G s t st'.mem, IsMaxUnitFlow G s t (hcsr'.flowSet c.satBase) := by
  dsimp only
  set m := (arcSet G).card
  set lam := minCutSize G s t
  have hloop : ∀ (fuel : ℕ) (r : ℕ) (s_in : Memory.State) (hcsr_in : CSRValid G s t s_in.mem),
      1 ≤ r → r ≤ lam + 1 → lam + 2 - r ≤ fuel →
      IsUnitFlow G s t (hcsr_in.flowSet c.satBase) →
      unitFlowVal (hcsr_in.flowSet c.satBase) s = (r - 1 : ℕ) →
      (∀ v : Fin n, s_in.mem (mfVisBase c + v.1) < r) →
      let prog := boundedWhile (fun _ a => a.2 ≠ 0) mfOuterStep c fuel (r, 1)
      let s_out := (Memory.spec 0).clientState s_in prog
      memoryCost prog s_in ≤ (40 * m + 9) * (lam + 2 - r) ∧
      ∃ hcsr' : CSRValid G s t s_out.mem, IsMaxUnitFlow G s t (hcsr'.flowSet c.satBase) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ hr_le hfuel _ _ _; omega
    | succ fuel ih =>
      intro r s_in hcsr_in hr1 hr_le hfuel hF_in hval_in hvis_in
      dsimp only
      set a1 := (Memory.spec 0).clientResult s_in (mfOuterStep (c, (r, 1)))
      set s1 := (Memory.spec 0).clientState s_in (mfOuterStep (c, (r, 1)))
      have hst_step :
          (Memory.spec 0).clientState s_in
            (boundedWhile (fun _ a => a.2 ≠ 0) mfOuterStep c (fuel + 1) (r, 1)) =
          (Memory.spec 0).clientState s1
            (boundedWhile (fun _ a => a.2 ≠ 0) mfOuterStep c fuel a1) := by
        conv_lhs => unfold boundedWhile
        rw [ite_eq_left (by omega : (1 : ℕ) ≠ 0), clientState_bind]
      have hmc_step :
          memoryCost
            (boundedWhile (fun _ a => a.2 ≠ 0) mfOuterStep c (fuel + 1) (r, 1)) s_in =
          memoryCost (mfOuterStep (c, (r, 1))) s_in +
          memoryCost (boundedWhile (fun _ a => a.2 ≠ 0) mfOuterStep c fuel a1) s1 := by
        conv_lhs => unfold boundedWhile
        rw [ite_eq_left (by omega : (1 : ℕ) ≠ 0), memoryCost_bind']
      obtain ⟨hcost1, _, _, hcsr1, hvis1, hbranch⟩ :=
        mfOuterStep_spec hst hcm hF_in hr1 hval_in hcsr_in rfl hvis_in
      rw [hmc_step]
      have htail :
          memoryCost (mfOuterStep (c, (r, 1))) s_in +
            memoryCost (boundedWhile (fun _ a => a.2 ≠ 0) mfOuterStep c fuel a1) s1 ≤
            (40 * m + 9) * (lam + 2 - r) ∧
          ∃ hcsr' : CSRValid G s t
              ((Memory.spec 0).clientState s1
                (boundedWhile (fun _ a => a.2 ≠ 0) mfOuterStep c fuel a1)).mem,
            IsMaxUnitFlow G s t (hcsr'.flowSet c.satBase) := by
        by_cases hact : a1.2 ≠ 0
        · rw [ite_eq_left hact] at hbranch
          obtain ⟨hr1_eq, hact1, hF1, hval1⟩ := hbranch
          have hr_le_lam : r ≤ lam := by
            have h1 := unitFlowVal_le_minCutSize hst hF1
            rw [hval1] at h1; omega
          have ha1_eq : a1 = (r + 1, 1) := Prod.ext hr1_eq hact1
          rw [ha1_eq]
          have hval1' : unitFlowVal (hcsr1.flowSet c.satBase) s = ((r + 1) - 1 : ℕ) := by
            rw [Nat.add_sub_cancel]; exact hval1
          obtain ⟨hcost_tail, hcsr', hmax'⟩ :=
            ih (r + 1) s1 hcsr1 (by omega) (by omega) (by omega) hF1 hval1'
              (fun v => Nat.lt_succ_of_le (hvis1 v))
          refine ⟨?_, hcsr', hmax'⟩
          have hmul : (40 * m + 9) * (lam + 2 - r) =
              (40 * m + 9) + (40 * m + 9) * (lam + 2 - (r + 1)) := by
            have hsub : lam + 2 - r = 1 + (lam + 2 - (r + 1)) := by omega
            rw [hsub, Nat.mul_add, Nat.mul_one]
          omega
        · rw [ite_eq_right hact] at hbranch
          obtain ⟨hact0, hmax1⟩ := hbranch
          have hexit : ∀ (f : ℕ),
              (Memory.spec 0).clientState s1
                (boundedWhile (fun _ a => a.2 ≠ 0) mfOuterStep c f a1) = s1 ∧
              memoryCost (boundedWhile (fun _ a => a.2 ≠ 0) mfOuterStep c f a1) s1 = 0 := by
            intro f; cases f with
            | zero => unfold boundedWhile; rw [clientState_pure, memoryCost_pure]; exact ⟨rfl, rfl⟩
            | succ f =>
              unfold boundedWhile
              rw [ite_eq_right (not_not.mpr hact0), clientState_pure, memoryCost_pure]
              exact ⟨rfl, rfl⟩
          obtain ⟨hs_eq, hc_eq⟩ := hexit fuel
          have hpos : 1 ≤ lam + 2 - r := by omega
          have hle : 40 * m + 9 ≤ (40 * m + 9) * (lam + 2 - r) :=
            Nat.le_mul_of_pos_right _ hpos
          exact ⟨by omega, exists_csr_transport hs_eq.symm ⟨hcsr1, hmax1⟩⟩
      obtain ⟨hcost_all, hex⟩ := htail
      exact ⟨hcost_all, exists_csr_transport hst_step.symm hex⟩
  have hflow_empty : hcsr.flowSet c.satBase = ∅ := hcsr.flowSet_eq_empty c.satBase hsat0
  have hlam_le_m : lam ≤ m := minCutSize_le_card_arcSet G hst
  obtain ⟨hcost_loop, hex_loop⟩ :=
    hloop (c.m + 1) 1 st hcsr le_rfl (by omega) (by rw [hcm.hm]; omega)
      (hflow_empty ▸ isUnitFlow_empty G s t)
      (by rw [hflow_empty, unitFlowVal_empty]; rfl)
      (fun v => by rw [hvis0 v]; exact Nat.zero_lt_one)
  have hsub1 : lam + 2 - 1 = lam + 1 := by omega
  rw [hsub1] at hcost_loop
  have hpres_lo : ∀ a < c.satBase,
      ((Memory.spec 0).clientState st (unitMaxFlowCore c)).mem a = st.mem a :=
    fun a ha => preservesAt_unitMaxFlowCore (Or.inl ha) st
  have hpres_hi : ∀ a, c.satBase + c.m + 5 * c.n + 1 ≤ a →
      ((Memory.spec 0).clientState st (unitMaxFlowCore c)).mem a = st.mem a :=
    fun a ha => preservesAt_unitMaxFlowCore (Or.inr ha) st
  obtain ⟨hres_core, hst_core, hmc_core⟩ := unitMaxFlowCore_eval c st
  exact ⟨hres_core, by omega, hpres_lo, hpres_hi, exists_csr_transport hst_core.symm hex_loop⟩

/-- End-to-end specification of `unitMaxFlowProg` on `Memory.State.init (encodeCSRDigraph G s t)`,
matching the `hFlowSpec` contract of `corollary_4_11_disjointGeneral_of_maxFlow`. -/
theorem unitMaxFlowProg_spec {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (w : ℕ) (hst : s ≠ t)
    (hw : Fits w (disjointWordBound n (arcSet G).card)) :
    let m := (arcSet G).card
    let st0 := Memory.State.init (encodeCSRDigraph G s t)
    let satBase := (Memory.spec 0).clientResult st0 (unitMaxFlowProg ())
    let st1 := (Memory.spec 0).clientState st0 (unitMaxFlowProg ())
    (Fits w (st0.frontier + mfScratchSize (st0.mem 1) (st0.mem 2) + 2) ∧
      Fits w (7 + 2 * st0.mem 1 + 3 * st0.mem 2 + 2)) ∧
    (Memory.spec w).ValidHistory st0 ((Memory.spec w).clientHistory st0 (unitMaxFlowProg ())) ∧
    memoryCost (unitMaxFlowProg ()) st0 ≤ 55 * (m * (minCutSize G s t + 1) + 1) ∧
    7 + 2 * n + 3 * m ≤ satBase ∧
    satBase + m ≤ st1.frontier ∧
    st1.frontier ≤ (7 + 2 * n + 3 * m) + mfScratchSize n m ∧
    Fits w (((7 + 2 * n + 3 * m) + mfScratchSize n m) + (2 * n + m + 2) + 2) ∧
    Fits w (7 + 2 * n + 3 * m + 2) ∧
    (∀ a, st1.frontier ≤ a → st1.mem a = 0) ∧
    ∃ hcsr1 : CSRValid G s t st1.mem, IsMaxUnitFlow G s t (hcsr1.flowSet satBase) := by
  dsimp only
  set m := (arcSet G).card
  set L := encodeCSRDigraph G s t
  set st0 := Memory.State.init L
  have hlen : L.length = 2 * n + 3 * m + 6 := length_encodeCSRDigraph G s t
  have hfr0 : st0.frontier = 7 + 2 * n + 3 * m := by
    simp only [st0, Memory.State.init, hlen]; omega
  have hcsr0 : CSRValid G s t st0.mem := csrValid_init_encodeCSRDigraph G s t
  set c : MFCtx := ⟨n, m, s.1, t.1, 7 + 2 * n + 3 * m⟩
  set stAlloc : Memory.State := ⟨st0.mem, (7 + 2 * n + 3 * m) + mfScratchSize n m⟩
  have hcm : MFCtxMatch G s t c := ⟨rfl, rfl, rfl, rfl, le_rfl⟩
  have hlay : MFLayout c stAlloc.frontier := by
    refine ⟨le_rfl, ?_⟩
    dsimp only [stAlloc, c]; simp only [mfSize_addrs]; omega
  have hfits : MFCtxFits w c :=
    ⟨hw.of_le (by dsimp only [c]; simp only [mfSize_addrs]; omega),
     hw.of_le (by dsimp only [c]; simp only [mfSize_addrs]; omega)⟩
  have hsafe : Fits w (st0.frontier + mfScratchSize (st0.mem 1) (st0.mem 2) + 2) ∧
      Fits w (7 + 2 * st0.mem 1 + 3 * st0.mem 2 + 2) := by
    rw [hfr0, hcsr0.h_n, hcsr0.h_m]
    exact ⟨hw.of_le (by simp only [mfSize_addrs]; omega),
      hw.of_le (by simp only [mfSize_addrs]; omega)⟩
  obtain ⟨hres_eq, hst_eq, hmc_eq, hvh_of⟩ :=
    unitMaxFlowProg_run (w := w) hcsr0.h_n hcsr0.h_m hcsr0.h_s hcsr0.h_t hfr0
  have hvh : (Memory.spec w).ValidHistory st0
      ((Memory.spec w).clientHistory st0 (unitMaxFlowProg ())) :=
    hvh_of (hw.of_le (by simp only [mfSize_addrs]; omega)) hlay hfits
  have hsat0 : ∀ e < m, stAlloc.mem (c.satBase + e) = 0 := fun e _ =>
    init_mem_eq_zero_of_ge (by rw [hlen]; dsimp only [c]; omega)
  have hvis0 : ∀ v : Fin n, stAlloc.mem (mfVisBase c + v.1) = 0 := fun v =>
    init_mem_eq_zero_of_ge (by rw [hlen]; dsimp only [c]; simp only [mfCtx_addrs]; omega)
  obtain ⟨hres_core, hmc_core, _, hpres_hi, hcsr1, hmax1⟩ :=
    unitMaxFlowCore_spec (st := stAlloc) hst hcm hcsr0 hsat0 hvis0
  have hfr1 : ((Memory.spec 0).clientState stAlloc (unitMaxFlowCore c)).frontier =
      (7 + 2 * n + 3 * m) + mfScratchSize n m := by
    rw [frontier_unitMaxFlowCore]
  have hlam_le_m : minCutSize G s t ≤ m := minCutSize_le_card_arcSet G hst
  have hmc_le : memoryCost (unitMaxFlowProg ()) st0 ≤ 55 * (m * (minCutSize G s t + 1) + 1) := by
    rw [hmc_eq]
    nlinarith
  rw [hres_eq, hres_core, hst_eq]
  refine ⟨hsafe, hvh, hmc_le, le_rfl, ?_, hfr1.le, ?_, ?_, ?_, hcsr1, hmax1⟩
  · rw [hfr1]; dsimp only [c]; simp only [mfSize_addrs]; omega
  · exact hw.of_le (by simp only [mfSize_addrs]; omega)
  · exact hw.of_le (by simp only [mfSize_addrs]; omega)
  · intro a ha
    rw [hfr1] at ha
    have ha' : c.satBase + c.m + 5 * c.n + 1 ≤ a := by
      dsimp only [c] at ha ⊢; simp only [mfSize_addrs] at ha ⊢; omega
    rw [hpres_hi a ha']
    exact init_mem_eq_zero_of_ge
      (by rw [hlen]; simp only [mfSize_addrs] at ha ⊢; omega)

/-- **Concrete Corollary 4.11 (`corollary:disjointGeneral`, `main.tex:1040-1042`)**:
there is a uniform `Basis.exact` Word-RAM algorithm that, given any CSR-encoded digraph `(G, s, t)`
with `s ≠ t` and `0 < λ(G)` at word bound `disjointWordBound n m = 9n + 5m + 16`, runs in
`O(m * (λ + 1) + 1)` instructions and outputs a maximum-cardinality collection of `ℓ = k_max`
pairwise disjoint minimum `s`–`t` cuts in left-right order satisfying Properties (i)–(iv). -/
theorem corollary_4_11_disjointGeneral :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (s t : Fin n) (w : ℕ),
        let m := (arcSet G).card
        (hst : s ≠ t) → 0 < minCutSize G s t → Fits w (disjointWordBound n m) →
        ∃ (y : Data R) (steps ℓ layerBase : ℕ),
          let S : Fin ℓ → Finset (Fin n) := fun i =>
            Finset.univ.filter fun v =>
              0 < y.mem (layerBase + v.1) ∧ y.mem (layerBase + v.1) ≤ i.1 + 1
          let X : Fin ℓ → Finset (Fin n × Fin n) := fun i => G.outArcs (S i)
          Runs w prog (State.init (encodeCSRDigraph G s t)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt ℓ ∧
          steps + 1 ≤ C * (m * (minCutSize G s t + 1) + 1) ∧
          0 < ℓ ∧
          (∀ i : Fin ℓ, IsMinSTCut G s t (X i)) ∧
          (Pairwise fun i j : Fin ℓ => Disjoint (X i) (X j)) ∧
          (∀ (r : ℕ) (C_cuts : Fin r → MinCut G s t),
            (Pairwise fun a b => Disjoint (C_cuts a).edges (C_cuts b).edges) → r ≤ ℓ) ∧
          (∀ i j : Fin ℓ, i ≤ j → CutLE G s t (X i) (X j)) ∧
          (∀ h0 : 0 < ℓ,
            X ⟨0, h0⟩ = (leftmostMinCut G hst).edges ∧
            (X ⟨ℓ - 1, Nat.sub_lt h0 Nat.zero_lt_one⟩ ∩
              (rightmostMinCut G hst).edges).Nonempty) := by
  obtain ⟨R, C₀, pc, hC₀, prog, hspec⟩ :=
    corollary_4_11_disjointGeneral_of_maxFlow unitMaxFlowProg
      (fun _ m lam => 55 * (m * (lam + 1) + 1))
      (fun n m => (7 + 2 * n + 3 * m) + mfScratchSize n m)
      disjointWordBound
      (fun w _ s =>
        Fits w (s.frontier + mfScratchSize (s.mem 1) (s.mem 2) + 2) ∧
        Fits w (7 + 2 * s.mem 1 + 3 * s.mem 2 + 2))
      unitMaxFlowProg_realizes
      (fun G _ s t w hst _ hw => unitMaxFlowProg_spec G s t w hst hw)
  refine ⟨R, 57 * C₀, pc, by omega, prog, ?_⟩
  intro n G _ s t w
  dsimp only
  intro hst hlam hw
  obtain ⟨y, steps, ℓ, layerBase, hruns, hhalt, hsteps, hpos, hmin, hpair, hmax, hmono, hend⟩ :=
    hspec G s t w hst hlam hw
  refine ⟨y, steps, ℓ, layerBase, hruns, hhalt, ?_, hpos, hmin, hpair, hmax, hmono, hend⟩
  have h1 : 55 * ((arcSet G).card * (minCutSize G s t + 1) + 1) + (arcSet G).card + 1 ≤
      57 * ((arcSet G).card * (minCutSize G s t + 1) + 1) := by nlinarith
  have h2 := hsteps.trans (Nat.mul_le_mul_left C₀ h1)
  nlinarith

/-- **Theorem 1.2 (`thm:3`, `main.tex:235-237`)**:
`$k$-Disjoint Minimum $s$-$t$ Cuts` is solvable by a uniform `Basis.exact` Word-RAM algorithm in
`O(m * (λ + 1) + 1)` — and hence unconditionally in `O((m + 1) ^ (4 / 3) + m * λ)` — instructions
under standard Lean axioms: for every digraph `G` on `Fin n` with `s ≠ t`, `0 < λ(G)`, and every
`k ≤ k_max`, the first `k` cuts decoded from the halting memory state form `k` pairwise disjoint
minimum `s`–`t` cuts of `G`. -/
theorem theorem_1_2_disjoint_min_cuts :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (s t : Fin n) (w : ℕ),
        let m := (arcSet G).card
        let lam := minCutSize G s t
        (hst : s ≠ t) → 0 < lam → Fits w (disjointWordBound n m) →
        ∃ (y : Data R) (steps ℓ layerBase : ℕ),
          let S : Fin ℓ → Finset (Fin n) := fun i =>
            Finset.univ.filter fun v =>
              0 < y.mem (layerBase + v.1) ∧ y.mem (layerBase + v.1) ≤ i.1 + 1
          let X : Fin ℓ → Finset (Fin n × Fin n) := fun i => G.outArcs (S i)
          Runs w prog (State.init (encodeCSRDigraph G s t)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt ℓ ∧
          steps + 1 ≤ C * (m * (lam + 1) + 1) ∧
          ((steps + 1 : ℕ) : ℝ) ≤
            (C : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (4 / 3 : ℝ) + (m : ℝ) * (lam : ℝ)) ∧
          (∀ (r : ℕ) (C_cuts : Fin r → MinCut G s t),
            (Pairwise fun a b => Disjoint (C_cuts a).edges (C_cuts b).edges) → r ≤ ℓ) ∧
          (∀ (k : ℕ) (hk : k ≤ ℓ),
            let Xk : Fin k → Finset (Fin n × Fin n) := fun i => X ⟨i.1, lt_of_lt_of_le i.2 hk⟩
            (∀ i : Fin k, IsMinSTCut G s t (Xk i)) ∧
            (Pairwise fun i j : Fin k => Disjoint (Xk i) (Xk j))) := by
  obtain ⟨R, C, pc, hC, prog, hcor⟩ := corollary_4_11_disjointGeneral
  refine ⟨R, C, pc, hC, prog, ?_⟩
  intro n G _ s t w
  dsimp only
  intro hst hlam hw
  obtain ⟨y, steps, ℓ, layerBase, hruns, hhalt, hsteps, _, hmin, hpair, hmax, _, _⟩ :=
    hcor G s t w hst hlam hw
  have hrpow : ((arcSet G).card + 1 : ℝ) ≤
      (((arcSet G).card + 1 : ℕ) : ℝ) ^ (4 / 3 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (((arcSet G).card + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos (arcSet G).card
    have hexp : (1 : ℝ) ≤ 4 / 3 := by norm_num
    have hle := Real.rpow_le_rpow_of_exponent_le h1 hexp
    rw [Real.rpow_one] at hle
    exact_mod_cast hle
  have hreal : ((steps + 1 : ℕ) : ℝ) ≤
      (C : ℝ) * ((((arcSet G).card + 1 : ℕ) : ℝ) ^ (4 / 3 : ℝ) +
        ((arcSet G).card : ℝ) * (minCutSize G s t : ℝ)) := by
    have hcast : ((steps + 1 : ℕ) : ℝ) ≤
        (C : ℝ) * (((arcSet G).card : ℝ) * ((minCutSize G s t : ℝ) + 1) + 1) := by
      exact_mod_cast hsteps
    have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    nlinarith
  refine ⟨y, steps, ℓ, layerBase, hruns, hhalt, hsteps, hreal, hmax, ?_⟩
  intro k hk
  refine ⟨fun i => hmin ⟨i.1, lt_of_lt_of_le i.2 hk⟩, fun i j hij => ?_⟩
  exact hpair (fun h => hij (Fin.ext (congrArg (Fin.val (n := ℓ)) h)))

end Papers.arxiv_2303_07290
