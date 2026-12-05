module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Gafni, Giuliano Losa, "Time is not a
   Healer, but it Sure Makes Hindsight 20:20", arXiv:2305.02295,
   https://arxiv.org/abs/2305.02295. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02295.Models
public import Papers.arxiv_2305_02295.GetCore
public import Papers.arxiv_2305_02295.SyncSim

import Papers.arxiv_2305_02295.GossipBase
import Papers.arxiv_2305_02295.GossipFlatten
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Gossip Simulation (`FLP ≤ fail-to-receive`) and Three-Model Equivalence

Formalizes Section 3.2.2 (`FLP ≤ fail-to-receive`, `main.tex:357-366`) and the combined model
equivalences `FLP ≡ fail-to-receive ≡ fail-to-send` for `n > 2` (`main.tex:143-154, 281-366`)
of Eli Gafni and Giuliano Losa, *"Time is not a Healer, but it Sure Makes Hindsight 20:20"*
(`arXiv:2305.02295`).

## Main results

- `flp_simulates_by_ftr` (`main.tex:357-366`): for `n > 2`, `Simulates P .flp .ftr`.
- `flp_equiv_ftr`, `flp_equiv_fts`, `three_models_equiv`: mutual simulation equivalences among
  FLP, fail-to-receive, and fail-to-send when `3 ≤ Fintype.card P`.
-/

namespace Papers.arxiv_2305_02295

public section

universe u v

/-! ### Main Theorem of Section 3.2.2 (`FLP ≤ fail-to-receive`) and Model Equivalences -/

/-- Process `f` is permanently silenced from round `r₀` onward if every other process misses `f`
in every round `r ≥ r₀` (`main.tex:364-365`). -/
private def SilencedFrom {P : Type u} (adv : FtrAdv P) (f : P) (r₀ : ℕ) : Prop :=
  ∀ r ≥ r₀, ∀ q ≠ f, adv r q = some f

/-- When `3 ≤ Fintype.card P`, at most one process can ever be permanently silenced
(`main.tex:365`). -/
private theorem silencedFrom_unique {P : Type u} [Fintype P]
    (hcard : 3 ≤ Fintype.card P) {adv : FtrAdv P} {f₁ f₂ : P} {r₁ r₂ : ℕ}
    (h₁ : SilencedFrom adv f₁ r₁) (h₂ : SilencedFrom adv f₂ r₂) : f₁ = f₂ := by
  classical
  by_contra hne
  have hSub : ({f₁, f₂} : Finset P).card < (Finset.univ : Finset P).card := by
    rw [Finset.card_pair hne, Finset.card_univ]; omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hSub with ⟨q, _, hqNot⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqNot
  have e1 := h₁ (max r₁ r₂) (le_max_left _ _) q hqNot.1
  have e2 := h₂ (max r₁ r₂) (le_max_right _ _) q hqNot.2
  rw [e1, Option.some.injEq] at e2
  exact hne e2

/-- If `f` is silenced from `r₀` onward, no message created by `f` at round `r ≥ r₀ - 1` (or `r ≥ 0`
when `r₀ = 0`) can ever appear in `seen` of any other process `q ≠ f`. -/
private theorem gossip_no_leak_when_silenced {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P)
    {f : P} {r₀ : ℕ} (hSil : SilencedFrom adv f r₀) :
    ∀ r : ℕ, ∀ q ≠ f, ∀ tm ∈ ((gossipCompile A).ftrExec inp adv r q).internal.seen,
      ∀ r' < r, tm ∈ roundCreated A inp adv r' f → r' + 1 < r₀ := by
  intro r
  induction r with
  | zero => intro _ _ _ _ _ hr'; omega
  | succ r ih =>
    intro q hqf tm htm r' hr' hcr'
    rw [gossipCompile_next_internal, gossipExecRound_eq_foldl] at htm
    have hProps := gossipExec_fold_props A q (inp q)
      (gossipRoundActions q (roundMergedState A inp adv r q)) (roundMergedState A inp adv r q)
    rcases hProps.2.2.2.1 tm htm with hMerged | hCrQ
    · rcases mem_roundMergedState_seen A inp adv hMerged with hOwn | ⟨s, _, hNotDrop, hMem⟩
      · have hr'Lt : r' < r := by
          rcases (gossipCompile_global_inv A inp adv r).2.2.1 q tm hOwn with ⟨r'', hr'', hcr''⟩
          have hSrc : tm.id.src = f := (gossipExec_fold_props A f (inp f) _ _).2.1 tm hcr' |>.1
          rw [hSrc] at hcr''
          have hEq := ((gossipCompile_global_inv A inp adv (r + 1)).2.2.2.1
            f r' r'' tm tm hr' (by omega) hcr' hcr'' rfl).1
          omega
        exact ih q hqf tm hOwn r' hr'Lt hcr'
      · have hr'Lt : r' < r := by
          rcases (gossipCompile_global_inv A inp adv r).2.2.1 s tm hMem with ⟨r'', hr'', hcr''⟩
          have hSrc : tm.id.src = f := (gossipExec_fold_props A f (inp f) _ _).2.1 tm hcr' |>.1
          rw [hSrc] at hcr''
          have hEq := ((gossipCompile_global_inv A inp adv (r + 1)).2.2.2.1
            f r' r'' tm tm hr' (by omega) hcr' hcr'' rfl).1
          omega
        by_cases hsf : s = f
        · subst hsf
          -- `q ≠ f` heard from `f` in round `r`, so `r < r₀` (by `hSil`)!
          have hrLt : r < r₀ := by
            by_contra hge
            exact hNotDrop (hSil r (Nat.le_of_not_lt hge) q hqf)
          omega
        · exact ih s hsf tm hMem r' hr'Lt hcr'
    · have hs1 : tm.id.src = q := (hProps.2.1 tm hCrQ).1
      have hs2 : tm.id.src = f := (gossipExec_fold_props A f (inp f) _ _).2.1 tm hcr' |>.1
      exact absurd (hs1.symm.trans hs2) hqf

/-- **Section 3.2.2 (`main.tex:357-366`)**: When `n > 2`, the 1-resilient fail-to-receive model
simulates the FLP model (`FLP ≤ fail-to-receive`) via gossiping seen messages and adopting outputs
for colorless tasks. -/
theorem flp_simulates_by_ftr {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) : Simulates.{u, v} P .flp .ftr := by
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun ⟨S, M, A⟩ hTerm => ?_⟩
  let algA : ModelAlg P _ .ftr :=
    ⟨GossipState P _ S M, List (TaggedMsg P M) × List _, gossipCompile A⟩
  -- Step 1: Prove termination of `gossipCompile A` on every `inp` and `adv : FtrAdv P`.
  have hTermA : algA.Terminating := by
    intro inp advU
    let adv := advU.down
    have hBuildLive : ∀ (crash : Option (P × ℕ)),
        (∀ r p, p ∈ activeMask crash r → ∀ tm,
          some tm ∈ gossipRoundActions p (roundMergedState A inp adv r p) →
          ∃ r' < r, tm.id.src ∈ activeMask crash r' ∧ tm ∈ roundCreated A inp adv r' tm.id.src) →
        (∀ r s, s ∈ activeMask crash r →
          ∃ r' ≥ r + 1, ∃ q ≠ s, s ∈ ftrHeard (adv r') q) →
        ∃ (e : FlpExec A inp),
          (∀ p, (∀ r, p ∈ activeMask crash r) → FlpLive p e.acts) ∧
          (∀ p k v, (∀ r', p ∈ activeMask crash r') →
            ((e.cs k).proc p).out = some v →
            ∃ r, ((gossipCompile A).ftrExec inp adv r p).internal.nativeOut = some v) := by
      intro crash hNoLeak hAllHeard
      have hSegFull : ∀ r, ∃ (len : ℕ) (cs : Fin (len + 1) → FlpConfig P _ S M)
          (as : Fin len → FlpAction P M),
          0 < len ∧
          cs 0 = roundFlpConfig A inp adv crash r ∧
          cs (Fin.last len) = roundFlpConfig A inp adv crash (r + 1) ∧
          (∀ i : Fin len, A.Step (as i) (cs i.castSucc) (cs i.succ)) ∧
          (∀ i : Fin len, (as i).1 ∈ activeMask crash r) ∧
          (∀ p ∈ activeMask crash r, ∃ i : Fin len, (as i).1 = p) ∧
          (∀ p ∈ activeMask crash r, ∀ tm,
            some tm ∈ gossipRoundActions p (roundMergedState A inp adv r p) →
            ∃ i : Fin len, as i = (p, some tm.toFlpMsg)) := by
        intro r
        rcases gossip_round_segment A inp adv crash r
          (fun p hp tm htm => hNoLeak r p hp tm htm) with
          ⟨len, cs, as, h0, hEnd, hSteps, hActorsR, hLiveR, hDelivR⟩
        have hActNe : (activeMask crash r).Nonempty := by
          cases crash with
          | none => exact Finset.univ_nonempty
          | some fc =>
            rcases fc with ⟨f, cR⟩
            by_cases hrc : r < cR
            · rw [activeMask_some_lt hrc]; exact Finset.univ_nonempty
            · rw [activeMask_some_ge (Nat.le_of_not_lt hrc), ← Finset.card_pos,
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
              omega
        rcases hActNe with ⟨p₀, hp₀⟩
        rcases hLiveR p₀ hp₀ with ⟨i₀, _⟩
        exact ⟨len, cs, as, Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt, h0, hEnd, hSteps,
          hActorsR, hLiveR, hDelivR⟩
      let len : ℕ → ℕ := fun r => Classical.choose (hSegFull r)
      let segCs : ∀ r, Fin (len r + 1) → FlpConfig P _ S M := fun r =>
        Classical.choose (Classical.choose_spec (hSegFull r))
      let segAs : ∀ r, Fin (len r) → FlpAction P M := fun r =>
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hSegFull r)))
      have hSpec : ∀ r, 0 < len r ∧
          segCs r 0 = roundFlpConfig A inp adv crash r ∧
          segCs r (Fin.last (len r)) = roundFlpConfig A inp adv crash (r + 1) ∧
          (∀ i : Fin (len r), A.Step (segAs r i) (segCs r i.castSucc) (segCs r i.succ)) ∧
          (∀ i : Fin (len r), (segAs r i).1 ∈ activeMask crash r) ∧
          (∀ p ∈ activeMask crash r, ∃ i : Fin (len r), (segAs r i).1 = p) ∧
          (∀ p ∈ activeMask crash r, ∀ tm,
            some tm ∈ gossipRoundActions p (roundMergedState A inp adv r p) →
            ∃ i : Fin (len r), segAs r i = (p, some tm.toFlpMsg)) :=
        fun r => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hSegFull r)))
      let off : ℕ → ℕ := Nat.rec 0 (fun r acc => acc + len r)
      have hOffMono : StrictMono off :=
        strictMono_nat_of_lt_succ fun r => by
          change off r < off r + len r; exact Nat.lt_add_of_pos_right (hSpec r).1
      have hFindR : ∀ k, ∃ r, k < off (r + 1) := fun k =>
        ⟨k, Nat.lt_of_le_of_lt (hOffMono.id_le k) (hOffMono (Nat.lt_succ_self k))⟩
      classical
      let roundOf : ℕ → ℕ := fun k => Nat.find (hFindR k)
      have hBound : ∀ k, off (roundOf k) ≤ k ∧ k < off (roundOf k + 1) := by
        intro k
        refine ⟨?_, Nat.find_spec (hFindR k)⟩
        cases hr : roundOf k with
        | zero => exact Nat.zero_le _
        | succ r => exact Nat.le_of_not_lt (Nat.find_min (hFindR k) (by omega : r < roundOf k))
      have hRoundOfEq : ∀ r j, j < len r → roundOf (off r + j) = r := by
        intro r j hj
        have hLt : off r + j < off (r + 1) := by change off r + j < off r + len r; omega
        have hLe : roundOf (off r + j) ≤ r := Nat.find_min' (hFindR (off r + j)) hLt
        have hGe : r ≤ roundOf (off r + j) := by
          by_contra hlt
          have h2 := hOffMono.monotone (by omega : roundOf (off r + j) + 1 ≤ r)
          have h3 := (hBound (off r + j)).2
          omega
        exact le_antisymm hLe hGe
      let cs : Cslib.ωSequence (FlpConfig P _ S M) :=
        ⟨fun k => segCs (roundOf k) ⟨k - off (roundOf k), by
          have hb1 := (hBound k).1
          have hb2 : k < off (roundOf k) + len (roundOf k) := (hBound k).2
          omega⟩⟩
      let as : Cslib.ωSequence (FlpAction P M) :=
        ⟨fun k => segAs (roundOf k) ⟨k - off (roundOf k), by
          have hb1 := (hBound k).1
          have hb2 : k < off (roundOf k) + len (roundOf k) := (hBound k).2
          omega⟩⟩
      have hAtOff : ∀ r, cs (off r) = roundFlpConfig A inp adv crash r := by
        intro r
        have hr0 : roundOf (off r) = r := by simpa using hRoundOfEq r 0 (hSpec r).1
        change segCs (roundOf (off r)) ⟨off r - off (roundOf (off r)), _⟩ = _
        have hAux : ∀ r' (hr' : r' = r) (hLt : off r - off r' < len r' + 1),
            segCs r' ⟨off r - off r', hLt⟩ = segCs r 0 := by
          rintro r' rfl hLt; congr 1; ext; simp
        rw [hAux (roundOf (off r)) hr0]
        exact (hSpec r).2.1
      have hAsOff : ∀ r (i : Fin (len r)), as (off r + i.val) = segAs r i := by
        intro r i
        have hr := hRoundOfEq r i.val i.isLt
        change segAs (roundOf (off r + i.val))
          ⟨off r + i.val - off (roundOf (off r + i.val)), _⟩ = _
        have hAux : ∀ r' (hr' : r' = r) (hLt : off r + i.val - off r' < len r'),
            segAs r' ⟨off r + i.val - off r', hLt⟩ = segAs r i := by
          rintro r' rfl hLt; congr 1; ext; simp
        exact hAux (roundOf (off r + i.val)) hr _
      have hAllSteps : ∀ k, A.Step (as k) (cs k) (cs (k + 1)) := by
        intro k
        set r := roundOf k with hr_def
        have hb1 : off r ≤ k := by rw [hr_def]; exact (hBound k).1
        have hb2 : k < off (r + 1) := by rw [hr_def]; exact (hBound k).2
        have hLen : off (r + 1) = off r + len r := rfl
        have hIdxLt : k - off r < len r := by omega
        by_cases hLast : k + 1 < off (r + 1)
        · have hr1 : roundOf (k + 1) = r := by
            have hEq : k + 1 = off r + (k - off r + 1) := by omega
            rw [hEq]; exact hRoundOfEq r (k - off r + 1) (by omega)
          have hC1 : cs (k + 1) = segCs r ⟨k - off r + 1, by omega⟩ := by
            change segCs (roundOf (k + 1)) ⟨k + 1 - off (roundOf (k + 1)), _⟩ = _
            have hAux : ∀ r' (hr' : r' = r) (hLt : k + 1 - off r' < len r' + 1),
                segCs r' ⟨k + 1 - off r', hLt⟩ = segCs r ⟨k - off r + 1, by omega⟩ := by
              rintro r' rfl hLt; congr 1; ext; dsimp; omega
            exact hAux (roundOf (k + 1)) hr1 _
          rw [hC1]; exact (hSpec r).2.2.2.1 ⟨k - off r, hIdxLt⟩
        · have hEqNext : k + 1 = off (r + 1) := by omega
          have hC1 : cs (k + 1) = roundFlpConfig A inp adv crash (r + 1) := hEqNext ▸ hAtOff (r + 1)
          rw [hC1, ← (hSpec r).2.2.1]
          have hSt := (hSpec r).2.2.2.1 ⟨k - off r, hIdxLt⟩
          have hEqFin : (⟨k - off r, hIdxLt⟩ : Fin (len r)).succ = Fin.last (len r) := by
            ext; simp; omega
          rwa [hEqFin] at hSt
      have hInit : cs 0 = A.initConfig inp := by
        have h0 := hAtOff 0
        change cs 0 = roundFlpConfig A inp adv crash 0 at h0
        rw [h0]
        refine FlpConfig.ext ?_ ?_
        · funext p
          cases crash with
          | none =>
            rw [roundFlpConfig_proc, activeGossipState_none, gossipCompile_init_internal]; rfl
          | some fc =>
            rcases fc with ⟨f, cR⟩
            by_cases hpf : p = f
            · subst hpf
              rw [roundFlpConfig_proc, activeGossipState_some_self, Nat.zero_min,
                gossipCompile_init_internal]; rfl
            · rw [roundFlpConfig_proc, activeGossipState_some_ne A inp adv cR 0 hpf,
                gossipCompile_init_internal]; rfl
        · simp
      have hLiveOfMask : ∀ p, (∀ r, p ∈ activeMask crash r) → FlpLive p as := by
        intro p hpAll k
        rcases (hSpec k).2.2.2.2.2.1 p (hpAll k) with ⟨i, hi⟩
        refine ⟨off k + i.val, ?_, ?_⟩
        · have hkLe : k ≤ off k := hOffMono.id_le k
          omega
        · rw [hAsOff k i, hi]
      have hCrash : ∀ p q, ¬ FlpLive p as → ¬ FlpLive q as → p = q := by
        intro p q hp hq
        cases crash with
        | none => exact absurd (hLiveOfMask p (fun _ => Finset.mem_univ p)) hp
        | some fc =>
          rcases fc with ⟨f, cR⟩
          have hpf : p = f := by
            by_contra hne
            exact hp (hLiveOfMask p fun r => mem_activeMask_some_of_ne cR r hne)
          have hqf : q = f := by
            by_contra hne
            exact hq (hLiveOfMask q fun r => mem_activeMask_some_of_ne cR r hne)
          exact hpf.trans hqf.symm
      have hFair : ∀ p, FlpLive p as → ∀ m k, m.dest = p → m ∈ (cs k).pool →
          ∃ j, k ≤ j ∧ as j = (p, some m) := by
        intro p hLiveP m k hmd hmPool
        have hpAllMask : ∀ r, p ∈ activeMask crash r := by
          cases hCr : crash with
          | none => intro _; exact Finset.mem_univ p
          | some fc =>
            rcases fc with ⟨f, cR⟩
            intro r
            by_cases hpf : p = f
            · subst hpf
              exfalso
              rcases hLiveP (off cR) with ⟨j, hjGe, hjP⟩
              set rj := roundOf j with hrj_def
              have hrjGe : cR ≤ rj := by
                by_contra hlt
                have h1 := hOffMono.monotone (by omega : rj + 1 ≤ cR)
                have h2 : j < off (rj + 1) := by rw [hrj_def]; exact (hBound j).2
                omega
              have hInMask : (as j).1 ∈ activeMask crash rj :=
                (hSpec rj).2.2.2.2.1 ⟨j - off rj, by
                  have hb1 : off rj ≤ j := by rw [hrj_def]; exact (hBound j).1
                  have hb2 : j < off rj + len rj := by rw [hrj_def]; exact (hBound j).2
                  omega⟩
              rw [hjP, hCr, activeMask_some_ge hrjGe] at hInMask
              exact (Finset.mem_erase.mp hInMask).1 rfl
            · exact mem_activeMask_some_of_ne cR r hpf
        have hWalk : ∀ k₁ k₂, k₁ ≤ k₂ → m ∈ (cs k₁).pool →
            (∃ j, k₁ ≤ j ∧ j < k₂ ∧ as j = (p, some m)) ∨ m ∈ (cs k₂).pool := by
          intro k₁ k₂ hle hm₁
          induction hle with
          | refl => exact Or.inr hm₁
          | @step c h1 ih =>
            rcases ih with ⟨j, hj1, hj2, hja⟩ | hmc
            · exact Or.inl ⟨j, hj1, Nat.lt_trans hj2 (Nat.lt_succ_self c), hja⟩
            · by_cases hDel : as c = (p, some m)
              · exact Or.inl ⟨c, h1, Nat.lt_succ_self c, hDel⟩
              · right
                rcases hAllSteps c with ⟨_, hpool⟩
                cases ha : (as c).2 with
                | none => rw [ha] at hpool; rw [hpool, Multiset.mem_add]; exact Or.inl hmc
                | some m' =>
                  rw [ha] at hpool
                  rcases hpool with ⟨hDest', rest, hCons, hPl⟩
                  have hne : m ≠ m' := by
                    intro hEq; subst hEq
                    exact hDel (Prod.ext (hDest'.symm.trans hmd) ha)
                  rw [hCons, Multiset.mem_cons] at hmc
                  rcases hmc with rfl | hrest
                  · exact absurd rfl hne
                  · rw [hPl, Multiset.mem_add]; exact Or.inl hrest
        set R := roundOf k + 1
        have hkLeR : k ≤ off R := Nat.le_of_lt (hBound k).2
        rcases hWalk k (off R) hkLeR hmPool with ⟨j, hkj, _, hj⟩ | hmR
        · exact ⟨j, hkj, hj⟩
        · rw [hAtOff R, roundFlpConfig_pool, mem_gossipActivePool_iff] at hmR
          rcases hmR with ⟨tm, htmEq, r₁, hr₁R, s, hsAct, hcr, hNotDelivR⟩
          have htmDest : tm.dest = p := (congrArg FlpMsg.dest htmEq).trans hmd
          have hInSeen1 : tm ∈ ((gossipCompile A).ftrExec inp adv (r₁ + 1) s).internal.seen := by
            rw [gossipCompile_next_internal, gossipExecRound_eq_foldl]
            have hProps := gossipExec_fold_props A s (inp s)
              (gossipRoundActions s (roundMergedState A inp adv r₁ s))
              (roundMergedState A inp adv r₁ s)
            have hIdIn := hProps.2.2.2.2.1 tm hcr
            rcases List.mem_map.mp hIdIn with ⟨tm', htm', hIdEq⟩
            have hInv1 := gossipCompile_global_inv A inp adv (r₁ + 1)
            have hCr' := hInv1.2.2.1 s tm'
              (by rw [gossipCompile_next_internal, gossipExecRound_eq_foldl]; exact htm')
            rcases hCr' with ⟨r₂, hr₂, hc₂⟩
            have hSrc1 : tm.id.src = s := (hProps.2.1 tm hcr).1
            have hSrc2 : tm'.id.src = s := by rw [congrArg MsgId.src hIdEq, hSrc1]
            rw [hSrc2] at hc₂
            have hEq := (hInv1.2.2.2.1 s r₂ r₁ tm' tm hr₂ (Nat.lt_succ_self r₁) hc₂ hcr hIdEq).2
            rwa [← hEq]
          rcases hAllHeard r₁ s hsAct with ⟨r', hr'Ge, q, hqs, hHeard⟩
          have hDelivBy := gossip_deliver_of_heard A inp adv hr'Ge (Ne.symm hqs) hHeard hInSeen1
          rw [htmDest] at hDelivBy hNotDelivR
          have hDelivNotR : tm.id ∉ ((gossipCompile A).ftrExec inp adv R p).internal.delivered := by
            cases crash with
            | none => exact hNotDelivR
            | some fc =>
              rcases fc with ⟨f, cR⟩
              have hpne : p ≠ f := by
                have hm := hpAllMask cR
                rw [activeMask_some_ge le_rfl] at hm
                exact (Finset.mem_erase.mp hm).1
              rw [activeGossipState_some_ne A inp adv cR R hpne] at hNotDelivR
              exact hNotDelivR
          have hExDeliv :
              ∃ rd, tm.id ∈ ((gossipCompile A).ftrExec inp adv rd p).internal.delivered :=
            ⟨r' + 2, hDelivBy⟩
          let rd := Nat.find hExDeliv
          have hrdIn : tm.id ∈ ((gossipCompile A).ftrExec inp adv rd p).internal.delivered :=
            Nat.find_spec hExDeliv
          have hrdGtR : R < rd := by
            by_contra hle
            have hDelMono : ∀ a b, a ≤ b →
                ((gossipCompile A).ftrExec inp adv a p).internal.delivered ⊆
                ((gossipCompile A).ftrExec inp adv b p).internal.delivered := by
              intro a b hab
              induction hab with
              | refl => exact Finset.Subset.rfl
              | @step m _ ih =>
                exact ih.trans (by
                  rw [gossipCompile_next_internal, gossipExecRound_eq_foldl]
                  exact (gossipExecFold_monotone A p (inp p) _
                    (roundMergedState A inp adv m p)).2.2.1)
            exact hDelivNotR (hDelMono rd R (Nat.le_of_not_gt hle) hrdIn)
          have hPrevNot :
              tm.id ∉ ((gossipCompile A).ftrExec inp adv (rd - 1) p).internal.delivered :=
            Nat.find_min hExDeliv (Nat.sub_lt (by omega) Nat.zero_lt_one)
          have hSuccRd : rd - 1 + 1 = rd := Nat.sub_add_cancel (by omega)
          have hSomeTm :
              some tm ∈ gossipRoundActions p (roundMergedState A inp adv (rd - 1) p) := by
            rw [← hSuccRd, gossipCompile_next_internal, gossipExecRound_eq_foldl] at hrdIn
            have hFoldD : ∀ (l : List (Option (TaggedMsg P M))) (st : GossipState P _ S M),
                tm.id ∈ (l.foldl (gossipExecOne A p (inp p)) st).delivered →
                tm.id ∈ st.delivered ∨ ∃ x, some x ∈ l ∧ x.id = tm.id := by
              intro l
              induction l with
              | nil => intro _ h; exact Or.inl h
              | cons a tl ihl =>
                intro st h
                rcases ihl _ h with h1 | ⟨x, hx, hEq⟩
                · cases a with
                  | none => exact Or.inl h1
                  | some x =>
                    simp only [gossipExecOne_delivered_some, Finset.mem_insert] at h1
                    rcases h1 with hEq | hOld
                    · exact Or.inr ⟨x, List.mem_cons_self .., hEq.symm⟩
                    · exact Or.inl hOld
                · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hEq⟩
            rcases hFoldD _ _ hrdIn with hOld | ⟨x, hxA, hxId⟩
            · exact absurd hOld hPrevNot
            · rcases hNoLeak (rd - 1) p (hpAllMask (rd - 1)) x hxA with ⟨r2, hr2, _, hcr2⟩
              have hSrc1 : tm.id.src = s := (gossipExec_fold_props A s (inp s) _ _).2.1 tm hcr |>.1
              have hSrc2 : x.id.src = s := by rw [congrArg MsgId.src hxId, hSrc1]
              rw [hSrc2] at hcr2
              have hEqX := ((gossipCompile_global_inv A inp adv (rd - 1)).2.2.2.1
                s r2 r₁ x tm hr2 (by omega) hcr2 hcr hxId).2
              rwa [← hEqX]
          rcases (hSpec (rd - 1)).2.2.2.2.2.2 p (hpAllMask (rd - 1)) tm hSomeTm with ⟨i, hi⟩
          refine ⟨off (rd - 1) + i.val, ?_, ?_⟩
          · have hMono := hOffMono.monotone (by omega : R ≤ rd - 1)
            omega
          · rw [hAsOff (rd - 1) i, hi, htmEq]
      have hAdm : FlpAdmissible A inp cs as := ⟨hInit, hAllSteps, hCrash, hFair⟩
      refine ⟨⟨cs, as, hAdm⟩, hLiveOfMask, ?_⟩
      intro p k w hpAll hout
      have hMono := hAdm.out_mono (Nat.le_of_lt (hBound k).2) hout
      rw [hAtOff (roundOf k + 1)] at hMono
      refine ⟨roundOf k + 1, ?_⟩
      cases crash with
      | none => exact hMono
      | some fc =>
        rcases fc with ⟨f, cR⟩
        have hpne : p ≠ f := by
          have hm := hpAll cR
          rw [activeMask_some_ge le_rfl] at hm
          exact (Finset.mem_erase.mp hm).1
        rw [roundFlpConfig_proc, activeGossipState_some_ne A inp adv cR (roundOf k + 1) hpne]
          at hMono
        exact hMono
    -- Helper: if `nativeOut` at round `r` is `some w`, then `w ∈ seenOuts` at round `r + 1` and
    -- `p` itself has output at round `r + 1`.
    have hNatToOut : ∀ p r w,
        ((gossipCompile A).ftrExec inp adv r p).internal.nativeOut = some w →
        w ∈ ((gossipCompile A).ftrExec inp adv (r + 1) p).internal.seenOuts ∧
        (((gossipCompile A).ftrExec inp adv (r + 1) p).out).isSome = true := by
      intro p r w hw
      have hIn1 : w ∈ ((gossipCompile A).ftrExec inp adv (r + 1) p).internal.seenOuts := by
        rw [gossipCompile_next_internal, gossipExecRound_eq_foldl]
        have hNonEmpty := gossipRoundActions_nonempty p (roundMergedState A inp adv r p)
        cases hActs : gossipRoundActions p (roundMergedState A inp adv r p) with
        | nil => simp [hActs] at hNonEmpty
        | cons a tl =>
          simp only [List.foldl_cons]
          have hInA :
              w ∈ (gossipExecOne A p (inp p) (roundMergedState A inp adv r p) a).seenOuts :=
            mem_gossipExecOne_seenOuts_of_nativeOut A p (inp p)
              (by rw [roundMergedState_nativeOut]; exact hw) a
          exact (gossipExecFold_monotone A p (inp p) tl _).2.1 w hInA
      refine ⟨hIn1, ?_⟩
      change (writeOnce ((gossipCompile A).ftrExec inp adv r p).out
        ((gossipCompile A).output p ((gossipCompile A).ftrExec inp adv r p).input
          ((gossipCompile A).ftrExec inp adv r p).internal
          ((gossipCompile A).ftrRecv (adv r) ((gossipCompile A).ftrExec inp adv r) p))).isSome =
        true
      cases hOld : ((gossipCompile A).ftrExec inp adv r p).out with
      | some _ => simp
      | none =>
        rw [writeOnce_none, gossipCompile_output_eq]
        cases ((gossipCompile A).ftrExec inp adv (r + 1) p).internal.nativeOut with
        | some _ => rfl
        | none =>
          cases hL : ((gossipCompile A).ftrExec inp adv (r + 1) p).internal.seenOuts with
          | nil => rw [hL] at hIn1; cases hIn1
          | cons _ _ => rfl
    -- Split into Case 1 (no process permanently silenced) and Case 2 (unique silenced process `f`)!
    by_cases hSilEx : ∃ f r₀, SilencedFrom adv f r₀
    · -- Case 2: Some process `f` is permanently silenced; pick minimal silencing round `r₀`.
      classical
      rcases hSilEx with ⟨f, r₀', hr₀'⟩
      let r₀ := Nat.find (⟨r₀', hr₀'⟩ : ∃ r, SilencedFrom adv f r)
      have hr₀Sil : SilencedFrom adv f r₀ :=
        Nat.find_spec (⟨r₀', hr₀'⟩ : ∃ r, SilencedFrom adv f r)
      let cR := r₀ - 1
      have hNoLeak : ∀ r p, p ∈ activeMask (some (f, cR)) r → ∀ tm,
          some tm ∈ gossipRoundActions p (roundMergedState A inp adv r p) →
          ∃ r' < r, tm.id.src ∈ activeMask (some (f, cR)) r' ∧
            tm ∈ roundCreated A inp adv r' tm.id.src := by
        intro r p hpAct tm hSome
        have hxM : tm ∈ (roundMergedState A inp adv r p).seen :=
          (mem_gossipRoundActions_some_iff.mp hSome).1
        have hCrEx : ∃ r' < r, tm ∈ roundCreated A inp adv r' tm.id.src := by
          rcases mem_roundMergedState_seen A inp adv hxM with hOwn | ⟨q, _, _, hMem⟩
          · exact (gossipCompile_global_inv A inp adv r).2.2.1 p tm hOwn
          · exact (gossipCompile_global_inv A inp adv r).2.2.1 q tm hMem
        rcases hCrEx with ⟨r', hr', hcr'⟩
        refine ⟨r', hr', ?_, hcr'⟩
        by_cases hSrcF : tm.id.src = f
        · rw [hSrcF] at hcr' ⊢
          -- Show `r' < cR`: either `r < cR`, or `p ≠ f` and `gossip_no_leak_when_silenced`.
          by_cases hrc : r < cR
          · rw [activeMask_some_lt (by omega)]; exact Finset.mem_univ _
          · have hpf : p ≠ f := by
              rw [activeMask_some_ge (Nat.le_of_not_lt hrc)] at hpAct
              exact (Finset.mem_erase.mp hpAct).1
            have hNoLeakR : r' + 1 < r₀ := by
              rcases mem_roundMergedState_seen A inp adv hxM with hOwn | ⟨q, _, hNotDrop, hMem⟩
              · exact gossip_no_leak_when_silenced A inp adv hr₀Sil r p hpf tm hOwn r' hr' hcr'
              · by_cases hqf : q = f
                · subst hqf
                  have hrLt : r < r₀ := by
                    by_contra hge
                    exact hNotDrop (hr₀Sil r (Nat.le_of_not_lt hge) p hpf)
                  omega
                · exact gossip_no_leak_when_silenced A inp adv hr₀Sil r q hqf tm hMem r' hr' hcr'
            rw [activeMask_some_lt (by omega)]; exact Finset.mem_univ _
        · exact mem_activeMask_some_of_ne cR r' hSrcF
      have hAllHeard : ∀ r s, s ∈ activeMask (some (f, cR)) r →
          ∃ r' ≥ r + 1, ∃ q ≠ s, s ∈ ftrHeard (adv r') q := by
        intro r s hsAct
        by_cases hsf : s = f
        · subst hsf
          have hrLt : r < cR := by
            by_contra hge
            rw [activeMask_some_ge (Nat.le_of_not_lt hge)] at hsAct
            exact (Finset.mem_erase.mp hsAct).1 rfl
          -- By minimality of `r₀`, `¬ SilencedFrom adv s cR`.
          have hNotSil : ¬ SilencedFrom adv s cR :=
            Nat.find_min (⟨r₀', hr₀'⟩ : ∃ r, SilencedFrom adv s r) (by omega : cR < r₀)
          simp only [SilencedFrom] at hNotSil
          push Not at hNotSil
          rcases hNotSil with ⟨r', hr'Ge, q, hqs, hAdvNe⟩
          exact ⟨r', by omega, q, hqs, mem_ftrHeard_iff.mpr ⟨Ne.symm hqs, hAdvNe⟩⟩
        · -- `s ≠ f`: cannot be silenced from `r + 1` by `silencedFrom_unique`!
          have hNotSil : ¬ SilencedFrom adv s (r + 1) := fun hSilS =>
            hsf (silencedFrom_unique hcard hSilS hr₀Sil)
          simp only [SilencedFrom] at hNotSil
          push Not at hNotSil
          rcases hNotSil with ⟨r', hr'Ge, q, hqs, hAdvNe⟩
          exact ⟨r', hr'Ge, q, hqs, mem_ftrHeard_iff.mpr ⟨Ne.symm hqs, hAdvNe⟩⟩
      rcases hBuildLive (some (f, cR)) hNoLeak hAllHeard with ⟨eLive, hLiveMask, hOutBack⟩
      -- Pick any `q₀ ≠ f` (exists since `3 ≤ Fintype.card P`): `q₀` is live in `eLive`, so it
      -- outputs natively, and its output spreads to ALL processes in 2 rounds!
      have hExQ : ∃ q₀ : P, q₀ ≠ f := by
        have hCard : 0 < (Finset.univ.erase f).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ f), Finset.card_univ]; omega
        rcases Finset.card_pos.mp hCard with ⟨q₀, hq₀⟩
        exact ⟨q₀, (Finset.mem_erase.mp hq₀).1⟩
      rcases hExQ with ⟨q₀, hq₀f⟩
      have hq₀Mask : ∀ r, q₀ ∈ activeMask (some (f, cR)) r :=
        fun r => mem_activeMask_some_of_ne cR r hq₀f
      rcases hTerm inp eLive q₀ (hLiveMask q₀ hq₀Mask) with ⟨k, v, hv⟩
      rcases hOutBack q₀ k v hq₀Mask hv with ⟨rOut, hrOut⟩
      have hInOuts := (hNatToOut q₀ rOut v hrOut).1
      -- `q₀ ≠ f` is not silenced from `rOut + 1`, so some `q₁ ≠ q₀` hears from `q₀`!
      have hNotSilQ : ¬ SilencedFrom adv q₀ (rOut + 1) := fun hS =>
        hq₀f (silencedFrom_unique hcard hS hr₀Sil)
      simp only [SilencedFrom] at hNotSilQ
      push Not at hNotSilQ
      rcases hNotSilQ with ⟨r', hr'Ge, q₁, hq₁, hAdvNe⟩
      intro d
      have hSome := gossip_output_of_heard A inp adv hr'Ge (Ne.symm hq₁)
        (mem_ftrHeard_iff.mpr ⟨Ne.symm hq₁, hAdvNe⟩) hInOuts d
      rcases Option.isSome_iff_exists.mp hSome with ⟨w, hw⟩
      exact ⟨r' + 2, w, hw⟩
    · -- Case 1: No process is permanently silenced (`crash = none`).
      have hNoLeak : ∀ r p, p ∈ activeMask none r → ∀ tm,
          some tm ∈ gossipRoundActions p (roundMergedState A inp adv r p) →
          ∃ r' < r, tm.id.src ∈ activeMask none r' ∧ tm ∈ roundCreated A inp adv r' tm.id.src := by
        intro r p _ tm hSome
        have hxM : tm ∈ (roundMergedState A inp adv r p).seen :=
          (mem_gossipRoundActions_some_iff.mp hSome).1
        rcases mem_roundMergedState_seen A inp adv hxM with hOwn | ⟨q, _, _, hMem⟩
        · rcases (gossipCompile_global_inv A inp adv r).2.2.1 p tm hOwn with ⟨r', hr', hcr'⟩
          exact ⟨r', hr', Finset.mem_univ _, hcr'⟩
        · rcases (gossipCompile_global_inv A inp adv r).2.2.1 q tm hMem with ⟨r', hr', hcr'⟩
          exact ⟨r', hr', Finset.mem_univ _, hcr'⟩
      have hAllHeard : ∀ r s, s ∈ activeMask none r →
          ∃ r' ≥ r + 1, ∃ q ≠ s, s ∈ ftrHeard (adv r') q := by
        intro r s _
        have hNotSil : ¬ SilencedFrom adv s (r + 1) := fun hS => hSilEx ⟨s, r + 1, hS⟩
        simp only [SilencedFrom] at hNotSil
        push Not at hNotSil
        rcases hNotSil with ⟨r', hr'Ge, q, hqs, hAdvNe⟩
        exact ⟨r', hr'Ge, q, hqs, mem_ftrHeard_iff.mpr ⟨Ne.symm hqs, hAdvNe⟩⟩
      rcases hBuildLive none hNoLeak hAllHeard with ⟨eLive, hLiveMask, hOutBack⟩
      intro d
      rcases hTerm inp eLive d (hLiveMask d (fun _ => Finset.mem_univ d)) with ⟨k, v, hv⟩
      rcases hOutBack d k v (fun _ => Finset.mem_univ d) hv with ⟨rOut, hrOut⟩
      have hSome := (hNatToOut d rOut v hrOut).2
      rcases Option.isSome_iff_exists.mp hSome with ⟨w, hw⟩
      exact ⟨rOut + 1, w, hw⟩
  -- Step 2: Prove safety via finite prefix up to `T*` + 0-fault fair FLP extension!
  refine ⟨algA, hTermA, fun inp advU => ?_⟩
  let adv := advU.down
  -- Pick a single finite round `T*` by which EVERY process has written its write-once output!
  classical
  let rOf : P → ℕ := fun p => Classical.choose (hTermA inp advU p)
  let Tstar : ℕ := Finset.univ.sup rOf
  rcases gossip_finite_prefix A inp adv Tstar with ⟨N, prefCs, prefActs, hP0, hPEnd, hPSteps⟩
  rcases flp_extend_prefix A inp prefCs prefActs hP0 hPSteps with ⟨eSafe, hSafeN⟩
  refine ⟨eSafe, ModelExec.outputs_nonempty (by omega) advU (hTermA inp advU), ?_⟩
  intro w hw
  rcases hw with ⟨r, p, hp⟩
  -- Every output of `p` at any round `r` equals `p`'s output at round `Tstar` (by write-once)!
  have hpAtT : ((gossipCompile A).ftrExec inp adv Tstar p).out = some w := by
    have hSpec := Classical.choose_spec (hTermA inp advU p)
    rcases hSpec with ⟨v₀, hv₀⟩
    have hrLeT : rOf p ≤ Tstar := Finset.le_sup (Finset.mem_univ p)
    have hAtT : ((gossipCompile A).ftrExec inp adv Tstar p).out = some v₀ :=
      (gossipCompile A).ftrExecFrom_out_mono _ adv hrLeT hv₀
    have hAtMax1 : ((gossipCompile A).ftrExec inp adv (max r Tstar) p).out = some w :=
      (gossipCompile A).ftrExecFrom_out_mono _ adv (le_max_left r Tstar) hp
    have hAtMax2 : ((gossipCompile A).ftrExec inp adv (max r Tstar) p).out = some v₀ :=
      (gossipCompile A).ftrExecFrom_out_mono _ adv (le_max_right r Tstar) hAtT
    have hwEq : w = v₀ := Option.some.inj (hAtMax1.symm.trans hAtMax2)
    rwa [hwEq]
  have hInvT := gossipCompile_global_inv A inp adv Tstar
  have hInOuts : w ∈ ((gossipCompile A).ftrExec inp adv Tstar p).internal.seenOuts :=
    hInvT.2.2.2.2.2.2.1 p w hpAtT
  rcases hInvT.2.2.2.2.2.1 p w hInOuts with ⟨q, hqNat⟩
  refine ⟨N, q, ?_⟩
  rw [hSafeN, hPEnd]
  exact hqNat

/-- **Section 3.2 (`main.tex:334-366`)**: For `n > 2`, the FLP model and the 1-resilient
fail-to-receive model are equivalent (`FLP ≡ fail-to-receive`). -/
theorem flp_equiv_ftr {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) : ModelEquiv.{u, v} P .flp .ftr :=
  ⟨flp_simulates_by_ftr hcard, ftr_simulates_by_flp (by omega)⟩

/-- **Section 3 (`main.tex:143-154, 281-366`)**: For `n > 2`, the FLP model and the 1-resilient
fail-to-send model are equivalent (`FLP ≡ fail-to-send`). -/
theorem flp_equiv_fts {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) : ModelEquiv.{u, v} P .flp .fts :=
  (flp_equiv_ftr hcard).trans (fts_equiv_ftr hcard).symm

/-- **Section 3 (`main.tex:143-154, 281-366`)**: For `n > 2`, FLP, fail-to-receive, and
fail-to-send are mutually equivalent and therefore solve the exact same colorless tasks. -/
theorem three_models_equiv {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) :
    ModelEquiv.{u, v} P .flp .ftr ∧
    ModelEquiv.{u, v} P .ftr .fts ∧
    ModelEquiv.{u, v} P .flp .fts :=
  ⟨flp_equiv_ftr hcard, (fts_equiv_ftr hcard).symm, flp_equiv_fts hcard⟩

end

end Papers.arxiv_2305_02295
