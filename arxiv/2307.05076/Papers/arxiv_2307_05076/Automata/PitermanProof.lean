module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Julian Gutierrez, Michael
   Wooldridge, "Incentive Engineering for Concurrent Games", arXiv:2307.05076,
   https://arxiv.org/abs/2307.05076, DOI: https://doi.org/10.4204/EPTCS.379.28. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05076.Automata.PitermanStep
import Mathlib.Data.Nat.Find

/-!
# Correctness of Piterman NBW-to-DPW Determinization

Proves language equivalence `nbwToDPW_accepts_iff : (nbwToDPW B).Accepts w ↔ B.Accepts w`
via König-style finite-branching extraction in the forward direction and decreasing child-index
stabilization in the backward direction.

## Main results

* `Papers.arxiv_2307_05076.nbwToDPW_accepts_iff`: language equivalence of `nbwToDPW B` and `B`.
-/

namespace Papers.arxiv_2307_05076

public section

/-! ### Run-Segment Helpers -/

/-- A valid finite run segment of `B` on `w` from `(t₁, q₁)` to `(t₂, q₂)`. -/
private def RunSeg {A : ℕ} (B : NBW A) (w : ℕ → Fin A) (t₁ t₂ : ℕ)
    (q₁ q₂ : Fin B.numStates) : Prop :=
  t₁ ≤ t₂ ∧ ∃ seg : ℕ → Fin B.numStates,
    seg t₁ = q₁ ∧ seg t₂ = q₂ ∧
    ∀ t, t₁ ≤ t → t < t₂ → B.step (seg t) (w t) (seg (t + 1)) = true

/-- A nonempty valid finite run segment of `B` on `w` from `(t₁, q₁)` to `(t₂, q₂)` that visits
an accepting state at some time `t ∈ (t₁, t₂]`. -/
private def AccSeg {A : ℕ} (B : NBW A) (w : ℕ → Fin A) (t₁ t₂ : ℕ)
    (q₁ q₂ : Fin B.numStates) : Prop :=
  t₁ < t₂ ∧ ∃ seg : ℕ → Fin B.numStates,
    seg t₁ = q₁ ∧ seg t₂ = q₂ ∧
    (∀ t, t₁ ≤ t → t < t₂ → B.step (seg t) (w t) (seg (t + 1)) = true) ∧
    ∃ t, t₁ < t ∧ t ≤ t₂ ∧ B.accept (seg t) = true

private lemma RunSeg.refl {A : ℕ} (B : NBW A) (w : ℕ → Fin A) (t : ℕ) (q : Fin B.numStates) :
    RunSeg B w t t q q :=
  ⟨le_rfl, fun _ => q, rfl, rfl, fun _ h1 h2 => by omega⟩

private lemma RunSeg.step {A : ℕ} {B : NBW A} {w : ℕ → Fin A} {t₁ t₂ : ℕ}
    {q₁ q₂ q₃ : Fin B.numStates} (h : RunSeg B w t₁ t₂ q₁ q₂) (hs : B.step q₂ (w t₂) q₃ = true) :
    RunSeg B w t₁ (t₂ + 1) q₁ q₃ := by
  obtain ⟨hle, seg, h1, h2, hst⟩ := h
  refine ⟨by omega, fun t => if t ≤ t₂ then seg t else q₃, by simp [hle, h1],
    by simp, fun t ht1 ht2 => ?_⟩
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht2) with rfl | hlt
  · simp [h2, hs]
  · have hlt' : t + 1 ≤ t₂ := hlt
    simp [le_of_lt hlt, hlt', hst t ht1 hlt]

private lemma RunSeg.step_acc {A : ℕ} {B : NBW A} {w : ℕ → Fin A} {t₁ t₂ : ℕ}
    {q₁ q₂ q₃ : Fin B.numStates} (h : RunSeg B w t₁ t₂ q₁ q₂)
    (hs : B.step q₂ (w t₂) q₃ = true) (ha : B.accept q₃ = true) :
    AccSeg B w t₁ (t₂ + 1) q₁ q₃ := by
  obtain ⟨hle, seg, h1, h2, hst⟩ := h
  refine ⟨by omega, fun t => if t ≤ t₂ then seg t else q₃, by simp [hle, h1],
    by simp, fun t ht1 ht2 => ?_, t₂ + 1, by omega, le_rfl, by simp [ha]⟩
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht2) with rfl | hlt
  · simp [h2, hs]
  · have hlt' : t + 1 ≤ t₂ := hlt
    simp [le_of_lt hlt, hlt', hst t ht1 hlt]

private lemma AccSeg.step {A : ℕ} {B : NBW A} {w : ℕ → Fin A} {t₁ t₂ : ℕ}
    {q₁ q₂ q₃ : Fin B.numStates} (h : AccSeg B w t₁ t₂ q₁ q₂)
    (hs : B.step q₂ (w t₂) q₃ = true) :
    AccSeg B w t₁ (t₂ + 1) q₁ q₃ := by
  obtain ⟨hlt0, seg, h1, h2, hst, ta, hta1, hta2, ha⟩ := h
  refine ⟨by omega, fun t => if t ≤ t₂ then seg t else q₃, by simp [le_of_lt hlt0, h1],
    by simp, fun t ht1 ht2 => ?_, ta, hta1, by omega, by simp [hta2, ha]⟩
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht2) with rfl | hlt
  · simp [h2, hs]
  · have hlt' : t + 1 ≤ t₂ := hlt
    simp [le_of_lt hlt, hlt', hst t ht1 hlt]

private lemma exists_child_anc {par : ℕ → ℕ} {bound : ℕ}
    (h0 : bound ≤ par 0) (hdec : ∀ x, 0 < x → x < bound → par x < x)
    {p v : ℕ} (hp : p < bound) (hv : v < bound)
    (hanc : isAncFn par bound p v = true) (hne : p ≠ v) :
    ∃ c < bound, par c = p ∧ isAncFn par bound c v = true := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    rw [isAncFn_eq_true_iff h0 hdec hp hv] at hanc
    rcases hanc with rfl | ⟨hvpos, hancp⟩
    · exact (hne rfl).elim
    · by_cases hpeq : par v = p
      · exact ⟨v, hv, hpeq, isAncFn_self _ _ _⟩
      · have hlt := hdec v hvpos hv
        obtain ⟨c, hc, hpc, hcanc⟩ := ih (par v) hlt (hlt.trans hv) hancp (Ne.symm hpeq)
        exact ⟨c, hc, hpc, (isAncFn_eq_true_iff h0 hdec hc hv).mpr (Or.inr ⟨hvpos, hcanc⟩)⟩

/-! ### Forward Direction (`(nbwToDPW B).Accepts w → B.Accepts w`) -/

private lemma root_back_reach {A : ℕ} (B : NBW A) (w : ℕ → Fin A) :
    ∀ t q, (pitermanRun B w t).inLabel 0 q = true →
      ∃ q₀, B.init q₀ = true ∧ RunSeg B w 0 t q₀ q := by
  intro t
  induction t with
  | zero =>
    intro q hq
    rw [pitermanRun_zero, pitermanInit_inLabel_zero] at hq
    exact ⟨q, hq, RunSeg.refl B w 0 q⟩
  | succ t ih =>
    intro q' hq'
    rw [pitermanRun_succ, pitermanStep_inLabel_zero_iff B (pitermanRun_valid B w t) (w t)] at hq'
    obtain ⟨q, hq, hst⟩ := hq'
    obtain ⟨q₀, hinit, hseg⟩ := ih q hq
    exact ⟨q₀, hinit, hseg.step hst⟩

private theorem nbwToDPW_accepts_imp {A : ℕ} (B : NBW A) (w : ℕ → Fin A)
    (hacc : (nbwToDPW B).Accepts w) : B.Accepts w := by
  classical
  obtain ⟨e, hev, hinf, T₀, hbdd⟩ := hacc
  simp only [nbwToDPW_prio_run] at hinf hbdd
  -- Every even priority occurring at `t + 1` has the form `2 * v + 2`.
  have hePos : 1 ≤ e := by
    obtain ⟨t', ht', heq⟩ := hinf 1
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t' ≠ 0)
    rw [pitermanRun_succ] at heq
    have : 1 ≤ (pitermanStep B (pitermanRun B w t) (w t)).prio := by
      rw [pitermanStep_prio]; omega
    omega
  obtain ⟨k₂, hk₂⟩ := hev
  have hvEx : ∃ v, e = 2 * v + 2 := ⟨k₂ - 1, by omega⟩
  obtain ⟨v, rfl⟩ := hvEx
  -- Build strictly increasing sequence of green times `g : ℕ → ℕ` with `T₀ ≤ g 0`.
  have hnext : ∀ n : ℕ, ∃ t ≥ n, (pitermanRun B w (t + 1)).prio = 2 * v + 2 := fun n => by
    obtain ⟨t', ht', heq⟩ := hinf (n + 1)
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t' ≠ 0)
    exact ⟨t, by omega, heq⟩
  let g : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ)
    (Classical.choose (hnext T₀))
    (fun _ prev => Classical.choose (hnext (prev + 1)))
  have hg0Ge : T₀ ≤ g 0 := (Classical.choose_spec (hnext T₀)).1
  have hgPrio : ∀ m, (pitermanRun B w (g m + 1)).prio = 2 * v + 2 := fun m => by
    cases m with
    | zero => exact (Classical.choose_spec (hnext T₀)).2
    | succ m => exact (Classical.choose_spec (hnext (g m + 1))).2
  have hgStrict : ∀ m, g m < g (m + 1) := fun m => by
    have := (Classical.choose_spec (hnext (g m + 1))).1
    change g m + 1 ≤ g (m + 1) at this; omega
  have hgMono : ∀ m₁ m₂, m₁ ≤ m₂ → g m₁ ≤ g m₂ := by
    intro m₁ m₂ hle
    induction m₂ with
    | zero => rw [Nat.eq_zero_of_le_zero hle]
    | succ m₂ ih =>
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · have := ih (by omega); have := hgStrict m₂; omega
  have hgBdd : ∀ t ≥ g 0, 2 * v + 2 ≤ (pitermanRun B w (t + 1)).prio := fun t ht =>
    hbdd (t + 1) (by omega)
  -- Stability of node `v` for all `t ≥ g 0`.
  have hvLt : ∀ t ≥ g 0, v < (pitermanRun B w t).k := by
    intro t ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      exact (pitermanStep_prio_eq_even B (pitermanRun_valid B w (g 0)) (w (g 0)) (hgPrio 0)).1
    | succ d ih =>
      have h1 := ih (by omega)
      have hpr := hgBdd (g 0 + d) (by omega)
      exact (pitermanStep_prio_ge_even B (pitermanRun B w (g 0 + d)) (w (g 0 + d)) h1 hpr).2.2.2
  have hvStable : ∀ t ≥ g 0,
      pitAlive B (pitermanRun B w t) (w t) v = true ∧
      pitRank B (pitermanRun B w t) (w t) v = v := by
    intro t ht
    have h := pitermanStep_prio_ge_even B (pitermanRun B w t) (w t) (hvLt t ht) (hgBdd t ht)
    exact ⟨h.1 v le_rfl, h.2.2.1⟩
  -- Single-step backward predecessor in node `v`.
  have hbackStep : ∀ t ≥ g 0, ∀ q',
      (pitermanRun B w (t + 1)).inLabel v q' = true →
      ∃ q, (pitermanRun B w t).inLabel v q = true ∧ B.step q (w t) q' = true := by
    intro t ht q' hin
    have hT := pitermanRun_valid B w t
    have hvk := hvLt t ht
    obtain ⟨hal, hrk⟩ := hvStable t ht
    rw [pitermanRun_succ, ← hrk, pitermanStep_inLabel_iff B hT (w t) (by omega) hal q'] at hin
    have hl1 := ((isAncFn_pitLoc2_iff B hT (w t) q' (by omega)).mp hin).1
    rw [pitInL1_eq] at hl1
    simp only [hvk, ↓reduceIte, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true] at hl1
    exact hl1
  -- Multi-step backward reachability in `v` from `g m + 1`.
  have hreachV : ∀ m t, g m + 1 ≤ t → ∀ q, (pitermanRun B w t).inLabel v q = true →
      ∃ q₁, (pitermanRun B w (g m + 1)).inLabel v q₁ = true ∧ RunSeg B w (g m + 1) t q₁ q := by
    intro m t ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction d with
    | zero =>
      intro q hq; exact ⟨q, hq, RunSeg.refl B w (g m + 1) q⟩
    | succ d ih =>
      intro q' hq'
      have hge0 : g 0 ≤ g m + 1 + d := by have := hgMono 0 m (Nat.zero_le _); omega
      obtain ⟨q, hq, hst⟩ := hbackStep (g m + 1 + d) hge0 q' hq'
      obtain ⟨q₁, hq₁, hseg⟩ := ih (by omega) q hq
      exact ⟨q₁, hq₁, hseg.step hst⟩
  -- Key accepting-segment invariant between `g m + 1` and `g (m + 1) + 1`.
  have haccStep : ∀ m, ∀ q', (pitermanRun B w (g (m + 1) + 1)).inLabel v q' = true →
      ∃ q₁, (pitermanRun B w (g m + 1)).inLabel v q₁ = true ∧
        AccSeg B w (g m + 1) (g (m + 1) + 1) q₁ q' := by
    intro m
    have hInv : ∀ t, g m + 1 ≤ t → ∀ q,
        (pitermanRun B w t).inLabel v q = true → (pitermanRun B w t).loc q ≠ v →
        ∃ q₁, (pitermanRun B w (g m + 1)).inLabel v q₁ = true ∧ AccSeg B w (g m + 1) t q₁ q := by
      intro t ht
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
      induction d with
      | zero =>
        intro q hq hne
        simp only [Nat.add_zero] at hq hne
        have heq := (pitermanStep_prio_eq_even B (pitermanRun_valid B w (g m)) (w (g m))
          (hgPrio m)).2.2.2.2.2 q hq
        exact (hne heq).elim
      | succ d ih =>
        intro q' hq' hne'
        set t₀ := g m + 1 + d
        have ht₀Ge : g 0 ≤ t₀ := by have := hgMono 0 m (Nat.zero_le _); omega
        have hT := pitermanRun_valid B w t₀
        have hvk := hvLt t₀ ht₀Ge
        obtain ⟨hal, hrk⟩ := hvStable t₀ ht₀Ge
        have hanc2 : isAncFn (pitPar1 (pitermanRun B w t₀)) (2 * (pitermanRun B w t₀).k) v
            (pitLoc2 B (pitermanRun B w t₀) (w t₀) q') = true := by
          rw [← hrk] at hq'
          exact (pitermanStep_inLabel_iff B hT (w t₀) (by omega) hal q').mp hq'
        have hv2Lt : pitLoc2 B (pitermanRun B w t₀) (w t₀) q' < 2 * (pitermanRun B w t₀).k := by
          rcases pitLoc2_lt_or_sentinel B hT (w t₀) q' with hlt | hs
          · exact hlt
          · have hk := hT.1; rw [hs, isAncFn_of_ge (by omega) (by omega)] at hanc2; cases hanc2
        have hne2 : v ≠ pitLoc2 B (pitermanRun B w t₀) (w t₀) q' := by
          intro heq
          have hloc3Eq : pitLoc3 B (pitermanRun B w t₀) (w t₀) q' = v := by
            obtain ⟨hwLt, hwAnc, _, hwCase⟩ := pitLoc3_spec B hT (w t₀) q' hv2Lt
            rw [← heq] at hwAnc
            have hle := isAncFn_le hT.pitPar1_zero hT.pitPar1_dec hwLt (by omega) hwAnc
            rcases eq_or_lt_of_le hle with hEq | hlt
            · exact hEq
            · rcases hwCase with hgw | ⟨hwv, _⟩
              · have hng := (pitermanStep_prio_ge_even B (pitermanRun B w t₀) (w t₀) hvk
                  (hgBdd t₀ ht₀Ge)).2.1 _ hlt
                rw [hgw] at hng; cases hng
              · omega
          have : (pitermanRun B w (t₀ + 1)).loc q' = v := by
            change (pitermanStep B (pitermanRun B w t₀) (w t₀)).loc q' = v
            rw [pitermanStep_loc, hloc3Eq]
            have hv2k : v < 2 * (pitermanRun B w t₀).k := by omega
            simp [hv2k, hrk]
          exact hne' this
        obtain ⟨c, hcLt, hpc, hcAnc⟩ := exists_child_anc hT.pitPar1_zero hT.pitPar1_dec
          (by omega) hv2Lt hanc2 hne2
        have hcl1 := ((isAncFn_pitLoc2_iff B hT (w t₀) q' hcLt).mp hcAnc).1
        by_cases hck : c < (pitermanRun B w t₀).k
        · rw [pitInL1_eq] at hcl1
          simp only [hck, ↓reduceIte, List.any_eq_true, List.mem_finRange, true_and,
            Bool.and_eq_true] at hcl1
          obtain ⟨q, hqc, hst⟩ := hcl1
          have hcPos : 0 < c := by
            by_contra hc0
            have hcz : c = 0 := by omega
            subst hcz; have := hT.pitPar1_zero; omega
          have hparC : (pitermanRun B w t₀).parFn c = v := by
            rw [pitPar1_eq] at hpc
            simp only [show c ≠ 0 by omega, hck, ↓reduceIte] at hpc; exact hpc
          have hvc : v < c := by rw [← hparC]; exact hT.parFn_dec c hcPos hck
          have hlocLt : (pitermanRun B w t₀).loc q < (pitermanRun B w t₀).k := by
            rcases hT.2.2.1 q with hlt | hs
            · exact hlt
            · rw [PitermanTree.inLabel_eq] at hqc
              simp only [hck, decide_true, Bool.true_and] at hqc
              rw [hs, isAncFn_of_ge hck hT.1] at hqc; cases hqc
          have hancC : isAncFn (pitermanRun B w t₀).parFn (pitermanRun B w t₀).k c
              ((pitermanRun B w t₀).loc q) = true := by
            rw [PitermanTree.inLabel_eq] at hqc; simpa [hck] using hqc
          have hqv : (pitermanRun B w t₀).inLabel v q = true := by
            rw [PitermanTree.inLabel_eq]
            simp only [hvk, decide_true, Bool.true_and]
            exact isAncFn_trans hT.parFn_zero hT.parFn_dec hvk hck hlocLt
              ((isAncFn_eq_true_iff hT.parFn_zero hT.parFn_dec hvk hck).mpr
                (Or.inr ⟨hcPos, by rw [hparC]; exact isAncFn_self _ _ _⟩)) hancC
          have hqNe : (pitermanRun B w t₀).loc q ≠ v := by
            have := isAncFn_le hT.parFn_zero hT.parFn_dec hck hlocLt hancC; omega
          obtain ⟨q₁, hq₁, haccSeg⟩ := ih (by omega) q hqv hqNe
          exact ⟨q₁, hq₁, haccSeg.step hst⟩
        · rw [pitInL1_eq] at hcl1
          simp only [hck, ↓reduceIte, hcLt, Bool.and_eq_true, List.any_eq_true, List.mem_finRange,
            true_and] at hcl1
          have hcmk : c - (pitermanRun B w t₀).k = v := by
            rw [pitPar1_eq] at hpc
            have hcNe0 : c ≠ 0 := by omega
            simp only [hcNe0, hck, hcLt, ↓reduceIte] at hpc; exact hpc
          rw [hcmk] at hcl1
          obtain ⟨haccQ', q, hqv, hst⟩ := hcl1
          obtain ⟨q₁, hq₁, hseg⟩ := hreachV m t₀ (by omega) q hqv
          exact ⟨q₁, hq₁, hseg.step_acc hst haccQ'⟩
    -- At `t = g (m + 1)`, node `v` turns green, so every `q' ∈ L_{g(m+1)+1}(v)` descends strictly
    -- below `v` in `loc₂`!
    intro q' hq'
    set t₁ := g (m + 1)
    have ht₁Ge : g m + 1 ≤ t₁ := by have := hgStrict m; omega
    have ht₁Ge0 : g 0 ≤ t₁ := by have := hgMono 0 (m + 1) (Nat.zero_le _); omega
    have hT := pitermanRun_valid B w t₁
    obtain ⟨hvk, hal, hgv, hrk, _, _⟩ := pitermanStep_prio_eq_even B hT (w t₁) (hgPrio (m + 1))
    have hanc2 : isAncFn (pitPar1 (pitermanRun B w t₁)) (2 * (pitermanRun B w t₁).k) v
        (pitLoc2 B (pitermanRun B w t₁) (w t₁) q') = true := by
      rw [← hrk] at hq'
      exact (pitermanStep_inLabel_iff B hT (w t₁) (by omega) hal q').mp hq'
    have hv2Lt : pitLoc2 B (pitermanRun B w t₁) (w t₁) q' < 2 * (pitermanRun B w t₁).k := by
      rcases pitLoc2_lt_or_sentinel B hT (w t₁) q' with hlt | hs
      · exact hlt
      · have hk := hT.1; rw [hs, isAncFn_of_ge (by omega) (by omega)] at hanc2; cases hanc2
    have hne2 : v ≠ pitLoc2 B (pitermanRun B w t₁) (w t₁) q' := by
      rw [pitGreen_eq] at hgv
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
        bne_iff_ne] at hgv
      exact Ne.symm (hgv.2 q')
    obtain ⟨c, hcLt, hpc, hcAnc⟩ := exists_child_anc hT.pitPar1_zero hT.pitPar1_dec
      (by omega) hv2Lt hanc2 hne2
    have hcl1 := ((isAncFn_pitLoc2_iff B hT (w t₁) q' hcLt).mp hcAnc).1
    by_cases hck : c < (pitermanRun B w t₁).k
    · rw [pitInL1_eq] at hcl1
      simp only [hck, ↓reduceIte, List.any_eq_true, List.mem_finRange, true_and,
        Bool.and_eq_true] at hcl1
      obtain ⟨q, hqc, hst⟩ := hcl1
      have hcPos : 0 < c := by
        by_contra hc0
        have hcz : c = 0 := by omega
        subst hcz; have := hT.pitPar1_zero; omega
      have hparC : (pitermanRun B w t₁).parFn c = v := by
        rw [pitPar1_eq] at hpc
        simp only [show c ≠ 0 by omega, hck, ↓reduceIte] at hpc; exact hpc
      have hvc : v < c := by rw [← hparC]; exact hT.parFn_dec c hcPos hck
      have hlocLt : (pitermanRun B w t₁).loc q < (pitermanRun B w t₁).k := by
        rcases hT.2.2.1 q with hlt | hs
        · exact hlt
        · rw [PitermanTree.inLabel_eq] at hqc
          simp only [hck, decide_true, Bool.true_and] at hqc
          rw [hs, isAncFn_of_ge hck hT.1] at hqc; cases hqc
      have hancC : isAncFn (pitermanRun B w t₁).parFn (pitermanRun B w t₁).k c
          ((pitermanRun B w t₁).loc q) = true := by
        rw [PitermanTree.inLabel_eq] at hqc; simpa [hck] using hqc
      have hqv : (pitermanRun B w t₁).inLabel v q = true := by
        rw [PitermanTree.inLabel_eq]
        simp only [hvk, decide_true, Bool.true_and]
        exact isAncFn_trans hT.parFn_zero hT.parFn_dec hvk hck hlocLt
          ((isAncFn_eq_true_iff hT.parFn_zero hT.parFn_dec hvk hck).mpr
            (Or.inr ⟨hcPos, by rw [hparC]; exact isAncFn_self _ _ _⟩)) hancC
      have hqNe : (pitermanRun B w t₁).loc q ≠ v := by
        have := isAncFn_le hT.parFn_zero hT.parFn_dec hck hlocLt hancC; omega
      obtain ⟨q₁, hq₁, haccSeg⟩ := hInv t₁ ht₁Ge q hqv hqNe
      exact ⟨q₁, hq₁, haccSeg.step hst⟩
    · rw [pitInL1_eq] at hcl1
      simp only [hck, ↓reduceIte, hcLt, Bool.and_eq_true, List.any_eq_true, List.mem_finRange,
        true_and] at hcl1
      have hcmk : c - (pitermanRun B w t₁).k = v := by
        rw [pitPar1_eq] at hpc
        have hcNe0 : c ≠ 0 := by omega
        simp only [hcNe0, hck, hcLt, ↓reduceIte] at hpc; exact hpc
      rw [hcmk] at hcl1
      obtain ⟨haccQ', q, hqv, hst⟩ := hcl1
      obtain ⟨q₁, hq₁, hseg⟩ := hreachV m t₁ ht₁Ge q hqv
      exact ⟨q₁, hq₁, hseg.step_acc hst haccQ'⟩
  -- Finite-branching König extraction across the green levels `m = 0, 1, 2, ...`.
  let Chain : ℕ → ℕ → Fin B.numStates → Fin B.numStates → Prop :=
    fun m d => Nat.rec (motive := fun _ => ℕ → Fin B.numStates → Fin B.numStates → Prop)
      (fun m' a b => a = b ∧ (pitermanRun B w (g m' + 1)).inLabel v a = true)
      (fun _ ih m' a c => (pitermanRun B w (g m' + 1)).inLabel v a = true ∧
        ∃ b, AccSeg B w (g m' + 1) (g (m' + 1) + 1) a b ∧ ih (m' + 1) b c)
      d m
  have hChainIn : ∀ d m q₁ q₂, Chain m d q₁ q₂ →
      (pitermanRun B w (g m + 1)).inLabel v q₁ = true := by
    intro d
    cases d with
    | zero => intro m q₁ q₂ h; exact h.2
    | succ d => intro m q₁ q₂ h; exact h.1
  have hChainBack : ∀ d m q₂, (pitermanRun B w (g (m + d) + 1)).inLabel v q₂ = true →
      ∃ q₁, Chain m d q₁ q₂ := by
    intro d
    induction d with
    | zero => intro m q₂ hq₂; exact ⟨q₂, rfl, hq₂⟩
    | succ d ih =>
      intro m q₂ hq₂
      have hq₂' : (pitermanRun B w (g ((m + 1) + d) + 1)).inLabel v q₂ = true := by
        simpa [Nat.add_assoc, Nat.add_comm 1 d] using hq₂
      obtain ⟨b, hch⟩ := ih (m + 1) q₂ hq₂'
      have hb : (pitermanRun B w (g (m + 1) + 1)).inLabel v b = true := hChainIn d (m + 1) b q₂ hch
      obtain ⟨q₁, hq₁, hseg⟩ := haccStep m b hb
      exact ⟨q₁, hq₁, b, hseg, hch⟩
  have hChainDown : ∀ d₁ d₂, d₁ ≤ d₂ → ∀ m q₁ q₂, Chain m d₂ q₁ q₂ →
      ∃ q₃, Chain m d₁ q₁ q₃ := by
    intro d₁
    induction d₁ with
    | zero =>
      intro d₂ _ m q₁ q₂ hch
      exact ⟨q₁, rfl, hChainIn d₂ m q₁ q₂ hch⟩
    | succ d₁ ih =>
      intro d₂ hle m q₁ q₂ hch
      obtain ⟨d₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₂ ≠ 0)
      obtain ⟨hq₁, b, hseg, hch'⟩ := hch
      obtain ⟨q₃, hch3⟩ := ih d₂' (by omega) (m + 1) b q₂ hch'
      exact ⟨q₃, hq₁, b, hseg, hch3⟩
  have hPigeon : ∀ (P : Fin B.numStates → ℕ → Prop),
      (∀ q d₁ d₂, d₁ ≤ d₂ → P q d₂ → P q d₁) →
      (∀ d, ∃ q, P q d) → ∃ q, ∀ d, P q d := by
    intro P hdown hex
    by_contra hno
    push Not at hno
    choose D hD using hno
    let Dmax := (Finset.univ : Finset (Fin B.numStates)).sup D
    obtain ⟨q, hq⟩ := hex Dmax
    have hle : D q ≤ Dmax := Finset.le_sup (f := D) (Finset.mem_univ q)
    exact hD q (hdown q (D q) Dmax hle hq)
  let InfExt : ℕ → Fin B.numStates → Prop := fun m q => ∀ d, ∃ q', Chain m d q q'
  have hInf0 : ∃ q₀, InfExt 0 q₀ := by
    apply hPigeon (fun q d => ∃ q', Chain 0 d q q')
    · intro q d₁ d₂ hle ⟨q', hch⟩; exact hChainDown d₁ d₂ hle 0 q q' hch
    · intro d
      have hvk : v < (pitermanRun B w (g d + 1)).k :=
        hvLt (g d + 1) (by have := hgMono 0 d (Nat.zero_le _); omega)
      obtain ⟨q₂, hloc2⟩ := (pitermanRun_valid B w (g d + 1)).2.2.2.1 v hvk
      have hq₂ : (pitermanRun B w (g (0 + d) + 1)).inLabel v q₂ = true := by
        simp only [Nat.zero_add]
        rw [PitermanTree.inLabel_eq, hloc2]; simp [hvk, isAncFn_self]
      obtain ⟨q₁, hch⟩ := hChainBack d 0 q₂ hq₂
      exact ⟨q₁, q₂, hch⟩
  have hInfStep : ∀ m q, InfExt m q →
      ∃ b, AccSeg B w (g m + 1) (g (m + 1) + 1) q b ∧ InfExt (m + 1) b := by
    intro m q hinfM
    have hEx : ∃ b, ∀ d, AccSeg B w (g m + 1) (g (m + 1) + 1) q b ∧ ∃ q', Chain (m + 1) d b q' := by
      apply hPigeon
      · intro b d₁ d₂ hle ⟨hseg, q', hch⟩
        exact ⟨hseg, hChainDown d₁ d₂ hle (m + 1) b q' hch⟩
      · intro d
        obtain ⟨q', _, b, hseg, hch⟩ := hinfM (d + 1)
        exact ⟨b, hseg, q', hch⟩
    obtain ⟨b, hb⟩ := hEx
    exact ⟨b, (hb 0).1, fun d => (hb d).2⟩
  -- Build infinite sequence of states `Q m` with `InfExt m (Q m)` and `AccSeg` between levels.
  let Qpair : (m : ℕ) → { q : Fin B.numStates // InfExt m q } :=
    Nat.rec (motive := fun m => { q : Fin B.numStates // InfExt m q })
      ⟨Classical.choose hInf0, Classical.choose_spec hInf0⟩
      (fun m prev =>
        ⟨Classical.choose (hInfStep m prev.1 prev.2),
          (Classical.choose_spec (hInfStep m prev.1 prev.2)).2⟩)
  let Q : ℕ → Fin B.numStates := fun m => (Qpair m).1
  have hQAcc : ∀ m, AccSeg B w (g m + 1) (g (m + 1) + 1) (Q m) (Q (m + 1)) := fun m =>
    (Classical.choose_spec (hInfStep m (Qpair m).1 (Qpair m).2)).1
  have hQ0In : (pitermanRun B w (g 0 + 1)).inLabel v (Q 0) = true := by
    obtain ⟨q', hch⟩ := (Qpair 0).2 0
    exact hChainIn 0 0 (Q 0) q' hch
  have hQ0Root : (pitermanRun B w (g 0 + 1)).inLabel 0 (Q 0) = true := by
    have hT := pitermanRun_valid B w (g 0 + 1)
    rw [PitermanTree.inLabel_eq] at hQ0In ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ0In ⊢
    have hlocLt : (pitermanRun B w (g 0 + 1)).loc (Q 0) < (pitermanRun B w (g 0 + 1)).k := by
      rcases hT.2.2.1 (Q 0) with hlt | hs
      · exact hlt
      · rw [hs, isAncFn_of_ge hQ0In.1 hT.1] at hQ0In; cases hQ0In.2
    exact ⟨by omega, isAncFn_zero hT.parFn_zero hT.parFn_dec hlocLt⟩
  obtain ⟨q_init, hqInit, _, seg₀, hseg₀0, hseg₀End, hseg₀Step⟩ :=
    root_back_reach B w (g 0 + 1) (Q 0) hQ0Root
  have hsegM : ∀ m, ∃ seg : ℕ → Fin B.numStates,
      seg (g m + 1) = Q m ∧ seg (g (m + 1) + 1) = Q (m + 1) ∧
      (∀ t, g m + 1 ≤ t → t < g (m + 1) + 1 → B.step (seg t) (w t) (seg (t + 1)) = true) ∧
      ∃ ta, g m + 1 < ta ∧ ta ≤ g (m + 1) + 1 ∧ B.accept (seg ta) = true := fun m => (hQAcc m).2
  choose seg hsegStart hsegEnd hsegStep hsegAcc using hsegM
  have hgGrow : ∀ m, g 0 + m ≤ g m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => have := hgStrict m; omega
  have hExM : ∀ t, ∃ m, t < g (m + 1) + 1 := fun t =>
    ⟨t, by have := hgGrow (t + 1); omega⟩
  -- Stitch `seg₀` and `seg m` into a single infinite accepting run `r`.
  let r : ℕ → Fin B.numStates := fun t =>
    if t ≤ g 0 + 1 then seg₀ t else seg (Nat.find (hExM t)) t
  have hrInterval : ∀ m t, g m + 1 ≤ t → t ≤ g (m + 1) + 1 → r t = seg m t := by
    intro m t ht1 ht2
    rcases eq_or_lt_of_le ht2 with rfl | hlt2
    · by_cases hle0 : g (m + 1) + 1 ≤ g 0 + 1
      · have := hgGrow (m + 1); omega
      · have hfind : Nat.find (hExM (g (m + 1) + 1)) = m + 1 := by
          apply le_antisymm
          · exact Nat.find_le (by have := hgStrict (m + 1); omega)
          · by_contra hlt
            have hspec := Nat.find_spec (hExM (g (m + 1) + 1))
            have hle' := hgMono (Nat.find (hExM (g (m + 1) + 1)) + 1) (m + 1) (by omega)
            omega
        simp only [r, hle0, ↓reduceIte, hfind, hsegStart, hsegEnd]
    · by_cases hle0 : t ≤ g 0 + 1
      · have hm0 : m = 0 := by
          by_contra hmne
          have := hgGrow m; omega
        subst hm0
        have htEq : t = g 0 + 1 := by omega
        subst htEq
        simp only [r, le_rfl, ↓reduceIte, hseg₀End, hsegStart]
      · have hfind : Nat.find (hExM t) = m := by
          apply le_antisymm
          · exact Nat.find_le hlt2
          · by_contra hlt
            have hspec := Nat.find_spec (hExM t)
            have hle' := hgMono (Nat.find (hExM t) + 1) m (by omega)
            omega
        simp only [r, hle0, ↓reduceIte, hfind]
  refine ⟨r, ⟨?_, ?_⟩, ?_⟩
  · simp only [r, Nat.zero_le, ↓reduceIte, hseg₀0, hqInit]
  · intro t
    by_cases hlt0 : t < g 0 + 1
    · have h1 : t ≤ g 0 + 1 := le_of_lt hlt0
      have h2 : t + 1 ≤ g 0 + 1 := hlt0
      simp only [r, h1, h2, ↓reduceIte]
      exact hseg₀Step t (Nat.zero_le _) hlt0
    · let m := Nat.find (hExM t)
      have hltM : t < g (m + 1) + 1 := Nat.find_spec (hExM t)
      have hgeM : g m + 1 ≤ t := by
        cases hm : m with
        | zero => omega
        | succ m' =>
          have hmin := Nat.find_min (hExM t) (m := m') (by omega)
          omega
      rw [hrInterval m t hgeM (le_of_lt hltM), hrInterval m (t + 1) (by omega) hltM]
      exact hsegStep m t hgeM hltM
  · intro t
    obtain ⟨ta, hta1, hta2, htaAcc⟩ := hsegAcc t
    have hgt : g t + 1 ≥ t := by have := hgGrow t; omega
    refine ⟨ta, by omega, ?_⟩
    rw [hrInterval t ta (le_of_lt hta1) hta2]
    exact htaAcc

/-! ### Backward Direction (`B.Accepts w → (nbwToDPW B).Accepts w`) -/

private theorem nbwToDPW_accepts_of {A : ℕ} (B : NBW A) (w : ℕ → Fin A)
    (hacc : B.Accepts w) : (nbwToDPW B).Accepts w := by
  classical
  obtain ⟨r, ⟨hinit, hstep⟩, hinfAcc⟩ := hacc
  by_contra hnot
  rw [DPW.not_accepts_iff] at hnot
  obtain ⟨o, hodd, hoinf, T₀, hobdd⟩ := hnot
  simp only [nbwToDPW_prio_run] at hoinf hobdd
  obtain ⟨u, rfl⟩ := hodd
  have huLe : u ≤ B.numStates := by
    obtain ⟨t', _, heq⟩ := hoinf 0
    have hlt := (pitermanRun_valid B w t').2.2.2.2
    omega
  -- Root `0` contains `r t` at every time `t`.
  have hroot : ∀ t, (pitermanRun B w t).inLabel 0 (r t) = true := by
    intro t
    induction t with
    | zero => rw [pitermanRun_zero, pitermanInit_inLabel_zero]; exact hinit
    | succ t ih =>
      rw [pitermanRun_succ, pitermanStep_inLabel_zero_iff B (pitermanRun_valid B w t) (w t)]
      exact ⟨r t, ih, hstep t⟩
  have h0Alive : ∀ t, pitAlive B (pitermanRun B w t) (w t) 0 = true := by
    intro t
    have hT := pitermanRun_valid B w t
    have hin := hroot (t + 1)
    have hk' : 0 < (pitermanRun B w (t + 1)).k := by
      rw [PitermanTree.inLabel_eq] at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      exact hin.1
    have h1 := pitInvRank_spec B (pitermanRun B w t) (w t) hk'
    rw [pitInvRank_zero B hT (w t) hk'] at h1
    exact h1.2.1
  have huPos : 0 < u := by
    by_contra hu0
    have huz : u = 0 := by omega
    subst huz
    obtain ⟨t', ht', heq⟩ := hoinf 1
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t' ≠ 0)
    have hNpos : 0 < B.numStates := by have := (r 0).isLt; omega
    have hdead := (pitermanStep_prio_eq_odd B (pitermanRun B w t) (w t) hNpos heq).2
    rw [h0Alive t] at hdead; cases hdead
  -- Inductive claim: for every `d ≤ B.numStates`, there exists `T ≥ T₀` and `v` with
  -- `d ≤ v < u` and `∀ t ≥ T, (pitermanRun B w t).inLabel v (r t) = true`.
  have hind : ∀ d ≤ B.numStates, ∃ T ≥ T₀, ∃ v, d ≤ v ∧ v < u ∧
      ∀ t ≥ T, (pitermanRun B w t).inLabel v (r t) = true := by
    intro d
    induction d with
    | zero => intro _; exact ⟨T₀, le_rfl, 0, le_rfl, huPos, fun t _ => hroot t⟩
    | succ d ih =>
      intro hd
      obtain ⟨T, hTT₀, v, hdv, hvu, hvin⟩ := ih (by omega)
      -- Wait for the next accepting step `t₁ + 1` with `t₁ ≥ T`.
      obtain ⟨t₁', ht₁', hacc1⟩ := hinfAcc (T + 1)
      obtain ⟨t₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t₁' ≠ 0)
      have ht₁T : T ≤ t₁ := by omega
      -- Helper: at any `t ≥ T`, `v` is stable (`alive`, `¬ green`, `rank v = v`).
      have hvSt : ∀ t ≥ T, v < (pitermanRun B w t).k ∧
          pitAlive B (pitermanRun B w t) (w t) v = true ∧
          pitGreen B (pitermanRun B w t) (w t) v = false ∧
          pitRank B (pitermanRun B w t) (w t) v = v := by
        intro t ht
        have hin := hvin t ht
        have hvk : v < (pitermanRun B w t).k := by
          rw [PitermanTree.inLabel_eq] at hin
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
          exact hin.1
        have hpr : 2 * u + 1 ≤ (pitermanRun B w (t + 1)).prio := hobdd (t + 1) (by omega)
        exact ⟨hvk, pitermanStep_prio_ge_odd B (pitermanRun B w t) (w t) hpr v hvu hvk⟩
      -- For `t ≥ T` and child `c` of `v` in `pitPar1` with `r (t + 1) ∈ L₁(c)`, produce child `c'`
      -- of `v` in `pitermanRun (t + 1)` with `c' ≤ c` containing `r (t + 1)`.
      have hstepChild : ∀ t ≥ T, ∀ c < 2 * (pitermanRun B w t).k,
          pitPar1 (pitermanRun B w t) c = v →
          pitInL1 B (pitermanRun B w t) (w t) c (r (t + 1)) = true →
          ∃ c', c' < (pitermanRun B w (t + 1)).k ∧
            (pitermanRun B w (t + 1)).parFn c' = v ∧
            (pitermanRun B w (t + 1)).inLabel c' (r (t + 1)) = true ∧
            c' ≤ c ∧
            (c' = c → c < (pitermanRun B w t).k →
              ∀ y ≤ c, pitAlive B (pitermanRun B w t) (w t) y = true) := by
        intro t ht c hcLt hpc hcl1
        have hT := pitermanRun_valid B w t
        obtain ⟨hvk, halv, hngv, hrkv⟩ := hvSt t ht
        have hancV : isAncFn (pitPar1 (pitermanRun B w t)) (2 * (pitermanRun B w t).k) v
            (pitLoc2 B (pitermanRun B w t) (w t) (r (t + 1))) = true := by
          have hin' := hvin (t + 1) (by omega)
          rw [← hrkv] at hin'
          exact (pitermanStep_inLabel_iff B hT (w t) (by omega) halv (r (t + 1))).mp hin'
        have hv2Lt : pitLoc2 B (pitermanRun B w t) (w t) (r (t + 1)) <
            2 * (pitermanRun B w t).k := by
          rcases pitLoc2_lt_or_sentinel B hT (w t) (r (t + 1)) with hlt | hs
          · exact hlt
          · have hk := hT.1; rw [hs, isAncFn_of_ge (by omega) (by omega)] at hancV; cases hancV
        have hneV : v ≠ pitLoc2 B (pitermanRun B w t) (w t) (r (t + 1)) := by
          intro heq
          have h0 : 0 < (pitermanRun B w t).k ∧
              pitInL1 B (pitermanRun B w t) (w t) 0 (r (t + 1)) = true := by
            have := ((isAncFn_pitLoc2_iff B hT (w t) (r (t + 1)) (by omega)).mp
              (isAncFn_zero hT.pitPar1_zero hT.pitPar1_dec hv2Lt)).1
            exact ⟨by omega, this⟩
          have hno := (pitLoc2_fixed B hT (w t) (r (t + 1)) h0).2.2 c hcLt (hpc.trans heq)
          rw [hcl1] at hno; cases hno
        obtain ⟨c₀, hc₀Lt, hpc₀, hc₀Anc⟩ := exists_child_anc hT.pitPar1_zero hT.pitPar1_dec
          (by omega) hv2Lt hancV hneV
        have hc₀Min := ((isAncFn_pitLoc2_iff B hT (w t) (r (t + 1)) hc₀Lt).mp hc₀Anc).2
        have hc₀Pos : 0 < c₀ := by
          by_contra h0
          have hc0 : c₀ = 0 := by omega
          subst hc0; have := hT.pitPar1_zero; omega
        have hc₀Le : c₀ ≤ c := by
          by_contra hgt
          rcases hc₀Min with h0 | ⟨_, hmin⟩
          · omega
          · have hfalse := hmin c (by omega) (hpc.trans hpc₀.symm)
            rw [hcl1] at hfalse; cases hfalse
        have hc₀Al : pitAlive B (pitermanRun B w t) (w t) c₀ = true := by
          rw [pitAlive_iff B hT (w t) hc₀Lt]
          refine ⟨?_, fun y hy hyAnc => ?_⟩
          · simp only [pitNonempty2_eq, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
              List.mem_finRange, true_and]
            exact ⟨hc₀Lt, r (t + 1), hc₀Anc⟩
          · rw [isAncFn_eq_true_iff hT.pitPar1_zero hT.pitPar1_dec (hy.trans hc₀Lt) hc₀Lt] at hyAnc
            rcases hyAnc with rfl | ⟨_, hyPar⟩
            · omega
            · rw [hpc₀] at hyPar
              have hyv := isAncFn_le hT.pitPar1_zero hT.pitPar1_dec
                (hy.trans hc₀Lt) (by omega) hyPar
              rcases eq_or_lt_of_le hyv with rfl | hylt
              · exact hngv
              · have hpr : 2 * u + 1 ≤ (pitermanRun B w (t + 1)).prio := hobdd (t + 1) (by omega)
                exact (pitermanStep_prio_ge_odd B (pitermanRun B w t) (w t) hpr y (by omega)
                  (by omega)).2.1
        let c' := pitRank B (pitermanRun B w t) (w t) c₀
        have hc'Lt : c' < (pitermanRun B w (t + 1)).k :=
          pitRank_lt_k' B (pitermanRun B w t) (w t) hc₀Lt hc₀Al
        have hc'Pos : 0 < c' := by
          have hal0 := h0Alive t
          have := pitRank_strictMono B (pitermanRun B w t) (w t) hc₀Pos hal0
          rw [pitRank_zero] at this; exact this
        have hparC' : (pitermanRun B w (t + 1)).parFn c' = v := by
          have hc'N : c' < B.numStates := lt_of_lt_of_le hc'Lt (pitermanRun_valid B w (t + 1)).1
          rw [PitermanTree.parFn_eq]; simp only [hc'N, ↓reduceDIte]
          change (if 0 < c' ∧ c' < (pitermanRun B w (t + 1)).k then
            pitRank B (pitermanRun B w t) (w t)
              (pitPar1 (pitermanRun B w t) (pitInvRank B (pitermanRun B w t) (w t) c'))
            else B.numStates) = v
          simp only [hc'Pos, hc'Lt, and_self, ↓reduceIte]
          dsimp only [c']
          rw [pitInvRank_pitRank B (pitermanRun B w t) (w t) hc₀Lt hc₀Al, hpc₀, hrkv]
        have hc'In : (pitermanRun B w (t + 1)).inLabel c' (r (t + 1)) = true :=
          (pitermanStep_inLabel_iff B hT (w t) hc₀Lt hc₀Al (r (t + 1))).mpr hc₀Anc
        have hrkLe : c' ≤ c₀ := pitRank_le B (pitermanRun B w t) (w t) c₀
        refine ⟨c', hc'Lt, hparC', hc'In, hrkLe.trans hc₀Le, fun hEq _ y hy => ?_⟩
        have hc₀Eq : c₀ = c := by omega
        have hrkEq : pitRank B (pitermanRun B w t) (w t) c = c := by
          rw [← hc₀Eq]; exact hEq.trans hc₀Eq.symm
        rcases eq_or_lt_of_le hy with rfl | hylt
        · rwa [← hc₀Eq]
        · exact (pitRank_eq_self_iff B (pitermanRun B w t) (w t) c).mp hrkEq y hylt
      -- At `t₁`, `r (t₁ + 1)` enters the newly spawned child `k + v`, giving a child at `t₁ + 1`.
      have hspawn : ∃ c₁, c₁ < (pitermanRun B w (t₁ + 1)).k ∧
          (pitermanRun B w (t₁ + 1)).parFn c₁ = v ∧
          (pitermanRun B w (t₁ + 1)).inLabel c₁ (r (t₁ + 1)) = true := by
        have hvk := (hvSt t₁ ht₁T).1
        have hcLt : (pitermanRun B w t₁).k + v < 2 * (pitermanRun B w t₁).k := by omega
        have hpc : pitPar1 (pitermanRun B w t₁) ((pitermanRun B w t₁).k + v) = v := by
          rw [pitPar1_eq]
          have h1 : (pitermanRun B w t₁).k + v ≠ 0 := by omega
          have h2 : ¬ ((pitermanRun B w t₁).k + v < (pitermanRun B w t₁).k) := by omega
          simp only [h1, h2, hcLt, ↓reduceIte, Nat.add_sub_cancel_left]
        have hcl1 : pitInL1 B (pitermanRun B w t₁) (w t₁) ((pitermanRun B w t₁).k + v)
            (r (t₁ + 1)) = true := by
          rw [pitInL1_eq]
          have h2 : ¬ ((pitermanRun B w t₁).k + v < (pitermanRun B w t₁).k) := by omega
          simp only [h2, ↓reduceIte, hcLt, Nat.add_sub_cancel_left, hacc1, Bool.true_and,
            List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
          exact ⟨r t₁, hvin t₁ ht₁T, hstep t₁⟩
        obtain ⟨c₁, h1, h2, h3, _, _⟩ := hstepChild t₁ ht₁T _ hcLt hpc hcl1
        exact ⟨c₁, h1, h2, h3⟩
      -- Track the weakly decreasing child sequence `cSeq m` for `t = t₁ + 1 + m`.
      have hTrack : ∀ m, ∃ c, c < (pitermanRun B w (t₁ + 1 + m)).k ∧
          (pitermanRun B w (t₁ + 1 + m)).parFn c = v ∧
          (pitermanRun B w (t₁ + 1 + m)).inLabel c (r (t₁ + 1 + m)) = true := by
        intro m
        induction m with
        | zero => exact hspawn
        | succ m ih =>
          obtain ⟨c, hck, hpc, hcin⟩ := ih
          have hcPos : 0 < c := by
            by_contra h0
            have hcz : c = 0 := by omega
            subst hcz
            have hge := (pitermanRun_valid B w (t₁ + 1 + m)).parFn_zero
            have hvk := (hvSt (t₁ + 1 + m) (by omega)).1; omega
          have hpc1 : pitPar1 (pitermanRun B w (t₁ + 1 + m)) c = v := by
            rw [pitPar1_eq]; simp [show c ≠ 0 by omega, hck, hpc]
          have hcl1 : pitInL1 B (pitermanRun B w (t₁ + 1 + m)) (w (t₁ + 1 + m)) c
              (r (t₁ + 1 + m + 1)) = true := by
            rw [pitInL1_eq]; simp only [hck, ↓reduceIte, List.any_eq_true, List.mem_finRange,
              true_and, Bool.and_eq_true]
            exact ⟨r (t₁ + 1 + m), hcin, hstep (t₁ + 1 + m)⟩
          obtain ⟨c', h1, h2, h3, _, _⟩ :=
            hstepChild (t₁ + 1 + m) (by omega) c (by omega) hpc1 hcl1
          exact ⟨c', h1, h2, h3⟩
      -- Even simpler: pick the minimum value `v'` attained by `c` across all `m : ℕ`!
      have hExVal : ∃ v', ∃ m, v' < (pitermanRun B w (t₁ + 1 + m)).k ∧
          (pitermanRun B w (t₁ + 1 + m)).parFn v' = v ∧
          (pitermanRun B w (t₁ + 1 + m)).inLabel v' (r (t₁ + 1 + m)) = true := by
        obtain ⟨c, h1, h2, h3⟩ := hTrack 0
        exact ⟨c, 0, h1, h2, h3⟩
      let v' := Nat.find hExVal
      obtain ⟨m₀, hv'k0, hv'p0, hv'in0⟩ := Nat.find_spec hExVal
      have hv'Min : ∀ c < v', ∀ m, ¬ (c < (pitermanRun B w (t₁ + 1 + m)).k ∧
          (pitermanRun B w (t₁ + 1 + m)).parFn c = v ∧
          (pitermanRun B w (t₁ + 1 + m)).inLabel c (r (t₁ + 1 + m)) = true) := by
        intro c hcv' m h
        exact Nat.find_min hExVal hcv' ⟨m, h⟩
      -- Once `v'` is attained at `T' := t₁ + 1 + m₀`, it stays at `v'` forever AND every `y ≤ v'`
      -- stays alive at every step `t ≥ T'`!
      have hv'Stay : ∀ j, v' < (pitermanRun B w (t₁ + 1 + m₀ + j)).k ∧
          (pitermanRun B w (t₁ + 1 + m₀ + j)).parFn v' = v ∧
          (pitermanRun B w (t₁ + 1 + m₀ + j)).inLabel v' (r (t₁ + 1 + m₀ + j)) = true ∧
          ∀ y ≤ v', pitAlive B (pitermanRun B w (t₁ + 1 + m₀ + j))
            (w (t₁ + 1 + m₀ + j)) y = true := by
        intro j
        have hstepJ : ∀ j, v' < (pitermanRun B w (t₁ + 1 + m₀ + j)).k ∧
            (pitermanRun B w (t₁ + 1 + m₀ + j)).parFn v' = v ∧
            (pitermanRun B w (t₁ + 1 + m₀ + j)).inLabel v' (r (t₁ + 1 + m₀ + j)) = true := by
          intro j
          induction j with
          | zero => exact ⟨hv'k0, hv'p0, hv'in0⟩
          | succ j ih =>
            obtain ⟨hck, hpc, hcin⟩ := ih
            have hcPos : 0 < v' := by
              by_contra h0
              have hv0 : v' = 0 := by omega
              rw [hv0] at hpc
              have hge := (pitermanRun_valid B w (t₁ + 1 + m₀ + j)).parFn_zero
              have hvk := (hvSt (t₁ + 1 + m₀ + j) (by omega)).1; omega
            have hpc1 : pitPar1 (pitermanRun B w (t₁ + 1 + m₀ + j)) v' = v := by
              rw [pitPar1_eq]; simp [show v' ≠ 0 by omega, hck, hpc]
            have hcl1 : pitInL1 B (pitermanRun B w (t₁ + 1 + m₀ + j)) (w (t₁ + 1 + m₀ + j)) v'
                (r (t₁ + 1 + m₀ + j + 1)) = true := by
              rw [pitInL1_eq]; simp only [hck, ↓reduceIte, List.any_eq_true, List.mem_finRange,
                true_and, Bool.and_eq_true]
              exact ⟨r (t₁ + 1 + m₀ + j), hcin, hstep (t₁ + 1 + m₀ + j)⟩
            obtain ⟨c', h1, h2, h3, hle, _⟩ :=
              hstepChild (t₁ + 1 + m₀ + j) (by omega) v' (by omega) hpc1 hcl1
            have hc'Eq : c' = v' := by
              rcases eq_or_lt_of_le hle with rfl | hlt
              · rfl
              · exact (hv'Min c' hlt (m₀ + j + 1) (by
                  simpa only [Nat.add_assoc] using And.intro h1 (And.intro h2 h3))).elim
            subst hc'Eq
            exact ⟨h1, h2, h3⟩
        obtain ⟨hck, hpc, hcin⟩ := hstepJ j
        refine ⟨hck, hpc, hcin, ?_⟩
        have hcPos : 0 < v' := by
          by_contra h0
          have hv0 : v' = 0 := by omega
          rw [hv0] at hpc
          have hge := (pitermanRun_valid B w (t₁ + 1 + m₀ + j)).parFn_zero
          have hvk := (hvSt (t₁ + 1 + m₀ + j) (by omega)).1; omega
        have hpc1 : pitPar1 (pitermanRun B w (t₁ + 1 + m₀ + j)) v' = v := by
          rw [pitPar1_eq]; simp [show v' ≠ 0 by omega, hck, hpc]
        have hcl1 : pitInL1 B (pitermanRun B w (t₁ + 1 + m₀ + j)) (w (t₁ + 1 + m₀ + j)) v'
            (r (t₁ + 1 + m₀ + j + 1)) = true := by
          rw [pitInL1_eq]; simp only [hck, ↓reduceIte, List.any_eq_true, List.mem_finRange,
            true_and, Bool.and_eq_true]
          exact ⟨r (t₁ + 1 + m₀ + j), hcin, hstep (t₁ + 1 + m₀ + j)⟩
        obtain ⟨c', h1, h2, h3, hle, halAll⟩ :=
          hstepChild (t₁ + 1 + m₀ + j) (by omega) v' (by omega) hpc1 hcl1
        have hc'Eq : c' = v' := by
          rcases eq_or_lt_of_le hle with rfl | hlt
          · rfl
          · exact (hv'Min c' hlt (m₀ + j + 1) (by
              simpa only [Nat.add_assoc] using And.intro h1 (And.intro h2 h3))).elim
        exact halAll hc'Eq hck
      have hvLtV' : v < v' := by
        have hcPos : 0 < v' := by
          by_contra h0
          have hv0 : v' = 0 := by omega
          have hv'p : (pitermanRun B w (t₁ + 1 + m₀)).parFn v' = v := hv'p0
          rw [hv0] at hv'p
          have hge := (pitermanRun_valid B w (t₁ + 1 + m₀)).parFn_zero
          have hvk := (hvSt (t₁ + 1 + m₀) (by omega)).1; omega
        rw [← hv'p0]
        exact (pitermanRun_valid B w (t₁ + 1 + m₀)).parFn_dec v' hcPos hv'k0
      have hv'LtU : v' < u := by
        rcases eq_or_lt_of_le huLe with rfl | huLtN
        · have hkLe := (pitermanRun_valid B w (t₁ + 1 + m₀)).1; omega
        · by_contra hnotLt
          have huLeV' : u ≤ v' := by omega
          obtain ⟨t', ht', heq⟩ := hoinf (t₁ + 1 + m₀ + 1)
          obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t' ≠ 0)
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : t₁ + 1 + m₀ ≤ t)
          have halU := (hv'Stay j).2.2.2 u huLeV'
          have hdeadU := (pitermanStep_prio_eq_odd B (pitermanRun B w (t₁ + 1 + m₀ + j))
            (w (t₁ + 1 + m₀ + j)) huLtN heq).2
          rw [halU] at hdeadU; cases hdeadU
      refine ⟨t₁ + 1 + m₀, by omega, v', by omega, hv'LtU, fun t ht => ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
      exact (hv'Stay j).2.2.1
  obtain ⟨_, _, v, hNv, hvu, _⟩ := hind B.numStates le_rfl
  omega

/-- Language equivalence of Piterman determinization `nbwToDPW B` and `B`. -/
theorem nbwToDPW_accepts_iff {A : ℕ} (B : NBW A) (w : ℕ → Fin A) :
    (nbwToDPW B).Accepts w ↔ B.Accepts w :=
  ⟨nbwToDPW_accepts_imp B w, nbwToDPW_accepts_of B w⟩

end

end Papers.arxiv_2307_05076
