module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouta Okabe, Takuya Mieno, Yuto Nakashima,
   Shunsuke Inenaga, Hideo Bannai, "Linear-time computation of generalized minimal absent words
   for multiple strings", arXiv:2307.01967, https://arxiv.org/abs/2307.01967. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01967.WordRAM.MawPipelines
public import Papers.arxiv_2307_01967.WordRAM.MawDecodeB10
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize

/-!
# Shared Word-RAM Unique-Zero (`B = 10` / `B = 01` / `z = 1`) MAW Pipeline

Implements `runB10Pipeline`: an `O(V + E + |MAW|)` Word-RAM emission pipeline reusing the
contiguous scratch block `mawScratchSize V E` from `MawPipelines` and proving exact equivalence
to `{w ∈ mawFamily S B | ∀ c ∈ w, c < σ}` for any unique-zero bit vector `B`
(`B i = false ↔ i = i₀`, `∃ j, j ≠ i₀`).

## Main definitions

* `Papers.arxiv_2307_01967.runB10Pipeline`, `Papers.arxiv_2307_01967.B10PipelineSafe`.

## Main results

* `runB10Pipeline_realizes`, `runB10Pipeline_spec`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

public section

/-- Shared `O(V + E + |MAW|)` Word-RAM pipeline for unique-zero bit vectors (`B = 10`, `B = 01`,
and general-`k` `z = 1`). Reuses the contiguous scratch arena `sc.scBase` of size
`mawScratchSize d.V sc.E` and appends `3 * cnt` triple words starting at `s₀.frontier`. -/
def runB10Pipeline (x : Case1EmitArgs × MawScratchArgs) : Memory.Prog ℕ := do
  let d := x.1
  let sc := x.2
  let V1 := d.V + 1
  let uH := sc.scBase
  let uC := uH + V1
  let l1H := uC + sc.E
  let l1C := l1H + V1
  let l2H := l1C + sc.E
  let l2C := l2H + V1
  let l13H := l2C + sc.E
  let l13C := l13H + V1
  let _ ← filterEdgesProg ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, uH, uC, 0, d.V, sc.E⟩
  let _ ← filterEdgesProg ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, l1H, l1C, 1, d.V, sc.E⟩
  let _ ← filterEdgesProg ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, l2H, l2C, 2, d.V, sc.E⟩
  let _ ← filterEdgesProg
    ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, l13H, l13C, 4, d.V, sc.E⟩
  let l2RootHi ← Memory.read (l2H + 1)
  let c0 ← emitSingleListProg ⟨l2C, 0, l2RootHi⟩
  let c1 ← emitCase1Prog d
  let c2 ← emitDiffLoopProg ⟨d.V, d.Tlen, 3, d.sepFlag, d.parent, d.depth, d.rep, d.origPos, d.cls,
    uH, uC, l1H, l1C⟩
  let c3 ← emitDiffLoopProg ⟨d.V, d.Tlen, 1, d.sepFlag, d.parent, d.depth, d.rep, d.origPos, d.cls,
    uH, uC, l13H, l13C⟩
  pure (c0 + c1 + c2 + c3)

/-- Safety precondition for `runB10Pipeline`. -/
def B10PipelineSafe (w : ℕ) (x : Case1EmitArgs × MawScratchArgs) (s₀ : Memory.State) : Prop :=
  let d := x.1
  let sc := x.2
  let V1 := d.V + 1
  let uH := sc.scBase
  let uC := uH + V1
  let l1H := uC + sc.E
  let l1C := l1H + V1
  let l2H := l1C + sc.E
  let l2C := l2H + V1
  let l13H := l2C + sc.E
  let l13C := l13H + V1
  let fd0 : FilterEdgesArgs :=
    ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, uH, uC, 0, d.V, sc.E⟩
  let s₁ := (Memory.spec 0).clientState s₀ (filterEdgesProg fd0)
  let fd1 : FilterEdgesArgs :=
    ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, l1H, l1C, 1, d.V, sc.E⟩
  let s₂ := (Memory.spec 0).clientState s₁ (filterEdgesProg fd1)
  let fd2 : FilterEdgesArgs :=
    ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, l2H, l2C, 2, d.V, sc.E⟩
  let s₃ := (Memory.spec 0).clientState s₂ (filterEdgesProg fd2)
  let fd3 : FilterEdgesArgs :=
    ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, l13H, l13C, 4, d.V, sc.E⟩
  let s₄ := (Memory.spec 0).clientState s₃ (filterEdgesProg fd3)
  let l2RootHi := s₄.mem (l2H + 1)
  let q0 := emitSingleListProg ⟨l2C, 0, l2RootHi⟩
  let s₅ := (Memory.spec 0).clientState s₄ q0
  let c0 := (Memory.spec 0).clientResult s₄ q0
  let q1 := emitCase1Prog d
  let s₆ := (Memory.spec 0).clientState s₅ q1
  let c1 := (Memory.spec 0).clientResult s₅ q1
  let dd2 : DiffLoopArgs := ⟨d.V, d.Tlen, 3, d.sepFlag, d.parent, d.depth, d.rep, d.origPos, d.cls,
    uH, uC, l1H, l1C⟩
  let s₇ := (Memory.spec 0).clientState s₆ (emitDiffLoopProg dd2)
  let c2 := (Memory.spec 0).clientResult s₆ (emitDiffLoopProg dd2)
  let dd3 : DiffLoopArgs := ⟨d.V, d.Tlen, 1, d.sepFlag, d.parent, d.depth, d.rep, d.origPos, d.cls,
    uH, uC, l13H, l13C⟩
  let c3 := (Memory.spec 0).clientResult s₇ (emitDiffLoopProg dd3)
  Fits w 5 ∧ Fits w (sc.scBase + mawScratchSize d.V sc.E) ∧ Fits w (c0 + c1 + c2 + c3) ∧
    FilterEdgesSafe w fd0 s₀ ∧ FilterEdgesSafe w fd1 s₁ ∧
    FilterEdgesSafe w fd2 s₂ ∧ FilterEdgesSafe w fd3 s₃ ∧
    SingleEmitSafe w ⟨l2C, 0, l2RootHi⟩ s₄ ∧ Case1EmitSafe w d s₅ ∧
    DiffLoopSafe w dd2 s₆ ∧ DiffLoopSafe w dd3 s₇

/-- `realize` certificate for `runB10Pipeline` (`Realizes .exact`, zero local work). -/
theorem runB10Pipeline_realizes :
    Realizes .exact runB10Pipeline (appendWords encCase1EmitArgs encMawScratchArgs) wordWords
      B10PipelineSafe (fun _ _ => 0) := by
  unfold runB10Pipeline
  realize [filterEdgesProg_realizes, emitSingleListProg_realizes, emitCase1Prog_realizes,
    emitDiffLoopProg_realizes]
  all_goals
    rcases h with ⟨h5, hsc, hcnt, hf0, hf1, hf2, hf3, hq0, hq1, hq2, hq3⟩
    rw [mawScratchSize_val] at hsc
    first
      | exact hf0 | exact hf1 | exact hf2 | exact hf3
      | exact hq0 | exact hq1 | exact hq2 | exact hq3
      | exact h5.of_le (by omega)
      | exact hsc.of_le (by omega)
      | exact hcnt.of_le (by omega)

end

/-- Reusable single-slot filtered CSR invariant in state `s` relative to read-only DAWG `s₀`. -/
private structure FilteredCSRSpec (d : Case1EmitArgs) (E fH fC mode : ℕ)
    (m₀ m : ℕ → ℕ) : Prop where
  h0 : m (fH + 0) = 0
  hmono : ∀ u < d.V, m (fH + u) ≤ m (fH + (u + 1))
  hend : m (fH + d.V) ≤ E
  hfwd : ∀ u < d.V, ∀ q, m (fH + u) ≤ q → q < m (fH + (u + 1)) →
    ∃ p, m₀ (d.adjHead + u) ≤ p ∧ p < m₀ (d.adjHead + (u + 1)) ∧
      m₀ (d.sepFlag + m₀ (d.adjDst + p)) = 0 ∧
      maskMatchesMode mode (m₀ (d.cls + m₀ (d.adjDst + p))) = true ∧
      m (fC + q) = m₀ (d.adjChar + p)
  hbwd : ∀ u < d.V, ∀ p, m₀ (d.adjHead + u) ≤ p → p < m₀ (d.adjHead + (u + 1)) →
    m₀ (d.sepFlag + m₀ (d.adjDst + p)) = 0 →
    maskMatchesMode mode (m₀ (d.cls + m₀ (d.adjDst + p))) = true →
    ∃ q, m (fH + u) ≤ q ∧ q < m (fH + (u + 1)) ∧ m (fC + q) = m₀ (d.adjChar + p)
  hsort : ∀ u < d.V, ∀ q₁ q₂, m (fH + u) ≤ q₁ → q₁ < q₂ → q₂ < m (fH + (u + 1)) →
    m (fC + q₁) < m (fC + q₂)

private theorem FilteredCSRSpec.frame {d : Case1EmitArgs} {E fH fC mode : ℕ}
    {m₀ m₁ m₂ : ℕ → ℕ} (h : FilteredCSRSpec d E fH fC mode m₀ m₁)
    (hH : ∀ i ≤ d.V, m₂ (fH + i) = m₁ (fH + i))
    (hC : ∀ q < E, m₂ (fC + q) = m₁ (fC + q)) :
    FilteredCSRSpec d E fH fC mode m₀ m₂ := by
  have hle : ∀ u ≤ d.V, m₁ (fH + u) ≤ E := fun u hu =>
    le_trans (head_mono_le h.hmono hu le_rfl) h.hend
  exact ⟨by rw [hH 0 (Nat.zero_le _)]; exact h.h0,
    fun u hu => by rw [hH u (by omega), hH (u + 1) (by omega)]; exact h.hmono u hu,
    by rw [hH d.V le_rfl]; exact h.hend,
    fun u hu q hq1 hq2 => by
      rw [hH u (by omega)] at hq1; rw [hH (u + 1) (by omega)] at hq2
      have hqE : q < E := lt_of_lt_of_le hq2 (hle (u + 1) (by omega))
      obtain ⟨p, hp1, hp2, hsf, hmk, hpc⟩ := h.hfwd u hu q hq1 hq2
      exact ⟨p, hp1, hp2, hsf, hmk, by rw [hC q hqE]; exact hpc⟩,
    fun u hu p hp1 hp2 hsf hmk => by
      obtain ⟨q, hq1, hq2, hqc⟩ := h.hbwd u hu p hp1 hp2 hsf hmk
      have hqE : q < E := lt_of_lt_of_le hq2 (hle (u + 1) (by omega))
      exact ⟨q, by rw [hH u (by omega)]; exact hq1,
        by rw [hH (u + 1) (by omega)]; exact hq2, by rw [hC q hqE]; exact hqc⟩,
    fun u hu q₁ q₂ h1 h12 h2 => by
      rw [hH u (by omega)] at h1; rw [hH (u + 1) (by omega)] at h2
      have h2E : q₂ < E := lt_of_lt_of_le h2 (hle (u + 1) (by omega))
      rw [hC q₁ (by omega), hC q₂ h2E]; exact h.hsort u hu q₁ q₂ h1 h12 h2⟩

private theorem FilteredCSRSpec.fit_vals {w : ℕ} {d : Case1EmitArgs} {E fH fC mode : ℕ}
    {m₀ m : ℕ → ℕ} (h : FilteredCSRSpec d E fH fC mode m₀ m)
    (hah_mono : ∀ u < d.V, m₀ (d.adjHead + u) ≤ m₀ (d.adjHead + (u + 1)))
    (hah_end : m₀ (d.adjHead + d.V) = E)
    (hfit_vals : ∀ p < E, Fits w (m₀ (d.adjChar + p))) :
    ∀ i < m (fH + d.V), Fits w (m (fC + i)) := fun i hi => by
  obtain ⟨u, hu, h1, h2⟩ := csr_locate (head := fun j => m (fH + j)) h.h0 rfl hi
  obtain ⟨p, _, hp2, _, _, hpe⟩ := h.hfwd u hu i h1 h2
  have hpE : p < E := lt_of_lt_of_le hp2
    (le_trans (head_mono_le hah_mono (show u + 1 ≤ d.V by omega) le_rfl) (le_of_eq hah_end))
  rw [hpe]; exact hfit_vals p hpE

/-- Single scratch-slot filter helper (`slot < 4` inside `[sc.scBase, sc.scBase + size)`):
eliminates 4× repetition across `fd0..fd3` and keeps `omega` contexts tiny. -/
private theorem runB10_filter_slot {w : ℕ}
    (d : Case1EmitArgs) (sc : MawScratchArgs) (slot mode : ℕ) (hslot : slot < 4)
    {s₀ s : Memory.State}
    (hah0 : s₀.mem (d.adjHead + 0) = 0)
    (hah_mono : ∀ u < d.V, s₀.mem (d.adjHead + u) ≤ s₀.mem (d.adjHead + (u + 1)))
    (hah_end : s₀.mem (d.adjHead + d.V) = sc.E)
    (hadj_lt : ∀ p < sc.E, s₀.mem (d.adjDst + p) < d.V)
    (hadj_sort : ∀ u < d.V, ∀ p₁ p₂, s₀.mem (d.adjHead + u) ≤ p₁ → p₁ < p₂ →
      p₂ < s₀.mem (d.adjHead + (u + 1)) → s₀.mem (d.adjChar + p₁) < s₀.mem (d.adjChar + p₂))
    (hdisj : MawScratchDisjoint d sc)
    (hfr_eq : s.frontier = s₀.frontier)
    (hs_out : ∀ a, ¬(sc.scBase ≤ a ∧ a < sc.scBase + mawScratchSize d.V sc.E) →
      s.mem a = s₀.mem a)
    (hfr_sf : d.sepFlag + d.V ≤ s₀.frontier) (hfr_ah : d.adjHead + (d.V + 1) ≤ s₀.frontier)
    (hfr_ac : d.adjChar + sc.E ≤ s₀.frontier) (hfr_ad : d.adjDst + sc.E ≤ s₀.frontier)
    (hfr_cls : d.cls + d.V ≤ s₀.frontier)
    (hfr_sc : sc.scBase + mawScratchSize d.V sc.E ≤ s₀.frontier)
    (hfit_vals : ∀ p < sc.E, Fits w (s₀.mem (d.adjChar + p)))
    (hfit_fr : Fits w s₀.frontier) (hfit5 : Fits w 5) :
    let fH := sc.scBase + slot * (d.V + 1 + sc.E)
    let fC := fH + (d.V + 1)
    let fd : FilterEdgesArgs :=
      ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, fH, fC, mode, d.V, sc.E⟩
    let s' := (Memory.spec 0).clientState s (filterEdgesProg fd)
    FilterEdgesSafe w fd s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (filterEdgesProg fd)) ∧
      memoryCost (filterEdgesProg fd) s ≤ 3 * d.V + 5 * sc.E + 1 ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(fH ≤ a ∧ a < fH + (d.V + 1 + sc.E)) → s'.mem a = s.mem a) ∧
      FilteredCSRSpec d sc.E fH fC mode s₀.mem s'.mem := by
  dsimp only
  set fH := sc.scBase + slot * (d.V + 1 + sc.E)
  set fC := fH + (d.V + 1)
  set fd : FilterEdgesArgs :=
    ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, fH, fC, mode, d.V, sc.E⟩
  have hslot_le : fC + sc.E ≤ sc.scBase + mawScratchSize d.V sc.E := by
    simp only [fC, fH, mawScratchSize_val]
    have hmul : (slot + 1) * (d.V + 1 + sc.E) ≤ 4 * (d.V + 1 + sc.E) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hslot_ge : sc.scBase ≤ fH := Nat.le_add_right _ _
  have ⟨hd_sf, _, _, _, _, hd_ah, hd_ac, hd_ad, hd_cls⟩ := hdisj
  have hs_ah : ∀ i ≤ d.V, s.mem (d.adjHead + i) = s₀.mem (d.adjHead + i) := fun i hi =>
    hs_out _ (not_mem_interval_of_disj hdisj.ah (Nat.lt_succ_of_le hi))
  have hs_ac : ∀ p < sc.E, s.mem (d.adjChar + p) = s₀.mem (d.adjChar + p) := fun p hp =>
    hs_out _ (not_mem_interval_of_disj hdisj.ac hp)
  have hs_ad : ∀ p < sc.E, s.mem (d.adjDst + p) = s₀.mem (d.adjDst + p) := fun p hp =>
    hs_out _ (not_mem_interval_of_disj hdisj.ad hp)
  have hah_le : ∀ m ≤ d.V, s₀.mem (d.adjHead + m) ≤ sc.E := fun m hm =>
    le_trans (head_mono_le hah_mono hm le_rfl) (le_of_eq hah_end)
  obtain ⟨hsf, hv, hmc, hfr, htot_eq, htot_le, hmod, hH0, hH_mono, hfwd, hbwd, hsort⟩ :=
    filterEdgesProg_spec (w := w) fd (s₀ := s)
      ⟨by dsimp only [fd]; omega, by dsimp only [fd]; omega,
       by dsimp only [fd]; omega, by dsimp only [fd]; omega,
       by dsimp only [fd]; omega, by dsimp only [fd]; omega,
       by dsimp only [fd]; omega, by dsimp only [fd]; omega,
       by dsimp only [fd]; omega, by dsimp only [fd]; omega,
       by dsimp only [fd, fC]; omega⟩
      (by dsimp only [fd]; rw [hs_ah 0 (Nat.zero_le _)]; exact hah0)
      (fun u hu => by
        dsimp only [fd] at hu ⊢
        rw [hs_ah u (by omega), hs_ah (u + 1) (by omega)]; exact hah_mono u hu)
      (by dsimp only [fd]; rw [hs_ah d.V le_rfl]; exact le_of_eq hah_end)
      (fun p hp => by dsimp only [fd] at hp ⊢; rw [hs_ad p hp]; exact hadj_lt p hp)
      (fun p hp => by dsimp only [fd] at hp ⊢; rw [hs_ac p hp]; exact hfit_vals p hp)
      (fun u hu p₁ p₂ h1 h12 h2 => by
        dsimp only [fd] at hu h1 h2 ⊢
        rw [hs_ah u (by omega)] at h1; rw [hs_ah (u + 1) (by omega)] at h2
        have h2E : p₂ < sc.E := lt_of_lt_of_le h2 (hah_le (u + 1) (by omega))
        rw [hs_ac p₁ (by omega), hs_ac p₂ h2E]; exact hadj_sort u hu p₁ p₂ h1 h12 h2)
      (by rw [hfr_eq]; exact hfr_ah) (by rw [hfr_eq]; exact hfr_ac) (by rw [hfr_eq]; exact hfr_ad)
      (by rw [hfr_eq]; exact hfr_sf) (by rw [hfr_eq]; exact hfr_cls)
      (by dsimp only [fd]; rw [hfr_eq]; omega) (by dsimp only [fd]; rw [hfr_eq]; omega)
      (hfit_fr.of_le (by dsimp only [fd]; omega)) (hfit_fr.of_le (by dsimp only [fd]; omega))
      (hfit_fr.of_le (by dsimp only [fd]; omega)) (hfit_fr.of_le (by dsimp only [fd]; omega))
      (hfit_fr.of_le (by dsimp only [fd]; omega)) (hfit_fr.of_le (by dsimp only [fd]; omega))
      (hfit_fr.of_le (by dsimp only [fd]; omega)) hfit5
  dsimp only [fd] at hmc hfr htot_eq htot_le hmod hH0 hH_mono hfwd hbwd hsort
  refine ⟨hsf, hv, hmc, hfr.trans hfr_eq,
    fun a ha => hmod a (by omega) (by dsimp only [fC]; omega),
    ⟨hH0, hH_mono, by rw [← htot_eq]; exact htot_le,
      fun u hu q hq1 hq2 => by
        obtain ⟨p, hp1, hp2, hsfp, hmkp, hpc⟩ := hfwd u hu q hq1 hq2
        rw [hs_ah u (by omega)] at hp1; rw [hs_ah (u + 1) (by omega)] at hp2
        have hpE : p < sc.E := lt_of_lt_of_le hp2 (hah_le (u + 1) (by omega))
        rw [hs_ad p hpE] at hsfp hmkp; rw [hs_ac p hpE] at hpc
        have hz_lt := hadj_lt p hpE
        rw [hs_out _ (not_mem_interval_of_disj hdisj.sf hz_lt)] at hsfp
        rw [hs_out _ (not_mem_interval_of_disj hdisj.cls hz_lt)] at hmkp
        exact ⟨p, hp1, hp2, hsfp, hmkp, hpc⟩,
      fun u hu p hp1 hp2 hsfp hmkp => by
        have hpE : p < sc.E := lt_of_lt_of_le hp2 (hah_le (u + 1) (by omega))
        have hz_lt := hadj_lt p hpE
        have hsf' : s.mem (d.sepFlag + s.mem (d.adjDst + p)) = 0 := by
          rw [hs_ad p hpE, hs_out _ (not_mem_interval_of_disj hdisj.sf hz_lt)]; exact hsfp
        have hmk' : maskMatchesMode mode (s.mem (d.cls + s.mem (d.adjDst + p))) = true := by
          rw [hs_ad p hpE, hs_out _ (not_mem_interval_of_disj hdisj.cls hz_lt)]; exact hmkp
        obtain ⟨q, hq1, hq2, hqc⟩ := hbwd u hu p (by rw [hs_ah u (by omega)]; exact hp1)
          (by rw [hs_ah (u + 1) (by omega)]; exact hp2) hsf' hmk'
        exact ⟨q, hq1, hq2, by rw [hqc, hs_ac p hpE]⟩,
      hsort⟩⟩

/-- Phase 1 of `runB10Pipeline`: runs all four `filterEdgesProg` passes (`mode = 0, 1, 2, 4`). -/
private theorem runB10Pipeline_filters {w : ℕ}
    (d : Case1EmitArgs) (sc : MawScratchArgs) {s₀ : Memory.State}
    (hah0 : s₀.mem (d.adjHead + 0) = 0)
    (hah_mono : ∀ u < d.V, s₀.mem (d.adjHead + u) ≤ s₀.mem (d.adjHead + (u + 1)))
    (hah_end : s₀.mem (d.adjHead + d.V) = sc.E)
    (hadj_lt : ∀ p < sc.E, s₀.mem (d.adjDst + p) < d.V)
    (hadj_sort : ∀ u < d.V, ∀ p₁ p₂, s₀.mem (d.adjHead + u) ≤ p₁ → p₁ < p₂ →
      p₂ < s₀.mem (d.adjHead + (u + 1)) → s₀.mem (d.adjChar + p₁) < s₀.mem (d.adjChar + p₂))
    (hdisj : MawScratchDisjoint d sc)
    (hfr_sf : d.sepFlag + d.V ≤ s₀.frontier) (hfr_ah : d.adjHead + (d.V + 1) ≤ s₀.frontier)
    (hfr_ac : d.adjChar + sc.E ≤ s₀.frontier) (hfr_ad : d.adjDst + sc.E ≤ s₀.frontier)
    (hfr_cls : d.cls + d.V ≤ s₀.frontier)
    (hfr_sc : sc.scBase + mawScratchSize d.V sc.E ≤ s₀.frontier)
    (hfit_vals : ∀ p < sc.E, Fits w (s₀.mem (d.adjChar + p)))
    (hfit_fr : Fits w s₀.frontier) (hfit5 : Fits w 5) :
    let V1 := d.V + 1
    let uH := sc.scBase
    let uC := uH + V1
    let l1H := uC + sc.E
    let l1C := l1H + V1
    let l2H := l1C + sc.E
    let l2C := l2H + V1
    let l13H := l2C + sc.E
    let l13C := l13H + V1
    let fd0 : FilterEdgesArgs :=
      ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, uH, uC, 0, d.V, sc.E⟩
    let s₁ := (Memory.spec 0).clientState s₀ (filterEdgesProg fd0)
    let fd1 : FilterEdgesArgs :=
      ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, l1H, l1C, 1, d.V, sc.E⟩
    let s₂ := (Memory.spec 0).clientState s₁ (filterEdgesProg fd1)
    let fd2 : FilterEdgesArgs :=
      ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, l2H, l2C, 2, d.V, sc.E⟩
    let s₃ := (Memory.spec 0).clientState s₂ (filterEdgesProg fd2)
    let fd3 : FilterEdgesArgs :=
      ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, l13H, l13C, 4, d.V, sc.E⟩
    let s₄ := (Memory.spec 0).clientState s₃ (filterEdgesProg fd3)
    FilterEdgesSafe w fd0 s₀ ∧ FilterEdgesSafe w fd1 s₁ ∧
      FilterEdgesSafe w fd2 s₂ ∧ FilterEdgesSafe w fd3 s₃ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (filterEdgesProg fd0)) ∧
      (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ (filterEdgesProg fd1)) ∧
      (Memory.spec w).ValidHistory s₂ ((Memory.spec w).clientHistory s₂ (filterEdgesProg fd2)) ∧
      (Memory.spec w).ValidHistory s₃ ((Memory.spec w).clientHistory s₃ (filterEdgesProg fd3)) ∧
      memoryCost (filterEdgesProg fd0) s₀ ≤ 3 * d.V + 5 * sc.E + 1 ∧
      memoryCost (filterEdgesProg fd1) s₁ ≤ 3 * d.V + 5 * sc.E + 1 ∧
      memoryCost (filterEdgesProg fd2) s₂ ≤ 3 * d.V + 5 * sc.E + 1 ∧
      memoryCost (filterEdgesProg fd3) s₃ ≤ 3 * d.V + 5 * sc.E + 1 ∧
      s₄.frontier = s₀.frontier ∧
      (∀ a, ¬(sc.scBase ≤ a ∧ a < sc.scBase + mawScratchSize d.V sc.E) →
        s₄.mem a = s₀.mem a) ∧
      FilteredCSRSpec d sc.E uH uC 0 s₀.mem s₄.mem ∧
      FilteredCSRSpec d sc.E l1H l1C 1 s₀.mem s₄.mem ∧
      FilteredCSRSpec d sc.E l2H l2C 2 s₀.mem s₄.mem ∧
      FilteredCSRSpec d sc.E l13H l13C 4 s₀.mem s₄.mem := by
  dsimp only
  set V1 := d.V + 1
  set uH := sc.scBase
  set uC := uH + V1
  set l1H := uC + sc.E
  set l1C := l1H + V1
  set l2H := l1C + sc.E
  set l2C := l2H + V1
  set l13H := l2C + sc.E
  set l13C := l13H + V1
  have hslot0 : sc.scBase + 0 * (d.V + 1 + sc.E) = uH := by dsimp only [uH]; omega
  have hslot1 : sc.scBase + 1 * (d.V + 1 + sc.E) = l1H := by dsimp only [l1H, uC, uH, V1]; omega
  have hslot2 : sc.scBase + 2 * (d.V + 1 + sc.E) = l2H := by
    dsimp only [l2H, l1C, l1H, uC, uH, V1]; omega
  have hslot3 : sc.scBase + 3 * (d.V + 1 + sc.E) = l13H := by
    dsimp only [l13H, l2C, l2H, l1C, l1H, uC, uH, V1]; omega
  set fd0 : FilterEdgesArgs :=
    ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, uH, uC, 0, d.V, sc.E⟩
  set fd1 : FilterEdgesArgs :=
    ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, l1H, l1C, 1, d.V, sc.E⟩
  set fd2 : FilterEdgesArgs :=
    ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, l2H, l2C, 2, d.V, sc.E⟩
  set fd3 : FilterEdgesArgs :=
    ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, l13H, l13C, 4, d.V, sc.E⟩
  obtain ⟨s₁, hs₁_def⟩ :
      ∃ s₁, (Memory.spec 0).clientState s₀ (filterEdgesProg fd0) = s₁ := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂_def⟩ :
      ∃ s₂, (Memory.spec 0).clientState s₁ (filterEdgesProg fd1) = s₂ := ⟨_, rfl⟩
  obtain ⟨s₃, hs₃_def⟩ :
      ∃ s₃, (Memory.spec 0).clientState s₂ (filterEdgesProg fd2) = s₃ := ⟨_, rfl⟩
  obtain ⟨s₄, hs₄_def⟩ :
      ∃ s₄, (Memory.spec 0).clientState s₃ (filterEdgesProg fd3) = s₄ := ⟨_, rfl⟩
  have h0 := runB10_filter_slot d sc 0 0 (by omega) (s₀ := s₀) (s := s₀)
    hah0 hah_mono hah_end hadj_lt hadj_sort hdisj rfl (fun _ _ => rfl)
    hfr_sf hfr_ah hfr_ac hfr_ad hfr_cls hfr_sc hfit_vals hfit_fr hfit5
  dsimp only at h0; rw [hslot0] at h0
  obtain ⟨hsf0, hv0, hmc0, hfr0, hmod0, hcsr0⟩ := h0
  rw [hs₁_def] at hfr0 hmod0 hcsr0
  have hs1_out : ∀ a, ¬(sc.scBase ≤ a ∧ a < sc.scBase + mawScratchSize d.V sc.E) →
      s₁.mem a = s₀.mem a := fun a ha => by
    rw [mawScratchSize_val] at ha; exact hmod0 a (by dsimp only [uH]; omega)
  have h1 := runB10_filter_slot d sc 1 1 (by omega) (s₀ := s₀) (s := s₁)
    hah0 hah_mono hah_end hadj_lt hadj_sort hdisj hfr0 hs1_out
    hfr_sf hfr_ah hfr_ac hfr_ad hfr_cls hfr_sc hfit_vals hfit_fr hfit5
  dsimp only at h1; rw [hslot1] at h1
  obtain ⟨hsf1, hv1, hmc1, hfr1, hmod1, hcsr1⟩ := h1
  rw [hs₂_def] at hfr1 hmod1 hcsr1
  have hs2_out : ∀ a, ¬(sc.scBase ≤ a ∧ a < sc.scBase + mawScratchSize d.V sc.E) →
      s₂.mem a = s₀.mem a := fun a ha => by
    rw [mawScratchSize_val] at ha
    exact (hmod1 a (by dsimp only [l1H, uC, uH, V1]; omega)).trans
      (hs1_out a (by rw [mawScratchSize_val]; exact ha))
  have h2 := runB10_filter_slot d sc 2 2 (by omega) (s₀ := s₀) (s := s₂)
    hah0 hah_mono hah_end hadj_lt hadj_sort hdisj hfr1 hs2_out
    hfr_sf hfr_ah hfr_ac hfr_ad hfr_cls hfr_sc hfit_vals hfit_fr hfit5
  dsimp only at h2; rw [hslot2] at h2
  obtain ⟨hsf2, hv2, hmc2, hfr2, hmod2, hcsr2⟩ := h2
  rw [hs₃_def] at hfr2 hmod2 hcsr2
  have hs3_out : ∀ a, ¬(sc.scBase ≤ a ∧ a < sc.scBase + mawScratchSize d.V sc.E) →
      s₃.mem a = s₀.mem a := fun a ha => by
    rw [mawScratchSize_val] at ha
    exact (hmod2 a (by dsimp only [l2H, l1C, l1H, uC, uH, V1]; omega)).trans
      (hs2_out a (by rw [mawScratchSize_val]; exact ha))
  have h3 := runB10_filter_slot d sc 3 4 (by omega) (s₀ := s₀) (s := s₃)
    hah0 hah_mono hah_end hadj_lt hadj_sort hdisj hfr2 hs3_out
    hfr_sf hfr_ah hfr_ac hfr_ad hfr_cls hfr_sc hfit_vals hfit_fr hfit5
  dsimp only at h3; rw [hslot3] at h3
  obtain ⟨hsf3, hv3, hmc3, hfr3, hmod3, hcsr3⟩ := h3
  rw [hs₄_def] at hfr3 hmod3 hcsr3
  have hs4_out : ∀ a, ¬(sc.scBase ≤ a ∧ a < sc.scBase + mawScratchSize d.V sc.E) →
      s₄.mem a = s₀.mem a := fun a ha => by
    rw [mawScratchSize_val] at ha
    exact (hmod3 a (by dsimp only [l13H, l2C, l2H, l1C, l1H, uC, uH, V1]; omega)).trans
      (hs3_out a (by rw [mawScratchSize_val]; exact ha))
  have hcsr0_4 : FilteredCSRSpec d sc.E uH uC 0 s₀.mem s₄.mem :=
    hcsr0.frame
      (fun i hi => (hmod3 _ (by omega)).trans ((hmod2 _ (by omega)).trans (hmod1 _ (by omega))))
      (fun q hq => (hmod3 _ (by omega)).trans ((hmod2 _ (by omega)).trans (hmod1 _ (by omega))))
  have hcsr1_4 : FilteredCSRSpec d sc.E l1H l1C 1 s₀.mem s₄.mem :=
    hcsr1.frame
      (fun i hi => (hmod3 _ (by omega)).trans (hmod2 _ (by omega)))
      (fun q hq => (hmod3 _ (by omega)).trans (hmod2 _ (by omega)))
  have hcsr2_4 : FilteredCSRSpec d sc.E l2H l2C 2 s₀.mem s₄.mem :=
    hcsr2.frame (fun i hi => hmod3 _ (by omega)) (fun q hq => hmod3 _ (by omega))
  rw [hs₁_def, hs₂_def, hs₃_def, hs₄_def]
  exact ⟨hsf0, hsf1, hsf2, hsf3, hv0, hv1, hv2, hv3, hmc0, hmc1, hmc2, hmc3,
    hfr3, hs4_out, hcsr0_4, hcsr1_4, hcsr2_4, hcsr3⟩

/-- Phase 2 of `runB10Pipeline`: runs all four emitters (`sd0`, `emitCase1Prog`, `dd2`, `dd3`)
purely at the `s₀.mem` level without `LCPTree` or `DAWG` terms in context. -/
private theorem runB10Pipeline_run {w : ℕ}
    (d : Case1EmitArgs) (sc : MawScratchArgs) {s₀ : Memory.State}
    (hV1 : 1 ≤ d.V) (hah0 : s₀.mem (d.adjHead + 0) = 0)
    (hah_mono : ∀ u < d.V, s₀.mem (d.adjHead + u) ≤ s₀.mem (d.adjHead + (u + 1)))
    (hah_end : s₀.mem (d.adjHead + d.V) = sc.E)
    (hpar_lt : ∀ v < d.V, s₀.mem (d.parent + v) < d.V)
    (hadj_lt : ∀ p < sc.E, s₀.mem (d.adjDst + p) < d.V)
    (hadj_sort : ∀ u < d.V, ∀ p₁ p₂, s₀.mem (d.adjHead + u) ≤ p₁ → p₁ < p₂ →
      p₂ < s₀.mem (d.adjHead + (u + 1)) → s₀.mem (d.adjChar + p₁) < s₀.mem (d.adjChar + p₂))
    (hpref_bd : ∀ v, 1 ≤ v → v < d.V →
      s₀.mem (d.rep + v) + (s₀.mem (d.depth + s₀.mem (d.parent + v)) + 1) ≤ d.Tlen)
    (hdisj : MawScratchDisjoint d sc)
    (hfr_pos : 1 ≤ s₀.frontier)
    (hfr_sf : d.sepFlag + d.V ≤ s₀.frontier) (hfr_par : d.parent + d.V ≤ s₀.frontier)
    (hfr_dep : d.depth + d.V ≤ s₀.frontier) (hfr_rep : d.rep + d.V ≤ s₀.frontier)
    (hfr_op : d.origPos + d.Tlen ≤ s₀.frontier) (hfr_ah : d.adjHead + (d.V + 1) ≤ s₀.frontier)
    (hfr_ac : d.adjChar + sc.E ≤ s₀.frontier) (hfr_ad : d.adjDst + sc.E ≤ s₀.frontier)
    (hfr_cls : d.cls + d.V ≤ s₀.frontier)
    (hfr_sc : sc.scBase + mawScratchSize d.V sc.E ≤ s₀.frontier)
    (hfit_vals : ∀ p < sc.E, Fits w (s₀.mem (d.adjChar + p)))
    (hfit_opv : ∀ p < d.Tlen, Fits w (s₀.mem (d.origPos + p)))
    (hfit_T : Fits w d.Tlen)
    (hfit_out : Fits w (s₀.frontier +
      3 * (Memory.spec 0).clientResult s₀ (runB10Pipeline (d, sc)) + 3 * sc.E + 3))
    (hfit5 : Fits w 5) :
    let s' := (Memory.spec 0).clientState s₀ (runB10Pipeline (d, sc))
    let cnt := (Memory.spec 0).clientResult s₀ (runB10Pipeline (d, sc))
    B10PipelineSafe w (d, sc) s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (runB10Pipeline (d, sc))) ∧
      memoryCost (runB10Pipeline (d, sc)) s₀ ≤ 41 * d.V + 55 * sc.E + 5 + 6 * cnt ∧
      s'.frontier = s₀.frontier + 3 * cnt ∧
      (∀ a < s₀.frontier, ¬(sc.scBase ≤ a ∧ a < sc.scBase + mawScratchSize d.V sc.E) →
        s'.mem a = s₀.mem a) ∧
      ∃ c0 c1 c2 c3, cnt = c0 + c1 + c2 + c3 ∧
        -- Segment 0: single-char root edges to class 2
        (∀ t < c0,
          s'.mem (s₀.frontier + 3 * t) = 0 ∧
          s'.mem (s₀.frontier + 3 * t + 1) = 0 ∧
          ∃ p, s₀.mem (d.adjHead + 0) ≤ p ∧ p < s₀.mem (d.adjHead + 1) ∧
            s₀.mem (d.sepFlag + s₀.mem (d.adjDst + p)) = 0 ∧
            s₀.mem (d.cls + s₀.mem (d.adjDst + p)) = 2 ∧
            s'.mem (s₀.frontier + 3 * t + 2) = s₀.mem (d.adjChar + p)) ∧
        (∀ t₁ t₂, t₁ < t₂ → t₂ < c0 →
          s'.mem (s₀.frontier + 3 * t₁ + 2) < s'.mem (s₀.frontier + 3 * t₂ + 2)) ∧
        (∀ p, s₀.mem (d.adjHead + 0) ≤ p → p < s₀.mem (d.adjHead + 1) →
          s₀.mem (d.sepFlag + s₀.mem (d.adjDst + p)) = 0 →
          s₀.mem (d.cls + s₀.mem (d.adjDst + p)) = 2 →
          ∃ t < c0, s'.mem (s₀.frontier + 3 * t + 2) = s₀.mem (d.adjChar + p)) ∧
        -- Segment 1: Case (1) edges
        (∃ idx1 : ℕ → ℕ × ℕ,
          (∀ t < c1,
            let v := (idx1 t).1
            let e := (idx1 t).2
            let prefLen := s₀.mem (d.depth + s₀.mem (d.parent + v)) + 1
            isCase1Edge d s₀.mem v e ∧
            s'.mem (s₀.frontier + 3 * (c0 + t)) =
              s₀.mem (d.origPos + (d.Tlen - s₀.mem (d.rep + v) - prefLen)) ∧
            s'.mem (s₀.frontier + 3 * (c0 + t) + 1) = prefLen ∧
            s'.mem (s₀.frontier + 3 * (c0 + t) + 2) = s₀.mem (d.adjChar + e)) ∧
          (∀ t₁ t₂, t₁ < t₂ → t₂ < c1 →
            (idx1 t₁).1 < (idx1 t₂).1 ∨
            ((idx1 t₁).1 = (idx1 t₂).1 ∧ (idx1 t₁).2 < (idx1 t₂).2)) ∧
          (∀ v e, isCase1Edge d s₀.mem v e → ∃ t < c1, idx1 t = (v, e))) ∧
        -- Segment 2: `cls = 3`, `l1 \ u`
        (∃ pair2 : ℕ → ℕ × ℕ,
          (∀ t < c2,
            let v := (pair2 t).1
            let b := (pair2 t).2
            let p := s₀.mem (d.parent + v)
            let prefLen := s₀.mem (d.depth + p) + 1
            1 ≤ v ∧ v < d.V ∧ s₀.mem (d.sepFlag + v) = 0 ∧ s₀.mem (d.cls + v) = 3 ∧
            (∃ q, s₀.mem (d.adjHead + p) ≤ q ∧ q < s₀.mem (d.adjHead + (p + 1)) ∧
              s₀.mem (d.sepFlag + s₀.mem (d.adjDst + q)) = 0 ∧
              s₀.mem (d.cls + s₀.mem (d.adjDst + q)) = 1 ∧
              s₀.mem (d.adjChar + q) = b) ∧
            (∀ q, s₀.mem (d.adjHead + v) ≤ q → q < s₀.mem (d.adjHead + (v + 1)) →
              s₀.mem (d.sepFlag + s₀.mem (d.adjDst + q)) = 0 → s₀.mem (d.adjChar + q) ≠ b) ∧
            s'.mem (s₀.frontier + 3 * (c0 + c1 + t)) =
              s₀.mem (d.origPos + (d.Tlen - s₀.mem (d.rep + v) - prefLen)) ∧
            s'.mem (s₀.frontier + 3 * (c0 + c1 + t) + 1) = prefLen ∧
            s'.mem (s₀.frontier + 3 * (c0 + c1 + t) + 2) = b) ∧
          (∀ t₁ t₂, t₁ < t₂ → t₂ < c2 →
            (pair2 t₁).1 < (pair2 t₂).1 ∨
            ((pair2 t₁).1 = (pair2 t₂).1 ∧ (pair2 t₁).2 < (pair2 t₂).2)) ∧
          (∀ v b, 1 ≤ v → v < d.V → s₀.mem (d.sepFlag + v) = 0 → s₀.mem (d.cls + v) = 3 →
            (∃ q, s₀.mem (d.adjHead + s₀.mem (d.parent + v)) ≤ q ∧
              q < s₀.mem (d.adjHead + (s₀.mem (d.parent + v) + 1)) ∧
              s₀.mem (d.sepFlag + s₀.mem (d.adjDst + q)) = 0 ∧
              s₀.mem (d.cls + s₀.mem (d.adjDst + q)) = 1 ∧
              s₀.mem (d.adjChar + q) = b) →
            (∀ q, s₀.mem (d.adjHead + v) ≤ q → q < s₀.mem (d.adjHead + (v + 1)) →
              s₀.mem (d.sepFlag + s₀.mem (d.adjDst + q)) = 0 → s₀.mem (d.adjChar + q) ≠ b) →
            ∃ t < c2, pair2 t = (v, b))) ∧
        -- Segment 3: `cls = 1`, `l13 \ u`
        (∃ pair3 : ℕ → ℕ × ℕ,
          (∀ t < c3,
            let v := (pair3 t).1
            let b := (pair3 t).2
            let p := s₀.mem (d.parent + v)
            let prefLen := s₀.mem (d.depth + p) + 1
            1 ≤ v ∧ v < d.V ∧ s₀.mem (d.sepFlag + v) = 0 ∧ s₀.mem (d.cls + v) = 1 ∧
            (∃ q, s₀.mem (d.adjHead + p) ≤ q ∧ q < s₀.mem (d.adjHead + (p + 1)) ∧
              s₀.mem (d.sepFlag + s₀.mem (d.adjDst + q)) = 0 ∧
              (s₀.mem (d.cls + s₀.mem (d.adjDst + q)) = 1 ∨
                s₀.mem (d.cls + s₀.mem (d.adjDst + q)) = 3) ∧
              s₀.mem (d.adjChar + q) = b) ∧
            (∀ q, s₀.mem (d.adjHead + v) ≤ q → q < s₀.mem (d.adjHead + (v + 1)) →
              s₀.mem (d.sepFlag + s₀.mem (d.adjDst + q)) = 0 → s₀.mem (d.adjChar + q) ≠ b) ∧
            s'.mem (s₀.frontier + 3 * (c0 + c1 + c2 + t)) =
              s₀.mem (d.origPos + (d.Tlen - s₀.mem (d.rep + v) - prefLen)) ∧
            s'.mem (s₀.frontier + 3 * (c0 + c1 + c2 + t) + 1) = prefLen ∧
            s'.mem (s₀.frontier + 3 * (c0 + c1 + c2 + t) + 2) = b) ∧
          (∀ t₁ t₂, t₁ < t₂ → t₂ < c3 →
            (pair3 t₁).1 < (pair3 t₂).1 ∨
            ((pair3 t₁).1 = (pair3 t₂).1 ∧ (pair3 t₁).2 < (pair3 t₂).2)) ∧
          (∀ v b, 1 ≤ v → v < d.V → s₀.mem (d.sepFlag + v) = 0 → s₀.mem (d.cls + v) = 1 →
            (∃ q, s₀.mem (d.adjHead + s₀.mem (d.parent + v)) ≤ q ∧
              q < s₀.mem (d.adjHead + (s₀.mem (d.parent + v) + 1)) ∧
              s₀.mem (d.sepFlag + s₀.mem (d.adjDst + q)) = 0 ∧
              (s₀.mem (d.cls + s₀.mem (d.adjDst + q)) = 1 ∨
                s₀.mem (d.cls + s₀.mem (d.adjDst + q)) = 3) ∧
              s₀.mem (d.adjChar + q) = b) →
            (∀ q, s₀.mem (d.adjHead + v) ≤ q → q < s₀.mem (d.adjHead + (v + 1)) →
              s₀.mem (d.sepFlag + s₀.mem (d.adjDst + q)) = 0 → s₀.mem (d.adjChar + q) ≠ b) →
            ∃ t < c3, pair3 t = (v, b))) := by
  dsimp only
  set V1 := d.V + 1
  set uH := sc.scBase
  set uC := uH + V1
  set l1H := uC + sc.E
  set l1C := l1H + V1
  set l2H := l1C + sc.E
  set l2C := l2H + V1
  set l13H := l2C + sc.E
  set l13C := l13H + V1
  set fd0 : FilterEdgesArgs :=
    ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, uH, uC, 0, d.V, sc.E⟩
  set fd1 : FilterEdgesArgs :=
    ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, l1H, l1C, 1, d.V, sc.E⟩
  set fd2 : FilterEdgesArgs :=
    ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, l2H, l2C, 2, d.V, sc.E⟩
  set fd3 : FilterEdgesArgs :=
    ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, l13H, l13C, 4, d.V, sc.E⟩
  obtain ⟨s₁, hs₁_def⟩ :
      ∃ s₁, (Memory.spec 0).clientState s₀ (filterEdgesProg fd0) = s₁ := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂_def⟩ :
      ∃ s₂, (Memory.spec 0).clientState s₁ (filterEdgesProg fd1) = s₂ := ⟨_, rfl⟩
  obtain ⟨s₃, hs₃_def⟩ :
      ∃ s₃, (Memory.spec 0).clientState s₂ (filterEdgesProg fd2) = s₃ := ⟨_, rfl⟩
  obtain ⟨s₄, hs₄_def⟩ :
      ∃ s₄, (Memory.spec 0).clientState s₃ (filterEdgesProg fd3) = s₄ := ⟨_, rfl⟩
  set l2RootHi := s₄.mem (l2H + 1)
  set sd0 : SingleEmitArgs := ⟨l2C, 0, l2RootHi⟩
  obtain ⟨s₅, hs₅_def⟩ :
      ∃ s₅, (Memory.spec 0).clientState s₄ (emitSingleListProg sd0) = s₅ := ⟨_, rfl⟩
  obtain ⟨c0, hc0_def⟩ :
      ∃ c0, (Memory.spec 0).clientResult s₄ (emitSingleListProg sd0) = c0 := ⟨_, rfl⟩
  obtain ⟨s₆, hs₆_def⟩ :
      ∃ s₆, (Memory.spec 0).clientState s₅ (emitCase1Prog d) = s₆ := ⟨_, rfl⟩
  obtain ⟨c1, hc1_def⟩ :
      ∃ c1, (Memory.spec 0).clientResult s₅ (emitCase1Prog d) = c1 := ⟨_, rfl⟩
  set dd2 : DiffLoopArgs := ⟨d.V, d.Tlen, 3, d.sepFlag, d.parent, d.depth, d.rep, d.origPos, d.cls,
    uH, uC, l1H, l1C⟩
  obtain ⟨s₇, hs₇_def⟩ :
      ∃ s₇, (Memory.spec 0).clientState s₆ (emitDiffLoopProg dd2) = s₇ := ⟨_, rfl⟩
  obtain ⟨c2, hc2_def⟩ :
      ∃ c2, (Memory.spec 0).clientResult s₆ (emitDiffLoopProg dd2) = c2 := ⟨_, rfl⟩
  set dd3 : DiffLoopArgs := ⟨d.V, d.Tlen, 1, d.sepFlag, d.parent, d.depth, d.rep, d.origPos, d.cls,
    uH, uC, l13H, l13C⟩
  obtain ⟨s₈, hs₈_def⟩ :
      ∃ s₈, (Memory.spec 0).clientState s₇ (emitDiffLoopProg dd3) = s₈ := ⟨_, rfl⟩
  obtain ⟨c3, hc3_def⟩ :
      ∃ c3, (Memory.spec 0).clientResult s₇ (emitDiffLoopProg dd3) = c3 := ⟨_, rfl⟩
  have hst_all : (Memory.spec 0).clientState s₀ (runB10Pipeline (d, sc)) = s₈ := by
    unfold runB10Pipeline; dsimp only
    rw [clientState_bind, hs₁_def, clientState_bind, hs₂_def, clientState_bind, hs₃_def,
      clientState_bind, hs₄_def, clientState_bind_read, clientState_bind, hs₅_def,
      clientState_bind, hs₆_def, clientState_bind, hs₇_def, clientState_bind, hs₈_def,
      clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s₀ (runB10Pipeline (d, sc)) = c0 + c1 + c2 + c3 := by
    unfold runB10Pipeline; dsimp only
    rw [clientResult_bind, hs₁_def, clientResult_bind, hs₂_def, clientResult_bind, hs₃_def,
      clientResult_bind, hs₄_def, clientResult_bind_read, clientResult_bind, hs₅_def, hc0_def,
      clientResult_bind, hs₆_def, hc1_def, clientResult_bind, hs₇_def, hc2_def,
      clientResult_bind, hs₈_def, hc3_def, clientResult_pure]
  have hfit_fr : ∀ m ≤ s₀.frontier + 3 * (c0 + c1 + c2 + c3) + 3 * sc.E + 3, Fits w m :=
    fun _ hm => (hres_all ▸ hfit_out).of_le hm
  have hfr_sc' : sc.scBase + (4 * (d.V + 1) + 4 * sc.E) ≤ s₀.frontier := hfr_sc
  obtain ⟨hsf0, hsf1, hsf2, hsf3, hv0, hv1, hv2, hv3, hmc0, hmc1, hmc2, hmc3,
    hs4_fr, hs4_out, hcsr0, hcsr1, hcsr2, hcsr3⟩ :=
    runB10Pipeline_filters d sc hah0 hah_mono hah_end hadj_lt hadj_sort hdisj
      hfr_sf hfr_ah hfr_ac hfr_ad hfr_cls hfr_sc hfit_vals (hfit_fr _ (by omega)) hfit5
  rw [hs₁_def] at hsf1 hsf2 hsf3 hv1 hv2 hv3 hmc1 hmc2 hmc3 hs4_fr hs4_out hcsr0 hcsr1 hcsr2 hcsr3
  rw [hs₂_def] at hsf2 hsf3 hv2 hv3 hmc2 hmc3 hs4_fr hs4_out hcsr0 hcsr1 hcsr2 hcsr3
  rw [hs₃_def] at hsf3 hv3 hmc3 hs4_fr hs4_out hcsr0 hcsr1 hcsr2 hcsr3
  rw [hs₄_def] at hs4_fr hs4_out hcsr0 hcsr1 hcsr2 hcsr3
  have hl2Root_le : l2RootHi ≤ sc.E := le_trans (head_mono_le hcsr2.hmono hV1 le_rfl) hcsr2.hend
  have hl2C_fit : ∀ p < l2RootHi, Fits w (s₄.mem (l2C + p)) := fun p hp =>
    hcsr2.fit_vals hah_mono hah_end hfit_vals p
      (lt_of_lt_of_le hp (head_mono_le hcsr2.hmono hV1 le_rfl))
  have hl1_fit := hcsr1.fit_vals hah_mono hah_end hfit_vals
  have hl13_fit := hcsr3.fit_vals hah_mono hah_end hfit_vals
  -- Step 5: `emitSingleListProg`
  obtain ⟨hsf_s0, hv_s0, hmc_s0, hc0_eq, hfr_s0, hframe_s0, hdone_s0⟩ :=
    emitSingleListProg_spec (w := w) sd0 (s₀ := s₄) (Nat.zero_le _)
      (by dsimp only [sd0, l2C, l2H, l1C, l1H, uC, uH, V1]; rw [hs4_fr]; omega)
      (fun p _ hp => hl2C_fit p hp)
      (hfit_fr _ (by dsimp only [sd0, l2C, l2H, l1C, l1H, uC, uH, V1]; omega))
      (hfit_fr _ (by dsimp only [sd0]; rw [hs4_fr]; omega))
      (hfit5.of_le (by omega))
  rw [hc0_def] at hc0_eq
  rw [hs₅_def] at hfr_s0 hframe_s0 hdone_s0
  dsimp only [sd0] at hmc_s0 hc0_eq hfr_s0 hframe_s0 hdone_s0
  rw [Nat.sub_zero] at hfr_s0 hc0_eq
  have hs5_fr : s₅.frontier = s₀.frontier + 3 * c0 := by rw [hfr_s0, hs4_fr, hc0_eq]
  have hs5_s4 : ∀ a < s₀.frontier, s₅.mem a = s₄.mem a := fun a ha =>
    hframe_s0 a (by rw [hs4_fr]; exact ha)
  have hs5_out : ∀ a < s₀.frontier, ¬(sc.scBase ≤ a ∧ a < sc.scBase + mawScratchSize d.V sc.E) →
      s₅.mem a = s₀.mem a := fun a ha hns => (hs5_s4 a ha).trans (hs4_out a hns)
  -- Step 6: `emitCase1Prog d`
  obtain ⟨hsf_s1, hv_s1, hmc_s1, _, hfr_s1, hframe_s1, _, _, idx1_e, h1_fwd_e, h1_sort_e,
    h1_bwd_e⟩ :=
    emitCase1Prog_spec (w := w) (E := sc.E) d (s₀ := s₅) hV1
      (by rw [hs5_fr]; omega) (by rw [hs5_fr]; omega) (by rw [hs5_fr]; omega)
      (by rw [hs5_fr]; omega) (by rw [hs5_fr]; omega) (by rw [hs5_fr]; omega)
      (by rw [hs5_fr]; omega) (by rw [hs5_fr]; omega) (by rw [hs5_fr]; omega)
      (fun v hv => by
        rw [hs5_out _ (add_lt_of_add_le hfr_par hv) (not_mem_interval_of_disj hdisj.par hv)]
        exact hpar_lt v hv)
      (fun e he => by
        rw [hs5_out _ (add_lt_of_add_le hfr_ad he) (not_mem_interval_of_disj hdisj.ad he)]
        exact hadj_lt e he)
      (fun v hv => by
        rw [hs5_out _ (add_lt_of_add_le hfr_ah (by omega))
            (not_mem_interval_of_disj hdisj.ah (by omega)),
          hs5_out _ (add_lt_of_add_le hfr_ah (by omega))
            (not_mem_interval_of_disj hdisj.ah (by omega))]
        exact hah_mono v hv)
      (by rw [hs5_out _ (add_lt_of_add_le hfr_ah (Nat.lt_succ_self _))
            (not_mem_interval_of_disj hdisj.ah (Nat.lt_succ_self _))]; exact le_of_eq hah_end)
      (fun v hv1 hv _ => by
        have hp_lt := hpar_lt v hv
        rw [hs5_out _ (add_lt_of_add_le hfr_rep hv) (not_mem_interval_of_disj hdisj.rep hv),
          hs5_out _ (add_lt_of_add_le hfr_par hv) (not_mem_interval_of_disj hdisj.par hv),
          hs5_out _ (add_lt_of_add_le hfr_dep hp_lt) (not_mem_interval_of_disj hdisj.dep hp_lt)]
        exact hpref_bd v hv1 hv)
      (hfit_fr _ (by omega)) (hfit_fr _ (by omega)) (hfit_fr _ (by omega))
      (hfit_fr _ (by omega)) (hfit_fr _ (by omega)) (hfit_fr _ (by omega))
      (hfit_fr _ (by omega)) (hfit_fr _ (by omega)) (hfit_fr _ (by omega))
      (fun e he => by
        rw [hs5_out _ (add_lt_of_add_le hfr_ac he) (not_mem_interval_of_disj hdisj.ac he)]
        exact hfit_vals e he)
      (fun p hp => by
        rw [hs5_out _ (add_lt_of_add_le hfr_op hp) (not_mem_interval_of_disj hdisj.op hp)]
        exact hfit_opv p hp)
      hfit_T (hfit_fr _ (by rw [hs5_fr]; omega)) (hfit5.of_le (by omega))
  rw [hc1_def] at h1_sort_e h1_bwd_e
  rw [hs₆_def] at hframe_s1
  rw [hs₆_def, hc1_def] at hfr_s1 h1_fwd_e
  have hs6_fr : s₆.frontier = s₀.frontier + 3 * (c0 + c1) := by rw [hfr_s1, hs5_fr]; omega
  have hs6_s4 : ∀ a < s₀.frontier, s₆.mem a = s₄.mem a := fun a ha =>
    (hframe_s1 a (by rw [hs5_fr]; omega)).trans (hs5_s4 a ha)
  have hs6_out : ∀ a < s₀.frontier, ¬(sc.scBase ≤ a ∧ a < sc.scBase + mawScratchSize d.V sc.E) →
      s₆.mem a = s₀.mem a := fun a ha hns => (hs6_s4 a ha).trans (hs4_out a hns)
  -- Step 7: `emitDiffLoopProg` (`cls = 3`, `l1 \ u`)
  obtain ⟨hsf_s2, hv_s2, hmc_s2, hfr_s2, hframe_s2, pair2, h2_fwd_e, h2_sort_e, h2_bwd_e⟩ :=
    emitDiffLoopProg_spec (w := w) (E := sc.E) dd2 (s₀ := s₆) hV1 (by rw [hs6_fr]; omega)
      (by dsimp only [dd2]; rw [hs6_fr]; omega) (by dsimp only [dd2]; rw [hs6_fr]; omega)
      (by dsimp only [dd2]; rw [hs6_fr]; omega) (by dsimp only [dd2]; rw [hs6_fr]; omega)
      (by dsimp only [dd2]; rw [hs6_fr]; omega) (by dsimp only [dd2]; rw [hs6_fr]; omega)
      (by dsimp only [dd2, uH, V1]; rw [hs6_fr]; omega)
      (by dsimp only [dd2, uC, uH, V1]; rw [hs6_fr]; omega)
      (by dsimp only [dd2, l1H, uC, uH, V1]; rw [hs6_fr]; omega)
      (by dsimp only [dd2, l1C, l1H, uC, uH, V1]; rw [hs6_fr]; omega)
      (fun v hv => by
        dsimp only [dd2] at hv ⊢
        rw [hs6_out _ (add_lt_of_add_le hfr_par hv) (not_mem_interval_of_disj hdisj.par hv)]
        exact hpar_lt v hv)
      (fun v hv => by
        dsimp only [dd2] at hv ⊢
        rw [hs6_s4 (uH + v) (by omega), hs6_s4 (uH + (v + 1)) (by omega)]; exact hcsr0.hmono v hv)
      (by dsimp only [dd2]; rw [hs6_s4 (uH + d.V) (by omega)]; exact hcsr0.hend)
      (fun v hv => by
        dsimp only [dd2] at hv ⊢
        rw [hs6_s4 (l1H + v) (by omega), hs6_s4 (l1H + (v + 1)) (by omega)]
        exact hcsr1.hmono v hv)
      (by dsimp only [dd2]; rw [hs6_s4 (l1H + d.V) (by omega)]; exact hcsr1.hend)
      (fun v hv j₁ j₂ h1 h12 h2 => by
        dsimp only [dd2] at hv h1 h2 ⊢
        rw [hs6_s4 (uH + v) (by omega)] at h1; rw [hs6_s4 (uH + (v + 1)) (by omega)] at h2
        have h2E : j₂ < sc.E := lt_of_lt_of_le h2
          (le_trans (head_mono_le hcsr0.hmono (show v + 1 ≤ d.V by omega) le_rfl) hcsr0.hend)
        rw [hs6_s4 (uC + j₁) (by omega), hs6_s4 (uC + j₂) (by omega)]
        exact hcsr0.hsort v hv j₁ j₂ h1 h12 h2)
      (fun v hv i₁ i₂ h1 h12 h2 => by
        dsimp only [dd2] at hv h1 h2 ⊢
        rw [hs6_s4 (l1H + v) (by omega)] at h1; rw [hs6_s4 (l1H + (v + 1)) (by omega)] at h2
        have h2E : i₂ < sc.E := lt_of_lt_of_le h2
          (le_trans (head_mono_le hcsr1.hmono (show v + 1 ≤ d.V by omega) le_rfl) hcsr1.hend)
        rw [hs6_s4 (l1C + i₁) (by omega), hs6_s4 (l1C + i₂) (by omega)]
        exact hcsr1.hsort v hv i₁ i₂ h1 h12 h2)
      (fun v hv1 hv _ => by
        dsimp only [dd2] at hv ⊢
        have hp_lt := hpar_lt v hv
        rw [hs6_out _ (add_lt_of_add_le hfr_rep hv) (not_mem_interval_of_disj hdisj.rep hv),
          hs6_out _ (add_lt_of_add_le hfr_par hv) (not_mem_interval_of_disj hdisj.par hv),
          hs6_out _ (add_lt_of_add_le hfr_dep hp_lt) (not_mem_interval_of_disj hdisj.dep hp_lt)]
        exact hpref_bd v hv1 hv)
      (hfit_fr _ (by dsimp only [dd2]; omega)) (hfit_fr _ (by dsimp only [dd2]; omega))
      (hfit_fr _ (by dsimp only [dd2]; omega)) (hfit_fr _ (by dsimp only [dd2]; omega))
      (hfit_fr _ (by dsimp only [dd2]; omega)) (hfit_fr _ (by dsimp only [dd2]; omega))
      (hfit_fr _ (by dsimp only [dd2, uH, V1]; omega))
      (hfit_fr _ (by dsimp only [dd2, uC, uH, V1]; omega))
      (hfit_fr _ (by dsimp only [dd2, l1H, uC, uH, V1]; omega))
      (hfit_fr _ (by dsimp only [dd2, l1C, l1H, uC, uH, V1]; omega))
      (fun i hi => by
        dsimp only [dd2] at hi ⊢
        rw [hs6_s4 (l1H + d.V) (by omega)] at hi
        have hiE : i < sc.E := lt_of_lt_of_le hi hcsr1.hend
        rw [hs6_s4 (l1C + i) (by omega)]; exact hl1_fit i hi)
      (fun p hp => by
        dsimp only [dd2] at hp ⊢
        rw [hs6_out _ (add_lt_of_add_le hfr_op hp) (not_mem_interval_of_disj hdisj.op hp)]
        exact hfit_opv p hp)
      hfit_T (hfit_fr _ (by omega))
      (hfit_fr _ (by rw [hs6_fr, hc2_def]; omega)) (hfit5.of_le (by omega))
  rw [hc2_def] at hmc_s2 h2_sort_e h2_bwd_e
  rw [hs₇_def] at hframe_s2
  rw [hs₇_def, hc2_def] at hfr_s2 h2_fwd_e
  have hs7_fr : s₇.frontier = s₀.frontier + 3 * (c0 + c1 + c2) := by rw [hfr_s2, hs6_fr]; omega
  have hs7_s4 : ∀ a < s₀.frontier, s₇.mem a = s₄.mem a := fun a ha =>
    (hframe_s2 a (by rw [hs6_fr]; omega)).trans (hs6_s4 a ha)
  have hs7_out : ∀ a < s₀.frontier, ¬(sc.scBase ≤ a ∧ a < sc.scBase + mawScratchSize d.V sc.E) →
      s₇.mem a = s₀.mem a := fun a ha hns => (hs7_s4 a ha).trans (hs4_out a hns)
  -- Step 8: `emitDiffLoopProg` (`cls = 1`, `l13 \ u`)
  obtain ⟨hsf_s3, hv_s3, hmc_s3, hfr_s3, hframe_s3, pair3, h3_fwd_e, h3_sort_e, h3_bwd_e⟩ :=
    emitDiffLoopProg_spec (w := w) (E := sc.E) dd3 (s₀ := s₇) hV1 (by rw [hs7_fr]; omega)
      (by dsimp only [dd3]; rw [hs7_fr]; omega) (by dsimp only [dd3]; rw [hs7_fr]; omega)
      (by dsimp only [dd3]; rw [hs7_fr]; omega) (by dsimp only [dd3]; rw [hs7_fr]; omega)
      (by dsimp only [dd3]; rw [hs7_fr]; omega) (by dsimp only [dd3]; rw [hs7_fr]; omega)
      (by dsimp only [dd3, uH, V1]; rw [hs7_fr]; omega)
      (by dsimp only [dd3, uC, uH, V1]; rw [hs7_fr]; omega)
      (by dsimp only [dd3, l13H, l2C, l2H, l1C, l1H, uC, uH, V1]; rw [hs7_fr]; omega)
      (by dsimp only [dd3, l13C, l13H, l2C, l2H, l1C, l1H, uC, uH, V1]; rw [hs7_fr]; omega)
      (fun v hv => by
        dsimp only [dd3] at hv ⊢
        rw [hs7_out _ (add_lt_of_add_le hfr_par hv) (not_mem_interval_of_disj hdisj.par hv)]
        exact hpar_lt v hv)
      (fun v hv => by
        dsimp only [dd3] at hv ⊢
        rw [hs7_s4 (uH + v) (by omega), hs7_s4 (uH + (v + 1)) (by omega)]; exact hcsr0.hmono v hv)
      (by dsimp only [dd3]; rw [hs7_s4 (uH + d.V) (by omega)]; exact hcsr0.hend)
      (fun v hv => by
        dsimp only [dd3] at hv ⊢
        rw [hs7_s4 (l13H + v) (by omega), hs7_s4 (l13H + (v + 1)) (by omega)]
        exact hcsr3.hmono v hv)
      (by dsimp only [dd3]; rw [hs7_s4 (l13H + d.V) (by omega)]; exact hcsr3.hend)
      (fun v hv j₁ j₂ h1 h12 h2 => by
        dsimp only [dd3] at hv h1 h2 ⊢
        rw [hs7_s4 (uH + v) (by omega)] at h1; rw [hs7_s4 (uH + (v + 1)) (by omega)] at h2
        have h2E : j₂ < sc.E := lt_of_lt_of_le h2
          (le_trans (head_mono_le hcsr0.hmono (show v + 1 ≤ d.V by omega) le_rfl) hcsr0.hend)
        rw [hs7_s4 (uC + j₁) (by omega), hs7_s4 (uC + j₂) (by omega)]
        exact hcsr0.hsort v hv j₁ j₂ h1 h12 h2)
      (fun v hv i₁ i₂ h1 h12 h2 => by
        dsimp only [dd3] at hv h1 h2 ⊢
        rw [hs7_s4 (l13H + v) (by omega)] at h1; rw [hs7_s4 (l13H + (v + 1)) (by omega)] at h2
        have h2E : i₂ < sc.E := lt_of_lt_of_le h2
          (le_trans (head_mono_le hcsr3.hmono (show v + 1 ≤ d.V by omega) le_rfl) hcsr3.hend)
        rw [hs7_s4 (l13C + i₁) (by omega), hs7_s4 (l13C + i₂) (by omega)]
        exact hcsr3.hsort v hv i₁ i₂ h1 h12 h2)
      (fun v hv1 hv _ => by
        dsimp only [dd3] at hv ⊢
        have hp_lt := hpar_lt v hv
        rw [hs7_out _ (add_lt_of_add_le hfr_rep hv) (not_mem_interval_of_disj hdisj.rep hv),
          hs7_out _ (add_lt_of_add_le hfr_par hv) (not_mem_interval_of_disj hdisj.par hv),
          hs7_out _ (add_lt_of_add_le hfr_dep hp_lt) (not_mem_interval_of_disj hdisj.dep hp_lt)]
        exact hpref_bd v hv1 hv)
      (hfit_fr _ (by dsimp only [dd3]; omega)) (hfit_fr _ (by dsimp only [dd3]; omega))
      (hfit_fr _ (by dsimp only [dd3]; omega)) (hfit_fr _ (by dsimp only [dd3]; omega))
      (hfit_fr _ (by dsimp only [dd3]; omega)) (hfit_fr _ (by dsimp only [dd3]; omega))
      (hfit_fr _ (by dsimp only [dd3, uH, V1]; omega))
      (hfit_fr _ (by dsimp only [dd3, uC, uH, V1]; omega))
      (hfit_fr _ (by dsimp only [dd3, l13H, l2C, l2H, l1C, l1H, uC, uH, V1]; omega))
      (hfit_fr _ (by dsimp only [dd3, l13C, l13H, l2C, l2H, l1C, l1H, uC, uH, V1]; omega))
      (fun i hi => by
        dsimp only [dd3] at hi ⊢
        rw [hs7_s4 (l13H + d.V) (by omega)] at hi
        have hiE : i < sc.E := lt_of_lt_of_le hi hcsr3.hend
        rw [hs7_s4 (l13C + i) (by omega)]; exact hl13_fit i hi)
      (fun p hp => by
        dsimp only [dd3] at hp ⊢
        rw [hs7_out _ (add_lt_of_add_le hfr_op hp) (not_mem_interval_of_disj hdisj.op hp)]
        exact hfit_opv p hp)
      hfit_T (hfit_fr _ (by omega))
      (hfit_fr _ (by rw [hs7_fr, hc3_def]; omega)) (hfit5.of_le (by omega))
  rw [hc3_def] at hmc_s3 h3_sort_e h3_bwd_e
  rw [hs₈_def] at hframe_s3
  rw [hs₈_def, hc3_def] at hfr_s3 h3_fwd_e
  have hs8_fr : s₈.frontier = s₀.frontier + 3 * (c0 + c1 + c2 + c3) := by
    rw [hfr_s3, hs7_fr]; omega
  have hs8_seg0 : ∀ a, s₀.frontier ≤ a → a < s₀.frontier + 3 * c0 → s₈.mem a = s₅.mem a :=
    fun a _ ha => (hframe_s3 a (by rw [hs7_fr]; omega)).trans
      ((hframe_s2 a (by rw [hs6_fr]; omega)).trans (hframe_s1 a (by rw [hs5_fr]; omega)))
  have hs8_seg1 : ∀ a, s₀.frontier + 3 * c0 ≤ a → a < s₀.frontier + 3 * (c0 + c1) →
      s₈.mem a = s₆.mem a := fun a _ ha =>
    (hframe_s3 a (by rw [hs7_fr]; omega)).trans (hframe_s2 a (by rw [hs6_fr]; omega))
  have hs8_seg2 : ∀ a, s₀.frontier + 3 * (c0 + c1) ≤ a → a < s₀.frontier + 3 * (c0 + c1 + c2) →
      s₈.mem a = s₇.mem a := fun a _ ha => hframe_s3 a (by rw [hs7_fr]; omega)
  have hs8_out : ∀ a < s₀.frontier, ¬(sc.scBase ≤ a ∧ a < sc.scBase + mawScratchSize d.V sc.E) →
      s₈.mem a = s₀.mem a := fun a ha hns =>
    (hframe_s3 a (by rw [hs7_fr]; omega)).trans (hs7_out a ha hns)
  have hcase1_iff : ∀ v e, isCase1Edge d s₅.mem v e ↔ isCase1Edge d s₀.mem v e := fun v e => by
    constructor
    · rintro ⟨hv1, hv_lt, hsfv, hclv, he1, he2, hsfz, hclz, hdpz, hclpz⟩
      rw [hs5_out _ (add_lt_of_add_le hfr_sf hv_lt)
        (not_mem_interval_of_disj hdisj.sf hv_lt)] at hsfv
      rw [hs5_out _ (add_lt_of_add_le hfr_cls hv_lt)
        (not_mem_interval_of_disj hdisj.cls hv_lt)] at hclv
      rw [hs5_out _ (add_lt_of_add_le hfr_ah (by omega))
        (not_mem_interval_of_disj hdisj.ah (by omega))] at he1
      rw [hs5_out _ (add_lt_of_add_le hfr_ah (by omega))
        (not_mem_interval_of_disj hdisj.ah (by omega))] at he2
      have heE : e < sc.E := lt_of_lt_of_le he2
        (le_trans (head_mono_le hah_mono (show v + 1 ≤ d.V by omega) le_rfl) (le_of_eq hah_end))
      rw [hs5_out _ (add_lt_of_add_le hfr_ad heE)
        (not_mem_interval_of_disj hdisj.ad heE)] at hsfz hclz hdpz hclpz
      have hz_lt := hadj_lt e heE
      have hp_lt := hpar_lt v hv_lt
      have hpz_lt := hpar_lt _ hz_lt
      rw [hs5_out _ (add_lt_of_add_le hfr_sf hz_lt)
        (not_mem_interval_of_disj hdisj.sf hz_lt)] at hsfz
      rw [hs5_out _ (add_lt_of_add_le hfr_cls hz_lt)
        (not_mem_interval_of_disj hdisj.cls hz_lt)] at hclz
      rw [hs5_out _ (add_lt_of_add_le hfr_par hz_lt)
        (not_mem_interval_of_disj hdisj.par hz_lt)] at hdpz hclpz
      rw [hs5_out _ (add_lt_of_add_le hfr_par hv_lt)
        (not_mem_interval_of_disj hdisj.par hv_lt)] at hdpz
      rw [hs5_out _ (add_lt_of_add_le hfr_dep hpz_lt)
          (not_mem_interval_of_disj hdisj.dep hpz_lt),
        hs5_out _ (add_lt_of_add_le hfr_dep hp_lt)
          (not_mem_interval_of_disj hdisj.dep hp_lt)] at hdpz
      rw [hs5_out _ (add_lt_of_add_le hfr_cls hpz_lt)
        (not_mem_interval_of_disj hdisj.cls hpz_lt)] at hclpz
      exact ⟨hv1, hv_lt, hsfv, hclv, he1, he2, hsfz, hclz, hdpz, hclpz⟩
    · rintro ⟨hv1, hv_lt, hsfv, hclv, he1, he2, hsfz, hclz, hdpz, hclpz⟩
      have heE : e < sc.E := lt_of_lt_of_le he2
        (le_trans (head_mono_le hah_mono (show v + 1 ≤ d.V by omega) le_rfl) (le_of_eq hah_end))
      have hz_lt := hadj_lt e heE
      have hp_lt := hpar_lt v hv_lt
      have hpz_lt := hpar_lt _ hz_lt
      refine ⟨hv1, hv_lt,
        by rw [hs5_out _ (add_lt_of_add_le hfr_sf hv_lt)
             (not_mem_interval_of_disj hdisj.sf hv_lt)]; exact hsfv,
        by rw [hs5_out _ (add_lt_of_add_le hfr_cls hv_lt)
             (not_mem_interval_of_disj hdisj.cls hv_lt)]; exact hclv,
        by rw [hs5_out _ (add_lt_of_add_le hfr_ah (by omega))
             (not_mem_interval_of_disj hdisj.ah (by omega))]; exact he1,
        by rw [hs5_out _ (add_lt_of_add_le hfr_ah (by omega))
             (not_mem_interval_of_disj hdisj.ah (by omega))]; exact he2,
        by rw [hs5_out _ (add_lt_of_add_le hfr_ad heE) (not_mem_interval_of_disj hdisj.ad heE),
             hs5_out _ (add_lt_of_add_le hfr_sf hz_lt) (not_mem_interval_of_disj hdisj.sf hz_lt)]
           exact hsfz,
        by rw [hs5_out _ (add_lt_of_add_le hfr_ad heE) (not_mem_interval_of_disj hdisj.ad heE),
             hs5_out _ (add_lt_of_add_le hfr_cls hz_lt) (not_mem_interval_of_disj hdisj.cls hz_lt)]
           exact hclz,
        by rw [hs5_out _ (add_lt_of_add_le hfr_ad heE) (not_mem_interval_of_disj hdisj.ad heE),
             hs5_out _ (add_lt_of_add_le hfr_par hz_lt) (not_mem_interval_of_disj hdisj.par hz_lt),
             hs5_out _ (add_lt_of_add_le hfr_par hv_lt) (not_mem_interval_of_disj hdisj.par hv_lt),
             hs5_out _ (add_lt_of_add_le hfr_dep hpz_lt)
               (not_mem_interval_of_disj hdisj.dep hpz_lt),
             hs5_out _ (add_lt_of_add_le hfr_dep hp_lt)
               (not_mem_interval_of_disj hdisj.dep hp_lt)]
           exact hdpz,
        by rw [hs5_out _ (add_lt_of_add_le hfr_ad heE) (not_mem_interval_of_disj hdisj.ad heE),
             hs5_out _ (add_lt_of_add_le hfr_par hz_lt) (not_mem_interval_of_disj hdisj.par hz_lt),
             hs5_out _ (add_lt_of_add_le hfr_cls hpz_lt)
               (not_mem_interval_of_disj hdisj.cls hpz_lt)]
           exact hclpz⟩
  refine ⟨by
      unfold B10PipelineSafe; dsimp only
      rw [hs₁_def, hs₂_def, hs₃_def, hs₄_def, hs₅_def, hc0_def,
        hs₆_def, hc1_def, hs₇_def, hc2_def, hc3_def]
      exact ⟨hfit5, hfit_fr _ (by rw [mawScratchSize_val]; omega), hfit_fr _ (by omega),
        hsf0, hsf1, hsf2, hsf3, hsf_s0, hsf_s1, hsf_s2, hsf_s3⟩,
    by unfold runB10Pipeline; dsimp only
       refine validHistory_bind_step hv0 ?_; rw [hs₁_def]
       refine validHistory_bind_step hv1 ?_; rw [hs₂_def]
       refine validHistory_bind_step hv2 ?_; rw [hs₃_def]
       refine validHistory_bind_step hv3 ?_; rw [hs₄_def]
       refine validHistory_read_bind (by rw [hs4_fr]; omega) ?_
       refine validHistory_bind_step hv_s0 ?_; rw [hs₅_def]
       refine validHistory_bind_step hv_s1 ?_; rw [hs₆_def]
       refine validHistory_bind_step hv_s2 ?_; rw [hs₇_def]
       exact validHistory_bind_step hv_s3 (validHistory_pure w _ _),
    by rw [hres_all]; unfold runB10Pipeline; dsimp only
       rw [memoryCost_bind', hs₁_def, memoryCost_bind', hs₂_def, memoryCost_bind', hs₃_def,
         memoryCost_bind', hs₄_def, memoryCost_bind', memoryCost_read, clientResult_read,
         clientState_read, memoryCost_bind', hs₅_def, memoryCost_bind', hs₆_def,
         memoryCost_bind', hs₇_def, memoryCost_bind', memoryCost_pure]
       change memoryCost (filterEdgesProg fd0) s₀ + (memoryCost (filterEdgesProg fd1) s₁ +
         (memoryCost (filterEdgesProg fd2) s₂ + (memoryCost (filterEdgesProg fd3) s₃ +
         (1 + (memoryCost (emitSingleListProg sd0) s₄ + (memoryCost (emitCase1Prog d) s₅ +
         (memoryCost (emitDiffLoopProg dd2) s₆ + (memoryCost (emitDiffLoopProg dd3) s₇ + 0))))))))
         ≤ _
       dsimp only [fd0, fd1, fd2, fd3, sd0, dd2, dd3, V1, uH, uC, l1H, l1C, l2H, l2C, l13H, l13C]
         at hmc0 hmc1 hmc2 hmc3 hmc_s0 hmc_s1 hmc_s2 hmc_s3 ⊢
       omega,
    by rw [hst_all, hres_all]; exact hs8_fr,
    fun a ha hns => by rw [hst_all]; exact hs8_out a ha hns,
    c0, c1, c2, c3, hres_all,
    -- Seg 0
    fun t ht => by
      rw [hst_all]
      have ht' : t < l2RootHi := by omega
      obtain ⟨h0, h1, h2⟩ := hdone_s0 t ht'
      rw [hs4_fr] at h0 h1 h2; rw [Nat.zero_add] at h2
      rw [hs8_seg0 _ (by omega) (by omega), hs8_seg0 _ (by omega) (by omega),
        hs8_seg0 _ (by omega) (by omega), h0, h1, h2]
      refine ⟨rfl, rfl, ?_⟩
      obtain ⟨p, hp1, hp2, hsf, hmk, hpe⟩ := hcsr2.hfwd 0 hV1 t (by rw [hcsr2.h0]; omega) ht'
      exact ⟨p, hp1, hp2, hsf, by simpa [maskMatchesMode_val] using hmk, hpe⟩,
    fun t₁ t₂ h12 h2 => by
      rw [hst_all, hs8_seg0 _ (by omega) (by omega), hs8_seg0 _ (by omega) (by omega),
        ← hs4_fr, (hdone_s0 t₁ (by omega)).2.2, (hdone_s0 t₂ (by omega)).2.2, Nat.zero_add,
        Nat.zero_add]
      have h2' : t₂ < s₄.mem (l2H + (0 + 1)) := by
        rw [Nat.zero_add]; change t₂ < l2RootHi; rw [← hc0_eq]; exact h2
      exact hcsr2.hsort 0 hV1 t₁ t₂ (by rw [hcsr2.h0]; omega) h12 h2',
    fun p hp1 hp2 hsf hcl => by
      rw [hst_all]
      obtain ⟨q, _, hq2, hqc⟩ := hcsr2.hbwd 0 hV1 p hp1 hp2 hsf (by simp [maskMatchesMode_val, hcl])
      have hq2' : q < l2RootHi := by simpa only [Nat.zero_add] using hq2
      refine ⟨q, by omega, ?_⟩
      rw [hs8_seg0 _ (by omega) (by omega), ← hs4_fr, (hdone_s0 q hq2').2.2, Nat.zero_add, hqc],
    -- Seg 1
    ⟨idx1_e,
      fun t ht => by
        rw [hst_all]
        obtain ⟨hce, hm0, hm1, hm2⟩ := h1_fwd_e t ht
        have hce0 := (hcase1_iff _ _).mp hce
        have ⟨hv1, hv_lt, _, _, _, he2, _, _, _, _⟩ := hce0
        set v := (idx1_e t).1; set e := (idx1_e t).2
        have heE : e < sc.E := lt_of_lt_of_le he2
          (le_trans (head_mono_le hah_mono (show v + 1 ≤ d.V by omega) le_rfl) (le_of_eq hah_end))
        have hp_lt := hpar_lt v hv_lt
        have hpref_eq : s₅.mem (d.depth + s₅.mem (d.parent + v)) + 1 =
            s₀.mem (d.depth + s₀.mem (d.parent + v)) + 1 := by
          rw [hs5_out _ (add_lt_of_add_le hfr_par hv_lt) (not_mem_interval_of_disj hdisj.par hv_lt),
            hs5_out _ (add_lt_of_add_le hfr_dep hp_lt) (not_mem_interval_of_disj hdisj.dep hp_lt)]
        have hrep_eq : s₅.mem (d.rep + v) = s₀.mem (d.rep + v) :=
          hs5_out _ (add_lt_of_add_le hfr_rep hv_lt) (not_mem_interval_of_disj hdisj.rep hv_lt)
        have hpref_le := hpref_bd v hv1 hv_lt
        have hpos_lt : d.Tlen - s₀.mem (d.rep + v) -
            (s₀.mem (d.depth + s₀.mem (d.parent + v)) + 1) < d.Tlen := by omega
        have hidx0 : s₀.frontier + 3 * (c0 + t) = s₅.frontier + 3 * t := by rw [hs5_fr]; omega
        have hidx1 : s₀.frontier + 3 * (c0 + t) + 1 = s₅.frontier + 3 * t + 1 := by
          rw [hs5_fr]; omega
        have hidx2 : s₀.frontier + 3 * (c0 + t) + 2 = s₅.frontier + 3 * t + 2 := by
          rw [hs5_fr]; omega
        exact ⟨hce0,
          by rw [hs8_seg1 _ (by omega) (by omega), hidx0, hm0, hpref_eq, hrep_eq,
               hs5_out _ (add_lt_of_add_le hfr_op hpos_lt)
                 (not_mem_interval_of_disj hdisj.op hpos_lt)],
          by rw [hs8_seg1 _ (by omega) (by omega), hidx1, hm1, hpref_eq],
          by rw [hs8_seg1 _ (by omega) (by omega), hidx2, hm2,
               hs5_out _ (add_lt_of_add_le hfr_ac heE) (not_mem_interval_of_disj hdisj.ac heE)]⟩,
      h1_sort_e,
      fun v e hce0 => h1_bwd_e v e ((hcase1_iff v e).mpr hce0)⟩,
    -- Seg 2
    ⟨pair2,
      fun t ht => by
        rw [hst_all]
        obtain ⟨hdp, hm0, hm1, hm2⟩ := h2_fwd_e t ht
        dsimp only [dd2] at hdp hm0 hm1 hm2
        obtain ⟨hv1, hv_lt, hsfv, hclv, ⟨i, hi1, hi2, hbi⟩, hne_j⟩ := hdp
        dsimp only at hv_lt hsfv hclv hi1 hi2 hbi hne_j
        set v := (pair2 t).1; set b := (pair2 t).2
        rw [hs6_out _ (add_lt_of_add_le hfr_sf hv_lt)
          (not_mem_interval_of_disj hdisj.sf hv_lt)] at hsfv
        rw [hs6_out _ (add_lt_of_add_le hfr_cls hv_lt)
          (not_mem_interval_of_disj hdisj.cls hv_lt)] at hclv
        have hp_lt := hpar_lt v hv_lt
        set p := s₀.mem (d.parent + v)
        have hp_eq : s₆.mem (d.parent + v) = p :=
          hs6_out _ (add_lt_of_add_le hfr_par hv_lt) (not_mem_interval_of_disj hdisj.par hv_lt)
        rw [hp_eq, hs6_s4 (l1H + p) (by omega)] at hi1
        rw [hp_eq, hs6_s4 (l1H + (p + 1)) (by omega)] at hi2
        have hiE : i < sc.E := lt_of_lt_of_le hi2
          (le_trans (head_mono_le hcsr1.hmono (show p + 1 ≤ d.V by omega) le_rfl) hcsr1.hend)
        rw [hs6_s4 (l1C + i) (by omega)] at hbi
        obtain ⟨q, hq1, hq2, hsfz, hmkz, hqe⟩ := hcsr1.hfwd p hp_lt i hi1 hi2
        have hpref_eq :
            s₆.mem (d.depth + s₆.mem (d.parent + v)) + 1 = s₀.mem (d.depth + p) + 1 := by
          rw [hp_eq, hs6_out _ (add_lt_of_add_le hfr_dep hp_lt)
            (not_mem_interval_of_disj hdisj.dep hp_lt)]
        have hrep_eq : s₆.mem (d.rep + v) = s₀.mem (d.rep + v) :=
          hs6_out _ (add_lt_of_add_le hfr_rep hv_lt) (not_mem_interval_of_disj hdisj.rep hv_lt)
        have hpref_le := hpref_bd v hv1 hv_lt
        have hpos_lt : d.Tlen - s₀.mem (d.rep + v) - (s₀.mem (d.depth + p) + 1) < d.Tlen := by omega
        have hidx0 : s₀.frontier + 3 * (c0 + c1 + t) = s₆.frontier + 3 * t := by rw [hs6_fr]; omega
        have hidx1 : s₀.frontier + 3 * (c0 + c1 + t) + 1 = s₆.frontier + 3 * t + 1 := by
          rw [hs6_fr]; omega
        have hidx2 : s₀.frontier + 3 * (c0 + c1 + t) + 2 = s₆.frontier + 3 * t + 2 := by
          rw [hs6_fr]; omega
        refine ⟨hv1, hv_lt, hsfv, hclv,
          ⟨q, hq1, hq2, hsfz, by simpa [maskMatchesMode_val] using hmkz, hqe.symm.trans hbi⟩,
          fun q' hq1' hq2' hsf' => by
            obtain ⟨j, hj1, hj2, hjc⟩ := hcsr0.hbwd v hv_lt q' hq1' hq2' hsf'
              (by simp [maskMatchesMode_val])
            have hjE : j < sc.E := lt_of_lt_of_le hj2
              (le_trans (head_mono_le hcsr0.hmono (show v + 1 ≤ d.V by omega) le_rfl) hcsr0.hend)
            have h := hne_j j (by rw [hs6_s4 (uH + v) (by omega)]; exact hj1)
              (by rw [hs6_s4 (uH + (v + 1)) (by omega)]; exact hj2)
            rw [hs6_s4 (uC + j) (by omega), hjc] at h; exact h,
          by rw [hs8_seg2 _ (by omega) (by omega), hidx0, hm0, hpref_eq, hrep_eq,
               hs6_out _ (add_lt_of_add_le hfr_op hpos_lt)
                 (not_mem_interval_of_disj hdisj.op hpos_lt)],
          by rw [hs8_seg2 _ (by omega) (by omega), hidx1, hm1, hpref_eq],
          by rw [hs8_seg2 _ (by omega) (by omega), hidx2, hm2]⟩,
      h2_sort_e,
      fun v b hv1 hv_lt hsfv hclv ⟨q, hq1, hq2, hsfz, hclz, hqc⟩ hno => by
        have hp_lt := hpar_lt v hv_lt
        set p := s₀.mem (d.parent + v)
        obtain ⟨i, hi1, hi2, hic⟩ := hcsr1.hbwd p hp_lt q hq1 hq2 hsfz
          (by simp [maskMatchesMode_val, hclz])
        have hiE : i < sc.E := lt_of_lt_of_le hi2
          (le_trans (head_mono_le hcsr1.hmono (show p + 1 ≤ d.V by omega) le_rfl) hcsr1.hend)
        have hdp : isDiffLoopPair dd2 s₆.mem v b := by
          dsimp only [isDiffLoopPair_iff, dd2]
          refine ⟨hv1, hv_lt,
            by rw [hs6_out _ (add_lt_of_add_le hfr_sf hv_lt)
                 (not_mem_interval_of_disj hdisj.sf hv_lt)]; exact hsfv,
            by rw [hs6_out _ (add_lt_of_add_le hfr_cls hv_lt)
                 (not_mem_interval_of_disj hdisj.cls hv_lt)]; exact hclv,
            ⟨i, by rw [hs6_out _ (add_lt_of_add_le hfr_par hv_lt)
                     (not_mem_interval_of_disj hdisj.par hv_lt), hs6_s4 (l1H + p) (by omega)]
                   exact hi1,
              by rw [hs6_out _ (add_lt_of_add_le hfr_par hv_lt)
                   (not_mem_interval_of_disj hdisj.par hv_lt), hs6_s4 (l1H + (p + 1)) (by omega)]
                 exact hi2,
              by rw [hs6_s4 (l1C + i) (by omega), hic, hqc]⟩,
            fun j hj1 hj2 heq => by
              rw [hs6_s4 (uH + v) (by omega)] at hj1; rw [hs6_s4 (uH + (v + 1)) (by omega)] at hj2
              have hjE : j < sc.E := lt_of_lt_of_le hj2
                (le_trans (head_mono_le hcsr0.hmono (show v + 1 ≤ d.V by omega) le_rfl) hcsr0.hend)
              rw [hs6_s4 (uC + j) (by omega)] at heq
              obtain ⟨q', hq1', hq2', hsf', _, hpc'⟩ := hcsr0.hfwd v hv_lt j hj1 hj2
              exact hno q' hq1' hq2' hsf' (hpc'.symm.trans heq)⟩
        exact h2_bwd_e v b hdp⟩,
    -- Seg 3
    ⟨pair3,
      fun t ht => by
        rw [hst_all]
        obtain ⟨hdp, hm0, hm1, hm2⟩ := h3_fwd_e t ht
        dsimp only [dd3] at hdp hm0 hm1 hm2
        obtain ⟨hv1, hv_lt, hsfv, hclv, ⟨i, hi1, hi2, hbi⟩, hne_j⟩ := hdp
        dsimp only at hv_lt hsfv hclv hi1 hi2 hbi hne_j
        set v := (pair3 t).1; set b := (pair3 t).2
        rw [hs7_out _ (add_lt_of_add_le hfr_sf hv_lt)
          (not_mem_interval_of_disj hdisj.sf hv_lt)] at hsfv
        rw [hs7_out _ (add_lt_of_add_le hfr_cls hv_lt)
          (not_mem_interval_of_disj hdisj.cls hv_lt)] at hclv
        have hp_lt := hpar_lt v hv_lt
        set p := s₀.mem (d.parent + v)
        have hp_eq : s₇.mem (d.parent + v) = p :=
          hs7_out _ (add_lt_of_add_le hfr_par hv_lt) (not_mem_interval_of_disj hdisj.par hv_lt)
        rw [hp_eq, hs7_s4 (l13H + p) (by omega)] at hi1
        rw [hp_eq, hs7_s4 (l13H + (p + 1)) (by omega)] at hi2
        have hiE : i < sc.E := lt_of_lt_of_le hi2
          (le_trans (head_mono_le hcsr3.hmono (show p + 1 ≤ d.V by omega) le_rfl) hcsr3.hend)
        rw [hs7_s4 (l13C + i) (by omega)] at hbi
        obtain ⟨q, hq1, hq2, hsfz, hmkz, hqe⟩ := hcsr3.hfwd p hp_lt i hi1 hi2
        have hpref_eq :
            s₇.mem (d.depth + s₇.mem (d.parent + v)) + 1 = s₀.mem (d.depth + p) + 1 := by
          rw [hp_eq, hs7_out _ (add_lt_of_add_le hfr_dep hp_lt)
            (not_mem_interval_of_disj hdisj.dep hp_lt)]
        have hrep_eq : s₇.mem (d.rep + v) = s₀.mem (d.rep + v) :=
          hs7_out _ (add_lt_of_add_le hfr_rep hv_lt) (not_mem_interval_of_disj hdisj.rep hv_lt)
        have hpref_le := hpref_bd v hv1 hv_lt
        have hpos_lt : d.Tlen - s₀.mem (d.rep + v) - (s₀.mem (d.depth + p) + 1) < d.Tlen := by omega
        have hidx0 : s₀.frontier + 3 * (c0 + c1 + c2 + t) = s₇.frontier + 3 * t := by
          rw [hs7_fr]; omega
        have hidx1 : s₀.frontier + 3 * (c0 + c1 + c2 + t) + 1 = s₇.frontier + 3 * t + 1 := by
          rw [hs7_fr]; omega
        have hidx2 : s₀.frontier + 3 * (c0 + c1 + c2 + t) + 2 = s₇.frontier + 3 * t + 2 := by
          rw [hs7_fr]; omega
        refine ⟨hv1, hv_lt, hsfv, hclv,
          ⟨q, hq1, hq2, hsfz, by simpa [maskMatchesMode_val] using hmkz, hqe.symm.trans hbi⟩,
          fun q' hq1' hq2' hsf' => by
            obtain ⟨j, hj1, hj2, hjc⟩ := hcsr0.hbwd v hv_lt q' hq1' hq2' hsf'
              (by simp [maskMatchesMode_val])
            have hjE : j < sc.E := lt_of_lt_of_le hj2
              (le_trans (head_mono_le hcsr0.hmono (show v + 1 ≤ d.V by omega) le_rfl) hcsr0.hend)
            have h := hne_j j (by rw [hs7_s4 (uH + v) (by omega)]; exact hj1)
              (by rw [hs7_s4 (uH + (v + 1)) (by omega)]; exact hj2)
            rw [hs7_s4 (uC + j) (by omega), hjc] at h; exact h,
          by rw [hidx0, hm0, hpref_eq, hrep_eq,
               hs7_out _ (add_lt_of_add_le hfr_op hpos_lt)
                 (not_mem_interval_of_disj hdisj.op hpos_lt)],
          by rw [hidx1, hm1, hpref_eq],
          by rw [hidx2, hm2]⟩,
      h3_sort_e,
      fun v b hv1 hv_lt hsfv hclv ⟨q, hq1, hq2, hsfz, hclz, hqc⟩ hno => by
        have hp_lt := hpar_lt v hv_lt
        set p := s₀.mem (d.parent + v)
        obtain ⟨i, hi1, hi2, hic⟩ := hcsr3.hbwd p hp_lt q hq1 hq2 hsfz
          (by rcases hclz with h | h <;> simp [maskMatchesMode_val, h])
        have hiE : i < sc.E := lt_of_lt_of_le hi2
          (le_trans (head_mono_le hcsr3.hmono (show p + 1 ≤ d.V by omega) le_rfl) hcsr3.hend)
        have hdp : isDiffLoopPair dd3 s₇.mem v b := by
          dsimp only [isDiffLoopPair_iff, dd3]
          refine ⟨hv1, hv_lt,
            by rw [hs7_out _ (add_lt_of_add_le hfr_sf hv_lt)
                 (not_mem_interval_of_disj hdisj.sf hv_lt)]; exact hsfv,
            by rw [hs7_out _ (add_lt_of_add_le hfr_cls hv_lt)
                 (not_mem_interval_of_disj hdisj.cls hv_lt)]; exact hclv,
            ⟨i, by rw [hs7_out _ (add_lt_of_add_le hfr_par hv_lt)
                     (not_mem_interval_of_disj hdisj.par hv_lt), hs7_s4 (l13H + p) (by omega)]
                   exact hi1,
              by rw [hs7_out _ (add_lt_of_add_le hfr_par hv_lt)
                   (not_mem_interval_of_disj hdisj.par hv_lt), hs7_s4 (l13H + (p + 1)) (by omega)]
                 exact hi2,
              by rw [hs7_s4 (l13C + i) (by omega), hic, hqc]⟩,
            fun j hj1 hj2 heq => by
              rw [hs7_s4 (uH + v) (by omega)] at hj1; rw [hs7_s4 (uH + (v + 1)) (by omega)] at hj2
              have hjE : j < sc.E := lt_of_lt_of_le hj2
                (le_trans (head_mono_le hcsr0.hmono (show v + 1 ≤ d.V by omega) le_rfl) hcsr0.hend)
              rw [hs7_s4 (uC + j) (by omega)] at heq
              obtain ⟨q', hq1', hq2', hsf', _, hpc'⟩ := hcsr0.hfwd v hv_lt j hj1 hj2
              exact hno q' hq1' hq2' hsf' (hpc'.symm.trans heq)⟩
        exact h3_bwd_e v b hdp⟩⟩

public section

/-- **Complete Output-Sensitive Specification of `runB10Pipeline`**:
Runs in `≤ 41 * V + 55 * E + 5 + 6 * cnt` memory operations with zero extra working space beyond
`s₀.frontier`, preserves every address below `s₀.frontier` outside `[sc.scBase, sc.scBase + size)`,
and appends `3 * cnt` triple words starting at `s₀.frontier` whose `decodeMawTriples` image is
duplicate-free and equals `{w ∈ mawFamily S B | ∀ c ∈ w, c < σ}`. -/
theorem runB10Pipeline_spec {w k σ : ℕ} [Nonempty (Fin k)]
    {S : Fin k → List ℕ} {seps : Fin k → ℕ} {B : Fin k → Bool} {i₀ : Fin k}
    (d : Case1EmitArgs) (sc : MawScratchArgs) {s₀ : Memory.State}
    (hB : ∀ i, B i = false ↔ i = i₀) (hne : ∃ j : Fin k, j ≠ i₀)
    (hchar : ∀ i, ∀ c ∈ S i, c < σ) (hsep_ge : ∀ i, σ ≤ seps i)
    (hsep : HasUniqueEndMarkers (appendSeps S seps) seps)
    (hD : MawDawgState S seps d sc.E s₀.mem)
    (hdisj : MawScratchDisjoint d sc)
    (hcls_reach : ∀ v < d.V,
      dawgReachable (concatStrings (appendSeps S seps)).reverse
        (buildLCPTree (concatStrings (appendSeps S seps)).length
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (lcpArray (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps
        (rawDawgEdges (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (buildLCPTree (concatStrings (appendSeps S seps)).length
            (suffixArray (concatStrings (appendSeps S seps)).reverse)
            (lcpArray (concatStrings (appendSeps S seps)).reverse
              (suffixArray (concatStrings (appendSeps S seps)).reverse)))) v →
      s₀.mem (d.cls + v) = oneZeroNodeClass S i₀
        (shortestNodeStr (concatStrings (appendSeps S seps)).reverse
          (buildLCPTree (concatStrings (appendSeps S seps)).length
            (suffixArray (concatStrings (appendSeps S seps)).reverse)
            (lcpArray (concatStrings (appendSeps S seps)).reverse
              (suffixArray (concatStrings (appendSeps S seps)).reverse))) v))
    (hcls_unreach : ∀ v < d.V,
      ¬ dawgReachable (concatStrings (appendSeps S seps)).reverse
        (buildLCPTree (concatStrings (appendSeps S seps)).length
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (lcpArray (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps
        (rawDawgEdges (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (buildLCPTree (concatStrings (appendSeps S seps)).length
            (suffixArray (concatStrings (appendSeps S seps)).reverse)
            (lcpArray (concatStrings (appendSeps S seps)).reverse
              (suffixArray (concatStrings (appendSeps S seps)).reverse)))) v →
      s₀.mem (d.cls + v) = 0)
    (hfr_pos : 1 ≤ s₀.frontier)
    (hfr_sf : d.sepFlag + d.V ≤ s₀.frontier) (hfr_par : d.parent + d.V ≤ s₀.frontier)
    (hfr_dep : d.depth + d.V ≤ s₀.frontier) (hfr_rep : d.rep + d.V ≤ s₀.frontier)
    (hfr_op : d.origPos + d.Tlen ≤ s₀.frontier) (hfr_ah : d.adjHead + (d.V + 1) ≤ s₀.frontier)
    (hfr_ac : d.adjChar + sc.E ≤ s₀.frontier) (hfr_ad : d.adjDst + sc.E ≤ s₀.frontier)
    (hfr_cls : d.cls + d.V ≤ s₀.frontier)
    (hfr_sc : sc.scBase + mawScratchSize d.V sc.E ≤ s₀.frontier)
    (hfit_vals : ∀ p < sc.E, Fits w (s₀.mem (d.adjChar + p)))
    (hfit_opv : ∀ p < d.Tlen, Fits w (s₀.mem (d.origPos + p)))
    (hfit_T : Fits w d.Tlen)
    (hfit_out : Fits w (s₀.frontier +
      3 * (Memory.spec 0).clientResult s₀ (runB10Pipeline (d, sc)) + 3 * sc.E + 3))
    (hfit5 : Fits w 5) :
    let s' := (Memory.spec 0).clientState s₀ (runB10Pipeline (d, sc))
    let cnt := (Memory.spec 0).clientResult s₀ (runB10Pipeline (d, sc))
    let out := decodeMawTriples (concatStrings S) (readMemSlice s'.mem s₀.frontier (3 * cnt))
    B10PipelineSafe w (d, sc) s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (runB10Pipeline (d, sc))) ∧
      memoryCost (runB10Pipeline (d, sc)) s₀ ≤ 41 * d.V + 55 * sc.E + 5 + 6 * cnt ∧
      s'.frontier = s₀.frontier + 3 * cnt ∧
      (∀ a < s₀.frontier, ¬(sc.scBase ≤ a ∧ a < sc.scBase + mawScratchSize d.V sc.E) →
        s'.mem a = s₀.mem a) ∧
      out.Nodup ∧
      (∀ w, w ∈ out ↔ w ∈ mawFamily S B ∧ ∀ c ∈ w, c < σ) := by
  dsimp only
  set S' := appendSeps S seps
  set T' := concatStrings S'
  set sa := suffixArray T'.reverse
  set tTree := buildLCPTree T'.length sa (lcpArray T'.reverse sa) with ht_def
  set raw := rawDawgEdges T'.reverse sa tTree
  set pruned := prunedDawgEdges T'.reverse tTree seps raw
  obtain ⟨hV1, hpar_lt, hadj_lt, hpref_bd⟩ := dawgState_basic_bounds hD
  have hiso := spine_pruning_isomorphism hsep (isSuffixArray_suffixArray T'.reverse)
  dsimp only at hiso; rw [← ht_def] at hiso
  have hroot_reach : dawgReachable T'.reverse tTree seps raw 0 := ⟨[], .nil 0⟩
  have hcls_nz_reach : ∀ v < d.V, s₀.mem (d.cls + v) ≠ 0 →
      dawgReachable T'.reverse tTree seps raw v := fun v hv hnz => by
    by_contra hnr; exact hnz (hcls_unreach v hv hnr)
  have hsep0_iff : ∀ v < d.V, s₀.mem (d.sepFlag + v) = 0 ↔
      isSepNodeBool T'.reverse tTree seps v = false := fun v hv => by
    rw [hD.hsep v hv]; cases isSepNodeBool T'.reverse tTree seps v <;> simp
  have hno_pruned : ∀ u < d.V, ∀ b,
      (∀ q, s₀.mem (d.adjHead + u) ≤ q → q < s₀.mem (d.adjHead + (u + 1)) →
        s₀.mem (d.sepFlag + s₀.mem (d.adjDst + q)) = 0 → s₀.mem (d.adjChar + q) ≠ b) →
      ∀ z, (u, b, z) ∈ pruned → isSepNodeBool T'.reverse tTree seps z = true :=
    fun u hu b hno z hpr => by
      by_contra hfl
      have hnsz : isSepNodeBool T'.reverse tTree seps z = false := by
        cases hb' : isSepNodeBool T'.reverse tTree seps z
        · rfl
        · exact absurd hb' hfl
      obtain ⟨p, hp1, hp2, hpc, hpd⟩ := hD.hadj_bwd u hu b z hpr
      have hz_lt : z < d.V := hpd ▸ (hD.hadj_fwd u hu p hp1 hp2).2
      exact hno p hp1 hp2 (by rw [hpd, hsep0_iff z hz_lt]; exact hnsz) hpc
  have hno_mem : ∀ u < d.V, ∀ b,
      (∀ z, (u, b, z) ∈ pruned → isSepNodeBool T'.reverse tTree seps z = true) →
      ∀ q, s₀.mem (d.adjHead + u) ≤ q → q < s₀.mem (d.adjHead + (u + 1)) →
        s₀.mem (d.sepFlag + s₀.mem (d.adjDst + q)) = 0 → s₀.mem (d.adjChar + q) ≠ b :=
    fun u hu b hall q hq1 hq2 hsf heq => by
      obtain ⟨hpr, hz_lt⟩ := hD.hadj_fwd u hu q hq1 hq2
      rw [heq] at hpr
      have htr := hall _ hpr
      rw [(hsep0_iff _ hz_lt).mp hsf] at htr; cases htr
  have hpar_reach : ∀ v, 1 ≤ v → v < d.V → dawgReachable T'.reverse tTree seps raw v →
      dawgReachable T'.reverse tTree seps raw (s₀.mem (d.parent + v)) := fun v hv1 hv_lt hrv => by
    obtain ⟨a, u, hsh⟩ : ∃ a u, shortestNodeStr T'.reverse tTree v = a :: u := by
      cases h : shortestNodeStr T'.reverse tTree v with
      | nil =>
        exfalso; have := hiso.2.2.1 v 0 hrv hroot_reach (by
          rw [familyNodeClass_eq_endPosClass, familyNodeClass_eq_endPosClass, h,
            shortestNodeStr_zero]); omega
      | cons a u => exact ⟨a, u, rfl⟩
    have hpt := shortestNodeStr_tail_mem_parent hsep hv1 hrv hsh
    dsimp only at hpt; rw [← ht_def, ← hD.hpar v hv_lt] at hpt; exact hpt.1
  obtain ⟨hsafe, hval, hmc, hfr, hframe, c0, c1, c2, c3, hcnt,
    hs0_fwd, hs0_sort, hs0_bwd, ⟨idx1, hs1_fwd, hs1_sort, hs1_bwd⟩,
    ⟨pair2, hs2_fwd, hs2_sort, hs2_bwd⟩, ⟨pair3, hs3_fwd, hs3_sort, hs3_bwd⟩⟩ :=
    runB10Pipeline_run d sc hV1 hD.hah0 hD.hah_mono hD.hah_end hpar_lt hadj_lt hD.hadj_sort
      hpref_bd hdisj hfr_pos hfr_sf hfr_par hfr_dep hfr_rep hfr_op hfr_ah hfr_ac
      hfr_ad hfr_cls hfr_sc hfit_vals hfit_opv hfit_T hfit_out hfit5
  have hdec := b10_stream_decode_exact (S := S) (seps := seps) (B := B) (i₀ := i₀)
    (origPos := fun p => s₀.mem (d.origPos + p))
    (mem := ((Memory.spec 0).clientState s₀ (runB10Pipeline (d, sc))).mem)
    (outBase := s₀.frontier) (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3)
    hB hne hchar hsep_ge hsep hD.horig
    -- Seg 0
    (fun t ht => by
      obtain ⟨h0, h1, p, hp1, hp2, hsf, hcl, hpe⟩ := hs0_fwd t ht
      obtain ⟨hpr, hz_lt⟩ := hD.hadj_fwd 0 hV1 p hp1 hp2
      have hrz := (hiso.2.2.2.2.1 0 _ _ hroot_reach).mp hpr |>.1
      exact ⟨h0, h1, _, by rw [hpe]; exact hpr, (hsep0_iff _ hz_lt).mp hsf,
        by rw [← hcls_reach _ hz_lt hrz]; exact hcl⟩)
    hs0_sort
    (fun c z hpr hnsz hclz => by
      obtain ⟨p, hp1, hp2, hpc, hpd⟩ := hD.hadj_bwd 0 hV1 c z hpr
      have hz_lt : z < d.V := hpd ▸ (hD.hadj_fwd 0 hV1 p hp1 hp2).2
      have hrz := (hiso.2.2.2.2.1 0 c z hroot_reach).mp hpr |>.1
      obtain ⟨t, ht, hteq⟩ := hs0_bwd p hp1 hp2 (by rw [hpd, hsep0_iff z hz_lt]; exact hnsz)
        (by rw [hpd, hcls_reach z hz_lt hrz]; exact hclz)
      exact ⟨t, ht, hteq.trans hpc⟩)
    -- Seg 1
    ⟨fun t => ((idx1 t).1, s₀.mem (d.adjChar + (idx1 t).2)),
      fun t ht => by
        obtain ⟨⟨hv1, hv_lt, hsfv, hclv, he1, he2, hsfz, hclz, hdpz, hclpz⟩, hm0, hm1, hm2⟩ :=
          hs1_fwd t ht
        obtain ⟨hpr, hz_lt⟩ := hD.hadj_fwd _ hv_lt _ he1 he2
        have hrv := hcls_nz_reach _ hv_lt (by omega)
        have hrz := (hiso.2.2.2.2.1 _ _ _ hrv).mp hpr |>.1
        have hp_lt := hpar_lt _ hv_lt
        have hpz_lt := hpar_lt _ hz_lt
        have hrpz := hcls_nz_reach _ hpz_lt (by omega)
        exact ⟨hv1, hrv, (hsep0_iff _ hv_lt).mp hsfv, by rw [← hcls_reach _ hv_lt hrv]; exact hclv,
          ⟨_, hpr, (hsep0_iff _ hz_lt).mp hsfz, by rw [← hcls_reach _ hz_lt hrz]; exact hclz,
            by rw [← hD.hpar _ hz_lt, ← hD.hdep _ hpz_lt, ← hD.hpar _ hv_lt, ← hD.hdep _ hp_lt]
               exact hdpz,
            by rw [← hD.hpar _ hz_lt, ← hcls_reach _ hpz_lt hrpz]; exact hclpz⟩,
          by rw [hm0, hD.hTlen, hD.hrep _ hv_lt, hD.hdep _ hp_lt, hD.hpar _ hv_lt],
          by rw [hm1, hD.hdep _ hp_lt, hD.hpar _ hv_lt], hm2⟩,
      fun t₁ t₂ h12 h2 => by
        rcases hs1_sort t₁ t₂ h12 h2 with hlt_v | ⟨heq_v, hlt_e⟩
        · exact Or.inl hlt_v
        · right; refine ⟨heq_v, ?_⟩
          have hc1 := (hs1_fwd t₁ (lt_trans h12 h2)).1
          have hc2 := (hs1_fwd t₂ h2).1
          exact hD.hadj_sort _ hc1.2.1 _ _ hc1.2.2.2.2.1 hlt_e (heq_v ▸ hc2.2.2.2.2.2.1),
      fun v b z hv0 hrv hnsv hclv hpr hnsz hclz hdpz hclpz => by
        have hv_lt : v < d.V := hD.hV.symm ▸ (hiso.2.1 v hrv).1
        obtain ⟨e, he1, he2, hec, hed⟩ := hD.hadj_bwd v hv_lt b z hpr
        have hz_lt : z < d.V := hed ▸ (hD.hadj_fwd v hv_lt e he1 he2).2
        have hrz := (hiso.2.2.2.2.1 v b z hrv).mp hpr |>.1
        have hp_lt := hpar_lt v hv_lt
        have hpz_lt := hpar_lt z hz_lt
        have hrpz : dawgReachable T'.reverse tTree seps raw (tTree.parent.getD z 0) := by
          obtain ⟨a, u, hsh⟩ : ∃ a u, shortestNodeStr T'.reverse tTree v = a :: u := by
            cases h : shortestNodeStr T'.reverse tTree v with
            | nil =>
              exfalso; have := hiso.2.2.1 v 0 hrv hroot_reach (by
                rw [familyNodeClass_eq_endPosClass, familyNodeClass_eq_endPosClass, h,
                  shortestNodeStr_zero]); omega
            | cons a u => exact ⟨a, u, rfl⟩
          have hc := dawg_edge_ub_node_cases hsep hv0 hrv hsh hpr
          dsimp only at hc; rw [← ht_def] at hc; exact hc.2.2.2.1
        obtain ⟨t, ht, hteq⟩ := hs1_bwd v e ⟨hv0, hv_lt, (hsep0_iff v hv_lt).mpr hnsv,
          by rw [hcls_reach v hv_lt hrv]; exact hclv, he1, he2,
          by rw [hed, hsep0_iff z hz_lt]; exact hnsz,
          by rw [hed, hcls_reach z hz_lt hrz]; exact hclz,
          by rw [hed, hD.hdep _ hpz_lt, hD.hpar z hz_lt, hD.hdep _ hp_lt, hD.hpar v hv_lt]
             exact hdpz,
          by rw [hed, hcls_reach _ hpz_lt (hD.hpar z hz_lt ▸ hrpz), hD.hpar z hz_lt]; exact hclpz⟩
        exact ⟨t, ht, by dsimp only; rw [hteq, hec]⟩⟩
    -- Seg 2
    ⟨pair2,
      fun t ht => by
        obtain ⟨hv1, hv_lt, hsfv, hclv, ⟨q, hq1, hq2, hsfz, hclz, hqc⟩, hno, hm0, hm1, hm2⟩ :=
          hs2_fwd t ht
        have hrv := hcls_nz_reach _ hv_lt (by omega)
        have hp_lt := hpar_lt _ hv_lt
        have hrp := hpar_reach _ hv1 hv_lt hrv
        obtain ⟨hpr, hz_lt⟩ := hD.hadj_fwd _ hp_lt q hq1 hq2
        have hrz := (hiso.2.2.2.2.1 _ _ _ hrp).mp hpr |>.1
        exact ⟨hv1, hrv, (hsep0_iff _ hv_lt).mp hsfv, by rw [← hcls_reach _ hv_lt hrv]; exact hclv,
          ⟨_, by rw [← hD.hpar _ hv_lt, ← hqc]; exact hpr, (hsep0_iff _ hz_lt).mp hsfz,
            by rw [← hcls_reach _ hz_lt hrz]; exact hclz⟩,
          hno_pruned _ hv_lt _ hno,
          by rw [hm0, hD.hTlen, hD.hrep _ hv_lt, hD.hdep _ hp_lt, hD.hpar _ hv_lt],
          by rw [hm1, hD.hdep _ hp_lt, hD.hpar _ hv_lt], hm2⟩,
      hs2_sort,
      fun v b z hv0 hrv hnsv hclv hpr hnsz hclz hno => by
        have hv_lt : v < d.V := hD.hV.symm ▸ (hiso.2.1 v hrv).1
        have hp_lt := hpar_lt v hv_lt
        have hrp := hpar_reach v hv0 hv_lt hrv
        have hpr' : (s₀.mem (d.parent + v), b, z) ∈ pruned := by rw [hD.hpar v hv_lt]; exact hpr
        obtain ⟨q, hq1, hq2, hqc, hqd⟩ := hD.hadj_bwd _ hp_lt b z hpr'
        have hz_lt : z < d.V := hqd ▸ (hD.hadj_fwd _ hp_lt q hq1 hq2).2
        have hrz := (hiso.2.2.2.2.1 _ b z hrp).mp hpr' |>.1
        exact hs2_bwd v b hv0 hv_lt ((hsep0_iff v hv_lt).mpr hnsv)
          (by rw [hcls_reach v hv_lt hrv]; exact hclv)
          ⟨q, hq1, hq2, by rw [hqd, hsep0_iff z hz_lt]; exact hnsz,
            by rw [hqd, hcls_reach z hz_lt hrz]; exact hclz, hqc⟩
          (hno_mem v hv_lt b hno)⟩
    -- Seg 3
    ⟨pair3,
      fun t ht => by
        obtain ⟨hv1, hv_lt, hsfv, hclv, ⟨q, hq1, hq2, hsfz, hclz, hqc⟩, hno, hm0, hm1, hm2⟩ :=
          hs3_fwd t ht
        have hrv := hcls_nz_reach _ hv_lt (by omega)
        have hp_lt := hpar_lt _ hv_lt
        have hrp := hpar_reach _ hv1 hv_lt hrv
        obtain ⟨hpr, hz_lt⟩ := hD.hadj_fwd _ hp_lt q hq1 hq2
        have hrz := (hiso.2.2.2.2.1 _ _ _ hrp).mp hpr |>.1
        exact ⟨hv1, hrv, (hsep0_iff _ hv_lt).mp hsfv, by rw [← hcls_reach _ hv_lt hrv]; exact hclv,
          ⟨_, by rw [← hD.hpar _ hv_lt, ← hqc]; exact hpr, (hsep0_iff _ hz_lt).mp hsfz,
            by rw [← hcls_reach _ hz_lt hrz]; exact hclz⟩,
          hno_pruned _ hv_lt _ hno,
          by rw [hm0, hD.hTlen, hD.hrep _ hv_lt, hD.hdep _ hp_lt, hD.hpar _ hv_lt],
          by rw [hm1, hD.hdep _ hp_lt, hD.hpar _ hv_lt], hm2⟩,
      hs3_sort,
      fun v b z hv0 hrv hnsv hclv hpr hnsz hclz hno => by
        have hv_lt : v < d.V := hD.hV.symm ▸ (hiso.2.1 v hrv).1
        have hp_lt := hpar_lt v hv_lt
        have hrp := hpar_reach v hv0 hv_lt hrv
        have hpr' : (s₀.mem (d.parent + v), b, z) ∈ pruned := by rw [hD.hpar v hv_lt]; exact hpr
        obtain ⟨q, hq1, hq2, hqc, hqd⟩ := hD.hadj_bwd _ hp_lt b z hpr'
        have hz_lt : z < d.V := hqd ▸ (hD.hadj_fwd _ hp_lt q hq1 hq2).2
        have hrz := (hiso.2.2.2.2.1 _ b z hrp).mp hpr' |>.1
        exact hs3_bwd v b hv0 hv_lt ((hsep0_iff v hv_lt).mpr hnsv)
          (by rw [hcls_reach v hv_lt hrv]; exact hclv)
          ⟨q, hq1, hq2, by rw [hqd, hsep0_iff z hz_lt]; exact hnsz,
            by rw [hqd, hcls_reach z hz_lt hrz]; exact hclz, hqc⟩
          (hno_mem v hv_lt b hno)⟩
  exact ⟨hsafe, hval, hmc, hfr, hframe, by rw [hcnt]; exact hdec.1,
    fun w => by rw [hcnt]; exact hdec.2 w⟩

end

end Papers.arxiv_2307_01967
