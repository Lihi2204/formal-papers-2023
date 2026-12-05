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

public import Papers.arxiv_2307_01967.WordRAM.Primitives
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Computability.WordRAM.Realization.WhileAbsorb
import CslibFrontier.Tactic.Realize
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Word-RAM Kasai LCP Array Computation (`kasaiProg`)

Certified `Memory.Prog` implementation (`Realizes .exact`, zero local work) of Kasai's `O(n)`
algorithm computing both `invSA sa` and `lcpArray R sa` from `R` and `sa`, with amortized linear
memory cost `≤ 9 * n` proved via `memoryCost_iterate_le_potential`.

## Main definitions

* `Papers.arxiv_2307_01967.KasaiArgs` and its `WordEncoding` instance.
* `Papers.arxiv_2307_01967.kasaiProg`, `Papers.arxiv_2307_01967.KasaiSafe`.

## Main results

* `Papers.arxiv_2307_01967.kasaiProg_realizes`, `kasaiProg_spec`: `O(n)` exact computation of
  `invSA` and `lcpArray R sa` in `≤ 9 * n` memory operations.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

private theorem list_getD_eq_getElem {α : Type*} {l : List α} {i : ℕ} {d : α}
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

public section

/-! ## Part 2: `O(n)` Kasai LCP Array Computation (`kasaiProg`) -/

/-- Five-word descriptor for `O(n)` Kasai computation of `invBase[0..n)` (`invSA`) and
`lcpBase[0..n)` (`lcpArray R sa`) from string `rBase[0..n)` and suffix array `saBase[0..n)`. -/
structure KasaiArgs where
  /-- Input string `R` base address (length `n`). -/
  rBase : ℕ
  /-- Suffix array `sa` base address (length `n`). -/
  saBase : ℕ
  /-- Inverse suffix array `invSA` output/scratch base address (length `n`). -/
  invBase : ℕ
  /-- LCP array `lcp` output base address (length `n`). -/
  lcpBase : ℕ
  /-- String length `n`. -/
  n : ℕ

/-- Faithful five-word encoding of `KasaiArgs`. -/
word_enc_structure encKasaiArgs : KasaiArgs where
  rBase : wordWords, saBase : wordWords, invBase : wordWords, lcpBase : wordWords, n : wordWords

/-- Registered `WordEncoding` for `KasaiArgs`. -/
instance : WordEncoding KasaiArgs := ⟨5, encKasaiArgs⟩

end

private def invSAStep (x : KasaiArgs × ℕ) : Memory.Prog ℕ := do
  let p ← Memory.read (x.1.saBase + x.2)
  Memory.write (x.1.invBase + p) x.2
  pure (x.2 + 1)

private abbrev InvSAStepSafe (w : ℕ) (x : KasaiArgs × ℕ) (s : Memory.State) : Prop :=
  let p := s.mem (x.1.saBase + x.2)
  Fits w (x.1.saBase + x.2) ∧ Fits w (x.1.invBase + p) ∧ Fits w (x.2 + 1)

private theorem invSAStep_realizes :
    Realizes .exact invSAStep (appendWords encKasaiArgs wordWords) wordWords
      InvSAStepSafe (fun _ _ => 0) := by
  unfold invSAStep
  realize
  all_goals
    rcases h with ⟨_, _, _⟩
    assumption

private def invSAProg (d : KasaiArgs) : Memory.Prog ℕ :=
  iterate invSAStep d d.n 0

private def InvSAProgSafe (w : ℕ) (d : KasaiArgs) (s : Memory.State) : Prop :=
  iterationSafe invSAStep InvSAStepSafe w d d.n 0 s

private theorem invSAProg_realizes :
    Realizes .exact invSAProg encKasaiArgs wordWords InvSAProgSafe (fun _ _ => 0) := by
  unfold invSAProg
  realize [invSAStep_realizes]
  exact h

private structure KasaiMatchArgs where
  rBase : ℕ
  n : ℕ
  i : ℕ
  j : ℕ

private word_enc_structure encKasaiMatchArgs : KasaiMatchArgs where
  rBase : wordWords, n : wordWords, i : wordWords, j : wordWords

private instance : WordEncoding KasaiMatchArgs := ⟨4, encKasaiMatchArgs⟩

private structure KasaiMatchState where
  h : ℕ
  cont : ℕ

private word_enc_structure encKasaiMatchState : KasaiMatchState where
  h : wordWords, cont : wordWords

private instance : WordEncoding KasaiMatchState := ⟨2, encKasaiMatchState⟩

private def kasaiMatchStep (x : KasaiMatchArgs × KasaiMatchState) :
    Memory.Prog KasaiMatchState := do
  let d := x.1
  let h := x.2.h
  if d.i + h < d.n ∧ d.j + h < d.n then
    let c1 ← Memory.read (d.rBase + (d.i + h))
    let c2 ← Memory.read (d.rBase + (d.j + h))
    if c1 = c2 then
      pure ⟨h + 1, 1⟩
    else
      pure ⟨h, 0⟩
  else
    let _ ← Memory.read d.rBase
    pure ⟨h, 0⟩

private abbrev KasaiMatchStepSafe (w : ℕ) (x : KasaiMatchArgs × KasaiMatchState)
    (_ : Memory.State) : Prop :=
  let d := x.1
  let h := x.2.h
  Fits w 1 ∧ Fits w (d.i + h) ∧ Fits w (d.j + h) ∧
    (d.i + h < d.n ∧ d.j + h < d.n →
      Fits w (d.rBase + (d.i + h)) ∧ Fits w (d.rBase + (d.j + h)) ∧ Fits w (h + 1))

private theorem kasaiMatchStep_realizes :
    Realizes .exact kasaiMatchStep (appendWords encKasaiMatchArgs encKasaiMatchState)
      encKasaiMatchState KasaiMatchStepSafe (fun _ _ => 0) := by
  unfold kasaiMatchStep
  realize
  all_goals
    rcases h with ⟨_, _, _, hcond⟩
    first
    | assumption
    | (obtain ⟨_, _, _⟩ := hcond ⟨by assumption, by assumption⟩; assumption)

private theorem one_le_memoryCost_kasaiMatchStep (x : KasaiMatchArgs × KasaiMatchState)
    (s : Memory.State) : 1 ≤ memoryCost (kasaiMatchStep x) s := by
  unfold kasaiMatchStep; dsimp only
  split_ifs
  · rw [memoryCost_bind', memoryCost_read]; omega
  · rw [memoryCost_bind', memoryCost_read]; omega

private def kasaiMatchLoopProg (x : KasaiMatchArgs × ℕ) : Memory.Prog KasaiMatchState :=
  boundedWhile (fun _ (st : KasaiMatchState) => 0 < st.cont) kasaiMatchStep
    x.1 (x.1.n + 1) ⟨x.2, 1⟩

private def KasaiMatchLoopSafe (w : ℕ) (x : KasaiMatchArgs × ℕ) (s : Memory.State) : Prop :=
  Fits w 1 ∧
    ((Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (kasaiMatchLoopProg x)) →
      whileSafe (fun _ (st : KasaiMatchState) => 0 < st.cont) kasaiMatchStep
        KasaiMatchStepSafe w x.1 (x.1.n + 1) ⟨x.2, 1⟩ s)

private theorem kasaiMatchLoopProg_realizes :
    Realizes .exact kasaiMatchLoopProg (appendWords encKasaiMatchArgs wordWords)
      encKasaiMatchState KasaiMatchLoopSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact kasaiMatchLoopProg (appendWords encKasaiMatchArgs wordWords)
      encKasaiMatchState KasaiMatchLoopSafe
      (fun x s => whileWork (fun _ (st : KasaiMatchState) => 0 < st.cont) kasaiMatchStep
        (fun _ _ => 0) x.1 (x.1.n + 1) ⟨x.2, 1⟩ s) := by
    unfold kasaiMatchLoopProg
    realize [kasaiMatchStep_realizes]
    all_goals
      rcases h with ⟨_, hws⟩
      first
      | assumption
      | intro hv
        refine whileSafe_imp (safe := KasaiMatchStepSafe) _ _
          (fun _ => Iff.rfl) (fun _ => rfl) (fun _ _ _ hs => ?_) (hws hv)
        exact hs
  refine hraw.mono_mul 1 fun x s => ?_
  have hw := whileWork_zero_le (fun _ (st : KasaiMatchState) => 0 < st.cont) kasaiMatchStep
    one_le_memoryCost_kasaiMatchStep x.1 (x.1.n + 1) ⟨x.2, 1⟩ s
  unfold kasaiMatchLoopProg
  omega

private structure KasaiOuterState where
  i : ℕ
  h : ℕ

private word_enc_structure encKasaiOuterState : KasaiOuterState where
  i : wordWords, h : wordWords

private instance : WordEncoding KasaiOuterState := ⟨2, encKasaiOuterState⟩

private def kasaiOuterStep (x : KasaiArgs × KasaiOuterState) : Memory.Prog KasaiOuterState := do
  let d := x.1
  let st := x.2
  let r ← Memory.read (d.invBase + st.i)
  if r = 0 then
    Memory.write d.lcpBase 0
    pure ⟨st.i + 1, 0⟩
  else
    let j ← Memory.read (d.saBase + (r - 1))
    let m ← kasaiMatchLoopProg (⟨d.rBase, d.n, st.i, j⟩, st.h)
    Memory.write (d.lcpBase + r) m.h
    if 0 < m.h then
      pure ⟨st.i + 1, m.h - 1⟩
    else
      pure ⟨st.i + 1, 0⟩

private abbrev KasaiOuterStepSafe (w : ℕ) (x : KasaiArgs × KasaiOuterState)
    (s : Memory.State) : Prop :=
  let d := x.1
  let st := x.2
  let r := s.mem (d.invBase + st.i)
  let j := s.mem (d.saBase + (r - 1))
  let s_m := (Memory.spec 0).clientState s (kasaiMatchLoopProg (⟨d.rBase, d.n, st.i, j⟩, st.h))
  Fits w (d.invBase + st.i) ∧ Fits w (st.i + 1) ∧
    (r ≠ 0 →
      Fits w 1 ∧ Fits w (d.saBase + (r - 1)) ∧
        KasaiMatchLoopSafe w (⟨d.rBase, d.n, st.i, j⟩, st.h) s ∧
        Fits w (d.lcpBase + r) ∧ s_m = s)

private theorem kasaiOuterStep_realizes :
    Realizes .exact kasaiOuterStep (appendWords encKasaiArgs encKasaiOuterState)
      encKasaiOuterState KasaiOuterStepSafe (fun _ _ => 0) := by
  unfold kasaiOuterStep
  realize [kasaiMatchLoopProg_realizes]
  all_goals
    rcases h with ⟨_, _, hne⟩
    first
    | assumption
    | (obtain ⟨_, _, _, _, _⟩ := hne (by assumption); first | assumption | omega)

private def kasaiOuterProg (d : KasaiArgs) : Memory.Prog KasaiOuterState :=
  iterate kasaiOuterStep d d.n ⟨0, 0⟩

private def KasaiOuterProgSafe (w : ℕ) (d : KasaiArgs) (s : Memory.State) : Prop :=
  iterationSafe kasaiOuterStep KasaiOuterStepSafe w d d.n ⟨0, 0⟩ s

private theorem kasaiOuterProg_realizes :
    Realizes .exact kasaiOuterProg encKasaiArgs encKasaiOuterState
      KasaiOuterProgSafe (fun _ _ => 0) := by
  unfold kasaiOuterProg
  realize [kasaiOuterStep_realizes]
  exact h

public section

/-- `O(n)` Kasai LCP array computation: builds `invSA` in `d.invBase[0..d.n)` and `lcpArray R sa`
in `d.lcpBase[0..d.n)`. -/
def kasaiProg (d : KasaiArgs) : Memory.Prog ℕ := do
  let _ ← invSAProg d
  let st ← kasaiOuterProg d
  pure st.i

/-- Word-width safety predicate for `kasaiProg`. -/
def KasaiSafe (w : ℕ) (d : KasaiArgs) (s₀ : Memory.State) : Prop :=
  InvSAProgSafe w d s₀ ∧
    KasaiOuterProgSafe w d ((Memory.spec 0).clientState s₀ (invSAProg d))

/-- `realize` certificate for `kasaiProg`. -/
theorem kasaiProg_realizes :
    Realizes .exact kasaiProg encKasaiArgs wordWords KasaiSafe (fun _ _ => 0) := by
  unfold kasaiProg
  realize [invSAProg_realizes, kasaiOuterProg_realizes]
  all_goals
    rcases h with ⟨_, _⟩
    assumption

/-- Specification of `kasaiProg`: given `R` at `d.rBase[0..n)` and `sa` at `d.saBase[0..n)` with
`IsSuffixArray R sa`, writes `invSA` to `d.invBase[0..n)` and `lcpArray R sa` to `d.lcpBase[0..n)`
in `≤ 9 * d.n` memory operations (amortized via `memoryCost_iterate_le_potential`), modifying only
`d.invBase[0..n) ∪ d.lcpBase[0..n)`. -/
theorem kasaiProg_spec {w : ℕ} (d : KasaiArgs) {R sa : List ℕ} {s₀ : Memory.State}
    (hR_len : R.length = d.n) (hsa : IsSuffixArray R sa)
    (hR_mem : Block.HoldsList d.rBase R s₀.mem)
    (hsa_mem : Block.HoldsList d.saBase sa s₀.mem)
    (hdisj_ri : d.rBase + d.n ≤ d.invBase ∨ d.invBase + d.n ≤ d.rBase)
    (hdisj_rl : d.rBase + d.n ≤ d.lcpBase ∨ d.lcpBase + d.n ≤ d.rBase)
    (hdisj_si : d.saBase + d.n ≤ d.invBase ∨ d.invBase + d.n ≤ d.saBase)
    (hdisj_sl : d.saBase + d.n ≤ d.lcpBase ∨ d.lcpBase + d.n ≤ d.saBase)
    (hdisj_il : d.invBase + d.n ≤ d.lcpBase ∨ d.lcpBase + d.n ≤ d.invBase)
    (hfr_r : d.rBase + d.n ≤ s₀.frontier)
    (hfr_sa : d.saBase + d.n ≤ s₀.frontier)
    (hfr_inv : d.invBase + d.n ≤ s₀.frontier)
    (hfr_lcp : d.lcpBase + d.n ≤ s₀.frontier)
    (hfit1 : Fits w 1)
    (hfit_r : Fits w (d.rBase + d.n))
    (hfit_sa : Fits w (d.saBase + d.n))
    (hfit_inv : Fits w (d.invBase + d.n))
    (hfit_lcp : Fits w (d.lcpBase + d.n)) :
    let s' := (Memory.spec 0).clientState s₀ (kasaiProg d)
    KasaiSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (kasaiProg d)) ∧
      memoryCost (kasaiProg d) s₀ ≤ 9 * d.n ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.invBase ≤ a ∧ a < d.invBase + d.n) →
        ¬(d.lcpBase ≤ a ∧ a < d.lcpBase + d.n) → s'.mem a = s₀.mem a) ∧
      (∀ r < d.n, s'.mem (d.invBase + sa.getD r 0) = r) ∧
      Block.HoldsList d.lcpBase (lcpArray R sa) s'.mem := by
  have hsa_len : sa.length = d.n := by rw [hsa.length_eq, hR_len]
  have hsa_perm : sa.Perm (List.range d.n) := by rw [← hR_len]; exact (isSuffixArray_iff.mp hsa).1
  have hsa_pw : sa.Pairwise (fun i j => R.drop i < R.drop j) := (isSuffixArray_iff.mp hsa).2
  have hsa_nd : sa.Nodup := hsa_perm.nodup_iff.mpr List.nodup_range
  have hsa_lt : ∀ r (hr : r < d.n), sa[r]'(by omega) < d.n := fun r hr =>
    List.mem_range.mp (hsa_perm.mem_iff.mp (List.getElem_mem (by omega)))
  have hsa_inj : ∀ r₁ (hr₁ : r₁ < d.n) r₂ (hr₂ : r₂ < d.n),
      sa[r₁]'(by omega) = sa[r₂]'(by omega) → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hsa_nd)
      (a₁ := ⟨r₁, by omega⟩) (a₂ := ⟨r₂, by omega⟩) heq)
  have hsa_surj : ∀ i < d.n, ∃ r, ∃ hr : r < d.n, sa[r]'(by omega) = i := by
    intro i hi
    obtain ⟨r, hr, heq⟩ := List.getElem_of_mem (hsa_perm.mem_iff.mpr (List.mem_range.mpr hi))
    exact ⟨r, by omega, heq⟩
  -- Stage 1: build invSA
  obtain ⟨hsf1, hv1, hmc1, hfr1, hmod1, _, _, _, hinv1⟩ :=
    iterate_spec invSAStep InvSAStepSafe w d 2 d.n
      (fun m idx s => idx = m ∧ s.frontier = s₀.frontier ∧
        (∀ r (hr : r < d.n), s.mem (d.saBase + r) = sa[r]'(by omega)) ∧
        (∀ r (hr : r < d.n), r < m → s.mem (d.invBase + sa[r]'(by omega)) = r))
      (fun a => d.invBase ≤ a ∧ a < d.invBase + d.n)
      (fun m hm idx s ⟨hidx, hsfr, hsa_s, hprev⟩ => by
        subst idx
        have hsm : s.mem (d.saBase + m) = sa[m]'(by omega) := hsa_s m hm
        have hsm_lt : sa[m]'(by omega) < d.n := hsa_lt m hm
        have hst : (Memory.spec 0).clientState s (invSAStep (d, m)) =
            ⟨Function.update s.mem (d.invBase + sa[m]'(by omega)) m, s.frontier⟩ := by
          unfold invSAStep; dsimp only
          rw [clientState_bind_read, hsm, clientState_bind_write, clientState_pure]
        have hres : (Memory.spec 0).clientResult s (invSAStep (d, m)) = m + 1 := by
          unfold invSAStep; dsimp only
          rw [clientResult_bind_read, hsm, clientResult_bind_write, clientResult_pure]
        refine ⟨⟨hfit_sa.of_le (by dsimp only; omega),
            hfit_inv.of_le (by dsimp only; rw [hsm]; omega),
            hfit_sa.of_le (by dsimp only; omega)⟩,
          validHistory_read_bind (by dsimp only; omega)
            (validHistory_write_bind (by dsimp only; rw [hsm]; omega)
              (hfit_sa.of_le (by omega)) (validHistory_pure w _ _)),
          memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => le_rfl,
          by rw [hst],
          fun x hx => by rw [hst]; exact Function.update_of_ne (by omega) _ _,
          ⟨hres, by rw [hst]; exact hsfr,
            fun r hr => by
              rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hsa_s r hr,
            fun r hr hrm => by
              rw [hst]; dsimp only
              rcases Nat.lt_succ_iff_lt_or_eq.mp hrm with hlt | rfl
              · have hne : sa[r]'(by omega) ≠ sa[m]'(by omega) := fun heq =>
                  absurd (hsa_inj r hr m hm heq) (by omega)
                rw [Function.update_of_ne (by omega)]; exact hprev r hr hlt
              · rw [Function.update_self]⟩⟩)
      0 s₀ ⟨rfl, rfl, fun r hr => hsa_mem.get r (by omega),
        fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  set s₁ := (Memory.spec 0).clientState s₀ (iterate invSAStep d d.n 0) with hs₁_def
  -- Helper: inner Kasai matching loop
  have hmatch : ∀ (i j : ℕ), i < d.n → j < d.n →
      let L := List.lcpLen (R.drop i) (R.drop j)
      ∀ (fuel h : ℕ) (s : Memory.State),
        h ≤ L → L - h < fuel → s.frontier = s₀.frontier →
        Block.HoldsList d.rBase R s.mem →
        let bw := boundedWhile (fun _ (st : KasaiMatchState) => 0 < st.cont) kasaiMatchStep
          ⟨d.rBase, d.n, i, j⟩ fuel ⟨h, 1⟩
        whileSafe (fun _ (st : KasaiMatchState) => 0 < st.cont) kasaiMatchStep
          KasaiMatchStepSafe w ⟨d.rBase, d.n, i, j⟩ fuel ⟨h, 1⟩ s ∧
          (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s bw) ∧
          memoryCost bw s ≤ 2 * (L - h) + 2 ∧
          (Memory.spec 0).clientState s bw = s ∧
          ((Memory.spec 0).clientResult s bw).h = L := by
    intro i j hi hj L fuel
    induction fuel with
    | zero => intro _ _ _ hlt; omega
    | succ fuel ih =>
      intro h s hh hlt hsfr hRs
      have hL_le_i : L ≤ d.n - i := by
        have := (List.le_lcpLen_iff.mp (le_refl L)).1
        rw [List.length_drop, hR_len] at this; exact this
      have hL_le_j : L ≤ d.n - j := by
        have := (List.le_lcpLen_iff.mp (le_refl L)).2.1
        rw [List.length_drop, hR_len] at this; exact this
      have hsf_step : KasaiMatchStepSafe w (⟨d.rBase, d.n, i, j⟩, ⟨h, 1⟩) s :=
        ⟨hfit1, hfit_r.of_le (by dsimp only; omega), hfit_r.of_le (by dsimp only; omega),
          fun ⟨h1, h2⟩ => ⟨hfit_r.of_le (by dsimp only; omega),
            hfit_r.of_le (by dsimp only; omega), hfit_r.of_le (by dsimp only at h1 ⊢; omega)⟩⟩
      have hbw_stop : ∀ f, boundedWhile (fun _ (st : KasaiMatchState) => 0 < st.cont)
          kasaiMatchStep ⟨d.rBase, d.n, i, j⟩ f ⟨h, 0⟩ = pure ⟨h, 0⟩ := fun f => by
        cases f <;> simp [boundedWhile]
      have hws_stop : ∀ f, whileSafe (fun _ (st : KasaiMatchState) => 0 < st.cont)
          kasaiMatchStep KasaiMatchStepSafe w ⟨d.rBase, d.n, i, j⟩ f ⟨h, 0⟩ s := fun f => by
        cases f <;> simp [whileSafe]
      by_cases hbd : i + h < d.n ∧ j + h < d.n
      · have hci : s.mem (d.rBase + (i + h)) = R[i + h]'(by omega) := hRs.get (i + h) (by omega)
        have hcj : s.mem (d.rBase + (j + h)) = R[j + h]'(by omega) := hRs.get (j + h) (by omega)
        by_cases hceq : R[i + h]'(by omega) = R[j + h]'(by omega)
        · have hh_lt_L : h < L := by
            have hle_h1 : h + 1 ≤ L := by
              rw [List.le_lcpLen_iff]
              have hh_prop := List.le_lcpLen_iff.mp hh
              refine ⟨by rw [List.length_drop, hR_len]; omega,
                by rw [List.length_drop, hR_len]; omega, ?_⟩
              rw [List.take_succ_eq_append_getElem (by rw [List.length_drop, hR_len]; omega),
                List.take_succ_eq_append_getElem (by rw [List.length_drop, hR_len]; omega),
                hh_prop.2.2]
              simp [List.getElem_drop, hceq]
            omega
          have hst_s : (Memory.spec 0).clientState s
              (kasaiMatchStep (⟨d.rBase, d.n, i, j⟩, ⟨h, 1⟩)) = s := by
            unfold kasaiMatchStep; dsimp only; rw [ite_eq_left hbd, clientState_bind_read, hci,
              clientState_bind_read, hcj, ite_eq_left hceq, clientState_pure]
          have hres_s : (Memory.spec 0).clientResult s
              (kasaiMatchStep (⟨d.rBase, d.n, i, j⟩, ⟨h, 1⟩)) = ⟨h + 1, 1⟩ := by
            unfold kasaiMatchStep; dsimp only; rw [ite_eq_left hbd, clientResult_bind_read, hci,
              clientResult_bind_read, hcj, ite_eq_left hceq, clientResult_pure]
          have hv_s : (Memory.spec w).ValidHistory s
              ((Memory.spec w).clientHistory s
                (kasaiMatchStep (⟨d.rBase, d.n, i, j⟩, ⟨h, 1⟩))) := by
            unfold kasaiMatchStep; dsimp only; rw [ite_eq_left hbd]
            exact validHistory_read_bind (by omega)
              (validHistory_read_bind (by omega)
                (validHistory_ite (fun _ => validHistory_pure w _ _)
                  (fun _ => validHistory_pure w _ _)))
          have hmc_s : memoryCost (kasaiMatchStep (⟨d.rBase, d.n, i, j⟩, ⟨h, 1⟩)) s ≤ 2 := by
            unfold kasaiMatchStep; dsimp only; rw [ite_eq_left hbd]
            exact memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
              memoryCost_ite_le le_rfl le_rfl
          obtain ⟨hws_i, hv_i, hmc_i, hst_i, hres_i⟩ := ih (h + 1) s (by omega) (by omega) hsfr hRs
          dsimp only
          rw [boundedWhile, ite_eq_left (by decide : 0 < 1), whileSafe,
            ite_eq_left (by decide : 0 < 1),
            hst_s, hres_s]
          refine ⟨⟨hsf_step, hws_i⟩, ?_, ?_, ?_, ?_⟩
          · refine validHistory_bind_step hv_s ?_
            rw [hst_s, hres_s]; exact hv_i
          · rw [memoryCost_bind', hst_s, hres_s]; omega
          · rw [clientState_bind, hst_s, hres_s]; exact hst_i
          · rw [clientResult_bind, hst_s, hres_s]; exact hres_i
        · have hh_eq_L : h = L := by
            by_contra hne
            have hltL : h < L := by omega
            have hle_h1 : h + 1 ≤ L := by omega
            have htake := (List.le_lcpLen_iff.mp hle_h1).2.2
            have hget := congrArg (fun l => l[h]?) htake
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
              List.getElem?_drop, List.getElem?_drop,
              List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hget
            exact hceq (Option.some.inj hget)
          have hst_s : (Memory.spec 0).clientState s
              (kasaiMatchStep (⟨d.rBase, d.n, i, j⟩, ⟨h, 1⟩)) = s := by
            unfold kasaiMatchStep; dsimp only; rw [ite_eq_left hbd, clientState_bind_read, hci,
              clientState_bind_read, hcj, ite_eq_right hceq, clientState_pure]
          have hres_s : (Memory.spec 0).clientResult s
              (kasaiMatchStep (⟨d.rBase, d.n, i, j⟩, ⟨h, 1⟩)) = ⟨h, 0⟩ := by
            unfold kasaiMatchStep; dsimp only; rw [ite_eq_left hbd, clientResult_bind_read, hci,
              clientResult_bind_read, hcj, ite_eq_right hceq, clientResult_pure]
          have hv_s : (Memory.spec w).ValidHistory s
              ((Memory.spec w).clientHistory s
                (kasaiMatchStep (⟨d.rBase, d.n, i, j⟩, ⟨h, 1⟩))) := by
            unfold kasaiMatchStep; dsimp only; rw [ite_eq_left hbd]
            exact validHistory_read_bind (by omega)
              (validHistory_read_bind (by omega)
                (validHistory_ite (fun _ => validHistory_pure w _ _)
                  (fun _ => validHistory_pure w _ _)))
          have hmc_s : memoryCost (kasaiMatchStep (⟨d.rBase, d.n, i, j⟩, ⟨h, 1⟩)) s ≤ 2 := by
            unfold kasaiMatchStep; dsimp only; rw [ite_eq_left hbd]
            exact memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
              memoryCost_ite_le le_rfl le_rfl
          dsimp only
          rw [boundedWhile, ite_eq_left (by decide : 0 < 1), whileSafe,
            ite_eq_left (by decide : 0 < 1),
            hst_s, hres_s]
          refine ⟨⟨hsf_step, hws_stop fuel⟩, ?_, ?_, ?_, ?_⟩
          · refine validHistory_bind_step hv_s ?_
            rw [hst_s, hres_s, hbw_stop]; exact validHistory_pure w _ _
          · rw [memoryCost_bind', hst_s, hres_s, hbw_stop, memoryCost_pure]; omega
          · rw [clientState_bind, hst_s, hres_s, hbw_stop, clientState_pure]
          · rw [clientResult_bind, hst_s, hres_s, hbw_stop, clientResult_pure]; exact hh_eq_L
      · have hh_eq_L : h = L := by omega
        have hst_s : (Memory.spec 0).clientState s
            (kasaiMatchStep (⟨d.rBase, d.n, i, j⟩, ⟨h, 1⟩)) = s := by
          unfold kasaiMatchStep; dsimp only; rw [ite_eq_right hbd, clientState_bind_read,
            clientState_pure]
        have hres_s : (Memory.spec 0).clientResult s
            (kasaiMatchStep (⟨d.rBase, d.n, i, j⟩, ⟨h, 1⟩)) = ⟨h, 0⟩ := by
          unfold kasaiMatchStep; dsimp only; rw [ite_eq_right hbd, clientResult_bind_read,
            clientResult_pure]
        have hv_s : (Memory.spec w).ValidHistory s
            ((Memory.spec w).clientHistory s
              (kasaiMatchStep (⟨d.rBase, d.n, i, j⟩, ⟨h, 1⟩))) := by
          unfold kasaiMatchStep; dsimp only; rw [ite_eq_right hbd]
          exact validHistory_read_bind (by omega) (validHistory_pure w _ _)
        have hmc_s : memoryCost (kasaiMatchStep (⟨d.rBase, d.n, i, j⟩, ⟨h, 1⟩)) s ≤ 2 := by
          unfold kasaiMatchStep; dsimp only; rw [ite_eq_right hbd]
          have := memoryCost_read_bind_le (a := d.rBase) (q :=
            fun _ => pure (⟨h, 0⟩ : KasaiMatchState))
            (s := s) (k := 0) (fun _ _ => le_rfl)
          omega
        dsimp only
        rw [boundedWhile, ite_eq_left (by decide : 0 < 1), whileSafe,
          ite_eq_left (by decide : 0 < 1),
          hst_s, hres_s]
        refine ⟨⟨hsf_step, hws_stop fuel⟩, ?_, ?_, ?_, ?_⟩
        · refine validHistory_bind_step hv_s ?_
          rw [hst_s, hres_s, hbw_stop]; exact validHistory_pure w _ _
        · rw [memoryCost_bind', hst_s, hres_s, hbw_stop, memoryCost_pure]; omega
        · rw [clientState_bind, hst_s, hres_s, hbw_stop, clientState_pure]
        · rw [clientResult_bind, hst_s, hres_s, hbw_stop, clientResult_pure]; exact hh_eq_L
  -- Stage 2: outer Kasai loop with amortized potential Φ(i, h) = 2 * (d.n - (i + h))
  let Inv : ℕ → KasaiOuterState → Memory.State → Prop := fun rem st s =>
    st.i + rem = d.n ∧
    s.frontier = s₀.frontier ∧
    st.i + st.h ≤ d.n ∧
    (∀ a, ¬(d.lcpBase ≤ a ∧ a < d.lcpBase + d.n) → s.mem a = s₁.mem a) ∧
    (st.i < d.n → ∀ r (hr : r < d.n), sa[r]'(by omega) = st.i →
      (r = 0 → st.h = 0) ∧
      (0 < r → st.h ≤ List.lcpLen (R.drop st.i) (R.drop (sa[r - 1]'(by omega))))) ∧
    (∀ i < st.i, ∀ r (hr : r < d.n), sa[r]'(by omega) = i →
      s.mem (d.lcpBase + r) = (lcpArray R sa)[r]'(by rw [length_lcpArray, hsa_len]; omega))
  let Φ : KasaiOuterState → Memory.State → ℕ := fun st _ => 2 * (d.n - (st.i + st.h))
  have hstep_all : ∀ rem st s, Inv (rem + 1) st s →
      KasaiOuterStepSafe w (d, st) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (kasaiOuterStep (d, st))) ∧
      Inv rem ((Memory.spec 0).clientResult s (kasaiOuterStep (d, st)))
        ((Memory.spec 0).clientState s (kasaiOuterStep (d, st))) ∧
      memoryCost (kasaiOuterStep (d, st)) s +
        Φ ((Memory.spec 0).clientResult s (kasaiOuterStep (d, st)))
          ((Memory.spec 0).clientState s (kasaiOuterStep (d, st))) ≤
        5 + Φ st s := by
    intro rem st s ⟨hsum, hsfr, hih, hframe, hkasai, hdone⟩
    have hi_lt : st.i < d.n := by omega
    obtain ⟨r, hr_lt, hsa_r⟩ := hsa_surj st.i hi_lt
    have hinv_m : s.mem (d.invBase + st.i) = r := by
      rw [hframe _ (by omega), ← hsa_r]; exact hinv1 r hr_lt hr_lt
    have hRs : Block.HoldsList d.rBase R s.mem :=
      hR_mem.frame fun a ha1 ha2 =>
        (hframe a (by rw [hR_len] at ha2; omega)).trans (hmod1 a (by rw [hR_len] at ha2; omega))
    obtain ⟨hr0_h, hrp_h⟩ := hkasai hi_lt r hr_lt hsa_r
    by_cases hr0 : r = 0
    · have hh0 : st.h = 0 := hr0_h hr0
      have hst : (Memory.spec 0).clientState s (kasaiOuterStep (d, st)) =
          ⟨Function.update s.mem d.lcpBase 0, s.frontier⟩ := by
        unfold kasaiOuterStep; dsimp only
        rw [clientState_bind_read, hinv_m, ite_eq_left hr0, clientState_bind_write,
          clientState_pure]
      have hres : (Memory.spec 0).clientResult s (kasaiOuterStep (d, st)) = ⟨st.i + 1, 0⟩ := by
        unfold kasaiOuterStep; dsimp only
        rw [clientResult_bind_read, hinv_m, ite_eq_left hr0, clientResult_bind_write,
          clientResult_pure]
      have hmc : memoryCost (kasaiOuterStep (d, st)) s ≤ 2 := by
        unfold kasaiOuterStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hinv_m,
          ite_eq_left hr0, memoryCost_bind', memoryCost_write, memoryCost_pure]
      refine ⟨⟨hfit_inv.of_le (by dsimp only; omega), hfit_r.of_le (by dsimp only; omega),
          fun hne => absurd (hinv_m.trans hr0) hne⟩,
        by unfold kasaiOuterStep; dsimp only
           exact validHistory_read_bind (by omega) (by
             rw [hinv_m, ite_eq_left hr0]
             exact validHistory_write_bind (by omega) (fits_zero w) (validHistory_pure w _ _)),
        ⟨by rw [hres]; dsimp only; omega, by rw [hst]; exact hsfr,
          by rw [hres]; dsimp only; omega,
          fun a ha => by
            rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hframe a ha,
          fun _ _ _ _ => ⟨fun _ => by rw [hres], fun _ => by rw [hres]; exact Nat.zero_le _⟩,
          fun i hi r' hr' hsa_r' => by
            rw [hres] at hi; dsimp only at hi
            rw [hst]; dsimp only
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · have hr'ne : r' ≠ 0 := fun h0 => by
                have h1 : sa[r']'(by omega) = sa[r]'(by omega) := by
                  simp only [h0, hr0]
                have := hsa_r'.symm.trans (h1.trans hsa_r); omega
              rw [Function.update_of_ne (by omega)]; exact hdone i hlt r' hr' hsa_r'
            · have hr'0 : r' = 0 := (hsa_inj r' hr' r hr_lt (hsa_r'.trans hsa_r.symm)).trans hr0
              subst hr'0
              rw [Nat.add_zero, Function.update_self, getElem_lcpArray_zero]⟩,
        by rw [hres]; dsimp only [Φ]; omega⟩
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have hj_mem : s.mem (d.saBase + (r - 1)) = sa[r - 1]'(by omega) := by
        rw [hframe _ (by omega), hmod1 _ (by omega)]; exact hsa_mem.get (r - 1) (by omega)
      set j := sa[r - 1]'(by omega)
      have hj_lt : j < d.n := hsa_lt (r - 1) (by omega)
      have hh_le_L : st.h ≤ List.lcpLen (R.drop st.i) (R.drop j) := hrp_h hr_pos
      set L := List.lcpLen (R.drop st.i) (R.drop j)
      have hL_le_i : L ≤ d.n - st.i := by
        have := (List.le_lcpLen_iff.mp (le_refl L)).1
        rw [List.length_drop, hR_len] at this; exact this
      have hL_le_j : L ≤ d.n - j := by
        have := (List.le_lcpLen_iff.mp (le_refl L)).2.1
        rw [List.length_drop, hR_len] at this; exact this
      obtain ⟨hws_m, hv_m, hmc_m, hst_m, hres_m⟩ :=
        hmatch st.i j hi_lt hj_lt (d.n + 1) st.h s hh_le_L (by omega) hsfr hRs
      have hst : (Memory.spec 0).clientState s (kasaiOuterStep (d, st)) =
          ⟨Function.update s.mem (d.lcpBase + r) L, s.frontier⟩ := by
        unfold kasaiOuterStep kasaiMatchLoopProg; dsimp only
        rw [clientState_bind_read, hinv_m, ite_eq_right hr0, clientState_bind_read, hj_mem,
          clientState_bind, hst_m, hres_m, clientState_bind_write]
        split_ifs <;> rfl
      have hres : (Memory.spec 0).clientResult s (kasaiOuterStep (d, st)) =
          ⟨st.i + 1, if 0 < L then L - 1 else 0⟩ := by
        unfold kasaiOuterStep kasaiMatchLoopProg; dsimp only
        rw [clientResult_bind_read, hinv_m, ite_eq_right hr0, clientResult_bind_read, hj_mem,
          clientResult_bind, hst_m, hres_m, clientResult_bind_write]
        split_ifs <;> rfl
      have hmc : memoryCost (kasaiOuterStep (d, st)) s ≤ 5 + 2 * (L - st.h) := by
        unfold kasaiOuterStep kasaiMatchLoopProg; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hinv_m,
          ite_eq_right hr0, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          hj_mem, memoryCost_bind', hst_m, hres_m, memoryCost_bind', memoryCost_write,
          memoryCost_ite]
        split_ifs <;> simp only [memoryCost_pure] <;> omega
      have hkasai_next : st.i + 1 < d.n → ∀ r' (hr' : r' < d.n), sa[r']'(by omega) = st.i + 1 →
          (r' = 0 → (if 0 < L then L - 1 else 0) = 0) ∧
          (0 < r' → (if 0 < L then L - 1 else 0) ≤
            List.lcpLen (R.drop (st.i + 1)) (R.drop (sa[r' - 1]'(by omega)))) := by
        intro hi1 r' hr' hsa_r'
        by_cases hL2 : 2 ≤ L
        · have hj1_lt : j + 1 < d.n := by omega
          have hR_lt_jm : R.drop j < R.drop st.i := by
            have hpw := List.pairwise_iff_getElem.mp hsa_pw
            have h := hpw (r - 1) r (by omega) (by omega) (by omega)
            simpa [hsa_r, j] using h
          have hR_eq0 : R[j]'(by omega) = R[st.i]'(by omega) := by
            have h1 := (List.le_lcpLen_iff.mp (show 1 ≤ L by omega)).2.2
            have hget := congrArg (fun l => l[0]?) h1
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
              List.getElem?_drop, List.getElem?_drop, Nat.add_zero, Nat.add_zero,
              List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hget
            exact (Option.some.inj hget).symm
          have hR_lt_next : R.drop (j + 1) < R.drop (st.i + 1) := by
            rw [List.drop_eq_getElem_cons (i := j) (by omega),
              List.drop_eq_getElem_cons (i := st.i) (by omega), hR_eq0] at hR_lt_jm
            have hcons : ∀ {a : ℕ} {u v : List ℕ}, a :: u < a :: v → u < v := fun h => by
              cases h with
              | rel hlt => exact absurd hlt (lt_irrefl _)
              | cons htl => exact htl
            exact hcons hR_lt_jm
          obtain ⟨r_j1, hr_j1, hsa_j1⟩ := hsa_surj (j + 1) hj1_lt
          have hr_j1_lt : r_j1 < r' := by
            rcases lt_trichotomy r_j1 r' with hlt | heq | hgt
            · exact hlt
            · exfalso
              have : j + 1 = st.i + 1 := hsa_j1.symm.trans (heq ▸ hsa_r')
              rw [this] at hR_lt_next; exact lt_irrefl _ hR_lt_next
            · exfalso
              have hpw := List.pairwise_iff_getElem.mp hsa_pw
              have h := hpw r' r_j1 (by omega) (by omega) hgt
              rw [hsa_r', hsa_j1] at h
              exact lt_asymm hR_lt_next h
          refine ⟨fun hr'0 => by omega, fun hr'_pos => ?_⟩
          have hlcp_next : List.lcpLen (R.drop (j + 1)) (R.drop (st.i + 1)) = L - 1 := by
            have h1 : L = List.lcpLen (R.drop j) (R.drop st.i) := List.lcpLen_comm _ _
            rw [List.drop_eq_getElem_cons (i := j) (by omega),
              List.drop_eq_getElem_cons (i := st.i) (by omega),
              List.lcpLen_cons_cons, ite_eq_left hR_eq0] at h1
            omega
          have hge_all := (le_lcpLen_sa_iff hsa hr_j1_lt (by omega)).mp
            (show L - 1 ≤ List.lcpLen (R.drop (sa[r_j1]'(by omega)))
                (R.drop (sa[r']'(by omega))) by rw [hsa_j1, hsa_r', hlcp_next])
          have hk := hge_all r' hr_j1_lt le_rfl
          rw [getElem_lcpArray_of_pos R sa _ hr'_pos, hsa_r'] at hk
          rw [ite_eq_left (by omega), List.lcpLen_comm]
          exact hk
        · have hzero : (if 0 < L then L - 1 else 0) = 0 := by split_ifs <;> omega
          rw [hzero]
          exact ⟨fun _ => rfl, fun _ => Nat.zero_le _⟩
      refine ⟨⟨hfit_inv.of_le (by dsimp only; omega), hfit_r.of_le (by dsimp only; omega),
          fun _ => ⟨hfit1, hfit_sa.of_le (by dsimp only; rw [hinv_m]; omega),
            ⟨hfit1, fun _ => by dsimp only; rw [hinv_m, hj_mem]; exact hws_m⟩,
            hfit_lcp.of_le (by dsimp only; rw [hinv_m]; omega),
            by dsimp only; rw [hinv_m, hj_mem]; exact hst_m⟩⟩,
        by unfold kasaiOuterStep kasaiMatchLoopProg; dsimp only
           refine validHistory_read_bind (by omega) ?_
           rw [hinv_m, ite_eq_right hr0]
           refine validHistory_read_bind (by omega) ?_
           rw [hj_mem]
           refine validHistory_bind_step hv_m ?_
           rw [hst_m, hres_m]
           refine validHistory_write_bind (by omega) (hfit_r.of_le (by omega)) ?_
           exact validHistory_ite (fun _ => validHistory_pure w _ _)
             (fun _ => validHistory_pure w _ _),
        ⟨by rw [hres]; dsimp only; omega, by rw [hst]; exact hsfr,
          by rw [hres]; dsimp only; split_ifs <;> omega,
          fun a ha => by
            rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hframe a ha,
          fun hi1 r' hr' hsa_r' => by
            rw [hres] at hi1 hsa_r' ⊢; dsimp only at hi1 hsa_r' ⊢
            exact hkasai_next hi1 r' hr' hsa_r',
          fun i hi r' hr' hsa_r' => by
            rw [hres] at hi; dsimp only at hi
            rw [hst]; dsimp only
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · have hr'ne : r' ≠ r := fun heq => by
                have h1 : sa[r']'(by omega) = sa[r]'(by omega) := by subst heq; rfl
                have := hsa_r'.symm.trans (h1.trans hsa_r); omega
              rw [Function.update_of_ne (by omega)]; exact hdone i hlt r' hr' hsa_r'
            · have hr'eq : r' = r := hsa_inj r' hr' r hr_lt (hsa_r'.trans hsa_r.symm)
              subst hr'eq
              rw [Function.update_self, getElem_lcpArray_of_pos R sa _ hr_pos, hsa_r,
                List.lcpLen_comm]⟩,
        by rw [hres]; dsimp only [Φ]; split_ifs <;> omega⟩
  have hInv0 : Inv d.n ⟨0, 0⟩ s₁ :=
    ⟨Nat.zero_add d.n, hfr1, Nat.zero_le _, fun _ _ => rfl,
      fun _ _ _ _ => ⟨fun _ => rfl, fun _ => Nat.zero_le _⟩,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hsf2 : KasaiOuterProgSafe w d s₁ :=
    iterationSafe_of_stepInv kasaiOuterStep KasaiOuterStepSafe w d Inv
      (fun rem st s h => let ⟨hsf, _, hinv, _⟩ := hstep_all rem st s h; ⟨hsf, hinv⟩) hInv0
  have hv2 : (Memory.spec w).ValidHistory s₁
      ((Memory.spec w).clientHistory s₁ (kasaiOuterProg d)) := by
    have haux : ∀ m st s, Inv m st s →
        (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (iterate kasaiOuterStep d m st)) := by
      intro m
      induction m with
      | zero => intro _ _ _; exact validHistory_pure w _ _
      | succ m ih =>
        intro st s h
        obtain ⟨_, hv_s, hinv_s, _⟩ := hstep_all m st s h
        exact validHistory_bind_step hv_s (ih _ _ hinv_s)
    exact haux d.n ⟨0, 0⟩ s₁ hInv0
  have hmc2 : memoryCost (kasaiOuterProg d) s₁ ≤ 7 * d.n := by
    have h := memoryCost_iterate_le_potential kasaiOuterStep d Inv Φ 5
      (fun rem st s hi => let ⟨_, _, hinv, hcost⟩ := hstep_all rem st s hi; ⟨hinv, hcost⟩)
      d.n ⟨0, 0⟩ s₁ hInv0
    dsimp only [Φ] at h
    unfold kasaiOuterProg; omega
  have hinv_end := iterate_invariant_of kasaiOuterStep d Inv
    (fun rem st s hi => (hstep_all rem st s hi).2.2.1) hInv0
  obtain ⟨hsum_e, hfr_e, _, hframe_e, _, hdone_e⟩ := hinv_end
  have hst_all : (Memory.spec 0).clientState s₀ (kasaiProg d) =
      (Memory.spec 0).clientState s₁ (iterate kasaiOuterStep d d.n ⟨0, 0⟩) := by
    unfold kasaiProg invSAProg kasaiOuterProg
    rw [clientState_bind, ← hs₁_def, clientState_bind, clientState_pure]
  have hsf_all : KasaiSafe w d s₀ := by
    unfold KasaiSafe InvSAProgSafe invSAProg
    rw [← hs₁_def]
    exact ⟨hsf1, hsf2⟩
  have hv_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (kasaiProg d)) := by
    unfold kasaiProg invSAProg
    refine validHistory_bind_step hv1 ?_
    rw [← hs₁_def]
    exact validHistory_bind_step hv2 (validHistory_pure w _ _)
  have hmc_all : memoryCost (kasaiProg d) s₀ ≤ 9 * d.n := by
    unfold kasaiProg invSAProg
    rw [memoryCost_bind', ← hs₁_def, memoryCost_bind', memoryCost_pure]
    omega
  clear_value s₁
  refine ⟨hsf_all, hv_all, hmc_all, ?_, ?_, ?_, ?_⟩
  · rw [hst_all]; exact hfr_e
  · intro a hni hnl
    rw [hst_all]
    exact (hframe_e a hnl).trans (hmod1 a hni)
  · intro r hr
    rw [hst_all, list_getD_eq_getElem (by omega)]
    have hlt := hsa_lt r hr
    rw [hframe_e _ (by omega)]
    exact hinv1 r hr hr
  · intro ⟨r, hr⟩
    dsimp only at hr
    rw [length_lcpArray, hsa_len] at hr
    rw [hst_all]
    have hst_i : ((Memory.spec 0).clientResult s₁ (iterate kasaiOuterStep d d.n ⟨0, 0⟩)).i =
      d.n := by
      rw [Nat.add_zero] at hsum_e; exact hsum_e
    exact hdone_e (sa[r]'(by omega)) (by rw [hst_i]; exact hsa_lt r hr) r hr rfl

end

end Papers.arxiv_2307_01967

