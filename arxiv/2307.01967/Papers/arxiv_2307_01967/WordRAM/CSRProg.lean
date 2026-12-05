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
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Word-RAM Compressed Sparse Row (CSR) Bucket Builder (`csrFromKeysProg`)

Reusable `Memory.Prog` primitive (`Realizes .exact`, zero local work) that stably buckets `m`
key-value pairs `(key[0..m), val[0..m))` with keys in `[0, B)` into a CSR representation
`(head[0..B+1), out[0..m))` in at most `8 * m + 6 * B + 1` memory operations.

Used throughout the Word-RAM DAWG and MAW pipeline for LCP-tree children lists, primary-parent
query buckets, edge-sorted DAWG adjacency lists, topological depth buckets, and skip-link lists.

## Main definitions

* `Papers.arxiv_2307_01967.CSRArgs`, `Papers.arxiv_2307_01967.CSRDisjoint`:
  seven-word descriptor and buffer-disjointness predicate.
* `Papers.arxiv_2307_01967.csrFromKeysProg`, `Papers.arxiv_2307_01967.CSRSafe`:
  stable CSR builder.

## Main results

* `Papers.arxiv_2307_01967.csrFromKeysProg_realizes`: `Realizes .exact` with zero local work.
* `Papers.arxiv_2307_01967.csrFromKeysProg_spec`: exact prefix-sum `head` offsets, stable
  `CountingSort.position` scatter, bucket range membership, and within-bucket order preservation.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.CountingSort
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

private theorem count_lt_succ_csr (f : ℕ → ℕ) (b n : ℕ) :
    Nat.count (fun j => f j < b + 1) n =
      Nat.count (fun j => f j < b) n + Nat.count (fun j => f j = b) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ, Nat.count_succ, ih]
    split_ifs <;> omega

public section

/-- Seven-word descriptor for stable CSR bucketing of `m` pairs `(key[0..m), val[0..m))` into
`B` buckets (`head[0..B+1)`, scratch `cur[0..B)`, output `out[0..m)`). -/
structure CSRArgs where
  /-- Input key array `key[0..m)` base address (entries `< B`). -/
  keyBase : ℕ
  /-- Input value array `val[0..m)` base address. -/
  valBase : ℕ
  /-- Output CSR offsets `head[0..B+1)` base address. -/
  headBase : ℕ
  /-- Scratch bucket write cursors `cur[0..B)` base address. -/
  curBase : ℕ
  /-- Output stably bucketed values `out[0..m)` base address. -/
  outBase : ℕ
  /-- Number of input pairs `m`. -/
  m : ℕ
  /-- Number of buckets `B`. -/
  B : ℕ

/-- Faithful seven-word encoding of `CSRArgs`. -/
word_enc_structure encCSRArgs : CSRArgs where
  keyBase : wordWords, valBase : wordWords, headBase : wordWords, curBase : wordWords,
  outBase : wordWords, m : wordWords, B : wordWords

/-- Registered `WordEncoding` for `CSRArgs`. -/
instance : WordEncoding CSRArgs := ⟨7, encCSRArgs⟩

/-- Pairwise disjointness of input buffers (`key`, `val`) from output/scratch buffers
(`head`, `cur`, `out`), and pairwise disjointness among `head`, `cur`, `out`. -/
structure CSRDisjoint (d : CSRArgs) : Prop where
  /-- `key` disjoint from `head`. -/
  kh : d.keyBase + d.m ≤ d.headBase ∨ d.headBase + (d.B + 1) ≤ d.keyBase
  /-- `key` disjoint from `cur`. -/
  kc : d.keyBase + d.m ≤ d.curBase ∨ d.curBase + d.B ≤ d.keyBase
  /-- `key` disjoint from `out`. -/
  ko : d.keyBase + d.m ≤ d.outBase ∨ d.outBase + d.m ≤ d.keyBase
  /-- `val` disjoint from `head`. -/
  vh : d.valBase + d.m ≤ d.headBase ∨ d.headBase + (d.B + 1) ≤ d.valBase
  /-- `val` disjoint from `cur`. -/
  vc : d.valBase + d.m ≤ d.curBase ∨ d.curBase + d.B ≤ d.valBase
  /-- `val` disjoint from `out`. -/
  vo : d.valBase + d.m ≤ d.outBase ∨ d.outBase + d.m ≤ d.valBase
  /-- `head` disjoint from `cur`. -/
  hc : d.headBase + (d.B + 1) ≤ d.curBase ∨ d.curBase + d.B ≤ d.headBase
  /-- `head` disjoint from `out`. -/
  ho : d.headBase + (d.B + 1) ≤ d.outBase ∨ d.outBase + d.m ≤ d.headBase
  /-- `cur` disjoint from `out`. -/
  co : d.curBase + d.B ≤ d.outBase ∨ d.outBase + d.m ≤ d.curBase

end

private def csrHistStep (x : CSRArgs × ℕ) : Memory.Prog ℕ := do
  let k ← Memory.read (x.1.keyBase + x.2)
  let c ← Memory.read (x.1.headBase + (k + 1))
  Memory.write (x.1.headBase + (k + 1)) (c + 1)
  pure (x.2 + 1)

private abbrev CSRHistStepSafe (w : ℕ) (x : CSRArgs × ℕ) (s : Memory.State) : Prop :=
  let k := s.mem (x.1.keyBase + x.2)
  let c := s.mem (x.1.headBase + (k + 1))
  Fits w (x.1.keyBase + x.2) ∧ Fits w (k + 1) ∧ Fits w (x.1.headBase + (k + 1)) ∧
    Fits w (c + 1) ∧ Fits w (x.2 + 1)

private theorem csrHistStep_realizes :
    Realizes .exact csrHistStep (appendWords encCSRArgs wordWords) wordWords
      CSRHistStepSafe (fun _ _ => 0) := by
  unfold csrHistStep
  realize
  all_goals
    rcases h with ⟨_, _, _, _, _⟩
    assumption

private def csrHistProg (d : CSRArgs) : Memory.Prog ℕ :=
  iterate csrHistStep d d.m 0

private def CSRHistSafe (w : ℕ) (d : CSRArgs) (s : Memory.State) : Prop :=
  iterationSafe csrHistStep CSRHistStepSafe w d d.m 0 s

private theorem csrHistProg_realizes :
    Realizes .exact csrHistProg encCSRArgs wordWords CSRHistSafe (fun _ _ => 0) := by
  unfold csrHistProg
  realize [csrHistStep_realizes]
  exact h

private def csrPrefixStep (x : CSRArgs × ℕ) : Memory.Prog ℕ := do
  let a ← Memory.read (x.1.headBase + x.2)
  let c ← Memory.read (x.1.headBase + (x.2 + 1))
  Memory.write (x.1.headBase + (x.2 + 1)) (a + c)
  pure (x.2 + 1)

private abbrev CSRPrefixStepSafe (w : ℕ) (x : CSRArgs × ℕ) (s : Memory.State) : Prop :=
  let a := s.mem (x.1.headBase + x.2)
  let c := s.mem (x.1.headBase + (x.2 + 1))
  Fits w (x.1.headBase + x.2) ∧ Fits w (x.2 + 1) ∧ Fits w (x.1.headBase + (x.2 + 1)) ∧
    Fits w (a + c)

private theorem csrPrefixStep_realizes :
    Realizes .exact csrPrefixStep (appendWords encCSRArgs wordWords) wordWords
      CSRPrefixStepSafe (fun _ _ => 0) := by
  unfold csrPrefixStep
  realize
  all_goals
    rcases h with ⟨_, _, _, _⟩
    assumption

private def csrPrefixProg (d : CSRArgs) : Memory.Prog ℕ :=
  iterate csrPrefixStep d d.B 0

private def CSRPrefixSafe (w : ℕ) (d : CSRArgs) (s : Memory.State) : Prop :=
  iterationSafe csrPrefixStep CSRPrefixStepSafe w d d.B 0 s

private theorem csrPrefixProg_realizes :
    Realizes .exact csrPrefixProg encCSRArgs wordWords CSRPrefixSafe (fun _ _ => 0) := by
  unfold csrPrefixProg
  realize [csrPrefixStep_realizes]
  exact h

private def csrScatterStep (x : CSRArgs × ℕ) : Memory.Prog ℕ := do
  let k ← Memory.read (x.1.keyBase + x.2)
  let v ← Memory.read (x.1.valBase + x.2)
  let p ← Memory.read (x.1.curBase + k)
  Memory.write (x.1.outBase + p) v
  Memory.write (x.1.curBase + k) (p + 1)
  pure (x.2 + 1)

private abbrev CSRScatterStepSafe (w : ℕ) (x : CSRArgs × ℕ) (s : Memory.State) : Prop :=
  let k := s.mem (x.1.keyBase + x.2)
  let p := s.mem (x.1.curBase + k)
  Fits w (x.1.keyBase + x.2) ∧ Fits w (x.1.valBase + x.2) ∧ Fits w (x.1.curBase + k) ∧
    Fits w (x.1.outBase + p) ∧ Fits w (p + 1) ∧ Fits w (x.2 + 1)

private theorem csrScatterStep_realizes :
    Realizes .exact csrScatterStep (appendWords encCSRArgs wordWords) wordWords
      CSRScatterStepSafe (fun _ _ => 0) := by
  unfold csrScatterStep
  realize
  all_goals
    rcases h with ⟨_, _, _, _, _, _⟩
    assumption

private def csrScatterProg (d : CSRArgs) : Memory.Prog ℕ :=
  iterate csrScatterStep d d.m 0

private def CSRScatterSafe (w : ℕ) (d : CSRArgs) (s : Memory.State) : Prop :=
  iterationSafe csrScatterStep CSRScatterStepSafe w d d.m 0 s

private theorem csrScatterProg_realizes :
    Realizes .exact csrScatterProg encCSRArgs wordWords CSRScatterSafe (fun _ _ => 0) := by
  unfold csrScatterProg
  realize [csrScatterStep_realizes]
  exact h

public section

/-- Stable CSR builder: computes `head[0..B+1)` (`head[b] = count (key < b)`) and scatters
`val[0..m)` into `out[0..m)` stably by `key[0..m)` in `≤ 8 * d.m + 6 * d.B + 1` ops. -/
def csrFromKeysProg (d : CSRArgs) : Memory.Prog ℕ := do
  let _ ← zeroFillProg ⟨d.headBase, d.B + 1⟩
  let _ ← csrHistProg d
  let _ ← csrPrefixProg d
  let _ ← copyProg ⟨d.headBase, d.curBase, d.B⟩
  let _ ← csrScatterProg d
  pure 0

/-- Safety precondition for `csrFromKeysProg`. -/
def CSRSafe (w : ℕ) (d : CSRArgs) (s : Memory.State) : Prop :=
  let s₁ := (Memory.spec 0).clientState s (zeroFillProg ⟨d.headBase, d.B + 1⟩)
  let s₂ := (Memory.spec 0).clientState s₁ (csrHistProg d)
  let s₃ := (Memory.spec 0).clientState s₂ (csrPrefixProg d)
  let s₄ := (Memory.spec 0).clientState s₃ (copyProg ⟨d.headBase, d.curBase, d.B⟩)
  Fits w (d.B + 1) ∧ ZeroFillSafe w ⟨d.headBase, d.B + 1⟩ s ∧ CSRHistSafe w d s₁ ∧
    CSRPrefixSafe w d s₂ ∧ CopySafe w ⟨d.headBase, d.curBase, d.B⟩ s₃ ∧ CSRScatterSafe w d s₄

/-- `realize` certificate for `csrFromKeysProg` (`Realizes .exact`, zero local work). -/
theorem csrFromKeysProg_realizes :
    Realizes .exact csrFromKeysProg encCSRArgs wordWords CSRSafe (fun _ _ => 0) := by
  unfold csrFromKeysProg
  realize [zeroFillProg_realizes, csrHistProg_realizes, csrPrefixProg_realizes, copyProg_realizes,
    csrScatterProg_realizes]
  all_goals
    rcases h with ⟨_, _, _, _, _, _⟩
    assumption

/-- Pure helper: for every `i < m`, `position key m i` lies strictly in the CSR bucket
`[count (key < key i), count (key < key i + 1))`. -/
theorem position_mem_csr_bucket (key : ℕ → ℕ) {m i : ℕ} (hi : i < m) :
    Nat.count (fun j => key j < key i) m ≤ position key m i ∧
      position key m i < Nat.count (fun j => key j < key i + 1) m := by
  have hlt : Nat.count (fun j => key j = key i) i < Nat.count (fun j => key j = key i) m := by
    have h1 : Nat.count (fun j => key j = key i) (i + 1) =
        Nat.count (fun j => key j = key i) i + 1 := by
      rw [Nat.count_succ]; simp
    have h2 : Nat.count (fun j => key j = key i) (i + 1) ≤
        Nat.count (fun j => key j = key i) m := Nat.count_monotone _ (by omega)
    omega
  rw [count_lt_succ_csr]; unfold position; omega

private theorem count_le_of_imp {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ j, p j → q j) : ∀ n, Nat.count p n ≤ Nat.count q n
  | 0 => le_rfl
  | n + 1 => by
    rw [Nat.count_succ, Nat.count_succ]
    have ih := count_le_of_imp h n
    by_cases hp : p n
    · have hq := h n hp; simp only [hp, hq, ↓reduceIte]; omega
    · simp only [hp, ↓reduceIte]; split_ifs <;> omega

/-- Pure helper: every index `p` inside bucket `[count (key < b), count (key < b + 1))` is the
unique `position key m i` of some item `i < m` with `key i = b`. -/
theorem exists_index_of_mem_csr_bucket (key : ℕ → ℕ) {m b p : ℕ}
    (hlo : Nat.count (fun j => key j < b) m ≤ p)
    (hhi : p < Nat.count (fun j => key j < b + 1) m) :
    ∃ i < m, key i = b ∧ position key m i = p := by
  have htot : Nat.count (fun j => key j < b + 1) m ≤ m := Nat.count_le _
  let f : Fin m → Fin m := fun i => ⟨position key m i.val, position_lt key i.isLt⟩
  have hfinj : Function.Injective f := fun a₁ a₂ h =>
    position_injective key m (congrArg Fin.val h)
  obtain ⟨⟨i, hi⟩, hpi_f⟩ := Finite.surjective_of_injective hfinj ⟨p, by omega⟩
  have hpi : position key m i = p := congrArg Fin.val hpi_f
  refine ⟨i, hi, ?_, hpi⟩
  have ⟨hb1, hb2⟩ := position_mem_csr_bucket key hi
  rw [hpi] at hb1 hb2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : Nat.count (fun j => key j < key i + 1) m ≤ Nat.count (fun j => key j < b) m :=
      count_le_of_imp (fun j hj => by omega) m
    omega
  · have hmono : Nat.count (fun j => key j < b + 1) m ≤ Nat.count (fun j => key j < key i) m :=
      count_le_of_imp (fun j hj => by omega) m
    omega

/-- Pure helper: stability of CSR buckets — if two items in the same bucket satisfy `i < j`,
then `position key m i < position key m j`. -/
theorem position_lt_of_eq_key (key : ℕ → ℕ) {m i j : ℕ} (hij : i < j) (heq : key i = key j) :
    position key m i < position key m j := by
  unfold position
  rw [heq]
  have h1 : Nat.count (fun t => key t = key j) (i + 1) =
      Nat.count (fun t => key t = key j) i + 1 := by
    rw [Nat.count_succ]; simp [heq]
  have h2 : Nat.count (fun t => key t = key j) (i + 1) ≤
      Nat.count (fun t => key t = key j) j := Nat.count_monotone _ (by omega)
  omega

/-- **Complete Linear-Time Specification of `csrFromKeysProg`**:
Builds `head[0..B+1)` (`head[b] = count (key < b)`) and stably scatters `val[0..m)` to
`out[position key m i] = val[i]` in at most `8 * d.m + 6 * d.B + 1` memory operations,
preserving `s₀.frontier` and all memory outside `head ∪ cur ∪ out`. -/
theorem csrFromKeysProg_spec {w : ℕ} (d : CSRArgs) {s₀ : Memory.State}
    (hd : CSRDisjoint d)
    (hfr_k : d.keyBase + d.m ≤ s₀.frontier)
    (hfr_v : d.valBase + d.m ≤ s₀.frontier)
    (hfr_h : d.headBase + (d.B + 1) ≤ s₀.frontier)
    (hfr_c : d.curBase + d.B ≤ s₀.frontier)
    (hfr_o : d.outBase + d.m ≤ s₀.frontier)
    (hfit_k : Fits w (d.keyBase + d.m))
    (hfit_v : Fits w (d.valBase + d.m))
    (hfit_h : Fits w (d.headBase + (d.B + 1)))
    (hfit_c : Fits w (d.curBase + d.B))
    (hfit_o : Fits w (d.outBase + d.m))
    (hvals : ∀ i < d.m, Fits w (s₀.mem (d.valBase + i)))
    (hkeys : ∀ i < d.m, s₀.mem (d.keyBase + i) < d.B) :
    let keyFn : ℕ → ℕ := fun i => s₀.mem (d.keyBase + i)
    let s' := (Memory.spec 0).clientState s₀ (csrFromKeysProg d)
    CSRSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (csrFromKeysProg d)) ∧
      memoryCost (csrFromKeysProg d) s₀ ≤ 8 * d.m + 6 * d.B + 1 ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.headBase ≤ a ∧ a < d.headBase + (d.B + 1)) →
        ¬(d.curBase ≤ a ∧ a < d.curBase + d.B) →
        ¬(d.outBase ≤ a ∧ a < d.outBase + d.m) → s'.mem a = s₀.mem a) ∧
      (∀ b ≤ d.B, s'.mem (d.headBase + b) = Nat.count (fun j => keyFn j < b) d.m) ∧
      (∀ i < d.m, s'.mem (d.outBase + position keyFn d.m i) = s₀.mem (d.valBase + i)) := by
  have ⟨hkh, hkc, hko, hvh, hvc, hvo, hhc, hho, hco⟩ := hd
  let keyFn : ℕ → ℕ := fun i => s₀.mem (d.keyBase + i)
  -- Stage 1: zero-fill head[0..B+1)
  obtain ⟨hsf1, hv1, hmc1, hfr1, hmod1, hzero1⟩ :=
    zeroFillProg_spec (w := w) (base := d.headBase) (len := d.B + 1) (s₀ := s₀) hfr_h hfit_h
  set s₁ := (Memory.spec 0).clientState s₀ (zeroFillProg ⟨d.headBase, d.B + 1⟩) with hs₁_def
  -- Stage 2: histogram into head[1..B]
  obtain ⟨hsf2, hv2, hmc2, hfr2, hmod2, _, _, hkey2, hhead0_2, hhist2⟩ :=
    iterate_spec csrHistStep CSRHistStepSafe w d 3 d.m
      (fun r idx s => idx = r ∧ s.frontier = s₁.frontier ∧
        (∀ i < d.m, s.mem (d.keyBase + i) = keyFn i) ∧
        s.mem d.headBase = 0 ∧
        ∀ b < d.B, s.mem (d.headBase + (b + 1)) = Nat.count (fun j => keyFn j = b) r)
      (fun a => d.headBase ≤ a ∧ a < d.headBase + (d.B + 1))
      (fun r hr idx s ⟨hidx, hsfr, hkey_s, hh0, hcnt_s⟩ => by
        subst idx
        have hkr : s.mem (d.keyBase + r) = keyFn r := hkey_s r hr
        have hkr_lt : keyFn r < d.B := hkeys r hr
        have hcr : s.mem (d.headBase + (keyFn r + 1)) = Nat.count (fun j => keyFn j = keyFn r) r :=
          hcnt_s (keyFn r) hkr_lt
        have hcr_le : s.mem (d.headBase + (keyFn r + 1)) ≤ r := hcr ▸ Nat.count_le _
        have hst : (Memory.spec 0).clientState s (csrHistStep (d, r)) =
            ⟨Function.update s.mem (d.headBase + (keyFn r + 1))
              (s.mem (d.headBase + (keyFn r + 1)) + 1), s.frontier⟩ := by
          unfold csrHistStep; dsimp only
          rw [clientState_bind_read, hkr, clientState_bind_read, clientState_bind_write,
            clientState_pure]
        have hres : (Memory.spec 0).clientResult s (csrHistStep (d, r)) = r + 1 := by
          unfold csrHistStep; dsimp only
          rw [clientResult_bind_read, hkr, clientResult_bind_read, clientResult_bind_write,
            clientResult_pure]
        have hsfr0 : s.frontier = s₀.frontier := hsfr.trans hfr1
        refine ⟨⟨hfit_k.of_le (by dsimp only; omega), hfit_h.of_le (by dsimp only; rw [hkr]; omega),
            hfit_h.of_le (by dsimp only; rw [hkr]; omega),
            hfit_k.of_le (by dsimp only; rw [hkr]; omega), hfit_k.of_le (by dsimp only; omega)⟩,
          validHistory_read_bind (by dsimp only; omega)
            (validHistory_read_bind (by dsimp only; rw [hkr]; omega)
              (validHistory_write_bind (by dsimp only; rw [hkr]; omega)
                (hfit_k.of_le (by dsimp only; rw [hkr]; omega))
                (validHistory_pure w _ _))),
          memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
            memoryCost_write_bind_le fun _ _ => le_rfl,
          by rw [hst],
          fun x hx => by rw [hst]; exact Function.update_of_ne (by omega) _ _,
          ⟨hres, by rw [hst]; exact hsfr,
            fun i hi => by
              rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hkey_s i hi,
            by rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hh0,
            fun b hb => by
              rw [hst]; dsimp only; rw [Nat.count_succ]
              by_cases hbe : keyFn r = b
              · rw [hbe, Function.update_self, hcnt_s b hb]; simp
              · rw [Function.update_of_ne (by omega), hcnt_s b hb]; simp [hbe]⟩⟩)
      0 s₁ ⟨rfl, rfl, fun i hi => hmod1 _ (by omega),
        by simpa using hzero1 0 (Nat.zero_lt_succ d.B),
        fun b hb => by simpa using hzero1 (b + 1) (by omega)⟩
  set s₂ := (Memory.spec 0).clientState s₁ (csrHistProg d) with hs₂_def
  change s₂.frontier = s₁.frontier at hfr2
  change ∀ i < d.m, s₂.mem (d.keyBase + i) = keyFn i at hkey2
  change s₂.mem d.headBase = 0 at hhead0_2
  change ∀ b < d.B, s₂.mem (d.headBase + (b + 1)) = Nat.count (fun j => keyFn j = b) d.m at hhist2
  -- Stage 3: in-place prefix sums on head[0..B+1)
  obtain ⟨hsf3, hv3, hmc3, hfr3, hmod3, _, _, hpref3, _⟩ :=
    iterate_spec csrPrefixStep CSRPrefixStepSafe w d 3 d.B
      (fun r idx s => idx = r ∧ s.frontier = s₂.frontier ∧
        (∀ b ≤ r, s.mem (d.headBase + b) = Nat.count (fun j => keyFn j < b) d.m) ∧
        (∀ b, r ≤ b → b < d.B →
          s.mem (d.headBase + (b + 1)) = Nat.count (fun j => keyFn j = b) d.m))
      (fun a => d.headBase ≤ a ∧ a < d.headBase + (d.B + 1))
      (fun r hr idx s ⟨hidx, hsfr, hle_s, hge_s⟩ => by
        subst idx
        have har : s.mem (d.headBase + r) = Nat.count (fun j => keyFn j < r) d.m := hle_s r le_rfl
        have hcr : s.mem (d.headBase + (r + 1)) = Nat.count (fun j => keyFn j = r) d.m :=
          hge_s r le_rfl hr
        have hsum : s.mem (d.headBase + r) + s.mem (d.headBase + (r + 1)) =
            Nat.count (fun j => keyFn j < r + 1) d.m := by
          rw [har, hcr, ← count_lt_succ_csr]
        have hsum_le : s.mem (d.headBase + r) + s.mem (d.headBase + (r + 1)) ≤ d.m :=
          hsum ▸ Nat.count_le _
        have hst : (Memory.spec 0).clientState s (csrPrefixStep (d, r)) =
            ⟨Function.update s.mem (d.headBase + (r + 1))
              (s.mem (d.headBase + r) + s.mem (d.headBase + (r + 1))), s.frontier⟩ := by
          unfold csrPrefixStep; dsimp only
          rw [clientState_bind_read, clientState_bind_read, clientState_bind_write,
            clientState_pure]
        have hres : (Memory.spec 0).clientResult s (csrPrefixStep (d, r)) = r + 1 := by
          unfold csrPrefixStep; dsimp only
          rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_write,
            clientResult_pure]
        have hsfr0 : s.frontier = s₀.frontier := hsfr.trans (hfr2.trans hfr1)
        refine ⟨⟨hfit_h.of_le (by dsimp only; omega), hfit_h.of_le (by dsimp only; omega),
            hfit_h.of_le (by dsimp only; omega), hfit_k.of_le (by dsimp only; omega)⟩,
          validHistory_read_bind (by dsimp only; omega)
            (validHistory_read_bind (by dsimp only; omega)
              (validHistory_write_bind (by dsimp only; omega) (hfit_k.of_le (by dsimp only; omega))
                (validHistory_pure w _ _))),
          memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
            memoryCost_write_bind_le fun _ _ => le_rfl,
          by rw [hst],
          fun x hx => by rw [hst]; exact Function.update_of_ne (by omega) _ _,
          ⟨hres, by rw [hst]; exact hsfr,
            fun b hb => by
              rw [hst]; dsimp only
              rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hb) with hlt' | rfl
              · rw [Function.update_of_ne (by omega)]; exact hle_s b (by omega)
              · rw [Function.update_self, hsum],
            fun b hbr hb => by
              rw [hst]; dsimp only
              rw [Function.update_of_ne (by omega)]; exact hge_s b (by omega) hb⟩⟩)
      0 s₂ ⟨rfl, rfl,
        fun b hb => by
          have : b = 0 := by omega
          subst this; simpa using hhead0_2,
        fun b _ hb => hhist2 b hb⟩
  set s₃ := (Memory.spec 0).clientState s₂ (csrPrefixProg d) with hs₃_def
  change s₃.frontier = s₂.frontier at hfr3
  change ∀ b ≤ d.B, s₃.mem (d.headBase + b) = Nat.count (fun j => keyFn j < b) d.m at hpref3
  -- Stage 4: copy head[0..B) to cur[0..B)
  have hfr3_all : s₃.frontier = s₀.frontier := hfr3.trans (hfr2.trans hfr1)
  obtain ⟨hsf4, hv4, hmc4, hfr4, hmod4, hcopy4⟩ :=
    copyProg_spec (w := w) (src := d.headBase) (dst := d.curBase) (len := d.B) (s₀ := s₃)
      (by omega) (by omega) (by omega) (hfit_h.of_le (by omega)) hfit_c
      (fun i hi => by
        rw [hpref3 i (by omega)]
        exact hfit_k.of_le (le_trans (Nat.count_le _) (Nat.le_add_left _ _)))
  set s₄ := (Memory.spec 0).clientState s₃ (copyProg ⟨d.headBase, d.curBase, d.B⟩) with hs₄_def
  change s₄.frontier = s₃.frontier at hfr4
  change ∀ a, ¬(d.curBase ≤ a ∧ a < d.curBase + d.B) → s₄.mem a = s₃.mem a at hmod4
  change ∀ i < d.B, s₄.mem (d.curBase + i) = s₃.mem (d.headBase + i) at hcopy4
  -- Stage 5: stable scatter into out[0..m)
  obtain ⟨hsf5, hv5, hmc5, hfr5, hmod5, _, _, _, _, _, hout5⟩ :=
    iterate_spec csrScatterStep CSRScatterStepSafe w d 5 d.m
      (fun r idx s => idx = r ∧ s.frontier = s₄.frontier ∧
        (∀ i < d.m, s.mem (d.keyBase + i) = keyFn i) ∧
        (∀ i < d.m, s.mem (d.valBase + i) = s₀.mem (d.valBase + i)) ∧
        (∀ b < d.B, s.mem (d.curBase + b) =
          Nat.count (fun j => keyFn j < b) d.m + Nat.count (fun j => keyFn j = b) r) ∧
        (∀ i < r, s.mem (d.outBase + position keyFn d.m i) = s₀.mem (d.valBase + i)))
      (fun a => (d.outBase ≤ a ∧ a < d.outBase + d.m) ∨ (d.curBase ≤ a ∧ a < d.curBase + d.B))
      (fun r hr idx s ⟨hidx, hsfr, hkey_s, hval_s, hcur_s, hout_s⟩ => by
        subst idx
        have hkr : s.mem (d.keyBase + r) = keyFn r := hkey_s r hr
        have hvr : s.mem (d.valBase + r) = s₀.mem (d.valBase + r) := hval_s r hr
        have hkr_lt : keyFn r < d.B := hkeys r hr
        have hpr : s.mem (d.curBase + keyFn r) = position keyFn d.m r := hcur_s (keyFn r) hkr_lt
        have hpr_lt : position keyFn d.m r < d.m := position_lt keyFn hr
        have hst : (Memory.spec 0).clientState s (csrScatterStep (d, r)) =
            ⟨Function.update
              (Function.update s.mem (d.outBase + position keyFn d.m r) (s₀.mem (d.valBase + r)))
              (d.curBase + keyFn r) (position keyFn d.m r + 1), s.frontier⟩ := by
          unfold csrScatterStep; dsimp only
          rw [clientState_bind_read, hkr, clientState_bind_read, hvr, clientState_bind_read, hpr,
            clientState_bind_write, clientState_bind_write, clientState_pure]
        have hres : (Memory.spec 0).clientResult s (csrScatterStep (d, r)) = r + 1 := by
          unfold csrScatterStep; dsimp only
          rw [clientResult_bind_read, hkr, clientResult_bind_read, hvr, clientResult_bind_read,
            hpr, clientResult_bind_write, clientResult_bind_write, clientResult_pure]
        have hsfr0 : s.frontier = s₀.frontier := hsfr.trans (hfr4.trans hfr3_all)
        refine ⟨⟨hfit_k.of_le (by dsimp only; omega), hfit_v.of_le (by dsimp only; omega),
            hfit_c.of_le (by dsimp only; rw [hkr]; omega),
            hfit_o.of_le (by dsimp only; rw [hkr, hpr]; omega),
            hfit_k.of_le (by dsimp only; rw [hkr, hpr]; omega),
            hfit_k.of_le (by dsimp only; omega)⟩,
          validHistory_read_bind (by dsimp only; omega)
            (validHistory_read_bind (by dsimp only; omega)
              (validHistory_read_bind (by dsimp only; rw [hkr]; omega)
                (validHistory_write_bind (by dsimp only; rw [hkr, hpr]; omega) (hvr ▸ hvals r hr)
                  (validHistory_write_bind (by dsimp only; rw [hkr]; omega)
                    (hfit_k.of_le (by dsimp only; rw [hkr, hpr]; omega))
                    (validHistory_pure w _ _))))),
          memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
            memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
              memoryCost_write_bind_le fun _ _ => le_rfl,
          by rw [hst],
          fun x hx => by
            rw [hst]; dsimp only
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)],
          ⟨hres, by rw [hst]; exact hsfr,
            fun i hi => by
              rw [hst]; dsimp only
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact hkey_s i hi,
            fun i hi => by
              rw [hst]; dsimp only
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact hval_s i hi,
            fun b hb => by
              rw [hst]; dsimp only; rw [Nat.count_succ]
              by_cases hbe : keyFn r = b
              · rw [hbe, Function.update_self]; simp only [position, hbe, ↓reduceIte]; omega
              · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  hcur_s b hb]; simp [hbe],
            fun i hi => by
              rw [hst]; dsimp only
              have hpi_lt : position keyFn d.m i < d.m := position_lt keyFn (by omega)
              rw [Function.update_of_ne (by omega)]
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | rfl
              · have hne : position keyFn d.m i ≠ position keyFn d.m r := fun heq => by
                  have hfeq := position_injective keyFn d.m
                    (a₁ := ⟨i, hlt'.trans hr⟩) (a₂ := ⟨r, hr⟩) heq
                  have : i = r := congrArg Fin.val hfeq
                  omega
                rw [Function.update_of_ne (by omega)]; exact hout_s i hlt'
              · rw [Function.update_self]⟩⟩)
      0 s₄ ⟨rfl, rfl,
        fun i hi => (hmod4 _ (by omega)).trans ((hmod3 _ (by omega)).trans (hkey2 i hi)),
        fun i hi => (hmod4 _ (by omega)).trans
          ((hmod3 _ (by omega)).trans ((hmod2 _ (by omega)).trans (hmod1 _ (by omega)))),
        fun b hb => by simpa [hcopy4 b hb] using hpref3 b (by omega),
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
  -- Combine all 5 stages
  have hst_all : (Memory.spec 0).clientState s₀ (csrFromKeysProg d) =
      (Memory.spec 0).clientState s₄ (csrScatterProg d) := by
    unfold csrFromKeysProg
    rw [clientState_bind, ← hs₁_def, clientState_bind, ← hs₂_def, clientState_bind, ← hs₃_def,
      clientState_bind, ← hs₄_def, clientState_bind, clientState_pure]
  have hsf_all : CSRSafe w d s₀ := by
    unfold CSRSafe; dsimp only; rw [← hs₁_def, ← hs₂_def, ← hs₃_def, ← hs₄_def]
    exact ⟨hfit_h.of_le (Nat.le_add_left _ _), hsf1, hsf2, hsf3, hsf4, hsf5⟩
  have hv_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (csrFromKeysProg d)) := by
    unfold csrFromKeysProg
    refine validHistory_bind_step hv1 ?_; rw [← hs₁_def]
    refine validHistory_bind_step hv2 ?_; rw [← hs₂_def]
    refine validHistory_bind_step hv3 ?_; rw [← hs₃_def]
    refine validHistory_bind_step hv4 ?_; rw [← hs₄_def]
    exact validHistory_bind_step hv5 (validHistory_pure w _ _)
  have hmc_all : memoryCost (csrFromKeysProg d) s₀ ≤ 8 * d.m + 6 * d.B + 1 := by
    unfold csrFromKeysProg
    rw [memoryCost_bind', ← hs₁_def, memoryCost_bind', ← hs₂_def, memoryCost_bind', ← hs₃_def,
      memoryCost_bind', ← hs₄_def, memoryCost_bind', memoryCost_pure]
    unfold csrHistProg csrPrefixProg csrScatterProg
    omega
  change ∀ a, ¬(d.headBase ≤ a ∧ a < d.headBase + (d.B + 1)) → s₂.mem a = s₁.mem a at hmod2
  change ∀ a, ¬(d.headBase ≤ a ∧ a < d.headBase + (d.B + 1)) → s₃.mem a = s₂.mem a at hmod3
  clear_value s₁ s₂ s₃ s₄
  refine ⟨hsf_all, hv_all, hmc_all, by rw [hst_all]; exact hfr5.trans (hfr4.trans hfr3_all),
    fun a hnh hnc hno => by
      rw [hst_all]
      exact (hmod5 a (fun h => h.elim hno hnc)).trans
        ((hmod4 a hnc).trans ((hmod3 a hnh).trans ((hmod2 a hnh).trans (hmod1 a hnh)))),
    fun b hb => by
      rw [hst_all]
      exact (hmod5 _ (by omega)).trans ((hmod4 _ (by omega)).trans (hpref3 b hb)),
    fun i hi => by rw [hst_all]; exact hout5 i hi⟩

end

end Papers.arxiv_2307_01967
