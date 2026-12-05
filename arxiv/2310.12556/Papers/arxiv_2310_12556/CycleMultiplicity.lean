module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Gholami, Zahra Gholami, "An
   Efficient Algorithm for Counting Cycles in QC and APM LDPC Codes", arXiv:2310.12556 (v1),
   https://arxiv.org/abs/2310.12556v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_12556/README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
public import Papers.arxiv_2310_12556.Allowability
public import Papers.arxiv_2310_12556.IsomorphismAndPeriod

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cycle Multiplicity and Global Cycle-Count Decomposition for QC-LDPC Codes

Formalizes the correspondence between allowable `2l`-cycle chains `L` and orbits of unoriented
simple cycles of length `2 * l` in
`PaperLib.InformationTheory.tannerGraph (qcParityCheckMatrix m B S)`, chain
chirality (`L ≠ rotateChain (reverseChain L) s`), the multiplicity formula
`m / chainRepetition L`, the prime-lifting remarks, and the global cycle-count decomposition over
any complete transversal of non-isomorphic allowable QC cycle chains, all proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2310_12556.chainRowOffset_eq_qcRowTrace`,
  `Papers.arxiv_2310_12556.isAllowableQCChain_imp_periodOffset_ne`,
  `Papers.arxiv_2310_12556.chainRepetition_dvd_m_of_allowable`,
  `Papers.arxiv_2310_12556.div_chainRepetition_is_period_blockRowSet_of_allowable`,
  `Papers.arxiv_2310_12556.subsetPeriod_blockRowSet_dvd_of_allowable`, and
  `Papers.arxiv_2310_12556.minChainPeriod_dvd_of_isChainPeriod`: bridge between allowability and
  minimal translational periodicity.
* `Papers.arxiv_2310_12556.no_rotate_reverse_eq_self`,
  `Papers.arxiv_2310_12556.getVert_rotate_of_isCycle`,
  `Papers.arxiv_2310_12556.isAllowableQCChain_rotateChain`,
  `Papers.arxiv_2310_12556.isAllowableQCChain_reverseChain`, and
  `Papers.arxiv_2310_12556.isAllowableQCChain_of_isomorphic`: chain chirality, cyclic walk
  rotation vertex indexing, and dihedral invariance of QC allowability.
* `Papers.arxiv_2310_12556.qcChainCycle`,
  `Papers.arxiv_2310_12556.qcChainCycle_eq_iff_coset`, and
  `Papers.arxiv_2310_12556.qcChainCycle_eq_imp_isomorphic`: induced `SimpleCycle` map, coset
  orbit characterization of colliding initial offsets, and isomorphism extraction.
* `Papers.arxiv_2310_12556.cyclesOfChain`,
  `Papers.arxiv_2310_12556.card_cyclesOfChain_eq`,
  `Papers.arxiv_2310_12556.cyclesOfChain_eq_or_disjoint`,
  `Papers.arxiv_2310_12556.exists_allowableQCChain_mem_cyclesOfChain`,
  `Papers.arxiv_2310_12556.card_cyclesOfChain_prime_eq_one_or_m`,
  `Papers.arxiv_2310_12556.chainRepetition_eq_one_of_prime`,
  `Papers.arxiv_2310_12556.cyclesOfLength_eq_biUnion_cyclesOfChain`,
  `Papers.arxiv_2310_12556.cycleCount_eq_sum_cyclesOfChain`, and
  `Papers.arxiv_2310_12556.cycleCount_eq_mul_card_of_prime`: cycle multiplicity,
  prime-`m` corollaries, and exact `2l`-cycle count over non-isomorphic allowable chains.

## Source correspondence

* `elsarticle-template-num.tex` (`arXiv:2310.12556v1`, Section 3
  `\label{sec2}`):
  * Cycle multiplicity (`\label{thm1}`, lines 464–469): multiplicity `r(L) = m / n(L)` of
    `2l`-cycles associated with an allowable QC cycle chain `L`.
  * Prime-`m` remark (`elsarticle-template-num.tex`, line 482): `r(L) ∈ {1, m}`, and `n(L) = 1`,
    `r(L) = m`, `cycleCount (2 * l) = m * 𝒜.card` when `m` is prime and `l ≤ m`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_12556

open _root_.SimpleGraph PaperLib.InformationTheory

/-! ### Bridge between Allowability and Translational Periodicity -/

section AllowabilityPeriodBridge

/-- Equality between `chainRowOffset` and `qcRowTrace`. -/
theorem chainRowOffset_eq_qcRowTrace {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (r : ZMod m) (t : ℕ) :
    chainRowOffset S L r t = qcRowTrace S L r t := by
  rw [chainRowOffset_def, qcRowTrace_eq]

/-- An allowable QC cycle chain visits distinct row offsets at every positive strict multiple of
its minimal translational period `minChainPeriod L` below `chainRepetition L`. -/
theorem isAllowableQCChain_imp_periodOffset_ne {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} {S : Fin v → Fin k → ZMod m} {L : CycleChain B l}
    (hallow : IsAllowableQCChain S L) (r : ZMod m) (d : ℕ)
    (hd1 : 1 ≤ d) (hdn : d < chainRepetition L) :
    chainRowOffset S L r (d * minChainPeriod L) ≠ chainRowOffset S L r 0 := by
  let e := minChainPeriod L
  have he2 : 2 ≤ e := two_le_minChainPeriod L
  have hne : chainRepetition L * e = l := by
    rw [chainRepetition_def]
    exact Nat.div_mul_cancel (minChainPeriod_dvd_l L)
  have hde_pos : 0 < d * e := by nlinarith
  have hde_le : d * e ≤ l - 1 := by
    have hd_succ : (d + 1) * e ≤ chainRepetition L * e :=
      Nat.mul_le_mul_right e hdn
    have hde_lt : d * e + 1 ≤ l := by nlinarith
    omega
  have hrow : L.rowIdx ((0 : ℕ) : ZMod l) = L.rowIdx ((d * e : ℕ) : ZMod l) := by
    have hper := (isChainPeriod_nsmul (minChainPeriod_spec L) d 0).1
    rw [zero_add] at hper
    simpa only [Nat.cast_zero] using hper.symm
  have hdiff : qcRowDiff S L 0 (d * e) ≠ 0 :=
    (((isAllowableQCChain_iff S L).mp hallow).2 hde_pos hde_le).1 hrow
  intro heq
  rw [chainRowOffset_eq_qcRowTrace, chainRowOffset_eq_qcRowTrace,
    qcRowTrace_eq, qcRowTrace_zero] at heq
  have hsum : qcRowDiff S L 0 (d * e) = 0 := by
    rw [qcRowDiff_def, Nat.Ico_zero_eq_range]
    exact add_eq_left.mp heq
  exact hdiff hsum

/-- Characterization of multiples of the period offset that vanish in `ZMod m` for an allowable QC
cycle chain. -/
theorem nsmul_periodOffset_eq_zero_iff_of_allowable {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} {S : Fin v → Fin k → ZMod m} {L : CycleChain B l}
    (hallow : IsAllowableQCChain S L) (d : ℕ) :
    d • chainRowOffset S L 0 (minChainPeriod L) = 0 ↔ chainRepetition L ∣ d :=
  nsmul_periodOffset_eq_zero_iff 0 hallow.isQCCycleChain
    (isAllowableQCChain_imp_periodOffset_ne hallow 0) d

/-- For any allowable QC cycle chain `L`, the repetition count `chainRepetition L` divides `m`. -/
theorem chainRepetition_dvd_m_of_allowable {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} {S : Fin v → Fin k → ZMod m} {L : CycleChain B l}
    (hallow : IsAllowableQCChain S L) :
    chainRepetition L ∣ m :=
  chainRepetition_dvd_m 0 hallow.isQCCycleChain (isAllowableQCChain_imp_periodOffset_ne hallow 0)

/-- For an allowable QC cycle chain `L` and `(i, j) ∈ repeatedBlockSet L`, `blockRowSet S L r i j`
is invariant under addition of `m / chainRepetition L` in `ZMod m`. -/
theorem div_chainRepetition_is_period_blockRowSet_of_allowable {m v k l : ℕ}
    [NeZero m] [NeZero l] {B : BlockDesign v k} {S : Fin v → Fin k → ZMod m}
    {L : CycleChain B l} (hallow : IsAllowableQCChain S L) (r : ZMod m)
    {i : Fin v} {j : Fin k} (hij : (i, j) ∈ repeatedBlockSet L) :
    (blockRowSet S L r i j).image (· + ((m / chainRepetition L : ℕ) : ZMod m)) =
      blockRowSet S L r i j :=
  div_chainRepetition_is_period_blockRowSet r hallow.isQCCycleChain
    (isAllowableQCChain_imp_periodOffset_ne hallow r) hij

/-- For an allowable QC cycle chain `L` and `(i, j) ∈ repeatedBlockSet L`, the subset period
`subsetPeriod m (blockRowSet S L r i j)` divides `m / chainRepetition L`. -/
theorem subsetPeriod_blockRowSet_dvd_of_allowable {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} {S : Fin v → Fin k → ZMod m} {L : CycleChain B l}
    (hallow : IsAllowableQCChain S L) (r : ZMod m) {i : Fin v} {j : Fin k}
    (hij : (i, j) ∈ repeatedBlockSet L) :
    subsetPeriod m (blockRowSet S L r i j) ∣ m / chainRepetition L :=
  subsetPeriod_blockRowSet_dvd r hallow.isQCCycleChain
    (isAllowableQCChain_imp_periodOffset_ne hallow r) hij

/-- Every translational period `s` of a cycle chain `L` is divisible by `minChainPeriod L`. -/
theorem minChainPeriod_dvd_of_isChainPeriod {v k l s : ℕ} [NeZero l]
    {B : BlockDesign v k} {L : CycleChain B l} (hs : IsChainPeriod L s) :
    minChainPeriod L ∣ s := by
  let e := minChainPeriod L
  have he : IsChainPeriod L e := minChainPeriod_spec L
  have he' := (isChainPeriod_iff L e).mp he
  have hs' := (isChainPeriod_iff L s).mp hs
  let q := s / e
  let rem := s % e
  have hdiv : e * q + rem = s := Nat.div_add_mod s e
  have hrem_lt : rem < e := Nat.mod_lt s he'.1
  by_cases hrem0 : rem = 0
  · exact Nat.dvd_of_mod_eq_zero hrem0
  · exfalso
    have hrem_per : IsChainPeriod L rem := by
      rw [isChainPeriod_iff]
      refine ⟨Nat.pos_of_ne_zero hrem0, fun t ↦ ?_⟩
      have hcast : (t + (rem : ZMod l)) + ((q * e : ℕ) : ZMod l) = t + (s : ZMod l) := by
        have hs'' : ((e * q + rem : ℕ) : ZMod l) = (s : ZMod l) := congr_arg Nat.cast hdiv
        push_cast at hs'' ⊢
        linear_combination hs''
      have hq := isChainPeriod_nsmul he q (t + (rem : ZMod l))
      rw [hcast] at hq
      exact ⟨hq.1.symm.trans (hs'.2 t).1, hq.2.symm.trans (hs'.2 t).2⟩
    exact Nat.not_le.mpr hrem_lt (minChainPeriod_le_of_isChainPeriod hrem_per)

end AllowabilityPeriodBridge

/-! ### Chirality, Walk Rotation, and Dihedral Invariance of Allowability -/

section ChiralityAndWalkRotation

/-- No cycle chain can equal any cyclic rotation of its own reversal. -/
theorem no_rotate_reverse_eq_self {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) (s : ZMod l) :
    L ≠ rotateChain (reverseChain L) s := by
  intro h
  have hrow : ∀ t : ZMod l, L.rowIdx t = L.rowIdx (-(t + s)) := fun t ↦ by
    have ht := congr_arg (fun C : CycleChain B l ↦ C.rowIdx t) h
    simpa only [rotateChain_rowIdx, reverseChain_rowIdx] using ht
  have hcol : ∀ t : ZMod l, L.colIdx t = L.colIdx (-(t + s) - 1) := fun t ↦ by
    have ht := congr_arg (fun C : CycleChain B l ↦ C.colIdx t) h
    simpa only [rotateChain_colIdx, reverseChain_colIdx] using ht
  rcases Nat.even_or_odd s.val with ⟨a, ha⟩ | ⟨a, ha⟩
  · have hs : s = 2 * (a : ZMod l) := by
      rw [← ZMod.natCast_zmod_val s, ha, Nat.cast_add, two_mul]
    let t₀ : ZMod l := -(a : ZMod l)
    have hidx : -(t₀ + s) - 1 = t₀ - 1 := by
      dsimp only [t₀]
      rw [hs]
      ring
    have hceq := hcol t₀
    rw [hidx] at hceq
    exact L.col_ne_next (t₀ - 1) (by simpa only [sub_add_cancel] using hceq.symm)
  · have hs : s = 2 * (a : ZMod l) + 1 := by
      rw [← ZMod.natCast_zmod_val s, ha, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one]
    let t₀ : ZMod l := -((a + 1 : ℕ) : ZMod l)
    have hidx : -(t₀ + s) = t₀ + 1 := by
      dsimp only [t₀]
      rw [hs, Nat.cast_add, Nat.cast_one]
      ring
    have hreq := hrow t₀
    rw [hidx] at hreq
    exact L.row_ne_next t₀ hreq

/-- Indexing vertices along a rotated simple cycle walk `c.rotate v hv` starting from index `idx`
with `c.getVert idx = v`. -/
theorem getVert_rotate_of_isCycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {c : G.Walk u u} (hc : c.IsCycle) {idx : ℕ} (hidx_lt : idx < c.length)
    (hidx : c.getVert idx = v) (hv : v ∈ c.support) {i : ℕ} (hi : i < c.length) :
    (c.rotate v hv).getVert i = c.getVert ((idx + i) % c.length) := by
  set p := c.takeUntil v hv
  set q := c.dropUntil v hv
  have hspec : p.append q = c := c.take_spec hv
  have hp_len : p.length = idx := by
    have hle : p.length ≤ c.length := c.length_takeUntil_le_length hv
    have hlt : p.length < c.length := by
      by_contra hge
      have heq : p.length = c.length := Nat.le_antisymm hle (Nat.not_lt.mp hge)
      have hv0 : c.getVert 0 = v := by
        rw [c.getVert_zero, ← c.getVert_length, ← heq, c.getVert_length_takeUntil hv]
      have hp0 : (0 : ℕ) = p.length :=
        (c.getVert_le_length_takeUntil_eq_iff hv (Nat.zero_le _)).mp hv0
      have h3 : 3 ≤ c.length := hc.three_le_length
      omega
    exact hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega)
      ((c.getVert_length_takeUntil hv).trans hidx.symm)
  have hp_len' : (c.takeUntil v hv).length = idx := hp_len
  have hlen_sum : idx + q.length = c.length := by
    have := congr_arg SimpleGraph.Walk.length hspec
    simpa only [SimpleGraph.Walk.length_append, hp_len] using this
  have hrot_def : c.rotate v hv = q.append p := rfl
  rw [hrot_def, SimpleGraph.Walk.getVert_append]
  split_ifs with hiq
  · have hsum_lt : idx + i < c.length := by omega
    rw [Nat.mod_eq_of_lt hsum_lt]
    have happ : (p.append q).getVert (idx + i) = q.getVert i := by
      rw [SimpleGraph.Walk.getVert_append, hp_len]
      have hnot : ¬ (idx + i < idx) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hspec] at happ
    exact happ.symm
  · have hmod : (idx + i) % c.length = i - q.length := by
      have hge : c.length ≤ idx + i := by omega
      have hlt2 : idx + i < 2 * c.length := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hmod]
    exact c.getVert_takeUntil hv (by omega)

private theorem qcRowTrace_add_l {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} {S : Fin v → Fin k → ZMod m} {L : CycleChain B l}
    (hqc : IsQCCycleChain S L) (r : ZMod m) (t : ℕ) :
    qcRowTrace S L r (t + l) = qcRowTrace S L r t := by
  rw [← chainRowOffset_eq_qcRowTrace, ← chainRowOffset_eq_qcRowTrace]
  exact chainRowOffset_add_l hqc r t

private theorem qcColTrace_eq_qcRowTrace_sub {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (r : ZMod m) (t : ℕ) :
    qcColTrace S L r t =
      qcRowTrace S L r t - S (L.rowIdx (t : ZMod l)) (L.colIdx (t : ZMod l)) := by
  rw [qcColTrace_eq, qcRowTrace_eq]
  ring

private theorem qcRowTrace_mod_l {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} {S : Fin v → Fin k → ZMod m} {L : CycleChain B l}
    (hqc : IsQCCycleChain S L) (r : ZMod m) (t : ℕ) :
    qcRowTrace S L r t = qcRowTrace S L r (t % l) := by
  have hadd : ∀ q rem : ℕ, qcRowTrace S L r (rem + l * q) = qcRowTrace S L r rem := by
    intro q
    induction q with
    | zero => intro rem; simp
    | succ q ih =>
      intro rem
      rw [Nat.mul_succ, ← add_assoc, qcRowTrace_add_l hqc, ih]
  conv_lhs => rw [← Nat.mod_add_div t l]
  exact hadd (t / l) (t % l)

private theorem qcColTrace_mod_l {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} {S : Fin v → Fin k → ZMod m} {L : CycleChain B l}
    (hqc : IsQCCycleChain S L) (r : ZMod m) (t : ℕ) :
    qcColTrace S L r t = qcColTrace S L r (t % l) := by
  rw [qcColTrace_eq_qcRowTrace_sub, qcColTrace_eq_qcRowTrace_sub, qcRowTrace_mod_l hqc r t,
    ZMod.natCast_mod]

private theorem qcRowTrace_rotateChain {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (s : ZMod l) (r : ZMod m) (u : ℕ) :
    qcRowTrace S (rotateChain L s) (qcRowTrace S L r s.val) u =
      qcRowTrace S L r (s.val + u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hcast : (u : ZMod l) + s = ((s.val + u : ℕ) : ZMod l) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, add_comm]
    have hcast1 : ((u : ZMod l) + 1) + s = ((s.val + u : ℕ) : ZMod l) + 1 := by
      rw [add_right_comm, hcast]
    rw [qcRowTrace_succ, ← Nat.add_assoc, qcRowTrace_succ, ih]
    simp only [rotateChain_rowIdx, rotateChain_colIdx, hcast, hcast1]

private theorem qcColTrace_rotateChain {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (s : ZMod l) (r : ZMod m) (u : ℕ) :
    qcColTrace S (rotateChain L s) (qcRowTrace S L r s.val) u =
      qcColTrace S L r (s.val + u) := by
  have hcast : (u : ZMod l) + s = ((s.val + u : ℕ) : ZMod l) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, add_comm]
  rw [qcColTrace_eq_qcRowTrace_sub, qcColTrace_eq_qcRowTrace_sub, qcRowTrace_rotateChain]
  simp only [rotateChain_rowIdx, rotateChain_colIdx, hcast]

private theorem qcRowTrace_reverseChain {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} {S : Fin v → Fin k → ZMod m} {L : CycleChain B l}
    (hqc : IsQCCycleChain S L) (r : ZMod m) {t : ℕ} (ht : t ≤ l) :
    qcRowTrace S (reverseChain L) r t = qcRowTrace S L r (l - t) := by
  induction t with
  | zero => simp [qcRowTrace_l_eq_self S L hqc r]
  | succ t ih =>
    have hstep : l - t = (l - (t + 1)) + 1 := by omega
    have hsucc := qcRowTrace_succ S L r (l - (t + 1))
    rw [← hstep, ← ih (Nat.le_of_succ_le ht)] at hsucc
    have hcast_col : ((l - (t + 1) : ℕ) : ZMod l) = -(t : ZMod l) - 1 := by
      have hsum : ((l - (t + 1) + t + 1 : ℕ) : ZMod l) = (l : ZMod l) := by
        congr 1; omega
      rw [ZMod.natCast_self] at hsum
      push_cast at hsum
      linear_combination hsum
    have hcast_next : -((t : ZMod l) + 1) = -(t : ZMod l) - 1 := by abel
    have hcast_prev : -(t : ZMod l) - 1 + 1 = -(t : ZMod l) := by abel
    rw [qcRowTrace_succ, hsucc]
    simp only [reverseChain_rowIdx, reverseChain_colIdx, hcast_col, hcast_next, hcast_prev]
    ring

private theorem qcColTrace_reverseChain {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} {S : Fin v → Fin k → ZMod m} {L : CycleChain B l}
    (hqc : IsQCCycleChain S L) (r : ZMod m) {t : ℕ} (ht : t < l) :
    qcColTrace S (reverseChain L) r t = qcColTrace S L r (l - 1 - t) := by
  have hcast_col : ((l - 1 - t : ℕ) : ZMod l) = -(t : ZMod l) - 1 := by
    have hsum : ((l - 1 - t + t + 1 : ℕ) : ZMod l) = (l : ZMod l) := by
      congr 1; omega
    rw [ZMod.natCast_self] at hsum
    push_cast at hsum
    linear_combination hsum
  have hcast_next : -((t : ZMod l) + 1) = -(t : ZMod l) - 1 := by abel
  have hsucc : qcRowTrace S (reverseChain L) r (t + 1) =
      qcRowTrace S (reverseChain L) r t +
        (S ((reverseChain L).rowIdx ((t : ZMod l) + 1)) ((reverseChain L).colIdx (t : ZMod l)) -
          S ((reverseChain L).rowIdx (t : ZMod l)) ((reverseChain L).colIdx (t : ZMod l))) :=
    qcRowTrace_succ S (reverseChain L) r t
  have hcol : qcColTrace S (reverseChain L) r t =
      qcRowTrace S (reverseChain L) r (t + 1) -
        S ((reverseChain L).rowIdx ((t : ZMod l) + 1))
          ((reverseChain L).colIdx (t : ZMod l)) := by
    rw [qcColTrace_eq_qcRowTrace_sub, hsucc]
    ring
  rw [hcol, qcRowTrace_reverseChain hqc r ht, show l - (t + 1) = l - 1 - t by omega,
    qcColTrace_eq_qcRowTrace_sub, reverseChain_rowIdx, reverseChain_colIdx, hcast_next, hcast_col]

private theorem qcChainWalk_rotate_eq {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (hallow : IsAllowableQCChain S L) (r : ZMod m) (s : ZMod l) :
    let hqc := hallow.isQCCycleChain
    let hqc' : IsQCCycleChain S (rotateChain L s) :=
      isQCCycleChain_of_isomorphic ((isomorphicChains_iff _ _).mpr ⟨s, Or.inl rfl⟩) hqc
    let r' := qcRowTrace S L r s.val
    let u : (Fin k × ZMod m) ⊕ (Fin v × ZMod m) := .inr ((rotateChain L s).rowIdx 0, r')
    ∃ hu : u ∈ (qcChainWalk S L hqc r).support,
      (qcChainWalk S L hqc r).rotate u hu = qcChainWalk S (rotateChain L s) hqc' r' := by
  intro hqc hqc' r' u
  let w := qcChainWalk S L hqc r
  have hc : w.IsCycle := qcChainWalk_isCycle_of_isAllowableQCChain S L hallow r
  have hslt : s.val < l := s.val_lt
  have hidx_lt : 2 * s.val < w.length := by rw [qcChainWalk_length]; omega
  have hidx : w.getVert (2 * s.val) = u := by
    change (qcChainWalk S L hqc r).getVert (2 * s.val) = u
    rw [qcChainWalk_getVert_even S L hqc r hslt, ZMod.natCast_zmod_val]
    simp only [u, rotateChain_rowIdx, zero_add]
    rfl
  have hu : u ∈ w.support := hidx ▸ w.getVert_mem_support (2 * s.val)
  refine ⟨hu, SimpleGraph.Walk.ext_getVert_le_length ?_ fun i hi ↦ ?_⟩
  · rw [SimpleGraph.Walk.length_rotate, qcChainWalk_length, qcChainWalk_length]
  · rw [SimpleGraph.Walk.length_rotate, qcChainWalk_length] at hi
    rcases eq_or_lt_of_le hi with rfl | hilt
    · change (w.rotate u hu).getVert (2 * l) = _
      have hlen1 : (w.rotate u hu).length = 2 * l := by
        rw [SimpleGraph.Walk.length_rotate, qcChainWalk_length]
      have hlen2 : (qcChainWalk S (rotateChain L s) hqc' r').length = 2 * l :=
        qcChainWalk_length _ _ _ _
      rw [← hlen1, SimpleGraph.Walk.getVert_length, hlen1, ← hlen2,
        SimpleGraph.Walk.getVert_length]
    · have hw_len : w.length = 2 * l := qcChainWalk_length _ _ _ _
      rw [getVert_rotate_of_isCycle hc hidx_lt hidx hu (by omega), hw_len]
      rcases Nat.even_or_odd i with ⟨t, ht⟩ | ⟨t, ht⟩
      · subst ht
        rw [← two_mul]
        have htl : t < l := by omega
        have hmod : (2 * s.val + 2 * t) % (2 * l) = 2 * ((s.val + t) % l) := by
          rw [← Nat.mul_add, Nat.mul_mod_mul_left]
        rw [hmod, qcChainWalk_getVert_even S L hqc r (Nat.mod_lt _ (NeZero.pos l)),
          qcChainWalk_getVert_even S (rotateChain L s) hqc' r' htl,
          ← qcRowTrace_mod_l hqc r (s.val + t), qcRowTrace_rotateChain,
          rotateChain_rowIdx, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, add_comm]
      · subst ht
        have htl : t < l := by omega
        have hmod : (2 * s.val + (2 * t + 1)) % (2 * l) = 2 * ((s.val + t) % l) + 1 := by
          have hdiv := Nat.div_add_mod (s.val + t) l
          have hlt_rem : 2 * ((s.val + t) % l) + 1 < 2 * l := by
            have := Nat.mod_lt (s.val + t) (NeZero.pos l); omega
          have hmul : 2 * s.val + (2 * t + 1) =
              (2 * ((s.val + t) % l) + 1) + (2 * l) * ((s.val + t) / l) := by
            calc 2 * s.val + (2 * t + 1)
                = 2 * (l * ((s.val + t) / l) + (s.val + t) % l) + 1 := by rw [hdiv]; ring
              _ = (2 * ((s.val + t) % l) + 1) + (2 * l) * ((s.val + t) / l) := by ring
          rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_rem]
        rw [hmod, qcChainWalk_getVert_odd S L hqc r (Nat.mod_lt _ (NeZero.pos l)),
          qcChainWalk_getVert_odd S (rotateChain L s) hqc' r' htl,
          ← qcColTrace_mod_l hqc r (s.val + t), qcColTrace_rotateChain,
          rotateChain_colIdx, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, add_comm]

private theorem qcChainWalk_reverse_eq {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (hqc : IsQCCycleChain S L) (r : ZMod m) :
    let hqc' : IsQCCycleChain S (reverseChain L) :=
      isQCCycleChain_of_isomorphic ((isomorphicChains_iff _ _).mpr ⟨0, Or.inr (by simp)⟩) hqc
    let hrow : (reverseChain L).rowIdx 0 = L.rowIdx 0 := by simp [reverseChain_rowIdx]
    let hbase : Sum.inr ((reverseChain L).rowIdx 0, r) = Sum.inr (L.rowIdx 0, r) :=
      congrArg Sum.inr (Prod.ext hrow rfl)
    (qcChainWalk S L hqc r).reverse =
      (qcChainWalk S (reverseChain L) hqc' r).copy hbase hbase := by
  intro hqc' hrow hbase
  let w := qcChainWalk S L hqc r
  refine walk_eq_copy_of_getVert ?_ fun i hi ↦ ?_
  · rw [SimpleGraph.Walk.length_reverse, qcChainWalk_length, qcChainWalk_length]
  · rw [SimpleGraph.Walk.length_reverse, qcChainWalk_length] at hi
    rw [SimpleGraph.Walk.getVert_reverse, qcChainWalk_length]
    rcases eq_or_lt_of_le hi with rfl | hilt
    · rw [Nat.sub_self, SimpleGraph.Walk.getVert_zero]
      have hlen2 : (qcChainWalk S (reverseChain L) hqc' r).length = 2 * l :=
        qcChainWalk_length _ _ _ _
      rw [← hlen2, SimpleGraph.Walk.getVert_length]
      exact hbase.symm
    · rcases Nat.even_or_odd i with ⟨t, ht⟩ | ⟨t, ht⟩
      · subst ht
        rw [← two_mul]
        have htl : t < l := by omega
        rcases Nat.eq_zero_or_pos t with rfl | htpos
        · simp only [Nat.mul_zero, Nat.sub_zero]
          have hlen_w : w.length = 2 * l := qcChainWalk_length _ _ _ _
          rw [← hlen_w, SimpleGraph.Walk.getVert_length, qcChainWalk_getVert_even _ _ _ _ htl]
          simp only [Nat.cast_zero, qcRowTrace_zero]
          exact hbase.symm
        · have hsub : 2 * l - 2 * t = 2 * (l - t) := by omega
          have hlt_lt : l - t < l := by omega
          have hcast : ((l - t : ℕ) : ZMod l) = -(t : ZMod l) := by
            have hsum : ((l - t + t : ℕ) : ZMod l) = (l : ZMod l) := by congr 1; omega
            rw [ZMod.natCast_self] at hsum
            push_cast at hsum
            linear_combination hsum
          rw [hsub, qcChainWalk_getVert_even S L hqc r hlt_lt,
            qcChainWalk_getVert_even S (reverseChain L) hqc' r htl,
            qcRowTrace_reverseChain hqc r htl.le, reverseChain_rowIdx, hcast]
      · subst ht
        have htl : t < l := by omega
        have hsub : 2 * l - (2 * t + 1) = 2 * (l - 1 - t) + 1 := by omega
        have hlt_lt : l - 1 - t < l := by omega
        have hcast : ((l - 1 - t : ℕ) : ZMod l) = -(t : ZMod l) - 1 := by
          have hsum : ((l - 1 - t + t + 1 : ℕ) : ZMod l) = (l : ZMod l) := by congr 1; omega
          rw [ZMod.natCast_self] at hsum
          push_cast at hsum
          linear_combination hsum
        rw [hsub, qcChainWalk_getVert_odd S L hqc r hlt_lt,
          qcChainWalk_getVert_odd S (reverseChain L) hqc' r htl,
          qcColTrace_reverseChain hqc r htl, reverseChain_colIdx, hcast]

/-- Rotating a cycle chain preserves QC allowability. -/
theorem isAllowableQCChain_rotateChain {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (hallow : IsAllowableQCChain S L) (s : ZMod l) :
    IsAllowableQCChain S (rotateChain L s) := by
  have hqc := hallow.isQCCycleChain
  have hqc' : IsQCCycleChain S (rotateChain L s) :=
    isQCCycleChain_of_isomorphic ((isomorphicChains_iff _ _).mpr ⟨s, Or.inl rfl⟩) hqc
  obtain ⟨hu, hrot⟩ := qcChainWalk_rotate_eq S L hallow 0 s
  have hcyc : (qcChainWalk S L hqc 0).IsCycle :=
    qcChainWalk_isCycle_of_isAllowableQCChain S L hallow 0
  have hcyc' : (qcChainWalk S (rotateChain L s) hqc' (qcRowTrace S L 0 s.val)).IsCycle := by
    rw [← hrot]
    exact hcyc.rotate hu
  exact isAllowableQCChain_of_qcChainWalk_isCycle S (rotateChain L s) hqc' _ hcyc'

/-- Reversing a cycle chain preserves QC allowability. -/
theorem isAllowableQCChain_reverseChain {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (hallow : IsAllowableQCChain S L) :
    IsAllowableQCChain S (reverseChain L) := by
  have hqc := hallow.isQCCycleChain
  have hqc' : IsQCCycleChain S (reverseChain L) :=
    isQCCycleChain_of_isomorphic ((isomorphicChains_iff _ _).mpr ⟨0, Or.inr (by simp)⟩) hqc
  have hrow : (reverseChain L).rowIdx 0 = L.rowIdx 0 := by simp [reverseChain_rowIdx]
  have hbase : (Sum.inr ((reverseChain L).rowIdx 0, (0 : ZMod m)) :
      (Fin k × ZMod m) ⊕ (Fin v × ZMod m)) = Sum.inr (L.rowIdx 0, 0) :=
    congrArg Sum.inr (Prod.ext hrow rfl)
  have hrev := qcChainWalk_reverse_eq S L hqc 0
  have hcyc : (qcChainWalk S L hqc 0).IsCycle :=
    qcChainWalk_isCycle_of_isAllowableQCChain S L hallow 0
  have hcyc_copy : ((qcChainWalk S (reverseChain L) hqc' 0).copy hbase hbase).IsCycle := by
    rw [← hrev]
    exact hcyc.reverse
  have hcyc' : (qcChainWalk S (reverseChain L) hqc' 0).IsCycle :=
    (SimpleGraph.Walk.isCycle_copy _ hbase).mp hcyc_copy
  exact isAllowableQCChain_of_qcChainWalk_isCycle S (reverseChain L) hqc' 0 hcyc'

/-- Isomorphic cycle chains preserve QC allowability. -/
theorem isAllowableQCChain_of_isomorphic {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) {L₁ L₂ : CycleChain B l}
    (hiso : IsomorphicChains L₁ L₂) (hallow : IsAllowableQCChain S L₂) :
    IsAllowableQCChain S L₁ := by
  rcases (isomorphicChains_iff L₁ L₂).mp hiso with ⟨s, rfl | rfl⟩
  · exact isAllowableQCChain_rotateChain S L₂ hallow s
  · exact isAllowableQCChain_rotateChain S (reverseChain L₂)
      (isAllowableQCChain_reverseChain S L₂ hallow) s

end ChiralityAndWalkRotation

/-! ### `SimpleCycle` Map and Cycle Orbit Correspondence -/

section SimpleCycleOrbit

/-- The unoriented simple cycle of length `2 * l` in
`PaperLib.InformationTheory.tannerGraph (qcParityCheckMatrix m B S)` induced by an allowable QC
cycle chain `L` and initial row offset `r : ZMod m`. -/
noncomputable def qcChainCycle {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (hallow : IsAllowableQCChain S L) (r : ZMod m) :
    SimpleCycle (PaperLib.InformationTheory.tannerGraph (qcParityCheckMatrix m B S)) :=
  SimpleCycle.ofWalk (qcChainWalk S L hallow.isQCCycleChain r)
    (qcChainWalk_isCycle_of_isAllowableQCChain S L hallow r)

/-- Definitional expansion of `qcChainCycle`. -/
theorem qcChainCycle_def {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (hallow : IsAllowableQCChain S L) (r : ZMod m) :
    qcChainCycle S L hallow r =
      SimpleCycle.ofWalk (qcChainWalk S L hallow.isQCCycleChain r)
        (qcChainWalk_isCycle_of_isAllowableQCChain S L hallow r) := by
  rfl

/-- Every cycle `qcChainCycle S L hallow r` has length `2 * l`. -/
@[simp]
theorem qcChainCycle_length {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (hallow : IsAllowableQCChain S L) (r : ZMod m) :
    (qcChainCycle S L hallow r).length = 2 * l := by
  rw [qcChainCycle_def, SimpleCycle.length_ofWalk, qcChainWalk_length]

/-- Rotating an allowable chain `L` by `s` and advancing the initial offset to
`qcRowTrace S L r s.val` produces the same unoriented simple cycle. -/
theorem qcChainCycle_rotateChain {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (hallow : IsAllowableQCChain S L) (r : ZMod m) (s : ZMod l) :
    qcChainCycle S (rotateChain L s) (isAllowableQCChain_rotateChain S L hallow s)
      (qcRowTrace S L r s.val) = qcChainCycle S L hallow r := by
  obtain ⟨hu, hrot⟩ := qcChainWalk_rotate_eq S L hallow r s
  have hcyc := qcChainWalk_isCycle_of_isAllowableQCChain S L hallow r
  have hrot_cyc : ((qcChainWalk S L hallow.isQCCycleChain r).rotate _ hu).IsCycle :=
    hcyc.rotate hu
  have heq_walk : SimpleCycle.ofWalk (qcChainWalk S (rotateChain L s)
        (isAllowableQCChain_rotateChain S L hallow s).isQCCycleChain (qcRowTrace S L r s.val))
        (qcChainWalk_isCycle_of_isAllowableQCChain S (rotateChain L s)
          (isAllowableQCChain_rotateChain S L hallow s) (qcRowTrace S L r s.val)) =
      SimpleCycle.ofWalk ((qcChainWalk S L hallow.isQCCycleChain r).rotate _ hu) hrot_cyc := by
    refine SimpleCycle.ext ?_
    ext e
    simp only [SimpleCycle.mem_edges_ofWalk_iff]
    rw [hrot]
  rw [qcChainCycle_def, qcChainCycle_def, heq_walk, SimpleCycle.ofWalk_rotate]

/-- Reversing an allowable chain `L` with the same initial offset `r` produces the same unoriented
simple cycle. -/
theorem qcChainCycle_reverseChain {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (hallow : IsAllowableQCChain S L) (r : ZMod m) :
    qcChainCycle S (reverseChain L) (isAllowableQCChain_reverseChain S L hallow) r =
      qcChainCycle S L hallow r := by
  have hrev := qcChainWalk_reverse_eq S L hallow.isQCCycleChain r
  have hcyc := qcChainWalk_isCycle_of_isAllowableQCChain S L hallow r
  have heq_walk : SimpleCycle.ofWalk (qcChainWalk S (reverseChain L)
        (isAllowableQCChain_reverseChain S L hallow).isQCCycleChain r)
        (qcChainWalk_isCycle_of_isAllowableQCChain S (reverseChain L)
          (isAllowableQCChain_reverseChain S L hallow) r) =
      SimpleCycle.ofWalk (qcChainWalk S L hallow.isQCCycleChain r).reverse hcyc.reverse := by
    refine SimpleCycle.ext ?_
    ext e
    simp only [SimpleCycle.mem_edges_ofWalk_iff]
    rw [hrev, SimpleGraph.Walk.edges_copy]
  rw [qcChainCycle_def, qcChainCycle_def, heq_walk, SimpleCycle.ofWalk_reverse]

private theorem qcChainCycle_eq_extract {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} {S : Fin v → Fin k → ZMod m}
    {L₁ L₂ : CycleChain B l} {h₁ : IsAllowableQCChain S L₁} {h₂ : IsAllowableQCChain S L₂}
    {r₁ r₂ : ZMod m} (heq : qcChainCycle S L₁ h₁ r₁ = qcChainCycle S L₂ h₂ r₂) :
    ∃ a < l,
      (L₂ = rotateChain L₁ (a : ZMod l) ∧ r₂ = qcRowTrace S L₁ r₁ a) ∨
      L₂ = rotateChain (reverseChain L₁) (-(a : ZMod l)) := by
  let w₁ := qcChainWalk S L₁ h₁.isQCCycleChain r₁
  let w₂ := qcChainWalk S L₂ h₂.isQCCycleChain r₂
  let u₂ : (Fin k × ZMod m) ⊕ (Fin v × ZMod m) := .inr (L₂.rowIdx 0, r₂)
  have hc₁ : w₁.IsCycle := qcChainWalk_isCycle_of_isAllowableQCChain S L₁ h₁ r₁
  have hc₂ : w₂.IsCycle := qcChainWalk_isCycle_of_isAllowableQCChain S L₂ h₂ r₂
  rw [qcChainCycle_def, qcChainCycle_def, SimpleCycle.ofWalk_eq_ofWalk_iff] at heq
  obtain ⟨hw, hdir⟩ := heq
  have hex : ∃ idx < 2 * l, w₁.getVert idx = u₂ := by
    obtain ⟨idx, hidx, hle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw
    rw [qcChainWalk_length] at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · refine ⟨0, Nat.mul_pos (by decide) (NeZero.pos l), ?_⟩
      rw [w₁.getVert_zero, ← w₁.getVert_length]
      simpa only [w₁, qcChainWalk_length] using hidx
    · exact ⟨idx, hlt, hidx⟩
  obtain ⟨idx, hidx_lt, hidx⟩ := hex
  have heven : Even idx := by
    rcases Nat.even_or_odd idx with hev | ⟨a, rfl⟩
    · exact hev
    · exfalso
      have ha : a < l := by omega
      rw [qcChainWalk_getVert_odd S L₁ h₁.isQCCycleChain r₁ ha] at hidx
      exact Sum.inl_ne_inr hidx
  obtain ⟨a, ha_eq⟩ := heven
  have ha_lt : a < l := by omega
  have hidx_eq : idx = 2 * a := by omega
  subst hidx_eq
  have hbase : L₁.rowIdx (a : ZMod l) = L₂.rowIdx 0 ∧ qcRowTrace S L₁ r₁ a = r₂ := by
    rw [qcChainWalk_getVert_even S L₁ h₁.isQCCycleChain r₁ ha_lt] at hidx
    have hprod := Sum.inr.inj hidx
    exact ⟨congr_arg Prod.fst hprod, congr_arg Prod.snd hprod⟩
  refine ⟨a, ha_lt, ?_⟩
  rcases hdir with hrot | hrev
  · left
    refine ⟨?_, hbase.2.symm⟩
    ext z
    · obtain ⟨t, ht, rfl⟩ : ∃ t < l, (t : ZMod l) = z :=
        ⟨z.val, z.val_lt, ZMod.natCast_zmod_val z⟩
      have hget := congr_arg (fun w ↦ w.getVert (2 * t)) hrot
      rw [getVert_rotate_of_isCycle hc₁ (by rw [qcChainWalk_length]; omega) hidx hw
        (by rw [qcChainWalk_length]; omega), qcChainWalk_length] at hget
      have hmod : (2 * a + 2 * t) % (2 * l) = 2 * ((a + t) % l) := by
        rw [← Nat.mul_add, Nat.mul_mod_mul_left]
      rw [hmod, qcChainWalk_getVert_even S L₂ h₂.isQCCycleChain r₂ ht,
        qcChainWalk_getVert_even S L₁ h₁.isQCCycleChain r₁ (Nat.mod_lt _ (NeZero.pos l))] at hget
      have hfst := congr_arg (fun x ↦ Fin.val (Prod.fst x)) (Sum.inr.inj hget)
      rw [rotateChain_rowIdx, add_comm (t : ZMod l) (a : ZMod l)]
      simpa only [ZMod.natCast_mod, Nat.cast_add] using hfst
    · obtain ⟨t, ht, rfl⟩ : ∃ t < l, (t : ZMod l) = z :=
        ⟨z.val, z.val_lt, ZMod.natCast_zmod_val z⟩
      have hget := congr_arg (fun w ↦ w.getVert (2 * t + 1)) hrot
      rw [getVert_rotate_of_isCycle hc₁ (by rw [qcChainWalk_length]; omega) hidx hw
        (by rw [qcChainWalk_length]; omega), qcChainWalk_length] at hget
      have hmod : (2 * a + (2 * t + 1)) % (2 * l) = 2 * ((a + t) % l) + 1 := by
        have hdiv := Nat.div_add_mod (a + t) l
        have hlt_rem : 2 * ((a + t) % l) + 1 < 2 * l := by
          have := Nat.mod_lt (a + t) (NeZero.pos l); omega
        have hmul : 2 * a + (2 * t + 1) =
            (2 * ((a + t) % l) + 1) + (2 * l) * ((a + t) / l) := by
          calc 2 * a + (2 * t + 1)
              = 2 * (l * ((a + t) / l) + (a + t) % l) + 1 := by rw [hdiv]; ring
            _ = (2 * ((a + t) % l) + 1) + (2 * l) * ((a + t) / l) := by ring
        rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_rem]
      rw [hmod, qcChainWalk_getVert_odd S L₂ h₂.isQCCycleChain r₂ ht,
        qcChainWalk_getVert_odd S L₁ h₁.isQCCycleChain r₁ (Nat.mod_lt _ (NeZero.pos l))] at hget
      have hfst := congr_arg (fun x ↦ Fin.val (Prod.fst x)) (Sum.inl.inj hget)
      rw [rotateChain_colIdx, add_comm (t : ZMod l) (a : ZMod l)]
      simpa only [ZMod.natCast_mod, Nat.cast_add] using hfst
  · right
    ext z
    · obtain ⟨t, ht, rfl⟩ : ∃ t < l, (t : ZMod l) = z :=
        ⟨z.val, z.val_lt, ZMod.natCast_zmod_val z⟩
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · have h0 : L₂.rowIdx 0 = L₁.rowIdx (a : ZMod l) := hbase.1.symm
        simpa only [Nat.cast_zero, rotateChain_rowIdx, reverseChain_rowIdx, zero_add, neg_neg]
          using congr_arg Fin.val h0
      · have hget := congr_arg (fun w ↦ w.getVert (2 * t)) hrev
        rw [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.length_rotate, qcChainWalk_length,
          getVert_rotate_of_isCycle hc₁ (by rw [qcChainWalk_length]; omega) hidx hw
            (by rw [qcChainWalk_length]; omega), qcChainWalk_length] at hget
        have hsub : 2 * l - 2 * t = 2 * (l - t) := by omega
        have hmod : (2 * a + (2 * l - 2 * t)) % (2 * l) = 2 * ((a + (l - t)) % l) := by
          rw [hsub, ← Nat.mul_add, Nat.mul_mod_mul_left]
        rw [hmod, qcChainWalk_getVert_even S L₂ h₂.isQCCycleChain r₂ ht,
          qcChainWalk_getVert_even S L₁ h₁.isQCCycleChain r₁
            (Nat.mod_lt _ (NeZero.pos l))] at hget
        have hcast : ((a + (l - t) : ℕ) : ZMod l) = -((t : ZMod l) + -(a : ZMod l)) := by
          have hsum : (l - t + t : ℕ) = l := by omega
          have hcast' : ((l - t : ℕ) : ZMod l) + (t : ZMod l) = 0 := by
            rw [← Nat.cast_add, hsum, ZMod.natCast_self]
          rw [Nat.cast_add]
          linear_combination hcast'
        have hfst := congr_arg (fun x ↦ Fin.val (Prod.fst x)) (Sum.inr.inj hget)
        simpa only [rotateChain_rowIdx, reverseChain_rowIdx, ZMod.natCast_mod, hcast] using hfst
    · obtain ⟨t, ht, rfl⟩ : ∃ t < l, (t : ZMod l) = z :=
        ⟨z.val, z.val_lt, ZMod.natCast_zmod_val z⟩
      have hget := congr_arg (fun w ↦ w.getVert (2 * t + 1)) hrev
      rw [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.length_rotate, qcChainWalk_length,
        getVert_rotate_of_isCycle hc₁ (by rw [qcChainWalk_length]; omega) hidx hw
          (by rw [qcChainWalk_length]; omega), qcChainWalk_length] at hget
      have hsub : 2 * l - (2 * t + 1) = 2 * (l - 1 - t) + 1 := by omega
      have hmod :
          (2 * a + (2 * l - (2 * t + 1))) % (2 * l) = 2 * ((a + (l - 1 - t)) % l) + 1 := by
        have hdiv := Nat.div_add_mod (a + (l - 1 - t)) l
        have hlt_rem : 2 * ((a + (l - 1 - t)) % l) + 1 < 2 * l := by
          have := Nat.mod_lt (a + (l - 1 - t)) (NeZero.pos l); omega
        have hmul : 2 * a + (2 * l - (2 * t + 1)) =
            (2 * ((a + (l - 1 - t)) % l) + 1) + (2 * l) * ((a + (l - 1 - t)) / l) := by
          calc 2 * a + (2 * l - (2 * t + 1))
              = 2 * (a + (l - 1 - t)) + 1 := by omega
            _ = 2 * (l * ((a + (l - 1 - t)) / l) + (a + (l - 1 - t)) % l) + 1 := by
                rw [hdiv]
            _ = (2 * ((a + (l - 1 - t)) % l) + 1) + (2 * l) * ((a + (l - 1 - t)) / l) := by ring
        rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_rem]
      rw [hmod, qcChainWalk_getVert_odd S L₂ h₂.isQCCycleChain r₂ ht,
        qcChainWalk_getVert_odd S L₁ h₁.isQCCycleChain r₁ (Nat.mod_lt _ (NeZero.pos l))] at hget
      have hcast : ((a + (l - 1 - t) : ℕ) : ZMod l) = -((t : ZMod l) + -(a : ZMod l)) - 1 := by
        have hsum : (l - 1 - t + t + 1 : ℕ) = l := by omega
        have hcast' : ((l - 1 - t + t + 1 : ℕ) : ZMod l) = 0 := by
          rw [hsum, ZMod.natCast_self]
        push_cast at hcast'
        rw [Nat.cast_add]
        linear_combination hcast'
      have hfst := congr_arg (fun x ↦ Fin.val (Prod.fst x)) (Sum.inl.inj hget)
      simpa only [rotateChain_colIdx, reverseChain_colIdx, ZMod.natCast_mod, hcast] using hfst

/-- Two initial offsets `r₁, r₂ : ZMod m` along an allowable QC cycle chain `L` yield the same
simple cycle if and only if they differ by a multiple
`d • chainRowOffset S L 0 (minChainPeriod L)` with `0 ≤ d < chainRepetition L`. -/
theorem qcChainCycle_eq_iff_coset {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (hallow : IsAllowableQCChain S L) (r₁ r₂ : ZMod m) :
    qcChainCycle S L hallow r₁ = qcChainCycle S L hallow r₂ ↔
      ∃ d < chainRepetition L, r₂ = r₁ + d • chainRowOffset S L 0 (minChainPeriod L) := by
  let e := minChainPeriod L
  let n := chainRepetition L
  have hne : n * e = l := by
    dsimp only [n]
    rw [chainRepetition_def]
    exact Nat.div_mul_cancel (minChainPeriod_dvd_l L)
  constructor
  · intro heq
    obtain ⟨a, ha_lt, ⟨hL_eq, hr₂⟩ | hL_rev⟩ := qcChainCycle_eq_extract heq
    · have hdvd : e ∣ a := by
        rcases Nat.eq_zero_or_pos a with rfl | hapos
        · exact dvd_zero e
        · apply minChainPeriod_dvd_of_isChainPeriod
          rw [isChainPeriod_iff]
          refine ⟨hapos, fun t ↦ ?_⟩
          have hr := congr_arg (fun C : CycleChain B l ↦ C.rowIdx t) hL_eq
          have hc := congr_arg (fun C : CycleChain B l ↦ C.colIdx t) hL_eq
          simp only [rotateChain_rowIdx, rotateChain_colIdx] at hr hc
          exact ⟨hr.symm, hc.symm⟩
      obtain ⟨d, hd_eq⟩ := hdvd
      have hd_lt : d < n := by
        have hlt' : e * d < n * e := by rwa [← hd_eq, hne]
        rw [mul_comm n e] at hlt'
        exact Nat.lt_of_mul_lt_mul_left hlt'
      refine ⟨d, hd_lt, ?_⟩
      rw [hr₂, ← chainRowOffset_eq_qcRowTrace, hd_eq, mul_comm e d, chainRowOffset_mul_period]
    · exact absurd hL_rev (no_rotate_reverse_eq_self L (-(a : ZMod l)))
  · rintro ⟨d, hd_lt, rfl⟩
    have hde_lt : d * e < l := by
      rw [← hne]
      exact Nat.mul_lt_mul_of_pos_right hd_lt (minChainPeriod_pos L)
    let s : ZMod l := ((d * e : ℕ) : ZMod l)
    have hs_val : s.val = d * e := ZMod.val_natCast_of_lt hde_lt
    have hL_rot : rotateChain L s = L := by
      ext z
      · simp only [rotateChain_rowIdx]
        exact congr_arg Fin.val (isChainPeriod_nsmul (minChainPeriod_spec L) d z).1
      · simp only [rotateChain_colIdx]
        exact congr_arg Fin.val (isChainPeriod_nsmul (minChainPeriod_spec L) d z).2
    have hcongr : ∀ {L' : CycleChain B l} (hL' : L' = L) (hallow' : IsAllowableQCChain S L')
        (r : ZMod m), qcChainCycle S L' hallow' r = qcChainCycle S L hallow r := by
      rintro L' rfl hallow' r
      rfl
    have hrot := qcChainCycle_rotateChain S L hallow r₁ s
    have hr_eq : qcRowTrace S L r₁ s.val = r₁ + d • chainRowOffset S L 0 e := by
      rw [hs_val, ← chainRowOffset_eq_qcRowTrace, chainRowOffset_mul_period]
    rw [hr_eq, hcongr hL_rot _ _] at hrot
    exact hrot.symm

/-- If two allowable QC cycle chains induce the same simple cycle in the Tanner graph, then they
are dihedrally isomorphic. -/
theorem qcChainCycle_eq_imp_isomorphic {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m)
    {L₁ L₂ : CycleChain B l} {h₁ : IsAllowableQCChain S L₁} {h₂ : IsAllowableQCChain S L₂}
    {r₁ r₂ : ZMod m} (heq : qcChainCycle S L₁ h₁ r₁ = qcChainCycle S L₂ h₂ r₂) :
    IsomorphicChains L₁ L₂ := by
  obtain ⟨a, _, ⟨hL, _⟩ | hL⟩ := qcChainCycle_eq_extract heq
  · exact isomorphicChains_comm.mp ((isomorphicChains_iff L₂ L₁).mpr ⟨(a : ZMod l), Or.inl hL⟩)
  · exact isomorphicChains_comm.mp ((isomorphicChains_iff L₂ L₁).mpr ⟨-(a : ZMod l), Or.inr hL⟩)

end SimpleCycleOrbit

/-! ### Cycle Orbit Set, Multiplicity Formula, and Global Count -/

section CycleMultiplicityTheorem

/-- The finite set of unoriented `2l`-cycles in
`PaperLib.InformationTheory.tannerGraph (qcParityCheckMatrix m B S)` associated with an allowable
QC cycle chain `L`. -/
noncomputable def cyclesOfChain {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (hallow : IsAllowableQCChain S L) :
    Finset (SimpleCycle (PaperLib.InformationTheory.tannerGraph (qcParityCheckMatrix m B S))) :=
  Finset.univ.image (qcChainCycle S L hallow)

/-- Definitional expansion of `cyclesOfChain`. -/
theorem cyclesOfChain_def {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (hallow : IsAllowableQCChain S L) :
    cyclesOfChain S L hallow = Finset.univ.image (qcChainCycle S L hallow) := by
  rfl

/-- Membership characterization for `cyclesOfChain`. -/
@[simp]
theorem mem_cyclesOfChain_iff {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (hallow : IsAllowableQCChain S L)
    (γ : SimpleCycle (PaperLib.InformationTheory.tannerGraph (qcParityCheckMatrix m B S))) :
    γ ∈ cyclesOfChain S L hallow ↔ ∃ r : ZMod m, qcChainCycle S L hallow r = γ := by
  rw [cyclesOfChain_def]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

/-- Every cycle in `cyclesOfChain S L hallow` has length `2 * l`. -/
theorem cyclesOfChain_subset_cyclesOfLength {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (hallow : IsAllowableQCChain S L) :
    cyclesOfChain S L hallow ⊆
      (PaperLib.InformationTheory.tannerGraph
        (qcParityCheckMatrix m B S)).cyclesOfLength (2 * l) := by
  intro γ hγ
  rw [mem_cyclesOfChain_iff] at hγ
  rcases hγ with ⟨r, rfl⟩
  rw [SimpleGraph.mem_cyclesOfLength]
  exact qcChainCycle_length S L hallow r

/-- Cycle multiplicity formula: each allowable `2l`-cycle chain `L` corresponds to
`m / chainRepetition L` distinct unoriented `2l`-cycles in the Tanner graph. -/
theorem card_cyclesOfChain_eq {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (hallow : IsAllowableQCChain S L) :
    (cyclesOfChain S L hallow).card = m / chainRepetition L := by
  let n := chainRepetition L
  have hn_pos : 0 < n := chainRepetition_pos L
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with hn1 | hn_gt
  · have hn1' : n = 1 := hn1.symm
    have hinj : Function.Injective (qcChainCycle S L hallow) := by
      intro r₁ r₂ heq
      obtain ⟨d, hd, rfl⟩ := (qcChainCycle_eq_iff_coset S L hallow r₁ r₂).mp heq
      have hd0 : d = 0 := by change d < n at hd; omega
      simp [hd0]
    rw [cyclesOfChain_def, Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card,
      show chainRepetition L = 1 from hn1', Nat.div_one]
  · let e := minChainPeriod L
    let s₀ := chainRowOffset S L 0 e
    have hs0_ne : s₀ ≠ 0 := by
      have hne := isAllowableQCChain_imp_periodOffset_ne hallow 0 1 le_rfl hn_gt
      rwa [one_mul, chainRowOffset_zero] at hne
    have hs1 : 1 ≤ s₀.val := by
      by_contra h0
      have hv0 : s₀.val = 0 := by omega
      exact hs0_ne (by rw [← ZMod.natCast_zmod_val s₀, hv0, Nat.cast_zero])
    have hsle : s₀.val ≤ m := (ZMod.val_lt s₀).le
    have hn_dvd_m : n ∣ m := chainRepetition_dvd_m_of_allowable hallow
    let q := m / n
    have hnq : n * q = m := Nat.mul_div_cancel' hn_dvd_m
    have hn0 : n • s₀ = 0 := (nsmul_periodOffset_eq_zero_iff_of_allowable hallow n).mpr dvd_rfl
    have hs0_dvd : m ∣ n * s₀.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
      exact hn0
    have hq_dvd_s0 : q ∣ s₀.val :=
      (Nat.mul_dvd_mul_iff_left hn_pos).mp (dvd_trans ⟨1, by rw [hnq, mul_one]⟩ hs0_dvd)
    let c := s₀.val / q
    have hs0_eq : q * c = s₀.val := Nat.mul_div_cancel' hq_dvd_s0
    have hcop : Nat.Coprime c n := by
      rw [Nat.coprime_iff_gcd_eq_one]
      let g := Nat.gcd c n
      have hgc : g ∣ c := Nat.gcd_dvd_left c n
      have hgn : g ∣ n := Nat.gcd_dvd_right c n
      let n' := n / g
      have hgn' : g * n' = n := Nat.mul_div_cancel' hgn
      have hn'0 : n' • s₀ = 0 := by
        rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val s₀, ← Nat.cast_mul, ← hs0_eq]
        have hmul : n' * (q * c) = m * (c / g) := by
          calc n' * (q * c) = (n' * (g * (c / g))) * q := by rw [Nat.mul_div_cancel' hgc]; ring
            _ = ((g * n') * q) * (c / g) := by ring
            _ = m * (c / g) := by rw [hgn', hnq]
        rw [hmul, Nat.cast_mul, ZMod.natCast_self, zero_mul]
      have hn_dvd_n' : n ∣ n' := (nsmul_periodOffset_eq_zero_iff_of_allowable hallow n').mp hn'0
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right c hn_pos
      have hn_le : n ≤ n' :=
        Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hn_pos hgn) hg_pos) hn_dvd_n'
      nlinarith
    have hgcd : Nat.gcd s₀.val m = q := by
      rw [← hs0_eq, ← hnq, mul_comm q c, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
    obtain ⟨_, _, hdisj, hunion⟩ := zmod_coset_partition_gcd m s₀.val hs1 hsle
    dsimp only at hdisj hunion
    rw [hgcd] at hdisj hunion
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) hn_dvd_m) hn_pos
    have hmq : m / q = n := by
      rw [← hnq, Nat.mul_div_cancel _ hq_pos]
    have hmem_C : ∀ a r : ZMod m,
        r ∈ (Finset.range (m / q)).image (fun j ↦ a + ((j * s₀.val : ℕ) : ZMod m)) ↔
          qcChainCycle S L hallow a = qcChainCycle S L hallow r := by
      intro a r
      rw [hmq, qcChainCycle_eq_iff_coset, Finset.mem_image]
      constructor
      · rintro ⟨j, hj, rfl⟩
        refine ⟨j, Finset.mem_range.mp hj, ?_⟩
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul]
      · rintro ⟨d, hd, rfl⟩
        refine ⟨d, Finset.mem_range.mpr hd, ?_⟩
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul]
    have himg : cyclesOfChain S L hallow =
        (Finset.range q).image fun (i : ℕ) ↦ qcChainCycle S L hallow (i : ZMod m) := by
      ext γ
      rw [mem_cyclesOfChain_iff, Finset.mem_image]
      constructor
      · rintro ⟨r, rfl⟩
        have hr_mem : r ∈ (Finset.range q).biUnion fun (i : ℕ) ↦
            (Finset.range (m / q)).image fun j ↦ (i : ZMod m) + ((j * s₀.val : ℕ) : ZMod m) := by
          rw [hunion]
          exact Finset.mem_univ r
        rw [Finset.mem_biUnion] at hr_mem
        obtain ⟨i, hi, hri⟩ := hr_mem
        exact ⟨i, hi, (hmem_C (i : ZMod m) r).mp hri⟩
      · rintro ⟨i, _, rfl⟩
        exact ⟨(i : ZMod m), rfl⟩
    rw [himg, Finset.card_image_of_injOn, Finset.card_range]
    intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
    by_contra hne
    have hdj := hdisj i₁ hi₁ i₂ hi₂ hne
    have hi2_mem₁ : (i₂ : ZMod m) ∈
        (Finset.range (m / q)).image fun j ↦ (i₁ : ZMod m) + ((j * s₀.val : ℕ) : ZMod m) :=
      (hmem_C (i₁ : ZMod m) (i₂ : ZMod m)).mpr heq
    have hi2_mem₂ : (i₂ : ZMod m) ∈
        (Finset.range (m / q)).image fun j ↦ (i₂ : ZMod m) + ((j * s₀.val : ℕ) : ZMod m) :=
      (hmem_C (i₂ : ZMod m) (i₂ : ZMod m)).mpr rfl
    exact Finset.disjoint_left.mp hdj hi2_mem₁ hi2_mem₂

/-- Isomorphic allowable QC cycle chains generate the same `cyclesOfChain` set. -/
theorem cyclesOfChain_eq_of_isomorphic {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m)
    (L₁ L₂ : CycleChain B l) (h₁ : IsAllowableQCChain S L₁) (h₂ : IsAllowableQCChain S L₂)
    (hiso : IsomorphicChains L₁ L₂) :
    cyclesOfChain S L₁ h₁ = cyclesOfChain S L₂ h₂ := by
  have hsub :
      ∀ {A C : CycleChain B l} (hA : IsAllowableQCChain S A) (hC : IsAllowableQCChain S C),
        IsomorphicChains A C → cyclesOfChain S A hA ⊆ cyclesOfChain S C hC := by
    intro A C hA hC hisoAC γ hγ
    rw [mem_cyclesOfChain_iff] at hγ ⊢
    rcases hγ with ⟨r, rfl⟩
    rcases (isomorphicChains_iff A C).mp hisoAC with ⟨s, rfl | rfl⟩
    · let r₀ := r - qcRowTrace S C 0 s.val
      refine ⟨r₀, ?_⟩
      have hrot := qcChainCycle_rotateChain S C hC r₀ s
      have hr₀ : qcRowTrace S C r₀ s.val = r := by
        rw [qcRowTrace_eq_add_zero]
        dsimp only [r₀]
        ring
      rw [hr₀] at hrot
      exact hrot.symm
    · let r₀ := r - qcRowTrace S (reverseChain C) 0 s.val
      refine ⟨r₀, ?_⟩
      have hrot := qcChainCycle_rotateChain S (reverseChain C)
        (isAllowableQCChain_reverseChain S C hC) r₀ s
      have hr₀ : qcRowTrace S (reverseChain C) r₀ s.val = r := by
        rw [qcRowTrace_eq_add_zero]
        dsimp only [r₀]
        ring
      rw [hr₀, qcChainCycle_reverseChain] at hrot
      exact hrot.symm
  exact Finset.Subset.antisymm (hsub h₁ h₂ hiso) (hsub h₂ h₁ (isomorphicChains_comm.mp hiso))

/-- Non-isomorphic allowable QC cycle chains generate disjoint `cyclesOfChain` sets. -/
theorem disjoint_cyclesOfChain_of_not_isomorphic {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m)
    (L₁ L₂ : CycleChain B l) (h₁ : IsAllowableQCChain S L₁) (h₂ : IsAllowableQCChain S L₂)
    (hnot : ¬ IsomorphicChains L₁ L₂) :
    Disjoint (cyclesOfChain S L₁ h₁) (cyclesOfChain S L₂ h₂) := by
  rw [Finset.disjoint_left]
  intro γ hγ₁ hγ₂
  rw [mem_cyclesOfChain_iff] at hγ₁ hγ₂
  obtain ⟨r₁, rfl⟩ := hγ₁
  obtain ⟨r₂, hr₂⟩ := hγ₂
  exact hnot (qcChainCycle_eq_imp_isomorphic S hr₂.symm)

/-- For any two allowable QC cycle chains, their cycle orbits are either identical or disjoint. -/
theorem cyclesOfChain_eq_or_disjoint {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m)
    (L₁ L₂ : CycleChain B l) (h₁ : IsAllowableQCChain S L₁) (h₂ : IsAllowableQCChain S L₂) :
    cyclesOfChain S L₁ h₁ = cyclesOfChain S L₂ h₂ ∨
      Disjoint (cyclesOfChain S L₁ h₁) (cyclesOfChain S L₂ h₂) := by
  by_cases hiso : IsomorphicChains L₁ L₂
  · exact Or.inl (cyclesOfChain_eq_of_isomorphic S L₁ L₂ h₁ h₂ hiso)
  · exact Or.inr (disjoint_cyclesOfChain_of_not_isomorphic S L₁ L₂ h₁ h₂ hiso)

/-- Every unoriented `2l`-cycle in
`PaperLib.InformationTheory.tannerGraph (qcParityCheckMatrix m B S)` belongs to
`cyclesOfChain S L hallow` for some allowable QC cycle chain `L`. -/
theorem exists_allowableQCChain_mem_cyclesOfChain {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m)
    {γ : SimpleCycle (PaperLib.InformationTheory.tannerGraph (qcParityCheckMatrix m B S))}
    (hγ : γ ∈ (PaperLib.InformationTheory.tannerGraph
      (qcParityCheckMatrix m B S)).cyclesOfLength (2 * l)) :
    ∃ (L : CycleChain B l) (hallow : IsAllowableQCChain S L),
      γ ∈ cyclesOfChain S L hallow := by
  rw [SimpleGraph.mem_cyclesOfLength] at hγ
  obtain ⟨u, p, hp, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk] at hγ
  obtain ⟨L, hallow, r, hw, hrot⟩ := exists_qcChainWalk_of_isCycle S hp hγ
  refine ⟨L, hallow, (mem_cyclesOfChain_iff S L hallow _).mpr ⟨r, ?_⟩⟩
  have heq : qcChainCycle S L hallow r = SimpleCycle.ofWalk (p.rotate _ hw) (hp.rotate hw) := by
    rw [qcChainCycle_def]
    refine SimpleCycle.ext ?_
    ext e
    simp only [SimpleCycle.mem_edges_ofWalk_iff]
    rw [hrot]
  rw [heq, SimpleCycle.ofWalk_rotate]

/-- Prime-`m` remark: when `m` is prime, every allowable QC cycle chain corresponds to either `1`
or `m` distinct `2l`-cycles. -/
theorem card_cyclesOfChain_prime_eq_one_or_m {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (hallow : IsAllowableQCChain S L) (hm : m.Prime) :
    (cyclesOfChain S L hallow).card = 1 ∨ (cyclesOfChain S L hallow).card = m := by
  rw [card_cyclesOfChain_eq]
  rcases (Nat.dvd_prime hm).mp (chainRepetition_dvd_m_of_allowable hallow) with h1 | hm'
  · exact Or.inr (by rw [h1, Nat.div_one])
  · exact Or.inl (by rw [hm', Nat.div_self hm.pos])

/-- Prime-`m` remark: when `m` is prime and `l ≤ m`, every allowable QC cycle chain has
`chainRepetition L = 1` and corresponds to `m` distinct `2l`-cycles. -/
theorem chainRepetition_eq_one_of_prime {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (hallow : IsAllowableQCChain S L) (hm : m.Prime) (hlm : l ≤ m) :
    chainRepetition L = 1 ∧ (cyclesOfChain S L hallow).card = m := by
  have he2 : 2 ≤ minChainPeriod L := two_le_minChainPeriod L
  have hn_pos : 0 < chainRepetition L := chainRepetition_pos L
  have hne : chainRepetition L * minChainPeriod L = l := by
    rw [chainRepetition_def]
    exact Nat.div_mul_cancel (minChainPeriod_dvd_l L)
  have hlt : chainRepetition L < m := by nlinarith
  rcases (Nat.dvd_prime hm).mp (chainRepetition_dvd_m_of_allowable hallow) with h1 | hm'
  · exact ⟨h1, by rw [card_cyclesOfChain_eq, h1, Nat.div_one]⟩
  · omega

/-- Over any complete covering family `𝒜` of allowable QC cycle chains, the `2l`-cycles of the
Tanner graph decompose as the union of the orbits `cyclesOfChain S L`. -/
theorem cyclesOfLength_eq_biUnion_cyclesOfChain {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m)
    (𝒜 : Finset (CycleChain B l))
    (hallow : ∀ L ∈ 𝒜, IsAllowableQCChain S L)
    (hcomplete : ∀ L : CycleChain B l, IsAllowableQCChain S L →
      ∃ L' ∈ 𝒜, IsomorphicChains L L') :
    (PaperLib.InformationTheory.tannerGraph
        (qcParityCheckMatrix m B S)).cyclesOfLength (2 * l) =
      𝒜.attach.biUnion fun ⟨L, hL⟩ ↦ cyclesOfChain S L (hallow L hL) := by
  ext γ
  rw [Finset.mem_biUnion]
  constructor
  · intro hγ
    obtain ⟨L, hL_allow, hγL⟩ := exists_allowableQCChain_mem_cyclesOfChain S hγ
    obtain ⟨L', hL', hiso⟩ := hcomplete L hL_allow
    refine ⟨⟨L', hL'⟩, Finset.mem_attach 𝒜 ⟨L', hL'⟩, ?_⟩
    dsimp only
    rwa [← cyclesOfChain_eq_of_isomorphic S L L' hL_allow (hallow L' hL') hiso]
  · rintro ⟨⟨L, hL⟩, _, hγL⟩
    exact cyclesOfChain_subset_cyclesOfLength S L (hallow L hL) hγL

/-- Global `2l`-cycle count formula: over any complete transversal `𝒜` of non-isomorphic allowable
QC cycle chains, `cycleCount (2 * l) = ∑ L ∈ 𝒜, m / chainRepetition L`. -/
theorem cycleCount_eq_sum_cyclesOfChain {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m)
    (𝒜 : Finset (CycleChain B l))
    (hallow : ∀ L ∈ 𝒜, IsAllowableQCChain S L)
    (hcomplete : ∀ L : CycleChain B l, IsAllowableQCChain S L →
      ∃ L' ∈ 𝒜, IsomorphicChains L L')
    (hnoniso : ∀ L₁ ∈ 𝒜, ∀ L₂ ∈ 𝒜, IsomorphicChains L₁ L₂ → L₁ = L₂) :
    (PaperLib.InformationTheory.tannerGraph (qcParityCheckMatrix m B S)).cycleCount (2 * l) =
      ∑ L ∈ 𝒜, m / chainRepetition L := by
  rw [SimpleGraph.cycleCount_def,
    cyclesOfLength_eq_biUnion_cyclesOfChain S 𝒜 hallow hcomplete]
  have hdisj : (𝒜.attach : Set {L // L ∈ 𝒜}).PairwiseDisjoint
      fun x ↦ cyclesOfChain S x.1 (hallow x.1 x.2) := by
    rintro ⟨L₁, hL₁⟩ _ ⟨L₂, hL₂⟩ _ hne
    have hL_ne : L₁ ≠ L₂ := fun h ↦ hne (Subtype.ext h)
    exact disjoint_cyclesOfChain_of_not_isomorphic S L₁ L₂ (hallow L₁ hL₁) (hallow L₂ hL₂)
      fun hiso ↦ hL_ne (hnoniso L₁ hL₁ L₂ hL₂ hiso)
  rw [Finset.card_biUnion hdisj]
  have hcard : ∑ x ∈ 𝒜.attach, (cyclesOfChain S x.1 (hallow x.1 x.2)).card =
      ∑ x ∈ 𝒜.attach, m / chainRepetition x.1 :=
    Finset.sum_congr rfl fun x _ ↦ card_cyclesOfChain_eq S x.1 (hallow x.1 x.2)
  rw [hcard, Finset.sum_attach 𝒜 (fun L ↦ m / chainRepetition L)]

/-- When `m` is prime and `l ≤ m`, the number of `2l`-cycles in the Tanner graph equals
`m * 𝒜.card` for any complete transversal `𝒜` of non-isomorphic allowable QC cycle chains. -/
theorem cycleCount_eq_mul_card_of_prime {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m)
    (𝒜 : Finset (CycleChain B l))
    (hallow : ∀ L ∈ 𝒜, IsAllowableQCChain S L)
    (hcomplete : ∀ L : CycleChain B l, IsAllowableQCChain S L →
      ∃ L' ∈ 𝒜, IsomorphicChains L L')
    (hnoniso : ∀ L₁ ∈ 𝒜, ∀ L₂ ∈ 𝒜, IsomorphicChains L₁ L₂ → L₁ = L₂)
    (hm : m.Prime) (hlm : l ≤ m) :
    (PaperLib.InformationTheory.tannerGraph (qcParityCheckMatrix m B S)).cycleCount (2 * l) =
      m * 𝒜.card := by
  rw [cycleCount_eq_sum_cyclesOfChain S 𝒜 hallow hcomplete hnoniso]
  have hterm : ∀ L ∈ 𝒜, m / chainRepetition L = m := fun L hL ↦ by
    rw [(chainRepetition_eq_one_of_prime S L (hallow L hL) hm hlm).1, Nat.div_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

end CycleMultiplicityTheorem

end Papers.arxiv_2310_12556
