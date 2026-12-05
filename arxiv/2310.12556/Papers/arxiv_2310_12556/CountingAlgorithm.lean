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

public import Papers.arxiv_2310_12556.CycleMultiplicity

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Deterministic Cycle-Counting Algorithm and Complexity Analysis for QC-LDPC Codes

Formalizes Section 4 of the paper: the prefix block designs `ℬ^{(e)}`, the
stepwise candidate factorization of every `2l`-cycle chain, Algorithm 1
enumerating non-isomorphic allowable QC cycle chains `𝒜` and computing
`countQCCyclesAlg B S l = ∑ L ∈ 𝒜, m / chainRepetition L`, the proof that
`countQCCyclesAlg B S l = (tannerGraph (qcParityCheckMatrix m B S)).cycleCount (2 * l)`
(together with the prime-`m` corollary `m * 𝒜.card`), the worked Section 4 prefix-design example,
and the Section 4.1 bounds `O(l * b_max^(2l) * k^(2l))` (frontier scan) and
`O(l * b_max^(2l+2) * k^(2l))` (full Algorithm 1 step scan), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_12556.prefixStepCount`, `Papers.arxiv_2310_12556.prevStepCount`,
  `Papers.arxiv_2310_12556.stepCol`, `Papers.arxiv_2310_12556.stepOffset`,
  `Papers.arxiv_2310_12556.sortedBlock`, `Papers.arxiv_2310_12556.prefixBlockDesign`,
  `Papers.arxiv_2310_12556.exists_step_factorization_of_cycleChain`, and
  `Papers.arxiv_2310_12556.prefixBlockDesign_section4_example`: prefix block designs `ℬ^{(e)}`,
  stepwise cycle-chain factorization, and the Section 4 example.
* `Papers.arxiv_2310_12556.liftCycleChain`, `Papers.arxiv_2310_12556.algStepCandidates`,
  `Papers.arxiv_2310_12556.algFrontierCandidates`, `Papers.arxiv_2310_12556.algDedupInsert`,
  `Papers.arxiv_2310_12556.algChainClasses`, `Papers.arxiv_2310_12556.countQCCyclesAlg`,
  `Papers.arxiv_2310_12556.countQCCyclesAlg_eq_cycleCount`, and
  `Papers.arxiv_2310_12556.countQCCyclesAlg_eq_mul_card_of_prime`: Algorithm 1 and correctness.
* `Papers.arxiv_2310_12556.maxBlockCard`,
  `Papers.arxiv_2310_12556.card_prefixChainsStartingAt_le`,
  `Papers.arxiv_2310_12556.alg1_doubleSum_complexity_eq`,
  `Papers.arxiv_2310_12556.alg1_doubleSum_complexity_le`,
  `Papers.arxiv_2310_12556.alg1_frontier_comparisons_le`, and
  `Papers.arxiv_2310_12556.alg1_full_comparisons_le`: Section 4.1 complexity bounds.

## Source correspondence

* `elsarticle-template-num.tex` (`arXiv:2310.12556v1`, Section 4
  `\label{sec4}`):
  * Prefix block designs `ℬ^{(e)}` and example (`elsarticle-template-num.tex`, line 574).
  * Algorithm 1 (`\label{alg1}`, lines 594–615): incremental discovery and dihedral deduplication
    of allowable `2l`-cycle chains.
  * Subsection 4.1 (lines 751–753): chain count `(b_max - 1)^(l - 2) (p - 1)^(l - 1)` and the
    double-sum complexity bound.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_12556

open _root_.SimpleGraph PaperLib.InformationTheory

/-! ### Local Computable Instances on Cycle Chains -/

/-- Computable decidable equality on `CycleChain B l`. -/
local instance instDecidableEqCycleChain {v k l : ℕ} [NeZero l] {B : BlockDesign v k} :
    DecidableEq (CycleChain B l) := fun L₁ L₂ ↦
  decidable_of_iff (∀ t : ZMod l, L₁.rowIdx t = L₂.rowIdx t ∧ L₁.colIdx t = L₂.colIdx t)
    ⟨fun h ↦ CycleChain.ext (funext fun t ↦ (h t).1) (funext fun t ↦ (h t).2),
     fun h t ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- Computable finiteness instance on `CycleChain B l`. -/
local instance instFintypeCycleChain {v k l : ℕ} [NeZero l] {B : BlockDesign v k} :
    Fintype (CycleChain B l) :=
  Fintype.ofEquiv
    { f : (ZMod l → Fin v) × (ZMod l → Fin k) //
      (∀ t : ZMod l, f.1 t ∈ B (f.2 t)) ∧ (∀ t : ZMod l, f.1 (t + 1) ∈ B (f.2 t)) ∧
      (∀ t : ZMod l, f.1 t ≠ f.1 (t + 1)) ∧ (∀ t : ZMod l, f.2 t ≠ f.2 (t + 1)) }
    { toFun := fun f ↦ ⟨f.1.1, f.1.2, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2⟩
      invFun := fun L ↦
        ⟨(L.rowIdx, L.colIdx), L.row_mem_left, L.row_mem_right, L.row_ne_next, L.col_ne_next⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun L ↦ by ext <;> rfl }

/-- Computable decidability of `IsAllowableQCChain S` on `CycleChain B l`. -/
local instance instDecidablePredIsAllowableQCChain {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) :
    DecidablePred (IsAllowableQCChain S (B := B) (l := l)) := fun L ↦
  decidable_of_iff
    (qcChainSum S L = 0 ∧
      ∀ q ∈ Finset.range l, ∀ p ∈ Finset.range q,
        (L.rowIdx (p : ZMod l) = L.rowIdx (q : ZMod l) → qcRowDiff S L p q ≠ 0) ∧
        (L.colIdx (p : ZMod l) = L.colIdx (q : ZMod l) → qcColDiff S L p q ≠ 0))
    (by
      have hl : 0 < l := NeZero.pos l
      rw [isAllowableQCChain_iff, isQCCycleChain_iff]
      exact and_congr_right fun _ ↦
        ⟨fun h p q hpq _ ↦ h q (Finset.mem_range.mpr (by omega)) p (Finset.mem_range.mpr hpq),
         fun h q hq p hp ↦ h (Finset.mem_range.mp hp) (by have := Finset.mem_range.mp hq; omega)⟩)

/-- Computable decidability of dihedral chain isomorphism on `CycleChain B l`. -/
local instance instDecidableRelIsomorphicChains {v k l : ℕ} [NeZero l] {B : BlockDesign v k} :
    DecidableRel (IsomorphicChains (v := v) (k := k) (l := l) (B := B)) := fun L₁ L₂ ↦
  decidable_of_iff
    (∃ s : ZMod l, L₁ = rotateChain L₂ s ∨ L₁ = rotateChain (reverseChain L₂) s)
    (isomorphicChains_iff L₁ L₂).symm

/-- Canonical base-`(v * k + 1)` natural-number encoding of a `2l`-cycle chain for deterministic
linear ordering of chain sets. -/
def chainNatKey {v k l : ℕ} [NeZero l] {B : BlockDesign v k} (L : CycleChain B l) : ℕ :=
  ∑ t ∈ Finset.range l,
    ((L.rowIdx (t : ZMod l)).1 * k + (L.colIdx (t : ZMod l)).1) * (v * k + 1) ^ t

/-- Definitional expansion of `chainNatKey`. -/
theorem chainNatKey_def {v k l : ℕ} [NeZero l] {B : BlockDesign v k} (L : CycleChain B l) :
    chainNatKey L = ∑ t ∈ Finset.range l,
      ((L.rowIdx (t : ZMod l)).1 * k + (L.colIdx (t : ZMod l)).1) * (v * k + 1) ^ t := by rfl

private theorem base_digits_inj {n B : ℕ} (hB : 0 < B) (a b : ℕ → ℕ)
    (ha : ∀ i < n, a i < B) (hb : ∀ i < n, b i < B)
    (heq : ∑ i ∈ Finset.range n, a i * B ^ i = ∑ i ∈ Finset.range n, b i * B ^ i) :
    ∀ i < n, a i = b i := by
  induction n generalizing a b with
  | zero => exact fun _ h ↦ absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    have hrew (f : ℕ → ℕ) : ∑ i ∈ Finset.range (n + 1), f i * B ^ i =
        f 0 + B * ∑ i ∈ Finset.range n, f (i + 1) * B ^ i := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
      exact congr_arg (f 0 + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [Nat.pow_succ B i]; ring)
    rw [hrew a, hrew b] at heq
    have ha0 := ha 0 (Nat.succ_pos n); have hb0 := hb 0 (Nat.succ_pos n)
    have h0 : a 0 = b 0 := by
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt hb0]
        using congr_arg (· % B) heq
    have htail := ih (fun i ↦ a (i + 1)) (fun i ↦ b (i + 1))
      (fun i hi ↦ ha (i + 1) (by omega)) (fun i hi ↦ hb (i + 1) (by omega)) <| by
      simpa [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt ha0, Nat.div_eq_of_lt hb0]
        using congr_arg (· / B) heq
    intro i hi; cases i with | zero => exact h0 | succ i => exact htail i (by omega)

/-- Injectivity of `chainNatKey`. -/
theorem chainNatKey_injective {v k l : ℕ} [NeZero l] {B : BlockDesign v k} :
    Function.Injective (chainNatKey (v := v) (k := k) (l := l) (B := B)) := by
  intro L₁ L₂ h
  let f (L : CycleChain B l) (t : ℕ) := (L.rowIdx (t : ZMod l)).1 * k + (L.colIdx (t : ZMod l)).1
  have hbd (L : CycleChain B l) (t : ℕ) : f L t < v * k + 1 := by
    have h1 : (L.rowIdx (t : ZMod l)).1 * k + k ≤ v * k := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right k (L.rowIdx (t : ZMod l)).isLt
    have := (L.colIdx (t : ZMod l)).isLt; dsimp only [f]; omega
  have hd := base_digits_inj (Nat.succ_pos (v * k)) (f L₁) (f L₂)
    (fun t _ ↦ hbd L₁ t) (fun t _ ↦ hbd L₂ t) h
  ext z <;> have ht := hd z.val z.val_lt
  · have hk : 0 < k := Fin.pos (L₁.colIdx 0)
    simpa [f, Nat.mul_comm _ k, Nat.mul_add_div hk, Nat.div_eq_of_lt (L₁.colIdx _).isLt,
      Nat.div_eq_of_lt (L₂.colIdx _).isLt, ZMod.natCast_zmod_val] using congr_arg (· / k) ht
  · simpa [f, Nat.mul_comm _ k, Nat.mul_add_mod, Nat.mod_eq_of_lt (L₁.colIdx _).isLt,
      Nat.mod_eq_of_lt (L₂.colIdx _).isLt, ZMod.natCast_zmod_val] using congr_arg (· % k) ht

/-- Deterministic computable linear order on `CycleChain B l` via `chainNatKey`. -/
local instance instLinearOrderCycleChain {v k l : ℕ} [NeZero l] {B : BlockDesign v k} :
    LinearOrder (CycleChain B l) := LinearOrder.lift' chainNatKey chainNatKey_injective

/-! ### Part 1: Prefix Block Designs `ℬ^{(e)}` and Cycle-Chain Step Factorization -/

section PrefixBlockDesigns

/-- Total number of prefix enumeration steps `∑_{j=0}^{k-1} (|B_j| - 1)` for `B`. -/
def prefixStepCount {v k : ℕ} (B : BlockDesign v k) : ℕ := ∑ j : Fin k, ((B j).card - 1)

/-- Definitional expansion of `prefixStepCount`. -/
theorem prefixStepCount_def {v k : ℕ} (B : BlockDesign v k) :
    prefixStepCount B = ∑ j : Fin k, ((B j).card - 1) := by rfl

/-- Number of prefix steps strictly preceding column `p : Fin k`. -/
def prevStepCount {v k : ℕ} (B : BlockDesign v k) (p : Fin k) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < p), ((B j).card - 1)

/-- Definitional expansion of `prevStepCount`. -/
theorem prevStepCount_def {v k : ℕ} (B : BlockDesign v k) (p : Fin k) :
    prevStepCount B p = ∑ j ∈ Finset.univ.filter (· < p), ((B j).card - 1) := by rfl

/-- `prevStepCount B 0 = 0` for any nonempty block design. -/
@[simp] theorem prevStepCount_zero {v k : ℕ} [NeZero k] (B : BlockDesign v k) :
    prevStepCount B 0 = 0 := by simp [prevStepCount_def]

private theorem prevStepCount_succ {v k : ℕ} (B : BlockDesign v k) {p : Fin k}
    (hp : p.1 + 1 < k) :
    prevStepCount B ⟨p.1 + 1, hp⟩ = prevStepCount B p + ((B p).card - 1) := by
  have hset : Finset.univ.filter (· < (⟨p.1 + 1, hp⟩ : Fin k)) =
      insert p (Finset.univ.filter (· < p)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def]; omega
  rw [prevStepCount_def, prevStepCount_def, hset, Finset.sum_insert (by simp), add_comm]

private theorem prevStepCount_add_le_of_lt {v k : ℕ} (B : BlockDesign v k) {p q : Fin k}
    (hpq : p < q) : prevStepCount B p + ((B p).card - 1) ≤ prevStepCount B q := by
  have hsum := Finset.sum_le_sum_of_subset (f := fun j ↦ (B j).card - 1) (fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.elim (· ▸ hpq) (fun h ↦ lt_trans h hpq) :
      insert p (Finset.univ.filter (· < p)) ⊆ Finset.univ.filter (· < q))
  rwa [Finset.sum_insert (by simp), add_comm] at hsum

private theorem prevStepCount_add_le_prefixStepCount {v k : ℕ} (B : BlockDesign v k) (p : Fin k) :
    prevStepCount B p + ((B p).card - 1) ≤ prefixStepCount B := by
  simpa [Finset.sum_insert, add_comm, prevStepCount_def, prefixStepCount_def] using
    Finset.sum_le_sum_of_subset (f := fun j ↦ (B j).card - 1)
      (Finset.subset_univ (insert p (Finset.univ.filter (· < p))))

/-- Active column `stepCol B e : Fin k` at step `e` (`1 ≤ e ≤ prefixStepCount B`), returning
`0` outside that range. -/
def stepCol {v k : ℕ} [NeZero k] (B : BlockDesign v k) (e : ℕ) : Fin k :=
  if h : ∃ p : Fin k, prevStepCount B p < e then
    (Finset.univ.filter fun p : Fin k ↦ prevStepCount B p < e).max'
      (let ⟨p, hp⟩ := h; ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩)
  else 0

/-- Definitional characterization of `stepCol`. -/
theorem stepCol_def {v k : ℕ} [NeZero k] (B : BlockDesign v k) (e : ℕ) :
    stepCol B e = if h : ∃ p : Fin k, prevStepCount B p < e then
        (Finset.univ.filter fun p : Fin k ↦ prevStepCount B p < e).max'
          (let ⟨p, hp⟩ := h; ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩)
      else 0 := by rfl

/-- Interval specification of `stepCol B e` when `1 ≤ e ≤ prefixStepCount B`. -/
theorem stepCol_spec {v k : ℕ} [NeZero k] (B : BlockDesign v k) {e : ℕ}
    (he1 : 1 ≤ e) (hen : e ≤ prefixStepCount B) :
    prevStepCount B (stepCol B e) < e ∧
      e ≤ prevStepCount B (stepCol B e) + ((B (stepCol B e)).card - 1) := by
  have hex : ∃ p : Fin k, prevStepCount B p < e := ⟨0, by rw [prevStepCount_zero]; omega⟩
  simp only [stepCol_def, hex, ↓reduceDIte]
  set S := Finset.univ.filter fun p : Fin k ↦ prevStepCount B p < e
  have hne : S.Nonempty := let ⟨p, hp⟩ := hex; ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  set p := S.max' hne
  refine ⟨(Finset.mem_filter.mp (Finset.max'_mem S hne)).2, ?_⟩
  by_contra hlt; have hlt' : prevStepCount B p + ((B p).card - 1) < e := Nat.lt_of_not_ge hlt
  by_cases hlast : p.1 + 1 < k
  · have hq : (⟨p.1 + 1, hlast⟩ : Fin k) ∈ S := by
      rw [Finset.mem_filter, prevStepCount_succ B hlast]; exact ⟨Finset.mem_univ _, hlt'⟩
    exact absurd (Finset.le_max' S _ hq) (not_le_of_gt (Fin.lt_def.mpr (Nat.lt_succ_self p.1)))
  · have hset : (Finset.univ : Finset (Fin k)) = insert p (Finset.univ.filter (· < p)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
        true_iff, Fin.lt_def, Fin.ext_iff]; have := j.isLt; have := p.isLt; omega
    have hsum : prefixStepCount B = prevStepCount B p + ((B p).card - 1) := by
      rw [prefixStepCount_def, hset, Finset.sum_insert (by simp), prevStepCount_def, add_comm]
    omega

/-- Uniqueness: any `p : Fin k` whose step interval contains `e` equals `stepCol B e`. -/
theorem stepCol_eq_of_mem_interval {v k : ℕ} [NeZero k] (B : BlockDesign v k) {e : ℕ} {p : Fin k}
    (hlo : prevStepCount B p < e) (hhi : e ≤ prevStepCount B p + ((B p).card - 1)) :
    stepCol B e = p := by
  have hspec := stepCol_spec B (by omega)
    (le_trans hhi (prevStepCount_add_le_prefixStepCount B p))
  rcases lt_trichotomy (stepCol B e) p with hlt | heq | hgt
  · have := prevStepCount_add_le_of_lt B hlt; omega
  · exact heq
  · have := prevStepCount_add_le_of_lt B hgt; omega

/-- Monotonicity of `stepCol` in `e` on `1 ≤ e ≤ prefixStepCount B`. -/
theorem stepCol_mono {v k : ℕ} [NeZero k] (B : BlockDesign v k) {e₁ e₂ : ℕ}
    (he₁ : 1 ≤ e₁) (hle : e₁ ≤ e₂) (he₂ : e₂ ≤ prefixStepCount B) :
    stepCol B e₁ ≤ stepCol B e₂ := by
  by_contra hlt
  have h1 := stepCol_spec B he₁ (le_trans hle he₂)
  have h2 := stepCol_spec B (le_trans he₁ hle) he₂
  have hle' := prevStepCount_add_le_of_lt B (lt_of_not_ge hlt); omega

/-- Every column visited at a valid step `1 ≤ e ≤ prefixStepCount B` has block size `≥ 2`. -/
theorem two_le_card_stepCol {v k : ℕ} [NeZero k] (B : BlockDesign v k) {e : ℕ}
    (he1 : 1 ≤ e) (hen : e ≤ prefixStepCount B) : 2 ≤ (B (stepCol B e)).card := by
  have h := stepCol_spec B he1 hen; omega

/-- Offset `u = e - prevStepCount B (stepCol B e)` within the active column at step `e`. -/
def stepOffset {v k : ℕ} [NeZero k] (B : BlockDesign v k) (e : ℕ) : ℕ :=
  e - prevStepCount B (stepCol B e)

/-- Definitional expansion of `stepOffset`. -/
theorem stepOffset_def {v k : ℕ} [NeZero k] (B : BlockDesign v k) (e : ℕ) :
    stepOffset B e = e - prevStepCount B (stepCol B e) := by rfl

/-- Bounds `1 ≤ stepOffset B e < (B (stepCol B e)).card` for `1 ≤ e ≤ prefixStepCount B`. -/
theorem stepOffset_bounds {v k : ℕ} [NeZero k] (B : BlockDesign v k) {e : ℕ}
    (he1 : 1 ≤ e) (hen : e ≤ prefixStepCount B) :
    1 ≤ stepOffset B e ∧ stepOffset B e < (B (stepCol B e)).card := by
  have hspec := stepCol_spec B he1 hen; rw [stepOffset_def]; omega

/-- Bijection forward: `prevStepCount B p + u` lies in `[1, prefixStepCount B]` and recovers `p`
and `u` via `stepCol` and `stepOffset` whenever `1 ≤ u < (B p).card`. -/
theorem stepCol_prevStepCount_add {v k : ℕ} [NeZero k] (B : BlockDesign v k) (p : Fin k)
    {u : ℕ} (hu1 : 1 ≤ u) (hu2 : u < (B p).card) :
    1 ≤ prevStepCount B p + u ∧ prevStepCount B p + u ≤ prefixStepCount B ∧
      stepCol B (prevStepCount B p + u) = p ∧ stepOffset B (prevStepCount B p + u) = u := by
  have hp :=
    stepCol_eq_of_mem_interval B (p := p) (e := prevStepCount B p + u) (by omega) (by omega)
  refine ⟨by omega, le_trans (by omega) (prevStepCount_add_le_prefixStepCount B p), hp, ?_⟩
  rw [stepOffset_def, hp]; omega

/-- Ascending sorted list of elements of a block `s : Finset (Fin v)`. -/
def sortedBlock {v : ℕ} (s : Finset (Fin v)) : List (Fin v) := s.sort (· ≤ ·)

/-- Definitional expansion of `sortedBlock`. -/
theorem sortedBlock_def {v : ℕ} (s : Finset (Fin v)) : sortedBlock s = s.sort (· ≤ ·) := by rfl

/-- Membership characterization for `sortedBlock`. -/
@[simp] theorem mem_sortedBlock_iff {v : ℕ} (s : Finset (Fin v)) (x : Fin v) :
    x ∈ sortedBlock s ↔ x ∈ s := by rw [sortedBlock_def]; exact Finset.mem_sort (· ≤ ·)

/-- Length of `sortedBlock s` equals `s.card`. -/
@[simp] theorem length_sortedBlock {v : ℕ} (s : Finset (Fin v)) :
    (sortedBlock s).length = s.card := by rw [sortedBlock_def]; exact Finset.length_sort (· ≤ ·)

/-- `sortedBlock s` is strictly increasing (`List.Pairwise (· < ·)`). -/
theorem pairwise_lt_sortedBlock {v : ℕ} (s : Finset (Fin v)) :
    (sortedBlock s).Pairwise (· < ·) := by
  rw [sortedBlock_def]
  exact ((s.pairwise_sort (· ≤ ·)).and (s.sort_nodup (· ≤ ·))).imp
    fun ⟨hab, hne⟩ ↦ lt_of_le_of_ne hab hne

/-- Any strictly increasing list with the same elements as `s` equals `sortedBlock s`. -/
theorem sortedBlock_eq_of_pairwise {v : ℕ} (s : Finset (Fin v)) (xs : List (Fin v))
    (hpw : xs.Pairwise (· < ·)) (hmem : ∀ x, x ∈ xs ↔ x ∈ s) : sortedBlock s = xs :=
  ((List.perm_ext_iff_of_nodup ((pairwise_lt_sortedBlock s).imp fun h ↦ ne_of_lt h)
    (hpw.imp fun h ↦ ne_of_lt h)).mpr fun x ↦ by rw [mem_sortedBlock_iff, hmem]).eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    ((pairwise_lt_sortedBlock s).imp fun h ↦ le_of_lt h) (hpw.imp fun h ↦ le_of_lt h)

private theorem sortedBlock_getElem_le_iff {v : ℕ} (s : Finset (Fin v))
    {i j : ℕ} (hi : i < (sortedBlock s).length) (hj : j < (sortedBlock s).length) :
    (sortedBlock s)[i]'hi ≤ (sortedBlock s)[j]'hj ↔ i ≤ j :=
  ⟨fun hle ↦ by_contra fun hgt ↦ absurd hle (not_le_of_gt
      ((pairwise_lt_sortedBlock s).rel_get_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_of_not_ge hgt)))),
   fun hij ↦ (eq_or_lt_of_le hij).elim (fun h ↦ by subst h; rfl) fun hlt ↦
     le_of_lt ((pairwise_lt_sortedBlock s).rel_get_of_lt (Fin.mk_lt_mk.mpr hlt))⟩

private theorem neZero_of_prefixStepCount {v k e : ℕ} {B : BlockDesign v k}
    (h : 1 ≤ e ∧ e ≤ prefixStepCount B) : k ≠ 0 := by
  rintro rfl; have : prefixStepCount B = 0 := by simp [prefixStepCount_def]
  omega

/-- The `e`-th prefix block design `ℬ^{(e)}` (`1 ≤ e ≤ prefixStepCount B`), retaining all blocks
prior to `stepCol B e`, the first `stepOffset B e + 1` sorted elements of `B (stepCol B e)`, and
empty blocks thereafter; returns empty blocks outside `1 ≤ e ≤ prefixStepCount B`. -/
def prefixBlockDesign {v k : ℕ} (B : BlockDesign v k) (e : ℕ) : BlockDesign v k :=
  if h : 1 ≤ e ∧ e ≤ prefixStepCount B then
    let _ : NeZero k := ⟨neZero_of_prefixStepCount h⟩
    fun j ↦ if j < stepCol B e then B j
      else if j = stepCol B e then ((sortedBlock (B j)).take (stepOffset B e + 1)).toFinset
      else ∅
  else fun _ ↦ ∅

/-- Evaluation of `prefixBlockDesign` when `1 ≤ e ≤ prefixStepCount B`. -/
theorem prefixBlockDesign_apply_of_mem {v k : ℕ} [NeZero k] (B : BlockDesign v k) {e : ℕ}
    (he1 : 1 ≤ e) (hen : e ≤ prefixStepCount B) (j : Fin k) :
    prefixBlockDesign B e j =
      if j < stepCol B e then B j
      else if j = stepCol B e then ((sortedBlock (B j)).take (stepOffset B e + 1)).toFinset
      else ∅ := by
  have h : 1 ≤ e ∧ e ≤ prefixStepCount B := ⟨he1, hen⟩; simp only [prefixBlockDesign, h]; rfl

/-- Evaluation of `prefixBlockDesign` outside `1 ≤ e ≤ prefixStepCount B`. -/
theorem prefixBlockDesign_apply_of_not_mem {v k : ℕ} (B : BlockDesign v k) {e : ℕ}
    (h : ¬ (1 ≤ e ∧ e ≤ prefixStepCount B)) (j : Fin k) : prefixBlockDesign B e j = ∅ := by
  simp [prefixBlockDesign, h]

/-- Every prefix block design `prefixBlockDesign B e` is a subdesign of `B`. -/
theorem prefixBlockDesign_subset {v k : ℕ} (B : BlockDesign v k) {e : ℕ}
    (he1 : 1 ≤ e) (hen : e ≤ prefixStepCount B) (j : Fin k) : prefixBlockDesign B e j ⊆ B j := by
  have _ : NeZero k := ⟨neZero_of_prefixStepCount ⟨he1, hen⟩⟩
  rw [prefixBlockDesign_apply_of_mem B he1 hen j]; split_ifs
  · exact Finset.Subset.refl _
  · exact fun x hx ↦ (mem_sortedBlock_iff (B j) x).mp
      (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  · exact Finset.empty_subset _

/-- Every nonempty column of `prefixBlockDesign B e` is at most `stepCol B e`. -/
theorem col_le_stepCol_of_mem_prefixBlockDesign {v k : ℕ} [NeZero k] (B : BlockDesign v k)
    {e : ℕ} (he1 : 1 ≤ e) (hen : e ≤ prefixStepCount B) {r : Fin v} {j : Fin k}
    (hr : r ∈ prefixBlockDesign B e j) : j ≤ stepCol B e := by
  rw [prefixBlockDesign_apply_of_mem B he1 hen j] at hr
  split_ifs at hr with hlt heq
  exacts [le_of_lt hlt, le_of_eq heq, absurd hr (Finset.notMem_empty _)]

/-- At the final step `e = prefixStepCount B` (when positive and no block has cardinality `1`),
`prefixBlockDesign` recovers `B`. -/
theorem prefixBlockDesign_last {v k : ℕ} (B : BlockDesign v k)
    (hpos : 1 ≤ prefixStepCount B) (hcard : ∀ j : Fin k, (B j).card ≠ 1) :
    prefixBlockDesign B (prefixStepCount B) = B := by
  have _ : NeZero k := ⟨neZero_of_prefixStepCount ⟨hpos, le_rfl⟩⟩
  set p := stepCol B (prefixStepCount B)
  have hspec : prevStepCount B p < prefixStepCount B ∧
      prefixStepCount B ≤ prevStepCount B p + ((B p).card - 1) :=
    stepCol_spec B hpos le_rfl
  have hgt0 (q : Fin k) (hpq : p < q) : (B q).card = 0 := by
    have := hspec.2; have := prevStepCount_add_le_of_lt B hpq
    have := prevStepCount_add_le_prefixStepCount B q; have := hcard q; omega
  have hrest : prefixStepCount B = prevStepCount B p + ((B p).card - 1) :=
    le_antisymm hspec.2 (prevStepCount_add_le_prefixStepCount B p)
  have hu_eq : stepOffset B (prefixStepCount B) = (B p).card - 1 := by
    rw [stepOffset_def]; exact Nat.sub_eq_of_eq_add (hrest.trans (add_comm _ _))
  have h2 : 2 ≤ (B p).card := two_le_card_stepCol B hpos le_rfl
  ext j r
  rw [prefixBlockDesign_apply_of_mem B hpos le_rfl j,
    show stepCol B (prefixStepCount B) = p from rfl]
  rcases lt_trichotomy j p with hj_lt | hj_eq | hj_gt
  · simp [hj_lt]
  · simp only [hj_eq, lt_self_iff_false, ↓reduceIte, hu_eq, List.mem_toFinset]
    rw [Nat.sub_add_cancel (by omega), ← length_sortedBlock (B p), List.take_length,
      mem_sortedBlock_iff]
  · simp [not_lt_of_gt hj_gt, ne_of_gt hj_gt, Finset.card_eq_zero.mp (hgt0 j hj_gt)]

/-- Lexicographic step factorization: for every `2l`-cycle chain `L` in `B`, there is a prefix
step `1 ≤ e ≤ prefixStepCount B`, a step index `t₀ : ZMod l`, and `i < stepOffset B e` such that
the edge at `t₀` lies in `stepCol B e` and joins `(sortedBlock (B p))[i]` and
`(sortedBlock (B p))[stepOffset B e]`, while every edge of `L` lies in `prefixBlockDesign B e`. -/
theorem exists_step_factorization_of_cycleChain {v k l : ℕ} [NeZero k] [NeZero l]
    {B : BlockDesign v k} (L : CycleChain B l) :
    ∃ (e : ℕ) (_he1 : 1 ≤ e) (_hen : e ≤ prefixStepCount B) (t₀ : ZMod l) (i : ℕ),
      L.colIdx t₀ = stepCol B e ∧ i < stepOffset B e ∧
      (∃ (hi : i < (sortedBlock (B (stepCol B e))).length)
         (hu : stepOffset B e < (sortedBlock (B (stepCol B e))).length),
        (L.rowIdx t₀ = (sortedBlock (B (stepCol B e)))[i]'hi ∧
          L.rowIdx (t₀ + 1) = (sortedBlock (B (stepCol B e)))[stepOffset B e]'hu) ∨
        (L.rowIdx (t₀ + 1) = (sortedBlock (B (stepCol B e)))[i]'hi ∧
          L.rowIdx t₀ = (sortedBlock (B (stepCol B e)))[stepOffset B e]'hu)) ∧
      (∀ t : ZMod l, L.rowIdx t ∈ prefixBlockDesign B e (L.colIdx t) ∧
        L.rowIdx (t + 1) ∈ prefixBlockDesign B e (L.colIdx t)) := by
  let cols : Finset (Fin k) := Finset.univ.image L.colIdx
  have hcols_ne : cols.Nonempty := ⟨L.colIdx 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  let p := cols.max' hcols_ne
  have hcol_le (t : ZMod l) : L.colIdx t ≤ p :=
    Finset.le_max' cols _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  let Tp : Finset (ZMod l) := Finset.univ.filter fun t ↦ L.colIdx t = p
  have hTp_ne : Tp.Nonempty :=
    let ⟨t, _, ht⟩ := Finset.mem_image.mp (Finset.max'_mem cols hcols_ne)
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    Tp.exists_max_image (fun t ↦ max (L.rowIdx t) (L.rowIdx (t + 1))) hTp_ne
  have ht₀_col : L.colIdx t₀ = p := (Finset.mem_filter.mp ht₀_mem).2
  let r_max := max (L.rowIdx t₀) (L.rowIdx (t₀ + 1))
  let r_min := min (L.rowIdx t₀) (L.rowIdx (t₀ + 1))
  have hr_lt : r_min < r_max := min_lt_max.mpr (L.row_ne_next t₀)
  have hmem_m (r : Fin v) (hr : r = L.rowIdx t₀ ∨ r = L.rowIdx (t₀ + 1)) : r ∈ B p := by
    rw [← ht₀_col]; rcases hr with rfl | rfl; exacts [L.row_mem_left t₀, L.row_mem_right t₀]
  obtain ⟨i, hi, hxi⟩ :=
    List.mem_iff_getElem.mp ((mem_sortedBlock_iff (B p) r_min).mpr (hmem_m _ (min_choice _ _)))
  obtain ⟨u, hu, hxu⟩ :=
    List.mem_iff_getElem.mp ((mem_sortedBlock_iff (B p) r_max).mpr (hmem_m _ (max_choice _ _)))
  have hiu : i < u := by
    by_contra hge
    have hle := (sortedBlock_getElem_le_iff (B p) hu hi).mpr (Nat.le_of_not_gt hge)
    rw [hxu, hxi] at hle; exact absurd hle (not_le_of_gt hr_lt)
  obtain ⟨he1, hen, hstepCol, hstepOffset⟩ :=
    stepCol_prevStepCount_add B p (u := u) (by omega) (by rwa [← length_sortedBlock (B p)])
  let e := prevStepCount B p + u
  have hget_eq {c₁ c₂ : Fin k} (hc : c₁ = c₂) {a b : ℕ} (hab : a = b) (ha) (hb) :
      (sortedBlock (B c₁))[a]'ha = (sortedBlock (B c₂))[b]'hb := by subst hc; subst hab; rfl
  have hi' : i < (sortedBlock (B (stepCol B e))).length := by rwa [hstepCol]
  have hu' : stepOffset B e < (sortedBlock (B (stepCol B e))).length := by
    rwa [hstepCol, hstepOffset]
  have h1 := hxi.symm.trans (hget_eq hstepCol.symm rfl hi hi')
  have h2 := hxu.symm.trans (hget_eq hstepCol.symm hstepOffset.symm hu hu')
  have hsub (t : ZMod l) (r : Fin v) (hrB : r ∈ B (L.colIdx t))
      (hrp : L.colIdx t = p → r ≤ r_max) : r ∈ prefixBlockDesign B e (L.colIdx t) := by
    rw [prefixBlockDesign_apply_of_mem B he1 hen (L.colIdx t), hstepCol, hstepOffset]
    rcases lt_or_eq_of_le (hcol_le t) with hlt | heq
    · simp [hlt, hrB]
    · simp only [lt_self_iff_false, ↓reduceIte, heq, List.mem_toFinset, List.mem_take_iff_getElem]
      obtain ⟨a, ha, hxa⟩ :=
        List.mem_iff_getElem.mp ((mem_sortedBlock_iff (B p) r).mpr (heq ▸ hrB))
      have hau : a ≤ u := by
        rw [← hxa, ← hxu] at hrp; exact (sortedBlock_getElem_le_iff (B p) ha hu).mp (hrp heq)
      exact ⟨a, lt_min (Nat.lt_succ_of_le hau) ha, hxa⟩
  refine ⟨e, he1, hen, t₀, i, by rw [hstepCol, ht₀_col], by rw [hstepOffset]; exact hiu,
    ⟨hi', hu', (lt_or_gt_of_ne (L.row_ne_next t₀)).elim
      (fun h ↦ Or.inl ⟨(min_eq_left_of_lt h).symm.trans h1,
        (max_eq_right_of_lt h).symm.trans h2⟩)
      (fun h ↦ Or.inr ⟨(min_eq_right_of_lt h).symm.trans h1,
        (max_eq_left_of_lt h).symm.trans h2⟩)⟩,
    fun t ↦ ⟨hsub t _ (L.row_mem_left t) fun h ↦
        le_trans (le_max_left _ _) (ht₀_max t (by simp [Tp, h])),
      hsub t _ (L.row_mem_right t) fun h ↦
        le_trans (le_max_right _ _) (ht₀_max t (by simp [Tp, h]))⟩⟩

/-- Worked Section 4 example (`ℬ = [{0, 1, 2}, {2, 3, 4, 5}]` on `Fin 6`):
`prefixStepCount ℬ = 5` and `prefixBlockDesign ℬ e` for `e = 1, ..., 5` matches the exact prefix
sequence `ℬ^{(1)}, ..., ℬ^{(5)} = ℬ` of the paper. -/
theorem prefixBlockDesign_section4_example :
    let B : BlockDesign 6 2 :=
      fun j ↦ if j = 0 then ({0, 1, 2} : Finset (Fin 6)) else ({2, 3, 4, 5} : Finset (Fin 6))
    prefixStepCount B = 5 ∧
      prefixBlockDesign B 1 0 = {0, 1} ∧ prefixBlockDesign B 1 1 = ∅ ∧
      prefixBlockDesign B 2 0 = {0, 1, 2} ∧ prefixBlockDesign B 2 1 = ∅ ∧
      prefixBlockDesign B 3 0 = {0, 1, 2} ∧ prefixBlockDesign B 3 1 = {2, 3} ∧
      prefixBlockDesign B 4 0 = {0, 1, 2} ∧ prefixBlockDesign B 4 1 = {2, 3, 4} ∧
      prefixBlockDesign B 5 = B := by
  let B : BlockDesign 6 2 :=
    fun j ↦ if j = 0 then ({0, 1, 2} : Finset (Fin 6)) else ({2, 3, 4, 5} : Finset (Fin 6))
  have hB0 : B 0 = {0, 1, 2} := rfl; have hc0 : (B 0).card = 3 := by rw [hB0]; decide
  have hB1 : B 1 = {2, 3, 4, 5} := rfl; have hc1 : (B 1).card = 4 := by rw [hB1]; decide
  have hn : prefixStepCount B = 5 := by rw [prefixStepCount_def, Fin.sum_univ_two, hc0, hc1]
  have hp1 : prevStepCount B 1 = 2 := by
    simpa [hc0] using prevStepCount_succ B (p := (0 : Fin 2)) (by decide)
  have hs0 : sortedBlock ({0, 1, 2} : Finset (Fin 6)) = [0, 1, 2] :=
    sortedBlock_eq_of_pairwise _ _ (by decide) (by decide)
  have hs1 : sortedBlock ({2, 3, 4, 5} : Finset (Fin 6)) = [2, 3, 4, 5] :=
    sortedBlock_eq_of_pairwise _ _ (by decide) (by decide)
  have hb1 := stepCol_prevStepCount_add B 0 (u := 1) le_rfl (by omega)
  have hb2 := stepCol_prevStepCount_add B 0 (u := 2) (by decide) (by omega)
  have hb3 := stepCol_prevStepCount_add B 1 (u := 1) le_rfl (by omega)
  have hb4 := stepCol_prevStepCount_add B 1 (u := 2) (by decide) (by omega)
  rw [prevStepCount_zero, zero_add] at hb1 hb2; rw [hp1] at hb3 hb4
  have hlast : prefixBlockDesign B 5 = B :=
    hn ▸ prefixBlockDesign_last B (by omega) fun j ↦ by fin_cases j <;> simp [hc0, hc1]
  refine ⟨hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlast⟩ <;>
    rw [prefixBlockDesign_apply_of_mem B (by omega) (by omega)] <;>
    simp [hb1.2.2.1, hb1.2.2.2, hb2.2.2.1, hb2.2.2.2, hb3.2.2.1, hb3.2.2.2,
      hb4.2.2.1, hb4.2.2.2, hB0, hB1, hs0, hs1]

end PrefixBlockDesigns

/-! ### Part 2: Algorithm 1 and Cycle-Count Correctness -/

section Algorithm1

/-- Lifts a `2l`-cycle chain in a subdesign `B₁` along `∀ j, B₁ j ⊆ B₂ j` to `B₂`. -/
def liftCycleChain {v k l : ℕ} [NeZero l] {B₁ B₂ : BlockDesign v k}
    (hsub : ∀ j, B₁ j ⊆ B₂ j) (L : CycleChain B₁ l) : CycleChain B₂ l where
  rowIdx := L.rowIdx; colIdx := L.colIdx
  row_mem_left t := hsub (L.colIdx t) (L.row_mem_left t)
  row_mem_right t := hsub (L.colIdx t) (L.row_mem_right t)
  row_ne_next := L.row_ne_next; col_ne_next := L.col_ne_next

/-- Row-index preservation for `liftCycleChain`. -/
@[simp] theorem liftCycleChain_rowIdx {v k l : ℕ} [NeZero l] {B₁ B₂ : BlockDesign v k}
    (hsub : ∀ j, B₁ j ⊆ B₂ j) (L : CycleChain B₁ l) (t : ZMod l) :
    (liftCycleChain hsub L).rowIdx t = L.rowIdx t := by rfl

/-- Column-index preservation for `liftCycleChain`. -/
@[simp] theorem liftCycleChain_colIdx {v k l : ℕ} [NeZero l] {B₁ B₂ : BlockDesign v k}
    (hsub : ∀ j, B₁ j ⊆ B₂ j) (L : CycleChain B₁ l) (t : ZMod l) :
    (liftCycleChain hsub L).colIdx t = L.colIdx t := by rfl

/-- Injectivity of `liftCycleChain`. -/
theorem liftCycleChain_injective {v k l : ℕ} [NeZero l] {B₁ B₂ : BlockDesign v k}
    (hsub : ∀ j, B₁ j ⊆ B₂ j) : Function.Injective (liftCycleChain (l := l) hsub) :=
  fun _ _ h ↦ CycleChain.ext
    (funext fun t ↦ congr_arg (·.rowIdx t) h) (funext fun t ↦ congr_arg (·.colIdx t) h)

/-- Lifting preserves `IsQCCycleChain`. -/
theorem isQCCycleChain_liftCycleChain {m v k l : ℕ} [NeZero l] {B₁ B₂ : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (hsub : ∀ j, B₁ j ⊆ B₂ j) (L : CycleChain B₁ l) :
    IsQCCycleChain S (liftCycleChain hsub L) ↔ IsQCCycleChain S L := by
  rw [isQCCycleChain_iff, isQCCycleChain_iff, qcChainSum_def, qcChainSum_def]; simp

/-- Lifting preserves `IsAllowableQCChain`. -/
theorem isAllowableQCChain_liftCycleChain {m v k l : ℕ} [NeZero m] [NeZero l]
    {B₁ B₂ : BlockDesign v k} (S : Fin v → Fin k → ZMod m)
    (hsub : ∀ j, B₁ j ⊆ B₂ j) (L : CycleChain B₁ l) :
    IsAllowableQCChain S (liftCycleChain hsub L) ↔ IsAllowableQCChain S L := by
  rw [isAllowableQCChain_iff, isAllowableQCChain_iff, isQCCycleChain_liftCycleChain]
  simp only [qcRowDiff_def, qcColDiff_def, liftCycleChain_rowIdx, liftCycleChain_colIdx]

/-- Lifting preserves `minChainPeriod`. -/
theorem minChainPeriod_liftCycleChain {v k l : ℕ} [NeZero l] {B₁ B₂ : BlockDesign v k}
    (hsub : ∀ j, B₁ j ⊆ B₂ j) (L : CycleChain B₁ l) :
    minChainPeriod (liftCycleChain hsub L) = minChainPeriod L := by
  have hp (e : ℕ) : IsChainPeriod (liftCycleChain hsub L) e ↔ IsChainPeriod L e := by
    rw [isChainPeriod_iff, isChainPeriod_iff]; simp
  exact Nat.le_antisymm (minChainPeriod_le_of_isChainPeriod ((hp _).mpr (minChainPeriod_spec L)))
    (minChainPeriod_le_of_isChainPeriod ((hp _).mp (minChainPeriod_spec _)))

/-- Lifting preserves `chainRepetition`. -/
theorem chainRepetition_liftCycleChain {v k l : ℕ} [NeZero l] {B₁ B₂ : BlockDesign v k}
    (hsub : ∀ j, B₁ j ⊆ B₂ j) (L : CycleChain B₁ l) :
    chainRepetition (liftCycleChain hsub L) = chainRepetition L := by
  rw [chainRepetition_def, chainRepetition_def, minChainPeriod_liftCycleChain]

/-- Lifting commutes with `rotateChain`. -/
@[simp] theorem rotateChain_liftCycleChain {v k l : ℕ} [NeZero l] {B₁ B₂ : BlockDesign v k}
    (hsub : ∀ j, B₁ j ⊆ B₂ j) (L : CycleChain B₁ l) (s : ZMod l) :
    rotateChain (liftCycleChain hsub L) s = liftCycleChain hsub (rotateChain L s) := by
  ext <;> simp

/-- Lifting commutes with `reverseChain`. -/
@[simp] theorem reverseChain_liftCycleChain {v k l : ℕ} [NeZero l] {B₁ B₂ : BlockDesign v k}
    (hsub : ∀ j, B₁ j ⊆ B₂ j) (L : CycleChain B₁ l) :
    reverseChain (liftCycleChain hsub L) = liftCycleChain hsub (reverseChain L) := by ext <;> simp

/-- Lifting preserves and reflects `IsomorphicChains`. -/
theorem isomorphicChains_liftCycleChain {v k l : ℕ} [NeZero l] {B₁ B₂ : BlockDesign v k}
    (hsub : ∀ j, B₁ j ⊆ B₂ j) (L₁ L₂ : CycleChain B₁ l) :
    IsomorphicChains (liftCycleChain hsub L₁) (liftCycleChain hsub L₂) ↔
      IsomorphicChains L₁ L₂ := by
  rw [isomorphicChains_iff, isomorphicChains_iff]
  simp only [rotateChain_liftCycleChain, reverseChain_liftCycleChain,
    (liftCycleChain_injective hsub).eq_iff]

/-- Candidate allowable `2l`-cycle chains discovered at Algorithm 1 step `e`: chains in
`prefixBlockDesign B e` lifted to `B` whose initial segment `(rowIdx 0, colIdx 0, rowIdx 1)`
starts from `(xs[i], p, xs[j])` with `0 ≤ i < j ≤ u`. -/
def algStepCandidates {m v k : ℕ} [NeZero m] (B : BlockDesign v k)
    (S : Fin v → Fin k → ZMod m) (l : ℕ) [NeZero l] (e : ℕ) : Finset (CycleChain B l) :=
  if h : 1 ≤ e ∧ e ≤ prefixStepCount B then
    let _ : NeZero k := ⟨neZero_of_prefixStepCount h⟩
    let p := stepCol B e; let u := stepOffset B e; let xs := sortedBlock (B p)
    (Finset.univ.image (liftCycleChain (prefixBlockDesign_subset B h.1 h.2))).filter fun L ↦
      IsAllowableQCChain S L ∧
        ∃ ij ∈ Finset.range (u + 1) ×ˢ Finset.range (u + 1), ij.1 < ij.2 ∧
          xs[ij.1]? = some (L.rowIdx 0) ∧ L.colIdx 0 = p ∧ xs[ij.2]? = some (L.rowIdx 1)
  else ∅

/-- Frontier allowable `2l`-cycle chains at step `e`: chains in `prefixBlockDesign B e` lifted to
`B` starting from `(xs[i], p, xs[u])` with `0 ≤ i < u`. -/
def algFrontierCandidates {m v k : ℕ} [NeZero m] (B : BlockDesign v k)
    (S : Fin v → Fin k → ZMod m) (l : ℕ) [NeZero l] (e : ℕ) : Finset (CycleChain B l) :=
  if h : 1 ≤ e ∧ e ≤ prefixStepCount B then
    let _ : NeZero k := ⟨neZero_of_prefixStepCount h⟩
    let p := stepCol B e; let u := stepOffset B e; let xs := sortedBlock (B p)
    (Finset.univ.image (liftCycleChain (prefixBlockDesign_subset B h.1 h.2))).filter fun L ↦
      IsAllowableQCChain S L ∧ ∃ i ∈ Finset.range u,
        xs[i]? = some (L.rowIdx 0) ∧ L.colIdx 0 = p ∧ xs[u]? = some (L.rowIdx 1)
  else ∅

/-- Membership characterization for `algStepCandidates`. -/
theorem mem_algStepCandidates_iff {m v k l : ℕ} [NeZero m] [NeZero k] [NeZero l]
    (B : BlockDesign v k) (S : Fin v → Fin k → ZMod m) {e : ℕ}
    (he1 : 1 ≤ e) (hen : e ≤ prefixStepCount B) (L : CycleChain B l) :
    L ∈ algStepCandidates B S l e ↔
      (∃ L₀ : CycleChain (prefixBlockDesign B e) l,
        liftCycleChain (prefixBlockDesign_subset B he1 hen) L₀ = L) ∧
      IsAllowableQCChain S L ∧
      ∃ i < stepOffset B e + 1, ∃ j < stepOffset B e + 1, i < j ∧
        ∃ (hi : i < (sortedBlock (B (stepCol B e))).length)
          (hj : j < (sortedBlock (B (stepCol B e))).length),
          L.rowIdx 0 = (sortedBlock (B (stepCol B e)))[i]'hi ∧
          L.colIdx 0 = stepCol B e ∧ L.rowIdx 1 = (sortedBlock (B (stepCol B e)))[j]'hj := by
  have h : 1 ≤ e ∧ e ≤ prefixStepCount B := ⟨he1, hen⟩
  simp only [algStepCandidates, h, ↓reduceDIte, Finset.mem_filter, Finset.mem_image,
    Finset.mem_univ, true_and, Prod.exists, Finset.mem_product, Finset.mem_range,
    List.getElem?_eq_some_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨i, j, ⟨hi', hj'⟩, hij, ⟨hi, hxi⟩, hcol, ⟨hj, hxj⟩⟩ ↦
        ⟨i, hi', j, hj', hij, hi, hj, hxi.symm, hcol, hxj.symm⟩,
     fun ⟨i, hi', j, hj', hij, hi, hj, hrow0, hcol, hrow1⟩ ↦
        ⟨i, j, ⟨hi', hj'⟩, hij, ⟨hi, hrow0.symm⟩, hcol, ⟨hj, hrow1.symm⟩⟩⟩

/-- Membership characterization for `algFrontierCandidates`. -/
theorem mem_algFrontierCandidates_iff {m v k l : ℕ} [NeZero m] [NeZero k] [NeZero l]
    (B : BlockDesign v k) (S : Fin v → Fin k → ZMod m) {e : ℕ}
    (he1 : 1 ≤ e) (hen : e ≤ prefixStepCount B) (L : CycleChain B l) :
    L ∈ algFrontierCandidates B S l e ↔
      (∃ L₀ : CycleChain (prefixBlockDesign B e) l,
        liftCycleChain (prefixBlockDesign_subset B he1 hen) L₀ = L) ∧
      IsAllowableQCChain S L ∧ ∃ i < stepOffset B e,
        ∃ (hi : i < (sortedBlock (B (stepCol B e))).length)
          (hu : stepOffset B e < (sortedBlock (B (stepCol B e))).length),
          L.rowIdx 0 = (sortedBlock (B (stepCol B e)))[i]'hi ∧ L.colIdx 0 = stepCol B e ∧
          L.rowIdx 1 = (sortedBlock (B (stepCol B e)))[stepOffset B e]'hu := by
  have h : 1 ≤ e ∧ e ≤ prefixStepCount B := ⟨he1, hen⟩
  simp only [algFrontierCandidates, h, ↓reduceDIte, Finset.mem_filter, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_range, List.getElem?_eq_some_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨i, hi', ⟨hi, hxi⟩, hcol, ⟨hu, hxu⟩⟩ ↦ ⟨i, hi', hi, hu, hxi.symm, hcol, hxu.symm⟩,
     fun ⟨i, hi', hi, hu, hrow0, hcol, hrow1⟩ ↦
       ⟨i, hi', ⟨hi, hrow0.symm⟩, hcol, ⟨hu, hrow1.symm⟩⟩⟩

/-- Every frontier candidate belongs to `algStepCandidates`. -/
theorem algFrontierCandidates_subset_algStepCandidates {m v k l : ℕ} [NeZero m] [NeZero l]
    (B : BlockDesign v k) (S : Fin v → Fin k → ZMod m) (e : ℕ) :
    algFrontierCandidates B S l e ⊆ algStepCandidates B S l e := by
  intro L hL; by_cases h : 1 ≤ e ∧ e ≤ prefixStepCount B
  · have _ : NeZero k := ⟨neZero_of_prefixStepCount h⟩
    rcases (mem_algFrontierCandidates_iff B S h.1 h.2 L).mp hL with
      ⟨hlift, hallow, i, hi_lt, hi, hu, hrow0, hcol, hrow1⟩
    exact (mem_algStepCandidates_iff B S h.1 h.2 L).mpr ⟨hlift, hallow, i,
      Nat.lt_succ_of_lt hi_lt, stepOffset B e, Nat.lt_succ_self _, hi_lt, hi, hu, hrow0,
      hcol, hrow1⟩
  · simp [algFrontierCandidates, h] at hL

/-- Deduplicating insertion step of Algorithm 1: adds `L` to `acc` iff `L` is not dihedrally
isomorphic to any chain currently in `acc`. -/
def algDedupInsert {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (acc : Finset (CycleChain B l)) (L : CycleChain B l) : Finset (CycleChain B l) :=
  if ∀ L' ∈ acc, ¬ IsomorphicChains L L' then insert L acc else acc

/-- Definitional expansion of `algDedupInsert`. -/
theorem algDedupInsert_def {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (acc : Finset (CycleChain B l)) (L : CycleChain B l) :
    algDedupInsert acc L =
      if ∀ L' ∈ acc, ¬ IsomorphicChains L L' then insert L acc else acc := by rfl

private theorem subset_algDedupInsert {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (acc : Finset (CycleChain B l)) (L : CycleChain B l) : acc ⊆ algDedupInsert acc L := by
  rw [algDedupInsert_def]; split_ifs; exacts [Finset.subset_insert L acc, Finset.Subset.refl _]

private theorem subset_foldl_algDedupInsert {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (xs : List (CycleChain B l)) (acc : Finset (CycleChain B l)) :
    acc ⊆ xs.foldl algDedupInsert acc := by
  induction xs generalizing acc with
  | nil => exact Finset.Subset.refl _
  | cons _ _ ih => exact (subset_algDedupInsert acc _).trans (ih _)

private theorem mem_foldl_algDedupInsert_prop {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (P : CycleChain B l → Prop) (xs : List (CycleChain B l)) (acc : Finset (CycleChain B l))
    (hacc : ∀ L ∈ acc, P L) (hxs : ∀ L ∈ xs, P L) :
    ∀ L ∈ xs.foldl algDedupInsert acc, P L := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons _ _ ih =>
    refine ih _ (fun L hL ↦ ?_) fun L hL ↦ hxs L (by simp [hL])
    rw [algDedupInsert_def] at hL; split_ifs at hL
    · rcases Finset.mem_insert.mp hL with rfl | hL'; exacts [hxs L (by simp), hacc L hL']
    · exact hacc L hL

private theorem foldl_algDedupInsert_pairwise_nonisomorphic {v k l : ℕ} [NeZero l]
    {B : BlockDesign v k} (xs : List (CycleChain B l)) (acc : Finset (CycleChain B l))
    (hacc : ∀ L₁ ∈ acc, ∀ L₂ ∈ acc, IsomorphicChains L₁ L₂ → L₁ = L₂) :
    ∀ L₁ ∈ xs.foldl algDedupInsert acc, ∀ L₂ ∈ xs.foldl algDedupInsert acc,
      IsomorphicChains L₁ L₂ → L₁ = L₂ := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons _ _ ih =>
    refine ih _ fun L₁ hL₁ L₂ hL₂ hiso ↦ ?_
    rw [algDedupInsert_def] at hL₁ hL₂; split_ifs at hL₁ hL₂ with hfresh
    · rcases Finset.mem_insert.mp hL₁ with rfl | h1 <;>
        rcases Finset.mem_insert.mp hL₂ with rfl | h2
      exacts [rfl, absurd hiso (hfresh L₂ h2),
        absurd (isomorphicChains_comm.mp hiso) (hfresh L₁ h1), hacc L₁ h1 L₂ h2 hiso]
    · exact hacc L₁ hL₁ L₂ hL₂ hiso

private theorem exists_mem_foldl_algDedupInsert_isomorphic {v k l : ℕ} [NeZero l]
    {B : BlockDesign v k} (xs : List (CycleChain B l)) (acc : Finset (CycleChain B l))
    {L : CycleChain B l} (hL : L ∈ xs) :
    ∃ L' ∈ xs.foldl algDedupInsert acc, IsomorphicChains L L' := by
  induction xs generalizing acc with
  | nil => simp at hL
  | cons x xs ih =>
    rcases List.mem_cons.mp hL with rfl | hL'
    · by_cases hfresh : ∀ L' ∈ acc, ¬ IsomorphicChains L L'
      · exact ⟨L, subset_foldl_algDedupInsert xs _ (by
          rw [algDedupInsert_def, ite_eq_left_iff.mpr (absurd hfresh)]
          exact Finset.mem_insert_self L acc), isomorphicChains_refl L⟩
      · push Not at hfresh; obtain ⟨L', hL'mem, hiso⟩ := hfresh
        exact ⟨L', subset_foldl_algDedupInsert xs _ (subset_algDedupInsert acc L hL'mem), hiso⟩
    · exact ih (algDedupInsert acc x) hL'

/-- The transversal `𝒜` of non-isomorphic allowable `2l`-cycle chains computed by Algorithm 1. -/
def algChainClasses {m v k : ℕ} [NeZero m] (B : BlockDesign v k)
    (S : Fin v → Fin k → ZMod m) (l : ℕ) [NeZero l] : Finset (CycleChain B l) :=
  ((Finset.Icc 1 (prefixStepCount B)).sort (· ≤ ·)).foldl
    (fun acc e ↦ ((algStepCandidates B S l e).sort (· ≤ ·)).foldl algDedupInsert acc) ∅

/-- Definitional expansion of `algChainClasses`. -/
theorem algChainClasses_def {m v k : ℕ} [NeZero m] (B : BlockDesign v k)
    (S : Fin v → Fin k → ZMod m) (l : ℕ) [NeZero l] :
    algChainClasses B S l =
      ((Finset.Icc 1 (prefixStepCount B)).sort (· ≤ ·)).foldl
        (fun acc e ↦ ((algStepCandidates B S l e).sort (· ≤ ·)).foldl algDedupInsert acc)
        ∅ := by rfl

/-- Number of `2l`-cycles in `PaperLib.InformationTheory.tannerGraph (qcParityCheckMatrix m B S)`
returned by Algorithm 1 (`∑ L ∈ 𝒜, m / chainRepetition L`). -/
noncomputable def countQCCyclesAlg {m v k : ℕ} [NeZero m] (B : BlockDesign v k)
    (S : Fin v → Fin k → ZMod m) (l : ℕ) [NeZero l] : ℕ :=
  ∑ L ∈ algChainClasses B S l, m / chainRepetition L

/-- Definitional expansion of `countQCCyclesAlg`. -/
theorem countQCCyclesAlg_def {m v k : ℕ} [NeZero m] (B : BlockDesign v k)
    (S : Fin v → Fin k → ZMod m) (l : ℕ) [NeZero l] :
    countQCCyclesAlg B S l = ∑ L ∈ algChainClasses B S l, m / chainRepetition L := by rfl

private theorem foldl_step_invariant {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (cand : ℕ → Finset (CycleChain B l)) (P : Finset (CycleChain B l) → Prop)
    (hstep : ∀ acc e, P acc → P (((cand e).sort (· ≤ ·)).foldl algDedupInsert acc))
    (es : List ℕ) (acc : Finset (CycleChain B l)) (hacc : P acc) :
    P (es.foldl (fun a e ↦ ((cand e).sort (· ≤ ·)).foldl algDedupInsert a) acc) := by
  induction es generalizing acc with
  | nil => exact hacc
  | cons _ _ ih => exact ih _ (hstep _ _ hacc)

/-- Every cycle chain returned by `algChainClasses` is an allowable QC cycle chain. -/
theorem mem_algChainClasses_allowable {m v k l : ℕ} [NeZero m] [NeZero l]
    (B : BlockDesign v k) (S : Fin v → Fin k → ZMod m) {L : CycleChain B l}
    (hL : L ∈ algChainClasses B S l) : IsAllowableQCChain S L := by
  rw [algChainClasses_def] at hL
  refine foldl_step_invariant (algStepCandidates B S l) (fun s ↦ ∀ C ∈ s, IsAllowableQCChain S C)
    (fun acc e hacc ↦ mem_foldl_algDedupInsert_prop _ _ acc hacc fun C hC ↦ ?_)
    _ ∅ (fun _ h ↦ absurd h (Finset.notMem_empty _)) L hL
  rw [Finset.mem_sort] at hC
  by_cases h : 1 ≤ e ∧ e ≤ prefixStepCount B
  · have _ : NeZero k := ⟨neZero_of_prefixStepCount h⟩
    exact ((mem_algStepCandidates_iff B S h.1 h.2 C).mp hC).2.1
  · simp [algStepCandidates, h] at hC

/-- Any two isomorphic chains in `algChainClasses` must be identical. -/
theorem algChainClasses_pairwise_nonisomorphic {m v k l : ℕ} [NeZero m] [NeZero l]
    (B : BlockDesign v k) (S : Fin v → Fin k → ZMod m)
    {L₁ L₂ : CycleChain B l} (h₁ : L₁ ∈ algChainClasses B S l) (h₂ : L₂ ∈ algChainClasses B S l)
    (hiso : IsomorphicChains L₁ L₂) : L₁ = L₂ := by
  rw [algChainClasses_def] at h₁ h₂
  exact foldl_step_invariant (algStepCandidates B S l)
    (fun s ↦ ∀ A ∈ s, ∀ C ∈ s, IsomorphicChains A C → A = C)
    (fun acc _ hacc ↦ foldl_algDedupInsert_pairwise_nonisomorphic _ acc hacc)
    _ ∅ (fun _ h ↦ absurd h (Finset.notMem_empty _)) L₁ h₁ L₂ h₂ hiso

/-- Completeness of Algorithm 1: every allowable QC cycle chain in `B` is dihedrally isomorphic to
some chain in `algChainClasses B S l`. -/
theorem algChainClasses_complete {m v k l : ℕ} [NeZero m] [NeZero l]
    (B : BlockDesign v k) (S : Fin v → Fin k → ZMod m) {L : CycleChain B l}
    (hallow : IsAllowableQCChain S L) :
    ∃ L' ∈ algChainClasses B S l, IsomorphicChains L L' := by
  have hk : NeZero k := ⟨Nat.ne_of_gt (Fin.pos (L.colIdx 0))⟩
  obtain ⟨e, he1, hen, t₀, i, hcol, hiu, ⟨hi, hu, hcase⟩, hmem⟩ :=
    exists_step_factorization_of_cycleChain L
  let B' := prefixBlockDesign B e
  have hfront (L' : CycleChain B l) (hiso : IsomorphicChains L L')
      (hB' : ∀ t, L'.rowIdx t ∈ B' (L'.colIdx t) ∧ L'.rowIdx (t + 1) ∈ B' (L'.colIdx t))
      (hr0 : L'.rowIdx 0 = (sortedBlock (B (stepCol B e)))[i]'hi)
      (hc0 : L'.colIdx 0 = stepCol B e)
      (hr1 : L'.rowIdx 1 = (sortedBlock (B (stepCol B e)))[stepOffset B e]'hu) :
      L' ∈ algFrontierCandidates B S l e :=
    (mem_algFrontierCandidates_iff B S he1 hen L').mpr
      ⟨⟨⟨L'.rowIdx, L'.colIdx, fun t ↦ (hB' t).1, fun t ↦ (hB' t).2,
          L'.row_ne_next, L'.col_ne_next⟩, by ext t <;> rfl⟩,
        isAllowableQCChain_of_isomorphic S (isomorphicChains_comm.mp hiso) hallow,
        i, hiu, hi, hu, hr0, hc0, hr1⟩
  obtain ⟨Lc, hiso_Lc, hLc_front⟩ : ∃ Lc : CycleChain B l,
      IsomorphicChains L Lc ∧ Lc ∈ algFrontierCandidates B S l e := by
    rcases hcase with ⟨hrow0, hrow1⟩ | ⟨hrow1, hrow0⟩
    · let L' := rotateChain L t₀
      have hiso := isomorphicChains_comm.mp ((isomorphicChains_iff L' L).mpr ⟨t₀, Or.inl rfl⟩)
      exact ⟨L', hiso, hfront L' hiso (fun t ↦ by
          simpa only [L', rotateChain_rowIdx, rotateChain_colIdx, add_right_comm t 1 t₀]
            using hmem (t + t₀))
        (by simp [L', hrow0]) (by simp [L', hcol]) (by simp [L', add_comm, hrow1])⟩
    · let s : ZMod l := -(t₀ + 1); let L' := rotateChain (reverseChain L) s
      have hiso := isomorphicChains_comm.mp ((isomorphicChains_iff L' L).mpr ⟨s, Or.inr rfl⟩)
      refine ⟨L', hiso, hfront L' hiso (fun t ↦ ?_) (by simp [L', s, hrow1])
        (by simp [L', s, hcol]) (by simp [L', s, hrow0])⟩
      simp only [L', rotateChain_rowIdx, rotateChain_colIdx, reverseChain_rowIdx,
        reverseChain_colIdx, show -(t + 1 + s) = -(t + s) - 1 by abel]
      exact ⟨by simpa only [sub_add_cancel] using (hmem (-(t + s) - 1)).2, (hmem _).1⟩
  have hLc_step : Lc ∈ (algStepCandidates B S l e).sort (· ≤ ·) :=
    (Finset.mem_sort (· ≤ ·)).mpr (algFrontierCandidates_subset_algStepCandidates B S e hLc_front)
  have houter (es : List ℕ) (acc : Finset (CycleChain B l)) (h : e ∈ es) :
      ∃ L' ∈ es.foldl (fun a e ↦ ((algStepCandidates B S l e).sort (· ≤ ·)).foldl
        algDedupInsert a) acc, IsomorphicChains Lc L' := by
    induction es generalizing acc with
    | nil => simp at h
    | cons _ tail ih =>
      rcases List.mem_cons.mp h with rfl | htail
      · obtain ⟨L', hL'mem, hiso'⟩ := exists_mem_foldl_algDedupInsert_isomorphic _ acc hLc_step
        exact ⟨L', foldl_step_invariant _ (fun s ↦ L' ∈ s)
          (fun a _ ha ↦ subset_foldl_algDedupInsert _ a ha) tail _ hL'mem, hiso'⟩
      · exact ih _ htail
  rw [algChainClasses_def]
  obtain ⟨L', hL'mem, hiso'⟩ := houter _ ∅
    ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_Icc.mpr ⟨he1, hen⟩))
  exact ⟨L', hL'mem, isomorphicChains_trans hiso_Lc hiso'⟩

/-- Correctness of Algorithm 1: `countQCCyclesAlg B S l` equals the exact number of unoriented
`2l`-cycles in `PaperLib.InformationTheory.tannerGraph (qcParityCheckMatrix m B S)`. -/
theorem countQCCyclesAlg_eq_cycleCount {m v k l : ℕ} [NeZero m] [NeZero l]
    (B : BlockDesign v k) (S : Fin v → Fin k → ZMod m) :
    countQCCyclesAlg B S l =
      (PaperLib.InformationTheory.tannerGraph
        (qcParityCheckMatrix m B S)).cycleCount (2 * l) := by
  rw [countQCCyclesAlg_def]
  exact (cycleCount_eq_sum_cyclesOfChain S (algChainClasses B S l)
    (fun _ h ↦ mem_algChainClasses_allowable B S h) (fun _ h ↦ algChainClasses_complete B S h)
    (fun _ h₁ _ h₂ ↦ algChainClasses_pairwise_nonisomorphic B S h₁ h₂)).symm

/-- Prime-`m` corollary: when `m` is prime and `l ≤ m`, `countQCCyclesAlg B S l` equals
`m * (algChainClasses B S l).card`. -/
theorem countQCCyclesAlg_eq_mul_card_of_prime {m v k l : ℕ} [NeZero m] [NeZero l]
    (B : BlockDesign v k) (S : Fin v → Fin k → ZMod m) (hm : m.Prime) (hlm : l ≤ m) :
    countQCCyclesAlg B S l = m * (algChainClasses B S l).card := by
  rw [countQCCyclesAlg_eq_cycleCount]
  exact cycleCount_eq_mul_card_of_prime S (algChainClasses B S l)
    (fun _ h ↦ mem_algChainClasses_allowable B S h) (fun _ h ↦ algChainClasses_complete B S h)
    (fun _ h₁ _ h₂ ↦ algChainClasses_pairwise_nonisomorphic B S h₁ h₂) hm hlm

end Algorithm1

/-! ### Part 3: Section 4.1 Complexity Bounds -/

section ComplexityBounds

/-- Maximum block cardinality `b_max = max_{0 ≤ j < k} |B_j|` of a `(v, k)` block design `B`. -/
def maxBlockCard {v k : ℕ} (B : BlockDesign v k) : ℕ := Finset.univ.sup fun i ↦ (B i).card

/-- Definitional expansion of `maxBlockCard`. -/
theorem maxBlockCard_def {v k : ℕ} (B : BlockDesign v k) :
    maxBlockCard B = Finset.univ.sup fun i ↦ (B i).card := by rfl

/-- Every block cardinality `(B i).card` is bounded by `maxBlockCard B`. -/
theorem card_le_maxBlockCard {v k : ℕ} (B : BlockDesign v k) (i : Fin k) :
    (B i).card ≤ maxBlockCard B := Finset.le_sup (f := fun j ↦ (B j).card) (Finset.mem_univ i)

private def skipCode (a b : ℕ) : ℕ := if b < a then b else b - 1

private theorem skipCode_lt {M a b : ℕ} (ha : a < M) (hb : b < M) (hne : b ≠ a) :
    skipCode a b < M - 1 := by dsimp only [skipCode]; split_ifs <;> omega

private theorem skipCode_inj {a b₁ b₂ : ℕ} (hne₁ : b₁ ≠ a) (hne₂ : b₂ ≠ a)
    (h : skipCode a b₁ = skipCode a b₂) : b₁ = b₂ := by
  dsimp only [skipCode] at h; split_ifs at h <;> omega

/-- Per-step prefix-chain bound: for `1 ≤ e ≤ prefixStepCount B` with active column
`p = stepCol B e` and `2 ≤ l`, the number of `2l`-cycle chains in `prefixBlockDesign B e`
starting with `(bᵢ, p, bⱼ)` is at most `(b_max - 1)^(l - 2) * p^(l - 1)`. -/
theorem card_prefixChainsStartingAt_le {v k l : ℕ} [NeZero k] [NeZero l]
    (B : BlockDesign v k) {e : ℕ} (he1 : 1 ≤ e) (hen : e ≤ prefixStepCount B)
    (hl : 2 ≤ l) (bᵢ bⱼ : Fin v) :
    Fintype.card { L : CycleChain (prefixBlockDesign B e) l //
      L.rowIdx 0 = bᵢ ∧ L.colIdx 0 = stepCol B e ∧ L.rowIdx 1 = bⱼ } ≤
      (maxBlockCard B - 1) ^ (l - 2) * (stepCol B e).1 ^ (l - 1) := by
  let p := stepCol B e; let B' := prefixBlockDesign B e
  have hcol_le (L : CycleChain B' l) (t : ZMod l) : (L.colIdx t).1 < p.1 + 1 :=
    Nat.lt_succ_of_le (Fin.le_def.mp
      (col_le_stepCol_of_mem_prefixBlockDesign B he1 hen (L.row_mem_left t)))
  have hcol_ne (L : CycleChain B' l) (z : ZMod l) : (L.colIdx (z + 1)).1 ≠ (L.colIdx z).1 :=
    fun h ↦ L.col_ne_next z (Fin.ext h.symm)
  have hrow_bd (L : CycleChain B' l) (t : ZMod l) {r : Fin v} (hr : r ∈ B' (L.colIdx t)) :
      (sortedBlock (B' (L.colIdx t))).idxOf r < maxBlockCard B :=
    lt_of_lt_of_le (by simpa only [length_sortedBlock] using
        List.idxOf_lt_length_iff.mpr ((mem_sortedBlock_iff _ _).mpr hr))
      (le_trans (Finset.card_le_card (prefixBlockDesign_subset B he1 hen _))
        (card_le_maxBlockCard B _))
  have hrow_ne (L : CycleChain B' l) (z : ZMod l) :
      (sortedBlock (B' (L.colIdx z))).idxOf (L.rowIdx (z + 1)) ≠
      (sortedBlock (B' (L.colIdx z))).idxOf (L.rowIdx z) := fun h ↦ by
    have hget := congr_arg (fun idx ↦ (sortedBlock (B' (L.colIdx z)))[idx]?) h
    rw [List.getElem?_idxOf ((mem_sortedBlock_iff _ _).mpr (L.row_mem_right z)),
      List.getElem?_idxOf ((mem_sortedBlock_iff _ _).mpr (L.row_mem_left z)),
      Option.some.injEq] at hget
    exact (L.row_ne_next z).symm hget
  let encode :
      { L : CycleChain B' l // L.rowIdx 0 = bᵢ ∧ L.colIdx 0 = p ∧ L.rowIdx 1 = bⱼ } →
        (Fin (l - 2) → Fin (maxBlockCard B - 1)) × (Fin (l - 1) → Fin p.1) := fun x ↦
    (fun t ↦ ⟨skipCode
        ((sortedBlock (B' (x.1.colIdx ((t.1 + 1 : ℕ) : ZMod l)))).idxOf
          (x.1.rowIdx ((t.1 + 1 : ℕ) : ZMod l)))
        ((sortedBlock (B' (x.1.colIdx ((t.1 + 1 : ℕ) : ZMod l)))).idxOf
          (x.1.rowIdx (((t.1 + 1 : ℕ) : ZMod l) + 1))),
      skipCode_lt (hrow_bd x.1 _ (x.1.row_mem_left _))
        (hrow_bd x.1 _ (x.1.row_mem_right _)) (hrow_ne x.1 _)⟩,
     fun s ↦ ⟨skipCode (x.1.colIdx (s.1 : ZMod l)).1 (x.1.colIdx ((s.1 : ZMod l) + 1)).1,
      by simpa only [Nat.add_sub_cancel] using
        skipCode_lt (hcol_le x.1 _) (hcol_le x.1 _) (hcol_ne x.1 _)⟩)
  have hinj : Function.Injective encode := by
    rintro ⟨L₁, hr10, hc10, hr11⟩ ⟨L₂, hr20, hc20, hr21⟩ heq
    have hrow_code := congr_arg Prod.fst heq; have hcol_code := congr_arg Prod.snd heq
    have hcol_nat : ∀ n < l, L₁.colIdx (n : ZMod l) = L₂.colIdx (n : ZMod l) := fun n hn ↦ by
      induction n with
      | zero => simpa using hc10.trans hc20.symm
      | succ n ih =>
        have hcn := congr_arg Fin.val (ih (by omega))
        have hstep := congr_arg Fin.val (congr_fun hcol_code ⟨n, by omega⟩)
        dsimp only [encode] at hstep; rw [← hcn] at hstep; rw [Nat.cast_succ]
        exact Fin.ext (skipCode_inj (hcol_ne L₁ _) (by rw [hcn]; exact hcol_ne L₂ _) hstep)
    have hcol_all (t : ZMod l) : L₁.colIdx t = L₂.colIdx t := by
      rw [← ZMod.natCast_zmod_val t]; exact hcol_nat t.val t.val_lt
    have hrow_nat : ∀ n < l, L₁.rowIdx (n : ZMod l) = L₂.rowIdx (n : ZMod l) := fun n ↦ by
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn; match n with
        | 0 => simpa using hr10.trans hr20.symm
        | 1 => simpa using hr11.trans hr21.symm
        | m + 2 =>
          have hih := ih (m + 1) (by omega) (by omega)
          let z : ZMod l := ((m + 1 : ℕ) : ZMod l)
          have hc_eq := hcol_all z
          have hstep := congr_arg Fin.val (congr_fun hrow_code ⟨m, by omega⟩)
          dsimp only [encode] at hstep
          have hne₂ : (sortedBlock (B' (L₁.colIdx z))).idxOf (L₂.rowIdx (z + 1)) ≠
              (sortedBlock (B' (L₁.colIdx z))).idxOf (L₁.rowIdx z) := by
            dsimp only [z] at hc_eq ⊢; rw [hih, hc_eq]; exact hrow_ne L₂ z
          have hget := congr_arg (fun idx ↦ (sortedBlock (B' (L₁.colIdx z)))[idx]?) <|
            skipCode_inj (hrow_ne L₁ z) hne₂
              (by dsimp only [z] at hc_eq ⊢; rwa [← hih, ← hc_eq] at hstep)
          rw [List.getElem?_idxOf ((mem_sortedBlock_iff _ _).mpr (L₁.row_mem_right z)),
            List.getElem?_idxOf ((mem_sortedBlock_iff _ _).mpr (hc_eq ▸ L₂.row_mem_right z)),
            Option.some.injEq] at hget
          rwa [show ((m + 2 : ℕ) : ZMod l) = z + 1 by dsimp only [z]; push_cast; ring]
    exact Subtype.ext (CycleChain.ext (funext fun t ↦ by
      rw [← ZMod.natCast_zmod_val t]; exact hrow_nat t.val t.val_lt) (funext hcol_all))
  exact (Fintype.card_le_of_injective encode hinj).trans_eq (by simp [Fintype.card_prod, p])

/-- Double-sum complexity identity factoring `(b_max - 1)^(l - 2)` across both sums. -/
theorem alg1_doubleSum_complexity_eq (k l b_max : ℕ) (hl : 2 ≤ l) :
    2 * l *
        (∑ p ∈ Finset.range k, (b_max - 1) ^ (l - 2) * p ^ (l - 1) *
          ∑ p' ∈ Finset.range (p + 1), (b_max - 1) ^ (l - 2) * p' ^ (l - 1)) =
      2 * l * ∑ p ∈ Finset.range k, ∑ p' ∈ Finset.range (p + 1),
        (b_max - 1) ^ (2 * l - 4) * p ^ (l - 1) * p' ^ (l - 1) := by
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p' _ ↦ ?_
  rw [← show l - 2 + (l - 2) = 2 * l - 4 by omega, pow_add]; ring

private theorem doubleSum_range_pow_le (k l a b : ℕ) (hl : 1 ≤ l) :
    ∑ p ∈ Finset.range k, ∑ p' ∈ Finset.range (p + 1),
        (b - 1) ^ a * p ^ (l - 1) * p' ^ (l - 1) ≤ b ^ a * k ^ (2 * l) :=
  calc ∑ p ∈ Finset.range k, ∑ p' ∈ Finset.range (p + 1),
          (b - 1) ^ a * p ^ (l - 1) * p' ^ (l - 1)
      ≤ ∑ p ∈ Finset.range k, ∑ _p' ∈ Finset.range (p + 1), b ^ a * k ^ (l - 1) * k ^ (l - 1) :=
        Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun p' hp' ↦
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le b 1) a)
            (Nat.pow_le_pow_left (le_of_lt (Finset.mem_range.mp hp)) _)) (Nat.pow_le_pow_left
            (by have := Finset.mem_range.mp hp; have := Finset.mem_range.mp hp'; omega) _)
    _ = ∑ p ∈ Finset.range k, (p + 1) * (b ^ a * k ^ (l - 1) * k ^ (l - 1)) := by
        simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ ∑ _p ∈ Finset.range k, k * (b ^ a * k ^ (l - 1) * k ^ (l - 1)) :=
        Finset.sum_le_sum fun p hp ↦ Nat.mul_le_mul_right _ (Finset.mem_range.mp hp)
    _ = b ^ a * k ^ (2 * l) := by
        rw [← show 1 + 1 + (l - 1) + (l - 1) = 2 * l by omega]
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, pow_add, pow_one]; ring

/-- Polynomial upper bound `2 * l * b_max^(2l) * k^(2l)` for the Section 4.1 double sum when
`2 ≤ l` and `1 ≤ b_max`. -/
theorem alg1_doubleSum_complexity_le (k l b_max : ℕ) (hl : 2 ≤ l) (hb : 1 ≤ b_max) :
    2 * l * ∑ p ∈ Finset.range k, ∑ p' ∈ Finset.range (p + 1),
          (b_max - 1) ^ (2 * l - 4) * p ^ (l - 1) * p' ^ (l - 1) ≤
      2 * l * b_max ^ (2 * l) * k ^ (2 * l) := by
  have hle := le_trans (doubleSum_range_pow_le k l (2 * l - 4) b_max (by omega))
    (Nat.mul_le_mul_right (k ^ (2 * l)) (Nat.pow_le_pow_right hb (by omega : 2 * l - 4 ≤ 2 * l)))
  exact (Nat.mul_le_mul_left (2 * l) hle).trans_eq (by ring)

/-- Folding step tracking both the accumulated set of non-isomorphic chains and the cumulative
number of dihedral isomorphism comparisons (`2 * l` equality checks per stored class). -/
def algDedupInsertState {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (st : Finset (CycleChain B l) × ℕ) (L : CycleChain B l) : Finset (CycleChain B l) × ℕ :=
  (algDedupInsert st.1 L, st.2 + 2 * l * st.1.card)

/-- Definitional expansion of `algDedupInsertState`. -/
theorem algDedupInsertState_def {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (st : Finset (CycleChain B l) × ℕ) (L : CycleChain B l) :
    algDedupInsertState st L = (algDedupInsert st.1 L, st.2 + 2 * l * st.1.card) := by rfl

/-- Total number of chain-index comparisons performed when deduplicating candidate lists
`cand e` sequentially over `e ∈ Finset.Icc 1 (prefixStepCount B)`. -/
def algFoldComparisons {v k l : ℕ} [NeZero l] (B : BlockDesign v k)
    (cand : ℕ → Finset (CycleChain B l)) : ℕ :=
  (((Finset.Icc 1 (prefixStepCount B)).sort (· ≤ ·)).foldl
    (fun st e ↦ ((cand e).sort (· ≤ ·)).foldl algDedupInsertState st) (∅, 0)).2

/-- Definitional expansion of `algFoldComparisons`. -/
theorem algFoldComparisons_def {v k l : ℕ} [NeZero l] (B : BlockDesign v k)
    (cand : ℕ → Finset (CycleChain B l)) :
    algFoldComparisons B cand =
      (((Finset.Icc 1 (prefixStepCount B)).sort (· ≤ ·)).foldl
        (fun st e ↦ ((cand e).sort (· ≤ ·)).foldl algDedupInsertState st) (∅, 0)).2 := by rfl

private theorem foldl_algDedupInsertState_fst {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (xs : List (CycleChain B l)) (st : Finset (CycleChain B l) × ℕ) :
    (xs.foldl algDedupInsertState st).1 = xs.foldl algDedupInsert st.1 := by
  induction xs generalizing st with
  | nil => rfl
  | cons _ _ ih => simp [ih, algDedupInsertState_def]

/-- The tracked comparison state simultaneously reproduces `algChainClasses B S l`. -/
theorem algFold_fst_eq_algChainClasses {m v k l : ℕ} [NeZero m] [NeZero l]
    (B : BlockDesign v k) (S : Fin v → Fin k → ZMod m) :
    (((Finset.Icc 1 (prefixStepCount B)).sort (· ≤ ·)).foldl
      (fun st e ↦ ((algStepCandidates B S l e).sort (· ≤ ·)).foldl algDedupInsertState st)
      (∅, 0)).1 = algChainClasses B S l := by
  rw [algChainClasses_def]
  have hgen (es : List ℕ) (st : Finset (CycleChain B l) × ℕ) :
      (es.foldl (fun s e ↦ ((algStepCandidates B S l e).sort (· ≤ ·)).foldl
          algDedupInsertState s) st).1 =
        es.foldl (fun a e ↦ ((algStepCandidates B S l e).sort (· ≤ ·)).foldl
          algDedupInsert a) st.1 := by
    induction es generalizing st with
    | nil => rfl
    | cons _ _ ih => simp [ih, foldl_algDedupInsertState_fst]
  exact hgen _ (∅, 0)

private theorem foldl_algDedupInsertState_bounds {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (xs : List (CycleChain B l)) (st : Finset (CycleChain B l) × ℕ) :
    (xs.foldl algDedupInsertState st).1.card ≤ st.1.card + xs.length ∧
      (xs.foldl algDedupInsertState st).2 ≤
        st.2 + 2 * l * xs.length * (st.1.card + xs.length) := by
  induction xs generalizing st with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    set st' := algDedupInsertState st x
    have hcard1 : st'.1.card ≤ st.1.card + 1 := by
      dsimp only [st']; rw [algDedupInsertState_def, algDedupInsert_def]; split_ifs
      exacts [Finset.card_insert_le x st.1, Nat.le_succ _]
    obtain ⟨ih_card, ih_cost⟩ := ih st'
    have hst'2 : st'.2 = st.2 + 2 * l * st.1.card := by simp [st', algDedupInsertState_def]
    refine ⟨by omega, le_trans ih_cost ?_⟩
    have hA : st'.2 ≤ st.2 + 2 * l * (st.1.card + (xs.length + 1)) := by
      rw [hst'2]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    have hB := Nat.mul_le_mul_left (2 * l * xs.length)
      (by omega : st'.1.card + xs.length ≤ st.1.card + (xs.length + 1))
    exact (Nat.add_le_add hA hB).trans_eq (by ring)

private theorem algFoldComparisons_le_doubleSum {v k l : ℕ} [NeZero l]
    (B : BlockDesign v k) (cand : ℕ → Finset (CycleChain B l)) :
    algFoldComparisons B cand ≤
      2 * l * ∑ e ∈ Finset.Icc 1 (prefixStepCount B),
        (cand e).card * ∑ e' ∈ Finset.Icc 1 e, (cand e').card := by
  let n := prefixStepCount B; let es := (Finset.Icc 1 n).sort (· ≤ ·)
  have hgen (tail : List ℕ) (pref : Finset ℕ) (st : Finset (CycleChain B l) × ℕ)
      (hpref1 : ∀ e' ∈ pref, 1 ≤ e') (hpref_lt : ∀ e' ∈ pref, ∀ e ∈ tail, e' < e)
      (htail1 : ∀ e ∈ tail, 1 ≤ e) (hpw : tail.Pairwise (· < ·))
      (hcard : st.1.card ≤ ∑ e' ∈ pref, (cand e').card) (hcost : st.2 ≤
        2 * l * ∑ e' ∈ pref, (cand e').card * ∑ e'' ∈ Finset.Icc 1 e', (cand e'').card) :
      (tail.foldl (fun s e ↦ ((cand e).sort (· ≤ ·)).foldl algDedupInsertState s) st).2 ≤
        2 * l * ∑ e' ∈ pref ∪ tail.toFinset,
          (cand e').card * ∑ e'' ∈ Finset.Icc 1 e', (cand e'').card := by
    induction tail generalizing pref st with
    | nil => simpa using hcost
    | cons e tail ih =>
      simp only [List.foldl_cons]
      have hpw' := List.pairwise_cons.mp hpw; have he1 : 1 ≤ e := htail1 e (by simp)
      have he_not : e ∉ pref := fun hm ↦ Nat.lt_irrefl e (hpref_lt e hm e (by simp))
      set st' := ((cand e).sort (· ≤ ·)).foldl algDedupInsertState st
      obtain ⟨hst'_card, hst'_cost⟩ := foldl_algDedupInsertState_bounds ((cand e).sort (· ≤ ·)) st
      rw [Finset.length_sort (· ≤ ·)] at hst'_card hst'_cost
      have hcard_le : st.1.card + (cand e).card ≤ ∑ e'' ∈ Finset.Icc 1 e, (cand e'').card := by
        refine (Nat.add_le_add_right hcard _).trans ?_
        rw [add_comm _ (cand e).card, ← Finset.sum_insert (f := fun x ↦ (cand x).card) he_not]
        exact Finset.sum_le_sum_of_subset fun x hx ↦ Finset.mem_Icc.mpr <|
          (Finset.mem_insert.mp hx).elim (fun h ↦ h.symm ▸ ⟨he1, le_rfl⟩)
            fun h ↦ ⟨hpref1 x h, le_of_lt (hpref_lt x h e (by simp))⟩
      have hcost' : st'.2 ≤ 2 * l * ∑ e' ∈ insert e pref,
            (cand e').card * ∑ e'' ∈ Finset.Icc 1 e', (cand e'').card := by
        rw [Finset.sum_insert he_not, add_comm, Nat.mul_add]
        exact le_trans hst'_cost (Nat.add_le_add hcost
          (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcard_le)))
      rw [show pref ∪ (e :: tail).toFinset = insert e pref ∪ tail.toFinset by ext x; simp]
      exact ih (insert e pref) st'
        (fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ he1) (hpref1 x))
        (fun x hx y hy ↦ (Finset.mem_insert.mp hx).elim
          (fun h ↦ h ▸ hpw'.1 y hy) (fun h ↦ hpref_lt x h y (by simp [hy])))
        (fun x hx ↦ htail1 x (by simp [hx])) hpw'.2
        (by rw [Finset.sum_insert he_not, add_comm]; exact le_trans hst'_card (by omega)) hcost'
  rw [algFoldComparisons_def]
  have hespw : es.Pairwise (· < ·) := (((Finset.Icc 1 n).pairwise_sort (· ≤ ·)).and
    ((Finset.Icc 1 n).sort_nodup (· ≤ ·))).imp fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2
  have h := hgen es ∅ (∅, 0) (by simp) (by simp)
    (fun e he ↦ (Finset.mem_Icc.mp ((Finset.mem_sort (· ≤ ·)).mp he)).1) hespw (by simp) (by simp)
  rwa [show (∅ : Finset ℕ) ∪ es.toFinset = Finset.Icc 1 n by ext x; simp [es]] at h

private theorem algDoubleSum_group_by_col {v k l : ℕ} [NeZero k] [NeZero l]
    (B : BlockDesign v k) (cand : ℕ → Finset (CycleChain B l)) (colBound : Fin k → ℕ)
    (hcol : ∀ p : Fin k,
      ∑ e ∈ (Finset.Icc 1 (prefixStepCount B)).filter (fun e ↦ stepCol B e = p),
        (cand e).card ≤ colBound p) :
    2 * l * ∑ e ∈ Finset.Icc 1 (prefixStepCount B),
        (cand e).card * ∑ e' ∈ Finset.Icc 1 e, (cand e').card ≤
      2 * l * ∑ p : Fin k, colBound p * ∑ p' ∈ Finset.univ.filter (· ≤ p), colBound p' := by
  let n := prefixStepCount B
  have hinner (e : ℕ) (he : e ∈ Finset.Icc 1 n) : ∑ e' ∈ Finset.Icc 1 e, (cand e').card ≤
      ∑ p' ∈ Finset.univ.filter (· ≤ stepCol B e), colBound p' := by
    have hen := (Finset.mem_Icc.mp he).2
    let s := (Finset.Icc 1 n).filter (fun e' ↦ stepCol B e' ≤ stepCol B e)
    calc ∑ e' ∈ Finset.Icc 1 e, (cand e').card
        ≤ ∑ e' ∈ s, (cand e').card := Finset.sum_le_sum_of_subset fun e' he' ↦
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp he').1,
              le_trans (Finset.mem_Icc.mp he').2 hen⟩,
              stepCol_mono B (Finset.mem_Icc.mp he').1 (Finset.mem_Icc.mp he').2 hen⟩
      _ = ∑ p' ∈ Finset.univ.filter (· ≤ stepCol B e),
            ∑ e' ∈ s.filter (fun e' ↦ stepCol B e' = p'), (cand e').card :=
          (Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.univ.filter (· ≤ stepCol B e))
            (g := stepCol B) (f := fun e' ↦ (cand e').card) fun e' he' ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he').2⟩).symm
      _ ≤ ∑ p' ∈ Finset.univ.filter (· ≤ stepCol B e), colBound p' :=
          Finset.sum_le_sum fun p' _ ↦ le_trans (Finset.sum_le_sum_of_subset fun e' he' ↦ by
            simp only [s, Finset.mem_filter] at he' ⊢; exact ⟨he'.1.1, he'.2⟩) (hcol p')
  refine Nat.mul_le_mul_left (2 * l) ?_
  calc ∑ e ∈ Finset.Icc 1 n, (cand e).card * ∑ e' ∈ Finset.Icc 1 e, (cand e').card
      ≤ ∑ e ∈ Finset.Icc 1 n,
          (cand e).card * ∑ p' ∈ Finset.univ.filter (· ≤ stepCol B e), colBound p' :=
        Finset.sum_le_sum fun e he ↦ Nat.mul_le_mul_left _ (hinner e he)
    _ = ∑ p : Fin k, (∑ e ∈ (Finset.Icc 1 n).filter (fun e ↦ stepCol B e = p), (cand e).card) *
          ∑ p' ∈ Finset.univ.filter (· ≤ p), colBound p' := by
        rw [← Finset.sum_fiberwise (Finset.Icc 1 n) (stepCol B)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
    _ ≤ ∑ p : Fin k, colBound p * ∑ p' ∈ Finset.univ.filter (· ≤ p), colBound p' :=
        Finset.sum_le_sum fun p _ ↦ Nat.mul_le_mul_right _ (hcol p)

private theorem sum_fin_col_to_range {k : ℕ} (f : ℕ → ℕ) :
    (∑ p : Fin k, f p.1 * ∑ p' ∈ Finset.univ.filter (· ≤ p), f p'.1) =
      ∑ p ∈ Finset.range k, f p * ∑ p' ∈ Finset.range (p + 1), f p' := by
  have hinner (p : Fin k) :
      (∑ p' ∈ Finset.univ.filter (· ≤ p), f p'.1) = ∑ p' ∈ Finset.range (p.1 + 1), f p' :=
    Finset.sum_nbij Fin.val (fun _ hp' ↦ Finset.mem_coe.mpr <| Finset.mem_range.mpr <|
        Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_filter.mp hp').2))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun q hq ↦ have hqp : q ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        ⟨⟨q, lt_of_le_of_lt hqp p.isLt⟩,
         Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqp⟩), rfl⟩)
      (fun _ _ ↦ rfl)
  simp_rw [hinner]
  exact Fin.sum_univ_eq_sum_range (fun p ↦ f p * ∑ p' ∈ Finset.range (p + 1), f p') k

private theorem card_col_fiber_step {v k : ℕ} [NeZero k] (B : BlockDesign v k) (p : Fin k) :
    ((Finset.Icc 1 (prefixStepCount B)).filter (fun e ↦ stepCol B e = p)).card ≤
      maxBlockCard B - 1 := by
  let fib := (Finset.Icc 1 (prefixStepCount B)).filter (fun e ↦ stepCol B e = p)
  have hinj : Set.InjOn (stepOffset B) fib := fun e₁ he₁ e₂ he₂ heq ↦ by
    have h1 := Finset.mem_filter.mp he₁; have h2 := Finset.mem_filter.mp he₂
    have hs1 := stepCol_spec B (Finset.mem_Icc.mp h1.1).1 (Finset.mem_Icc.mp h1.1).2
    have hs2 := stepCol_spec B (Finset.mem_Icc.mp h2.1).1 (Finset.mem_Icc.mp h2.1).2
    rw [h1.2] at hs1; rw [h2.2] at hs2; rw [stepOffset_def, stepOffset_def, h1.2, h2.2] at heq
    omega
  have himg : fib.image (stepOffset B) ⊆ Finset.Icc 1 ((B p).card - 1) := fun u hu ↦ by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
    have h := Finset.mem_filter.mp he; have hicc := Finset.mem_Icc.mp h.1
    have hbd := stepOffset_bounds B hicc.1 hicc.2; rw [h.2] at hbd
    exact Finset.mem_Icc.mpr ⟨hbd.1, Nat.le_sub_one_of_lt hbd.2⟩
  calc fib.card = (fib.image (stepOffset B)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 ((B p).card - 1)).card := Finset.card_le_card himg
    _ ≤ maxBlockCard B - 1 := by simp [Nat.sub_le_sub_right (card_le_maxBlockCard B p) 1]

private theorem card_cand_le_of_pairs {v k l : ℕ} [NeZero k] [NeZero l]
    (B : BlockDesign v k) {e : ℕ} (he1 : 1 ≤ e) (hen : e ≤ prefixStepCount B)
    (hl : 2 ≤ l) (cand : Finset (CycleChain B l)) (pairs : Finset (ℕ × ℕ))
    (hcov : ∀ L ∈ cand, ∃ L₀ : CycleChain (prefixBlockDesign B e) l,
      liftCycleChain (prefixBlockDesign_subset B he1 hen) L₀ = L ∧
      ∃ ij ∈ pairs, ∃ (hi : ij.1 < (sortedBlock (B (stepCol B e))).length)
        (hj : ij.2 < (sortedBlock (B (stepCol B e))).length),
        L.rowIdx 0 = (sortedBlock (B (stepCol B e)))[ij.1]'hi ∧
        L.colIdx 0 = stepCol B e ∧ L.rowIdx 1 = (sortedBlock (B (stepCol B e)))[ij.2]'hj) :
    cand.card ≤ pairs.card * ((maxBlockCard B - 1) ^ (l - 2) * (stepCol B e).1 ^ (l - 1)) := by
  let p := stepCol B e; let xs := sortedBlock (B p); let B' := prefixBlockDesign B e
  let f (ij : ℕ × ℕ) : Finset (CycleChain B l) :=
    if h : ij.1 < xs.length ∧ ij.2 < xs.length then
      (Finset.univ : Finset { L₀ : CycleChain B' l //
        L₀.rowIdx 0 = xs[ij.1]'h.1 ∧ L₀.colIdx 0 = p ∧ L₀.rowIdx 1 = xs[ij.2]'h.2 }).image
        fun x ↦ liftCycleChain (prefixBlockDesign_subset B he1 hen) x.1
    else ∅
  have hsub_cov : cand ⊆ pairs.biUnion f := fun L hL ↦ by
    obtain ⟨L₀, rfl, ij, hij, hi, hj, hrow0, hcol, hrow1⟩ := hcov L hL
    have hh : ij.1 < xs.length ∧ ij.2 < xs.length := ⟨hi, hj⟩
    rw [Finset.mem_biUnion]; refine ⟨ij, hij, ?_⟩; dsimp only [f]; split_ifs
    exact Finset.mem_image.mpr ⟨⟨L₀, hrow0, hcol, hrow1⟩, Finset.mem_univ _, rfl⟩
  calc cand.card ≤ (pairs.biUnion f).card := Finset.card_le_card hsub_cov
    _ ≤ ∑ ij ∈ pairs, (f ij).card := Finset.card_biUnion_le
    _ ≤ ∑ _ij ∈ pairs, (maxBlockCard B - 1) ^ (l - 2) * p.1 ^ (l - 1) :=
        Finset.sum_le_sum fun ij _ ↦ by
          dsimp only [f]; split_ifs with h
          · refine le_trans Finset.card_image_le ?_; rw [Finset.card_univ]
            exact card_prefixChainsStartingAt_le B he1 hen hl (xs[ij.1]'h.1) (xs[ij.2]'h.2)
          · exact Nat.zero_le _
    _ = pairs.card * ((maxBlockCard B - 1) ^ (l - 2) * p.1 ^ (l - 1)) := by simp [smul_eq_mul]

private theorem algFoldComparisons_le_of_stepPow {v k l : ℕ} [NeZero l]
    (B : BlockDesign v k) (cand : ℕ → Finset (CycleChain B l)) (d : ℕ) (hl : 2 ≤ l)
    (hstep : ∀ [NeZero k] {e : ℕ}, 1 ≤ e → e ≤ prefixStepCount B →
      (cand e).card ≤ (maxBlockCard B - 1) ^ (d + 1) *
        ((maxBlockCard B - 1) ^ (l - 2) * (stepCol B e).1 ^ (l - 1))) :
    algFoldComparisons B cand ≤ 2 * l * (maxBlockCard B) ^ (2 * (l + d)) * k ^ (2 * l) := by
  by_cases hpos : 1 ≤ prefixStepCount B
  · have _ : NeZero k := ⟨neZero_of_prefixStepCount ⟨hpos, le_rfl⟩⟩
    let b_max := maxBlockCard B
    have hcol (p : Fin k) :
        ∑ e ∈ (Finset.Icc 1 (prefixStepCount B)).filter (fun e ↦ stepCol B e = p),
          (cand e).card ≤ (b_max - 1) ^ (l + d) * p.1 ^ (l - 1) := by
      let fib := (Finset.Icc 1 (prefixStepCount B)).filter (fun e ↦ stepCol B e = p)
      have h1 := Finset.sum_le_card_nsmul fib (fun e ↦ (cand e).card)
        ((b_max - 1) ^ (d + 1) * ((b_max - 1) ^ (l - 2) * p.1 ^ (l - 1))) fun e he ↦ by
          have h := Finset.mem_filter.mp he; have hicc := Finset.mem_Icc.mp h.1
          simpa only [h.2] using hstep hicc.1 hicc.2
      rw [smul_eq_mul] at h1
      refine le_trans h1 ((Nat.mul_le_mul_right _ (card_col_fiber_step B p)).trans_eq ?_)
      rw [← show 1 + (d + 1) + (l - 2) = l + d by omega]; simp only [pow_add, pow_one]; ring
    have hrewrite :
        2 * l * ∑ p : Fin k, ((b_max - 1) ^ (l + d) * p.1 ^ (l - 1)) *
              ∑ p' ∈ Finset.univ.filter (· ≤ p), (b_max - 1) ^ (l + d) * p'.1 ^ (l - 1) =
          2 * l * ∑ p ∈ Finset.range k, ∑ p' ∈ Finset.range (p + 1),
            (b_max - 1) ^ (2 * (l + d)) * p ^ (l - 1) * p' ^ (l - 1) := by
      rw [sum_fin_col_to_range (fun p ↦ (b_max - 1) ^ (l + d) * p ^ (l - 1))]
      congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p' _ ↦ by rw [two_mul (l + d), pow_add]; ring
    have h1 := algDoubleSum_group_by_col B cand
      (fun p ↦ (b_max - 1) ^ (l + d) * p.1 ^ (l - 1)) hcol
    rw [hrewrite] at h1
    have h2 := Nat.mul_le_mul_left (2 * l)
      (doubleSum_range_pow_le k l (2 * (l + d)) b_max (NeZero.pos l))
    exact (le_trans (algFoldComparisons_le_doubleSum B cand) (le_trans h1 h2)).trans_eq
      (by dsimp only [b_max]; ring)
  · rw [algFoldComparisons_def, show prefixStepCount B = 0 by omega]; simp

private theorem stepOffset_le_maxBlockCard_sub_one {v k : ℕ} [NeZero k] (B : BlockDesign v k)
    {e : ℕ} (he1 : 1 ≤ e) (hen : e ≤ prefixStepCount B) :
    stepOffset B e ≤ maxBlockCard B - 1 :=
  le_trans (Nat.le_sub_one_of_lt (stepOffset_bounds B he1 hen).2)
    (Nat.sub_le_sub_right (card_le_maxBlockCard B (stepCol B e)) 1)

/-- Frontier isomorphism-comparison bound: enumerating and deduplicating the frontier candidates
`algFrontierCandidates B S l` performs at most `2 * l * (maxBlockCard B)^(2l) * k^(2l)`
chain-index comparisons when `2 ≤ l`. -/
theorem alg1_frontier_comparisons_le {m v k l : ℕ} [NeZero m] [NeZero l]
    (B : BlockDesign v k) (S : Fin v → Fin k → ZMod m) (hl : 2 ≤ l) :
    algFoldComparisons B (algFrontierCandidates B S l) ≤
      2 * l * (maxBlockCard B) ^ (2 * l) * k ^ (2 * l) := by
  simpa only [add_zero] using
    algFoldComparisons_le_of_stepPow B (algFrontierCandidates B S l) 0 hl fun {_} e he1 hen ↦ by
      let u := stepOffset B e
      have hbd := card_cand_le_of_pairs B he1 hen hl (algFrontierCandidates B S l e)
        ((Finset.range u) ×ˢ {u}) fun L hL ↦ by
          rcases (mem_algFrontierCandidates_iff B S he1 hen L).mp hL with
            ⟨⟨L₀, hlift⟩, _, i, hi_lt, hi, hu, hrow0, hcol, hrow1⟩
          exact ⟨L₀, hlift, (i, u), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi_lt, by simp⟩,
            hi, hu, hrow0, hcol, hrow1⟩
      simp only [Finset.card_product, Finset.card_range, Finset.card_singleton, mul_one] at hbd
      simpa only [zero_add, pow_one] using
        le_trans hbd (Nat.mul_le_mul_right _ (stepOffset_le_maxBlockCard_sub_one B he1 hen))

/-- Full step-candidate isomorphism-comparison bound: enumerating and deduplicating
`algStepCandidates B S l` performs at most `2 * l * (maxBlockCard B)^(2l + 2) * k^(2l)`
chain-index comparisons when `2 ≤ l`. -/
theorem alg1_full_comparisons_le {m v k l : ℕ} [NeZero m] [NeZero l]
    (B : BlockDesign v k) (S : Fin v → Fin k → ZMod m) (hl : 2 ≤ l) :
    algFoldComparisons B (algStepCandidates B S l) ≤
      2 * l * (maxBlockCard B) ^ (2 * l + 2) * k ^ (2 * l) := by
  simpa only [Nat.mul_add] using
    algFoldComparisons_le_of_stepPow B (algStepCandidates B S l) 1 hl fun {_} e he1 hen ↦ by
      let u := stepOffset B e; have hu_le := stepOffset_le_maxBlockCard_sub_one B he1 hen
      have hbd := card_cand_le_of_pairs B he1 hen hl (algStepCandidates B S l e)
        ((Finset.range u) ×ˢ Finset.Icc 1 u) fun L hL ↦ by
          rcases (mem_algStepCandidates_iff B S he1 hen L).mp hL with
            ⟨⟨L₀, hlift⟩, _, i, hi_lt, j, hj_lt, hij, hi, hj, hrow0, hcol, hrow1⟩
          exact ⟨L₀, hlift, (i, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, hi, hj, hrow0, hcol, hrow1⟩
      simp only [Finset.card_product, Finset.card_range, Nat.card_Icc, Nat.add_sub_cancel] at hbd
      exact le_trans hbd (Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.mul_le_mul hu_le hu_le))

end ComplexityBounds

end Papers.arxiv_2310_12556
