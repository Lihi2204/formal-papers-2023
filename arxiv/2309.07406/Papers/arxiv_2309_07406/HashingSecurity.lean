module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuheng Su, Zhili Chen, "Secure and
   Scalable Circuit-based Protocol for Multi-Party Private Set Intersection", arXiv:2309.07406,
   https://arxiv.org/abs/2309.07406. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.DataStructure.Dictionary.FeistelQuotient
public import CslibFrontier.Probability.Chernoff
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2309_07406.Defs
public import Papers.arxiv_2309_07406.Shuffle
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Permutation-Based Hashing, Chernoff Failure Analysis, and Asymptotics

This module formalizes Section 2.6 (Permutation-based Hashing) and Section 5 (Hashing to Bins:
Construction, Security, and Complexity Analysis) of `arXiv:2309.07406`:

* **Permutation-based hashing (Section 2.6, L608–614; Section 5.1, Figure 7; Section 5.3, L862)**:
  splits `x : BitString (b + l)` into `(x_L, x_R)`, stores `x_R` (length `l = σ - log₂ β`) in bin
  `h(x) = x_L ⊕ f(x_R)`, proves exact uniqueness (`permHash_eq_of_bin_eq_of_val_eq`, bridged to
  `Cslib.DataStructure.Dictionary.FeistelQuotient.eq_of_feistelBucket_eq_of_keyQuotient_eq`), and
  proves that independent bin-wise intersection recovers `multiPartyIntersection` exactly
  (`binwise_intersection_eq`).
* **Simple-hashing overflow security (Section 5.2, L816–841)**:
  * Single-bin multiplicative Chernoff bound (`singleBin_overflow_prob_le`, L819) instantiated from
    `Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one`.
  * Union bound over `m` parties and `β` bins (`protocol_hashingFailure_prob_le`, L824–826) valid
    for any joint hash distribution whose per-party marginals are uniform i.i.d. (including a
    shared public random hash function as in Figure 7).
  * **Formalization note on `main.tex:827`**: proves that the strict inequality at L827 fails
    without relating `m` and `b` (`paper_eq_l827_counterexample` at `m = 4, n = 4, b = 1, δ = 1`,
    and at `δ = 0`), characterizes it exactly (`paper_eq_l827_iff`), proves the sharp sufficient
    repair under `m ≤ b` and `0 < δ` (`paper_eq_l827_of_le`), and derives the L838–840 parameter
    thresholds (`failure_prob_lt_two_pow_neg_gamma`) as well as an unconditional threshold without
    `m ≤ b` (`failure_prob_lt_two_pow_neg_gamma_unconditional`).
* **Negligibility and asymptotic complexity (Section 5.3, L858–867)**:
  * Setting `δ = 1` and `b(n) = (log₂ n) ^ 2` yields a `Cslib.Crypto.Negligible` failure bound
    (`hashingFailureBound_negligible`, L859).
  * Total comparisons simplify from `O(β * m * B * log²(m * B))` to `O(m * n * log²(m * log n))`
    (`hashing_mscs_comparisons_isBigO`, L859), and per-bin `mSCS` with shortened bit-length
    `l = σ - log₂ β` satisfies the L866 gate bound (`hashing_mscs_perBin_gate_bound`).

## Main definitions

* `Papers.arxiv_2309_07406.permHashBin`, `permHashVal`, `permHashEquiv`: Feistel-style
  permutation-based hashing on `BitString (b + l)`.
* `Papers.arxiv_2309_07406.simpleHashDist`, `binLoad`, `protocolOverflowEvent`: simple-hashing
  probability space and overflow events.
* `Papers.arxiv_2309_07406.hashingFailureBound`: failure probability upper bound for `δ = 1`,
  `b = (log₂ n) ^ 2`.

## Main results

* `Papers.arxiv_2309_07406.permHash_eq_of_bin_eq_of_val_eq`, `feistelQuotient_eq_of_bin_eq`,
  `binwise_intersection_eq`: uniqueness, upstream `FeistelQuotient` bridge, and bin-wise PSI
  soundness of permutation-based hashing.
* `Papers.arxiv_2309_07406.singleBin_overflow_prob_le`, `protocol_hashingFailure_prob_le`:
  Chernoff and union bounds (L819, L824–826).
* `Papers.arxiv_2309_07406.paper_eq_l827_counterexample`, `paper_eq_l827_iff`,
  `paper_eq_l827_of_le`, `failure_prob_lt_two_pow_neg_gamma`: counterexample and sharp repair
  of L827 and L838–840.
* `Papers.arxiv_2309_07406.hashingFailureBound_negligible`, `hashing_mscs_comparisons_isBigO`,
  `hashing_mscs_perBin_gate_bound`: Section 5.3 negligibility and complexity results.
-/

public section

namespace Papers.arxiv_2309_07406

open scoped NNReal
open Cslib Cslib.Probability.PMF Cslib.Circuits.Boolean.Zhegalkin

/-! ### Permutation-Based Hashing (Section 2.6, L608–614; Section 5.1, Figure 7) -/

/-- Left `b`-bit prefix `x_L` of a `(b + l)`-bit string `x = x_L || x_R` (Section 2.6, L613). -/
def permHashLeft {b l : ℕ} (x : BitString (b + l)) : BitString b :=
  fun i => x (Fin.castAdd l i)

/-- Right `l`-bit suffix `x_R` (the shortened value stored in the bin, `l = σ - log₂ β`, L613). -/
def permHashVal {b l : ℕ} (x : BitString (b + l)) : BitString l :=
  fun j => x (Fin.natAdd b j)

/-- Permutation-based hash bin address `h(x) = x_L ⊕ f(x_R)` (Section 2.6, L613). -/
def permHashBin {b l : ℕ} (f : BitString l → BitString b) (x : BitString (b + l)) : BitString b :=
  fun i => permHashLeft x i ^^ f (permHashVal x) i

/-- Reconstruct a `(b + l)`-bit string from its bin index `bin` and stored value `val` via
`x_L = bin ⊕ f(val)` and `x_R = val`. -/
def permHashReconstruct {b l : ℕ} (f : BitString l → BitString b)
    (bin : BitString b) (val : BitString l) : BitString (b + l) :=
  Fin.append (fun i => bin i ^^ f val i) val

/-- Round-trip reconstruction: `permHashReconstruct f (permHashBin f x) (permHashVal x) = x`. -/
@[simp]
theorem permHashReconstruct_permHash {b l : ℕ} (f : BitString l → BitString b)
    (x : BitString (b + l)) :
    permHashReconstruct f (permHashBin f x) (permHashVal x) = x := by
  funext k
  cases k using Fin.addCases with
  | left i =>
    simp only [permHashReconstruct, Fin.append_left, permHashBin, permHashLeft, Bool.xor_assoc,
      Bool.xor_self, Bool.xor_false]
  | right j =>
    simp only [permHashReconstruct, Fin.append_right, permHashVal]

/-- Forward evaluation on a reconstructed item recovers `(bin, val)` identically. -/
theorem permHash_permHashReconstruct {b l : ℕ} (f : BitString l → BitString b)
    (bin : BitString b) (val : BitString l) :
    permHashBin f (permHashReconstruct f bin val) = bin ∧
      permHashVal (permHashReconstruct f bin val) = val := by
  have hval : permHashVal (permHashReconstruct f bin val) = val := by
    funext j; simp only [permHashVal, permHashReconstruct, Fin.append_right]
  refine ⟨?_, hval⟩
  funext i
  rw [permHashBin, hval]
  simp only [permHashLeft, permHashReconstruct, Fin.append_left, Bool.xor_assoc,
    Bool.xor_self, Bool.xor_false]

/-- One-round Feistel permutation `x ↦ (x_L ⊕ f(x_R)) || x_R` on `BitString (b + l)` (L611–613). -/
def permHashEquiv {b l : ℕ} (f : BitString l → BitString b) :
    Equiv.Perm (BitString (b + l)) where
  toFun x := Fin.append (permHashBin f x) (permHashVal x)
  invFun y := permHashReconstruct f (permHashLeft y) (permHashVal y)
  left_inv x := by
    dsimp only
    have hL : permHashLeft (Fin.append (permHashBin f x) (permHashVal x)) = permHashBin f x := by
      funext i; simp only [permHashLeft, Fin.append_left]
    have hR : permHashVal (Fin.append (permHashBin f x) (permHashVal x)) = permHashVal x := by
      funext j; simp only [permHashVal, Fin.append_right]
    rw [hL, hR, permHashReconstruct_permHash]
  right_inv y := by
    dsimp only
    have h := permHash_permHashReconstruct f (permHashLeft y) (permHashVal y)
    rw [h.1, h.2]
    funext k
    cases k using Fin.addCases with
    | left i => simp only [Fin.append_left, permHashLeft]
    | right j => simp only [Fin.append_right, permHashVal]

/-- **Collision-freeness of permutation-based hashing** (Section 2.6, L613; Section 5.3, L862):
if two items `x, y : BitString (b + l)` land in the same bin (`permHashBin f x = permHashBin f y`)
and have the same `l`-bit stored representation (`permHashVal x = permHashVal y`), then `x = y`. -/
theorem permHash_eq_of_bin_eq_of_val_eq {b l : ℕ} (f : BitString l → BitString b)
    {x y : BitString (b + l)}
    (hbin : permHashBin f x = permHashBin f y)
    (hval : permHashVal x = permHashVal y) : x = y := by
  rw [← permHashReconstruct_permHash f x, ← permHashReconstruct_permHash f y, hbin, hval]

/-- **Upstream bridge to `Cslib.DataStructure.Dictionary.FeistelQuotient`**:
the integer-encoded one-round Feistel quotienting satisfies the exact same uniqueness property. -/
theorem feistelQuotient_eq_of_bin_eq {b : ℕ} (h1 : ℕ → ℕ) {u v : ℕ}
    (hb : Cslib.DataStructure.Dictionary.FeistelQuotient.feistelBucket b h1 u =
      Cslib.DataStructure.Dictionary.FeistelQuotient.feistelBucket b h1 v)
    (hq : Cslib.DataStructure.Dictionary.FeistelQuotient.keyQuotient b u =
      Cslib.DataStructure.Dictionary.FeistelQuotient.keyQuotient b v) : u = v :=
  Cslib.DataStructure.Dictionary.FeistelQuotient.eq_of_feistelBucket_eq_of_keyQuotient_eq hb hq

/-- Shortened `l`-bit contents placed into bin `bin` by party `i` under permutation-based hashing
(Section 5.1, Figure 7). -/
def partyBinContents {b l : ℕ} (f : BitString l → BitString b)
    (S : Finset (BitString (b + l))) (bin : BitString b) : Finset (BitString l) :=
  (S.filter fun x => permHashBin f x = bin).image permHashVal

/-- **Exact soundness of bin-wise PSI under permutation-based hashing** (Section 5.1, Figure 7):
executing multi-party PSI independently on the shortened `l`-bit contents of each bin `bin` and
reconstructing `(bin, val) ↦ permHashReconstruct f bin val` recovers `multiPartyIntersection hm S`
exactly. -/
theorem binwise_intersection_eq {m b l : ℕ} (hm : 0 < m) (f : BitString l → BitString b)
    (S : Fin m → Finset (BitString (b + l))) :
    Finset.univ.biUnion (fun bin : BitString b =>
      (multiPartyIntersection hm (fun i => partyBinContents f (S i) bin)).image
        (permHashReconstruct f bin)) =
      multiPartyIntersection hm S := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    mem_multiPartyIntersection, partyBinContents, Finset.mem_filter]
  constructor
  · rintro ⟨bin, val, hall, rfl⟩ i
    obtain ⟨y, ⟨hyS, hybin⟩, hyval⟩ := hall i
    have heq : y = permHashReconstruct f bin val := by
      have hr := permHash_permHashReconstruct f bin val
      exact permHash_eq_of_bin_eq_of_val_eq f (hybin.trans hr.1.symm) (hyval.trans hr.2.symm)
    rwa [← heq]
  · intro hx
    refine ⟨permHashBin f x, permHashVal x, fun i => ⟨x, ⟨hx i, rfl⟩, rfl⟩,
      permHashReconstruct_permHash f x⟩

/-! ### Simple Hashing Chernoff & Union Bound (Section 5.2, L816–826) -/

/-- Simple hashing distribution for one party mapping `n` items independently and uniformly into
`β` bins (`0 < β`, Section 5.2, L816). -/
noncomputable def simpleHashDist (n β : ℕ) (hβ : 0 < β) : PMF (Fin n → Fin β) :=
  have : Nonempty (Fin β) := ⟨⟨0, hβ⟩⟩
  Cslib.Probability.PMF.pi (fun _ : Fin n => Cslib.Probability.PMF.uniformOfFintype (Fin β))

/-- Number of items `X = ∑_{i=1}^n X_i` mapped into bin `j : Fin β` (Section 5.2, L816). -/
def binLoad {n β : ℕ} (j : Fin β) (outcome : Fin n → Fin β) : ℝ :=
  ∑ i : Fin n, if outcome i = j then (1 : ℝ) else 0

/-- **Expected bin load** (Section 5.2, L816): `E(X) = b = n / β`. -/
theorem expected_binLoad (n β : ℕ) (hβ : 0 < β) (j : Fin β) :
    have : Nonempty (Fin β) := ⟨⟨0, hβ⟩⟩
    (∑ _i : Fin n, ∑ a : Fin β,
      (Cslib.Probability.PMF.uniformOfFintype (Fin β) a).toReal *
        (if a = j then (1 : ℝ) else 0)) = (n : ℝ) / (β : ℝ) := by
  have : Nonempty (Fin β) := ⟨⟨0, hβ⟩⟩
  have hinner :
      (∑ a : Fin β, (Cslib.Probability.PMF.uniformOfFintype (Fin β) a).toReal *
        (if a = j then (1 : ℝ) else 0)) = (β : ℝ)⁻¹ := by
    rw [Finset.sum_eq_single j]
    · simp [Cslib.Probability.PMF.uniformOfFintype_apply]
    · intro a _ hne; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ j))
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    div_eq_mul_inv]

/-- **Single-bin multiplicative Chernoff bound** (Section 5.2, L819):
for `δ ∈ [0, 1]` and ideal bin load `b = n / β`,
`Pr[X ≥ (1 + δ) * b] ≤ exp (-δ² * b / 3)`. -/
theorem singleBin_overflow_prob_le (n β : ℕ) (hβ : 0 < β) (j : Fin β)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ((simpleHashDist n β hβ).toOuterMeasure
      {outcome | (1 + δ) * ((n : ℝ) / (β : ℝ)) ≤ binLoad j outcome}).toReal ≤
      Real.exp (-(δ ^ 2 * ((n : ℝ) / (β : ℝ)) / 3)) := by
  have : Nonempty (Fin β) := ⟨⟨0, hβ⟩⟩
  unfold simpleHashDist binLoad
  have hscore : ∀ (i : Fin n) (a : Fin β),
      a ∈ (Cslib.Probability.PMF.uniformOfFintype (Fin β)).support →
      (if a = j then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ a _; split_ifs <;> simp
  have hmean : (∑ _i : Fin n, ∑ a : Fin β,
      (Cslib.Probability.PMF.uniformOfFintype (Fin β) a).toReal *
        (if a = j then (1 : ℝ) else 0)) ≤ (n : ℝ) / (β : ℝ) :=
    (expected_binLoad n β hβ j).le
  exact Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one
    (fun _ : Fin n => Cslib.Probability.PMF.uniformOfFintype (Fin β))
    (fun _ a => if a = j then (1 : ℝ) else 0) hscore hmean hδ0 hδ1

/-- Protocol hashing failure event across `m` parties and `β` bins: some party `p` has some bin `j`
receiving at least `(1 + δ) * (n / β)` items (Section 5.2, L821–824). -/
def protocolOverflowEvent (m n β : ℕ) (δ : ℝ) : Set (Fin m → Fin n → Fin β) :=
  {ω | ∃ p : Fin m, ∃ j : Fin β, (1 + δ) * ((n : ℝ) / (β : ℝ)) ≤ binLoad j (ω p)}

/-- **Multi-party union bound on hashing failure** (Section 5.2, L824):
for ANY joint distribution `P` over the `m` parties' hash assignments whose per-party marginal
equals `simpleHashDist n β hβ` (covering both independent per-party hashing and a shared public
random hash function as in Figure 7), and any `δ ∈ [0, 1]`,
`Pr[Failure] ≤ m * β * exp (-δ² * (n / β) / 3)`. -/
theorem protocol_hashingFailure_prob_le {m n β : ℕ} (hβ : 0 < β)
    (P : PMF (Fin m → Fin n → Fin β))
    (hmarg : ∀ p : Fin m, P.map (fun ω => ω p) = simpleHashDist n β hβ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (P.toOuterMeasure (protocolOverflowEvent m n β δ)).toReal ≤
      (m : ℝ) * (β : ℝ) * Real.exp (-(δ ^ 2 * ((n : ℝ) / (β : ℝ)) / 3)) := by
  let E (pj : Fin m × Fin β) : Set (Fin m → Fin n → Fin β) :=
    {ω | (1 + δ) * ((n : ℝ) / (β : ℝ)) ≤ binLoad pj.2 (ω pj.1)}
  have hcov : protocolOverflowEvent m n β δ ⊆
      ⋃ pj ∈ (Finset.univ : Finset (Fin m × Fin β)), E pj := by
    rintro ω ⟨p, j, hj⟩
    exact Set.mem_iUnion₂.mpr ⟨(p, j), Finset.mem_univ _, hj⟩
  have hunion : P.toOuterMeasure (protocolOverflowEvent m n β δ) ≤
      ∑ pj : Fin m × Fin β, P.toOuterMeasure (E pj) :=
    (MeasureTheory.measure_mono hcov).trans (MeasureTheory.measure_biUnion_finset_le _ _)
  have hreal : (P.toOuterMeasure (protocolOverflowEvent m n β δ)).toReal ≤
      ∑ pj : Fin m × Fin β, (P.toOuterMeasure (E pj)).toReal := by
    have hsum_ne : (∑ pj : Fin m × Fin β, P.toOuterMeasure (E pj)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun pj _ => Cslib.Probability.PMF.toOuterMeasure_ne_top P (E pj)
    calc (P.toOuterMeasure (protocolOverflowEvent m n β δ)).toReal
        ≤ (∑ pj : Fin m × Fin β, P.toOuterMeasure (E pj)).toReal :=
          ENNReal.toReal_mono hsum_ne hunion
      _ = ∑ pj : Fin m × Fin β, (P.toOuterMeasure (E pj)).toReal :=
          ENNReal.toReal_sum fun pj _ => Cslib.Probability.PMF.toOuterMeasure_ne_top P (E pj)
  have hterm : ∀ pj : Fin m × Fin β,
      (P.toOuterMeasure (E pj)).toReal ≤ Real.exp (-(δ ^ 2 * ((n : ℝ) / (β : ℝ)) / 3)) := by
    intro ⟨p, j⟩
    have hpre : P.toOuterMeasure (E (p, j)) =
        (P.map (fun ω => ω p)).toOuterMeasure
          {outcome | (1 + δ) * ((n : ℝ) / (β : ℝ)) ≤ binLoad j outcome} := by
      classical
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      have hmap : ∀ y, (P.map (fun ω => ω p)) y = ∑' ω, if y = ω p then P ω else 0 := fun y => by
        convert PMF.map_apply (fun ω => ω p) P y
      simp_rw [Set.indicator_apply, Set.mem_ofPred_eq, hmap]
      have h1 : (∑' a, if (1 + δ) * ((n : ℝ) / (β : ℝ)) ≤ binLoad j a then
          ∑' ω, if a = ω p then P ω else 0 else 0) =
          ∑' a, ∑' ω, if (1 + δ) * ((n : ℝ) / (β : ℝ)) ≤ binLoad j a ∧ a = ω p then
            P ω else 0 := by
        refine tsum_congr fun a => ?_
        by_cases ha : (1 + δ) * ((n : ℝ) / (β : ℝ)) ≤ binLoad j a
        · simp [ha]
        · simp [ha]
      rw [h1, tsum_comm]
      refine tsum_congr fun ω => ?_
      rw [tsum_eq_single (ω p)]
      · by_cases hω : (1 + δ) * ((n : ℝ) / (β : ℝ)) ≤ binLoad j (ω p)
        · simp [E, hω]
        · simp [E, hω]
      · intro a hne; simp [hne]
    rw [hpre, hmarg p]
    exact singleBin_overflow_prob_le n β hβ j hδ0 hδ1
  calc (P.toOuterMeasure (protocolOverflowEvent m n β δ)).toReal
      ≤ ∑ pj : Fin m × Fin β, (P.toOuterMeasure (E pj)).toReal := hreal
    _ ≤ ∑ _pj : Fin m × Fin β, Real.exp (-(δ ^ 2 * ((n : ℝ) / (β : ℝ)) / 3)) :=
        Finset.sum_le_sum fun pj _ => hterm pj
    _ = (m : ℝ) * (β : ℝ) * Real.exp (-(δ ^ 2 * ((n : ℝ) / (β : ℝ)) / 3)) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Algebraic identities of Section 5.2 (L825–826): with `b = n / β`,
`m * β * exp (-δ² * b / 3) = m * (n / b) * exp (-δ² * b / 3)` and
`m * (n / b) * exp (-δ² * b / 3) = 2 ^ (log₂ (exp (-δ² * b / 3)) + log₂ (m * n / b))`. -/
theorem paper_eq_l825_l826 {m n β : ℝ} (hm : 0 < m) (hn : 0 < n) (hβ : 0 < β) (δ : ℝ) :
    let b := n / β
    m * β * Real.exp (-(δ ^ 2 * b / 3)) = m * (n / b) * Real.exp (-(δ ^ 2 * b / 3)) ∧
    m * (n / b) * Real.exp (-(δ ^ 2 * b / 3)) =
      (2 : ℝ) ^ (Real.logb 2 (Real.exp (-(δ ^ 2 * b / 3))) + Real.logb 2 (m * n / b)) := by
  dsimp only
  have hb : 0 < n / β := div_pos hn hβ
  have hβ_eq : n / (n / β) = β := div_div_cancel₀ hn.ne'
  refine ⟨by rw [hβ_eq], ?_⟩
  have hmn_pos : 0 < m * n / (n / β) := div_pos (mul_pos hm hn) hb
  have hexp_pos : 0 < Real.exp (-(δ ^ 2 * (n / β) / 3)) := Real.exp_pos _
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_logb (by norm_num) (by norm_num) hexp_pos,
    Real.rpow_logb (by norm_num) (by norm_num) hmn_pos]
  ring

/-! ### Formalization Note on `main.tex:827`: Counterexample, Exact Iff, and Sharp Repair -/

/-- **Counterexample to the unconditioned inequality at `main.tex:827`**:
at `m = 4, n = 4, b = 1, δ = 1` (all positive, `δ ∈ (0, 1]`), the LHS of L827 strictly exceeds
the RHS: `2 ^ (-δ² * b / 3 + log₂ n) < 2 ^ (log₂ (exp (-δ² * b / 3)) + log₂ (m * n / b))`. -/
theorem paper_eq_l827_counterexample :
    let m : ℝ := 4
    let n : ℝ := 4
    let b : ℝ := 1
    let δ : ℝ := 1
    (2 : ℝ) ^ (-(δ ^ 2 * b / 3) + Real.logb 2 n) <
      (2 : ℝ) ^ (Real.logb 2 (Real.exp (-(δ ^ 2 * b / 3))) + Real.logb 2 (m * n / b)) := by
  dsimp only
  rw [Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hexp_logb : Real.logb 2 (Real.exp (-(1 ^ 2 * 1 / 3))) = -(1 / 3) / Real.log 2 := by
    rw [Real.logb, Real.log_exp]
    ring
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
  have hlog16 : Real.logb 2 ((4 : ℝ) * 4 / 1) = 4 := by
    have h16 : (4 : ℝ) * 4 / 1 = 2 ^ (4 : ℕ) := by norm_num
    rw [h16, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
  rw [hexp_logb, hlog4, hlog16]
  have hdiv : -(2 / 3 : ℝ) < -(1 / 3 : ℝ) / Real.log 2 := by
    have hinv : (Real.log 2)⁻¹ < 2 := by
      rw [inv_lt_comm₀ hlog2_pos (by norm_num)]
      linarith
    have hmul : (1 / 3 : ℝ) * (Real.log 2)⁻¹ < (2 / 3 : ℝ) := by linarith
    rw [neg_div, div_eq_mul_inv (1 / 3 : ℝ) (Real.log 2)]
    linarith
  linarith

/-- Second counterexample at the boundary `δ = 0` (`m = 3, n = 2, b = 1, δ = 0`). -/
theorem paper_eq_l827_counterexample_delta_zero :
    let m : ℝ := 3
    let n : ℝ := 2
    let b : ℝ := 1
    let δ : ℝ := 0
    (2 : ℝ) ^ (-(δ ^ 2 * b / 3) + Real.logb 2 n) <
      (2 : ℝ) ^ (Real.logb 2 (Real.exp (-(δ ^ 2 * b / 3))) + Real.logb 2 (m * n / b)) := by
  dsimp only
  rw [Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
  have hlog6 : Real.logb 2 2 < Real.logb 2 (3 * 2 / 1) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  norm_num at hlog6 ⊢
  linarith

/-- **Exact characterization of `main.tex:827`**:
for `m, n, b > 0` and `δ ≥ 0`, the strict inequality at L827 holds if and only if
`m / b < (e / 2) ^ (δ² * b / 3)`. -/
theorem paper_eq_l827_iff {m n b δ : ℝ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) :
    (2 : ℝ) ^ (Real.logb 2 (Real.exp (-(δ ^ 2 * b / 3))) + Real.logb 2 (m * n / b)) <
      (2 : ℝ) ^ (-(δ ^ 2 * b / 3) + Real.logb 2 n) ↔
      m / b < (Real.exp 1 / 2) ^ (δ ^ 2 * b / 3) := by
  set t := δ ^ 2 * b / 3
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
  have hmn_pos : 0 < m * n / b := div_pos (mul_pos hm hn) hb
  have hLHS : (2 : ℝ) ^ (Real.logb 2 (Real.exp (-t)) + Real.logb 2 (m * n / b)) =
      (m / b) * n * Real.exp (-t) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num) (by norm_num) hexp_pos,
      Real.rpow_logb (by norm_num) (by norm_num) hmn_pos]
    ring
  have hRHS : (2 : ℝ) ^ (-t + Real.logb 2 n) = n * (2 : ℝ) ^ (-t) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num) (by norm_num) hn]
    ring
  rw [hLHS, hRHS]
  have he2 : (Real.exp 1 / 2) ^ t = (2 : ℝ) ^ (-t) / Real.exp (-t) := by
    rw [Real.div_rpow (Real.exp_pos 1).le (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.exp_mul, one_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.exp_neg, div_inv_eq_mul, inv_mul_eq_div, div_eq_mul_inv, mul_comm]
  rw [he2, lt_div_iff₀ hexp_pos]
  constructor
  · intro hlt
    have h1 : (m / b) * Real.exp (-t) * n < (2 : ℝ) ^ (-t) * n := by linarith
    exact lt_of_mul_lt_mul_right h1 hn.le
  · intro hlt
    nlinarith

/-- **Sharp sufficient repair of `main.tex:827`**:
whenever `m ≤ b` and `0 < δ` (satisfied throughout all parameter regimes in `arXiv:2309.07406`,
including Table 2 and Section 5.3), the strict inequality at L827 holds unconditionally. -/
theorem paper_eq_l827_of_le {m n b δ : ℝ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b)
    (hδ : 0 < δ) (hmb : m ≤ b) :
    (2 : ℝ) ^ (Real.logb 2 (Real.exp (-(δ ^ 2 * b / 3))) + Real.logb 2 (m * n / b)) <
      (2 : ℝ) ^ (-(δ ^ 2 * b / 3) + Real.logb 2 n) := by
  rw [paper_eq_l827_iff hm hn hb]
  have ht_pos : 0 < δ ^ 2 * b / 3 := by positivity
  have he_gt2 : (1 : ℝ) < Real.exp 1 / 2 := by
    have := Real.exp_one_gt_d9
    linarith
  have hpow_gt1 : (1 : ℝ) < (Real.exp 1 / 2) ^ (δ ^ 2 * b / 3) :=
    Real.one_lt_rpow he_gt2 ht_pos
  have hmb_le : m / b ≤ 1 := (div_le_one hb).mpr hmb
  linarith

/-- **Failure threshold inequalities (Section 5.2, L834, L838, L840)** under the sharp repair
`m ≤ b` and `0 < δ`: whenever `b > 3 * (log₂ n + γ) / δ²`, the union-bound failure probability
satisfies `m * (n / b) * exp (-δ² * b / 3) < 2 ^ (-γ)` and (for `0 < log₂ n + γ`)
`β = n / b < n * δ² / (3 * (log₂ n + γ))`. -/
theorem failure_prob_lt_two_pow_neg_gamma {m n b δ γ : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hδ : 0 < δ) (hmb : m ≤ b)
    (hb_gt : 3 * (Real.logb 2 n + γ) / δ ^ 2 < b) :
    m * (n / b) * Real.exp (-(δ ^ 2 * b / 3)) < (2 : ℝ) ^ (-γ) ∧
      (0 < Real.logb 2 n + γ → n / b < n * δ ^ 2 / (3 * (Real.logb 2 n + γ))) := by
  have h826 : m * (n / b) * Real.exp (-(δ ^ 2 * b / 3)) =
      (2 : ℝ) ^ (Real.logb 2 (Real.exp (-(δ ^ 2 * b / 3))) + Real.logb 2 (m * n / b)) := by
    have hmn_pos : 0 < m * n / b := div_pos (mul_pos hm hn) hb
    have hexp_pos : 0 < Real.exp (-(δ ^ 2 * b / 3)) := Real.exp_pos _
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num) (by norm_num) hexp_pos,
      Real.rpow_logb (by norm_num) (by norm_num) hmn_pos]
    ring
  have h827 := paper_eq_l827_of_le hm hn hb hδ hmb
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hexp_lt : -(δ ^ 2 * b / 3) + Real.logb 2 n < -γ := by
    have hmul := (div_lt_iff₀ hδ2).mp hb_gt
    linarith
  have h834 : (2 : ℝ) ^ (-(δ ^ 2 * b / 3) + Real.logb 2 n) < (2 : ℝ) ^ (-γ) :=
    (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hexp_lt
  refine ⟨by rw [h826]; exact h827.trans h834, fun hpos => ?_⟩
  have hden : 0 < 3 * (Real.logb 2 n + γ) := by linarith
  have hdiv_lt : 1 / b < δ ^ 2 / (3 * (Real.logb 2 n + γ)) := by
    rw [div_lt_div_iff₀ hb hden]
    have hmul := (div_lt_iff₀ hδ2).mp hb_gt
    linarith
  have := mul_lt_mul_of_pos_left hdiv_lt hn
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this

/-- **Unconditional failure threshold** (without assuming `m ≤ b`): for any `m, n, b > 0` and
`δ > 0`, if `b > 3 * (log₂ (m * n / b) + γ) / δ²`, then
`m * (n / b) * exp (-δ² * b / 3) < 2 ^ (-γ)`. -/
theorem failure_prob_lt_two_pow_neg_gamma_unconditional {m n b δ γ : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hδ : 0 < δ)
    (hb_gt : 3 * (Real.logb 2 (m * n / b) + γ) / δ ^ 2 < b) :
    m * (n / b) * Real.exp (-(δ ^ 2 * b / 3)) < (2 : ℝ) ^ (-γ) := by
  have hmn_pos : 0 < m * n / b := div_pos (mul_pos hm hn) hb
  have hexp_pos : 0 < Real.exp (-(δ ^ 2 * b / 3)) := Real.exp_pos _
  have h826 : m * (n / b) * Real.exp (-(δ ^ 2 * b / 3)) =
      (2 : ℝ) ^ (Real.logb 2 (Real.exp (-(δ ^ 2 * b / 3))) + Real.logb 2 (m * n / b)) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num) (by norm_num) hexp_pos,
      Real.rpow_logb (by norm_num) (by norm_num) hmn_pos]
    ring
  rw [h826, Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have ht_pos : 0 < δ ^ 2 * b / 3 := by positivity
  have hlogb_exp : Real.logb 2 (Real.exp (-(δ ^ 2 * b / 3))) < -(δ ^ 2 * b / 3) := by
    rw [Real.logb, Real.log_exp, neg_div, neg_lt_neg_iff, lt_div_iff₀ hlog2_pos]
    nlinarith
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hmul := (div_lt_iff₀ hδ2).mp hb_gt
  linarith

/-! ### Negligibility and Asymptotic Complexity (Section 5.3, L858–867) -/

/-- Hashing failure upper bound for `m` parties with `δ = 1` and `b(n) = (log₂ n) ^ 2`
(Section 5.3, L859), packaged as an `NNReal`-valued function of `n` for `Cslib.Crypto.Negligible`.
-/
noncomputable def hashingFailureBound (m : ℕ) (n : ℕ) : ℝ≥0 :=
  Real.toNNReal <|
    if n ≤ 2 then 1
    else (m : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) *
      Real.exp (-((Real.logb 2 (n : ℝ)) ^ 2 / 3))

/-- **Negligibility of hashing failure** (Section 5.3, L859):
for every fixed number of parties `m : ℕ`, setting `δ = 1` and `b(n) = (log₂ n) ^ 2` makes the
hashing failure bound `Cslib.Crypto.Negligible` in the input set size `n`. -/
theorem hashingFailureBound_negligible (m : ℕ) :
    Cslib.Crypto.Negligible (hashingFailureBound m) := by
  rw [Cslib.Crypto.negligible_iff]
  intro k ε hε
  have hε_pos : (0 : ℝ) < (ε : ℝ) := hε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let T : ℝ := max 1 (max (3 * (((k : ℝ) + 1) * Real.log 2 + 1)) ((m : ℝ) / (ε : ℝ) + 1))
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT2 : 3 * (((k : ℝ) + 1) * Real.log 2 + 1) ≤ T :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hT3 : (m : ℝ) / (ε : ℝ) + 1 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hT_pos : 0 < T := by linarith
  let N₀ : ℕ := max 3 (Nat.ceil (Real.exp (T * Real.log 2)))
  refine ⟨N₀, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hnot_le2 : ¬ n ≤ 2 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hne_ge : Real.exp (T * Real.log 2) ≤ (n : ℝ) := by
    have hceil : Nat.ceil (Real.exp (T * Real.log 2)) ≤ n := (le_max_right _ _).trans hn
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hlog_ge : T * Real.log 2 ≤ Real.log (n : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hne_ge
    rwa [Real.log_exp] at this
  set t : ℝ := Real.logb 2 (n : ℝ)
  have ht_ge : T ≤ t := by
    rw [show t = Real.log (n : ℝ) / Real.log 2 from rfl, le_div_iff₀ hlog2_pos]
    exact hlog_ge
  have ht1 : 1 ≤ t := hT1.trans ht_ge
  have ht_pos : 0 < t := by linarith
  have ht2_ge1 : 1 ≤ t ^ 2 := by nlinarith
  have hlogn_eq : Real.log (n : ℝ) = t * Real.log 2 := by
    rw [show t = Real.log (n : ℝ) / Real.log 2 from rfl, div_mul_cancel₀ _ hlog2_pos.ne']
  have hpow_eq : (n : ℝ) ^ k * (n : ℝ) = Real.exp (((k : ℝ) + 1) * Real.log (n : ℝ)) := by
    rw [← pow_succ, ← Real.rpow_natCast (n : ℝ) (k + 1), Real.rpow_def_of_pos hn_pos,
      Nat.cast_add, Nat.cast_one, mul_comm]
  have hexp_comb : (n : ℝ) ^ k * (n : ℝ) * Real.exp (-(t ^ 2 / 3)) ≤ Real.exp (-t) := by
    rw [hpow_eq, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [hlogn_eq]
    have hlin : ((k : ℝ) + 1) * Real.log 2 + 1 ≤ t / 3 := by linarith
    nlinarith
  have hexp_inv : Real.exp (-t) ≤ 1 / t := by
    rw [Real.exp_neg, one_div]
    have h1 : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    exact (inv_le_inv₀ (Real.exp_pos t) ht_pos).mpr h1
  have hval_nonneg : 0 ≤ (m : ℝ) * ((n : ℝ) / t ^ 2) * Real.exp (-(t ^ 2 / 3)) := by positivity
  have hmain : (n : ℝ) ^ k * ((m : ℝ) * ((n : ℝ) / t ^ 2) * Real.exp (-(t ^ 2 / 3))) < (ε : ℝ) := by
    have hstep1 : (n : ℝ) ^ k * ((m : ℝ) * ((n : ℝ) / t ^ 2) * Real.exp (-(t ^ 2 / 3))) ≤
        (m : ℝ) * ((n : ℝ) ^ k * (n : ℝ) * Real.exp (-(t ^ 2 / 3))) := by
      have hdiv_le : (n : ℝ) / t ^ 2 ≤ (n : ℝ) := div_le_self hn_pos.le ht2_ge1
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiv_le
          (mul_nonneg (pow_nonneg hn_pos.le k) (Nat.cast_nonneg m)))
        (Real.exp_pos (-(t ^ 2 / 3))).le
      linarith
    have hstep2 : (m : ℝ) * ((n : ℝ) ^ k * (n : ℝ) * Real.exp (-(t ^ 2 / 3))) ≤ (m : ℝ) / T := by
      calc (m : ℝ) * ((n : ℝ) ^ k * (n : ℝ) * Real.exp (-(t ^ 2 / 3)))
          ≤ (m : ℝ) * (1 / t) :=
            mul_le_mul_of_nonneg_left (hexp_comb.trans hexp_inv) (Nat.cast_nonneg m)
        _ ≤ (m : ℝ) * (1 / T) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hT_pos ht_ge) (Nat.cast_nonneg m)
        _ = (m : ℝ) / T := by ring
    have hstep3 : (m : ℝ) / T < (ε : ℝ) := by
      rw [div_lt_iff₀ hT_pos]
      have := (div_le_iff₀ hε_pos).mp (show (m : ℝ) / (ε : ℝ) ≤ T - 1 by linarith)
      nlinarith
    exact (hstep1.trans hstep2).trans_lt hstep3
  change ((n : ℝ≥0) ^ k * hashingFailureBound m n : ℝ≥0) < ε
  rw [← NNReal.coe_lt_coe]
  push_cast
  simp only [hashingFailureBound, hnot_le2, ↓reduceIte]
  rw [Real.coe_toNNReal _ hval_nonneg]
  exact hmain

/-- **Asymptotic comparison complexity of hashed `mSCS`** (Section 5.3, L859):
with `b(n) = (log₂ n) ^ 2`, `β(n) = n / b(n)`, and `B(n) = 2 * b(n)` (`δ = 1`), the total
comparison count across `β` bins satisfies
`β * m * B * (log₂ (m * B)) ^ 2 = O(m * n * (log₂ (m * log₂ n)) ^ 2)`. -/
theorem hashing_mscs_comparisons_isBigO {m : ℕ} (hm : 1 ≤ m) :
    (fun n : ℕ =>
      let b := (Real.logb 2 (n : ℝ)) ^ 2
      let β := (n : ℝ) / b
      let B := 2 * b
      β * (m : ℝ) * B * (Real.logb 2 ((m : ℝ) * B)) ^ 2) =O[Filter.atTop]
    (fun n : ℕ =>
      (m : ℝ) * (n : ℝ) * (Real.logb 2 ((m : ℝ) * Real.logb 2 (n : ℝ))) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨18, Filter.eventually_atTop.mpr ⟨16, fun n hn => ?_⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlogn_ge : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h16 : ((2 : ℝ) ^ (4 : ℕ)) ≤ (n : ℝ) := by norm_num; exact_mod_cast hn
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h16
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
  set L : ℝ := Real.logb 2 (n : ℝ)
  have hL_pos : 0 < L := by linarith
  have hb_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
  have hprod_eq : ((n : ℝ) / L ^ 2) * (m : ℝ) * (2 * L ^ 2) = 2 * (m : ℝ) * (n : ℝ) := by
    field_simp [hb_pos.ne']
  have hml_ge : (4 : ℝ) ≤ (m : ℝ) * L := by nlinarith
  have hlog_ml_ge2 : (2 : ℝ) ≤ Real.logb 2 ((m : ℝ) * L) := by
    have h4 : ((2 : ℝ) ^ (2 : ℕ)) ≤ (m : ℝ) * L := by norm_num; linarith
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h4
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
  have hlog_ml_nonneg : 0 ≤ Real.logb 2 ((m : ℝ) * L) := by linarith
  have hlog_arg_le : Real.logb 2 ((m : ℝ) * (2 * L ^ 2)) ≤ 3 * Real.logb 2 ((m : ℝ) * L) := by
    have h1 : Real.logb 2 ((m : ℝ) * (2 * L ^ 2)) =
        Real.logb 2 2 + Real.logb 2 (m : ℝ) + 2 * Real.logb 2 L := by
      rw [show (m : ℝ) * (2 * L ^ 2) = 2 * ((m : ℝ) * L ^ 2) by ring,
        Real.logb_mul (by norm_num) (by positivity),
        Real.logb_mul hm_pos.ne' hb_pos.ne',
        Real.logb_pow]
      push_cast
      ring
    have h2 : Real.logb 2 ((m : ℝ) * L) = Real.logb 2 (m : ℝ) + Real.logb 2 L :=
      Real.logb_mul hm_pos.ne' hL_pos.ne'
    have hlogm_nn : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg (by norm_num) hm_ge1
    have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    linarith
  have hlog_arg_nn : 0 ≤ Real.logb 2 ((m : ℝ) * (2 * L ^ 2)) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have hsq : (Real.logb 2 ((m : ℝ) * (2 * L ^ 2))) ^ 2 ≤
      9 * (Real.logb 2 ((m : ℝ) * L)) ^ 2 := by
    nlinarith
  dsimp only
  rw [hprod_eq, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hsq
    (show (0 : ℝ) ≤ 2 * (m : ℝ) * (n : ℝ) by positivity)
  linarith

/-- **Per-bin non-free gate bound after permutation-based hashing** (Section 5.3, L862 & L866):
for arbitrary `m ≥ 2` and bin capacity `B ≥ 1` storing items of shortened bit-length
`l = σ - log₂ β` bits (`σ ≥ b + 1`, `β = 2 ^ b`), with padded sizes `N_pad = 2 ^ p ≥ m * B`
and `B_pad = 2 ^ q ≥ B` (`2 * B_pad ≤ N_pad`), the per-bin `mSCS` circuit requires at most
`(σ - log₂ β) * ((N_pad / 2) * (log₂ N_pad) ^ 2 + 8 * N_pad / 3 + B_pad)` non-free gates. -/
theorem hashing_mscs_perBin_gate_bound {m B p q b k σ : ℕ}
    (hm : 2 ≤ m) (hB : 1 ≤ B) (hσ : b + 1 ≤ σ)
    (hmn : m * B ≤ 2 ^ p) (hBq : B ≤ 2 ^ q) (hq_le : 2 * 2 ^ q ≤ 2 ^ p) :
    let B_pad : ℝ := (2 ^ q : ℕ)
    let N_pad : ℝ := (2 ^ p : ℕ)
    let β : ℝ := (2 ^ b : ℕ)
    ((mscsCircuit m B p q k (σ - b) hmn hBq).program.cost andCost : ℝ) ≤
      ((σ : ℝ) - Real.logb 2 β) *
        ((N_pad / 2) * (Real.logb 2 N_pad) ^ 2 + 8 * N_pad / 3 + B_pad) := by
  dsimp only
  have hlogβ : Real.logb 2 ((2 ^ b : ℕ) : ℝ) = (b : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlogβ, ← Nat.cast_sub (by omega : b ≤ σ)]
  exact mscs_total_andCost_le_paper_bound hm hB (by omega : 1 ≤ σ - b) hmn hBq hq_le

/-- **Unpadded per-bin non-free gate bound after permutation-based hashing** (Section 5.3, L862 &
L866; Table 2): for arbitrary `m ≥ 2` (e.g. `m = 3`) and arbitrary bin capacity `B ≥ 1`, using
`p = ⌈log₂ (m * B)⌉` and `q = ⌈log₂ B⌉`, the per-bin `mSCS` circuit of bit-length `σ - log₂ β`
uses at most `(σ - log₂ β) * (m * B * (log₂ (2 * m * B)) ^ 2 + 16 * m * B / 3 + 2 * B)` gates. -/
theorem hashing_mscs_perBin_gate_bound_unpadded {m B b k σ : ℕ}
    (hm : 2 ≤ m) (hB : 1 ≤ B) (hσ : b + 1 ≤ σ) :
    let p := Nat.clog 2 (m * B)
    let q := Nat.clog 2 B
    let N_bin : ℝ := (m * B : ℕ)
    let β : ℝ := (2 ^ b : ℕ)
    ((mscsCircuit m B p q k (σ - b) (Nat.le_pow_clog (by decide) _)
        (Nat.le_pow_clog (by decide) _)).program.cost andCost : ℝ) ≤
      ((σ : ℝ) - Real.logb 2 β) *
        (N_bin * (Real.logb 2 (2 * N_bin)) ^ 2 + 16 * N_bin / 3 + 2 * (B : ℝ)) := by
  dsimp only
  have hlogβ : Real.logb 2 ((2 ^ b : ℕ) : ℝ) = (b : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlogβ, ← Nat.cast_sub (by omega : b ≤ σ)]
  exact mscs_total_andCost_le_unpadded_bound hm hB (by omega : 1 ≤ σ - b)

/-- Non-degenerate concrete witness for Section 5.2 (`m = 3, n = 1024, b = 256, δ = 1, γ = 40`):
verifies `m ≤ b`, `b > 3 * (log₂ n + γ) / δ²` (`256 > 150`), and
`Pr[Failure] ≤ 3 * (1024 / 256) * exp (-256 / 3) < 2 ^ (-40)`. -/
theorem hashingSecurity_nonvacuity_witness :
    (3 : ℝ) * (1024 / 256) * Real.exp (-((1 : ℝ) ^ 2 * 256 / 3)) < (2 : ℝ) ^ (-(40 : ℝ)) := by
  have hlog1024 : Real.logb 2 (1024 : ℝ) = 10 := by
    have h10 : (1024 : ℝ) = 2 ^ (10 : ℕ) := by norm_num
    rw [h10, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
  have hgt : 3 * (Real.logb 2 (1024 : ℝ) + 40) / (1 : ℝ) ^ 2 < 256 := by
    rw [hlog1024]; norm_num
  exact (failure_prob_lt_two_pow_neg_gamma (m := 3) (n := 1024) (b := 256) (δ := 1) (γ := 40)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hgt).1

end Papers.arxiv_2309_07406
