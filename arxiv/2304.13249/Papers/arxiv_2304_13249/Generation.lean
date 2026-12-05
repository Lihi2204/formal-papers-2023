module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Ohno, Misato Nakabayashi, "A
   Security Verification Framework of Cryptographic Protocols Using Machine Learning",
   arXiv:2304.13249, https://arxiv.org/abs/2304.13249. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2304_13249.Syntax

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Automatic Cryptographic Protocol Generation, Knowledge Update, and Branching Analysis

Formalizes Section 4.2.1 (`main.tex:510-687`) of Ohno & Nakabayashi (`arXiv:2304.13249`):
Algorithm 1 (`GenerateProtocol`, `main.tex:516-544`), Algorithm 2 (`GenerateMessage`,
`main.tex:546-566`), party knowledge sets and `UpdateKnowledge` (`main.tex:580-595, 612-618`),
and the worked generation Example (`main.tex:631-686`).

Reuses `Cslib.Probability.PMF.uniformOfFinset` from `Cslib` for uniform random sampling
$\xleftarrow{\$}$ (`main.tex:598`).

## Main definitions

* `extractableAtoms`, `updateKnowledge`: party knowledge-set update extracting plaintext and
  decryptable message atoms (`main.tex:584-595, 612-618`).
* `uniformRange`: uniform distribution over $\{1, \dots, n\}$ via
  `Cslib.Probability.PMF.uniformOfFinset`.
* `branchingMean`, `expectedChildSubtree`: exact Galton–Watson branching mean and depth-`D`
  expected subtree size for Algorithm 2 (`GenerateMessage`).
* `generateMessagePayloadPMF`, `generateProtocolPMF`: fuel-bounded probabilistic `PMF`
  formalizations of Algorithms 2 and 1.

## Main results

* `subset_updateKnowledge`, `mem_updateKnowledge_of_atom`, `mem_updateKnowledge_of_senc`,
  `mem_updateKnowledge_of_aenc`: monotonicity and Dolev–Yao decryption soundness of
  `updateKnowledge`.
* `expected_uniformRange`: exact expectation $\mathbb{E}[c] = (c_{\max} + 1)/2$.
* `branchingMean_experiment_lt_one`, `branchingMean_example_gt_one`,
  `expectedChildSubtree_eq_geomSum`, `expectedChildSubtree_lt_of_subcritical`,
  `expectedChildSubtree_ge_of_supercritical`: Galton–Watson criticality analysis of Algorithm 2
  showing subcriticality ($\mu \le 10/14 < 1$) in Section 5.1 ($c_{\max} = 3$) and
  supercriticality ($\mu = 15/14 > 1$) in the Example ($c_{\max} = 5$).
* `generateMessage_nonterminating_trace`: unbounded Algorithm 2 admits infinite non-terminating
  execution traces whenever $c_{\max} \ge 1$ and $\mathbf{FN} \neq \emptyset$.
* `mem_support_generateMessagePayloadPMF`, `mem_support_generateProtocolPMF`: grammatical,
  alternation, arity, and sender-knowledge invariants of generated protocols.
* `alg1_length_strictly_lt_mMax_witness`: formal witness for the `$[N_1, \dots, N_{m_{\max}}]$`
  index discrepancy at Algorithm 1 line 14 (`main.tex:540, 620`).
* `exampleGeneratedProtocol_valid`: full step-by-step verification of the worked Example
  (`main.tex:631-686`).
-/

namespace Papers.arxiv_2304_13249

public section

universe u v

/-! ### Party Knowledge Extraction and `UpdateKnowledge` (`main.tex:580-595, 612-618`) -/

/-- Atoms extractable from a received `KeyExchangeTerm` by a party holding `known`:
plaintext atoms are extracted directly; symmetric ciphertexts `senc(m⃗; k)` are decrypted when
`k ∈ known`; public-key ciphertexts `aenc(m⃗; pk_p)` are decrypted when `lsk_p ∈ known`; signed
payloads `sign(m⃗; lsk)` expose their signed payload terms `m⃗` (not the signing key); `hash` and
`exp` are one-way (`main.tex:588-590, 612-618`). -/
def extractableAtoms (known : Finset KeyExchangeAtom) :
    KeyExchangeTerm → Finset KeyExchangeAtom
  | .atom a => {a}
  | .app .senc args =>
    match args.getLast? with
    | some (.atom k) =>
      if k ∈ known then
        (args.dropLast.attach.map fun ⟨t, _⟩ ↦ extractableAtoms known t).foldr (· ∪ ·) ∅
      else ∅
    | _ => ∅
  | .app .aenc args =>
    match args.getLast? with
    | some (.atom (.pk p)) =>
      if KeyExchangeAtom.lsk p ∈ known then
        (args.dropLast.attach.map fun ⟨t, _⟩ ↦ extractableAtoms known t).foldr (· ∪ ·) ∅
      else ∅
    | _ => ∅
  | .app .sign args =>
    (args.dropLast.attach.map fun ⟨t, _⟩ ↦ extractableAtoms known t).foldr (· ∪ ·) ∅
  | .app .hash _ => ∅
  | .app .exp _ => ∅
termination_by t => sizeOf t
decreasing_by
  · have hmem : t ∈ args := List.mem_of_mem_dropLast ‹t ∈ args.dropLast›
    have h1 : sizeOf t < sizeOf args := List.sizeOf_lt_of_mem hmem
    simp only [MessageTerm.app.sizeOf_spec]
    omega
  · have hmem : t ∈ args := List.mem_of_mem_dropLast ‹t ∈ args.dropLast›
    have h1 : sizeOf t < sizeOf args := List.sizeOf_lt_of_mem hmem
    simp only [MessageTerm.app.sizeOf_spec]
    omega
  · have hmem : t ∈ args := List.mem_of_mem_dropLast ‹t ∈ args.dropLast›
    have h1 : sizeOf t < sizeOf args := List.sizeOf_lt_of_mem hmem
    simp only [MessageTerm.app.sizeOf_spec]
    omega

@[simp]
theorem extractableAtoms_atom (known : Finset KeyExchangeAtom) (a : KeyExchangeAtom) :
    extractableAtoms known (.atom a) = {a} := by
  rw [extractableAtoms]

@[simp]
theorem extractableAtoms_hash (known : Finset KeyExchangeAtom) (args : List KeyExchangeTerm) :
    extractableAtoms known (.app .hash args) = ∅ := by
  rw [extractableAtoms]

@[simp]
theorem extractableAtoms_exp (known : Finset KeyExchangeAtom) (args : List KeyExchangeTerm) :
    extractableAtoms known (.app .exp args) = ∅ := by
  rw [extractableAtoms]

/-- `extractableAtoms` on a symmetric ciphertext `mkSenc ms (.atom k)` when `k ∈ known`. -/
theorem extractableAtoms_mkSenc_of_mem {known : Finset KeyExchangeAtom} {ms : List KeyExchangeTerm}
    {k : KeyExchangeAtom} (hk : k ∈ known) :
    extractableAtoms known (mkSenc ms (.atom k)) =
      (ms.map (extractableAtoms known)).foldr (· ∪ ·) ∅ := by
  rw [mkSenc_eq_app, extractableAtoms]
  simp [hk]

/-- `extractableAtoms` on a public-key ciphertext `mkAencParty p ms` when `lsk_p ∈ known`. -/
theorem extractableAtoms_mkAencParty_of_mem {known : Finset KeyExchangeAtom} {p : Party}
    {ms : List KeyExchangeTerm} (hk : .lsk p ∈ known) :
    extractableAtoms known (mkAencParty p ms) =
      (ms.map (extractableAtoms known)).foldr (· ∪ ·) ∅ := by
  rw [mkAencParty_eq_app, extractableAtoms]
  simp [hk]

/-- `UpdateKnowledge(AN_Q, N_i, Q)` (Algorithm 1 line 12, `main.tex:537, 612-614`):
updates a party's knowledge set with all atoms extractable from the received protocol step. -/
def updateKnowledge (known : Finset KeyExchangeAtom) (step : KeyExchangeStep) :
    Finset KeyExchangeAtom :=
  known ∪ (step.payload.map (extractableAtoms known)).foldr (· ∪ ·) ∅

/-- Knowledge updates are monotone: a party never loses previously known atoms. -/
theorem subset_updateKnowledge (known : Finset KeyExchangeAtom) (step : KeyExchangeStep) :
    known ⊆ updateKnowledge known step :=
  Finset.subset_union_left

private theorem mem_foldr_union_iff {α : Type*} [DecidableEq α]
    {ls : List (Finset α)} {a : α} :
    a ∈ ls.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ ls, a ∈ s := by
  induction ls with
  | nil => simp
  | cons s rest ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    rw [ih]

/-- Any plaintext atom included in a received message enters the recipient's knowledge set. -/
theorem mem_updateKnowledge_of_atom {known : Finset KeyExchangeAtom} {step : KeyExchangeStep}
    {a : KeyExchangeAtom} (h : .atom a ∈ step.payload) :
    a ∈ updateKnowledge known step := by
  rw [updateKnowledge, Finset.mem_union]
  right
  rw [mem_foldr_union_iff]
  exact ⟨{a}, List.mem_map.mpr ⟨.atom a, h, extractableAtoms_atom known a⟩,
    Finset.mem_singleton_self a⟩

/-- If a symmetric ciphertext `senc(ms; k)` is received and `k ∈ known`, every plaintext atom in
`ms` enters `updateKnowledge`. -/
theorem mem_updateKnowledge_of_senc {known : Finset KeyExchangeAtom} {step : KeyExchangeStep}
    {ms : List KeyExchangeTerm} {k a : KeyExchangeAtom}
    (hstep : mkSenc ms (.atom k) ∈ step.payload) (hk : k ∈ known) (ha : .atom a ∈ ms) :
    a ∈ updateKnowledge known step := by
  rw [updateKnowledge, Finset.mem_union]
  right
  rw [mem_foldr_union_iff]
  refine ⟨extractableAtoms known (mkSenc ms (.atom k)),
    List.mem_map_of_mem hstep, ?_⟩
  rw [extractableAtoms_mkSenc_of_mem hk, mem_foldr_union_iff]
  exact ⟨{a}, List.mem_map.mpr ⟨.atom a, ha, extractableAtoms_atom known a⟩,
    Finset.mem_singleton_self a⟩

/-- If a public-key ciphertext `aenc_p(ms)` is received and `lsk_p ∈ known`, every plaintext atom
in `ms` enters `updateKnowledge`. -/
theorem mem_updateKnowledge_of_aenc {known : Finset KeyExchangeAtom} {step : KeyExchangeStep}
    {p : Party} {ms : List KeyExchangeTerm} {a : KeyExchangeAtom}
    (hstep : mkAencParty p ms ∈ step.payload) (hk : .lsk p ∈ known) (ha : .atom a ∈ ms) :
    a ∈ updateKnowledge known step := by
  rw [updateKnowledge, Finset.mem_union]
  right
  rw [mem_foldr_union_iff]
  refine ⟨extractableAtoms known (mkAencParty p ms),
    List.mem_map_of_mem hstep, ?_⟩
  rw [extractableAtoms_mkAencParty_of_mem hk, mem_foldr_union_iff]
  exact ⟨{a}, List.mem_map.mpr ⟨.atom a, ha, extractableAtoms_atom known a⟩,
    Finset.mem_singleton_self a⟩

/-- In ISO/IEC 11770-3 (`iso11770Protocol`), after receiving message 2 the initiator learns the
responder's session key $\mathit{SK}_R$ by decrypting $\mathrm{aenc}_I(\mathit{ID}_R,
\mathit{SK}_R)$ with $\mathit{lsk}_I$. -/
theorem sessionKey_mem_after_iso_msg2 :
    let aencTerm := mkAencParty .initiator [.atom (.id .responder), .atom (.sessionKey .responder)]
    let signTerm := mkSignParty .responder
      [.atom (.id .initiator), .atom (.esk .initiator), .atom (.esk .responder), aencTerm]
    let msg2 : KeyExchangeStep :=
      ⟨.sendRI, [.atom (.id .initiator), .atom (.esk .initiator),
        .atom (.esk .responder), aencTerm, signTerm]⟩
    KeyExchangeAtom.sessionKey .responder ∈
      updateKnowledge (initialPartyKnowledge .initiator) msg2 := by
  dsimp only
  exact mem_updateKnowledge_of_aenc
    (p := .initiator) (ms := [.atom (.id .responder), .atom (.sessionKey .responder)])
    (by simp) (lsk_mem_initialPartyKnowledge .initiator) (by simp)

/-! ### Uniform Random Choice $\xleftarrow{\$}$ via `Cslib.Probability.PMF` -/

/-- Uniform random choice from $\{1, \dots, n\}$ for $n > 0$ (`main.tex:526, 554, 598`), defined
using `Cslib.Probability.PMF.uniformOfFinset`. -/
noncomputable def uniformRange (n : ℕ) (hn : 0 < n) : PMF ℕ :=
  Cslib.Probability.PMF.uniformOfFinset (Finset.Icc 1 n) (by
    rw [Finset.nonempty_Icc]
    omega)

/-- Exact support characterization of `uniformRange`: `k ∈ support ↔ 1 ≤ k ∧ k ≤ n`. -/
theorem mem_support_uniformRange_iff {n : ℕ} (hn : 0 < n) (k : ℕ) :
    k ∈ (uniformRange n hn).support ↔ 1 ≤ k ∧ k ≤ n := by
  rw [uniformRange, Cslib.Probability.PMF.mem_support_uniformOfFinset_iff, Finset.mem_Icc]

/-- Pointwise probability mass of `uniformRange n hn` on `k ∈ [1, n]`. -/
theorem uniformRange_apply_of_mem {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k ∈ Finset.Icc 1 n) :
    uniformRange n hn k = (n : ENNReal)⁻¹ := by
  rw [uniformRange, Cslib.Probability.PMF.uniformOfFinset_apply]
  simp only [hk, ↓reduceIte, Nat.card_Icc]
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub]

private theorem two_mul_sum_Icc_one (n : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 n, k = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot, mul_add, ih]
    ring

/-- Exact expected value of $c \xleftarrow{\$} \{1, \dots, c_{\max}\}$ in Algorithm 2 line 2
(`main.tex:554`): $\mathbb{E}[c] = (c_{\max} + 1) / 2$. -/
theorem expected_uniformRange (n : ℕ) (hn : 0 < n) :
    ∑ k ∈ Finset.Icc 1 n, (uniformRange n hn k).toReal * (k : ℝ) = ((n : ℝ) + 1) / 2 := by
  have hterm :
      ∑ k ∈ Finset.Icc 1 n, (uniformRange n hn k).toReal * (k : ℝ) =
        ((n : ℝ)⁻¹) * (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [uniformRange_apply_of_mem hn hk, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [hterm]
  have hsum_nat : 2 * (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) := by
    have h := congrArg (Nat.cast (R := ℝ)) (two_mul_sum_Icc_one n)
    push_cast at h
    exact h
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  field_simp [hn0]
  linarith

/-- Probability that a uniform draw from the disjoint union `known.disjSum funcs` (representing
$\mathbf{AN}_P \cup \mathbf{FN}$ in Algorithm 2 line 4, `main.tex:556`) selects a function node
in $\mathbf{FN}$. -/
theorem prob_func_choice {A : Type u} {F : Type v}
    (known : Finset A) (funcs : Finset F) (hne : (known.disjSum funcs).Nonempty) :
    ∑ e ∈ known.disjSum funcs,
        (if e.isRight then
          (Cslib.Probability.PMF.uniformOfFinset (known.disjSum funcs) hne e).toReal
        else 0) =
      (funcs.card : ℝ) / ((known.card : ℝ) + (funcs.card : ℝ)) := by
  have hcard : (known.disjSum funcs).card = known.card + funcs.card := Finset.card_disjSum ..
  rw [Finset.sum_disjSum]
  have hleft :
      ∑ a ∈ known, (if (Sum.inl a : A ⊕ F).isRight then
        (Cslib.Probability.PMF.uniformOfFinset (known.disjSum funcs) hne (Sum.inl a)).toReal
        else 0) = 0 := by
    simp
  have hright :
      ∑ f ∈ funcs, (if (Sum.inr f : A ⊕ F).isRight then
        (Cslib.Probability.PMF.uniformOfFinset (known.disjSum funcs) hne (Sum.inr f)).toReal
        else 0) =
        (funcs.card : ℝ) * ((known.card : ℝ) + (funcs.card : ℝ))⁻¹ := by
    have hconst : ∀ f ∈ funcs,
        (if (Sum.inr f : A ⊕ F).isRight then
          (Cslib.Probability.PMF.uniformOfFinset (known.disjSum funcs) hne (Sum.inr f)).toReal
          else 0) = ((known.card : ℝ) + (funcs.card : ℝ))⁻¹ := by
      intro f hf
      have hmem : (Sum.inr f : A ⊕ F) ∈ known.disjSum funcs := Finset.inr_mem_disjSum.mpr hf
      simp only [Sum.isRight_inr, ↓reduceIte, Cslib.Probability.PMF.uniformOfFinset_apply,
        hmem, hcard, ENNReal.toReal_inv]
      rw [ENNReal.toReal_natCast, Nat.cast_add]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hleft, zero_add, hright, div_eq_mul_inv]

/-! ### Galton–Watson Branching-Process Criticality & Non-Termination of Algorithm 2 -/

/-- Mean number of recursive `GenerateMessage` sub-calls spawned by a single call to Algorithm 2:
$\mu = \mathbb{E}[c] \cdot \mathbb{P}(e \in \mathbf{FN})
= \frac{c_{\max} + 1}{2} \cdot \frac{|\mathbf{FN}|}{|\mathbf{AN}_P| + |\mathbf{FN}|}$. -/
noncomputable def branchingMean (cMax numAtoms numFuncs : ℕ) : ℝ :=
  (((cMax : ℝ) + 1) / 2) * ((numFuncs : ℝ) / ((numAtoms : ℝ) + (numFuncs : ℝ)))

/-- In the paper's Section 5.1 experimental setting (`cMax = 3`, `|FN| = 5`, `|AN_P| ≥ 9`), the
branching process of Algorithm 2 is strictly subcritical ($\mu \le 5/7 < 1$). -/
theorem branchingMean_experiment_lt_one {numAtoms : ℕ} (hA : 9 ≤ numAtoms) :
    branchingMean 3 numAtoms 5 ≤ 5 / 7 ∧ branchingMean 3 numAtoms 5 < 1 := by
  have hA' : (9 : ℝ) ≤ (numAtoms : ℝ) := by exact_mod_cast hA
  have hden : (14 : ℝ) ≤ (numAtoms : ℝ) + 5 := by linarith
  have hval : branchingMean 3 numAtoms 5 = 10 / ((numAtoms : ℝ) + 5) := by
    simp only [branchingMean]
    norm_num
    ring
  rw [hval]
  have hle : 10 / ((numAtoms : ℝ) + 5) ≤ 10 / 14 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
  constructor <;> linarith

/-- In the paper's worked Example setting (`cMax = 5`, `|AN_P| = 9`, `|FN| = 5`, `main.tex:633`),
the branching process of Algorithm 2 is strictly supercritical ($\mu = 15/14 > 1$). -/
theorem branchingMean_example_gt_one :
    branchingMean 5 9 5 = 15 / 14 ∧ 1 < branchingMean 5 9 5 := by
  simp only [branchingMean]
  constructor <;> norm_num

/-- Exact expected subtree node count generated by a single drawn child element in Algorithm 2
truncated at recursion depth `fuel`. -/
noncomputable def expectedChildSubtree (cMax numAtoms numFuncs : ℕ) : ℕ → ℝ
  | 0 => 1
  | D + 1 =>
    1 + branchingMean cMax numAtoms numFuncs * expectedChildSubtree cMax numAtoms numFuncs D

/-- Exact geometric-series closed form for `expectedChildSubtree`. -/
theorem expectedChildSubtree_eq_geomSum (cMax numAtoms numFuncs D : ℕ) :
    expectedChildSubtree cMax numAtoms numFuncs D =
      ∑ k ∈ Finset.range (D + 1), (branchingMean cMax numAtoms numFuncs) ^ k := by
  induction D with
  | zero => simp [expectedChildSubtree]
  | succ m ih =>
    rw [expectedChildSubtree, ih, Finset.mul_sum]
    have hshift :
        ∑ k ∈ Finset.range (m + 1),
            branchingMean cMax numAtoms numFuncs * (branchingMean cMax numAtoms numFuncs) ^ k =
          ∑ k ∈ Finset.range (m + 1), (branchingMean cMax numAtoms numFuncs) ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ']
    rw [hshift, Finset.sum_range_succ' (fun k ↦ (branchingMean cMax numAtoms numFuncs) ^ k) (m + 1),
      pow_zero]
    ring

/-- Subcriticality implies uniformly bounded expected message size across all recursion depths. -/
theorem expectedChildSubtree_le_of_subcritical {cMax numAtoms numFuncs : ℕ}
    (hsub : branchingMean cMax numAtoms numFuncs < 1) (D : ℕ) :
    expectedChildSubtree cMax numAtoms numFuncs D ≤
      (1 - branchingMean cMax numAtoms numFuncs)⁻¹ := by
  set μ := branchingMean cMax numAtoms numFuncs
  have hμ0 : 0 ≤ μ := by
    dsimp only [μ, branchingMean]
    positivity
  have h1 : 0 < 1 - μ := by linarith
  have hgeom : (1 - μ) * ∑ k ∈ Finset.range (D + 1), μ ^ k = 1 - μ ^ (D + 1) := by
    have h := geom_sum_mul μ (D + 1)
    linarith
  rw [expectedChildSubtree_eq_geomSum, ← one_div]
  have hpow : 0 ≤ μ ^ (D + 1) := pow_nonneg hμ0 (D + 1)
  have hle : (∑ k ∈ Finset.range (D + 1), μ ^ k) * (1 - μ) ≤ 1 := by
    linarith
  exact (le_div_iff₀ h1).mpr hle

/-- When `0 < μ < 1` (strictly subcritical with `numFuncs > 0`), the finite-depth expected subtree
size is strictly below the limiting expectation `(1 - μ)⁻¹`. -/
theorem expectedChildSubtree_lt_of_subcritical {cMax numAtoms numFuncs : ℕ}
    (hpos : 0 < branchingMean cMax numAtoms numFuncs)
    (hsub : branchingMean cMax numAtoms numFuncs < 1) (D : ℕ) :
    expectedChildSubtree cMax numAtoms numFuncs D <
      (1 - branchingMean cMax numAtoms numFuncs)⁻¹ := by
  set μ := branchingMean cMax numAtoms numFuncs
  have h1 : 0 < 1 - μ := by linarith
  have hgeom : (1 - μ) * ∑ k ∈ Finset.range (D + 1), μ ^ k = 1 - μ ^ (D + 1) := by
    have h := geom_sum_mul μ (D + 1)
    linarith
  rw [expectedChildSubtree_eq_geomSum, ← one_div]
  have hpow : 0 < μ ^ (D + 1) := pow_pos hpos (D + 1)
  have hlt : (∑ k ∈ Finset.range (D + 1), μ ^ k) * (1 - μ) < 1 := by
    linarith
  exact (lt_div_iff₀ h1).mpr hlt

/-- Supercriticality ($\mu \ge 1$) causes expected message size to grow at least linearly in the
depth bound `D` and diverge as `D → ∞`. -/
theorem expectedChildSubtree_ge_of_supercritical {cMax numAtoms numFuncs : ℕ}
    (hsup : 1 ≤ branchingMean cMax numAtoms numFuncs) (D : ℕ) :
    (D + 1 : ℝ) ≤ expectedChildSubtree cMax numAtoms numFuncs D := by
  rw [expectedChildSubtree_eq_geomSum]
  have hterm : ∀ k ∈ Finset.range (D + 1),
      (1 : ℝ) ≤ (branchingMean cMax numAtoms numFuncs) ^ k := fun k _ ↦
    one_le_pow₀ hsup
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_one] at hsum
  exact hsum

/-- An infinite recursive trace of Algorithm 2 choices: at each recursion depth `k`, draws
branching count `c_k ∈ {1, ..., cMax}` and child choice `e_k ∈ known ⊕ funcs` that lands in
`funcs`, triggering another recursive call (`main.tex:554-561`). -/
def IsInfiniteAlg2Trace {A : Type u} {F : Type v} (cMax : ℕ) (known : Finset A) (funcs : Finset F)
    (trace : ℕ → ℕ × (A ⊕ F)) : Prop :=
  ∀ k : ℕ, 1 ≤ (trace k).1 ∧ (trace k).1 ≤ cMax ∧
    (trace k).2 ∈ known.disjSum funcs ∧ (trace k).2.isRight = true

/-- Worst-case non-termination of unbounded Algorithm 2 (`main.tex:546-566`): whenever `cMax ≥ 1`
and `funcs` is nonempty, there exists an infinite valid execution trace that never terminates. -/
theorem generateMessage_nonterminating_trace {A : Type u} {F : Type v} {cMax : ℕ}
    (hc : 1 ≤ cMax) (known : Finset A) {funcs : Finset F} (hf : funcs.Nonempty) :
    ∃ trace : ℕ → ℕ × (A ⊕ F), IsInfiniteAlg2Trace cMax known funcs trace := by
  obtain ⟨f, hfm⟩ := hf
  refine ⟨fun _ ↦ (1, Sum.inr f), fun _ ↦ ?_⟩
  exact ⟨le_refl 1, hc, Finset.inr_mem_disjSum.mpr hfm, rfl⟩

/-! ### Fuel-Bounded Probabilistic Formalization of Algorithms 1 and 2 (`main.tex:516-566`) -/

/-- Sample `n` independent draws from a `PMF α` as a list of length `n`. -/
noncomputable def sampleListPMF {α : Type u} : ℕ → PMF α → PMF (List α)
  | 0, _ => PMF.pure []
  | n + 1, p => p.bind fun x ↦ (sampleListPMF n p).map fun xs ↦ x :: xs

/-- Exact support characterization of `sampleListPMF`: lists of length `n` whose entries all lie in
`p.support`. -/
theorem mem_support_sampleListPMF_iff {α : Type u} {p : PMF α} :
    ∀ {n : ℕ} {l : List α},
      l ∈ (sampleListPMF n p).support ↔ l.length = n ∧ ∀ x ∈ l, x ∈ p.support
  | 0, l => by
    cases l with
    | nil => simp [sampleListPMF]
    | cons _ _ => simp [sampleListPMF]
  | n + 1, l => by
    cases l with
    | nil =>
      simp [sampleListPMF]
    | cons y ys =>
      simp only [sampleListPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
        List.length_cons, Nat.succ_inj, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨x, hx, xs, hxs, heq⟩
        cases heq
        have hrec := (mem_support_sampleListPMF_iff (n := n) (l := ys)).mp hxs
        exact ⟨hrec.1, hx, hrec.2⟩
      · rintro ⟨hlen, hy, hys⟩
        exact ⟨y, hy, ys, (mem_support_sampleListPMF_iff (n := n) (l := ys)).mpr ⟨hlen, hys⟩, rfl⟩

/-- Fuel-bounded probabilistic formalization of Algorithm 2 (`GenerateMessage`, `main.tex:546-566`),
returning a `PMF` over payload lists `List (MessageTerm A F)`. At `fuel = 0`, chosen function nodes
receive empty child lists so every execution terminates cleanly. -/
noncomputable def generateMessagePayloadPMF {A : Type u} {F : Type v}
    (cMax : ℕ) (hc : 0 < cMax) (known : Finset A) (funcs : Finset F)
    (hne : (known.disjSum funcs).Nonempty) : ℕ → PMF (List (MessageTerm A F))
  | 0 =>
    (uniformRange cMax hc).bind fun c ↦
      sampleListPMF c
        ((Cslib.Probability.PMF.uniformOfFinset (known.disjSum funcs) hne).map fun e ↦
          match e with
          | Sum.inl a => MessageTerm.atom a
          | Sum.inr f => MessageTerm.app f [])
  | fuel + 1 =>
    (uniformRange cMax hc).bind fun c ↦
      sampleListPMF c
        ((Cslib.Probability.PMF.uniformOfFinset (known.disjSum funcs) hne).bind fun e ↦
          match e with
          | Sum.inl a => PMF.pure (MessageTerm.atom a)
          | Sum.inr f =>
            (generateMessagePayloadPMF cMax hc known funcs hne fuel).map fun children ↦
              MessageTerm.app f children)

/-- Support soundness of Algorithm 2 (`GenerateMessage`): every payload in the support of
`generateMessagePayloadPMF` has length in `[1, cMax]`, uses only atoms from `known` and functions
from `funcs`, and has branching degree at most `cMax` at every node. -/
theorem mem_support_generateMessagePayloadPMF {A : Type u} {F : Type v}
    [DecidableEq A] [DecidableEq F]
    {cMax : ℕ} (hc : 0 < cMax) (known : Finset A) (funcs : Finset F)
    (hne : (known.disjSum funcs).Nonempty) :
    ∀ {fuel : ℕ} {ms : List (MessageTerm A F)},
      ms ∈ (generateMessagePayloadPMF cMax hc known funcs hne fuel).support →
      1 ≤ ms.length ∧ ms.length ≤ cMax ∧
      (∀ t ∈ ms, t.atoms ⊆ known ∧ t.funcs ⊆ funcs ∧ t.maxDegree ≤ cMax)
  | 0, ms, hms => by
    simp only [generateMessagePayloadPMF, PMF.mem_support_bind_iff] at hms
    obtain ⟨c, hc_supp, hms_list⟩ := hms
    rw [mem_support_uniformRange_iff] at hc_supp
    rw [mem_support_sampleListPMF_iff] at hms_list
    refine ⟨hms_list.1 ▸ hc_supp.1, hms_list.1 ▸ hc_supp.2, fun t ht ↦ ?_⟩
    have ht_supp := hms_list.2 t ht
    rw [PMF.mem_support_map_iff] at ht_supp
    obtain ⟨e, he_supp, rfl⟩ := ht_supp
    rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at he_supp
    cases e with
    | inl a =>
      have ha : a ∈ known := Finset.inl_mem_disjSum.mp he_supp
      simp [Finset.singleton_subset_iff, ha]
    | inr f =>
      have hf : f ∈ funcs := Finset.inr_mem_disjSum.mp he_supp
      simp [Finset.singleton_subset_iff, hf]
  | fuel + 1, ms, hms => by
    simp only [generateMessagePayloadPMF, PMF.mem_support_bind_iff] at hms
    obtain ⟨c, hc_supp, hms_list⟩ := hms
    rw [mem_support_uniformRange_iff] at hc_supp
    rw [mem_support_sampleListPMF_iff] at hms_list
    refine ⟨hms_list.1 ▸ hc_supp.1, hms_list.1 ▸ hc_supp.2, fun t ht ↦ ?_⟩
    have ht_supp := hms_list.2 t ht
    rw [PMF.mem_support_bind_iff] at ht_supp
    obtain ⟨e, he_supp, ht_e⟩ := ht_supp
    rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at he_supp
    cases e with
    | inl a =>
      have ha : a ∈ known := Finset.inl_mem_disjSum.mp he_supp
      simp only [PMF.mem_support_pure_iff] at ht_e
      subst ht_e
      simp [Finset.singleton_subset_iff, ha]
    | inr f =>
      have hf : f ∈ funcs := Finset.inr_mem_disjSum.mp he_supp
      rw [PMF.mem_support_map_iff] at ht_e
      obtain ⟨children, hch_supp, rfl⟩ := ht_e
      have hrec := mem_support_generateMessagePayloadPMF hc known funcs hne hch_supp
      refine ⟨?_, ?_, ?_⟩
      · intro a ha
        rw [MessageTerm.mem_atoms_app] at ha
        obtain ⟨ch, hch_mem, ha_ch⟩ := ha
        exact (hrec.2.2 ch hch_mem).1 ha_ch
      · intro g hg
        rw [MessageTerm.mem_funcs_app] at hg
        rcases hg with rfl | ⟨ch, hch_mem, hg_ch⟩
        · exact hf
        · exact (hrec.2.2 ch hch_mem).2.1 hg_ch
      · rw [MessageTerm.maxDegree_app]
        refine max_le hrec.2.1 ?_
        have hall : ∀ ch ∈ children, ch.maxDegree ≤ cMax :=
          fun ch hch ↦ (hrec.2.2 ch hch).2.2
        clear hch_supp hf hrec ht hms_list hc_supp
        induction children with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.foldr_cons]
          exact max_le (hall x (List.mem_cons_self ..))
            (ih (fun z hz ↦ hall z (List.mem_cons_of_mem x hz)))

/-- Round-by-round loop of Algorithm 1 (`GenerateProtocol`, `main.tex:527-538`), generating
`remaining` alternating messages starting at 0-based round index `roundIdx` with party knowledge
sets `knI` and `knR`. -/
noncomputable def generateProtocolRoundsPMF (fuel cMax : ℕ) (hc : 0 < cMax) :
    ℕ → ℕ → Finset KeyExchangeAtom → Finset KeyExchangeAtom → PMF KeyExchangeProtocol
  | 0, _, _, _ => PMF.pure []
  | rem + 1, roundIdx, knI, knR =>
    if roundIdx % 2 = 0 then
      let hne : (knI.disjSum allKeyExchangeFuncs).Nonempty :=
        ⟨Sum.inr .senc, Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)⟩
      (generateMessagePayloadPMF cMax hc knI allKeyExchangeFuncs hne fuel).bind fun payload ↦
        let step : KeyExchangeStep := ⟨.sendIR, payload⟩
        let knR' := updateKnowledge knR step
        (generateProtocolRoundsPMF fuel cMax hc rem (roundIdx + 1) knI knR').map fun rest ↦
          step :: rest
    else
      let hne : (knR.disjSum allKeyExchangeFuncs).Nonempty :=
        ⟨Sum.inr .senc, Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)⟩
      (generateMessagePayloadPMF cMax hc knR allKeyExchangeFuncs hne fuel).bind fun payload ↦
        let step : KeyExchangeStep := ⟨.sendRI, payload⟩
        let knI' := updateKnowledge knI step
        (generateProtocolRoundsPMF fuel cMax hc rem (roundIdx + 1) knI' knR).map fun rest ↦
          step :: rest

/-- Fuel-bounded probabilistic formalization of Algorithm 1 (`GenerateProtocol`,
`main.tex:516-544`), initializing $\mathbf{AN}_I, \mathbf{AN}_R$ from `initialPartyKnowledge`,
sampling $m \xleftarrow{\$} \{1, \dots, m_{\max}\}$, and generating `[N_1, ..., N_m]`. -/
noncomputable def generateProtocolPMF (fuel mMax cMax : ℕ) (hm : 0 < mMax) (hc : 0 < cMax) :
    PMF KeyExchangeProtocol :=
  (uniformRange mMax hm).bind fun m ↦
    generateProtocolRoundsPMF fuel cMax hc m 0
      (initialPartyKnowledge .initiator) (initialPartyKnowledge .responder)

/-- Sender-knowledge validity predicate for a protocol trace starting at round `roundIdx` with
knowledge sets `(knI, knR)`: each step alternates `sendIR`/`sendRI`, has payload length in
`[1, cMax]`, uses only atoms in the sender's current knowledge set, and updates the recipient's
knowledge set via `updateKnowledge`. -/
def IsKnowledgeValidTrace (cMax : ℕ) :
    ℕ → Finset KeyExchangeAtom → Finset KeyExchangeAtom → KeyExchangeProtocol → Prop
  | _, _, _, [] => True
  | roundIdx, knI, knR, step :: rest =>
    if roundIdx % 2 = 0 then
      step.behavior = .sendIR ∧
      1 ≤ step.payload.length ∧ step.payload.length ≤ cMax ∧
      (∀ t ∈ step.payload, t.atoms ⊆ knI ∧ t.maxDegree ≤ cMax) ∧
      IsKnowledgeValidTrace cMax (roundIdx + 1) knI (updateKnowledge knR step) rest
    else
      step.behavior = .sendRI ∧
      1 ≤ step.payload.length ∧ step.payload.length ≤ cMax ∧
      (∀ t ∈ step.payload, t.atoms ⊆ knR ∧ t.maxDegree ≤ cMax) ∧
      IsKnowledgeValidTrace cMax (roundIdx + 1) (updateKnowledge knI step) knR rest

private theorem mem_support_generateProtocolRoundsPMF (fuel cMax : ℕ) (hc : 0 < cMax) :
    ∀ (rem roundIdx : ℕ) (knI knR : Finset KeyExchangeAtom) (P : KeyExchangeProtocol),
      P ∈ (generateProtocolRoundsPMF fuel cMax hc rem roundIdx knI knR).support →
      P.length = rem ∧ IsKnowledgeValidTrace cMax roundIdx knI knR P
  | 0, roundIdx, knI, knR, P, hP => by
    simp only [generateProtocolRoundsPMF, PMF.mem_support_pure_iff] at hP
    subst hP
    exact ⟨rfl, trivial⟩
  | rem + 1, roundIdx, knI, knR, P, hP => by
    rw [generateProtocolRoundsPMF] at hP
    split_ifs at hP with hpar
    · rw [PMF.mem_support_bind_iff] at hP
      obtain ⟨payload, hpay_supp, hrest_map⟩ := hP
      rw [PMF.mem_support_map_iff] at hrest_map
      obtain ⟨rest, hrest_supp, rfl⟩ := hrest_map
      have hpay := mem_support_generateMessagePayloadPMF hc knI allKeyExchangeFuncs _ hpay_supp
      have hrec := mem_support_generateProtocolRoundsPMF fuel cMax hc rem (roundIdx + 1)
        knI (updateKnowledge knR ⟨.sendIR, payload⟩) rest hrest_supp
      refine ⟨by simp [hrec.1], ?_⟩
      simp only [IsKnowledgeValidTrace, hpar, ↓reduceIte]
      exact ⟨trivial, hpay.1, hpay.2.1,
        fun t ht ↦ ⟨(hpay.2.2 t ht).1, (hpay.2.2 t ht).2.2⟩, hrec.2⟩
    · rw [PMF.mem_support_bind_iff] at hP
      obtain ⟨payload, hpay_supp, hrest_map⟩ := hP
      rw [PMF.mem_support_map_iff] at hrest_map
      obtain ⟨rest, hrest_supp, rfl⟩ := hrest_map
      have hpay := mem_support_generateMessagePayloadPMF hc knR allKeyExchangeFuncs _ hpay_supp
      have hrec := mem_support_generateProtocolRoundsPMF fuel cMax hc rem (roundIdx + 1)
        (updateKnowledge knI ⟨.sendRI, payload⟩) knR rest hrest_supp
      refine ⟨by simp [hrec.1], ?_⟩
      simp only [IsKnowledgeValidTrace, hpar, ↓reduceIte]
      exact ⟨trivial, hpay.1, hpay.2.1,
        fun t ht ↦ ⟨(hpay.2.2 t ht).1, (hpay.2.2 t ht).2.2⟩, hrec.2⟩

/-- Main soundness theorem for Algorithm 1 (`GenerateProtocol`, `main.tex:516-544`):
every protocol `P` in the support of `generateProtocolPMF` has length in `[1, mMax]` and satisfies
alternation, arity bounds, and round-by-round sender knowledge soundness
(`IsKnowledgeValidTrace`). -/
theorem mem_support_generateProtocolPMF {fuel mMax cMax : ℕ} (hm : 0 < mMax) (hc : 0 < cMax)
    {P : KeyExchangeProtocol} (hP : P ∈ (generateProtocolPMF fuel mMax cMax hm hc).support) :
    1 ≤ P.length ∧ P.length ≤ mMax ∧
      IsKnowledgeValidTrace cMax 0
        (initialPartyKnowledge .initiator) (initialPartyKnowledge .responder) P := by
  simp only [generateProtocolPMF, PMF.mem_support_bind_iff] at hP
  obtain ⟨m, hm_supp, hrounds⟩ := hP
  rw [mem_support_uniformRange_iff] at hm_supp
  have hrec := mem_support_generateProtocolRoundsPMF fuel cMax hc m 0
    (initialPartyKnowledge .initiator) (initialPartyKnowledge .responder) P hrounds
  exact ⟨hrec.1 ▸ hm_supp.1, hrec.1 ▸ hm_supp.2, hrec.2⟩

/-- Formalization-note witness for Algorithm 1 line 14 (`main.tex:540`) and prose (`main.tex:620`):
when $m_{\max} = 3$, sampling $m = 1 \in \{1, 2, 3\}$ produces a protocol of length $1 < m_{\max}$,
showing that the loop only constructs $N_1, \dots, N_m$ (not $N_1, \dots, N_{m_{\max}}$). -/
theorem alg1_length_strictly_lt_mMax_witness :
    ∃ P ∈ (generateProtocolPMF 2 3 3 (by omega) (by omega)).support, P.length < 3 := by
  let P : KeyExchangeProtocol := [⟨.sendIR, [.atom (.id .initiator)]⟩]
  refine ⟨P, ?_, by simp [P]⟩
  rw [generateProtocolPMF, PMF.mem_support_bind_iff]
  refine ⟨1, (mem_support_uniformRange_iff (by omega) 1).mpr ⟨by omega, by omega⟩, ?_⟩
  rw [generateProtocolRoundsPMF]
  simp only [Nat.zero_mod, ↓reduceIte, PMF.mem_support_bind_iff]
  refine ⟨[.atom (.id .initiator)], ?_, ?_⟩
  · simp only [generateMessagePayloadPMF, PMF.mem_support_bind_iff]
    refine ⟨1, (mem_support_uniformRange_iff (by omega) 1).mpr ⟨by omega, by omega⟩, ?_⟩
    rw [mem_support_sampleListPMF_iff]
    refine ⟨rfl, fun t ht ↦ ?_⟩
    simp only [List.mem_singleton] at ht
    subst ht
    rw [PMF.mem_support_bind_iff]
    refine ⟨Sum.inl (.id .initiator), ?_, by simp⟩
    exact (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff _ _).mpr
      (Finset.inl_mem_disjSum.mpr
        (publicAtoms_subset_initialPartyKnowledge .initiator (id_mem_publicAtoms .initiator)))
  · rw [PMF.mem_support_map_iff]
    refine ⟨[], ?_, rfl⟩
    simp [generateProtocolRoundsPMF]

/-! ### Step-by-Step Verification of the Worked Example (`main.tex:631-686`) -/

/-- Full verification of the worked Example (`main.tex:631-686`) with $m_{\max} = 3, c_{\max} = 5$:
1. `exampleGeneratedProtocol` has length $2 \in \{1, 2, 3\}$ and satisfies
   `IsKnowledgeValidTrace 5`.
2. After message 1, responder $R$ learns $\mathit{esk}_I$ via `updateKnowledge`.
3. The establishment-type session key $\mathrm{hash}(\mathit{esk}_I, \mathit{pk}_R)$ in
   `exampleKeyEstProtocol` uses only atoms in the final intersection $\mathbf{AN}_I \cap
   \mathbf{AN}_R$ (`main.tex:676, 683-684`). -/
theorem exampleGeneratedProtocol_valid :
    exampleGeneratedProtocol.length = 2 ∧
      IsKnowledgeValidTrace 5 0
        (initialPartyKnowledge .initiator) (initialPartyKnowledge .responder)
        exampleGeneratedProtocol ∧
      let msg1 : KeyExchangeStep :=
        ⟨.sendIR, [
          mkAenc [.atom (.id .responder)] (.atom (.pk .responder)),
          .app .hash [mkSenc [.atom (.esk .initiator)] (.atom .presharedKey)],
          .atom (.esk .initiator)
        ]⟩
      let msg2 : KeyExchangeStep :=
        ⟨.sendRI, [.app .hash [.atom (.esk .initiator)], .atom (.id .initiator)]⟩
      let knR1 := updateKnowledge (initialPartyKnowledge .responder) msg1
      let knI2 := updateKnowledge (initialPartyKnowledge .initiator) msg2
      KeyExchangeAtom.esk .initiator ∈ knR1 ∧
        (MessageTerm.app KeyExchangeFunc.hash
          [.atom (.esk .initiator), .atom (.pk .responder)]).atoms ⊆
          knI2 ∩ knR1 := by
  let msg1 : KeyExchangeStep :=
    ⟨.sendIR, [
      mkAenc [.atom (.id .responder)] (.atom (.pk .responder)),
      .app .hash [mkSenc [.atom (.esk .initiator)] (.atom .presharedKey)],
      .atom (.esk .initiator)
    ]⟩
  let msg2 : KeyExchangeStep :=
    ⟨.sendRI, [.app .hash [.atom (.esk .initiator)], .atom (.id .initiator)]⟩
  have heskR : KeyExchangeAtom.esk .initiator ∈
      updateKnowledge (initialPartyKnowledge .responder) msg1 :=
    mem_updateKnowledge_of_atom (by simp [msg1])
  have hidR : KeyExchangeAtom.id .initiator ∈
      updateKnowledge (initialPartyKnowledge .responder) msg1 :=
    subset_updateKnowledge _ _
      (publicAtoms_subset_initialPartyKnowledge .responder (id_mem_publicAtoms .initiator))
  have hpkR : KeyExchangeAtom.pk .responder ∈
      updateKnowledge (initialPartyKnowledge .responder) msg1 :=
    subset_updateKnowledge _ _
      (publicAtoms_subset_initialPartyKnowledge .responder (pk_mem_publicAtoms .responder))
  have heskI : KeyExchangeAtom.esk .initiator ∈
      updateKnowledge (initialPartyKnowledge .initiator) msg2 :=
    subset_updateKnowledge _ _ (esk_mem_initialPartyKnowledge .initiator)
  have hpkI : KeyExchangeAtom.pk .responder ∈
      updateKnowledge (initialPartyKnowledge .initiator) msg2 :=
    subset_updateKnowledge _ _
      (publicAtoms_subset_initialPartyKnowledge .initiator (pk_mem_publicAtoms .responder))
  refine ⟨rfl, ?_, heskR, ?_⟩
  · simp only [exampleGeneratedProtocol_eq, IsKnowledgeValidTrace, Nat.zero_mod, ↓reduceIte]
    refine ⟨trivial, by simp, by simp, ?_, trivial, by simp, by simp, ?_, trivial⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · refine ⟨?_, by simp [mkAenc_eq_app]⟩
        intro a ha
        simp only [mkAenc_eq_app, MessageTerm.atoms_app, MessageTerm.atoms_atom, List.cons_append,
          List.nil_append, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact publicAtoms_subset_initialPartyKnowledge .initiator (id_mem_publicAtoms .responder)
        · exact publicAtoms_subset_initialPartyKnowledge .initiator (pk_mem_publicAtoms .responder)
      · refine ⟨?_, by simp [mkSenc_eq_app]⟩
        intro a ha
        simp only [mkSenc_eq_app, MessageTerm.atoms_app, MessageTerm.atoms_atom, List.cons_append,
          List.nil_append, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact esk_mem_initialPartyKnowledge .initiator
        · exact presharedKey_mem_initialPartyKnowledge .initiator
      · refine ⟨?_, by simp⟩
        intro a ha
        simp only [MessageTerm.atoms_atom, Finset.mem_singleton] at ha
        subst ha
        exact esk_mem_initialPartyKnowledge .initiator
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · refine ⟨?_, by simp⟩
        intro a ha
        simp only [MessageTerm.atoms_app, MessageTerm.atoms_atom, List.map_cons, List.map_nil,
          List.foldr_cons, List.foldr_nil, Finset.union_empty, Finset.mem_singleton] at ha
        subst ha
        exact heskR
      · refine ⟨?_, by simp⟩
        intro a ha
        simp only [MessageTerm.atoms_atom, Finset.mem_singleton] at ha
        subst ha
        exact hidR
  · intro a ha
    simp only [MessageTerm.atoms_app, MessageTerm.atoms_atom, List.map_cons, List.map_nil,
      List.foldr_cons, List.foldr_nil, Finset.union_empty, Finset.mem_union,
      Finset.mem_singleton] at ha
    rw [Finset.mem_inter]
    rcases ha with rfl | rfl
    · exact ⟨heskI, heskR⟩
    · exact ⟨hpkI, hpkR⟩

end

end Papers.arxiv_2304_13249
