module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze Yu Zhang, Weibo Gao, "Quantum Fourier
   Transform for Image Processing", arXiv:2305.05953, https://arxiv.org/abs/2305.05953. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Register
public import Papers.arxiv_2305_05953.QFT

import CslibFrontier.Computability.Circuit.Quantum.Code
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.SymmDiff

/-!
# Quantum Frequency-Domain Filter Oracle and Postselection

Formalization of Section 4 of Ze Yu Zhang and Weibo Gao, *Quantum Fourier Transform for Image
Processing* (`arXiv:2305.05953`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2305_05953.markOracle`: the bipartite unitary oracle `|b, k⟩ ↦ |b ⊕ [k ∈ M], k⟩`
  marking unwanted frequency basis states `M` on the ancilla qubit (§4.1, §4.3).
* `Papers.arxiv_2305_05953.freqMask`: frequency-domain masking `k ↦ if k ∈ M then 0 else φ k`.
* `Papers.arxiv_2305_05953.filterPreMeasureState`: joint ancilla–data state after `IQFT` and
  `markOracle` (§4.1, Fig. 1).
* `Papers.arxiv_2305_05953.postSelectProb`: probability of measuring `|0⟩` on the ancilla qubit.
* `Papers.arxiv_2305_05953.quantumFilterOutput` and
  `Papers.arxiv_2305_05953.classicalFilterOutput`: final states of the quantum postselection
  filtering pipeline and classical DFT/mask/IDFT filtering pipeline (§4.1, §4.3.1.2).
* `Papers.arxiv_2305_05953.prefixCluster` and `Papers.arxiv_2305_05953.clusterMarkGate`:
  optimized prefix/cluster marking subroutines as genuine `Cslib.Quantum.PlacedGate`s (§4.4).

## Main results

* `Papers.arxiv_2305_05953.markOracle_mul`: composing marking oracles computes the symmetric
  difference `markOracle S₂ * markOracle S₁ = markOracle (symmDiff S₁ S₂)` (§4.4).
* `Papers.arxiv_2305_05953.markOracle_unmark_subset`: cluster-then-unmark rule
  `markOracle E * markOracle C = markOracle (C \ E)` for `E ⊆ C` (§4.4).
* `Papers.arxiv_2305_05953.measure_ancilla_false_eq` and
  `Papers.arxiv_2305_05953.postSelectProb_eq_one_sub_marked`: ancilla measurement probability
  equals `1 - ∑_{k ∈ M} |(IQFT ψ)_k|²` (§4.1, §4.3.1.1).
* `Papers.arxiv_2305_05953.quantumFilterOutput_eq_renormalized_classical`: exact equivalence
  between quantum postselected filtering and classical DFT/mask/IDFT filtering up to the
  renormalization factor `1 / √p₀` (§4.3.1.2, lines 251 and 273–274).
* `Papers.arxiv_2305_05953.quantumFilterOutput_real_of_symmetric_mask`: symmetric frequency
  masks preserve reality of real-valued signals (§2.4, §4.3).
* `Papers.arxiv_2305_05953.quantumFilterOutput_outcome_true_eq_compl`: alternative ancilla
  postselection (`|1⟩`) implements the exact complementary filter (§4.5.1.2).
* `Papers.arxiv_2305_05953.card_prefixCluster` and
  `Papers.arxiv_2305_05953.clusterMarkCircuit_eval_ket`: cardinality `2^(n - |I|)` and exact
  XOR-composition of multi-controlled cluster-marking circuits (§4.4, §4.5).
-/

public section

namespace Papers.arxiv_2305_05953

open Matrix Finset ZMod Cslib.Quantum
open scoped Kronecker

/-! ### Section 4.1: Marking Oracle -/

/-- Basis permutation `|b, k⟩ ↦ |b ⊕ [k ∈ M], k⟩` induced by marking subset `M` on the ancilla
qubit (§4.1). -/
public def markPerm {ι : Type*} [DecidableEq ι] (M : Finset ι) (p : Bool × ι) : Bool × ι :=
  (p.1 ^^ decide (p.2 ∈ M), p.2)

/-- `markPerm M` is an involution. -/
theorem markPerm_involutive {ι : Type*} [DecidableEq ι] (M : Finset ι) :
    Function.Involutive (markPerm M) := by
  intro ⟨b, k⟩
  by_cases h : k ∈ M <;> cases b <;> simp [markPerm, h]

private def markOracleMatrix {ι : Type*} [DecidableEq ι] (M : Finset ι) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  Matrix.of fun p q ↦ if p = markPerm M q then 1 else 0

private theorem markOracleMatrix_isHermitian {ι : Type*} [DecidableEq ι] (M : Finset ι) :
    (markOracleMatrix M).IsHermitian := by
  ext p q
  simp only [conjTranspose_apply, markOracleMatrix, of_apply]
  have hiff : q = markPerm M p ↔ p = markPerm M q := by
    constructor <;> intro h <;> subst h <;> exact (markPerm_involutive M _).symm
  simp only [hiff]
  split_ifs <;> simp

private theorem markOracleMatrix_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Finset ι) :
    markOracleMatrix M * markOracleMatrix M = 1 := by
  ext p r
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [markOracleMatrix, of_apply, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' univ (markPerm M r)]
  simp [markPerm_involutive M r]

/-- The **frequency marking oracle** `O_M ∈ U(Bool × ι)`: flips the ancilla qubit iff the data
register is in the marked set `M` (§4.1, §4.3). -/
noncomputable def markOracle {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Finset ι) :
    Matrix.unitaryGroup (Bool × ι) ℂ :=
  ⟨markOracleMatrix M,
    (markOracleMatrix_isHermitian M).mem_unitaryGroup_of_mul_self (markOracleMatrix_mul_self M)⟩

/-- `markOracle M` is self-inverse (`O_M² = I`). -/
theorem markOracle_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Finset ι) :
    markOracle M * markOracle M = 1 :=
  Subtype.ext (markOracleMatrix_mul_self M)

/-- Matrix-vector action of `markOracle M`: `(O_M v)(b, k) = v(b ⊕ [k ∈ M], k)`. -/
theorem markOracle_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Finset ι)
    (v : Bool × ι → ℂ) (b : Bool) (k : ι) :
    ((markOracle M : Matrix (Bool × ι) (Bool × ι) ℂ) *ᵥ v) (b, k) =
      v (b ^^ decide (k ∈ M), k) := by
  rw [mulVec, dotProduct]
  change ∑ q : Bool × ι, (if (b, k) = markPerm M q then (1 : ℂ) else 0) * v q =
    v (markPerm M (b, k))
  have hcond (q : Bool × ι) : ((b, k) = markPerm M q) ↔ (q = markPerm M (b, k)) := by
    constructor <;> intro h
    · rw [h, markPerm_involutive M]
    · rw [h, markPerm_involutive M]
  simp only [hcond, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]

/-- Composition of marking oracles computes the symmetric difference (XOR) of the marked sets
(§4.4). -/
theorem markOracle_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (S₁ S₂ : Finset ι) :
    markOracle S₂ * markOracle S₁ = markOracle (symmDiff S₁ S₂) := by
  apply Subtype.ext
  ext ⟨b, k⟩ q
  have hvec (v : Bool × ι → ℂ) :
      (((markOracle S₂ * markOracle S₁ : Matrix.unitaryGroup (Bool × ι) ℂ) :
          Matrix (Bool × ι) (Bool × ι) ℂ) *ᵥ v) (b, k) =
        ((markOracle (symmDiff S₁ S₂) : Matrix (Bool × ι) (Bool × ι) ℂ) *ᵥ v) (b, k) := by
    rw [Submonoid.coe_mul, ← mulVec_mulVec, markOracle_mulVec_apply, markOracle_mulVec_apply,
      markOracle_mulVec_apply]
    congr 1
    by_cases h1 : k ∈ S₁ <;> by_cases h2 : k ∈ S₂ <;>
      simp [Finset.mem_symmDiff, h1, h2]
  have := hvec (Pi.single q 1)
  simpa [mulVec, dotProduct, Pi.single_apply] using this

/-- Cluster-then-unmark rule (§4.4): marking a cluster `C` and then unmarking a subset `E ⊆ C`
marks exactly `C \ E`. -/
theorem markOracle_unmark_subset {ι : Type*} [Fintype ι] [DecidableEq ι] {E C : Finset ι}
    (hEC : E ⊆ C) :
    markOracle E * markOracle C = markOracle (C \ E) := by
  rw [markOracle_mul]
  congr 1
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
  constructor
  · rintro (⟨hC, hE⟩ | ⟨hE, hC⟩)
    · exact ⟨hC, hE⟩
    · exact absurd (hEC hE) hC
  · rintro ⟨hC, hE⟩
    exact Or.inl ⟨hC, hE⟩

/-- Composing a list of marking subroutines `O_{S₁}, …, O_{Sᵣ}` marks their iterated symmetric
difference (§4.4). -/
theorem markOracle_listProd {ι : Type*} [Fintype ι] [DecidableEq ι] (Ls : List (Finset ι)) :
    (Ls.map markOracle).reverse.prod = markOracle (Ls.foldl symmDiff ∅) := by
  suffices h : ∀ (acc : Finset ι) (L : List (Finset ι)),
      (L.map markOracle).reverse.prod * markOracle acc = markOracle (L.foldl symmDiff acc) by
    have h0 := h ∅ Ls
    have hempty : markOracle (∅ : Finset ι) = 1 := by
      apply Subtype.ext
      ext ⟨b, k⟩ ⟨b', k'⟩
      simp [markOracle, markOracleMatrix, markPerm, Matrix.one_apply]
    rw [hempty, mul_one] at h0
    exact h0
  intro acc L
  induction L generalizing acc with
  | nil => simp
  | cons S L ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      List.foldl_cons, mul_assoc, markOracle_mul]
    exact ih (symmDiff acc S)

/-! ### Section 4.1 & 4.3: Frequency Masking, Postselection, and Classical Equivalence -/

/-- Frequency-domain mask zeroing out every coordinate in `M` and keeping `Mᶜ`. -/
noncomputable def freqMask {ι : Type*} [DecidableEq ι] (M : Finset ι)
    (φ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun k ↦ if k ∈ M then 0 else φ.ofLp k

/-- Entry formula for `freqMask`. -/
theorem freqMask_apply {ι : Type*} [DecidableEq ι] (M : Finset ι)
    (φ : EuclideanSpace ℂ ι) (k : ι) :
    (freqMask M φ).ofLp k = if k ∈ M then 0 else φ.ofLp k := by
  rfl

/-- Applying `markOracle M` to `|0⟩ ⊗ φ` moves marked amplitudes to `|1⟩` and keeps unmarked
amplitudes on `|0⟩` (§4.3.1.1, line 181). -/
theorem unitaryEquiv_markOracle_prodState_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Finset ι) (φ : EuclideanSpace ℂ ι) (b : Bool) (k : ι) :
    (unitaryEquiv (markOracle M) (prodState (ket false) φ)).ofLp (b, k) =
      if b = decide (k ∈ M) then φ.ofLp k else 0 := by
  rw [unitaryEquiv_apply, markOracle_mulVec_apply, prodState_apply, ket_apply]
  cases b <;> by_cases hk : k ∈ M <;> simp [hk]

/-- Conditional state on ancilla outcome `|0⟩` after `markOracle M` is `freqMask M φ`. -/
theorem condState_false_markOracle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Finset ι) (φ : EuclideanSpace ℂ ι) :
    condState false (unitaryEquiv (markOracle M) (prodState (ket false) φ)) = freqMask M φ := by
  ext k
  rw [condState_apply, unitaryEquiv_markOracle_prodState_false, freqMask_apply]
  by_cases hk : k ∈ M <;> simp [hk]

/-- Conditional state on ancilla outcome `|1⟩` after `markOracle M` is `freqMask Mᶜ φ`. -/
theorem condState_true_markOracle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Finset ι) (φ : EuclideanSpace ℂ ι) :
    condState true (unitaryEquiv (markOracle M) (prodState (ket false) φ)) = freqMask Mᶜ φ := by
  ext k
  rw [condState_apply, unitaryEquiv_markOracle_prodState_false, freqMask_apply]
  by_cases hk : k ∈ M <;> simp [hk]

/-- The bipartite ancilla–data state immediately before ancilla measurement in the 4-stage
quantum filter circuit: `O_M (I ⊗ IQFT) (|0⟩ ⊗ ψ)` (§4.1, Fig. 1). -/
noncomputable def filterPreMeasureState (N : ℕ) [NeZero N] (M : Finset (ZMod N))
    (ψ : EuclideanSpace ℂ (ZMod N)) : EuclideanSpace ℂ (Bool × ZMod N) :=
  unitaryEquiv (markOracle M * onSecond (iqft N)) (prodState (ket false) ψ)

/-- Action of `onSecond U` on a product state `|b⟩ ⊗ ψ`. -/
theorem unitaryEquiv_onSecond_prodState {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (U : Matrix.unitaryGroup κ ℂ)
    (φ : EuclideanSpace ℂ ι) (ψ : EuclideanSpace ℂ κ) :
    unitaryEquiv (onSecond (ι := ι) U) (prodState φ ψ) = prodState φ (unitaryEquiv U ψ) := by
  ext ⟨a, k⟩
  rw [unitaryEquiv_apply, coe_onSecond, Matrix.one_kronecker_mulVec_apply, prodState_apply,
    unitaryEquiv_apply]
  simp only [prodState_apply, mulVec, dotProduct, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

/-- `filterPreMeasureState` preserves Euclidean norm. -/
theorem norm_filterPreMeasureState (N : ℕ) [NeZero N] (M : Finset (ZMod N))
    (ψ : EuclideanSpace ℂ (ZMod N)) :
    ‖filterPreMeasureState N M ψ‖ = ‖ψ‖ := by
  rw [filterPreMeasureState, LinearIsometryEquiv.norm_map, norm_prodState, norm_ket, one_mul]

/-- The conditional data state on ancilla outcome `|0⟩` equals `freqMask M (IQFT ψ)`. -/
theorem condState_false_filterPreMeasureState (N : ℕ) [NeZero N] (M : Finset (ZMod N))
    (ψ : EuclideanSpace ℂ (ZMod N)) :
    condState false (filterPreMeasureState N M ψ) = freqMask M (unitaryEquiv (iqft N) ψ) := by
  rw [filterPreMeasureState, unitaryEquiv_mul, unitaryEquiv_onSecond_prodState,
    condState_false_markOracle]

/-- The conditional data state on ancilla outcome `|1⟩` equals `freqMask Mᶜ (IQFT ψ)`. -/
theorem condState_true_filterPreMeasureState (N : ℕ) [NeZero N] (M : Finset (ZMod N))
    (ψ : EuclideanSpace ℂ (ZMod N)) :
    condState true (filterPreMeasureState N M ψ) = freqMask Mᶜ (unitaryEquiv (iqft N) ψ) := by
  rw [filterPreMeasureState, unitaryEquiv_mul, unitaryEquiv_onSecond_prodState,
    condState_true_markOracle]

/-- The postselection probability `p₀` of measuring `|0⟩` on the ancilla qubit (§4.1, §4.3.1.1). -/
noncomputable def postSelectProb (N : ℕ) [NeZero N] (M : Finset (ZMod N))
    (ψ : EuclideanSpace ℂ (ZMod N)) : ℝ :=
  ‖condState false (filterPreMeasureState N M ψ)‖ ^ 2

/-- `postSelectProb` is nonnegative. -/
theorem postSelectProb_nonneg (N : ℕ) [NeZero N] (M : Finset (ZMod N))
    (ψ : EuclideanSpace ℂ (ZMod N)) :
    0 ≤ postSelectProb N M ψ :=
  sq_nonneg _

/-- Exact sum formula for `postSelectProb`: total squared modulus of unmarked frequency
amplitudes `∑_{k ∉ M} |(IQFT ψ)_k|²`. -/
theorem postSelectProb_eq_sum_compl (N : ℕ) [NeZero N] (M : Finset (ZMod N))
    (ψ : EuclideanSpace ℂ (ZMod N)) :
    postSelectProb N M ψ = ∑ k ∈ Mᶜ, ‖(unitaryEquiv (iqft N) ψ).ofLp k‖ ^ 2 := by
  rw [postSelectProb, condState_false_filterPreMeasureState, EuclideanSpace.norm_sq_eq]
  simp only [freqMask_apply]
  rw [← sum_add_sum_compl M]
  have hzero : ∑ k ∈ M, ‖if k ∈ M then (0 : ℂ) else (unitaryEquiv (iqft N) ψ).ofLp k‖ ^ 2 = 0 := by
    refine sum_eq_zero fun k hk ↦ ?_
    simp [hk]
  rw [hzero, zero_add]
  refine sum_congr rfl fun k hk ↦ ?_
  have hnot : k ∉ M := Finset.mem_compl.mp hk
  simp [hnot]

/-- For a unit state `ψ`, `postSelectProb N M ψ = 1 - ∑_{k ∈ M} |(IQFT ψ)_k|²` (§4.1, line 140). -/
theorem postSelectProb_eq_one_sub_marked (N : ℕ) [NeZero N] (M : Finset (ZMod N))
    {ψ : EuclideanSpace ℂ (ZMod N)} (hψ : ‖ψ‖ = 1) :
    postSelectProb N M ψ = 1 - ∑ k ∈ M, ‖(unitaryEquiv (iqft N) ψ).ofLp k‖ ^ 2 := by
  rw [postSelectProb_eq_sum_compl]
  have htot :
      ∑ k ∈ M, ‖(unitaryEquiv (iqft N) ψ).ofLp k‖ ^ 2 +
        ∑ k ∈ Mᶜ, ‖(unitaryEquiv (iqft N) ψ).ofLp k‖ ^ 2 = 1 := by
    rw [sum_add_sum_compl, ← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map, hψ, one_pow]
  linarith

/-- Measuring the ancilla qubit of `filterPreMeasureState` yields outcome `|0⟩` with probability
`postSelectProb N M ψ` (§4.1, §4.3.1.1). -/
theorem measure_ancilla_false_eq (N : ℕ) [NeZero N] (M : Finset (ZMod N))
    {ψ : EuclideanSpace ℂ (ZMod N)} (hψ : ‖ψ‖ = 1) :
    (Cslib.Quantum.measure (filterPreMeasureState N M ψ)
      (by rw [norm_filterPreMeasureState, hψ])).map Prod.fst false =
      ENNReal.ofReal (postSelectProb N M ψ) :=
  Cslib.Quantum.measure_map_fst_apply (filterPreMeasureState N M ψ)
    (by rw [norm_filterPreMeasureState, hψ]) false

/-- Measuring the ancilla qubit yields outcome `|1⟩` with probability `postSelectProb N Mᶜ ψ`
(§4.5.1.2). -/
theorem measure_ancilla_true_eq (N : ℕ) [NeZero N] (M : Finset (ZMod N))
    {ψ : EuclideanSpace ℂ (ZMod N)} (hψ : ‖ψ‖ = 1) :
    (Cslib.Quantum.measure (filterPreMeasureState N M ψ)
      (by rw [norm_filterPreMeasureState, hψ])).map Prod.fst true =
      ENNReal.ofReal (postSelectProb N Mᶜ ψ) := by
  rw [Cslib.Quantum.measure_map_fst_apply]
  congr 1
  rw [postSelectProb, condState_true_filterPreMeasureState, condState_false_filterPreMeasureState]

/-- Output state of the 4-stage quantum filtering circuit after postselecting ancilla `|0⟩`
and applying `QFT` (§4.1, Fig. 1). -/
noncomputable def quantumFilterOutput (N : ℕ) [NeZero N] (M : Finset (ZMod N))
    (ψ : EuclideanSpace ℂ (ZMod N)) : EuclideanSpace ℂ (ZMod N) :=
  unitaryEquiv (qft N) (postMeasure false (filterPreMeasureState N M ψ))

/-- Output vector of the classical DSP frequency-domain filtering pipeline:
`IDFT (mask_M (DFT ψ))` (§4.3.1.2). -/
noncomputable def classicalFilterOutput (N : ℕ) [NeZero N] (M : Finset (ZMod N))
    (ψ : EuclideanSpace ℂ (ZMod N)) : EuclideanSpace ℂ (ZMod N) :=
  WithLp.toLp 2 (𝓕⁻ (fun k ↦ if k ∈ M then 0 else 𝓕 ψ.ofLp k))

/-- Unnormalized equivalence: applying `QFT`, frequency mask `M`, and `IQFT` equals classical
`IDFT ∘ mask_M ∘ DFT` with exact cancellation of the `√N` and `1/√N` normalization factors
(§2.1.3, §4.3.1.2). -/
theorem qft_freqMask_iqft_eq_classicalFilterOutput (N : ℕ) [NeZero N] (M : Finset (ZMod N))
    (ψ : EuclideanSpace ℂ (ZMod N)) :
    unitaryEquiv (qft N) (freqMask M (unitaryEquiv (iqft N) ψ)) =
      classicalFilterOutput N M ψ := by
  have hsqrt_ne : (Real.sqrt N : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
  have hmask :
      (freqMask M (unitaryEquiv (iqft N) ψ)).ofLp =
        (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • (fun k ↦ if k ∈ M then 0 else 𝓕 ψ.ofLp k) := by
    ext k
    rw [freqMask_apply, unitaryEquiv_iqft_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    split_ifs <;> simp
  ext j
  rw [unitaryEquiv_qft_apply, hmask, _root_.map_smul, Pi.smul_apply, Pi.smul_apply, smul_smul]
  have hcancel : (Real.sqrt N : ℂ) * (((Real.sqrt N)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_inv, mul_inv_cancel₀ hsqrt_ne]
  rw [hcancel, one_smul]
  rfl

/-- The squared Euclidean norm of `classicalFilterOutput N M ψ` equals the ancilla postselection
probability `postSelectProb N M ψ` (§4.3.1.2). -/
theorem norm_sq_classicalFilterOutput (N : ℕ) [NeZero N] (M : Finset (ZMod N))
    (ψ : EuclideanSpace ℂ (ZMod N)) :
    ‖classicalFilterOutput N M ψ‖ ^ 2 = postSelectProb N M ψ := by
  rw [← qft_freqMask_iqft_eq_classicalFilterOutput, LinearIsometryEquiv.norm_map,
    postSelectProb, condState_false_filterPreMeasureState]

/-- **Main Quantum–Classical Filtering Equivalence Theorem (§4.1, §4.3.1.2 lines 251 & 273–274)**:
The postselected quantum filter output equals the classical DFT/mask/IDFT output multiplied by the
exact renormalization factor `1 / √(postSelectProb N M ψ)`. -/
theorem quantumFilterOutput_eq_renormalized_classical (N : ℕ) [NeZero N] (M : Finset (ZMod N))
    (ψ : EuclideanSpace ℂ (ZMod N)) :
    quantumFilterOutput N M ψ =
      (((Real.sqrt (postSelectProb N M ψ))⁻¹ : ℝ) : ℂ) • classicalFilterOutput N M ψ := by
  rw [quantumFilterOutput, postMeasure_def, _root_.map_smul, condState_false_filterPreMeasureState,
    qft_freqMask_iqft_eq_classicalFilterOutput]
  congr 2
  rw [postSelectProb, Real.sqrt_sq (norm_nonneg _), condState_false_filterPreMeasureState]

/-- Equivalently, the postselected quantum filter output is the $\ell^2$-normalization of the
classical filtered signal (§4.3.1.2). -/
theorem quantumFilterOutput_eq_normalize_classical (N : ℕ) [NeZero N] (M : Finset (ZMod N))
    (ψ : EuclideanSpace ℂ (ZMod N)) :
    quantumFilterOutput N M ψ = normalizeState (classicalFilterOutput N M ψ) := by
  rw [quantumFilterOutput_eq_renormalized_classical, normalizeState_eq_smul]
  congr 2
  rw [← norm_sq_classicalFilterOutput, Real.sqrt_sq (norm_nonneg _)]

/-- Whenever `postSelectProb N M ψ > 0`, the postselected quantum filter output is a unit state
(§4.1). -/
theorem norm_quantumFilterOutput (N : ℕ) [NeZero N] (M : Finset (ZMod N))
    (ψ : EuclideanSpace ℂ (ZMod N)) (hp : 0 < postSelectProb N M ψ) :
    ‖quantumFilterOutput N M ψ‖ = 1 := by
  rw [quantumFilterOutput, LinearIsometryEquiv.norm_map]
  refine Cslib.Quantum.norm_postMeasure false _ ?_
  intro hzero
  rw [postSelectProb, hzero, norm_zero, zero_pow two_ne_zero] at hp
  exact lt_irrefl 0 hp

/-- **Reality Preservation under Symmetric Frequency Masks (§2.4, §4.3)**:
If the input signal is real-valued and the marked frequency set `M` is symmetric (`-k ∈ M ↔ k ∈ M`),
then every entry of `quantumFilterOutput` is real-valued (zero imaginary part). -/
theorem quantumFilterOutput_real_of_symmetric_mask (N : ℕ) [NeZero N] (M : Finset (ZMod N))
    (hM : ∀ k : ZMod N, -k ∈ M ↔ k ∈ M) (x : ZMod N → ℝ) (j : ZMod N) :
    ((quantumFilterOutput N M (ofRealVec x)).ofLp j).im = 0 := by
  rw [quantumFilterOutput, postMeasure_def, _root_.map_smul, condState_false_filterPreMeasureState,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_im, zero_mul,
    add_zero]
  have him : ((unitaryEquiv (qft N) (freqMask M (unitaryEquiv (iqft N) (ofRealVec x)))).ofLp j).im
      = 0 := by
    refine qft_real_of_conj_symm N (fun k ↦ ?_) j
    simp only [freqMask_apply]
    by_cases hk : k ∈ M
    · simp [hk, (hM k).mpr hk]
    · simp [hk, mt (hM k).mp hk, iqft_real_conj_symm]
  rw [him, mul_zero]

/-- **Complementary Filter Duality (§4.5.1.2, line 397)**:
Postselecting on the alternative ancilla outcome `|1⟩` of the *same* marking circuit `O_M`
produces the exact complementary filter `quantumFilterOutput N Mᶜ ψ` (e.g., high-pass from a
low-pass marking circuit). -/
theorem quantumFilterOutput_outcome_true_eq_compl (N : ℕ) [NeZero N] (M : Finset (ZMod N))
    (ψ : EuclideanSpace ℂ (ZMod N)) :
    unitaryEquiv (qft N) (postMeasure true (filterPreMeasureState N M ψ)) =
      quantumFilterOutput N Mᶜ ψ := by
  rw [quantumFilterOutput, postMeasure_def, postMeasure_def,
    condState_true_filterPreMeasureState, condState_false_filterPreMeasureState]

/-! ### Section 4.4: Optimized Prefix / Cluster Marking Circuits -/

/-- A **prefix/cluster set** on `n` qubits: all computational basis states matching pattern `p` on
the constrained qubit positions `I` (§4.4, §4.5). -/
public def prefixCluster (n : ℕ) (I : Finset (Fin n)) (p : Fin n → Bool) :
    Finset (Fin n → Bool) :=
  univ.filter fun x ↦ ∀ i ∈ I, x i = p i

/-- Membership characterization of `prefixCluster`. -/
theorem mem_prefixCluster {n : ℕ} {I : Finset (Fin n)} {p x : Fin n → Bool} :
    x ∈ prefixCluster n I p ↔ ∀ i ∈ I, x i = p i := by
  simp [prefixCluster]

/-- **Cluster Size Theorem (§4.4, §4.5.1.1)**: fixing `|I|` qubits out of `n` marks exactly
`2^(n - |I|)` basis states simultaneously. -/
theorem card_prefixCluster (n : ℕ) (I : Finset (Fin n)) (p : Fin n → Bool) :
    (prefixCluster n I p).card = 2 ^ (n - I.card) := by
  let e : {x : Fin n → Bool // x ∈ prefixCluster n I p} ≃ ({j : Fin n // j ∉ I} → Bool) :=
    { toFun := fun ⟨x, _⟩ j ↦ x j.1
      invFun := fun f ↦
        ⟨fun i ↦ if h : i ∈ I then p i else f ⟨i, h⟩, by
          rw [mem_prefixCluster]
          intro i hi
          simp [hi]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext i
        by_cases hi : i ∈ I
        · simp [hi, (mem_prefixCluster.mp hx) i hi]
        · simp [hi]
      right_inv := fun f ↦ by
        ext ⟨j, hj⟩
        simp [hj] }
  have hcard : (prefixCluster n I p).card = Fintype.card ({j : Fin n // j ∉ I} → Bool) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr e
  rw [hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin]
  have hsub : Fintype.card {x : Fin n // x ∈ I} = I.card := Fintype.card_coe I
  rw [hsub]

/-- Wire embedding placing the ancilla qubit at wire `0` and the constrained control qubits `I` at
wires `1, …, |I|` inside an `(n + 1)`-qubit register (`0` = ancilla, `Fin.succ i` = data qubit `i`).
-/
private def clusterWires (n : ℕ) (I : Finset (Fin n)) : Fin (I.card + 1) ↪ Fin (n + 1) where
  toFun := Fin.cases 0 fun j ↦ Fin.succ (I.orderEmbOfFin rfl j)
  inj' := by
    intro a b
    refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b <;> intro hab
    · rfl
    · simp only [Fin.cases_zero, Fin.cases_succ] at hab
      exact absurd hab.symm (Fin.succ_ne_zero _)
    · simp only [Fin.cases_zero, Fin.cases_succ] at hab
      exact absurd hab (Fin.succ_ne_zero _)
    · simp only [Fin.cases_succ, Fin.succ_inj] at hab
      exact congrArg Fin.succ ((I.orderEmbOfFin rfl).injective hab)

private def clusterFlipFn {n : ℕ} (I : Finset (Fin n)) (p : Fin n → Bool)
    (z : Fin (I.card + 1) → Bool) : Fin (I.card + 1) → Bool :=
  Function.update z 0 (z 0 ^^ decide (∀ j : Fin I.card, z j.succ = p (I.orderEmbOfFin rfl j)))

private theorem clusterFlipFn_involutive {n : ℕ} (I : Finset (Fin n)) (p : Fin n → Bool) :
    Function.Involutive (clusterFlipFn I p) := by
  intro z
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [clusterFlipFn]
  · simp [clusterFlipFn]

/-- A single `(I.card + 1)`-qubit reversible placed gate implementing the prefix/cluster marking
subroutine for `(I, p)` on an `(n + 1)`-qubit register (wire `0` = ancilla, wires `1..n` = data)
(§4.4, Fig. 21). -/
noncomputable def clusterMarkGate (n : ℕ) (I : Finset (Fin n)) (p : Fin n → Bool) :
    PlacedGate (n + 1) :=
  ⟨I.card + 1, Gate.ofInvolutive (clusterFlipFn I p) (clusterFlipFn_involutive I p),
    clusterWires n I⟩

/-- Basis-state action of `clusterMarkGate`: flips the ancilla qubit `0` iff the data register
`y ∘ Fin.succ` lies in `prefixCluster n I p` (§4.4). -/
theorem clusterMarkGate_eval_ket (n : ℕ) (I : Finset (Fin n)) (p : Fin n → Bool)
    (y : Fin (n + 1) → Bool) :
    (clusterMarkGate n I p).eval (ket y) =
      ket (Function.update y 0 (y 0 ^^ decide (y ∘ Fin.succ ∈ prefixCluster n I p))) := by
  have hstep :=
    PlacedGate.eval_ofPerm_ket_of_update
      ((clusterFlipFn_involutive I p).toPerm (clusterFlipFn I p))
      (clusterWires n I) 0
      (fun z ↦ z 0 ^^ decide (∀ j : Fin I.card, z j.succ = p (I.orderEmbOfFin rfl j)))
      (fun _ ↦ rfl) y
  change (clusterMarkGate n I p).eval (ket y) = _ at hstep
  rw [hstep]
  have hw0 : clusterWires n I 0 = 0 := rfl
  have hwsucc (j : Fin I.card) : clusterWires n I j.succ = Fin.succ (I.orderEmbOfFin rfl j) := rfl
  rw [hw0]
  congr 2
  simp only [Function.comp_apply, hw0, hwsucc]
  congr 1
  simp only [decide_eq_decide, mem_prefixCluster]
  constructor
  · intro h i hi
    have hmem : i ∈ Set.range (I.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hi
    obtain ⟨j, rfl⟩ := hmem
    exact h j
  · intro h j
    exact h _ (Finset.orderEmbOfFin_mem I rfl j)

/-- A quantum circuit composed of a list of cluster-marking subroutines (§4.4). -/
noncomputable def clusterMarkCircuit (n : ℕ)
    (clusters : List (Finset (Fin n) × (Fin n → Bool))) : Circuit (n + 1) :=
  clusters.map fun c ↦ clusterMarkGate n c.1 c.2

/-- The number of gates in `clusterMarkCircuit n clusters` equals `clusters.length`. -/
theorem clusterMarkCircuit_length (n : ℕ)
    (clusters : List (Finset (Fin n) × (Fin n → Bool))) :
    (clusterMarkCircuit n clusters).length = clusters.length := by
  simp [clusterMarkCircuit]

/-- **Optimized Cluster Marking Circuit Theorem (§4.4, lines 337–360)**:
Executing `r` cluster-marking gates on an `(n + 1)`-qubit register flips the ancilla qubit `0` on
exactly the iterated symmetric difference of the `r` clusters, leaving all data qubits unchanged. -/
theorem clusterMarkCircuit_eval_ket (n : ℕ)
    (clusters : List (Finset (Fin n) × (Fin n → Bool))) (y : Fin (n + 1) → Bool) :
    (clusterMarkCircuit n clusters).eval (ket y) =
      ket (Function.update y 0
        (y 0 ^^ decide (y ∘ Fin.succ ∈
          (clusters.map fun c ↦ prefixCluster n c.1 c.2).foldl symmDiff ∅))) := by
  suffices h : ∀ (acc : Finset (Fin n → Bool)) (L : List (Finset (Fin n) × (Fin n → Bool)))
      (z : Fin (n + 1) → Bool),
      (clusterMarkCircuit n L).eval
          (ket (Function.update z 0 (z 0 ^^ decide (z ∘ Fin.succ ∈ acc)))) =
        ket (Function.update z 0
          (z 0 ^^ decide (z ∘ Fin.succ ∈
            (L.map fun c ↦ prefixCluster n c.1 c.2).foldl symmDiff acc))) by
    have h0 := h ∅ clusters y
    simpa [Function.update_eq_self] using h0
  intro acc L
  induction L generalizing acc with
  | nil =>
    intro z
    simp [clusterMarkCircuit]
  | cons c L ih =>
    intro z
    simp only [clusterMarkCircuit, List.map_cons, Circuit.eval_cons, List.foldl_cons]
    rw [clusterMarkGate_eval_ket]
    have hsucc :
        Function.update z 0 (z 0 ^^ decide (z ∘ Fin.succ ∈ acc)) ∘ Fin.succ = z ∘ Fin.succ := by
      funext i
      simp
    have hupd :
        Function.update (Function.update z 0 (z 0 ^^ decide (z ∘ Fin.succ ∈ acc))) 0
          ((Function.update z 0 (z 0 ^^ decide (z ∘ Fin.succ ∈ acc))) 0 ^^
            decide ((Function.update z 0 (z 0 ^^ decide (z ∘ Fin.succ ∈ acc)) ∘ Fin.succ) ∈
              prefixCluster n c.1 c.2)) =
        Function.update z 0
          (z 0 ^^ decide (z ∘ Fin.succ ∈ symmDiff acc (prefixCluster n c.1 c.2))) := by
      rw [hsucc, Function.update_idem, Function.update_self]
      congr 1
      by_cases h1 : z ∘ Fin.succ ∈ acc <;>
        by_cases h2 : z ∘ Fin.succ ∈ prefixCluster n c.1 c.2 <;>
        simp [Finset.mem_symmDiff, h1, h2]
    rw [hupd]
    exact ih (symmDiff acc (prefixCluster n c.1 c.2)) z

end Papers.arxiv_2305_05953
