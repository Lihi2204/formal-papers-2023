module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Leone, Salvatore F. E. Oliviero,
   Alioscia Hamma, "Learning t-doped stabilizer states", arXiv:2305.15398,
   https://arxiv.org/abs/2305.15398, DOI: https://doi.org/10.22331/q-2024-05-27-1361. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15398.BellSampling
public import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Probabilistic Primitives for Stage-1 Stabilizer-Group Learning

This module formalizes the Stage-1 probabilistic subroutines underlying Algorithms 1 and 2 of
Leone, Oliviero, and Hamma, *Learning $t$-doped stabilizer states* (`arXiv:2305.15398`):
- Single-shot projective Pauli measurement distributions `pauliMeasurePMF` and $M$-shot
  stabilizer-membership tests (Section 3, Eq. (283), L285; Appendix C.2, L418), including both
  the exact all-$+1$ bound $(1 - 2^{-t})(\frac{1 + h_{\max}}{2})^M$, the repaired all-equal bound
  $(1 - 2^{-t})(\frac{1 + h_{\max}}{2})^{M-1}$, and a concrete counterexample at $M = 1$ showing
  the un-repaired bound fails for the all-equal test,
- Montanaro's subspace-spanning union bound over $\mathbb{F}_2^m$ (Section 3, L285; Appendix A.2,
  L403–407) and its specialization to $K + 1$ Bell-sampling draws from $\widetilde{\Xi}_\sigma$
  for stabilizer states,
- Unified Stage-1 stabilizer-group learning (`prob_stage1_samples_fail_le`) from any distribution
  that hits $G_\psi$ with probability $\ge q_{\min}$ and is conditionally uniform on $G_\psi$.
-/

public section

namespace Papers.arxiv_2305_15398

open Matrix Finset Cslib.Quantum Cslib.BitString Cslib.Probability.PMF
open scoped ComplexOrder

/-! ### Pauli measurement distribution and $M$-shot stabilizer tests -/

/-- Outcome distribution of a projective measurement of Pauli operator $P$ on $|\psi\rangle$:
`true` represents $+1$ (probability $\frac{1 + \mathrm{tr}(P\psi)}{2}$) and `false` represents
$-1$ (probability $\frac{1 - \mathrm{tr}(P\psi)}{2}$). -/
noncomputable def pauliMeasurePMF {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (p : PauliLabel n) :
    PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal
      (if b then (1 + pauliExpect ψ p) / 2 else (1 - pauliExpect ψ p) / 2)) <| by
    have hle := abs_le.mp (abs_pauliExpect_le_one hψ p)
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    have h1 : (1 + pauliExpect ψ p) / 2 + (1 - pauliExpect ψ p) / 2 = 1 := by ring
    rw [h1, ENNReal.ofReal_one]

theorem pauliMeasurePMF_true {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) (p : PauliLabel n) :
    (pauliMeasurePMF ψ hψ p true).toReal = (1 + pauliExpect ψ p) / 2 := by
  have hle := abs_le.mp (abs_pauliExpect_le_one hψ p)
  unfold pauliMeasurePMF
  simp [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ (1 + pauliExpect ψ p) / 2)]

theorem pauliMeasurePMF_false {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) (p : PauliLabel n) :
    (pauliMeasurePMF ψ hψ p false).toReal = (1 - pauliExpect ψ p) / 2 := by
  have hle := abs_le.mp (abs_pauliExpect_le_one hψ p)
  unfold pauliMeasurePMF
  simp [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ (1 - pauliExpect ψ p) / 2)]

/-- Numeric sign (`+1` for `true`, `-1` for `false`) of a single Pauli measurement outcome. -/
def outcomeSign (b : Bool) : ℝ := if b then 1 else -1

theorem abs_outcomeSign (b : Bool) : |outcomeSign b| = 1 := by
  cases b <;> simp [outcomeSign]

theorem pauliMeasurePMF_mean {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) (p : PauliLabel n) :
    ∑ b : Bool, (pauliMeasurePMF ψ hψ p b).toReal * outcomeSign b = pauliExpect ψ p := by
  rw [Fintype.sum_bool, pauliMeasurePMF_true, pauliMeasurePMF_false]
  simp only [outcomeSign, ↓reduceIte, Bool.false_eq_true]
  ring

/-- The all-equal predicate on `M` measurement shots (Section 3, L285). -/
def allEqualShots {M : ℕ} (s : Fin M → Bool) : Prop :=
  (∀ j : Fin M, s j = true) ∨ (∀ j : Fin M, s j = false)

instance {M : ℕ} (s : Fin M → Bool) : Decidable (allEqualShots s) :=
  inferInstanceAs (Decidable ((∀ j : Fin M, s j = true) ∨ (∀ j : Fin M, s j = false)))

/-- **Section 3, Eq. (283)**: sampling from $\Xi_\psi$ hits $G_\psi$ with probability
$|G_\psi| / 2^n$, which is at least $2^{-t}$ for every $t$-doped stabilizer state. -/
theorem prob_charDist_mem_stabilizer {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    ∑ p ∈ stabilizerFinset ψ hψ, (charDist ψ hψ p).toReal =
      (Nat.card (stabilizerGroup ψ hψ) : ℝ) / (2 : ℝ) ^ n := by
  have hconst : ∀ p ∈ stabilizerFinset ψ hψ, (charDist ψ hψ p).toReal = 1 / (2 : ℝ) ^ n := by
    intro p hp
    rw [charDist_toReal, ← sq_abs, (mem_stabilizerGroup_iff hψ).mp
      ((mem_stabilizerFinset_iff hψ).mp hp), one_pow]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_stabilizerFinset, nsmul_eq_mul,
    mul_one_div]

theorem prob_charDist_mem_stabilizer_ge {n t : ℕ} {ψ : Qubits n} (hψ : IsTDopedState t ψ) :
    ((2 : ℝ) ^ t)⁻¹ ≤
      ∑ p ∈ stabilizerFinset ψ (norm_of_isTDopedState hψ),
        (charDist ψ (norm_of_isTDopedState hψ) p).toReal := by
  rw [prob_charDist_mem_stabilizer]
  have hb := (card_stabilizerGroup_bounds_of_isTDoped hψ).1
  rw [div_le_iff₀ (by positivity)] at hb
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Probability that `M` independent Pauli shots all equal `b`. -/
theorem prob_allShots_eq {n M : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) (p : PauliLabel n) (b : Bool) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦ pauliMeasurePMF ψ hψ p)).toOuterMeasure
      { s : Fin M → Bool | ∀ j, s j = b }).toReal =
      (pauliMeasurePMF ψ hψ p b).toReal ^ M := by
  have hset : { s : Fin M → Bool | ∀ j, s j = b } = { fun _ ↦ b } := by
    ext s; simp [funext_iff]
  rw [hset, PMF.toOuterMeasure_apply_singleton, pi_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow]

/-- Zero false negatives and exact phase recovery on $G_\psi$: for $P \in G_\psi$ and $M \ge 1$,
all $M$ shots agree with $\phi_P = \mathrm{tr}(P\psi)$ with probability $1$. -/
theorem prob_allEqual_and_phase_of_mem_stabilizer {n M : ℕ} (hM : 0 < M)
    {ψ : Qubits n} (hψ : ‖ψ‖ = 1) {p : PauliLabel n} (hp : p ∈ stabilizerGroup ψ hψ) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦ pauliMeasurePMF ψ hψ p)).toOuterMeasure
      { s : Fin M → Bool | allEqualShots s ∧ outcomeSign (s ⟨0, hM⟩) = pauliExpect ψ p }).toReal =
      1 := by
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp ((mem_stabilizerGroup_iff hψ).mp hp) with
    hpos | hneg
  · have hsub : { s : Fin M → Bool | ∀ j, s j = true } ⊆
        { s | allEqualShots s ∧ outcomeSign (s ⟨0, hM⟩) = pauliExpect ψ p } := by
      intro s hs
      exact ⟨Or.inl hs, by rw [hs ⟨0, hM⟩, hpos]; rfl⟩
    have h1 : ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦ pauliMeasurePMF ψ hψ p)).toOuterMeasure
        { s | ∀ j, s j = true }).toReal = 1 := by
      rw [prob_allShots_eq, pauliMeasurePMF_true, hpos]; norm_num
    have hle1 := toOuterMeasure_toReal_le_one
      (Cslib.Probability.PMF.pi (fun _ : Fin M ↦ pauliMeasurePMF ψ hψ p))
      { s | allEqualShots s ∧ outcomeSign (s ⟨0, hM⟩) = pauliExpect ψ p }
    have hge1 : (1 : ℝ) ≤ ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦
        pauliMeasurePMF ψ hψ p)).toOuterMeasure
        { s | allEqualShots s ∧ outcomeSign (s ⟨0, hM⟩) = pauliExpect ψ p }).toReal := by
      rw [← h1]
      exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦ pauliMeasurePMF ψ hψ p)).toOuterMeasure.mono
          hsub)
    linarith
  · have hsub : { s : Fin M → Bool | ∀ j, s j = false } ⊆
        { s | allEqualShots s ∧ outcomeSign (s ⟨0, hM⟩) = pauliExpect ψ p } := by
      intro s hs
      exact ⟨Or.inr hs, by rw [hs ⟨0, hM⟩, hneg]; rfl⟩
    have h1 : ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦ pauliMeasurePMF ψ hψ p)).toOuterMeasure
        { s | ∀ j, s j = false }).toReal = 1 := by
      rw [prob_allShots_eq, pauliMeasurePMF_false, hneg]; norm_num
    have hle1 := toOuterMeasure_toReal_le_one
      (Cslib.Probability.PMF.pi (fun _ : Fin M ↦ pauliMeasurePMF ψ hψ p))
      { s | allEqualShots s ∧ outcomeSign (s ⟨0, hM⟩) = pauliExpect ψ p }
    have hge1 : (1 : ℝ) ≤ ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦
        pauliMeasurePMF ψ hψ p)).toOuterMeasure
        { s | allEqualShots s ∧ outcomeSign (s ⟨0, hM⟩) = pauliExpect ψ p }).toReal := by
      rw [← h1]
      exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦ pauliMeasurePMF ψ hψ p)).toOuterMeasure.mono
          hsub)
    linarith

/-- Probability of `allEqualShots` for `M ≥ 1` shots on Pauli `p`:
equals $\left(\frac{1 + \mu}{2}\right)^M + \left(\frac{1 - \mu}{2}\right)^M$, bounded by both
$\left(\frac{1 + |\mu|}{2}\right)^{M - 1}$ and $2 \left(\frac{1 + |\mu|}{2}\right)^M$. -/
theorem prob_allEqualShots_bounds {n M : ℕ} (hM : 1 ≤ M) {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    (p : PauliLabel n) :
    let pr := ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦ pauliMeasurePMF ψ hψ p)).toOuterMeasure
      { s : Fin M → Bool | allEqualShots s }).toReal
    pr = ((1 + pauliExpect ψ p) / 2) ^ M + ((1 - pauliExpect ψ p) / 2) ^ M ∧
    pr ≤ ((1 + |pauliExpect ψ p|) / 2) ^ (M - 1) ∧
    pr ≤ 2 * ((1 + |pauliExpect ψ p|) / 2) ^ M := by
  intro pr
  have hunion : { s : Fin M → Bool | allEqualShots s } =
      { s : Fin M → Bool | ∀ j, s j = true } ∪ { s : Fin M → Bool | ∀ j, s j = false } := rfl
  have hdisj : Disjoint { s : Fin M → Bool | ∀ j, s j = true }
      { s : Fin M → Bool | ∀ j, s j = false } := by
    rw [Set.disjoint_left]
    intro s ht hf
    have h0t := ht ⟨0, hM⟩
    have h0f := hf ⟨0, hM⟩
    rw [h0t] at h0f
    exact Bool.noConfusion h0f
  have hadd : pr = ((1 + pauliExpect ψ p) / 2) ^ M + ((1 - pauliExpect ψ p) / 2) ^ M := by
    have hmeas : (Cslib.Probability.PMF.pi (fun _ : Fin M ↦ pauliMeasurePMF ψ hψ p)).toOuterMeasure
        { s | allEqualShots s } =
      (Cslib.Probability.PMF.pi (fun _ : Fin M ↦ pauliMeasurePMF ψ hψ p)).toOuterMeasure
        { s | ∀ j, s j = true } +
      (Cslib.Probability.PMF.pi (fun _ : Fin M ↦ pauliMeasurePMF ψ hψ p)).toOuterMeasure
        { s | ∀ j, s j = false } := by
      have hset1 : { s : Fin M → Bool | ∀ j, s j = true } = { fun _ ↦ true } := by
        ext s; simp [funext_iff]
      have hset2 : { s : Fin M → Bool | ∀ j, s j = false } = { fun _ ↦ false } := by
        ext s; simp [funext_iff]
      rw [hunion, hset1, hset2]
      have hne : (fun _ : Fin M ↦ true) ≠ (fun _ : Fin M ↦ false) := fun h ↦ by
        have := congrFun h ⟨0, hM⟩; exact Bool.noConfusion this
      simp only [PMF.toOuterMeasure_apply, tsum_fintype]
      rw [Finset.sum_congr rfl (fun s _ ↦ by rfl)]
      have hite : ∀ s : Fin M → Bool,
          Set.indicator ({fun _ ↦ true} ∪ {fun _ ↦ false})
            (Cslib.Probability.PMF.pi fun _ : Fin M ↦ pauliMeasurePMF ψ hψ p) s =
          Set.indicator {fun _ ↦ true}
            (Cslib.Probability.PMF.pi fun _ : Fin M ↦ pauliMeasurePMF ψ hψ p) s +
          Set.indicator {fun _ ↦ false}
            (Cslib.Probability.PMF.pi fun _ : Fin M ↦ pauliMeasurePMF ψ hψ p) s := fun s ↦ by
        by_cases h1 : s = fun _ ↦ true
        · subst h1; simp [hne]
        · by_cases h2 : s = fun _ ↦ false
          · subst h2; simp [Ne.symm hne]
          · simp [h1, h2]
      simp_rw [hite, Finset.sum_add_distrib]
    change ((Cslib.Probability.PMF.pi _).toOuterMeasure _).toReal = _
    rw [hmeas, ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _),
      prob_allShots_eq, prob_allShots_eq, pauliMeasurePMF_true, pauliMeasurePMF_false]
  have hle_abs := abs_le.mp (abs_pauliExpect_le_one hψ p)
  set x : ℝ := (1 + |pauliExpect ψ p|) / 2
  have hx_lo : (0 : ℝ) ≤ 1 - x := by
    have : |pauliExpect ψ p| ≤ 1 := abs_pauliExpect_le_one hψ p
    dsimp only [x]; linarith
  have hx_le : 1 - x ≤ x := by dsimp only [x]; linarith [abs_nonneg (pauliExpect ψ p)]
  have hsym : ((1 + pauliExpect ψ p) / 2) ^ M + ((1 - pauliExpect ψ p) / 2) ^ M =
      x ^ M + (1 - x) ^ M := by
    by_cases hpos : 0 ≤ pauliExpect ψ p
    · have hx1 : x = (1 + pauliExpect ψ p) / 2 := by simp [x, abs_of_nonneg hpos]
      have hx2 : 1 - x = (1 - pauliExpect ψ p) / 2 := by rw [hx1]; ring
      rw [hx2, hx1]
    · push Not at hpos
      have hx1 : x = (1 - pauliExpect ψ p) / 2 := by
        simp only [x, abs_of_neg hpos]; ring
      have hx2 : 1 - x = (1 + pauliExpect ψ p) / 2 := by rw [hx1]; ring
      rw [hx2, hx1, add_comm]
  refine ⟨hadd, ?_, ?_⟩
  · rw [hadd, hsym]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
    simp only [Nat.add_sub_cancel, pow_succ]
    have hpow : (1 - x) ^ k ≤ x ^ k := pow_le_pow_left₀ hx_lo hx_le k
    calc x ^ k * x + (1 - x) ^ k * (1 - x)
        ≤ x ^ k * x + x ^ k * (1 - x) := by gcongr
      _ = x ^ k := by ring
  · rw [hadd, hsym]
    have hpow : (1 - x) ^ M ≤ x ^ M := pow_le_pow_left₀ hx_lo hx_le M
    linarith

/-- **Appendix C.2 (L418, verbatim)** and **repaired Section 3 (L285)**:
for any $t$-doped stabilizer state $\psi_t$ and any upper bound $h_{\max} \in [0, 1]$ on
$\{|\mathrm{tr}(P\psi_t)| : P \notin G_{\psi_t}\}$:
1. (Appendix C.2, all-$+1$ test): joint probability of $P \notin G_{\psi_t}$ and all $M$ shots
   returning $+1$ is $\le (1 - 2^{-t}) (\frac{1 + h_{\max}}{2})^M$;
2. (Repaired Section 3 L285, all-equal test, $M \ge 1$): joint probability of $P \notin G_{\psi_t}$
   and all $M$ shots equal is $\le (1 - 2^{-t}) (\frac{1 + h_{\max}}{2})^{M - 1}$ and
   $\le 2 (1 - 2^{-t}) (\frac{1 + h_{\max}}{2})^M$. -/
theorem prob_stabTest_falsePositive_bounds {n t M : ℕ} (hM : 1 ≤ M) {ψ : Qubits n}
    (hψ_t : IsTDopedState t ψ) {hmax : ℝ}
    (hhmax : ∀ p : PauliLabel n, p ∉ stabilizerGroup ψ (norm_of_isTDopedState hψ_t) →
      |pauliExpect ψ p| ≤ hmax)
    (hhmax_nn : 0 ≤ hmax) :
    let hψ := norm_of_isTDopedState hψ_t
    (∑ p ∈ Finset.univ \ stabilizerFinset ψ hψ,
        (charDist ψ hψ p).toReal *
          ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦ pauliMeasurePMF ψ hψ p)).toOuterMeasure
            { s | ∀ j, s j = true }).toReal ≤
      (1 - ((2 : ℝ) ^ t)⁻¹) * ((1 + hmax) / 2) ^ M) ∧
    (∑ p ∈ Finset.univ \ stabilizerFinset ψ hψ,
        (charDist ψ hψ p).toReal *
          ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦ pauliMeasurePMF ψ hψ p)).toOuterMeasure
            { s | allEqualShots s }).toReal ≤
      (1 - ((2 : ℝ) ^ t)⁻¹) * ((1 + hmax) / 2) ^ (M - 1)) ∧
    (∑ p ∈ Finset.univ \ stabilizerFinset ψ hψ,
        (charDist ψ hψ p).toReal *
          ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦ pauliMeasurePMF ψ hψ p)).toOuterMeasure
            { s | allEqualShots s }).toReal ≤
      2 * (1 - ((2 : ℝ) ^ t)⁻¹) * ((1 + hmax) / 2) ^ M) := by
  classical
  intro hψ
  have hnonG_mass : ∑ p ∈ Finset.univ \ stabilizerFinset ψ hψ,
      (charDist ψ hψ p).toReal ≤ 1 - ((2 : ℝ) ^ t)⁻¹ := by
    have hsum1 : ∑ p : PauliLabel n, (charDist ψ hψ p).toReal = 1 := by
      have hts := PMF.tsum_coe (charDist ψ hψ)
      rw [tsum_fintype] at hts
      have htr := congrArg ENNReal.toReal hts
      rwa [ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at htr
    have hsplit : ∑ p ∈ stabilizerFinset ψ hψ, (charDist ψ hψ p).toReal +
        ∑ p ∈ Finset.univ \ stabilizerFinset ψ hψ,
          (charDist ψ hψ p).toReal = 1 := by
      rw [← hsum1, add_comm, Finset.sum_sdiff (Finset.subset_univ _)]
    linarith [prob_charDist_mem_stabilizer_ge hψ_t]
  refine ⟨?_, ?_, ?_⟩
  · calc ∑ p ∈ Finset.univ \ stabilizerFinset ψ hψ,
            (charDist ψ hψ p).toReal *
              ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦ pauliMeasurePMF ψ hψ p)).toOuterMeasure
                { s | ∀ j, s j = true }).toReal
        ≤ ∑ p ∈ Finset.univ \ stabilizerFinset ψ hψ,
            (charDist ψ hψ p).toReal * ((1 + hmax) / 2) ^ M := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hpnot : p ∉ stabilizerGroup ψ hψ :=
            mt (mem_stabilizerFinset_iff hψ).mpr (Finset.mem_sdiff.mp hp).2
          rw [prob_allShots_eq, pauliMeasurePMF_true]
          have hle1 : (1 + pauliExpect ψ p) / 2 ≤ (1 + hmax) / 2 := by
            linarith [le_abs_self (pauliExpect ψ p), hhmax p hpnot]
          have hnn : 0 ≤ (1 + pauliExpect ψ p) / 2 := by
            linarith [(abs_le.mp (abs_pauliExpect_le_one hψ p)).1]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hle1 M) ENNReal.toReal_nonneg
      _ = (∑ p ∈ Finset.univ \ stabilizerFinset ψ hψ,
            (charDist ψ hψ p).toReal) * ((1 + hmax) / 2) ^ M := by rw [Finset.sum_mul]
      _ ≤ (1 - ((2 : ℝ) ^ t)⁻¹) * ((1 + hmax) / 2) ^ M :=
          mul_le_mul_of_nonneg_right hnonG_mass (by positivity)
  · calc ∑ p ∈ Finset.univ \ stabilizerFinset ψ hψ,
            (charDist ψ hψ p).toReal *
              ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦ pauliMeasurePMF ψ hψ p)).toOuterMeasure
                { s | allEqualShots s }).toReal
        ≤ ∑ p ∈ Finset.univ \ stabilizerFinset ψ hψ,
            (charDist ψ hψ p).toReal * ((1 + hmax) / 2) ^ (M - 1) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hpnot : p ∉ stabilizerGroup ψ hψ :=
            mt (mem_stabilizerFinset_iff hψ).mpr (Finset.mem_sdiff.mp hp).2
          have hb := (prob_allEqualShots_bounds hM hψ p).2.1
          have hle1 : (1 + |pauliExpect ψ p|) / 2 ≤ (1 + hmax) / 2 := by linarith [hhmax p hpnot]
          have hpow := pow_le_pow_left₀ (by positivity) hle1 (M - 1)
          exact mul_le_mul_of_nonneg_left (hb.trans hpow) ENNReal.toReal_nonneg
      _ = (∑ p ∈ Finset.univ \ stabilizerFinset ψ hψ,
            (charDist ψ hψ p).toReal) * ((1 + hmax) / 2) ^ (M - 1) := by rw [Finset.sum_mul]
      _ ≤ (1 - ((2 : ℝ) ^ t)⁻¹) * ((1 + hmax) / 2) ^ (M - 1) :=
          mul_le_mul_of_nonneg_right hnonG_mass (by positivity)
  · calc ∑ p ∈ Finset.univ \ stabilizerFinset ψ hψ,
            (charDist ψ hψ p).toReal *
              ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦ pauliMeasurePMF ψ hψ p)).toOuterMeasure
                { s | allEqualShots s }).toReal
        ≤ ∑ p ∈ Finset.univ \ stabilizerFinset ψ hψ,
            (charDist ψ hψ p).toReal * (2 * ((1 + hmax) / 2) ^ M) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hpnot : p ∉ stabilizerGroup ψ hψ :=
            mt (mem_stabilizerFinset_iff hψ).mpr (Finset.mem_sdiff.mp hp).2
          have hb := (prob_allEqualShots_bounds hM hψ p).2.2
          have hle1 : (1 + |pauliExpect ψ p|) / 2 ≤ (1 + hmax) / 2 := by linarith [hhmax p hpnot]
          have hpow : 2 * ((1 + |pauliExpect ψ p|) / 2) ^ M ≤ 2 * ((1 + hmax) / 2) ^ M := by
            gcongr
          exact mul_le_mul_of_nonneg_left (hb.trans hpow) ENNReal.toReal_nonneg
      _ = (∑ p ∈ Finset.univ \ stabilizerFinset ψ hψ,
            (charDist ψ hψ p).toReal) * (2 * ((1 + hmax) / 2) ^ M) := by rw [Finset.sum_mul]
      _ ≤ (1 - ((2 : ℝ) ^ t)⁻¹) * (2 * ((1 + hmax) / 2) ^ M) :=
          mul_le_mul_of_nonneg_right hnonG_mass (by positivity)
      _ = 2 * (1 - ((2 : ℝ) ^ t)⁻¹) * ((1 + hmax) / 2) ^ M := by ring

/-- **Counterexample to the un-repaired Section 3 L285 bound for the all-equal test**:
for $n = 1, t = 1$, $|\psi_1\rangle = T|+\rangle$ ($h_{\max} = \sqrt{2}/2$, $G_{\psi_1} = \{I\}$)
and $M = 1$ shot, the joint false-positive probability for the all-equal test is $1/2$, strictly
exceeding $(1 - 2^{-1})(\frac{1 + h_{\max}}{2})^1 = \frac{1 + \sqrt{2}/2}{4}$. -/
theorem counterexample_allEqual_stabTest_bound :
    let ψ : Qubits 1 := unitaryEquiv (placedPhaseT 0)
      (unitaryEquiv (placedHadamard 0).1 (ket (0 : Fin 1 → Bool)))
    ∃ hψ : ‖ψ‖ = 1,
      IsTDopedState 1 ψ ∧
      (∀ p : PauliLabel 1, p ∉ stabilizerGroup ψ hψ → |pauliExpect ψ p| ≤ Real.sqrt 2 / 2) ∧
      (1 - ((2 : ℝ) ^ 1)⁻¹) * ((1 + Real.sqrt 2 / 2) / 2) ^ 1 <
        ∑ p ∈ Finset.univ \ stabilizerFinset ψ hψ,
          (charDist ψ hψ p).toReal *
            ((Cslib.Probability.PMF.pi (fun _ : Fin 1 ↦ pauliMeasurePMF ψ hψ p)).toOuterMeasure
              { s | allEqualShots s }).toReal := by
  classical
  obtain ⟨hψ, hT, hfin0, _, _⟩ := counterexample_eq265_prefactor
  let ψ : Qubits 1 := unitaryEquiv (placedPhaseT 0)
    (unitaryEquiv (placedHadamard 0).1 (ket (0 : Fin 1 → Bool)))
  have hbot : stabilizerGroup ψ hψ = ⊥ :=
    Submodule.finrank_eq_zero.mp hfin0
  have hhmax : ∀ p : PauliLabel 1, p ∉ stabilizerGroup ψ hψ →
      |pauliExpect ψ p| ≤ Real.sqrt 2 / 2 := by
    intro q hq_mem
    have hq : q ≠ 0 := fun h0 ↦ hq_mem (h0 ▸ (stabilizerGroup ψ hψ).zero_mem)
    let ketPlus : Qubits 1 := unitaryEquiv (placedHadamard 0).1 (ket (0 : Fin 1 → Bool))
    have hketPlus : ‖ketPlus‖ = 1 := by simp [ketPlus]
    have hketPlus_z : ∀ r : PauliLabel 1, r.2 0 = 1 → pauliExpect ketPlus r = 0 := by
      intro r hr2
      obtain ⟨s, _, hconj⟩ := hadamard_conj_pauliMat 0 r
      let r' : PauliLabel 1 := (Function.update r.1 0 (r.2 0), Function.update r.2 0 (r.1 0))
      have htr : (pauliExpect ketPlus r : ℂ) = (s : ℂ) * (pauliExpect (ket (0 : Fin 1 →
        Bool)) r' : ℂ) := by
        rw [← trace_pauliMat_mul_pureState, ← trace_pauliMat_mul_pureState,
          show ketPlus = unitaryEquiv (hadamardUnitary 0) (ket (0 : Fin 1 → Bool)) by
            simp [ketPlus, placedHadamard_val],
          pureState_unitaryEquiv]
        calc (pauliMat r * ((hadamardUnitary 0).val * pureState (ket 0) *
                (hadamardUnitary 0).valᴴ)).trace
            = (((hadamardUnitary 0).valᴴ * pauliMat r * (hadamardUnitary 0).val) *
                pureState (ket 0)).trace := by
                rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
                  Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = (((s : ℂ) • pauliMat r') * pureState (ket 0)).trace := by rw [hconj]
          _ = (s : ℂ) * (pauliMat r' * pureState (ket 0)).trace := by
                rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      have hket0 : (pauliExpect (ket (0 : Fin 1 → Bool)) r' : ℂ) = 0 := by
        rw [← trace_pauliMat_mul_pureState, Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply, pureState_apply, ket_apply]
        rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
        · simp only [↓reduceIte, pauliMat_apply]
          have hne : (0 : Fin 1 → Bool) ≠ vecToBool r'.1 := fun h ↦ by
            have h0 := congrFun h 0
            simp [vecToBool_apply, r', hr2, zmodToBool_one] at h0
          simp [hne]
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hket0, mul_zero] at htr
      exact_mod_cast htr
    have htrT : ∀ M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ,
        (M * pureState ψ).trace =
          (((placedPhaseT 0).valᴴ * M * (placedPhaseT 0).val) * pureState ketPlus).trace := by
      intro M
      rw [show ψ = unitaryEquiv (placedPhaseT 0) ketPlus from rfl, pureState_unitaryEquiv]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
        Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    have hsqrt : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
      have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hpos.ne']
      linarith
    rcases zmod2_eq_zero_or_one (q.1 0) with hx0 | hx1
    · have hz1 : q.2 0 = 1 := by
        rcases zmod2_eq_zero_or_one (q.2 0) with hz0 | hz1
        · exfalso; apply hq
          apply Prod.ext <;> ext i <;> rw [Fin.eq_zero i] <;> assumption
        · exact hz1
      have ht := htrT (pauliMat q)
      rw [(placedPhaseT_conj_pauliMat 0 q).1 hx0, trace_pauliMat_mul_pureState,
        trace_pauliMat_mul_pureState] at ht
      have hEq : pauliExpect ψ q = pauliExpect ketPlus q := by exact_mod_cast ht
      rw [hEq, hketPlus_z q hz1, abs_zero]
      positivity
    · let q' : PauliLabel 1 := (q.1, q.2 + Pi.single 0 1)
      have ht := htrT (pauliMat q)
      rw [(placedPhaseT_conj_pauliMat 0 q).2 hx1, Matrix.smul_mul, Matrix.add_mul,
        Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, trace_pauliMat_mul_pureState,
        trace_pauliMat_mul_pureState, trace_pauliMat_mul_pureState] at ht
      have hreal : pauliExpect ψ q = (Real.sqrt 2)⁻¹ *
          (pauliExpect ketPlus q +
            (if q.2 0 = 0 then (-1 : ℝ) else 1) * pauliExpect ketPlus q') := by exact_mod_cast ht
      rw [hreal, abs_mul, abs_of_pos (by positivity), hsqrt]
      rcases zmod2_eq_zero_or_one (q.2 0) with hz0 | hz1
      · have hq'z : q'.2 0 = 1 := by simp [q', hz0]
        rw [hketPlus_z q' hq'z, mul_zero, add_zero]
        have hle := abs_pauliExpect_le_one hketPlus q
        nlinarith [Real.sqrt_nonneg 2]
      · rw [hketPlus_z q hz1, zero_add]
        have h10 : ¬((1 : ZMod 2) = 0) := by decide
        simp only [hz1, h10, ↓reduceIte, one_mul]
        have hle := abs_pauliExpect_le_one hketPlus q'
        nlinarith [Real.sqrt_nonneg 2]
  refine ⟨hψ, hT, hhmax, ?_⟩
  have hsum_all : ∑ p ∈ Finset.univ \ stabilizerFinset ψ hψ,
      (charDist ψ hψ p).toReal *
        ((Cslib.Probability.PMF.pi (fun _ : Fin 1 ↦ pauliMeasurePMF ψ hψ p)).toOuterMeasure
          { s | allEqualShots s }).toReal = (1 : ℝ) / 2 := by
    have hone : ∀ p : PauliLabel 1,
        ((Cslib.Probability.PMF.pi (fun _ : Fin 1 ↦ pauliMeasurePMF ψ hψ p)).toOuterMeasure
          { s | allEqualShots s }).toReal = 1 := fun p ↦ by
      rw [(prob_allEqualShots_bounds le_rfl hψ p).1]; ring
    simp_rw [hone, mul_one]
    have hsum1 : ∑ p : PauliLabel 1, (charDist ψ hψ p).toReal = 1 := by
      have hts := PMF.tsum_coe (charDist ψ hψ)
      rw [tsum_fintype] at hts
      have htr := congrArg ENNReal.toReal hts
      rwa [ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at htr
    have hstab : ∑ p ∈ stabilizerFinset ψ hψ, (charDist ψ hψ p).toReal = 1 / 2 := by
      rw [prob_charDist_mem_stabilizer, natCard_submodule_pauliLabel, hfin0]
      norm_num
    have hsplit : ∑ p ∈ stabilizerFinset ψ hψ, (charDist ψ hψ p).toReal +
        ∑ p ∈ Finset.univ \ stabilizerFinset ψ hψ,
          (charDist ψ hψ p).toReal = 1 := by
      rw [← hsum1, add_comm, Finset.sum_sdiff (Finset.subset_univ _)]
    linarith
  rw [hsum_all]
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    have : Real.sqrt 2 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  norm_num
  linarith

/-- Exponential false-positive bound for `allEqualShots` on any non-stabilizer Pauli of a
$t$-doped stabilizer state:
$\Pr(\text{all } M \text{ shots equal}) \le 2 \exp(-M / (4 \cdot 2^{2t}))$. -/
theorem prob_allEqualShots_exp_bound {n t M : ℕ} (hM : 1 ≤ M) {ψ : Qubits n}
    (hψ_t : IsTDopedState t ψ) {p : PauliLabel n}
    (hp : p ∉ stabilizerGroup ψ (norm_of_isTDopedState hψ_t)) :
    ((Cslib.Probability.PMF.pi
      (fun _ : Fin M ↦ pauliMeasurePMF ψ (norm_of_isTDopedState hψ_t) p)).toOuterMeasure
      { s | allEqualShots s }).toReal ≤
      2 * Real.exp (-(M : ℝ) / (4 * (2 : ℝ) ^ (2 * t))) := by
  have hψ := norm_of_isTDopedState hψ_t
  have hgap := one_sub_abs_pauliExpect_ge_sharp hψ_t hp
  have hsqrt_le : Real.sqrt 2 ^ (3 * t) ≤ (2 : ℝ) ^ (2 * t) := by
    have h1 : Real.sqrt 2 ^ 3 ≤ (2 : ℝ) ^ 2 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs_le : Real.sqrt 2 ≤ 2 := by nlinarith [hs2, Real.sqrt_nonneg 2]
      calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
        _ = 2 * Real.sqrt 2 := by rw [hs2]
        _ ≤ 2 * 2 := by linarith
        _ = 2 ^ 2 := by norm_num
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h1 t
  have hbase : (1 + |pauliExpect ψ p|) / 2 ≤ 1 - (4 * (2 : ℝ) ^ (2 * t))⁻¹ := by
    have hinv : (2 * (2 : ℝ) ^ (2 * t))⁻¹ ≤ (2 * Real.sqrt 2 ^ (3 * t))⁻¹ :=
      inv_le_inv₀ (by positivity) (by positivity) |>.mpr (by linarith)
    have hgap2 : (2 * (2 : ℝ) ^ (2 * t))⁻¹ ≤ 1 - |pauliExpect ψ p| := hinv.trans hgap
    have h4 : (4 * (2 : ℝ) ^ (2 * t))⁻¹ = (2 * (2 : ℝ) ^ (2 * t))⁻¹ / 2 := by
      have : (2 : ℝ) ^ (2 * t) ≠ 0 := by positivity
      field_simp [this]; ring
    rw [h4]
    linarith
  have hexp1 : (1 + |pauliExpect ψ p|) / 2 ≤ Real.exp (-(4 * (2 : ℝ) ^ (2 * t))⁻¹) :=
    hbase.trans (by linarith [Real.add_one_le_exp (-(4 * (2 : ℝ) ^ (2 * t))⁻¹)])
  have hpow : ((1 + |pauliExpect ψ p|) / 2) ^ M ≤
    Real.exp (-(M : ℝ) / (4 * (2 : ℝ) ^ (2 * t))) := by
    calc ((1 + |pauliExpect ψ p|) / 2) ^ M
        ≤ (Real.exp (-(4 * (2 : ℝ) ^ (2 * t))⁻¹)) ^ M :=
          pow_le_pow_left₀ (by positivity) hexp1 M
      _ = Real.exp ((M : ℝ) * (-(4 * (2 : ℝ) ^ (2 * t))⁻¹)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-(M : ℝ) / (4 * (2 : ℝ) ^ (2 * t))) := by congr 1; ring
  exact (prob_allEqualShots_bounds hM hψ p).2.2.trans (by gcongr)

/-! ### Montanaro's Subspace-Spanning Union Bound (Section 3, L285; Appendix A.2, L403–407) -/

/-- A subset of a finite $\mathbb{F}_2$-vector space fails to span the whole space iff it lies in
the kernel of some nonzero linear functional. -/
theorem span_ne_top_iff_exists_dual {n : ℕ} (G : Submodule (ZMod 2) (PauliLabel n))
    (S : Set G) :
    Submodule.span (ZMod 2) S ≠ ⊤ ↔
      ∃ φ : Module.Dual (ZMod 2) G, φ ≠ 0 ∧ ∀ x ∈ S, φ x = 0 := by
  constructor
  · intro hne
    let U := Submodule.span (ZMod 2) S
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl U
    have hWne : W ≠ ⊥ := by
      intro hbot
      apply hne
      have htop : U ⊔ ⊥ = ⊤ := hbot ▸ hW.sup_eq_top
      simpa [U] using htop
    obtain ⟨w, hwW, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
    let L := Submodule.span (ZMod 2) ({⟨w, hwW⟩} : Set W)
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl L
    let projL : W →ₗ[ZMod 2] L := Submodule.projectionOnto L W' hW'
    let evalL : L →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x ↦ if x.1 = 0 then 0 else 1
        map_add' := fun x y ↦ by
          have hx : x.1 = 0 ∨ x.1 = ⟨w, hwW⟩ := by
            rcases Submodule.mem_span_singleton.mp x.2 with ⟨c, hc⟩
            rcases zmod2_eq_zero_or_one c with rfl | rfl
            · left; simpa using hc.symm
            · right; simpa using hc.symm
          have hy : y.1 = 0 ∨ y.1 = ⟨w, hwW⟩ := by
            rcases Submodule.mem_span_singleton.mp y.2 with ⟨c, hc⟩
            rcases zmod2_eq_zero_or_one c with rfl | rfl
            · left; simpa using hc.symm
            · right; simpa using hc.symm
          have hw0 : (⟨w, hwW⟩ : W) ≠ 0 := fun h ↦ hwne (congrArg Subtype.val h)
          have hww : (⟨w, hwW⟩ : W) + ⟨w, hwW⟩ = 0 :=
            Subtype.ext (Subtype.ext (pauliLabel_add_self w.1))
          rcases hx with hx | hx <;> rcases hy with hy | hy
          · simp [hx, hy]
          · simp [hx, hy, hw0]
          · simp [hx, hy, hw0]
          · rw [Submodule.coe_add, hx, hy, hww]; simp only [hw0, ↓reduceIte]; decide
        map_smul' := fun c x ↦ by
          rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp }
    let φ : Module.Dual (ZMod 2) G :=
      (evalL.comp projL).comp (Submodule.projectionOnto W U hW.symm)
    refine ⟨φ, ?_, ?_⟩
    · intro h0
      have hval := LinearMap.congr_fun h0 w
      simp only [φ, LinearMap.comp_apply, LinearMap.zero_apply] at hval
      have h1 : Submodule.projectionOnto W U hW.symm w = ⟨w, hwW⟩ :=
        Submodule.projectionOnto_apply_left hW.symm ⟨w, hwW⟩
      have hwL : (⟨w, hwW⟩ : W) ∈ L := Submodule.subset_span (Set.mem_singleton _)
      have h2 : projL ⟨w, hwW⟩ = ⟨⟨w, hwW⟩, hwL⟩ :=
        Submodule.projectionOnto_apply_left hW' ⟨⟨w, hwW⟩, hwL⟩
      rw [h1, h2] at hval
      have hw0 : (⟨w, hwW⟩ : W) ≠ 0 := fun h ↦ hwne (congrArg Subtype.val h)
      simp [evalL, hw0] at hval
    · intro x hx
      simp only [φ, LinearMap.comp_apply]
      have hxU : x ∈ U := Submodule.subset_span hx
      have h0 : Submodule.projectionOnto W U hW.symm x = 0 :=
        Submodule.projectionOnto_apply_right hW.symm ⟨x, hxU⟩
      rw [h0, map_zero, map_zero]
  · rintro ⟨φ, hφ, hS⟩ htop
    apply hφ
    ext x
    simp only [LinearMap.zero_apply]
    have hx : x ∈ Submodule.span (ZMod 2) S := htop.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun y hy ↦ hS y hy) (map_zero φ)
      (fun y z _ _ hy hz ↦ by rw [map_add, hy, hz, add_zero])
      (fun c y _ hy ↦ by rw [map_smul, hy, smul_zero]) hx

/-- Kernel of a nonzero linear functional on $G \le \mathbb{P}_n$ has cardinality $|G| / 2$. -/
theorem card_ker_dual_eq_half {n : ℕ} (G : Submodule (ZMod 2) (PauliLabel n))
    {φ : Module.Dual (ZMod 2) G} (hφ : φ ≠ 0) :
    2 * Nat.card (LinearMap.ker φ) = Nat.card G := by
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    intro c _
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · exact Submodule.zero_mem _
    · have hex : ∃ x : G, φ x ≠ 0 := by
        by_contra hall; push Not at hall; exact hφ (LinearMap.ext hall)
      obtain ⟨x, hx⟩ := hex
      have hx1 : φ x = 1 := (zmod2_eq_zero_or_one (φ x)).resolve_left hx
      exact ⟨x, hx1⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [hsurj, finrank_top, Module.finrank_self] at hrk
  have hcardG : Nat.card G = 2 ^ Module.finrank (ZMod 2) G := natCard_submodule_pauliLabel G
  have hcardK : Nat.card (LinearMap.ker φ) = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker φ) := by
    classical
    rw [Nat.card_eq_fintype_card]
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker φ)
  rw [hcardG, hcardK, ← hrk, pow_add, pow_one]

/-- **Montanaro's Subspace-Spanning Union Bound** (Section 3, L285; Appendix A.2, L403):
$K$ independent uniform draws from an $m$-dimensional $\mathbb{F}_2$-subspace $G \le \mathbb{P}_n$
fail to span $G$ with probability at most $(2^m - 1) 2^{-K} < 2^{m - K}$. -/
theorem prob_uniform_not_span_le {n K : ℕ} (G : Submodule (ZMod 2) (PauliLabel n)) [Fintype G] :
    let m := Module.finrank (ZMod 2) G
    ((Cslib.Probability.PMF.pi (fun _ : Fin K ↦ uniformOfFintype G)).toOuterMeasure
      { v : Fin K → G | Submodule.span (ZMod 2) (Set.range v) ≠ ⊤ }).toReal ≤
      ((2 : ℝ) ^ m - 1) * ((2 : ℝ)⁻¹) ^ K := by
  classical
  have : Finite (Module.Dual (ZMod 2) G) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let : Fintype (Module.Dual (ZMod 2) G) := Fintype.ofFinite _
  intro m
  let μ := Cslib.Probability.PMF.pi (fun _ : Fin K ↦ uniformOfFintype G)
  have hsub : { v : Fin K → G | Submodule.span (ZMod 2) (Set.range v) ≠ ⊤ } ⊆
      ⋃ φ ∈ (Finset.univ.filter fun φ : Module.Dual (ZMod 2) G ↦ φ ≠ 0),
        { v : Fin K → G | ∀ j : Fin K, φ (v j) = 0 } := by
    intro v hv
    rw [Set.mem_ofPred_eq, span_ne_top_iff_exists_dual] at hv
    obtain ⟨φ, hφ, h0⟩ := hv
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨φ, hφ, fun j ↦ h0 (v j) ⟨j, rfl⟩⟩
  have hsingle : ∀ φ : Module.Dual (ZMod 2) G, φ ≠ 0 →
      (μ.toOuterMeasure { v : Fin K → G | ∀ j : Fin K, φ (v j) = 0 }).toReal =
        ((2 : ℝ)⁻¹) ^ K := by
    intro φ hφ
    have hprod : (μ.toOuterMeasure { v : Fin K → G | ∀ j, φ (v j) = 0 }).toReal =
        ∏ _j : Fin K, ((uniformOfFintype G).toOuterMeasure { g : G | φ g = 0 }).toReal := by
      have hset : { v : Fin K → G | ∀ j, φ (v j) = 0 } =
          Set.univ.pi (fun _ : Fin K ↦ { g : G | φ g = 0 }) := by
        ext v; simp
      rw [hset]
      have hpi : μ.toOuterMeasure (Set.univ.pi (fun _ : Fin K ↦ { g : G | φ g = 0 })) =
          ∏ _j : Fin K, (uniformOfFintype G).toOuterMeasure { g : G | φ g = 0 } := by
        simp only [μ, PMF.toOuterMeasure_apply, tsum_fintype]
        rw [Fintype.prod_sum (f := fun (_ : Fin K) (g : G) ↦
          Set.indicator { g : G | φ g = 0 } (uniformOfFintype G) g)]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hv : v ∈ Set.univ.pi fun _ : Fin K ↦ { g : G | φ g = 0 }
        · rw [Set.indicator_of_mem hv]
          symm
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [Set.indicator_of_mem (hv j (Set.mem_univ j))]
        · rw [Set.indicator_of_notMem hv]
          simp only [Set.mem_univ_pi, Set.mem_ofPred_eq, not_forall] at hv
          obtain ⟨j₀, hj₀⟩ := hv
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          rw [Set.indicator_of_notMem hj₀]
      rw [hpi, ENNReal.toReal_prod]
    have h1 : ((uniformOfFintype G).toOuterMeasure { g : G | φ g = 0 }).toReal = (2 : ℝ)⁻¹ := by
      simp only [PMF.toOuterMeasure_apply, tsum_fintype]
      rw [ENNReal.toReal_sum (fun _ _ ↦ by
        unfold Set.indicator; split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top)]
      have hrew : ∑ g : G,
          (Set.indicator { g : G | φ g = 0 } (uniformOfFintype G) g).toReal =
          ∑ g ∈ Finset.univ.filter (fun g : G ↦ φ g = 0), ((Fintype.card G : ℝ))⁻¹ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        by_cases hg : φ g = 0
        · simp [Set.indicator, hg, uniformOfFintype_apply]
        · simp [Set.indicator, hg]
      rw [hrew, Finset.sum_const, nsmul_eq_mul]
      have hcardK : (Finset.univ.filter (fun g : G ↦ φ g = 0)).card =
        Nat.card (LinearMap.ker φ) := by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
            invFun := fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      have hcardG : (Fintype.card G : ℝ) = (Nat.card G : ℝ) := by rw [Nat.card_eq_fintype_card]
      rw [hcardK, hcardG]
      have h2 := card_ker_dual_eq_half G hφ
      have hpos : (0 : ℝ) < Nat.card G := by rw [natCard_submodule_pauliLabel]; positivity
      have h2R : (2 : ℝ) * (Nat.card (LinearMap.ker φ) : ℝ) = (Nat.card G : ℝ) := by
        exact_mod_cast h2
      field_simp [hpos.ne']
      linarith
    rw [hprod, Finset.prod_congr rfl (fun _ _ ↦ h1), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hmono : (μ.toOuterMeasure { v | Submodule.span (ZMod 2) (Set.range v) ≠ ⊤ }).toReal ≤
      ∑ φ ∈ Finset.univ.filter (fun φ : Module.Dual (ZMod 2) G ↦ φ ≠ 0),
        (μ.toOuterMeasure { v | ∀ j, φ (v j) = 0 }).toReal := by
    have hle := μ.toOuterMeasure.mono hsub
    have hbi : μ.toOuterMeasure
        (⋃ φ ∈ Finset.univ.filter (fun φ : Module.Dual (ZMod 2) G ↦ φ ≠ 0),
          { v | ∀ j, φ (v j) = 0 }) ≤
        ∑ φ ∈ Finset.univ.filter (fun φ : Module.Dual (ZMod 2) G ↦ φ ≠ 0),
          μ.toOuterMeasure { v | ∀ j, φ (v j) = 0 } :=
      MeasureTheory.measure_biUnion_finset_le _ _
    calc (μ.toOuterMeasure { v | Submodule.span (ZMod 2) (Set.range v) ≠ ⊤ }).toReal
        ≤ (∑ φ ∈ Finset.univ.filter (fun φ : Module.Dual (ZMod 2) G ↦ φ ≠ 0),
            μ.toOuterMeasure { v | ∀ j, φ (v j) = 0 }).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ toOuterMeasure_ne_top _ _)
            (hle.trans hbi)
      _ = ∑ φ ∈ Finset.univ.filter (fun φ : Module.Dual (ZMod 2) G ↦ φ ≠ 0),
            (μ.toOuterMeasure { v | ∀ j, φ (v j) = 0 }).toReal :=
          ENNReal.toReal_sum fun _ _ ↦ toOuterMeasure_ne_top _ _
  have hcard_dual : (Finset.univ.filter (fun φ : Module.Dual (ZMod 2) G ↦ φ ≠ 0)).card =
      2 ^ m - 1 := by
    have htot : Fintype.card (Module.Dual (ZMod 2) G) = 2 ^ m := by
      have := Module.card_eq_pow_finrank (K := ZMod 2) (V := Module.Dual (ZMod 2) G)
      simpa [ZMod.card, Subspace.dual_finrank_eq] using this
    have hfilt : Finset.univ.filter (fun φ : Module.Dual (ZMod 2) G ↦ φ ≠ 0) =
        Finset.univ.erase (0 : Module.Dual (ZMod 2) G) := by
      ext φ; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, htot]
  calc (μ.toOuterMeasure { v | Submodule.span (ZMod 2) (Set.range v) ≠ ⊤ }).toReal
      ≤ ∑ φ ∈ Finset.univ.filter (fun φ : Module.Dual (ZMod 2) G ↦ φ ≠ 0),
          ((2 : ℝ)⁻¹) ^ K := by
        refine hmono.trans (le_of_eq (Finset.sum_congr rfl fun φ hφ ↦ ?_))
        exact hsingle φ (Finset.mem_filter.mp hφ).2
    _ = ((2 ^ m - 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ K := by
        rw [Finset.sum_const, hcard_dual, nsmul_eq_mul]
    _ = ((2 : ℝ) ^ m - 1) * ((2 : ℝ)⁻¹) ^ K := by
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-- **Appendix A.2 (L405–407, Montanaro stabilizer learning from $K + 1$ copies of
$\widetilde{\Xi}_\sigma$)**:
for any stabilizer state $|\sigma\rangle$, drawing $K + 1$ independent samples
$P_0, P_1, \dots, P_K \sim \widetilde{\Xi}_\sigma$ produces $K$ pairwise sums
$P_0 + P_1, \dots, P_0 + P_K \in G_\sigma$ that span $G_\sigma$ with failure probability at most
$(2^n - 1) 2^{-K}$ (so $< 2^{-n}$ for $K = 2n$). -/
theorem prob_stabilizer_tildeCharDist_not_span_le {n K : ℕ} {σ : Qubits n}
    (hσ : IsStabilizerState σ) :
    let hnorm := norm_of_isStabilizerState hσ
    ((Cslib.Probability.PMF.pi (fun _ : Fin (K + 1) ↦ tildeCharDist σ hnorm)).toOuterMeasure
      { P : Fin (K + 1) → PauliLabel n |
        Submodule.span (ZMod 2)
          (Set.range fun j : Fin K ↦ P 0 + P j.succ) ≠ stabilizerGroup σ hnorm }).toReal ≤
      ((2 : ℝ) ^ n - 1) * ((2 : ℝ)⁻¹) ^ K := by
  classical
  intro hnorm
  obtain ⟨pZ, θ, _, hθ, hconj_vec, _⟩ := exists_conj_pauli_of_isStabilizerState hσ
  -- Show `tildeCharDist σ hnorm` is the uniform distribution on `pZ + G_σ`.
  have htilde_eq : tildeCharDist σ hnorm =
      (uniformOfFintype (stabilizerGroup σ hnorm)).map (fun g ↦ pZ + g.1) := by
    ext p
    have hcardG : Fintype.card (stabilizerGroup σ hnorm) = 2 ^ n := by
      rw [← Nat.card_eq_fintype_card]
      exact (isStabilizerState_iff_card_stabilizerGroup hnorm).mp hσ
    rw [PMF.map_apply, tsum_fintype, tildeCharDist_apply]
    have hnorm_inner : ‖inner ℂ σ
        (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ (conjState σ))‖ =
        |pauliExpect σ (p + pZ)| := by
      rw [hconj_vec, map_smul, inner_smul_right, norm_mul, hθ, one_mul]
      have hU : unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩
          (unitaryEquiv ⟨pauliMat pZ, pauliMat_mem_unitaryGroup pZ⟩ σ) =
          pauliMulPhase p pZ •
            unitaryEquiv ⟨pauliMat (p + pZ), pauliMat_mem_unitaryGroup (p + pZ)⟩ σ := by
        apply WithLp.ofLp_injective 2
        simp only [unitaryEquiv_apply, WithLp.ofLp_smul, mulVec_mulVec, pauliMat_mul, smul_mulVec]
      rw [hU, inner_smul_right, norm_mul, norm_pauliMulPhase, one_mul,
        ← trace_pauliMat_mul_pureState_eq_inner, trace_pauliMat_mul_pureState, Complex.norm_real,
        Real.norm_eq_abs]
    rw [hnorm_inner]
    by_cases hp : p + pZ ∈ stabilizerGroup σ hnorm
    · have hmem : pZ + p ∈ stabilizerGroup σ hnorm := by rwa [add_comm]
      rw [Finset.sum_eq_single (⟨pZ + p, hmem⟩ : stabilizerGroup σ hnorm)]
      · have heq : p = pZ + (pZ + p) := by rw [← add_assoc, pauliLabel_add_self, zero_add]
        dsimp only
        split_ifs
        rw [uniformOfFintype_apply, hcardG, (mem_stabilizerGroup_iff hnorm).mp hp,
          one_pow, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
        norm_cast
      · intro g _ hg
        have hne : p ≠ pZ + g.1 := fun h ↦ hg (Subtype.ext (by
          dsimp only; rw [h, ← add_assoc, pauliLabel_add_self, zero_add]))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h0 : pauliExpect σ (p + pZ) = 0 := by
        rcases pauliExpect_mem_neg_one_zero_one_of_isStabilizerState hσ (p + pZ) with h | h | h
        · exact absurd (by rw [mem_stabilizerGroup_iff, h]; norm_num) hp
        · exact h
        · exact absurd (by rw [mem_stabilizerGroup_iff, h]; norm_num) hp
      rw [h0, abs_zero, zero_pow (by norm_num), zero_div, ENNReal.ofReal_zero]
      symm
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      have hne : p ≠ pZ + g.1 := fun h ↦ hp (by
        rw [h, add_comm pZ g.1, add_assoc, pauliLabel_add_self, add_zero]; exact g.2)
      simp [hne]
  -- Reduce `(P 0, P 1, ..., P K)` via the shift `(g₀, g₁, ..., g_K) ↦ (g₀ + g₁, ..., g₀ + g_K)`.
  have hfin : Module.finrank (ZMod 2) (stabilizerGroup σ hnorm) = n := by
    have hc := (isStabilizerState_iff_card_stabilizerGroup hnorm).mp hσ
    rw [natCard_submodule_pauliLabel] at hc
    exact Nat.pow_right_injective (by norm_num) hc
  let G := stabilizerGroup σ hnorm
  -- Map `g : Fin (K+1) → G` to `fun i ↦ pZ + (g i).1`, then push `Fin.cons` equivalence.
  have hpush : (Cslib.Probability.PMF.pi (fun _ : Fin (K + 1) ↦ tildeCharDist σ hnorm)) =
      (Cslib.Probability.PMF.pi (fun _ : Fin (K + 1) ↦ uniformOfFintype G)).map
        (fun g i ↦ pZ + (g i).1) := by
    rw [htilde_eq]
    ext P
    rw [PMF.map_apply, tsum_fintype, pi_apply]
    have hprod_map : ∀ i : Fin (K + 1),
        ((uniformOfFintype G).map fun g ↦ pZ + g.1) (P i) =
          ∑ g : G, if P i = pZ + g.1 then uniformOfFintype G g else 0 := fun i ↦ by
      rw [PMF.map_apply, tsum_fintype]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
    change ∏ i : Fin (K + 1), ((uniformOfFintype G).map fun g ↦ pZ + g.1) (P i) = _
    simp_rw [hprod_map]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [pi_apply]
    by_cases hP : P = fun i ↦ pZ + (g i).1
    · subst hP; simp
    · simp only [hP, ↓reduceIte]
      have hex : ∃ i, P i ≠ pZ + (g i).1 := by
        by_contra hall; push Not at hall; exact hP (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  -- Bijection `(g₀, g₁, ..., g_K) ↦ (g₀, g₀ + g₁, ..., g₀ + g_K)` preserves uniform product on `G`!
  let eShift : (Fin (K + 1) → G) ≃ G × (Fin K → G) :=
    { toFun := fun g ↦ (g 0, fun j ↦ g 0 + g j.succ)
      invFun := fun ⟨g₀, v⟩ ↦ Fin.cons g₀ (fun j ↦ g₀ + v j)
      left_inv := fun g ↦ by
        funext i; refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp only [Fin.cons_succ]
          apply Subtype.ext; change (g 0).1 + ((g 0).1 + (g j.succ).1) = (g j.succ).1
          rw [← add_assoc, pauliLabel_add_self, zero_add]
      right_inv := fun ⟨g₀, v⟩ ↦ by
        refine Prod.ext (by simp) (funext fun j ↦ ?_)
        simp only [Fin.cons_zero, Fin.cons_succ]
        apply Subtype.ext; change g₀.1 + (g₀.1 + (v j).1) = (v j).1
        rw [← add_assoc, pauliLabel_add_self, zero_add] }
  have hbound := prob_uniform_not_span_le (K := K) G
  rw [hfin] at hbound
  refine le_trans ?_ hbound
  apply le_of_eq
  rw [hpush, PMF.toOuterMeasure_map_apply]
  -- Compare preimage event under `eShift` with `Fin K → G` event.
  have hpre : ((fun g : Fin (K + 1) → G ↦ fun i ↦ pZ + (g i).1) ⁻¹'
      { P | Submodule.span (ZMod 2) (Set.range fun j : Fin K ↦ P 0 + P j.succ) ≠ G }) =
      { g : Fin (K + 1) → G |
        Submodule.span (ZMod 2) (Set.range (eShift g).2) ≠ ⊤ } := by
    ext g
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, eShift, Equiv.coe_fn_mk]
    have hsum : ∀ j : Fin K, (pZ + (g 0).1) + (pZ + (g j.succ).1) = (g 0 + g j.succ).1 := fun j ↦ by
      change (pZ + (g 0).1) + (pZ + (g j.succ).1) = (g 0).1 + (g j.succ).1
      calc (pZ + (g 0).1) + (pZ + (g j.succ).1)
          = (pZ + pZ) + ((g 0).1 + (g j.succ).1) := by abel
        _ = (g 0).1 + (g j.succ).1 := by rw [pauliLabel_add_self, zero_add]
    simp_rw [hsum]
    have hmap : Submodule.span (ZMod 2) (Set.range fun j : Fin K ↦ (g 0 + g j.succ).1) =
        (Submodule.span (ZMod 2) (Set.range fun j : Fin K ↦ g 0 + g j.succ)).map
          (Submodule.subtype G) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [hmap]
    constructor <;> intro h heq
    · apply h
      rw [heq, Submodule.map_top, Submodule.range_subtype]
    · apply h
      have htop : (Submodule.span (ZMod 2) (Set.range fun j : Fin K ↦ g 0 + g j.succ)).map
          (Submodule.subtype G) = (⊤ : Submodule (ZMod 2) G).map (Submodule.subtype G) := by
        rw [heq, Submodule.map_top, Submodule.range_subtype]
      exact Submodule.map_injective_of_injective (Submodule.injective_subtype G) htop
  rw [hpre]
  congr 1
  simp only [PMF.toOuterMeasure_apply, tsum_fintype]
  rw [Fintype.sum_equiv eShift _ (fun pair : G × (Fin K → G) ↦
    if Submodule.span (ZMod 2) (Set.range pair.2) ≠ ⊤ then
      ((Fintype.card G : ENNReal))⁻¹ * ((Fintype.card G : ENNReal))⁻¹ ^ K
    else 0)]
  · rw [Fintype.sum_prod_type]
    dsimp only
    have hconst :
        ∑ v : Fin K → G,
          (if Submodule.span (ZMod 2) (Set.range v) ≠ ⊤ then
            ((Fintype.card G : ENNReal))⁻¹ * ((Fintype.card G : ENNReal))⁻¹ ^ K else 0) =
        ((Fintype.card G : ENNReal))⁻¹ *
          ∑ v : Fin K → G,
            Set.indicator { v | Submodule.span (ZMod 2) (Set.range v) ≠ ⊤ }
              (Cslib.Probability.PMF.pi fun _ : Fin K ↦ uniformOfFintype G) v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : Submodule.span (ZMod 2) (Set.range v) ≠ ⊤
      · simp [Set.indicator, hv, pi_apply, uniformOfFintype_apply]
      · simp [Set.indicator, hv]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    have hGne0 : (Fintype.card G : ENNReal) ≠ 0 := by
      have : 0 < Fintype.card G := by
        rw [← Nat.card_eq_fintype_card, natCard_submodule_pauliLabel]; positivity
      exact Nat.cast_ne_zero.mpr this.ne'
    rw [ENNReal.mul_inv_cancel hGne0 (ENNReal.natCast_ne_top _), one_mul]
  · intro g
    by_cases hg : Submodule.span (ZMod 2) (Set.range (eShift g).2) ≠ ⊤
    · simp [Set.indicator, hg, pi_apply, uniformOfFintype_apply, pow_succ']
    · simp [Set.indicator, hg]

/-! ### Unified Stage-1 Stabilizer-Group Learning Subroutine -/

/-- Probability that `N` i.i.d. draws from a distribution `μ` on `PauliLabel n` — which lands in
$G_\psi$ with probability at least $q_{\min}$ and is conditionally uniform on $G_\psi$ —
either yield fewer than `2 * n` hits in $G_\psi$ or fail to span $G_\psi$. -/
theorem prob_stage1_samples_fail_le {n N : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    (μ : PMF (PauliLabel n)) {qmin : ℝ}
    (hqmin_le : qmin ≤ ∑ g ∈ stabilizerFinset ψ hψ, (μ g).toReal)
    (hunif : ∀ g ∈ stabilizerGroup ψ hψ, μ g = μ 0)
    (hN : 8 * (n : ℝ) ≤ (N : ℝ) * qmin) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ μ)).toOuterMeasure
      { ω : Fin N → PauliLabel n |
        Submodule.span (ZMod 2)
          { p : PauliLabel n | ∃ j : Fin N, ω j = p ∧ p ∈ stabilizerGroup ψ hψ } ≠
          stabilizerGroup ψ hψ }).toReal ≤
      2 * ((2 : ℝ)⁻¹) ^ n := by
  classical
  let G := stabilizerGroup ψ hψ
  have : Finite (Module.Dual (ZMod 2) G) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let : Fintype (Module.Dual (ZMod 2) G) := Fintype.ofFinite _
  let piμ := Cslib.Probability.PMF.pi (fun _ : Fin N ↦ μ)
  let hitCount : (Fin N → PauliLabel n) → ℝ := fun ω ↦
    ∑ j : Fin N, if ω j ∈ G then (1 : ℝ) else 0
  let E_few : Set (Fin N → PauliLabel n) := { ω | hitCount ω ≤ 2 * (n : ℝ) }
  let E_nospan : Set (Fin N → PauliLabel n) :=
    { ω | 2 * (n : ℝ) < hitCount ω ∧
      Submodule.span (ZMod 2) { p | ∃ j, ω j = p ∧ p ∈ G } ≠ G }
  have hsub_tot : { ω : Fin N → PauliLabel n |
      Submodule.span (ZMod 2) { p | ∃ j, ω j = p ∧ p ∈ G } ≠ G } ⊆ E_few ∪ E_nospan := by
    intro ω hω
    by_cases hf : hitCount ω ≤ 2 * (n : ℝ)
    · exact Or.inl hf
    · exact Or.inr ⟨lt_of_not_ge hf, hω⟩
  -- Part 1: Chernoff lower tail for `hitCount ω ≤ 2n` (mean ≥ 8n, δ = 3/4).
  have hfew : (piμ.toOuterMeasure E_few).toReal ≤ ((2 : ℝ)⁻¹) ^ n := by
    have hmean : 8 * (n : ℝ) ≤
        ∑ _j : Fin N, ∑ p : PauliLabel n, (μ p).toReal * (if p ∈ G then (1 : ℝ) else 0) := by
      have hinner : ∑ p : PauliLabel n, (μ p).toReal * (if p ∈ G then (1 : ℝ) else 0) =
          ∑ p ∈ stabilizerFinset ψ hψ, (μ p).toReal := by
        simp only [mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        congr 1
        ext p; simp [mem_stabilizerFinset_iff hψ, G]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hinner]
      exact hN.trans (mul_le_mul_of_nonneg_left hqmin_le (Nat.cast_nonneg N))
    have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul (fun _ : Fin N ↦ μ)
      (fun _ p ↦ if p ∈ G then (1 : ℝ) else 0)
      (fun _ p _ ↦ by split_ifs <;> simp) hmean (δ := 3 / 4) (by norm_num)
    have h2n : (1 - (3 / 4 : ℝ)) * (8 * (n : ℝ)) = 2 * (n : ℝ) := by ring
    rw [h2n] at hch
    refine hch.trans ?_
    have hexp_le : Real.exp (-((3 / 4 : ℝ) ^ 2 * (8 * (n : ℝ)) / 2)) ≤ Real.exp (-(n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have he2 : Real.exp (-(n : ℝ)) ≤ ((2 : ℝ)⁻¹) ^ n := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have hinv : Real.exp (-1) ≤ (2 : ℝ)⁻¹ := by
        rw [Real.exp_neg]; exact inv_le_inv₀ (Real.exp_pos 1) (by norm_num) |>.mpr h2e
      calc Real.exp (-(n : ℝ)) = Real.exp ((n : ℝ) * (-1)) := by congr 1; ring
        _ = (Real.exp (-1)) ^ n := Real.exp_nat_mul (-1) n
        _ ≤ ((2 : ℝ)⁻¹) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hinv n
    exact hexp_le.trans he2
  -- Part 2: Exact `S = H(ω)` factorization for `E_nospan`: `Pr(E_nospan) ≤ (2^m - 1) * 2^{-2n} ≤
  -- 2^{-n}`.
  have hnospan : (piμ.toOuterMeasure E_nospan).toReal ≤ ((2 : ℝ)⁻¹) ^ n := by
    have hsub_dual : E_nospan ⊆
        ⋃ φ ∈ (Finset.univ.filter fun φ : Module.Dual (ZMod 2) G ↦ φ ≠ 0),
          { ω : Fin N → PauliLabel n |
            2 * (n : ℝ) < hitCount ω ∧
            ∀ (j : Fin N) (hj : ω j ∈ G), φ ⟨ω j, hj⟩ = 0 } := by
      intro ω hω
      have hspan_sub : Submodule.span (ZMod 2)
          { x : G | ∃ j : Fin N, ω j = x.1 } ≠ ⊤ := by
        intro htop
        apply hω.2
        have hmap : Submodule.span (ZMod 2) { p | ∃ j, ω j = p ∧ p ∈ G } =
            (Submodule.span (ZMod 2) { x : G | ∃ j, ω j = x.1 }).map (Submodule.subtype G) := by
          rw [Submodule.map_span]
          congr 1; ext p; simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.coe_subtype]
          constructor
          · rintro ⟨j, rfl, hp⟩; exact ⟨⟨ω j, hp⟩, ⟨j, rfl⟩, rfl⟩
          · rintro ⟨⟨p', hp'⟩, ⟨j, hj⟩, rfl⟩; exact ⟨j, hj, hp'⟩
        rw [hmap, htop, Submodule.map_top, Submodule.range_subtype]
      obtain ⟨φ, hφ, h0⟩ := (span_ne_top_iff_exists_dual G _).mp hspan_sub
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨φ, hφ, hω.1, fun j hj ↦ h0 ⟨ω j, hj⟩ ⟨j, rfl⟩⟩
    have hsingle : ∀ φ : Module.Dual (ZMod 2) G, φ ≠ 0 →
        (piμ.toOuterMeasure { ω : Fin N → PauliLabel n |
          2 * (n : ℝ) < hitCount ω ∧ ∀ (j : Fin N) (hj : ω j ∈ G), φ ⟨ω j, hj⟩ = 0 }).toReal ≤
          ((2 : ℝ)⁻¹) ^ (2 * n) := by
      intro φ hφ
      let q : ℝ := ∑ g ∈ stabilizerFinset ψ hψ, (μ g).toReal
      have hq_ker : ∑ g ∈ Finset.univ.filter (fun p : PauliLabel n ↦
          ∃ hp : p ∈ G, φ ⟨p, hp⟩ = 0), (μ g).toReal = q / 2 := by
        have hq_eq : q = (Nat.card G : ℝ) * (μ 0).toReal := by
          have hconst : ∀ g ∈ stabilizerFinset ψ hψ, (μ g).toReal = (μ 0).toReal := fun g hg ↦ by
            rw [hunif g ((mem_stabilizerFinset_iff hψ).mp hg)]
          dsimp only [q]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_stabilizerFinset, nsmul_eq_mul]
        have hker_eq : ∑ g ∈ Finset.univ.filter (fun p : PauliLabel n ↦
            ∃ hp : p ∈ G, φ ⟨p, hp⟩ = 0), (μ g).toReal =
            (Nat.card (LinearMap.ker φ) : ℝ) * (μ 0).toReal := by
          have hconst : ∀ g ∈ Finset.univ.filter (fun p : PauliLabel n ↦
              ∃ hp : p ∈ G, φ ⟨p, hp⟩ = 0), (μ g).toReal = (μ 0).toReal := by
            intro g hg
            obtain ⟨hgG, _⟩ := (Finset.mem_filter.mp hg).2
            rw [hunif g hgG]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcard : (Finset.univ.filter (fun p : PauliLabel n ↦
              ∃ hp : p ∈ G, φ ⟨p, hp⟩ = 0)).card = Nat.card (LinearMap.ker φ) := by
            rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
            refine Fintype.card_congr
              { toFun := fun x ↦ ⟨⟨x.1, (Finset.mem_filter.mp x.2).2.choose⟩,
                  (Finset.mem_filter.mp x.2).2.choose_spec⟩
                invFun := fun y ↦ ⟨y.1.1, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, ⟨y.1.2, y.2⟩⟩⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
          rw [hcard]
        rw [hq_eq, hker_eq]
        have h2 := card_ker_dual_eq_half G hφ
        have h2R : (2 : ℝ) * (Nat.card (LinearMap.ker φ) : ℝ) = (Nat.card G : ℝ) := by
          exact_mod_cast h2
        rw [← h2R]; ring
      -- Partition `ω` by its hit index set `S = {j | ω j ∈ G}`.
      let hitSet : (Fin N → PauliLabel n) → Finset (Fin N) := fun ω ↦
        Finset.univ.filter fun j ↦ ω j ∈ G
      have hcard_hit : ∀ ω, (hitSet ω).card = hitCount ω := fun ω ↦ by
        dsimp only [hitSet, hitCount]
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      -- Compute indicator sum as sum over `S` with `2n < S.card`.
      have htoReal : (piμ.toOuterMeasure { ω : Fin N → PauliLabel n |
            2 * (n : ℝ) < hitCount ω ∧ ∀ (j : Fin N) (hj : ω j ∈ G), φ ⟨ω j, hj⟩ = 0 }).toReal =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ 2 * n < S.card),
            ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → PauliLabel n ↦
              hitSet ω = S ∧ ∀ (j : Fin N) (hj : ω j ∈ G), φ ⟨ω j, hj⟩ = 0),
              ∏ j : Fin N, (μ (ω j)).toReal := by
        simp only [PMF.toOuterMeasure_apply, tsum_fintype]
        rw [ENNReal.toReal_sum (fun ω _ ↦ by
          unfold Set.indicator; split_ifs
          · exact PMF.apply_ne_top _ _
          · exact ENNReal.zero_ne_top)]
        have hLHS : ∑ ω : Fin N → PauliLabel n,
            (Set.indicator { ω | 2 * (n : ℝ) < hitCount ω ∧
              ∀ (j : Fin N) (hj : ω j ∈ G), φ ⟨ω j, hj⟩ = 0 } piμ ω).toReal =
            ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → PauliLabel n ↦
              2 * n < (hitSet ω).card ∧ ∀ (j : Fin N) (hj : ω j ∈ G), φ ⟨ω j, hj⟩ = 0),
              ∏ j : Fin N, (μ (ω j)).toReal := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          have hiff : (2 * (n : ℝ) < hitCount ω) ↔ (2 * n < (hitSet ω).card) := by
            rw [← hcard_hit ω]; norm_cast
          by_cases h : 2 * (n : ℝ) < hitCount ω ∧ ∀ (j : Fin N) (hj : ω j ∈ G), φ ⟨ω j, hj⟩ = 0
          · have h' : 2 * n < (hitSet ω).card ∧ ∀ (j : Fin N) (hj : ω j ∈ G), φ ⟨ω j, hj⟩ = 0 :=
              ⟨hiff.mp h.1, h.2⟩
            rw [Set.indicator_of_mem (show ω ∈ _ from h),
              ite_eq_left_iff.mpr (fun hn ↦ absurd h' hn)]
            simp [piμ, pi_apply, ENNReal.toReal_prod]
          · have h' : ¬(2 * n < (hitSet ω).card ∧ ∀ (j : Fin N) (hj : ω j ∈ G), φ ⟨ω j, hj⟩ = 0) :=
              fun hc ↦ h ⟨hiff.mpr hc.1, hc.2⟩
            rw [Set.indicator_of_notMem (show ω ∉ _ from h),
              ite_eq_right_iff.mpr (fun hp ↦ absurd hp h'), ENNReal.toReal_zero]
        rw [hLHS, ← Finset.sum_biUnion]
        · congr 1
          ext ω
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          constructor
          · intro h; exact ⟨hitSet ω, h.1, rfl, h.2⟩
          · rintro ⟨S, hS, rfl, hφ0⟩; exact ⟨hS, hφ0⟩
        · intro S₁ _ S₂ _ hne
          exact Finset.disjoint_left.mpr fun ω h1 h2 ↦
            hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      -- For each fixed `S`, factor both the kernel-hit sum and the total-hit sum!
      have hfactor : ∀ S : Finset (Fin N),
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → PauliLabel n ↦
            hitSet ω = S ∧ ∀ (j : Fin N) (hj : ω j ∈ G), φ ⟨ω j, hj⟩ = 0),
            ∏ j : Fin N, (μ (ω j)).toReal =
          ((2 : ℝ)⁻¹) ^ S.card *
            ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → PauliLabel n ↦ hitSet ω = S),
              ∏ j : Fin N, (μ (ω j)).toReal := by
        intro S
        let fK : Fin N → PauliLabel n → ℝ := fun j p ↦
          if j ∈ S then (if ∃ hp : p ∈ G, φ ⟨p, hp⟩ = 0 then (μ p).toReal else 0)
          else (if p ∉ G then (μ p).toReal else 0)
        let fG : Fin N → PauliLabel n → ℝ := fun j p ↦
          if j ∈ S then (if p ∈ G then (μ p).toReal else 0)
          else (if p ∉ G then (μ p).toReal else 0)
        have hLK : ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → PauliLabel n ↦
            hitSet ω = S ∧ ∀ (j : Fin N) (hj : ω j ∈ G), φ ⟨ω j, hj⟩ = 0),
            ∏ j : Fin N, (μ (ω j)).toReal = ∏ j : Fin N, ∑ p : PauliLabel n, fK j p := by
          rw [Fintype.prod_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          by_cases h : hitSet ω = S ∧ ∀ (j : Fin N) (hj : ω j ∈ G), φ ⟨ω j, hj⟩ = 0
          · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            by_cases hjS : j ∈ S
            · have hjG : ω j ∈ G := by
                have : j ∈ hitSet ω := h.1.symm ▸ hjS
                exact (Finset.mem_filter.mp this).2
              simp [fK, hjS, hjG, h.2 j hjG]
            · have hjG : ω j ∉ G := by
                intro hm
                have : j ∈ hitSet ω := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hm⟩
                exact hjS (h.1 ▸ this)
              simp [fK, hjS, hjG]
          · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
            symm
            by_contra hnz
            apply h
            have hall : ∀ j : Fin N, fK j (ω j) ≠ 0 := fun j hj0 ↦
              hnz (Finset.prod_eq_zero (Finset.mem_univ j) hj0)
            have hS : hitSet ω = S := by
              ext j
              simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and]
              have hj := hall j
              by_cases hjS : j ∈ S
              · simp only [fK, hjS, ↓reduceIte] at hj
                simp only [hjS, iff_true]
                by_contra hnot
                have : ¬∃ hp : ω j ∈ G, φ ⟨ω j, hp⟩ = 0 := fun ⟨hp, _⟩ ↦ hnot hp
                simp [this] at hj
              · simp only [fK, hjS, ↓reduceIte] at hj
                simp only [hjS, iff_false]
                intro hm; simp [hm] at hj
            refine ⟨hS, fun j hjG ↦ ?_⟩
            have hjS : j ∈ S := hS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjG⟩
            have hj := hall j
            simp only [fK, hjS, ↓reduceIte] at hj
            by_contra hne
            have : ¬∃ hp : ω j ∈ G, φ ⟨ω j, hp⟩ = 0 := fun ⟨_, h0⟩ ↦ hne h0
            simp [this] at hj
        have hLG : ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → PauliLabel n ↦ hitSet ω = S),
            ∏ j : Fin N, (μ (ω j)).toReal = ∏ j : Fin N, ∑ p : PauliLabel n, fG j p := by
          rw [Fintype.prod_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          by_cases h : hitSet ω = S
          · simp only [h, ↓reduceIte]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            by_cases hjS : j ∈ S
            · have hjG : ω j ∈ G :=
                (Finset.mem_filter.mp (show j ∈ hitSet ω from h.symm ▸ hjS)).2
              simp [fG, hjS, hjG]
            · have hjG : ω j ∉ G := fun hm ↦
                hjS (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hm⟩)
              simp [fG, hjS, hjG]
          · simp only [h, ↓reduceIte]
            symm
            by_contra hnz
            apply h
            have hall : ∀ j : Fin N, fG j (ω j) ≠ 0 := fun j hj0 ↦
              hnz (Finset.prod_eq_zero (Finset.mem_univ j) hj0)
            ext j
            simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and]
            have hj := hall j
            by_cases hjS : j ∈ S
            · simp only [fG, hjS, ↓reduceIte] at hj
              simp only [hjS, iff_true]; by_contra hnot; simp [hnot] at hj
            · simp only [fG, hjS, ↓reduceIte] at hj
              simp only [hjS, iff_false]; intro hm; simp [hm] at hj
        rw [hLK, hLG]
        have hterm : ∀ j : Fin N,
            (∑ p : PauliLabel n, fK j p) =
              (if j ∈ S then (2 : ℝ)⁻¹ else 1) * (∑ p : PauliLabel n, fG j p) := by
          intro j
          by_cases hjS : j ∈ S
          · simp only [hjS, ↓reduceIte, fK, fG, ← Finset.sum_filter]
            rw [hq_ker]
            have hEq : Finset.univ.filter (fun p : PauliLabel n ↦ p ∈ G) =
                stabilizerFinset ψ hψ := by ext p; simp [mem_stabilizerFinset_iff hψ, G]
            rw [hEq]
            dsimp only [q]; ring
          · simp [hjS, fK, fG]
        simp_rw [hterm, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        congr 1
        simp
      rw [htoReal]
      calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ 2 * n < S.card),
              ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → PauliLabel n ↦
                hitSet ω = S ∧ ∀ (j : Fin N) (hj : ω j ∈ G), φ ⟨ω j, hj⟩ = 0),
                ∏ j : Fin N, (μ (ω j)).toReal
          ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ 2 * n < S.card),
              ((2 : ℝ)⁻¹) ^ (2 * n) *
                ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → PauliLabel n ↦ hitSet ω = S),
                  ∏ j : Fin N, (μ (ω j)).toReal := by
            refine Finset.sum_le_sum fun S hS ↦ ?_
            rw [hfactor S]
            have hScard : 2 * n ≤ S.card := le_of_lt (Finset.mem_filter.mp hS).2
            have hpow : ((2 : ℝ)⁻¹) ^ S.card ≤ ((2 : ℝ)⁻¹) ^ (2 * n) :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) hScard
            exact mul_le_mul_of_nonneg_right hpow
              (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        _ = ((2 : ℝ)⁻¹) ^ (2 * n) *
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ 2 * n < S.card),
              ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → PauliLabel n ↦ hitSet ω = S),
                ∏ j : Fin N, (μ (ω j)).toReal := by rw [← Finset.mul_sum]
        _ ≤ ((2 : ℝ)⁻¹) ^ (2 * n) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Finset.sum_biUnion]
            · have hsum1 : ∑ ω : Fin N → PauliLabel n, ∏ j : Fin N, (μ (ω j)).toReal = 1 := by
                have hts := PMF.tsum_coe piμ
                rw [tsum_fintype] at hts
                have htr := congrArg ENNReal.toReal hts
                rw [ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at htr
                simpa [piμ, pi_apply, ENNReal.toReal_prod] using htr
              rw [← hsum1]
              exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦
                Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
            · intro S₁ _ S₂ _ hne
              exact Finset.disjoint_left.mpr fun ω h1 h2 ↦
                hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        _ = ((2 : ℝ)⁻¹) ^ (2 * n) := mul_one _
    -- Union bound over all `2^m - 1 < 2^n` nonzero functionals `φ`.
    have hbi : (piμ.toOuterMeasure E_nospan).toReal ≤
        ∑ φ ∈ Finset.univ.filter (fun φ : Module.Dual (ZMod 2) G ↦ φ ≠ 0),
          (piμ.toOuterMeasure { ω | 2 * (n : ℝ) < hitCount ω ∧
            ∀ (j : Fin N) (hj : ω j ∈ G), φ ⟨ω j, hj⟩ = 0 }).toReal := by
      have hle := piμ.toOuterMeasure.mono hsub_dual
      have hu := MeasureTheory.measure_biUnion_finset_le (μ := piμ.toOuterMeasure)
        (Finset.univ.filter fun φ : Module.Dual (ZMod 2) G ↦ φ ≠ 0)
        (fun φ ↦ { ω | 2 * (n : ℝ) < hitCount ω ∧ ∀ (j : Fin N) (hj : ω j ∈ G), φ ⟨ω j, hj⟩ = 0 })
      calc (piμ.toOuterMeasure E_nospan).toReal
          ≤ (∑ φ ∈ Finset.univ.filter (fun φ : Module.Dual (ZMod 2) G ↦ φ ≠ 0),
              piμ.toOuterMeasure { ω | 2 * (n : ℝ) < hitCount ω ∧
                ∀ (j : Fin N) (hj : ω j ∈ G), φ ⟨ω j, hj⟩ = 0 }).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ toOuterMeasure_ne_top _ _)
              (hle.trans hu)
        _ = _ := ENNReal.toReal_sum fun _ _ ↦ toOuterMeasure_ne_top _ _
    have hcard_dual : (Finset.univ.filter (fun φ : Module.Dual (ZMod 2) G ↦ φ ≠ 0)).card ≤
        2 ^ n := by
      have htot : Fintype.card (Module.Dual (ZMod 2) G) = 2 ^ Module.finrank (ZMod 2) G := by
        have := Module.card_eq_pow_finrank (K := ZMod 2) (V := Module.Dual (ZMod 2) G)
        simpa [ZMod.card, Subspace.dual_finrank_eq] using this
      calc (Finset.univ.filter (fun φ : Module.Dual (ZMod 2) G ↦ φ ≠ 0)).card
          ≤ Fintype.card (Module.Dual (ZMod 2) G) := Finset.card_filter_le _ _
        _ = 2 ^ Module.finrank (ZMod 2) G := htot
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (finrank_stabilizerGroup_le ψ hψ)
    calc (piμ.toOuterMeasure E_nospan).toReal
        ≤ ∑ _φ ∈ Finset.univ.filter (fun φ : Module.Dual (ZMod 2) G ↦ φ ≠ 0),
            ((2 : ℝ)⁻¹) ^ (2 * n) :=
          hbi.trans (Finset.sum_le_sum fun φ hφ ↦ hsingle φ (Finset.mem_filter.mp hφ).2)
      _ = ((Finset.univ.filter (fun φ : Module.Dual (ZMod 2) G ↦ φ ≠ 0)).card : ℝ) *
            ((2 : ℝ)⁻¹) ^ (2 * n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ n) * ((2 : ℝ)⁻¹) ^ (2 * n) := by
          have : ((Finset.univ.filter (fun φ : Module.Dual (ZMod 2) G ↦ φ ≠ 0)).card : ℝ) ≤
              (2 : ℝ) ^ n := by exact_mod_cast hcard_dual
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = ((2 : ℝ)⁻¹) ^ n := by
          rw [two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow,
            one_mul]
  -- Combine `E_few` and `E_nospan`.
  have hunion : (piμ.toOuterMeasure { ω |
      Submodule.span (ZMod 2) { p | ∃ j, ω j = p ∧ p ∈ G } ≠ G }).toReal ≤
      (piμ.toOuterMeasure E_few).toReal + (piμ.toOuterMeasure E_nospan).toReal := by
    have hle := (piμ.toOuterMeasure.mono hsub_tot).trans
      (MeasureTheory.measure_union_le (μ := piμ.toOuterMeasure) E_few E_nospan)
    calc (piμ.toOuterMeasure _).toReal
        ≤ (piμ.toOuterMeasure E_few + piμ.toOuterMeasure E_nospan).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
            ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩) hle
      _ = _ := ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)
  linarith

end Papers.arxiv_2305_15398
