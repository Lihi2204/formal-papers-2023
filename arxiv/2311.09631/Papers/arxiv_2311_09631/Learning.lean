module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Nadimpalli, Natalie Parham,
   Francisca Vasconcelos, Henry Yuen, "On the Pauli Spectrum of QAC0", arXiv:2311.09631,
   https://arxiv.org/abs/2311.09631, DOI: https://doi.org/10.1145/3618260.3649662. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09631.ParityMajority
public import Papers.arxiv_2311_09631.ShadowTomography
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Learning Low-Degree Quantum Channels and QAC⁰

This module formalizes the learning algorithms and sample-complexity theorems from Section 4
(`sections/learning.tex`) of *On the Pauli Spectrum of QAC0* (`arXiv:2311.09631`), completely
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- **Lemma 27 (`lem:learn-coeff-choi`)**: `learn_choi_pauli_coeffs` estimating low-degree Choi
  Pauli coefficients from `O((3^k / (4^l η²)) log(|F_k| / δ))` copies of `choiState E`.
- **Theorem 25 (`thm:learnlowdeg`)**: `quantum_low_degree_learning`, combining
  `learn_choi_pauli_coeffs`, Parseval, the combinatorial bound `3^k |F_k| ≤ 21 (3 m)^k`, and
  `choiProject` to output a CPTP channel `Ẽ` within Frobenius error `ε`.
- **Corollary 26 (`cor:learning-bool`)**: `boolean_low_degree_learning`.
- **Theorem 29 (`thm:learnqac0`)**: `quasipolynomial_learning_qac0`.
- **Section 4.3 (`sections/learning.tex:158-160`)**: `learn_choi_coeffs_measurement_queries`
  via Pauli measurement queries.

## Main results

* `Papers.arxiv_2311_09631.learn_choi_pauli_coeffs`: Lemma 27 (`lem:learn-coeff-choi`).
* `Papers.arxiv_2311_09631.quantum_low_degree_learning`: Theorem 25 (`thm:learnlowdeg`).
* `Papers.arxiv_2311_09631.boolean_low_degree_learning`: Corollary 26 (`cor:learning-bool`).
* `Papers.arxiv_2311_09631.quasipolynomial_learning_qac0`: Theorem 29 (`thm:learnqac0`).
* `Papers.arxiv_2311_09631.learn_choi_coeffs_measurement_queries`: Measurement-query lemma.
-/

public section

namespace Papers.arxiv_2311_09631

open Matrix Finset
open scoped BigOperators Kronecker ComplexOrder

/-! ### Lemma 27 (`lem:learn-coeff-choi`) & Theorem 25 (`thm:learnlowdeg`) -/

/-- Distribution of `2 r` independent blocks of `K` classical-shadow measurements on the
Choi state `ρ_E` of an `n`-to-`l`-qubit quantum channel `E`. -/
noncomputable def choiShadowPMF {n l : ℕ} (E : QuantumChannel n l) (r K : ℕ) :
    PMF (Fin (2 * r) → Fin K → (Fin (n + l) → PauliBasis) × (Fin (n + l) → Bool)) :=
  Cslib.Probability.PMF.pi (fun _ =>
    Cslib.Probability.PMF.pi (fun _ => shadowPMF (choiState E) (isDensityMatrix_choiState E)))

/-- Median-of-means estimator for the Choi Pauli coefficient `Φ̂_E(P)` scaled by `2^{-l}`. -/
noncomputable def choiPauliEstimator (n l r K : ℕ) (P : PauliString (n + l))
    (ω : Fin (2 * r) → Fin K → (Fin (n + l) → PauliBasis) × (Fin (n + l) → Bool)) : ℂ :=
  (((2 : ℝ) ^ l)⁻¹ *
    max (-1) (min 1 (Cslib.median fun i =>
      (K : ℝ)⁻¹ * ∑ j : Fin K, shadowEstimator P (ω i j))) : ℝ)

/-- CPTP channel returned by the Quantum Low-Degree Algorithm via Frobenius projection of the
truncated low-degree Choi estimator onto `choiSpace n l`. -/
noncomputable def choiLearnedChannel (n l k r K : ℕ)
    (ω : Fin (2 * r) → Fin K → (Fin (n + l) → PauliBasis) × (Fin (n + l) → Bool)) :
    QuantumChannel n l :=
  channelOfChoi (choiProject_mem n l
    (∑ P ∈ lowDegreePaulis (n + l) k, choiPauliEstimator n l r K P ω • P.toMatrix))

/-- **Lemma 27 (`lem:learn-coeff-choi`)**: estimating all low-degree Pauli coefficients
`{Φ̂_E(P)}_{P ∈ F_k}` of an `n`-to-`l`-qubit channel `E` to additive error `η` with probability at
least `1 - δ` using `T = 2 * r * K = O((3^k / (4^l η²)) log(|F_k| / δ))` copies of the Choi
state `ρ_E`. -/
theorem learn_choi_pauli_coeffs {n l k : ℕ} (E : QuantumChannel n l)
    {η δ : ℝ} (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let m := n + l
    let η₀ := (2 : ℝ) ^ l * η
    let K : ℕ := Nat.ceil (3 * (3 : ℝ) ^ k / η₀ ^ 2) + 1
    let r : ℕ := Nat.ceil (18 * Real.log (((lowDegreePaulis m k).card : ℝ) / δ)) + 1
    ((choiShadowPMF E r K).toOuterMeasure {ω | ∃ P ∈ lowDegreePaulis m k,
        η < ‖choiPauliEstimator n l r K P ω - pauliCoeff (choiRep E) P‖}).toReal ≤ δ := by
  intro m η₀ K r
  set p_all := choiShadowPMF E r K
  set coeffEst := choiPauliEstimator n l r K
  have hη₀ : 0 < η₀ := by positivity
  have hCST := classical_shadow_tomography (k := k) (choiState E) (isDensityMatrix_choiState E)
    hη₀ hδ0 hδ1
  refine le_trans ?_ hCST.2
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top p_all _)
    (p_all.toOuterMeasure.mono fun ω hω => ?_)
  obtain ⟨P, hP, hgt⟩ := hω
  refine ⟨P, hP, ?_⟩
  have hreal : pauliCoeff (choiRep E) P = ((pauliCoeff (choiRep E) P).re : ℂ) := by
    have h := (mem_choiSpace_iff.mp (choiRep_mem_choiSpace E)).1.isHermitian
    exact (Complex.conj_eq_iff_re.mp (pauliCoeff_hermitian_conj h P)).symm
  have htr : (P.toMatrix * choiState E).trace.re = (2 : ℝ) ^ l * (pauliCoeff (choiRep E) P).re := by
    rw [choiState_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hcoeff : (P.toMatrix * choiRep E).trace =
      (2 : ℂ) ^ (n + l) * pauliCoeff (choiRep E) P := by
      rw [pauliCoeff_eq_trace, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul]
    rw [hcoeff, pow_add, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
    have hcast : ((2 : ℂ) ^ l) = (((2 : ℝ) ^ l : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul]
  have hnorm_eq : ‖coeffEst P ω - pauliCoeff (choiRep E) P‖ =
      ((2 : ℝ) ^ l)⁻¹ * |max (-1) (min 1 (Cslib.median fun i =>
        (K : ℝ)⁻¹ * ∑ j : Fin K, shadowEstimator P (ω i j))) -
        (P.toMatrix * choiState E).trace.re| := by
    rw [hreal, htr]
    dsimp [coeffEst, choiPauliEstimator]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h2l : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
    calc |((2 : ℝ) ^ l)⁻¹ * max (-1) (min 1 (Cslib.median fun i =>
            (K : ℝ)⁻¹ * ∑ j : Fin K, shadowEstimator P (ω i j))) -
            (pauliCoeff (choiRep E) P).re|
        = |((2 : ℝ) ^ l)⁻¹ * (max (-1) (min 1 (Cslib.median fun i =>
            (K : ℝ)⁻¹ * ∑ j : Fin K, shadowEstimator P (ω i j))) -
            (2 : ℝ) ^ l * (pauliCoeff (choiRep E) P).re)| := by
          congr 1; field_simp [h2l.ne']
      _ = ((2 : ℝ) ^ l)⁻¹ * |_| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr h2l)]
  rw [hnorm_eq] at hgt
  have h2l : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  exact (lt_inv_mul_iff₀ h2l).mp hgt

/-- **Theorem 25 (`thm:learnlowdeg`, Quantum Low-Degree Learning)**:
given an `n`-to-`l`-qubit channel `E` that is `ε/2`-concentrated up to Pauli degree `k ≥ 1`,
with `m = n + l ≥ 1`, the Quantum Low-Degree Algorithm uses
`T = 2 * r * K` copies of the Choi state (where `2 * r * K = O((3 m)^k / (4^l ε) · log(|F_k| / δ))`)
and outputs a CPTP quantum channel `Ẽ` satisfying `2⁻ᵐ ‖Φ_E - Φ_{Ẽ}‖_F² ≤ ε` with probability
at least `1 - δ`. -/
theorem quantum_low_degree_learning {n l k : ℕ} (hm : 1 ≤ n + l) (hk : 1 ≤ k)
    (E : QuantumChannel n l) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hconc : pauliWeightGt k (choiRep E) ≤ ε / 2) :
    let m := n + l
    let η := Real.sqrt (ε / (2 * ((lowDegreePaulis m k).card : ℝ)))
    let η₀ := (2 : ℝ) ^ l * η
    let K : ℕ := Nat.ceil (3 * (3 : ℝ) ^ k / η₀ ^ 2) + 1
    let r : ℕ := Nat.ceil (18 * Real.log (((lowDegreePaulis m k).card : ℝ) / δ)) + 1
    ((choiShadowPMF E r K).toOuterMeasure {ω | ε < ((2 : ℝ) ^ m)⁻¹ *
        frobeniusNormSq (choiRep E - choiRep (choiLearnedChannel n l k r K ω))}).toReal ≤ δ ∧
      (K : ℝ) ≤ 126 * (3 * (m : ℝ)) ^ k / ((4 : ℝ) ^ l * ε) + 2 := by
  intro m η η₀ K r
  set p_all := choiShadowPMF E r K
  set coeffEst := choiPauliEstimator n l r K
  set learnedChannel := choiLearnedChannel n l k r K
  have hcard_pos : (0 : ℝ) < ((lowDegreePaulis m k).card : ℝ) := by
    have : 0 < (lowDegreePaulis m k).card := by
      refine Finset.card_pos.mpr ⟨fun _ => .I, ?_⟩
      rw [mem_lowDegreePaulis_iff, PauliString.degree_eq_card_supp]
      have h0 : PauliString.supp (fun _ : Fin m => SinglePauli.I) = ∅ := by
        ext i; rw [PauliString.mem_supp_iff]; simp
      rw [h0, Finset.card_empty]
      exact Nat.zero_le k
    exact_mod_cast this
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  constructor
  · have hlearn := learn_choi_pauli_coeffs (k := k) E hη hδ0 hδ1
    refine le_trans ?_ hlearn
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top p_all _)
      (p_all.toOuterMeasure.mono fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hgood
    change ¬(∃ P ∈ lowDegreePaulis m k, η < ‖coeffEst P ω - pauliCoeff (choiRep E) P‖) at hgood
    push Not at hgood
    set Φ' := ∑ P ∈ lowDegreePaulis m k, coeffEst P ω • P.toMatrix
    have hproj : frobeniusNormSq (choiRep E - choiRep (learnedChannel ω)) ≤
        frobeniusNormSq (choiRep E - Φ') := by
      have h1 : choiRep (learnedChannel ω) = choiProject n l Φ' :=
        choiRep_channelOfChoi (choiProject_mem n l Φ')
      rw [h1]
      have hsym : ∀ A B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
          frobeniusNormSq (A - B) = frobeniusNormSq (B - A) := fun A B => by
        rw [show A - B = (-1 : ℂ) • (B - A) by simp, frobeniusNormSq_smul]; norm_num
      rw [hsym (choiRep E) (choiProject n l Φ'), hsym (choiRep E) Φ']
      exact choiProject_dist_le Φ' (choiRep_mem_choiSpace E)
    have hparseval : ((2 : ℝ) ^ m)⁻¹ * frobeniusNormSq (choiRep E - Φ') ≤ ε := by
      rw [pauli_parseval]
      have hcoeff (P : PauliString m) :
          pauliCoeff (choiRep E - Φ') P =
            if P ∈ lowDegreePaulis m k then pauliCoeff (choiRep E) P - coeffEst P ω
            else pauliCoeff (choiRep E) P := by
        rw [pauliCoeff_sub, pauliCoeff_sum]
        simp_rw [pauliCoeff_smul, pauliCoeff_pauliString, mul_ite, mul_one, mul_zero]
        by_cases hP : P ∈ lowDegreePaulis m k
        · rw [ite_eq_left hP, Finset.sum_eq_single P (fun Q _ hQ => ite_eq_right (Ne.symm hQ))
            (fun hn => absurd hP hn), ite_eq_left rfl]
        · rw [ite_eq_right hP,
            Finset.sum_eq_zero (fun Q hQ => ite_eq_right (fun (heq : P = Q) => hP (heq ▸ hQ))),
            sub_zero]
      simp_rw [hcoeff]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun P : PauliString m => P ∈ lowDegreePaulis m k)]
      have hlow_sum : ∑ P ∈ Finset.univ.filter (fun P : PauliString m => P ∈ lowDegreePaulis m k),
          ‖if P ∈ lowDegreePaulis m k then pauliCoeff (choiRep E) P - coeffEst P ω
            else pauliCoeff (choiRep E) P‖ ^ 2 ≤ ε / 2 := by
        have h1 : Finset.univ.filter (fun P : PauliString m => P ∈ lowDegreePaulis m k) =
            lowDegreePaulis m k := by ext P; simp
        rw [h1]
        calc ∑ P ∈ lowDegreePaulis m k,
              ‖if P ∈ lowDegreePaulis m k then pauliCoeff (choiRep E) P - coeffEst P ω
                else pauliCoeff (choiRep E) P‖ ^ 2
            ≤ ∑ _P ∈ lowDegreePaulis m k, η ^ 2 := by
              refine Finset.sum_le_sum fun P hP => ?_
              rw [ite_eq_left hP, norm_sub_rev]
              exact pow_le_pow_left₀ (norm_nonneg _) (hgood P hP) 2
          _ = ((lowDegreePaulis m k).card : ℝ) * η ^ 2 := by simp
          _ = ε / 2 := by
              rw [Real.sq_sqrt (by positivity)]; field_simp [hcard_pos.ne']
      have hhi_sum : ∑ P ∈ Finset.univ.filter (fun P : PauliString m => P ∉ lowDegreePaulis m k),
          ‖if P ∈ lowDegreePaulis m k then pauliCoeff (choiRep E) P - coeffEst P ω
            else pauliCoeff (choiRep E) P‖ ^ 2 ≤ ε / 2 := by
        have h1 : Finset.univ.filter (fun P : PauliString m => P ∉ lowDegreePaulis m k) =
            Finset.univ.filter (fun P : PauliString m => k < P.degree) := by
          ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_lowDegreePaulis_iff,
            not_le]
        rw [h1]
        have h2 : ∑ P ∈ Finset.univ.filter (fun P : PauliString m => k < P.degree),
            ‖if P ∈ lowDegreePaulis m k then pauliCoeff (choiRep E) P - coeffEst P ω
              else pauliCoeff (choiRep E) P‖ ^ 2 = pauliWeightGt k (choiRep E) := by
          rw [pauliWeightGt_eq_sum]
          refine Finset.sum_congr rfl fun P hP => ?_
          have hnot : P ∉ lowDegreePaulis m k := by
            rw [mem_lowDegreePaulis_iff, not_le]
            exact (Finset.mem_filter.mp hP).2
          rw [ite_eq_right hnot]
        rw [h2]; exact hconc
      linarith
    have hcontra : ((2 : ℝ) ^ m)⁻¹ * frobeniusNormSq (choiRep E - choiRep (learnedChannel ω)) ≤ ε :=
      (mul_le_mul_of_nonneg_left hproj (by positivity)).trans hparseval
    exact not_le_of_gt hω hcontra
  · have hη₀_sq : η₀ ^ 2 = (4 : ℝ) ^ l * (ε / (2 * ((lowDegreePaulis m k).card : ℝ))) := by
      dsimp [η₀, η]
      rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm l 2, pow_mul]
      norm_num
    have hval : 3 * (3 : ℝ) ^ k / η₀ ^ 2 ≤ 126 * (3 * (m : ℝ)) ^ k / ((4 : ℝ) ^ l * ε) := by
      rw [hη₀_sq]
      have hcard := three_pow_mul_card_lowDegreePaulis_le hm hk
      have h4l : (0 : ℝ) < (4 : ℝ) ^ l := by positivity
      have hEq : 3 * (3 : ℝ) ^ k / ((4 : ℝ) ^ l * (ε / (2 * ((lowDegreePaulis m k).card : ℝ)))) =
          6 * ((3 : ℝ) ^ k * ((lowDegreePaulis m k).card : ℝ)) / ((4 : ℝ) ^ l * ε) := by
        field_simp [h4l.ne', hε.ne', hcard_pos.ne']; ring
      rw [hEq]
      calc 6 * ((3 : ℝ) ^ k * ((lowDegreePaulis m k).card : ℝ)) / ((4 : ℝ) ^ l * ε)
          ≤ 6 * (21 * (3 * (m : ℝ)) ^ k) / ((4 : ℝ) ^ l * ε) := by gcongr
        _ = 126 * (3 * (m : ℝ)) ^ k / ((4 : ℝ) ^ l * ε) := by ring
    have hceil : (Nat.ceil (3 * (3 : ℝ) ^ k / η₀ ^ 2) : ℝ) < 3 * (3 : ℝ) ^ k / η₀ ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    dsimp [K]
    push_cast
    linarith

/-! ### Corollary 26 (`cor:learning-bool`): Learning Low-Degree Boolean Functions -/

/-- **Corollary 26 (`cor:learning-bool`)**: if `f : {0,1}^n → {0,1}` has Fourier weight
`2ε`-concentrated up to degree `k`, then from `O((3(n+1))^{k+1} / ε · log(|F_{k+1}| / δ))`
random examples (equivalently copies of `choiState (boolChannel f)`), the Quantum Low-Degree
Algorithm outputs a channel `Ẽ` whose computational-basis measurement defines a probabilistic
Boolean function with uniform error probability at most `√ε` with probability at least `1 - δ`. -/
theorem boolean_low_degree_learning {n k : ℕ} (f : Cslib.BooleanFunction n)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hconc : boolFourierWeightGt k f ≤ 2 * ε) :
    let m := n + 1
    let k' := k + 1
    let η := Real.sqrt (ε / (2 * ((lowDegreePaulis m k').card : ℝ)))
    let η₀ := (2 : ℝ) ^ 1 * η
    let K : ℕ := Nat.ceil (3 * (3 : ℝ) ^ k' / η₀ ^ 2) + 1
    let r : ℕ := Nat.ceil (18 * Real.log (((lowDegreePaulis m k').card : ℝ) / δ)) + 1
    ((choiShadowPMF (boolChannel f) r K).toOuterMeasure
        {ω | Real.sqrt ε < channelErrorProb (choiLearnedChannel n 1 k' r K ω) f}).toReal ≤
      δ := by
  intro m k' η η₀ K r
  set p_all := choiShadowPMF (boolChannel f) r K
  set learnedChannel := choiLearnedChannel n 1 k' r K
  have hchan_conc : pauliWeightGt k' (choiRep (boolChannel f)) ≤ ε / 2 := by
    rw [pauliWeightGt_boolChannel_eq (by omega) f, show k' - 1 = k by omega]
    linarith
  have hlearn := quantum_low_degree_learning (n := n) (l := 1) (k := k')
    (by omega) (by omega) (boolChannel f) hε hδ0 hδ1 hchan_conc
  refine le_trans ?_ hlearn.1
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top p_all _)
    (p_all.toOuterMeasure.mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq] at hω
  by_contra hle
  set E' := learnedChannel ω
  change ¬(ε < ((2 : ℝ) ^ (n + 1))⁻¹ *
    frobeniusNormSq (choiRep (boolChannel f) - choiRep E')) at hle
  push Not at hle
  have herr_sq : channelErrorProb E' f ^ 2 ≤
      ((2 : ℝ) ^ (n + 1))⁻¹ * frobeniusNormSq (choiRep (boolChannel f) - choiRep E') := by
    have hcs : channelErrorProb E' f ^ 2 ≤
        ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool,
          ((E' (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x)).re) ^ 2 := by
      rw [channelErrorProb_eq, mul_pow]
      set g : (Fin n → Bool) → ℝ :=
        fun x => (E' (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x)).re
      have h1 : (∑ x : Fin n → Bool, g x) ^ 2 ≤
          ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) * ∑ x : Fin n → Bool, g x ^ 2 := by
        have h := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n → Bool))) fun x _ =>
          Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n → Bool))) fun y _ =>
            sq_nonneg (g x - g y)
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul] at h
        nlinarith
      have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
      rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at h1
      calc (((2 : ℝ) ^ n)⁻¹) ^ 2 * (∑ x : Fin n → Bool, g x) ^ 2
          ≤ (((2 : ℝ) ^ n)⁻¹) ^ 2 * ((2 : ℝ) ^ n * ∑ x : Fin n → Bool, g x ^ 2) := by gcongr
        _ = ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, g x ^ 2 := by
            have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
            field_simp [h2n]
    have hmeas_le : ((2 : ℝ) ^ (n + 1))⁻¹ *
        frobeniusNormSq (measChannel (n + 1) (choiRep E') - choiRep (boolChannel f)) ≤
        ((2 : ℝ) ^ (n + 1))⁻¹ * frobeniusNormSq (choiRep (boolChannel f) - choiRep E') := by
      rw [pauli_parseval, pauli_parseval]
      refine Finset.sum_le_sum fun P _ => ?_
      have hmeas_sub : measChannel (n + 1) (choiRep E') - choiRep (boolChannel f) =
          measChannel (n + 1) (choiRep E' - choiRep (boolChannel f)) := by
        have hMbf : measChannel (n + 1) (choiRep (boolChannel f)) = choiRep (boolChannel f) := by
          ext z w
          rw [measChannel_apply]
          split_ifs with hzw
          · subst hzw; rfl
          · rw [choiRep_apply, boolChannel_apply]
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
            refine (Finset.sum_eq_zero fun x _ => ?_).symm
            by_cases h1 : (finAddEquiv n 1 z).1 = x ∧ (finAddEquiv n 1 w).1 = x
            · have h2 : (finAddEquiv n 1 z).2 ≠ (finAddEquiv n 1 w).2 := fun hb =>
                hzw ((finAddEquiv n 1).injective (Prod.ext (h1.1.trans h1.2.symm) hb))
              by_cases hz : (fun _ : Fin 1 => f x) = (finAddEquiv n 1 z).2
              · have hw : (fun _ : Fin 1 => f x) ≠ (finAddEquiv n 1 w).2 :=
                  fun h => h2 (hz.symm.trans h)
                simp [hw]
              · simp [hz]
            · simp [h1]
        rw [map_sub, hMbf]
      rw [hmeas_sub, pauliCoeff_measChannel, pauliCoeff_sub, pauliCoeff_sub]
      split_ifs
      · rw [norm_sub_rev]
      · simp
    have hdiag : frobeniusNormSq (measChannel (n + 1) (choiRep E') - choiRep (boolChannel f)) =
        2 * ∑ x : Fin n → Bool,
          ((E' (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x)).re) ^ 2 := by
      have hM_diag : ∀ z w, z ≠ w →
          (measChannel (n + 1) (choiRep E') - choiRep (boolChannel f)) z w = 0 := by
        intro z w hne
        simp only [Matrix.sub_apply, measChannel_apply, ite_eq_right hne, zero_sub, neg_eq_zero]
        rw [choiRep_apply, boolChannel_apply]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases h1 : (finAddEquiv n 1 z).1 = x ∧ (finAddEquiv n 1 w).1 = x
        · have h2 : (finAddEquiv n 1 z).2 ≠ (finAddEquiv n 1 w).2 := fun hb =>
            hne ((finAddEquiv n 1).injective (Prod.ext (h1.1.trans h1.2.symm) hb))
          by_cases hz : (fun _ : Fin 1 => f x) = (finAddEquiv n 1 z).2
          · have hw : (fun _ : Fin 1 => f x) ≠ (finAddEquiv n 1 w).2 :=
              fun h => h2 (hz.symm.trans h)
            simp [hw]
          · simp [hz]
        · simp [h1]
      rw [frobeniusNormSq_eq_sum]
      have hrow (z : Fin (n + 1) → Bool) :
          ∑ w : Fin (n + 1) → Bool,
            ‖(measChannel (n + 1) (choiRep E') - choiRep (boolChannel f)) z w‖ ^ 2 =
          ‖(measChannel (n + 1) (choiRep E') - choiRep (boolChannel f)) z z‖ ^ 2 :=
        Finset.sum_eq_single z
          (fun w _ hw => by rw [hM_diag z w (Ne.symm hw), norm_zero, sq, zero_mul]) (by simp)
      simp_rw [hrow]
      rw [← (finAddEquiv n 1).symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => f x, fun _ => !f x} := by
        ext b; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hfx : f x <;> cases hb : b 0 <;>
          [left; right; right; left] <;> (ext i; fin_cases i; simp [hb])
      have hne : (fun _ : Fin 1 => f x) ≠ (fun _ => !f x) := fun heq => by
        have := congrFun heq 0; cases hfx : f x <;> simp [hfx] at this
      rw [huniv, Finset.sum_pair hne]
      have hreal (b : Fin 1 → Bool) :
          E' (Matrix.single x x 1) b b = ((E' (Matrix.single x x 1) b b).re : ℂ) := by
        have hCP := E'.isCompletelyPositive PUnit (Matrix.single ((), x) ((), x) 1)
          (by
            have : Matrix.single ((), x) ((), x) (1 : ℂ) =
                Matrix.vecMulVec (fun p : PUnit × _ => if p = ((), x) then 1 else 0)
                  (star fun p => if p = ((), x) then 1 else 0) := by
              ext p q; simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply]
              by_cases hp : p = ((), x) <;> by_cases hq : q = ((), x) <;>
                simp [hp, hq, eq_comm]
            rw [this]; exact Matrix.posSemidef_vecMulVec_self_star _)
        have hsub := hCP.submatrix (fun c : Fin 1 → Bool => ((), c))
        have hsub_eq : (tensorIdApply PUnit E'.toLinearMap
            (Matrix.single ((), x) ((), x) 1)).submatrix
            (fun c => ((), c)) (fun c => ((), c)) = E' (Matrix.single x x 1) := by
          ext u v
          rw [Matrix.submatrix_apply, tensorIdApply_apply]
          refine congrFun (congrFun (congrArg E'.toLinearMap ?_) u) v
          ext p q; simp [Matrix.single_apply]
        have hH := (hsub_eq ▸ hsub).isHermitian
        have hstar : star (E' (Matrix.single x x 1) b b) = E' (Matrix.single x x 1) b b := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH b) b
        exact (Complex.conj_eq_iff_re.mp hstar).symm
      have htr : (E' (Matrix.single x x 1) (fun _ => f x) (fun _ => f x)).re +
          (E' (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x)).re = 1 := by
        have h := E'.trace_preserving (Matrix.single x x 1)
        rw [trace_single_eq, ite_eq_left rfl] at h
        have h2 : (E' (Matrix.single x x 1)).trace =
            E' (Matrix.single x x 1) (fun _ => f x) (fun _ => f x) +
            E' (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x) := by
          simp only [Matrix.trace, Matrix.diag_apply, huniv, Finset.sum_pair hne]
        rw [h2] at h; simpa using congrArg Complex.re h
      have hE1 : (measChannel (n + 1) (choiRep E') - choiRep (boolChannel f))
          ((finAddEquiv n 1).symm (x, fun _ => f x))
          ((finAddEquiv n 1).symm (x, fun _ => f x)) =
          -((E' (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x)).re : ℂ) := by
        simp only [Matrix.sub_apply, measChannel_apply, ↓reduceIte, choiRep_apply,
          Equiv.apply_symm_apply]
        have hbf : boolChannel f (Matrix.single x x 1) (fun _ => f x) (fun _ => f x) = 1 := by
          rw [boolChannel_apply, Matrix.sum_apply, Finset.sum_eq_single x
            (fun c _ hc => by simp [Matrix.single_apply, Ne.symm hc]) (by simp)]
          simp
        rw [hbf, hreal (fun _ => f x)]
        have : (E' (Matrix.single x x 1) (fun _ => f x) (fun _ => f x)).re - 1 =
            -(E' (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x)).re := by linarith
        exact_mod_cast this
      have hE2 : (measChannel (n + 1) (choiRep E') - choiRep (boolChannel f))
          ((finAddEquiv n 1).symm (x, fun _ => !f x))
          ((finAddEquiv n 1).symm (x, fun _ => !f x)) =
          ((E' (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x)).re : ℂ) := by
        simp only [Matrix.sub_apply, measChannel_apply, ↓reduceIte, choiRep_apply,
          Equiv.apply_symm_apply]
        have hbf : boolChannel f (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x) = 0 := by
          rw [boolChannel_apply, Matrix.sum_apply, Finset.sum_eq_single x
            (fun c _ hc => by simp [Matrix.single_apply, Ne.symm hc]) (by simp)]
          simp [hne]
        rw [hbf, sub_zero]
        exact hreal (fun _ => !f x)
      rw [hE1, hE2, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    have heq : ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool,
        ((E' (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x)).re) ^ 2 =
        ((2 : ℝ) ^ (n + 1))⁻¹ *
          frobeniusNormSq (measChannel (n + 1) (choiRep E') - choiRep (boolChannel f)) := by
      rw [hdiag, pow_succ, mul_inv]; ring
    exact hcs.trans (heq.le.trans hmeas_le)
  have herr_le : channelErrorProb E' f ≤ Real.sqrt ε := by
    have hnn : 0 ≤ channelErrorProb E' f := by
      rw [channelErrorProb_eq]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ?_)
      have hCP := E'.isCompletelyPositive PUnit (Matrix.single ((), x) ((), x) 1)
        (by
          have : Matrix.single ((), x) ((), x) (1 : ℂ) =
              Matrix.vecMulVec (fun p : PUnit × _ => if p = ((), x) then 1 else 0)
                (star fun p => if p = ((), x) then 1 else 0) := by
            ext p q; simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply]
            by_cases hp : p = ((), x) <;> by_cases hq : q = ((), x) <;>
              simp [hp, hq, eq_comm]
          rw [this]; exact Matrix.posSemidef_vecMulVec_self_star _)
      have hsub := hCP.submatrix (fun c : Fin 1 → Bool => ((), c))
      have hsub_eq : (tensorIdApply PUnit E'.toLinearMap
          (Matrix.single ((), x) ((), x) 1)).submatrix
          (fun c => ((), c)) (fun c => ((), c)) = E' (Matrix.single x x 1) := by
        ext u v
        rw [Matrix.submatrix_apply, tensorIdApply_apply]
        refine congrFun (congrFun (congrArg E'.toLinearMap ?_) u) v
        ext p q; simp [Matrix.single_apply]
      have hpsd : (E' (Matrix.single x x 1)).PosSemidef := hsub_eq ▸ hsub
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2
        (fun u => if u = fun _ => !f x then 1 else 0)
      have hval : star (fun u => if u = fun _ => !f x then (1 : ℂ) else 0) ⬝ᵥ
          (E' (Matrix.single x x 1) *ᵥ (fun u => if u = fun _ => !f x then 1 else 0)) =
          E' (Matrix.single x x 1) (fun _ => !f x) (fun _ => !f x) := by
        simp [dotProduct, Matrix.mulVec]
      rw [hval] at h
      exact (Complex.le_def.mp h).1
    calc channelErrorProb E' f = Real.sqrt (channelErrorProb E' f ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt ε := Real.sqrt_le_sqrt (herr_sq.trans hle)
  exact not_le_of_gt hω herr_le

/-! ### Theorem 29 (`thm:learnqac0`): Quasipolynomial Learning of QAC⁰ Channels -/

/-- **Theorem 29 (`thm:learnqac0`, Quasipolynomial Learning of `QAC⁰`)**:
for any depth-`d` (`d ≥ 1`), size-`s` (`s ≥ 1`) `QAC` circuit `C` on `n + a` qubits (`n ≥ 1`) with
`a ≤ ½ log₂(s² / ε)` clean auxiliary qubits and `ε ∈ (0, 1]`, setting
`k' = max(2, ⌈(2 log₂(s² / ε) + 8)^d⌉)` gives `W^{>k'}[Φ_{C, |0^a⟩}] ≤ ε / 2`, so the Quantum
Low-Degree Algorithm learns a CPTP channel `E'` within Frobenius error `ε` with probability at
least `1 - δ` using quasipolynomial sample complexity `K ≤ 126 (3 (n + 1))^{k'} / (4 ε) + 2` per
block (`2 r K = n^{O(log^d(s² / ε))} log(|F_{k'}| / δ)` total copies of the Choi state). -/
theorem quasipolynomial_learning_qac0 {n a d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (C : QACCircuit (n + a) d) (hs : 1 ≤ C.size)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (ha : (a : ℝ) ≤ (2 : ℝ)⁻¹ * Real.logb 2 ((C.size : ℝ) ^ 2 / ε)) :
    let E := unitaryChannel (by omega : 1 ≤ n + a) C.unitary (isDensityMatrix_cleanState a)
    let k' : ℕ := max 2 (Nat.ceil ((2 * Real.logb 2 ((C.size : ℝ) ^ 2 / ε) + 8) ^ d))
    let m := n + 1
    let η := Real.sqrt (ε / (2 * ((lowDegreePaulis m k').card : ℝ)))
    let η₀ := (2 : ℝ) ^ 1 * η
    let K : ℕ := Nat.ceil (3 * (3 : ℝ) ^ k' / η₀ ^ 2) + 1
    let r : ℕ := Nat.ceil (18 * Real.log (((lowDegreePaulis m k').card : ℝ) / δ)) + 1
    ((choiShadowPMF E r K).toOuterMeasure {ω | ε < ((2 : ℝ) ^ m)⁻¹ *
        frobeniusNormSq (choiRep E - choiRep (choiLearnedChannel n 1 k' r K ω))}).toReal ≤ δ ∧
      (K : ℝ) ≤ 126 * (3 * (m : ℝ)) ^ k' / (4 * ε) + 2 := by
  intro E k' m η η₀ K r
  have hconc : pauliWeightGt k' (choiRep E) ≤ ε / 2 := by
    have h1 := qac_pauli_concentration (k := k') (by omega : 1 ≤ n + a) hd C
      (isDensityMatrix_cleanState a) (Or.inl (le_max_left 2 _))
    rw [frobeniusNormSq_cleanState, mul_one, unitaryChoiRep_eq_choiRep] at h1
    have hs2_ge : (1 : ℝ) ≤ (C.size : ℝ) ^ 2 / ε := by
      have hs1 : (1 : ℝ) ≤ (C.size : ℝ) := by exact_mod_cast hs
      rw [le_div_iff₀ hε0]
      nlinarith
    have hlog_nn : 0 ≤ Real.logb 2 ((C.size : ℝ) ^ 2 / ε) :=
      Real.logb_nonneg (by norm_num) hs2_ge
    have hk_ge : 2 * Real.logb 2 ((C.size : ℝ) ^ 2 / ε) + 8 ≤ (k' : ℝ) ^ ((d : ℝ)⁻¹) := by
      have hceil : (2 * Real.logb 2 ((C.size : ℝ) ^ 2 / ε) + 8) ^ d ≤ (k' : ℝ) := by
        have hle1 : (2 * Real.logb 2 ((C.size : ℝ) ^ 2 / ε) + 8) ^ d ≤
            (Nat.ceil ((2 * Real.logb 2 ((C.size : ℝ) ^ 2 / ε) + 8) ^ d) : ℝ) := Nat.le_ceil _
        have hle2 :
            (Nat.ceil ((2 * Real.logb 2 ((C.size : ℝ) ^ 2 / ε) + 8) ^ d) : ℝ) ≤ (k' : ℝ) :=
          Nat.cast_le.mpr (le_max_right 2 _)
        exact hle1.trans hle2
      calc 2 * Real.logb 2 ((C.size : ℝ) ^ 2 / ε) + 8
          = ((2 * Real.logb 2 ((C.size : ℝ) ^ 2 / ε) + 8) ^ (d : ℝ)) ^ ((d : ℝ)⁻¹) := by
              rw [← Real.rpow_mul (by linarith), mul_inv_cancel₀ (by positivity), Real.rpow_one]
        _ = ((2 * Real.logb 2 ((C.size : ℝ) ^ 2 / ε) + 8) ^ d) ^ ((d : ℝ)⁻¹) := by
              rw [Real.rpow_natCast]
        _ ≤ (k' : ℝ) ^ ((d : ℝ)⁻¹) :=
              Real.rpow_le_rpow (by positivity) hceil (by positivity)
    have hpow : (2 : ℝ) ^ (-(k' : ℝ) ^ ((d : ℝ)⁻¹)) * (2 : ℝ) ^ a ≤
        ε / (256 * (C.size : ℝ) ^ 2) := by
      rw [← Real.rpow_natCast (2 : ℝ) a, ← Real.rpow_add (by norm_num)]
      calc (2 : ℝ) ^ (-(k' : ℝ) ^ ((d : ℝ)⁻¹) + (a : ℝ))
          ≤ (2 : ℝ) ^ (-Real.logb 2 ((C.size : ℝ) ^ 2 / ε) - 8) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (2 : ℝ) ^ (-Real.logb 2 ((C.size : ℝ) ^ 2 / ε)) * (2 : ℝ) ^ (-(8 : ℝ)) :=
            Real.rpow_add (by norm_num) _ _
        _ = ((C.size : ℝ) ^ 2 / ε)⁻¹ * (256 : ℝ)⁻¹ := by
            rw [Real.rpow_neg (by norm_num),
              Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
            norm_num
        _ = ε / (256 * (C.size : ℝ) ^ 2) := by
            rw [inv_div]; ring
    calc pauliWeightGt k' (choiRep E)
        ≤ 64 * (C.size : ℝ) ^ 2 * ((2 : ℝ) ^ (-(k' : ℝ) ^ ((d : ℝ)⁻¹)) * (2 : ℝ) ^ a) := by
            dsimp [E] at h1 ⊢; linarith
      _ ≤ 64 * (C.size : ℝ) ^ 2 * (ε / (256 * (C.size : ℝ) ^ 2)) := by gcongr
      _ = ε / 4 := by
            have hs0 : (C.size : ℝ) ≠ 0 := by positivity
            field_simp [hs0]; ring
      _ ≤ ε / 2 := by linarith
  have hlearn := quantum_low_degree_learning (n := n) (l := 1) (k := k')
    (by omega) (by omega) E hε0 hδ0 hδ1 hconc
  refine ⟨hlearn.1, ?_⟩
  have h2 := hlearn.2
  change (K : ℝ) ≤ 126 * (3 * (m : ℝ)) ^ k' / ((4 : ℝ) ^ 1 * ε) + 2 at h2
  rwa [pow_one] at h2

/-! ### Section 4.3: Learning with Measurement Queries (`sections/learning.tex:158-160`) -/

/-- A CPTP quantum channel maps density matrices to density matrices. -/
theorem QuantumChannel.isDensityMatrix_apply {n l : ℕ} (E : QuantumChannel n l)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (E ρ) := by
  have hCP := E.isCompletelyPositive PUnit
    ((1 : Matrix PUnit PUnit ℂ) ⊗ₖ ρ)
    ((Matrix.PosSemidef.one : (1 : Matrix PUnit PUnit ℂ).PosSemidef).kronecker hρ.posSemidef)
  refine ⟨?_, by rw [E.trace_preserving, hρ.trace_eq_one]⟩
  have hsub := hCP.submatrix (fun b : Fin l → Bool => ((), b))
  have heq : (tensorIdApply PUnit E.toLinearMap
      ((1 : Matrix PUnit PUnit ℂ) ⊗ₖ ρ)).submatrix
      (fun b => ((), b)) (fun b => ((), b)) = E ρ := by
    ext u v
    rw [Matrix.submatrix_apply, tensorIdApply_apply]
    refine congrFun (congrFun (congrArg E.toLinearMap ?_) u) v
    ext p q; simp [Matrix.kroneckerMap_apply]
  exact heq ▸ hsub

/-- **Measurement-query expectation identity (`sections/learning.tex:164-168`)**:
for any `n`-to-`l`-qubit channel `E`, input `ρ`, and observable `O`,
`Tr(O E(ρ)) = ∑_{P ∈ P_{n+l}} Φ̂_E(P) Tr(ρᵀ P_in) Tr(O P_out)`. -/
theorem trace_obs_channel_eq_pauli {n l : ℕ} (E : QuantumChannel n l)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (O : Matrix (Fin l → Bool) (Fin l → Bool) ℂ) :
    (O * E ρ).trace =
      ∑ P : PauliString (n + l),
        pauliCoeff (choiRep E) P *
          ((pauliAddEquiv n l P).1.toMatrix * ρᵀ).trace *
          (O * (pauliAddEquiv n l P).2.toMatrix).trace := by
  conv_lhs => rw [choiRep_to_output E ρ, pauli_expansion (choiRep E)]
  rw [Matrix.sum_mul, partialTraceIn_sum, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  set P_in := (pauliAddEquiv n l P).1
  set P_out := (pauliAddEquiv n l P).2
  have hP : P = pauliConcat P_in P_out := by
    rw [← pauliAddEquiv_symm_apply, Equiv.symm_apply_apply]
  rw [hP, ← qubitKron_pauliString, Matrix.smul_mul, partialTraceIn_smul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, qubitKron_mul, Matrix.mul_one, partialTraceIn_qubitKron,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- For `Q = I_n ⊗ Q_out` and maximally mixed input `ρ' = 2⁻ⁿ I_n`,
`Tr(Q_out E(ρ')) = 2^l Φ̂_E(I_n ⊗ Q_out)`. -/
theorem trace_obs_channel_maxMixed {n l : ℕ} (E : QuantumChannel n l) (Q_out : PauliString l) :
    (Q_out.toMatrix * E (dirtyState n)).trace =
      (2 : ℂ) ^ l * pauliCoeff (choiRep E) (pauliConcat (fun _ => .I) Q_out) := by
  rw [trace_obs_channel_eq_pauli]
  have hterm (P : PauliString (n + l)) :
      pauliCoeff (choiRep E) P *
        ((pauliAddEquiv n l P).1.toMatrix * (dirtyState n)ᵀ).trace *
        (Q_out.toMatrix * (pauliAddEquiv n l P).2.toMatrix).trace =
      if P = pauliConcat (fun _ => .I) Q_out then
        (2 : ℂ) ^ l * pauliCoeff (choiRep E) (pauliConcat (fun _ => .I) Q_out)
      else 0 := by
    have h1 : (dirtyState n)ᵀ = dirtyState n := by
      simp [dirtyState_eq, Matrix.transpose_smul, Matrix.transpose_one]
    rw [h1, dirtyState_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
      PauliString.trace_toMatrix, PauliString.trace_toMatrix_mul]
    by_cases hP : P = pauliConcat (fun _ => .I) Q_out
    · subst hP
      simp only [← pauliAddEquiv_symm_apply, Equiv.apply_symm_apply, ↓reduceIte]
      have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      field_simp [h2n]
    · rw [ite_eq_right hP]
      have hne : (pauliAddEquiv n l P).1 ≠ (fun _ => .I) ∨ (pauliAddEquiv n l P).2 ≠ Q_out := by
        by_contra h
        push Not at h
        apply hP
        rw [← pauliAddEquiv_symm_apply, ← h.1, ← h.2, Equiv.symm_apply_apply]
      rcases hne with hne1 | hne2
      · simp [hne1]
      · simp [Ne.symm hne2]
  simp_rw [hterm]
  simp

/-- The input density matrix `ρ* = 2⁻ⁿ (I_n + R_inᵀ)` for a non-identity Pauli `R_in ∈ P_n`. -/
noncomputable def pauliQueryState {n : ℕ} (R_in : PauliString n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((2 : ℂ) ^ n)⁻¹ • (1 + R_in.toMatrixᵀ)

theorem isDensityMatrix_pauliQueryState {n : ℕ} {R_in : PauliString n}
    (hR : R_in ≠ fun _ => .I) :
    Cslib.Quantum.IsDensityMatrix (pauliQueryState R_in) := by
  refine ⟨?_, ?_⟩
  · rw [pauliQueryState, PauliString.transpose_toMatrix]
    set s : ℂ := (-1 : ℂ) ^ #{i : Fin n | R_in i = .Y}
    have hs_cases : s = 1 ∨ s = -1 := by
      dsimp [s]
      rcases Nat.even_or_odd #{i : Fin n | R_in i = .Y} with ⟨m, hm⟩ | ⟨m, hm⟩
      · left; rw [hm, ← two_mul, pow_mul]; norm_num
      · right; rw [hm, pow_add, pow_mul]; norm_num
    have hH : ((2 : ℂ)⁻¹ • (1 + s • R_in.toMatrix)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_one, Matrix.conjTranspose_smul, R_in.toMatrix_isHermitian.eq]
      have hstar_s : star s = s := by rcases hs_cases with h | h <;> simp [h]
      rw [hstar_s]; simp
    have hmul : ((2 : ℂ)⁻¹ • (1 + s • R_in.toMatrix)) * ((2 : ℂ)⁻¹ • (1 + s • R_in.toMatrix)) =
        (2 : ℂ)⁻¹ • (1 + s • R_in.toMatrix) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
        Matrix.mul_one, R_in.toMatrix_mul_self, smul_add, smul_smul]
      rcases hs_cases with h | h <;> rw [h] <;> ext u v <;>
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] <;> ring
    have hpsd : ((2 : ℂ)⁻¹ • (1 + s • R_in.toMatrix)).PosSemidef := by
      rw [show (2 : ℂ)⁻¹ • (1 + s • R_in.toMatrix) =
          ((2 : ℂ)⁻¹ • (1 + s • R_in.toMatrix))ᴴ * ((2 : ℂ)⁻¹ • (1 + s • R_in.toMatrix)) by
        rw [hH.eq, hmul]]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    have hpos : (0 : ℂ) ≤ ((2 : ℂ) ^ n)⁻¹ * (2 : ℂ) := by
      rw [show ((2 : ℂ) ^ n)⁻¹ * (2 : ℂ) = ((((2 : ℝ) ^ n)⁻¹ * 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.le_def]
      exact ⟨by rw [Complex.zero_re, Complex.ofReal_re]; positivity, rfl⟩
    have hsmul : (((2 : ℂ) ^ n)⁻¹ * (2 : ℂ)) • ((2 : ℂ)⁻¹ • (1 + s • R_in.toMatrix)) =
        ((2 : ℂ) ^ n)⁻¹ • (1 + s • R_in.toMatrix) := by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), mul_one]
    exact hsmul ▸ hpsd.smul hpos
  · rw [pauliQueryState, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
      Matrix.trace_transpose, PauliString.trace_toMatrix, ite_eq_right hR, add_zero, smul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
      inv_mul_cancel₀ (pow_ne_zero n (by norm_num))]

/-- For `R = R_in ⊗ R_out` (`R_in ≠ I_n`) and `ρ* = 2⁻ⁿ (I_n + R_inᵀ)`,
`Tr(R_out E(ρ*)) = 2^l (Φ̂_E(I_n ⊗ R_out) + Φ̂_E(R_in ⊗ R_out))`. -/
theorem trace_obs_channel_pauliQuery {n l : ℕ} (E : QuantumChannel n l)
    {R_in : PauliString n} (hR : R_in ≠ fun _ => .I) (R_out : PauliString l) :
    (R_out.toMatrix * E (pauliQueryState R_in)).trace =
      (2 : ℂ) ^ l * (pauliCoeff (choiRep E) (pauliConcat (fun _ => .I) R_out) +
        pauliCoeff (choiRep E) (pauliConcat R_in R_out)) := by
  rw [trace_obs_channel_eq_pauli]
  have hT : (pauliQueryState R_in)ᵀ = ((2 : ℂ) ^ n)⁻¹ • (1 + R_in.toMatrix) := by
    simp [pauliQueryState, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one]
  have hterm (P : PauliString (n + l)) :
      pauliCoeff (choiRep E) P *
        ((pauliAddEquiv n l P).1.toMatrix * (pauliQueryState R_in)ᵀ).trace *
        (R_out.toMatrix * (pauliAddEquiv n l P).2.toMatrix).trace =
      (if P = pauliConcat (fun _ => .I) R_out then
        (2 : ℂ) ^ l * pauliCoeff (choiRep E) (pauliConcat (fun _ => .I) R_out)
      else 0) +
      (if P = pauliConcat R_in R_out then
        (2 : ℂ) ^ l * pauliCoeff (choiRep E) (pauliConcat R_in R_out)
      else 0) := by
    rw [hT, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_add,
      PauliString.trace_toMatrix, PauliString.trace_toMatrix_mul, PauliString.trace_toMatrix_mul,
      smul_eq_mul]
    have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    by_cases h1 : P = pauliConcat (fun _ => .I) R_out
    · subst h1
      have hne : pauliConcat (fun _ : Fin n => SinglePauli.I) R_out ≠ pauliConcat R_in R_out := by
        intro heq; apply hR
        have := congrArg (pauliAddEquiv n l) heq
        simp only [← pauliAddEquiv_symm_apply, Equiv.apply_symm_apply, Prod.mk.injEq] at this
        exact this.1.symm
      rw [ite_eq_right hne, add_zero]
      simp only [← pauliAddEquiv_symm_apply, Equiv.apply_symm_apply, ↓reduceIte,
        ite_eq_right hR.symm, add_zero]
      field_simp [h2n]
    · by_cases h2 : P = pauliConcat R_in R_out
      · subst h2
        rw [ite_eq_right h1, zero_add]
        simp only [← pauliAddEquiv_symm_apply, Equiv.apply_symm_apply, ↓reduceIte,
          ite_eq_right hR, zero_add]
        field_simp [h2n]
      · rw [ite_eq_right h1, ite_eq_right h2, add_zero]
        by_cases h2' : (pauliAddEquiv n l P).2 = R_out
        · have hne1 : (pauliAddEquiv n l P).1 ≠ fun _ => .I := fun heq => h1 (by
            rw [← pauliAddEquiv_symm_apply, ← heq, ← h2', Equiv.symm_apply_apply])
          have hne2 : (pauliAddEquiv n l P).1 ≠ R_in := fun heq => h2 (by
            rw [← pauliAddEquiv_symm_apply, ← heq, ← h2', Equiv.symm_apply_apply])
          simp [hne1, hne2]
        · simp [Ne.symm h2']
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _), mul_add]

/-- The `±1` measurement outcome distribution of a Pauli observable `O = P.toMatrix` on a
density matrix `σ` (probability of `+1` is `(1 + Tr(O σ)) / 2`, probability of `-1` is
`(1 - Tr(O σ)) / 2`). -/
noncomputable def pauliMeasurementPMF {l : ℕ} (O : PauliString l)
    (σ : Matrix (Fin l → Bool) (Fin l → Bool) ℂ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    PMF Bool :=
  PMF.ofFintype
    (fun b => ENNReal.ofReal (if b then (1 - (O.toMatrix * σ).trace.re) / 2
      else (1 + (O.toMatrix * σ).trace.re) / 2))
    (by
      have htr : |(O.toMatrix * σ).trace.re| ≤ 1 := by
        have hpm (s : ℝ) (hs : s = 1 ∨ s = -1) :
            ((1 : Matrix (Fin l → Bool) (Fin l → Bool) ℂ) + (s : ℂ) • O.toMatrix).PosSemidef := by
          have hmul : ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • O.toMatrix)) *
              ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • O.toMatrix)) =
              (2 : ℂ)⁻¹ • (1 + (s : ℂ) • O.toMatrix) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
              Matrix.one_mul, Matrix.mul_one, O.toMatrix_mul_self, smul_add, smul_smul]
            rcases hs with rfl | rfl <;>
              simp only [Complex.ofReal_one, Complex.ofReal_neg] <;>
              ext u v <;>
              simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] <;>
              ring
          have hH : ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • O.toMatrix)).IsHermitian := by
            rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
              Matrix.conjTranspose_one, Matrix.conjTranspose_smul, O.toMatrix_isHermitian.eq]
            simp [Complex.conj_ofReal]
          have h2 : ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • O.toMatrix)).PosSemidef := by
            rw [show (2 : ℂ)⁻¹ • (1 + (s : ℂ) • O.toMatrix) =
                ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • O.toMatrix))ᴴ *
                  ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • O.toMatrix)) by rw [hH.eq, hmul]]
            exact Matrix.posSemidef_conjTranspose_mul_self _
          simpa [smul_smul] using h2.smul (by norm_num : (0 : ℂ) ≤ (2 : ℂ))
        have h1 : (0 : ℝ) ≤ 1 + (O.toMatrix * σ).trace.re := by
          have := trace_mul_nonneg_of_posSemidef (hpm 1 (Or.inl rfl)) hσ.posSemidef
          rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
            hσ.trace_eq_one, smul_eq_mul, Complex.ofReal_one, one_mul] at this
          simpa using (Complex.le_def.mp this).1
        have h2 : (0 : ℝ) ≤ 1 - (O.toMatrix * σ).trace.re := by
          have := trace_mul_nonneg_of_posSemidef (hpm (-1) (Or.inr rfl)) hσ.posSemidef
          rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
            hσ.trace_eq_one, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_one,
            neg_one_mul] at this
          simpa [sub_eq_add_neg] using (Complex.le_def.mp this).1
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (by linarith [(abs_le.mp htr).2])
        (by linarith [(abs_le.mp htr).1]), ENNReal.ofReal_eq_one]
      ring)

/-- **Chernoff/Hoeffding bound for repeated Pauli measurement queries**:
averaging `N_q = ⌈48 / η₀² · log(2 / δ₀)⌉ + 1` i.i.d. measurement outcomes estimates
`Tr(O σ)` to within additive error `η₀` with probability at least `1 - δ₀`. -/
theorem pauliMeasurement_chernoff {l : ℕ} (O : PauliString l)
    (σ : Matrix (Fin l → Bool) (Fin l → Bool) ℂ) (hσ : Cslib.Quantum.IsDensityMatrix σ)
    {η₀ δ₀ : ℝ} (hη₀ : 0 < η₀) (hη₀1 : η₀ ≤ 1) (hδ₀0 : 0 < δ₀) (_hδ₀1 : δ₀ ≤ 1) :
    let Nq : ℕ := Nat.ceil (48 / η₀ ^ 2 * Real.log (2 / δ₀)) + 1
    let p := Cslib.Probability.PMF.pi (fun _ : Fin Nq => pauliMeasurementPMF O σ hσ)
    let est (y : Fin Nq → Bool) : ℝ :=
      (Nq : ℝ)⁻¹ * ∑ i : Fin Nq, Cslib.BitString.signVal (y i)
    (p.toOuterMeasure {y | η₀ < |est y - (O.toMatrix * σ).trace.re|}).toReal ≤ δ₀ := by
  intro Nq p est
  set μ := (O.toMatrix * σ).trace.re
  have hμ : |μ| ≤ 1 := by
    have hpm (s : ℝ) (hs : s = 1 ∨ s = -1) :
        ((1 : Matrix (Fin l → Bool) (Fin l → Bool) ℂ) + (s : ℂ) • O.toMatrix).PosSemidef := by
      have hmul : ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • O.toMatrix)) *
          ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • O.toMatrix)) =
          (2 : ℂ)⁻¹ • (1 + (s : ℂ) • O.toMatrix) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
          Matrix.one_mul, Matrix.mul_one, O.toMatrix_mul_self, smul_add, smul_smul]
        rcases hs with rfl | rfl <;>
          simp only [Complex.ofReal_one, Complex.ofReal_neg] <;>
          ext u v <;>
          simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] <;>
          ring
      have hH : ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • O.toMatrix)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
          Matrix.conjTranspose_one, Matrix.conjTranspose_smul, O.toMatrix_isHermitian.eq]
        simp [Complex.conj_ofReal]
      have h2 : ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • O.toMatrix)).PosSemidef := by
        rw [show (2 : ℂ)⁻¹ • (1 + (s : ℂ) • O.toMatrix) =
            ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • O.toMatrix))ᴴ *
              ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • O.toMatrix)) by rw [hH.eq, hmul]]
        exact Matrix.posSemidef_conjTranspose_mul_self _
      simpa [smul_smul] using h2.smul (by norm_num : (0 : ℂ) ≤ (2 : ℂ))
    have h1 : (0 : ℝ) ≤ 1 + μ := by
      have := trace_mul_nonneg_of_posSemidef (hpm 1 (Or.inl rfl)) hσ.posSemidef
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        hσ.trace_eq_one, smul_eq_mul, Complex.ofReal_one, one_mul] at this
      simpa [μ] using (Complex.le_def.mp this).1
    have h2 : (0 : ℝ) ≤ 1 - μ := by
      have := trace_mul_nonneg_of_posSemidef (hpm (-1) (Or.inr rfl)) hσ.posSemidef
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        hσ.trace_eq_one, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_one,
        neg_one_mul] at this
      simpa [μ, sub_eq_add_neg] using (Complex.le_def.mp this).1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let score' : Bool → ℝ := fun b => if b then 1 / 4 else 3 / 4
  have hscore' : ∀ (i : Fin Nq) (b : Bool),
      b ∈ (pauliMeasurementPMF O σ hσ).support → score' b ∈ Set.Icc 0 1 := by
    intro _ b _; cases b <;> norm_num [score']
  have hmean1 : ∑ b : Bool, (pauliMeasurementPMF O σ hσ b).toReal * score' b =
      1 / 2 + μ / 4 := by
    rw [Fintype.sum_bool]
    dsimp only [pauliMeasurementPMF, score']
    simp only [PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true]
    rw [ENNReal.toReal_ofReal (by linarith [(abs_le.mp hμ).2]),
      ENNReal.toReal_ofReal (by linarith [(abs_le.mp hμ).1])]
    dsimp only [μ]
    ring
  set mean' := ∑ _ : Fin Nq, ∑ b : Bool, (pauliMeasurementPMF O σ hσ b).toReal * score' b
  have hmean' : mean' = (Nq : ℝ) * (1 / 2 + μ / 4) := by
    dsimp only [mean']
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hmean1]
  have hNq_pos : (0 : ℝ) < (Nq : ℝ) := by positivity
  have hmean_lb : (Nq : ℝ) / 4 ≤ mean' := by
    rw [hmean']; nlinarith [(abs_le.mp hμ).1]
  have hmean_ub : mean' ≤ (Nq : ℝ) := by
    rw [hmean']; nlinarith [(abs_le.mp hμ).2]
  have hmean_pos : 0 < mean' := by linarith
  set δc : ℝ := (η₀ / 4) * (Nq : ℝ) / mean'
  have hδc0 : 0 ≤ δc := by positivity
  have hδc1 : δc ≤ 1 := by
    dsimp [δc]
    rw [div_le_one hmean_pos]
    nlinarith
  have hchernoff := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_mul
    (fun _ : Fin Nq => pauliMeasurementPMF O σ hσ) (fun _ => score') hscore' hδc0 hδc1
  have hsub : {y : Fin Nq → Bool | η₀ < |est y - μ|} ⊆
      {y : Fin Nq → Bool | δc * mean' ≤ |∑ i : Fin Nq, score' (y i) - mean'|} := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    have hscore_eq : ∀ b : Bool, score' b = 1 / 2 + Cslib.BitString.signVal b / 4 := by
      intro b; cases b <;> norm_num [score']
    have hsum_eq : ∑ i : Fin Nq, score' (y i) - mean' = ((Nq : ℝ) / 4) * (est y - μ) := by
      simp_rw [hscore_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, hmean']
      dsimp [est]
      field_simp [hNq_pos.ne']
      ring
    rw [hsum_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (Nq : ℝ) / 4)]
    have hmul : δc * mean' = (η₀ / 4) * (Nq : ℝ) := div_mul_cancel₀ _ hmean_pos.ne'
    rw [hmul]
    nlinarith
  have hprob : (p.toOuterMeasure {y | η₀ < |est y - μ|}).toReal ≤
      2 * Real.exp (-(δc ^ 2 * mean' / 3)) :=
    (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top p _)
      (p.toOuterMeasure.mono hsub)).trans hchernoff
  refine hprob.trans ?_
  have hNq_ge : 48 / η₀ ^ 2 * Real.log (2 / δ₀) ≤ (Nq : ℝ) := by
    have h1 : 48 / η₀ ^ 2 * Real.log (2 / δ₀) ≤
        (Nat.ceil (48 / η₀ ^ 2 * Real.log (2 / δ₀)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (48 / η₀ ^ 2 * Real.log (2 / δ₀)) : ℝ) ≤ (Nq : ℝ) := by
      dsimp [Nq]; push_cast; linarith
    exact h1.trans h2
  have hexp_ge : Real.log (2 / δ₀) ≤ δc ^ 2 * mean' / 3 := by
    have heq : δc ^ 2 * mean' / 3 = ((η₀ / 4) * (Nq : ℝ)) ^ 2 / (3 * mean') := by
      dsimp [δc]; field_simp [hmean_pos.ne']
    rw [heq]
    calc Real.log (2 / δ₀)
        ≤ η₀ ^ 2 * (Nq : ℝ) / 48 := by
          have h2 : 48 / η₀ ^ 2 * Real.log (2 / δ₀) ≤ (Nq : ℝ) := hNq_ge
          have h3 : 0 < η₀ ^ 2 := sq_pos_of_pos hη₀
          rw [le_div_iff₀ (by norm_num)]
          have h4 := (div_mul_eq_mul_div 48 (η₀ ^ 2) (Real.log (2 / δ₀))) ▸ h2
          have h5 := (div_le_iff₀ h3).mp h4
          linarith
      _ = ((η₀ / 4) * (Nq : ℝ)) ^ 2 / (3 * (Nq : ℝ)) := by
          field_simp [hNq_pos.ne']; ring
      _ ≤ ((η₀ / 4) * (Nq : ℝ)) ^ 2 / (3 * mean') := by
          gcongr
  calc 2 * Real.exp (-(δc ^ 2 * mean' / 3))
      ≤ 2 * Real.exp (-Real.log (2 / δ₀)) := by gcongr
    _ = 2 * (2 / δ₀)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
    _ = δ₀ := by rw [inv_div]; ring

/-- Event probability under `PMF.map` equals preimage probability under the original `PMF`. -/
private theorem pmf_map_toOuterMeasure_toReal {α β : Type*} [Finite α] [Finite β]
    (p : PMF α) (f : α → β) (s : Set β) :
    ((p.map f).toOuterMeasure s).toReal = (p.toOuterMeasure (f ⁻¹' s)).toReal := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  simp_rw [Cslib.Probability.PMF.map_apply_toReal]
  have h1 : ∀ b : β, (if b ∈ s then ∑ a : α, if b = f a then (p a).toReal else 0 else 0) =
      ∑ a : α, if b = f a ∧ b ∈ s then (p a).toReal else 0 := by
    intro b; split_ifs with hb
    · exact Finset.sum_congr rfl fun a _ => by simp [hb]
    · simp [hb]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : f a ∈ s
  · rw [ite_eq_left (Set.mem_preimage.mpr ha)]
    rw [Finset.sum_eq_single (f a) (fun b _ hb => ite_eq_right (fun h => hb h.1)) (by simp)]
    simp [ha]
  · rw [ite_eq_right (fun h => ha (Set.mem_preimage.mp h))]
    exact Finset.sum_eq_zero fun b _ => ite_eq_right (fun (h : b = f a ∧ b ∈ s) => ha (h.1 ▸ h.2))

/-- **Section 4.3 Measurement-Query Learning Lemma (`sections/learning.tex:158-160`)**:
estimating all low-degree Choi Pauli coefficients `{Φ̂_E(P)}_{P ∈ F_k}` to additive error `η`
with probability at least `1 - δ` using `O((|F_k| / (4^l η²)) log(|F_k| / δ))` Pauli
measurement queries to `E`. -/
theorem learn_choi_coeffs_measurement_queries {n l k : ℕ} (E : QuantumChannel n l)
    {η δ : ℝ} (hη : 0 < η) (hη1 : (2 : ℝ) ^ l * η / 2 ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let m := n + l
    let η₀ := (2 : ℝ) ^ l * η / 2
    let δ₀ := δ / (2 * ((lowDegreePaulis m k).card : ℝ))
    let Nq : ℕ := Nat.ceil (48 / η₀ ^ 2 * Real.log (2 / δ₀)) + 1
    let p1 (P : PauliString m) : PMF (Fin Nq → Bool) :=
      Cslib.Probability.PMF.pi (fun _ : Fin Nq =>
        pauliMeasurementPMF (pauliAddEquiv n l P).2 (E (dirtyState n))
          (E.isDensityMatrix_apply (isDensityMatrix_dirtyState n)))
    let p2 (P : PauliString m) : PMF (Fin Nq → Bool) :=
      if hR : (pauliAddEquiv n l P).1 = fun _ => .I then p1 P
      else
        Cslib.Probability.PMF.pi (fun _ : Fin Nq =>
          pauliMeasurementPMF (pauliAddEquiv n l P).2 (E (pauliQueryState (pauliAddEquiv n l P).1))
            (E.isDensityMatrix_apply (isDensityMatrix_pauliQueryState hR)))
    let p_query (P : PauliString m) : PMF ((Fin Nq → Bool) × (Fin Nq → Bool)) :=
      (p1 P).bind fun x => (p2 P).map fun y => (x, y)
    let p_all := Cslib.Probability.PMF.pi p_query
    let est (P : PauliString m) (ω : ∀ _ : PauliString m, (Fin Nq → Bool) × (Fin Nq → Bool)) : ℂ :=
      let avg (y : Fin Nq → Bool) : ℝ := (Nq : ℝ)⁻¹ * ∑ i : Fin Nq, Cslib.BitString.signVal (y i)
      if (pauliAddEquiv n l P).1 = fun _ => .I then
        (((2 : ℝ) ^ l)⁻¹ * avg (ω P).1 : ℝ)
      else
        (((2 : ℝ) ^ l)⁻¹ * (avg (ω P).2 - avg (ω P).1) : ℝ)
    (p_all.toOuterMeasure {ω | ∃ P ∈ lowDegreePaulis m k,
        η < ‖est P ω - pauliCoeff (choiRep E) P‖}).toReal ≤ δ := by
  intro m η₀ δ₀ Nq p1 p2 p_query p_all est
  have hcard_pos : 0 < (lowDegreePaulis m k).card := by
    refine Finset.card_pos.mpr ⟨fun _ => .I, ?_⟩
    rw [mem_lowDegreePaulis_iff, PauliString.degree_eq_card_supp]
    have h0 : PauliString.supp (fun _ : Fin m => SinglePauli.I) = ∅ := by
      ext i; rw [PauliString.mem_supp_iff]; simp
    rw [h0, Finset.card_empty]
    exact Nat.zero_le k
  have hη₀ : 0 < η₀ := by positivity
  have hδ₀0 : 0 < δ₀ := by positivity
  have hδ₀1 : δ₀ ≤ 1 := by
    dsimp [δ₀]
    rw [div_le_one (by positivity)]
    have hcard1 : (1 : ℝ) ≤ ((lowDegreePaulis m k).card : ℝ) := by exact_mod_cast hcard_pos
    linarith
  have hunion :
      (p_all.toOuterMeasure {ω | ∃ P ∈ lowDegreePaulis m k,
          η < ‖est P ω - pauliCoeff (choiRep E) P‖}).toReal ≤
        ∑ P ∈ lowDegreePaulis m k,
          (p_all.toOuterMeasure {ω | η < ‖est P ω - pauliCoeff (choiRep E) P‖}).toReal := by
    simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs with hω
    · rcases hω with ⟨P, hP, hgt⟩
      have hsingle_le := Finset.single_le_sum
        (f := fun Q => if ω ∈ {ω | η < ‖est Q ω - pauliCoeff (choiRep E) Q‖} then
          (p_all ω).toReal else 0)
        (fun Q _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) hP
      simpa [hgt] using hsingle_le
    · exact Finset.sum_nonneg fun Q _ => by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hsingle (P : PauliString m) (_hP : P ∈ lowDegreePaulis m k) :
      (p_all.toOuterMeasure {ω | η < ‖est P ω - pauliCoeff (choiRep E) P‖}).toReal ≤ 2 * δ₀ := by
    set P_in := (pauliAddEquiv n l P).1
    set P_out := (pauliAddEquiv n l P).2
    have hP_eq : P = pauliConcat P_in P_out := by
      rw [← pauliAddEquiv_symm_apply, Equiv.symm_apply_apply]
    have hreal : pauliCoeff (choiRep E) P = ((pauliCoeff (choiRep E) P).re : ℂ) := by
      have h := (mem_choiSpace_iff.mp (choiRep_mem_choiSpace E)).1.isHermitian
      exact (Complex.conj_eq_iff_re.mp (pauliCoeff_hermitian_conj h P)).symm
    let avg (y : Fin Nq → Bool) : ℝ := (Nq : ℝ)⁻¹ * ∑ i : Fin Nq, Cslib.BitString.signVal (y i)
    have hmarg1 : p_all.map (fun ω => (ω P).1) = p1 P := by
      have h1 : (fun ω : ∀ Q : PauliString m, (Fin Nq → Bool) × (Fin Nq → Bool) => (ω P).1) =
          Prod.fst ∘ (fun ω => ω P) := rfl
      rw [h1, ← PMF.map_comp, Cslib.Probability.PMF.pi_map_eval]
      simp only [p_query, PMF.map_bind, PMF.map_comp, Function.comp_def]
      have hconst (a : Fin Nq → Bool) : (p2 P).map (fun _ => a) = PMF.pure a :=
        PMF.bind_const (p2 P) (PMF.pure a)
      simp_rw [hconst]
      exact PMF.bind_pure (p1 P)
    have hmarg2 : p_all.map (fun ω => (ω P).2) = p2 P := by
      have h1 : (fun ω : ∀ Q : PauliString m, (Fin Nq → Bool) × (Fin Nq → Bool) => (ω P).2) =
          Prod.snd ∘ (fun ω => ω P) := rfl
      rw [h1, ← PMF.map_comp, Cslib.Probability.PMF.pi_map_eval]
      simp only [p_query, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
      exact PMF.map_id (p2 P)
    have htr1 : (P_out.toMatrix * E (dirtyState n)).trace.re =
        (2 : ℝ) ^ l * (pauliCoeff (choiRep E) (pauliConcat (fun _ => .I) P_out)).re := by
      have h := trace_obs_channel_maxMixed E P_out
      rw [h]
      have hcast : ((2 : ℂ) ^ l) = (((2 : ℝ) ^ l : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul]
    have h2l : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
    by_cases hR : P_in = fun _ => .I
    · have hP_I : P = pauliConcat (fun _ => .I) P_out := by rw [hP_eq, hR]
      have hsub1 : {ω | η < ‖est P ω - pauliCoeff (choiRep E) P‖} ⊆
          (fun ω => (ω P).1) ⁻¹'
            {y | η₀ < |avg y - (P_out.toMatrix * E (dirtyState n)).trace.re|} := by
        intro ω hω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
        have hest : est P ω = (((2 : ℝ) ^ l)⁻¹ * avg (ω P).1 : ℝ) := by
          dsimp [est]; exact ite_eq_left hR
        rw [hest, hreal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hω
        have hrew : |((2 : ℝ) ^ l)⁻¹ * avg (ω P).1 - (pauliCoeff (choiRep E) P).re| =
            ((2 : ℝ) ^ l)⁻¹ * |avg (ω P).1 - (P_out.toMatrix * E (dirtyState n)).trace.re| := by
          rw [htr1, ← hP_I]
          calc |((2 : ℝ) ^ l)⁻¹ * avg (ω P).1 - (pauliCoeff (choiRep E) P).re|
              = |((2 : ℝ) ^ l)⁻¹ *
                  (avg (ω P).1 - (2 : ℝ) ^ l * (pauliCoeff (choiRep E) P).re)| := by
                congr 1; field_simp [h2l.ne']
            _ = ((2 : ℝ) ^ l)⁻¹ * |_| := by rw [abs_mul, abs_of_pos (inv_pos.mpr h2l)]
        rw [hrew] at hω
        have hlt := (lt_inv_mul_iff₀ h2l).mp hω
        have hpos_prod : 0 < (2 : ℝ) ^ l * η := mul_pos h2l hη
        dsimp [η₀]; linarith
      have hch1 := pauliMeasurement_chernoff P_out (E (dirtyState n))
        (E.isDensityMatrix_apply (isDensityMatrix_dirtyState n)) hη₀ hη1 hδ₀0 hδ₀1
      calc (p_all.toOuterMeasure {ω | η < ‖est P ω - pauliCoeff (choiRep E) P‖}).toReal
          ≤ (p_all.toOuterMeasure ((fun ω => (ω P).1) ⁻¹'
              {y | η₀ < |avg y - (P_out.toMatrix * E (dirtyState n)).trace.re|})).toReal :=
            ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top p_all _)
              (p_all.toOuterMeasure.mono hsub1)
        _ = ((p1 P).toOuterMeasure
              {y | η₀ < |avg y - (P_out.toMatrix * E (dirtyState n)).trace.re|}).toReal := by
            rw [← pmf_map_toOuterMeasure_toReal, hmarg1]
        _ ≤ δ₀ := hch1
        _ ≤ 2 * δ₀ := by linarith
    · have htr2 : (P_out.toMatrix * E (pauliQueryState P_in)).trace.re =
          (2 : ℝ) ^ l * ((pauliCoeff (choiRep E) (pauliConcat (fun _ => .I) P_out)).re +
            (pauliCoeff (choiRep E) P).re) := by
        have h := trace_obs_channel_pauliQuery E hR P_out
        rw [← hP_eq] at h
        rw [h]
        have hcast : ((2 : ℂ) ^ l) = (((2 : ℝ) ^ l : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.re_ofReal_mul, Complex.add_re]
      have hsub2 : {ω | η < ‖est P ω - pauliCoeff (choiRep E) P‖} ⊆
          ((fun ω => (ω P).1) ⁻¹'
            {y | η₀ < |avg y - (P_out.toMatrix * E (dirtyState n)).trace.re|}) ∪
          ((fun ω => (ω P).2) ⁻¹'
            {y | η₀ < |avg y - (P_out.toMatrix * E (pauliQueryState P_in)).trace.re|}) := by
        intro ω hω
        simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
        by_contra hboth
        push Not at hboth
        have hest : est P ω = (((2 : ℝ) ^ l)⁻¹ * (avg (ω P).2 - avg (ω P).1) : ℝ) := by
          dsimp [est]; exact ite_eq_right hR
        rw [hest, hreal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hω
        have hdiff_eq : ((2 : ℝ) ^ l)⁻¹ * (avg (ω P).2 - avg (ω P).1) -
            (pauliCoeff (choiRep E) P).re =
            ((2 : ℝ) ^ l)⁻¹ * ((avg (ω P).2 -
              (P_out.toMatrix * E (pauliQueryState P_in)).trace.re) -
              (avg (ω P).1 - (P_out.toMatrix * E (dirtyState n)).trace.re)) := by
          rw [htr1, htr2]; field_simp [h2l.ne']; ring
        rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr h2l)] at hω
        have htri : |((avg (ω P).2 - (P_out.toMatrix * E (pauliQueryState P_in)).trace.re) -
            (avg (ω P).1 - (P_out.toMatrix * E (dirtyState n)).trace.re))| ≤
            |avg (ω P).2 - (P_out.toMatrix * E (pauliQueryState P_in)).trace.re| +
            |avg (ω P).1 - (P_out.toMatrix * E (dirtyState n)).trace.re| :=
          abs_sub _ _
        have hlt := (lt_inv_mul_iff₀ h2l).mp hω
        dsimp [η₀] at hboth
        linarith
      have hch1 := pauliMeasurement_chernoff P_out (E (dirtyState n))
        (E.isDensityMatrix_apply (isDensityMatrix_dirtyState n)) hη₀ hη1 hδ₀0 hδ₀1
      have hch2 := pauliMeasurement_chernoff P_out (E (pauliQueryState P_in))
        (E.isDensityMatrix_apply (isDensityMatrix_pauliQueryState hR)) hη₀ hη1 hδ₀0 hδ₀1
      have hp2_eq : p2 P = Cslib.Probability.PMF.pi (fun _ : Fin Nq =>
          pauliMeasurementPMF P_out (E (pauliQueryState P_in))
            (E.isDensityMatrix_apply (isDensityMatrix_pauliQueryState hR))) := by
        dsimp [p2]
        exact dite_eq_right hR
      have hunion2 : ∀ (A B : Set (∀ _ : PauliString m, (Fin Nq → Bool) × (Fin Nq → Bool))),
          (p_all.toOuterMeasure (A ∪ B)).toReal ≤
            (p_all.toOuterMeasure A).toReal + (p_all.toOuterMeasure B).toReal := by
        intro A B
        simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;>
          simp [hA, hB, ENNReal.toReal_nonneg]
      calc (p_all.toOuterMeasure {ω | η < ‖est P ω - pauliCoeff (choiRep E) P‖}).toReal
          ≤ (p_all.toOuterMeasure
              (((fun ω => (ω P).1) ⁻¹'
                {y | η₀ < |avg y - (P_out.toMatrix * E (dirtyState n)).trace.re|}) ∪
               ((fun ω => (ω P).2) ⁻¹'
                {y | η₀ < |avg y -
                  (P_out.toMatrix * E (pauliQueryState P_in)).trace.re|}))).toReal :=
            ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top p_all _)
              (p_all.toOuterMeasure.mono hsub2)
        _ ≤ (p_all.toOuterMeasure ((fun ω => (ω P).1) ⁻¹'
              {y | η₀ < |avg y - (P_out.toMatrix * E (dirtyState n)).trace.re|})).toReal +
            (p_all.toOuterMeasure ((fun ω => (ω P).2) ⁻¹'
              {y | η₀ < |avg y -
                (P_out.toMatrix * E (pauliQueryState P_in)).trace.re|})).toReal :=
            hunion2 _ _
        _ = ((p1 P).toOuterMeasure
              {y | η₀ < |avg y - (P_out.toMatrix * E (dirtyState n)).trace.re|}).toReal +
            ((p2 P).toOuterMeasure
              {y | η₀ < |avg y -
                (P_out.toMatrix * E (pauliQueryState P_in)).trace.re|}).toReal := by
            rw [← pmf_map_toOuterMeasure_toReal, hmarg1, ← pmf_map_toOuterMeasure_toReal, hmarg2]
        _ ≤ δ₀ + δ₀ := by rw [hp2_eq]; exact add_le_add hch1 hch2
        _ = 2 * δ₀ := by ring
  calc (p_all.toOuterMeasure {ω | ∃ P ∈ lowDegreePaulis m k,
          η < ‖est P ω - pauliCoeff (choiRep E) P‖}).toReal
      ≤ ∑ P ∈ lowDegreePaulis m k,
          (p_all.toOuterMeasure {ω | η < ‖est P ω - pauliCoeff (choiRep E) P‖}).toReal := hunion
    _ ≤ ∑ _P ∈ lowDegreePaulis m k, 2 * δ₀ := Finset.sum_le_sum hsingle
    _ = δ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        dsimp [δ₀]
        have hcard_ne : ((lowDegreePaulis m k).card : ℝ) ≠ 0 := by positivity
        field_simp [hcard_ne]

end Papers.arxiv_2311_09631
