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

public import Papers.arxiv_2305_15398.LearningPrimitives
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bad-Generator Discovery & Exact Pauli Expectation Estimation

This module formalizes Stages 2 and 3 of Algorithm 1 and Stage 2 of Algorithm 2 from Leone,
Oliviero, and Hamma, *Learning $t$-doped stabilizer states* (`arXiv:2305.15398`):
- Bad-generator discovery probabilities $\pi_l$ (Section 3, Eqs. (289), (293), L298; Appendix C.3,
  Eqs. (427), (431)) and the Euler–Mascheroni expected sample complexity bound
  $\sum_{l=0}^{k-1} \pi_l^{-1} \le 2^t h_{\min}^{-2}(\gamma + \ln(k + 1)) \le 3(t + 1) 2^{5t}$,
- Hoeffding-plus-rounding exact Pauli expectation estimation (`pauliEmpiricalMean`,
  `pauliEstimate`, `prob_pauliEstimate_ne_le`) over
  `Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le`,
- Fixed-budget Stage-2 miss lower bound (`magicPrefixState`,
  `fixed_budget_xi_sample_miss_lower_bound`) on $(T|+\rangle)^{\otimes t} \otimes
  |0\rangle^{\otimes (n - t)}$, showing exact miss probability $(1 - 2^{-2t})^N$.
-/

public section

namespace Papers.arxiv_2305_15398

open Matrix Finset Cslib.Quantum Cslib.BitString Cslib.Probability.PMF
open scoped ComplexOrder

/-! ### Bad-Generator Discovery Probabilities & Expected Sample Bound (Eqs. (289), (293), (427),
  (431), L298) -/

/-- Probability $\pi_l$ that a draw from $\Xi_\psi$ lands outside the first $l + 1$ cosets
$G_\psi \cup h_1 G_\psi \cup \dots \cup h_l G_\psi$ (Section 3, Eq. (289)). -/
noncomputable def CosetDecomp.missingCosetProb {n : ℕ} {ψ : Qubits n} {hψ : ‖ψ‖ = 1}
    (cd : CosetDecomp ψ hψ) (l : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (cd.numBad + 1) ↦ l < i.1), (cd.cosetDist i).toReal

/-- **Appendix C.3, Eq. (427)**: unit purity decomposition across cosets $0, \dots, l$ and
$l + 1, \dots, k$. -/
theorem CosetDecomp.unit_purity_coset_sum {n : ℕ} {ψ : Qubits n} {hψ : ‖ψ‖ = 1}
    (cd : CosetDecomp ψ hψ) (l : ℕ) :
    (Nat.card (stabilizerGroup ψ hψ) : ℝ) / (2 : ℝ) ^ n *
      (1 +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (cd.numBad + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ l),
          (pauliExpect ψ (cd.rep i)) ^ 2) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (cd.numBad + 1) ↦ l < i.1),
          (pauliExpect ψ (cd.rep i)) ^ 2)) = 1 := by
  have hsum1 : ∑ i : Fin (cd.numBad + 1), (cd.cosetDist i).toReal = 1 := by
    have hts := PMF.tsum_coe cd.cosetDist
    rw [tsum_fintype] at hts
    have htr := congrArg ENNReal.toReal hts
    rwa [ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at htr
  have h0 : (pauliExpect ψ (cd.rep 0)) ^ 2 = 1 := by rw [cd.rep_zero, pauliExpect_zero hψ, one_pow]
  have hsplit : ∑ i : Fin (cd.numBad + 1), (pauliExpect ψ (cd.rep i)) ^ 2 =
      1 +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (cd.numBad + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ l),
        (pauliExpect ψ (cd.rep i)) ^ 2) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (cd.numBad + 1) ↦ l < i.1),
        (pauliExpect ψ (cd.rep i)) ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (cd.numBad + 1) ↦ i.1 ≤ l)]
    have hnot : Finset.univ.filter (fun i : Fin (cd.numBad + 1) ↦ ¬i.1 ≤ l) =
        Finset.univ.filter (fun i : Fin (cd.numBad + 1) ↦ l < i.1) := by
      ext i; simp [not_le]
    rw [hnot]
    congr 1
    have h0mem : (0 : Fin (cd.numBad + 1)) ∈
        Finset.univ.filter (fun i : Fin (cd.numBad + 1) ↦ i.1 ≤ l) := by simp
    rw [← Finset.add_sum_erase _ _ h0mem, h0]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext i
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hle⟩
      have hpos : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.mpr (fun h ↦ hne (Fin.ext h))
      exact ⟨hpos, hle⟩
    · rintro ⟨hpos, hle⟩
      exact ⟨fun h ↦ by subst h; simp at hpos, hle⟩
  rw [← hsplit, ← hsum1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cd.cosetDist_toReal]
  ring

/-- **Section 3, Eq. (289)**:
$\pi_l = 1 - \frac{|G_\psi|}{2^n}\left(1 + \sum_{i=1}^l \mathrm{tr}(h_i \psi)^2\right)$. -/
theorem CosetDecomp.missingCosetProb_eq_one_sub {n : ℕ} {ψ : Qubits n} {hψ : ‖ψ‖ = 1}
    (cd : CosetDecomp ψ hψ) (l : ℕ) :
    cd.missingCosetProb l =
      1 - (Nat.card (stabilizerGroup ψ hψ) : ℝ) / (2 : ℝ) ^ n *
        (1 + ∑ i ∈ Finset.univ.filter (fun i : Fin (cd.numBad + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ l),
          (pauliExpect ψ (cd.rep i)) ^ 2) := by
  have hp := cd.unit_purity_coset_sum l
  have hm : cd.missingCosetProb l =
      (Nat.card (stabilizerGroup ψ hψ) : ℝ) / (2 : ℝ) ^ n *
        ∑ i ∈ Finset.univ.filter (fun i : Fin (cd.numBad + 1) ↦ l < i.1),
          (pauliExpect ψ (cd.rep i)) ^ 2 := by
    rw [missingCosetProb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cd.cosetDist_toReal]; ring
  linarith

/-- **Section 3, Eq. (293) & Appendix C.3, Eq. (431)**:
$\pi_l \ge \frac{|G_\psi|}{2^n} (k - l) h_{\min}^2$. -/
theorem CosetDecomp.missingCosetProb_ge {n : ℕ} {ψ : Qubits n} {hψ : ‖ψ‖ = 1}
    (cd : CosetDecomp ψ hψ) (l : ℕ) {hmin : ℝ} (hhmin_nn : 0 ≤ hmin)
    (hhmin : ∀ i : Fin (cd.numBad + 1), i.1 ≠ 0 → hmin ≤ |pauliExpect ψ (cd.rep i)|) :
    (Nat.card (stabilizerGroup ψ hψ) : ℝ) / (2 : ℝ) ^ n * ((cd.numBad - l : ℕ) : ℝ) * hmin ^ 2 ≤
      cd.missingCosetProb l := by
  have hm : cd.missingCosetProb l =
      (Nat.card (stabilizerGroup ψ hψ) : ℝ) / (2 : ℝ) ^ n *
        ∑ i ∈ Finset.univ.filter (fun i : Fin (cd.numBad + 1) ↦ l < i.1),
          (pauliExpect ψ (cd.rep i)) ^ 2 := by
    rw [missingCosetProb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cd.cosetDist_toReal]; ring
  rw [hm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcard : (Finset.univ.filter (fun i : Fin (cd.numBad + 1) ↦ l < i.1)).card =
      cd.numBad - l := by
    have hbij : (Finset.univ.filter (fun i : Fin (cd.numBad + 1) ↦ l < i.1)).card =
        (Finset.range (cd.numBad - l)).card := by
      refine Finset.card_bij (fun i _ ↦ i.1 - (l + 1)) ?_ ?_ ?_
      · intro i hi
        have hlt := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_range]; omega
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        exact Fin.ext (by omega)
      · intro r hr
        rw [Finset.mem_range] at hr
        refine ⟨⟨l + 1 + r, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          by dsimp only; omega⟩
    simpa using hbij
  calc ((cd.numBad - l : ℕ) : ℝ) * hmin ^ 2
      = ∑ _i ∈ Finset.univ.filter (fun i : Fin (cd.numBad + 1) ↦ l < i.1), hmin ^ 2 := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (cd.numBad + 1) ↦ l < i.1),
          (pauliExpect ψ (cd.rep i)) ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hne : i.1 ≠ 0 := by have := (Finset.mem_filter.mp hi).2; omega
        rw [← sq_abs (pauliExpect ψ (cd.rep i))]
        exact pow_le_pow_left₀ hhmin_nn (hhmin i hne) 2

/-- Harmonic-number upper bound $H_k \le \gamma + \ln(k + 1)$ via Mathlib's
`Real.eulerMascheroniSeq_lt_eulerMascheroniConstant`. -/
theorem harmonic_le_eulerMascheroni_add_log (k : ℕ) :
    (∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ)⁻¹) ≤
      Real.eulerMascheroniConstant + Real.log ((k + 1 : ℕ) : ℝ) := by
  have hlt := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant k
  have hdef : Real.eulerMascheroniSeq k =
      (∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ)⁻¹) - Real.log ((k + 1 : ℕ) : ℝ) := by
    unfold Real.eulerMascheroniSeq
    congr 1
    · rw [harmonic]; push_cast; rfl
    · push_cast; rfl
  linarith

/-- **Section 3 (L298–300) Expected Bad-Generator Sample Bound**:
for any $t$-doped stabilizer state $\psi_t$ and any coset decomposition `cd`, the expected number
of $\Xi_{\psi_t}$-samples to discover all $k$ bad generators satisfies
$\sum_{l=0}^{k-1} \pi_l^{-1} \le 2^t h_{\min}^{-2} (\gamma + \ln(k + 1)) \le 3 (t + 1) 2^{5t}$
(using our sharp $h_{\min} \ge 2^{-3t/2}$ so $2^t h_{\min}^{-2} \le 2^{4t}$). -/
theorem CosetDecomp.sum_inv_missingCosetProb_le {n t : ℕ} {ψ : Qubits n}
    (hψ_t : IsTDopedState t ψ) (cd : CosetDecomp ψ (norm_of_isTDopedState hψ_t)) :
    ∑ l ∈ Finset.range cd.numBad, (cd.missingCosetProb l)⁻¹ ≤
      (2 : ℝ) ^ (4 * t) * (Real.eulerMascheroniConstant + Real.log ((cd.numBad + 1 : ℕ) : ℝ)) ∧
    ∑ l ∈ Finset.range cd.numBad, (cd.missingCosetProb l)⁻¹ ≤
      3 * ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (5 * t) := by
  have hψ := norm_of_isTDopedState hψ_t
  set hmin : ℝ := (Real.sqrt 2 ^ (3 * t))⁻¹
  have hhmin_pos : 0 < hmin := by positivity
  have hhmin : ∀ i : Fin (cd.numBad + 1), i.1 ≠ 0 → hmin ≤ |pauliExpect ψ (cd.rep i)| :=
    fun i _ ↦ abs_pauliExpect_ge_sharp hψ_t (mem_pauliSupport_iff.mp (cd.rep_mem_support i))
  have hG_ge : ((2 : ℝ) ^ t)⁻¹ ≤ (Nat.card (stabilizerGroup ψ hψ) : ℝ) / (2 : ℝ) ^ n := by
    have hb := (card_stabilizerGroup_bounds_of_isTDoped hψ_t).1
    rw [div_le_iff₀ (by positivity)] at hb
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hmin_sq : hmin ^ 2 = ((2 : ℝ) ^ (3 * t))⁻¹ := by
    dsimp only [hmin]
    rw [inv_pow, ← pow_mul, mul_comm (3 * t) 2, pow_mul, Real.sq_sqrt (by norm_num)]
  have hstep1 : ∑ l ∈ Finset.range cd.numBad, (cd.missingCosetProb l)⁻¹ ≤
      (2 : ℝ) ^ (4 * t) *
        (Real.eulerMascheroniConstant + Real.log ((cd.numBad + 1 : ℕ) : ℝ)) := by
    have hterm : ∀ l ∈ Finset.range cd.numBad,
        (cd.missingCosetProb l)⁻¹ ≤ (2 : ℝ) ^ (4 * t) * ((cd.numBad - l : ℕ) : ℝ)⁻¹ := by
      intro l hl
      rw [Finset.mem_range] at hl
      have hpos_kl : (0 : ℝ) < ((cd.numBad - l : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hge := cd.missingCosetProb_ge l hhmin_pos.le hhmin
      have hge2 : ((2 : ℝ) ^ (4 * t))⁻¹ * ((cd.numBad - l : ℕ) : ℝ) ≤ cd.missingCosetProb l := by
        have h4 : ((2 : ℝ) ^ (4 * t))⁻¹ = ((2 : ℝ) ^ t)⁻¹ * ((2 : ℝ) ^ (3 * t))⁻¹ := by
          rw [← mul_inv, ← pow_add]; congr 2; omega
        calc ((2 : ℝ) ^ (4 * t))⁻¹ * ((cd.numBad - l : ℕ) : ℝ)
            = ((2 : ℝ) ^ t)⁻¹ * ((cd.numBad - l : ℕ) : ℝ) * hmin ^ 2 := by rw [h4, hmin_sq]; ring
          _ ≤ (Nat.card (stabilizerGroup ψ hψ) : ℝ) / (2 : ℝ) ^ n *
                ((cd.numBad - l : ℕ) : ℝ) * hmin ^ 2 := by gcongr
          _ ≤ cd.missingCosetProb l := hge
      have hinv := (inv_le_inv₀ (lt_of_lt_of_le (by positivity) hge2) (by positivity)).mpr hge2
      simpa [mul_inv, inv_inv, mul_comm] using hinv
    have hrev : ∑ l ∈ Finset.range cd.numBad, ((cd.numBad - l : ℕ) : ℝ)⁻¹ =
        ∑ j ∈ Finset.range cd.numBad, ((j + 1 : ℕ) : ℝ)⁻¹ := by
      refine Finset.sum_nbij (fun l ↦ cd.numBad - 1 - l) ?_ ?_ ?_ ?_
      · intro l hl; rw [Finset.mem_range] at hl ⊢; omega
      · intro l₁ hl₁ l₂ hl₂ h
        rw [Finset.mem_coe, Finset.mem_range] at hl₁ hl₂; dsimp only at h; omega
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨cd.numBad - 1 - j, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro l hl
        rw [Finset.mem_range] at hl
        congr 2; omega
    calc ∑ l ∈ Finset.range cd.numBad, (cd.missingCosetProb l)⁻¹
        ≤ ∑ l ∈ Finset.range cd.numBad, (2 : ℝ) ^ (4 * t) * ((cd.numBad - l : ℕ) : ℝ)⁻¹ :=
          Finset.sum_le_sum hterm
      _ = (2 : ℝ) ^ (4 * t) * ∑ l ∈ Finset.range cd.numBad, ((cd.numBad - l : ℕ) : ℝ)⁻¹ := by
          rw [← Finset.mul_sum]
      _ = (2 : ℝ) ^ (4 * t) * ∑ j ∈ Finset.range cd.numBad, ((j + 1 : ℕ) : ℝ)⁻¹ := by rw [hrev]
      _ ≤ (2 : ℝ) ^ (4 * t) *
            (Real.eulerMascheroniConstant + Real.log ((cd.numBad + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_le_eulerMascheroni_add_log cd.numBad) (by positivity)
  refine ⟨hstep1, hstep1.trans ?_⟩
  have hk_le : cd.numBad + 1 ≤ 4 ^ t := by
    have := cd.numBad_le_of_isTDoped hψ_t
    have h4 : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by norm_num)
    omega
  have hlog : Real.log ((cd.numBad + 1 : ℕ) : ℝ) ≤ 2 * (t : ℝ) := by
    have h1 : ((cd.numBad + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ t := by exact_mod_cast hk_le
    calc Real.log ((cd.numBad + 1 : ℕ) : ℝ)
        ≤ Real.log ((4 : ℝ) ^ t) := Real.log_le_log (by positivity) h1
      _ = (t : ℝ) * Real.log 4 := Real.log_pow 4 t
      _ = 2 * (t : ℝ) * Real.log 2 := by
          have : (4 : ℝ) = 2 ^ 2 := by norm_num
          rw [this, Real.log_pow]; ring
      _ ≤ 2 * (t : ℝ) * 1 := by
          have hlog2 : Real.log 2 ≤ 1 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            linarith [Real.add_one_le_exp (1 : ℝ)]
          gcongr
      _ = 2 * (t : ℝ) := mul_one _
  have hγ : Real.eulerMascheroniConstant < 1 := by
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have h4le5 : (2 : ℝ) ^ (4 * t) ≤ (2 : ℝ) ^ (5 * t) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  calc (2 : ℝ) ^ (4 * t) * (Real.eulerMascheroniConstant + Real.log ((cd.numBad + 1 : ℕ) : ℝ))
      ≤ (2 : ℝ) ^ (4 * t) * (1 + 2 * (t : ℝ)) := by gcongr
    _ ≤ (2 : ℝ) ^ (5 * t) * (3 * ((t + 1 : ℕ) : ℝ)) := by
        have hle3 : 1 + 2 * (t : ℝ) ≤ 3 * ((t + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact mul_le_mul h4le5 hle3 (by positivity) (by positivity)
    _ = 3 * ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (5 * t) := by ring

/-! ### Hoeffding Exact Expectation Estimation (Section 3, L298; Section 5, L343) -/

/-- Empirical average $\hat{\mu} = \frac{1}{M} \sum_{j=1}^M s_j$ of `M` Pauli measurement shots. -/
noncomputable def pauliEmpiricalMean {M : ℕ} (shots : Fin M → Bool) : ℝ :=
  (∑ j : Fin M, outcomeSign (shots j)) / (M : ℝ)

/-- Rounded expectation estimate obtained by projecting the empirical average onto the canonical
$\mathbb{Z}[\sqrt{2}]$ grid `zSqrtTwoGrid t` (independent of the unknown state $|\psi_t\rangle$). -/
noncomputable def pauliEstimate (t : ℕ) {M : ℕ} (shots : Fin M → Bool) : ℝ :=
  roundToGrid t (pauliEmpiricalMean shots)

/-- **Exact Pauli expectation recovery via Hoeffding + finite-resolution rounding**:
for any $t$-doped stabilizer state $\psi_t$, any Pauli $P \in \mathbb{P}_n$, and any $M \in
\mathbb{N}$,
$\Pr(\mathrm{pauliEstimate}\; t\; \text{shots} \neq \mathrm{tr}(P\psi_t))
\le 2 \exp\left(-\frac{M}{32 \cdot 2^{3t}}\right)$. -/
theorem prob_pauliEstimate_ne_le {n t M : ℕ} {ψ : Qubits n} (hψ_t : IsTDopedState t ψ)
    (p : PauliLabel n) :
    ((Cslib.Probability.PMF.pi
      (fun _ : Fin M ↦ pauliMeasurePMF ψ (norm_of_isTDopedState hψ_t) p)).toOuterMeasure
      { shots : Fin M → Bool | pauliEstimate t shots ≠ pauliExpect ψ p }).toReal ≤
      2 * Real.exp (-(M : ℝ) / (32 * (2 : ℝ) ^ (3 * t))) := by
  have hψ := norm_of_isTDopedState hψ_t
  set γ : ℝ := (4 * Real.sqrt 2 ^ (3 * t))⁻¹
  have hsub : { shots : Fin M → Bool | pauliEstimate t shots ≠ pauliExpect ψ p } ⊆
      { shots : Fin M → Bool |
        γ ≤ |(∑ j : Fin M, outcomeSign (shots j)) / (M : ℝ) -
          ∑ b : Bool, (pauliMeasurePMF ψ hψ p b).toReal * outcomeSign b| } := by
    intro shots hne
    rw [Set.mem_ofPred_eq, pauliMeasurePMF_mean]
    by_contra hlt
    push Not at hlt
    exact hne (roundToGrid_eq_of_dist_lt (pauliExpect_mem_zSqrtTwoGrid hψ_t p) hlt)
  have hhoef := Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le (m := M)
    (pauliMeasurePMF ψ hψ p) outcomeSign (fun b ↦ le_of_eq (abs_outcomeSign b))
    (by positivity : 0 ≤ γ)
  have hle := ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦
    pauliMeasurePMF ψ hψ p)).toOuterMeasure.mono hsub).trans hhoef
  have htoR : ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦ pauliMeasurePMF ψ hψ p)).toOuterMeasure
      { shots | pauliEstimate t shots ≠ pauliExpect ψ p }).toReal ≤
      2 * Real.exp (-((M : ℝ) * γ ^ 2) / 2) := by
    rw [← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-((M : ℝ) * γ ^ 2) / 2))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  refine htoR.trans_eq ?_
  congr 2
  have hγ2 : γ ^ 2 = (16 * (2 : ℝ) ^ (3 * t))⁻¹ := by
    dsimp only [γ]
    rw [inv_pow, mul_pow, ← pow_mul, mul_comm (3 * t) 2, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hγ2]
  have h2ne : (2 : ℝ) ^ (3 * t) ≠ 0 := by positivity
  field_simp [h2ne]
  ring

/-! ### Fixed-Budget Stage-2 Miss Lower Bound (Section 3, L298–300 Formalization Note) -/

/-- Complement probability formula for finite-support PMFs:
$\mu(E^c) = 1 - \mu(E)$. -/
theorem pmf_toOuterMeasure_compl_toReal {α : Type*} [Finite α] (μ : PMF α) (E : Set α) :
    (μ.toOuterMeasure Eᶜ).toReal = 1 - (μ.toOuterMeasure E).toReal := by
  classical
  let : Fintype α := Fintype.ofFinite α
  have hts : ∑ a : α, (μ a).toReal = 1 := by
    have h := PMF.tsum_coe μ
    rw [tsum_fintype] at h
    have ht := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at ht
  have hadd : (μ.toOuterMeasure Eᶜ).toReal + (μ.toOuterMeasure E).toReal = 1 := by
    simp only [PMF.toOuterMeasure_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun _ _ ↦ by
      unfold Set.indicator; split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top),
      ENNReal.toReal_sum (fun _ _ ↦ by
      unfold Set.indicator; split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top), ← Finset.sum_add_distrib, ← hts]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∈ E
    · simp [Set.indicator_of_mem ha, Set.indicator_of_notMem (show a ∉ Eᶜ from by simpa using ha)]
    · simp [Set.indicator_of_notMem ha, Set.indicator_of_mem (show a ∈ Eᶜ from ha)]
  linarith

/-- The tensor-product $t$-doped stabilizer state
$(T|+\rangle)^{\otimes t} \otimes |0\rangle^{\otimes (n - t)}$ for $t \le n$. -/
noncomputable def magicPrefixState (n t : ℕ) : Qubits n :=
  WithLp.toLp 2 fun x : Fin n → Bool ↦
    if ∀ i : Fin n, t ≤ i.1 → x i = false then
      ∏ i : Fin n,
        if i.1 < t then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (if x i then Complex.exp (Complex.I * (Real.pi / 4)) else 1)
        else 1
    else 0

/-- **Fixed-Budget Stage-2 Miss Lower Bound (Formalization Note on Section 3, L298–300)**:
on the $t$-doped stabilizer state $|\psi_{n,t}\rangle = (T|+\rangle)^{\otimes t} \otimes
|0\rangle^{\otimes (n - t)}$ ($1 \le t \le n$), the bad coset $X^{\otimes t} \otimes
I^{\otimes (n-t)} + G_{\psi_{n,t}}$ has total $\Xi$-probability mass exactly $2^{-2t}$, so any
fixed non-adaptive budget of $N$ i.i.d. $\Xi$-samples misses it with exact probability
$(1 - 2^{-2t})^N$. -/
theorem fixed_budget_xi_sample_miss_lower_bound {n t N : ℕ} (ht_pos : 1 ≤ t) (ht : t ≤ n) :
    let ψ : Qubits n := magicPrefixState n t
    ∃ hψ : ‖ψ‖ = 1,
      IsTDopedState t ψ ∧
      let pBad : PauliLabel n := (fun i : Fin n ↦ if i.1 < t then 1 else 0, 0)
      pBad ∈ pauliSupport ψ ∧
      pBad ∉ stabilizerGroup ψ hψ ∧
      (∑ p ∈ stabilizerCoset ψ hψ pBad, (charDist ψ hψ p).toReal = ((2 : ℝ) ^ (2 * t))⁻¹) ∧
      ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ charDist ψ hψ)).toOuterMeasure
        { ω : Fin N → PauliLabel n | ∀ j : Fin N, ω j ∉ stabilizerCoset ψ hψ pBad }).toReal =
        (1 - ((2 : ℝ) ^ (2 * t))⁻¹) ^ N := by
  classical
  -- Build `magicPrefixState n t` inductively as a `t`-doped state by applying `T_k H_k` (`k < t`).
  have hbuild : ∀ k : ℕ, k ≤ n → IsTDopedState k (magicPrefixState n k) := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨1, .clifford 1, ?_⟩
        rw [unitaryEquiv_one]
        apply WithLp.ofLp_injective 2; ext x
        simp only [magicPrefixState, WithLp.ofLp_toLp, ket_apply, Nat.zero_le, true_imp_iff,
          Nat.not_lt_zero, ↓reduceIte, Finset.prod_const_one]
        by_cases hx : x = 0
        · subst hx
          have h0 : ∀ i : Fin n, (0 : Fin n → Bool) i = false := fun _ ↦ rfl
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
        · have hnot : ¬(∀ i : Fin n, x i = false) := fun hall ↦ hx (funext hall)
          rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot),
            ite_eq_right_iff.mpr (fun hp ↦ absurd hp hx)]
    | succ k ih =>
        intro hk
        have hk' : k ≤ n := Nat.le_of_succ_le hk
        obtain ⟨U, hU, hUeq⟩ := ih hk'
        let q : Fin n := ⟨k, hk⟩
        have hstep : magicPrefixState n (k + 1) =
            unitaryEquiv (placedPhaseT q)
              (unitaryEquiv (placedHadamard q).1 (magicPrefixState n k)) := by
          apply WithLp.ofLp_injective 2; ext x
          simp only [unitaryEquiv_apply, mulVec, dotProduct]
          rw [Finset.sum_eq_single x]
          · rw [placedPhaseT_apply]
            simp only [↓reduceIte]
            let x0 : Fin n → Bool := Function.update x q false
            have hsumH : ∑ z : Fin n → Bool,
                ((placedHadamard q).1 : Matrix _ _ ℂ) x z * (magicPrefixState n k).ofLp z =
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (magicPrefixState n k).ofLp x0 := by
              rw [Finset.sum_eq_single x0]
              · rw [placedHadamard_val, hadamardUnitary_apply]
                have hdiff : ∀ j : Fin n, j ≠ q → x j = x0 j := fun j hj ↦ by simp [x0, hj]
                rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hdiff hn)]
                simp [x0]
              · intro z _ hz
                by_cases hrest : ∀ j : Fin n, j ≠ q → x j = z j
                · have hzq : z q = true := by
                    cases h : z q
                    · exfalso; apply hz; ext j
                      by_cases hj : j = q
                      · subst hj; simp [x0, h]
                      · simp [x0, hj, (hrest j hj).symm]
                    · rfl
                  have h0z : (magicPrefixState n k).ofLp z = 0 := by
                    simp only [magicPrefixState, WithLp.ofLp_toLp]
                    have hnot : ¬(∀ i : Fin n, k ≤ i.1 → z i = false) := fun hall ↦ by
                      have := hall q (le_refl k); rw [hzq] at this; exact Bool.noConfusion this
                    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot)]
                  rw [h0z, mul_zero]
                · rw [placedHadamard_val, hadamardUnitary_apply,
                    ite_eq_right_iff.mpr (fun hp ↦ absurd hp hrest), zero_mul]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsumH]
            simp only [magicPrefixState, WithLp.ofLp_toLp]
            by_cases htail : ∀ i : Fin n, k + 1 ≤ i.1 → x i = false
            · have htail0 : ∀ i : Fin n, k ≤ i.1 → x0 i = false := fun i hi ↦ by
                by_cases hiq : i = q
                · subst hiq; simp [x0]
                · have hgt : k + 1 ≤ i.1 := by
                    have hne : i.1 ≠ k := fun h ↦ hiq (Fin.ext h); omega
                  simp [x0, hiq, htail i hgt]
              rw [ite_eq_left_iff.mpr (fun hn ↦ absurd htail hn),
                ite_eq_left_iff.mpr (fun hn ↦ absurd htail0 hn)]
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
              have hqlt : q.1 < k + 1 := Nat.lt_succ_self k
              simp only [hqlt, ↓reduceIte]
              have herase : ∏ i ∈ Finset.univ.erase q,
                    (if i.1 < k + 1 then
                      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                        (if x i then Complex.exp (Complex.I * (Real.pi / 4)) else 1)
                    else 1) =
                  ∏ i : Fin n,
                    (if i.1 < k then
                      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                        (if x0 i then Complex.exp (Complex.I * (Real.pi / 4)) else 1)
                    else 1) := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
                have hqnot : ¬(q.1 < k) := Nat.lt_irrefl k
                simp only [hqnot, ↓reduceIte, one_mul]
                refine Finset.prod_congr rfl fun i hi ↦ ?_
                have hiq : i ≠ q := (Finset.mem_erase.mp hi).1
                have hne : i.1 ≠ k := fun h ↦ hiq (Fin.ext h)
                have hiff : i.1 < k + 1 ↔ i.1 < k := by omega
                by_cases hilt : i.1 < k
                · simp [hilt, hiff.mpr hilt, x0, hiq]
                · simp [hilt, show ¬(i.1 < k + 1) from mt hiff.mp hilt]
              rw [herase]
              cases x q <;> simp
              ring
            · have hnot0 : ¬(∀ i : Fin n, k ≤ i.1 → x0 i = false) := fun hall ↦ by
                apply htail; intro i hi
                have hiq : i ≠ q := fun h ↦ by subst h; dsimp only [q] at hi; omega
                have := hall i (by omega)
                simpa [x0, hiq] using this
              rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp htail),
                ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot0), mul_zero, mul_zero]
          · intro z _ hz; rw [placedPhaseT_apply]; simp [Ne.symm hz]
          · intro h; exact absurd (Finset.mem_univ _) h
        refine ⟨placedPhaseT q * ((placedHadamard q).1 * U),
          .mul_phaseT q (.mul_clifford (placedHadamard q) hU), ?_⟩
        rw [unitaryEquiv_mul, unitaryEquiv_mul, ← hUeq, hstep]
  have hT : IsTDopedState t (magicPrefixState n t) := hbuild t ht
  have hψ : ‖magicPrefixState n t‖ = 1 := norm_of_isTDopedState hT
  -- Compute exact `pauliExpect (magicPrefixState n t) p` for every Pauli `p`.
  have hexp : ∀ p : PauliLabel n,
      pauliExpect (magicPrefixState n t) p =
        (if ∀ i : Fin n, t ≤ i.1 → p.1 i = 0 then
          ∏ i : Fin n,
            if i.1 < t then
              if p.1 i = 0 then (if p.2 i = 0 then 1 else 0) else (Real.sqrt 2)⁻¹
            else 1
        else 0) := by
    intro p
    have hinner : (pauliExpect (magicPrefixState n t) p : ℂ) =
        ∑ x : Fin n → Bool,
          star ((magicPrefixState n t).ofLp x) *
            ((pauliMat p *ᵥ (magicPrefixState n t).ofLp) x) := by
      rw [← trace_pauliMat_mul_pureState, trace_pauliMat_mul_pureState_eq_inner,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun x _ ↦ by simp [unitaryEquiv_apply, mul_comm]
    have hsign_prod : ∀ (s : Finset (Fin n)) (f : Fin n → Bool),
        signVal (∑ i ∈ s, f i) = ∏ i ∈ s, signVal (f i) := by
      have hadd : ∀ a b : Bool, signVal (a + b) = signVal a * signVal b := fun a b ↦ by
        cases a <;> cases b <;> simp [signVal_false, signVal_true, Bool.add_eq_xor]
      intro s f
      induction s using Finset.induction with
      | empty => exact signVal_false
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha, hadd, ih]
    have hfactor : ∀ x : Fin n → Bool,
        star ((magicPrefixState n t).ofLp x) *
          ((pauliMat p *ᵥ (magicPrefixState n t).ofLp) x) =
        if (∀ i : Fin n, t ≤ i.1 → x i = false) ∧ (∀ i : Fin n, t ≤ i.1 → p.1 i = 0) then
          ∏ i : Fin n,
            if i.1 < t then
              (2 : ℂ)⁻¹ *
                (Complex.I ^ (if p.1 i = 1 ∧ p.2 i = 1 then 1 else 0) *
                  (signVal (vecToBool p.2 i && (x i ^^ vecToBool p.1 i)) : ℂ) *
                  star (if x i then Complex.exp (Complex.I * (Real.pi / 4)) else 1) *
                  (if x i ^^ vecToBool p.1 i then Complex.exp (Complex.I * (Real.pi / 4)) else 1))
            else 1
        else 0 := by
      intro x
      have hmv : (pauliMat p *ᵥ (magicPrefixState n t).ofLp) x =
          Complex.I ^ yCount p *
            (signVal (vecToBool p.2 ⬝ᵥ (x + vecToBool p.1)) : ℂ) *
            (magicPrefixState n t).ofLp (x + vecToBool p.1) := by
        rw [mulVec, dotProduct, Finset.sum_eq_single (x + vecToBool p.1)]
        · rw [pauliMat_apply]; simp
        · intro z _ hz; rw [pauliMat_apply]; simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmv]
      simp only [magicPrefixState, WithLp.ofLp_toLp]
      by_cases hx : ∀ i : Fin n, t ≤ i.1 → x i = false
      · by_cases hp : ∀ i : Fin n, t ≤ i.1 → p.1 i = 0
        · have hx' : ∀ i : Fin n, t ≤ i.1 → (x + vecToBool p.1) i = false := fun i hi ↦ by
            simp [hx i hi, vecToBool_apply, hp i hi, zmodToBool_zero, Bool.add_eq_xor]
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hx hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd hx' hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hx, hp⟩ hn)]
          have hy_split : Complex.I ^ yCount p =
              ∏ i : Fin n,
                if i.1 < t then Complex.I ^ (if p.1 i = 1 ∧ p.2 i = 1 then 1 else 0) else 1 := by
            rw [yCount_eq_sum, ← Finset.prod_pow_eq_pow_sum]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            by_cases hit : i.1 < t
            · simp [hit]
            · have hp0 : p.1 i = 0 := hp i (Nat.le_of_not_lt hit)
              simp [hit, hp0]
          have hsign_split : (signVal (vecToBool p.2 ⬝ᵥ (x + vecToBool p.1)) : ℂ) =
              ∏ i : Fin n,
                if i.1 < t then
                  (signVal (vecToBool p.2 i && (x i ^^ vecToBool p.1 i)) : ℂ)
                else 1 := by
            rw [dotProduct, hsign_prod, Complex.ofReal_prod]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            by_cases hit : i.1 < t
            · simp [hit, Bool.mul_eq_and, Bool.add_eq_xor]
            · have hi0 : (x + vecToBool p.1) i = false := hx' i (Nat.le_of_not_lt hit)
              simp [hit, Bool.mul_eq_and, hi0, signVal_false]
          have hstar_prod : star (∏ i : Fin n,
                if i.1 < t then
                  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                    (if x i then Complex.exp (Complex.I * (Real.pi / 4)) else 1)
                else 1) =
              ∏ i : Fin n,
                if i.1 < t then
                  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                    star (if x i then Complex.exp (Complex.I * (Real.pi / 4)) else 1)
                else 1 := by
            rw [star_prod]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            by_cases hit : i.1 < t
            · cases x i <;> simp [hit, Complex.conj_ofReal, mul_comm]
            · simp [hit]
          rw [hstar_prod, hy_split, hsign_split]
          have h2inv : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) =
              (2 : ℂ)⁻¹ := by
            rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
            push_cast; rfl
          simp only [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          by_cases hit : i.1 < t
          · simp only [hit, ↓reduceIte, Pi.add_apply, Bool.add_eq_xor]
            calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                  star (if x i then Complex.exp (Complex.I * (Real.pi / 4)) else 1) *
                  (Complex.I ^ (if p.1 i = 1 ∧ p.2 i = 1 then 1 else 0) *
                    (signVal (vecToBool p.2 i && (x i ^^ vecToBool p.1 i)) : ℂ) *
                    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                      (if x i ^^ vecToBool p.1 i then Complex.exp (Complex.I * (Real.pi / 4))
                        else 1)))
                = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
                    (Complex.I ^ (if p.1 i = 1 ∧ p.2 i = 1 then 1 else 0) *
                      (signVal (vecToBool p.2 i && (x i ^^ vecToBool p.1 i)) : ℂ) *
                      star (if x i then Complex.exp (Complex.I * (Real.pi / 4)) else 1) *
                      (if x i ^^ vecToBool p.1 i then Complex.exp (Complex.I * (Real.pi / 4))
                        else 1)) := by ring
              _ = _ := by rw [h2inv]
          · simp [hit]
        · have hnotx' : ¬(∀ i : Fin n, t ≤ i.1 → (x + vecToBool p.1) i = false) := by
            intro hall; apply hp; intro i hi
            have h1 := hall i hi
            rcases zmod2_eq_zero_or_one (p.1 i) with h0 | h1p
            · exact h0
            · exfalso
              simp [hx i hi, vecToBool_apply, h1p, zmodToBool_one, Bool.add_eq_xor] at h1
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotx'), mul_zero, mul_zero]
          symm; exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), star_zero, zero_mul]
        symm; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hx
    apply Complex.ofReal_injective
    rw [hinner]
    simp_rw [hfactor]
    by_cases hp : ∀ i : Fin n, t ≤ i.1 → p.1 i = 0
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hp hn)]
      let g : Fin n → Bool → ℂ := fun i b ↦
        if i.1 < t then
          (2 : ℂ)⁻¹ *
            (Complex.I ^ (if p.1 i = 1 ∧ p.2 i = 1 then 1 else 0) *
              (signVal (vecToBool p.2 i && (b ^^ vecToBool p.1 i)) : ℂ) *
              star (if b then Complex.exp (Complex.I * (Real.pi / 4)) else 1) *
              (if b ^^ vecToBool p.1 i then Complex.exp (Complex.I * (Real.pi / 4)) else 1))
        else (if b = false then 1 else 0)
      have hsum_eq : (∑ x : Fin n → Bool,
            if (∀ i : Fin n, t ≤ i.1 → x i = false) ∧ (∀ i : Fin n, t ≤ i.1 → p.1 i = 0) then
              ∏ i : Fin n,
                if i.1 < t then
                  (2 : ℂ)⁻¹ *
                    (Complex.I ^ (if p.1 i = 1 ∧ p.2 i = 1 then 1 else 0) *
                      (signVal (vecToBool p.2 i && (x i ^^ vecToBool p.1 i)) : ℂ) *
                      star (if x i then Complex.exp (Complex.I * (Real.pi / 4)) else 1) *
                      (if x i ^^ vecToBool p.1 i then Complex.exp (Complex.I * (Real.pi / 4))
                        else 1))
                else 1
            else 0) = ∏ i : Fin n, ∑ b : Bool, g i b := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : ∀ i : Fin n, t ≤ i.1 → x i = false
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hx, hp⟩ hn)]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          by_cases hit : i.1 < t
          · simp [g, hit]
          · simp [g, hit, hx i (Nat.le_of_not_lt hit)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hx)]
          push Not at hx
          obtain ⟨i₀, hi₀, hx₀⟩ := hx
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ i₀)
            (by simp [g, show ¬(i₀.1 < t) by omega, hx₀])
      rw [hsum_eq]
      have hqb : ∀ i : Fin n, ∑ b : Bool, g i b =
          ((if i.1 < t then
              if p.1 i = 0 then (if p.2 i = 0 then (1 : ℝ) else 0) else (Real.sqrt 2)⁻¹
            else 1 : ℝ) : ℂ) := by
        intro i
        rw [Fintype.sum_bool]
        by_cases hit : i.1 < t
        · simp only [g, hit, ↓reduceIte]
          have hexp_re : Complex.exp (Complex.I * (Real.pi / 4)) +
              star (Complex.exp (Complex.I * (Real.pi / 4))) = (Real.sqrt 2 : ℂ) := by
            rw [Complex.star_def, ← Complex.exp_conj]
            simp only [map_mul, Complex.conj_I, map_div₀, Complex.conj_ofReal, map_ofNat]
            rw [show Complex.I * (Real.pi / 4) = (Real.pi / 4 : ℂ) * Complex.I by ring,
              show -Complex.I * (Real.pi / 4) = -(Real.pi / 4 : ℂ) * Complex.I by ring,
              Complex.exp_mul_I, Complex.exp_mul_I]
            have hcos : Complex.cos (Real.pi / 4 : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
              rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos,
                Real.cos_pi_div_four]
            simp only [Complex.cos_neg, Complex.sin_neg, hcos]
            push_cast; ring
          have hexp_im : Complex.I *
              (star (Complex.exp (Complex.I * (Real.pi / 4))) -
                Complex.exp (Complex.I * (Real.pi / 4))) = (Real.sqrt 2 : ℂ) := by
            rw [Complex.star_def, ← Complex.exp_conj]
            simp only [map_mul, Complex.conj_I, map_div₀, Complex.conj_ofReal, map_ofNat]
            rw [show Complex.I * (Real.pi / 4) = (Real.pi / 4 : ℂ) * Complex.I by ring,
              show -Complex.I * (Real.pi / 4) = -(Real.pi / 4 : ℂ) * Complex.I by ring,
              Complex.exp_mul_I, Complex.exp_mul_I]
            have hsin : Complex.sin (Real.pi / 4 : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
              rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_sin,
                Real.sin_pi_div_four]
            simp only [Complex.cos_neg, Complex.sin_neg, hsin]
            have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
            push_cast; linear_combination -Real.sqrt 2 * hI2
          have hexp_mul : star (Complex.exp (Complex.I * (Real.pi / 4))) *
              Complex.exp (Complex.I * (Real.pi / 4)) = 1 := by
            rw [Complex.star_def, Complex.conj_mul',
              show Complex.I * (Real.pi / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
                push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
            norm_num
          have hhalf_sq : (2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
            have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
            have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
            have hR : (2 : ℝ)⁻¹ * Real.sqrt 2 = (Real.sqrt 2)⁻¹ := by
              field_simp [hpos.ne']; linarith
            have hC : (((2 : ℝ)⁻¹ * Real.sqrt 2 : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) :=
              congrArg Complex.ofReal hR
            simpa using hC
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          have h01 : (0 : ZMod 2) ≠ 1 := by decide
          rcases zmod2_eq_zero_or_one (p.1 i) with hx0 | hx1 <;>
            rcases zmod2_eq_zero_or_one (p.2 i) with hz0 | hz1
          · simp only [hx0, hz0, h01, ↓reduceIte, false_and, vecToBool_apply, zmodToBool_zero,
              Bool.xor_false, Bool.false_and, show signVal false = 1 from signVal_false,
              pow_zero, one_mul, mul_one, star_one, Bool.false_eq_true, Complex.ofReal_one]
            rw [hexp_mul]; norm_num
          · simp only [hx0, hz1, h10, h01, ↓reduceIte, false_and, vecToBool_apply, zmodToBool_zero,
              zmodToBool_one, Bool.xor_false, Bool.true_and,
              show signVal false = 1 from signVal_false, show signVal true = -1 from signVal_true,
              pow_zero, one_mul, mul_one, star_one, Bool.false_eq_true, Complex.ofReal_one,
              Complex.ofReal_neg, mul_neg, neg_mul]
            rw [hexp_mul]; norm_num
          · simp only [hx1, hz0, h10, h01, ↓reduceIte, and_false, vecToBool_apply, zmodToBool_zero,
              zmodToBool_one, Bool.xor_true, Bool.false_and,
              show signVal false = 1 from signVal_false, pow_zero, one_mul, mul_one, star_one,
              Bool.false_eq_true, Bool.not_true, Bool.not_false, Complex.ofReal_one]
            rw [← mul_add, add_comm, hexp_re, hhalf_sq]
          · simp only [hx1, hz1, h10, ↓reduceIte, and_self, vecToBool_apply, zmodToBool_one,
              Bool.xor_true, Bool.true_and, show signVal false = 1 from signVal_false,
              show signVal true = -1 from signVal_true, pow_one, mul_one, star_one,
              Bool.false_eq_true, Bool.not_true, Bool.not_false, Complex.ofReal_one,
              Complex.ofReal_neg]
            calc (2 : ℂ)⁻¹ * (Complex.I * star (Complex.exp (Complex.I * (Real.pi / 4)))) +
                  (2 : ℂ)⁻¹ * (Complex.I * (-1) * Complex.exp (Complex.I * (Real.pi / 4)))
                = (2 : ℂ)⁻¹ * (Complex.I *
                    (star (Complex.exp (Complex.I * (Real.pi / 4))) -
                      Complex.exp (Complex.I * (Real.pi / 4)))) := by ring
              _ = _ := by rw [hexp_im, hhalf_sq]
        · simp [g, hit]
      simp_rw [hqb, ← Complex.ofReal_prod]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp), Complex.ofReal_zero]
      exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 hp
  let ψ := magicPrefixState n t
  let pBad : PauliLabel n := (fun i : Fin n ↦ if i.1 < t then 1 else 0, 0)
  have hpBad_exp : pauliExpect ψ pBad = ((Real.sqrt 2)⁻¹) ^ t := by
    rw [hexp pBad]
    have htail : ∀ i : Fin n, t ≤ i.1 → pBad.1 i = 0 := fun i hi ↦ by
      simp [pBad, show ¬(i.1 < t) by omega]
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd htail hn)]
    have hprod : (∏ i : Fin n,
          if i.1 < t then
            if pBad.1 i = 0 then (if pBad.2 i = 0 then (1 : ℝ) else 0) else (Real.sqrt 2)⁻¹
          else 1) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < t), (Real.sqrt 2)⁻¹ := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hit : i.1 < t
      · have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp [pBad, hit, h10]
      · simp [hit]
    rw [hprod, Finset.prod_const]
    have hcard_t : (Finset.univ.filter (fun i : Fin n ↦ i.1 < t)).card = t := by
      have hbij : (Finset.univ.filter (fun i : Fin n ↦ i.1 < t)).card =
          (Finset.range t).card := by
        refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨⟨k, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
      simpa using hbij
    rw [hcard_t]
  have hpBad_supp : pBad ∈ pauliSupport ψ := by
    rw [mem_pauliSupport_iff, hpBad_exp]; positivity
  have hpBad_notG : pBad ∉ stabilizerGroup ψ hψ := by
    rw [mem_stabilizerGroup_iff, hpBad_exp, abs_of_pos (by positivity)]
    have hlt1 : (Real.sqrt 2)⁻¹ < 1 := by
      have hgt1 : 1 < Real.sqrt 2 := by
        have : (1 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      exact inv_lt_one_of_one_lt₀ hgt1
    have hpow_lt : ((Real.sqrt 2)⁻¹) ^ t < 1 :=
      (pow_le_pow_of_le_one (by positivity) hlt1.le ht_pos).trans_lt (by simpa using hlt1)
    exact hpow_lt.ne
  have hG_iff : ∀ p : PauliLabel n,
      p ∈ stabilizerGroup ψ hψ ↔
        (∀ i : Fin n, i.1 < t → p.1 i = 0 ∧ p.2 i = 0) ∧
        (∀ i : Fin n, t ≤ i.1 → p.1 i = 0) := by
    intro p
    rw [mem_stabilizerGroup_iff, hexp p]
    constructor
    · intro h1
      have hp_tail : ∀ i : Fin n, t ≤ i.1 → p.1 i = 0 := by
        by_contra hnot
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot), abs_zero] at h1
        norm_num at h1
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hp_tail hn)] at h1
      refine ⟨fun i₀ hi₀ ↦ ?_, hp_tail⟩
      by_contra hnot
      let f : Fin n → ℝ := fun i ↦
        if i.1 < t then
          if p.1 i = 0 then (if p.2 i = 0 then 1 else 0) else (Real.sqrt 2)⁻¹
        else 1
      have hf_nn : ∀ i : Fin n, 0 ≤ f i := fun i ↦ by
        dsimp only [f]; split_ifs <;> positivity
      have hf_le1 : ∀ i : Fin n, f i ≤ 1 := fun i ↦ by
        dsimp only [f]
        split_ifs
        · exact le_rfl
        · norm_num
        · have hgt1 : 1 < Real.sqrt 2 := by
            have : (1 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith [Real.sqrt_nonneg 2]
          exact (inv_lt_one_of_one_lt₀ hgt1).le
        · exact le_rfl
      have hfi₀_lt : f i₀ < 1 := by
        have hgt1 : 1 < Real.sqrt 2 := by
          have : (1 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg 2]
        dsimp only [f]
        simp only [hi₀, ↓reduceIte]
        by_cases hx0 : p.1 i₀ = 0
        · have hz0 : p.2 i₀ ≠ 0 := fun h ↦ hnot ⟨hx0, h⟩
          simp [hx0, hz0]
        · simp [hx0, inv_lt_one_of_one_lt₀ hgt1]
      have hprod_le : ∀ s : Finset (Fin n), ∏ i ∈ s, f i ≤ 1 := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            calc f a * ∏ i ∈ s, f i
                ≤ 1 * 1 := mul_le_mul (hf_le1 a) ih (Finset.prod_nonneg fun i _ ↦ hf_nn i)
                  zero_le_one
              _ = 1 := one_mul 1
      have hprod_lt : ∏ i : Fin n, f i < 1 := by
        rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀)]
        calc f i₀ * ∏ i ∈ Finset.univ.erase i₀, f i
            ≤ f i₀ * 1 := mul_le_mul_of_nonneg_left (hprod_le _) (hf_nn i₀)
          _ = f i₀ := mul_one _
          _ < 1 := hfi₀_lt
      have hprod_nn : 0 ≤ ∏ i : Fin n, f i := Finset.prod_nonneg fun i _ ↦ hf_nn i
      rw [abs_of_nonneg hprod_nn] at h1
      linarith
    · rintro ⟨hhead, htail⟩
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd htail hn)]
      have hall1 : ∀ i : Fin n,
          (if i.1 < t then
            if p.1 i = 0 then (if p.2 i = 0 then (1 : ℝ) else 0) else (Real.sqrt 2)⁻¹
          else 1) = 1 := fun i ↦ by
        by_cases hit : i.1 < t
        · simp [hit, (hhead i hit).1, (hhead i hit).2]
        · simp [hit]
      simp [hall1]
  have hcardG : Nat.card (stabilizerGroup ψ hψ) = 2 ^ (n - t) := by
    rw [Nat.card_eq_fintype_card]
    let eG : stabilizerGroup ψ hψ ≃ (Fin (n - t) → ZMod 2) :=
      { toFun := fun g j ↦ g.1.2 ⟨t + j.1, by omega⟩
        invFun := fun v ↦ ⟨(0, fun i ↦ if h : i.1 < t then 0 else v ⟨i.1 - t, by omega⟩), by
          rw [hG_iff]
          refine ⟨fun i hi ↦ ⟨rfl, by simp [hi]⟩, fun _ _ ↦ rfl⟩⟩
        left_inv := fun g ↦ by
          apply Subtype.ext; apply Prod.ext
          · ext i
            by_cases hit : i.1 < t
            · exact ((hG_iff g.1).mp g.2).1 i hit |>.1.symm
            · exact ((hG_iff g.1).mp g.2).2 i (Nat.le_of_not_lt hit) |>.symm
          · ext i
            by_cases hit : i.1 < t
            · simp [hit, ((hG_iff g.1).mp g.2).1 i hit |>.2]
            · simp only [hit, ↓reduceDIte]
              exact congrArg g.1.2 (Fin.ext (by dsimp only; omega))
        right_inv := fun v ↦ by
          funext j
          have hnot : ¬(t + j.1 < t) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp only; omega) }
    rw [Fintype.card_congr eG, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ZMod.card]
  have hcoset_mass : ∑ p ∈ stabilizerCoset ψ hψ pBad, (charDist ψ hψ p).toReal =
      ((2 : ℝ) ^ (2 * t))⁻¹ := by
    have hconst : ∀ p ∈ stabilizerCoset ψ hψ pBad,
        (charDist ψ hψ p).toReal = ((2 : ℝ) ^ t)⁻¹ / (2 : ℝ) ^ n := by
      intro p hp
      rw [mem_stabilizerCoset_iff hψ] at hp
      have hsum : p = pBad + (pBad + p) := by rw [← add_assoc, pauliLabel_add_self, zero_add]
      rw [charDist_toReal, ← sq_abs, hsum, abs_pauliExpect_add_stabilizer hψ _ hp, hpBad_exp,
        abs_of_pos (by positivity), inv_pow, inv_pow, ← pow_mul, mul_comm t 2, pow_mul,
        Real.sq_sqrt (by norm_num)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_stabilizerCoset, hcardG, nsmul_eq_mul]
    have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - t) * (2 : ℝ) ^ t := by
      rw [← pow_add, Nat.sub_add_cancel ht]
    have h2t : (2 : ℝ) ^ (2 * t) = (2 : ℝ) ^ t * (2 : ℝ) ^ t := by
      rw [two_mul, pow_add]
    push_cast
    rw [h2n, h2t]
    have hnt0 : (2 : ℝ) ^ (n - t) ≠ 0 := by positivity
    have ht0 : (2 : ℝ) ^ t ≠ 0 := by positivity
    field_simp [hnt0, ht0]
  have hmiss : ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ charDist ψ hψ)).toOuterMeasure
      { ω : Fin N → PauliLabel n | ∀ j : Fin N, ω j ∉ stabilizerCoset ψ hψ pBad }).toReal =
      (1 - ((2 : ℝ) ^ (2 * t))⁻¹) ^ N := by
    have hpi : (Cslib.Probability.PMF.pi (fun _ : Fin N ↦ charDist ψ hψ)).toOuterMeasure
        { ω : Fin N → PauliLabel n | ∀ j : Fin N, ω j ∉ stabilizerCoset ψ hψ pBad } =
        ∏ _j : Fin N, (charDist ψ hψ).toOuterMeasure
          { p | p ∉ stabilizerCoset ψ hψ pBad } := by
      simp only [PMF.toOuterMeasure_apply, tsum_fintype]
      rw [Fintype.prod_sum (f := fun (_ : Fin N) (p : PauliLabel n) ↦
        Set.indicator { p | p ∉ stabilizerCoset ψ hψ pBad } (charDist ψ hψ) p)]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases h : ∀ j : Fin N, ω j ∉ stabilizerCoset ψ hψ pBad
      · rw [Set.indicator_of_mem (show ω ∈ _ from h), pi_apply]
        symm
        refine Finset.prod_congr rfl fun j _ ↦
          Set.indicator_of_mem (show ω j ∈ { p | p ∉ stabilizerCoset ψ hψ pBad } from h j) _
      · rw [Set.indicator_of_notMem (show ω ∉ _ from h)]
        push Not at h
        obtain ⟨j₀, hj₀⟩ := h
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ j₀)
          (Set.indicator_of_notMem
            (show ω j₀ ∉ { p | p ∉ stabilizerCoset ψ hψ pBad } from by simpa using hj₀) _)
    have hsingle : ((charDist ψ hψ).toOuterMeasure { p | p ∉ stabilizerCoset ψ hψ pBad }).toReal =
        1 - ((2 : ℝ) ^ (2 * t))⁻¹ := by
      have hc := pmf_toOuterMeasure_compl_toReal (charDist ψ hψ)
        { p | p ∈ stabilizerCoset ψ hψ pBad }
      have hin : ((charDist ψ hψ).toOuterMeasure
          { p | p ∈ stabilizerCoset ψ hψ pBad }).toReal = ((2 : ℝ) ^ (2 * t))⁻¹ := by
        rw [← hcoset_mass]
        simp only [PMF.toOuterMeasure_apply, tsum_fintype]
        rw [ENNReal.toReal_sum (fun _ _ ↦ by
          unfold Set.indicator; split_ifs
          · exact PMF.apply_ne_top _ _
          · exact ENNReal.zero_ne_top)]
        have hfilt : stabilizerCoset ψ hψ pBad =
            Finset.univ.filter (fun p ↦ p ∈ stabilizerCoset ψ hψ pBad) := by ext p; simp
        conv_rhs => rw [hfilt]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hp : p ∈ stabilizerCoset ψ hψ pBad
        · simp [hp]
        · simp [hp]
      exact hc.trans (by rw [hin])
    rw [hpi, ENNReal.toReal_prod, Finset.prod_congr rfl (fun _ _ ↦ hsingle), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  exact ⟨hψ, hT, hpBad_supp, hpBad_notG, hcoset_mass, hmiss⟩

end Papers.arxiv_2305_15398
