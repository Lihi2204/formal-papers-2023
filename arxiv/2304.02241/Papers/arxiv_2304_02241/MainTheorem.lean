module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao-Ting Lin, "A Note on Quantum Phase
   Estimation", arXiv:2304.02241, https://arxiv.org/abs/2304.02241. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02241.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparsity Lemma and Query Lower Bound for Phase Distinguishing

This module formalizes Section 3 of Yao-Ting Lin, *A Note on Quantum Phase Estimation*
(`arXiv:2304.02241`, `main.tex:1015-1083`):

* **Fourier-basis counter dynamics (`main.tex:1048-1057`)**: the controlled-eigenstate projector
  `ctrlEigenProj` and the exact shift identity
  `(c-U^n)(|v⟩_A ⊗ |k̂⟩_C) = |(I - P_{1,u}) v⟩_A ⊗ |k̂⟩_C + |P_{1,u} v⟩_A ⊗ |(k+n)̂⟩_C`,
  together with the explicit basis-vector identities on `|1⟩|u⟩|w⟩|k̂⟩`, `|0⟩|v⟩|w⟩|k̂⟩`, and
  `|1⟩|v⟩|w⟩|k̂⟩` for `⟨u | v⟩ = 0`.
* **Lemma 3.5 (`lem:sparse`, `main.tex:1033-1058`)**: `purifiedFinalState_sparse`, proving that for
  `0 ≤ q ≤ N - 1`, the purified final state of any `q`-query algorithm admits a normalized sparse
  representation `∑_{k=0}^q α_k |ψ_k⟩_A |k̂⟩_C` with unit vectors `|ψ_k⟩` and `∑ |α_k|² = 1`.
* **Remark 3.6 (`main.tex:1060-1062`)**: `purifiedPowerFinalState_sparse` and
  `pdPowerSuccessProb_le`, extending Lemma 3.5 and Theorem 3.2 to arbitrary inverse/power oracle
  schedules `c-U_y^{n_j}` (`n_j : ℤ`) with success probability bounded by
  `(reachableModes N exps).card / N`.
* **Theorem 3.2 (`thm:main`, `main.tex:1016-1019, 1064-1083`)**: `pdSuccessProb_le` proving
  `pdSuccessProb N u hu alg φ₀ ≤ (q + 1) / N` for all `N ≥ 1` and `q ≥ 0`, together with the
  query lower bounds `queries_ge_of_solvesPD` (`p * N - 1 ≤ q`) and `queries_omega_of_solvesPD`
  (`(1 / 2) * (p * N) ≤ q` whenever `2 ≤ p * N`).

## Main definitions

* `Papers.arxiv_2304_02241.ctrlEigenProj`: projector `|1⟩⟨1| ⊗ |u⟩⟨u| ⊗ I_ω`.
* `Papers.arxiv_2304_02241.reachableModes`: reachable Fourier modes under a power-oracle schedule.
* `Papers.arxiv_2304_02241.pdPowerSuccessProb`: success probability with power/inverse oracles.

## Main results

* `Papers.arxiv_2304_02241.coherentOracle_apply_one_eigen`,
  `Papers.arxiv_2304_02241.coherentOracle_apply_zero`,
  `Papers.arxiv_2304_02241.coherentOracle_apply_one_orthogonal`: counter-shift identities.
* `Papers.arxiv_2304_02241.purifiedFinalState_sparse`: Lemma 3.5 (`lem:sparse`).
* `Papers.arxiv_2304_02241.pdPowerSuccessProb_le`: Remark 3.6.
* `Papers.arxiv_2304_02241.pdSuccessProb_le`,
  `Papers.arxiv_2304_02241.queries_ge_of_solvesPD`,
  `Papers.arxiv_2304_02241.queries_omega_of_solvesPD`: Theorem 3.2 (`thm:main`).
-/

public section

namespace Papers.arxiv_2304_02241

open Matrix Finset Cslib.Quantum

section FourierShift

variable {τ ω : Type*} [Fintype τ] [DecidableEq τ] [Fintype ω] [DecidableEq ω]

/-- Orthogonal projector `|1⟩⟨1| ⊗ |u⟩⟨u| ⊗ I_ω` onto the `|1⟩|u⟩` subspace of the query register
`(Bool × τ) × ω`. -/
noncomputable def ctrlEigenProj (u : EuclideanSpace ℂ τ) :
    EuclideanSpace ℂ ((Bool × τ) × ω) →ₗ[ℂ] EuclideanSpace ℂ ((Bool × τ) × ω) where
  toFun ψ := WithLp.toLp 2 fun p =>
    if p.1.1 then (∑ t' : τ, star (u.ofLp t') * ψ.ofLp ((true, t'), p.2)) * u.ofLp p.1.2 else 0
  map_add' ψ φ := by
    ext ⟨⟨b, t⟩, w⟩
    cases b
    · simp
    · simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_mul,
        ↓reduceIte]
  map_smul' c ψ := by
    ext ⟨⟨b, t⟩, w⟩
    cases b
    · simp
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ↓reduceIte, RingHom.id_apply]
      have hsum : (∑ t' : τ, star (u.ofLp t') * (c * ψ.ofLp ((true, t'), w))) =
          c * ∑ t' : τ, star (u.ofLp t') * ψ.ofLp ((true, t'), w) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t' _ => by ring
      rw [hsum]
      ring

omit [DecidableEq τ] [Fintype ω] [DecidableEq ω] in
/-- Coordinate formula for `ctrlEigenProj u`. -/
theorem ctrlEigenProj_apply (u : EuclideanSpace ℂ τ) (ψ : EuclideanSpace ℂ ((Bool × τ) × ω))
    (b : Bool) (t : τ) (w : ω) :
    (ctrlEigenProj u ψ).ofLp ((b, t), w) =
      if b then (∑ t' : τ, star (u.ofLp t') * ψ.ofLp ((true, t'), w)) * u.ofLp t else 0 := by
  rfl

omit [DecidableEq τ] [Fintype ω] [DecidableEq ω] in
/-- `ctrlEigenProj u` fixes `|1⟩|u⟩|w⟩` whenever `‖u‖ = 1`. -/
theorem ctrlEigenProj_prodState_true_self {u : EuclideanSpace ℂ τ} (hu : ‖u‖ = 1)
    (w : EuclideanSpace ℂ ω) :
    ctrlEigenProj u (prodState (prodState (ket true) u) w) =
      prodState (prodState (ket true) u) w := by
  have hnorm : ∑ t' : τ, star (u.ofLp t') * u.ofLp t' = (1 : ℂ) := by
    have h := EuclideanSpace.star_dotProduct_self_eq_norm_sq u
    simpa [dotProduct, hu] using h
  ext ⟨⟨b, t⟩, x⟩
  cases b
  · simp [ctrlEigenProj_apply, prodState_apply, ket_apply]
  · simp only [ctrlEigenProj_apply, ↓reduceIte, prodState_apply, ket_apply, one_mul]
    have hsum : ∑ t' : τ, star (u.ofLp t') * (u.ofLp t' * w.ofLp x) =
        (∑ t' : τ, star (u.ofLp t') * u.ofLp t') * w.ofLp x := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun t' _ => by ring
    rw [hsum, hnorm, one_mul, mul_comm]

omit [DecidableEq τ] [Fintype ω] [DecidableEq ω] in
/-- `ctrlEigenProj u` annihilates `|0⟩|v⟩|w⟩`. -/
theorem ctrlEigenProj_prodState_false (u v : EuclideanSpace ℂ τ) (w : EuclideanSpace ℂ ω) :
    ctrlEigenProj u (prodState (prodState (ket false) v) w) = 0 := by
  ext ⟨⟨b, t⟩, x⟩
  cases b
  · simp [ctrlEigenProj_apply]
  · simp [ctrlEigenProj_apply, prodState_apply, ket_apply]

omit [DecidableEq τ] [Fintype ω] [DecidableEq ω] in
/-- `ctrlEigenProj u` annihilates `|1⟩|v⟩|w⟩` whenever `⟨u | v⟩ = 0`. -/
theorem ctrlEigenProj_prodState_true_orthogonal {u v : EuclideanSpace ℂ τ}
    (hv : inner ℂ u v = 0) (w : EuclideanSpace ℂ ω) :
    ctrlEigenProj u (prodState (prodState (ket true) v) w) = 0 := by
  have hdot : ∑ t' : τ, star (u.ofLp t') * v.ofLp t' = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hv
    simpa [mul_comm] using hv
  ext ⟨⟨b, t⟩, x⟩
  cases b
  · simp [ctrlEigenProj_apply]
  · simp only [ctrlEigenProj_apply, ↓reduceIte, prodState_apply, ket_apply, one_mul,
      WithLp.ofLp_zero, Pi.zero_apply]
    have hsum : ∑ t' : τ, star (u.ofLp t') * (v.ofLp t' * w.ofLp x) =
        (∑ t' : τ, star (u.ofLp t') * v.ofLp t') * w.ofLp x := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun t' _ => by ring
    rw [hsum, hdot, zero_mul, zero_mul]

/-- Two-term eigenprojection decomposition of `c-U_y ⊗ I_ω` acting on any algorithm state `v`. -/
theorem applyUnitary_oracleOp_phaseUnitary (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ)
    (hu : ‖u‖ = 1) (y : ZMod N) (v : EuclideanSpace ℂ ((Bool × τ) × ω)) :
    applyUnitary (oracleOp ω (phaseUnitary N u hu y)) v =
      (v - ctrlEigenProj u v) + (ZMod.stdAddChar y : ℂ) • ctrlEigenProj u v := by
  ext ⟨⟨b, t⟩, w⟩
  rw [oracleOp_eq_onFirst, applyUnitary_onFirst_apply, mulVec, dotProduct, Fintype.sum_prod_type,
    Fintype.sum_bool]
  cases b
  · simp only [controlledUnitary_apply_false, Bool.true_eq_false, false_and, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, zero_add, true_and, ite_mul, one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, ctrlEigenProj_apply, Bool.false_eq_true, sub_zero, smul_zero,
      add_zero]
  · simp only [controlledUnitary_apply_true, ↓reduceIte, Bool.false_eq_true, zero_mul,
      Finset.sum_const_zero, add_zero, phaseUnitary_apply, add_mul, ite_mul, one_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, WithLp.ofLp_add,
      WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      ctrlEigenProj_apply, smul_eq_mul]
    have hsum : ∑ t' : τ,
        ((ZMod.stdAddChar y : ℂ) - 1) * (u.ofLp t * star (u.ofLp t')) * v.ofLp ((true, t'), w) =
        ((ZMod.stdAddChar y : ℂ) - 1) *
          ((∑ t' : τ, star (u.ofLp t') * v.ofLp ((true, t'), w)) * u.ofLp t) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t' _ => by ring
    rw [hsum]
    ring

/-- **Fundamental Fourier-counter shift identity** (`main.tex:1048-1057`, Remark 3.6):
applying the coherent power oracle `c-U^n` to `|v⟩_A ⊗ |k̂⟩_C` leaves `(I - P_{1,u})|v⟩` at mode
`k` and shifts `P_{1,u}|v⟩` to mode `k + n` in `ZMod N`. -/
theorem applyUnitary_coherentPowerOracle_prodState_fourierKet (N : ℕ) [NeZero N]
    (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1) (n : ℤ)
    (v : EuclideanSpace ℂ ((Bool × τ) × ω)) (k : ZMod N) :
    applyUnitary (coherentPowerOracle N u hu n) (prodState v (fourierKet N k)) =
      prodState (v - ctrlEigenProj u v) (fourierKet N k) +
        prodState (ctrlEigenProj u v) (fourierKet N (k + (n : ZMod N))) := by
  ext ⟨a, y⟩
  rw [applyUnitary_coherentPowerOracle_apply]
  have hcol : (fun a' => (prodState v (fourierKet N k)).ofLp (a', y)) =
      (fourierKet N k).ofLp y • v.ofLp := by
    ext a'
    simp [prodState_apply, mul_comm]
  rw [hcol, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hact := congrArg (fun ψ : EuclideanSpace ℂ ((Bool × τ) × ω) => ψ.ofLp a)
    (applyUnitary_oracleOp_phaseUnitary N u hu ((n : ZMod N) * y) v)
  rw [applyUnitary_apply] at hact
  rw [hact]
  have hshift : (fourierKet N k).ofLp y * (ZMod.stdAddChar ((n : ZMod N) * y) : ℂ) =
      (fourierKet N (k + (n : ZMod N))).ofLp y := by
    rw [fourierKet_apply, fourierKet_apply, mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, prodState_apply]
  calc (fourierKet N k).ofLp y *
        (v.ofLp a - (ctrlEigenProj u v).ofLp a +
          (ZMod.stdAddChar ((n : ZMod N) * y) : ℂ) * (ctrlEigenProj u v).ofLp a)
      = (v.ofLp a - (ctrlEigenProj u v).ofLp a) * (fourierKet N k).ofLp y +
          (ctrlEigenProj u v).ofLp a *
            ((fourierKet N k).ofLp y * (ZMod.stdAddChar ((n : ZMod N) * y) : ℂ)) := by ring
    _ = (v.ofLp a - (ctrlEigenProj u v).ofLp a) * (fourierKet N k).ofLp y +
          (ctrlEigenProj u v).ofLp a * (fourierKet N (k + (n : ZMod N))).ofLp y := by rw [hshift]

/-- Explicit counter-shift identity for `c-U^n` on `|1⟩|u⟩|w⟩|k̂⟩` (`main.tex:1050-1055`,
Remark 3.6): `(c-U^n)(|1⟩|u⟩|w⟩|k̂⟩) = |1⟩|u⟩|w⟩|(k+n)̂⟩`. -/
theorem coherentPowerOracle_apply_one_eigen (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ)
    (hu : ‖u‖ = 1) (n : ℤ) (w : EuclideanSpace ℂ ω) (k : ZMod N) :
    applyUnitary (coherentPowerOracle N u hu n)
        (prodState (prodState (prodState (ket true) u) w) (fourierKet N k)) =
      prodState (prodState (prodState (ket true) u) w) (fourierKet N (k + (n : ZMod N))) := by
  rw [applyUnitary_coherentPowerOracle_prodState_fourierKet,
    ctrlEigenProj_prodState_true_self hu w, sub_self]
  ext ⟨a, y⟩
  simp [prodState_apply]

/-- Explicit counter-increment identity (`main.tex:1050-1055`):
`(c-U)(|1⟩|u⟩|w⟩|k̂⟩) = |1⟩|u⟩|w⟩|(k+1)̂⟩`. -/
theorem coherentOracle_apply_one_eigen (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (w : EuclideanSpace ℂ ω) (k : ZMod N) :
    applyUnitary (coherentOracle N u hu)
        (prodState (prodState (prodState (ket true) u) w) (fourierKet N k)) =
      prodState (prodState (prodState (ket true) u) w) (fourierKet N (k + 1)) := by
  rw [coherentOracle_eq_power_one]
  simpa using coherentPowerOracle_apply_one_eigen N u hu 1 w k

/-- `c-U` acts as the identity when the control qubit is `|0⟩` (`main.tex:1056`). -/
theorem coherentOracle_apply_zero (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (v : EuclideanSpace ℂ τ) (w : EuclideanSpace ℂ ω) (k : ZMod N) :
    applyUnitary (coherentOracle N u hu)
        (prodState (prodState (prodState (ket false) v) w) (fourierKet N k)) =
      prodState (prodState (prodState (ket false) v) w) (fourierKet N k) := by
  rw [coherentOracle_eq_power_one, applyUnitary_coherentPowerOracle_prodState_fourierKet,
    ctrlEigenProj_prodState_false, sub_zero]
  ext ⟨a, y⟩
  simp [prodState_apply]

/-- `c-U` acts as the identity on `|1⟩|v⟩|w⟩|k̂⟩` whenever `⟨u | v⟩ = 0` (`main.tex:1057`). -/
theorem coherentOracle_apply_one_orthogonal (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ)
    (hu : ‖u‖ = 1) {v : EuclideanSpace ℂ τ} (hv : inner ℂ u v = 0)
    (w : EuclideanSpace ℂ ω) (k : ZMod N) :
    applyUnitary (coherentOracle N u hu)
        (prodState (prodState (prodState (ket true) v) w) (fourierKet N k)) =
      prodState (prodState (prodState (ket true) v) w) (fourierKet N k) := by
  rw [coherentOracle_eq_power_one, applyUnitary_coherentPowerOracle_prodState_fourierKet,
    ctrlEigenProj_prodState_true_orthogonal hv, sub_zero]
  ext ⟨a, y⟩
  simp [prodState_apply]

end FourierShift

section PowerScheduleAndSparsity

variable {τ ω O : Type*} [Fintype τ] [DecidableEq τ] [Fintype ω] [DecidableEq ω]

/-- Parseval identity for Fourier-register decompositions:
`‖∑_{k ∈ S} |v_k⟩_A ⊗ |k̂⟩_C‖² = ∑_{k ∈ S} ‖|v_k⟩_A‖²`. -/
theorem norm_sq_sum_prodState_fourierKet {α : Type*} [Fintype α] (N : ℕ) [NeZero N]
    (S : Finset (ZMod N)) (v : ZMod N → EuclideanSpace ℂ α) :
    ‖∑ k ∈ S, prodState (v k) (fourierKet N k)‖ ^ 2 = ∑ k ∈ S, ‖v k‖ ^ 2 := by
  have hinner :
      inner ℂ (∑ k ∈ S, prodState (v k) (fourierKet N k))
        (∑ k' ∈ S, prodState (v k') (fourierKet N k')) =
      ∑ k ∈ S, ((‖v k‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [inner_sum]
    have hterm : ∀ k' ∈ S,
        inner ℂ (prodState (v k) (fourierKet N k)) (prodState (v k') (fourierKet N k')) =
          if k = k' then ((‖v k‖ ^ 2 : ℝ) : ℂ) else 0 := fun k' _ => by
      rw [Cslib.Quantum.inner_prodState, inner_fourierKet]
      by_cases h : k = k'
      · subst h
        simp [inner_self_eq_norm_sq_to_K]
      · simp [h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, ite_eq_left_iff]
    intro hnot
    exact absurd hk hnot
  rw [inner_self_eq_norm_sq_to_K] at hinner
  have hre := congrArg Complex.re hinner
  simpa [← Complex.ofReal_pow] using hre

/-- Any unit bipartite state supported on Fourier modes `S ⊆ ZMod N` admits a normalized
decomposition `∑_{k ∈ S} α_k |ψ_k⟩_A ⊗ |k̂⟩_C` with `‖ψ_k‖ = 1` and `∑_{k ∈ S} |α_k|² = 1`. -/
private theorem exists_normalized_fourier_decomp {α : Type*} [Fintype α] (N : ℕ) [NeZero N]
    (S : Finset (ZMod N)) (Ψ : EuclideanSpace ℂ (α × ZMod N)) (hΨ : ‖Ψ‖ = 1)
    (e₀ : EuclideanSpace ℂ α) (he₀ : ‖e₀‖ = 1)
    (v : ZMod N → EuclideanSpace ℂ α) (hv : Ψ = ∑ k ∈ S, prodState (v k) (fourierKet N k)) :
    ∃ (c : ZMod N → ℂ) (ψ : ZMod N → EuclideanSpace ℂ α),
      (∀ k, ‖ψ k‖ = 1) ∧
      (∑ k ∈ S, ‖c k‖ ^ 2 = 1) ∧
      Ψ = ∑ k ∈ S, c k • prodState (ψ k) (fourierKet N k) := by
  classical
  refine ⟨fun k => (‖v k‖ : ℂ),
    fun k => if v k = 0 then e₀ else (((‖v k‖⁻¹ : ℝ) : ℂ)) • v k, ?_, ?_, ?_⟩
  · intro k
    by_cases h0 : v k = 0
    · simp [h0, he₀]
    · simp only [h0, ↓reduceIte, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)
  · have hnorm := norm_sq_sum_prodState_fourierKet N S v
    rw [← hv, hΨ, one_pow] at hnorm
    calc ∑ k ∈ S, ‖(‖v k‖ : ℂ)‖ ^ 2
        = ∑ k ∈ S, ‖v k‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      _ = 1 := hnorm.symm
  · rw [hv]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Cslib.Quantum.prodState_smul_left]
    congr 1
    by_cases h0 : v k = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, smul_smul]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), Complex.ofReal_one,
        one_smul]

/-- Set of Fourier counter modes reachable after `k ≤ q` queries using an integer-power oracle
schedule `exps : Fin q → ℤ` (Remark 3.6, `main.tex:1060-1062`). -/
def reachableModesAt (N : ℕ) [NeZero N] {q : ℕ} (exps : Fin q → ℤ) :
    (k : ℕ) → k ≤ q → Finset (ZMod N)
  | 0, _ => {0}
  | k + 1, hk =>
      let S := reachableModesAt N exps k (Nat.le_of_succ_le hk)
      S ∪ S.image (fun m => m + (exps ⟨k, hk⟩ : ZMod N))

/-- Reachable Fourier counter modes after all `q` queries of a power-oracle schedule `exps`. -/
def reachableModes (N : ℕ) [NeZero N] {q : ℕ} (exps : Fin q → ℤ) : Finset (ZMod N) :=
  reachableModesAt N exps q le_rfl

/-- State after `k ≤ q` queries in a schedule using oracle `O j` at query `j`. -/
noncomputable def evalScheduleAt {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (A : Fin (q + 1) → Matrix.unitaryGroup ι ℂ) (O : Fin q → Matrix.unitaryGroup ι ℂ)
    (φ₀ : EuclideanSpace ℂ ι) : (k : ℕ) → k ≤ q → EuclideanSpace ℂ ι
  | 0, _ => applyUnitary (A ⟨0, Nat.zero_lt_succ q⟩) φ₀
  | k + 1, hk =>
      applyUnitary (A ⟨k + 1, Nat.lt_succ_of_le hk⟩)
        (applyUnitary (O ⟨k, hk⟩) (evalScheduleAt A O φ₀ k (Nat.le_of_succ_le hk)))

/-- `evalScheduleAt` preserves Euclidean norms. -/
theorem norm_evalScheduleAt {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (A : Fin (q + 1) → Matrix.unitaryGroup ι ℂ) (O : Fin q → Matrix.unitaryGroup ι ℂ)
    (φ₀ : EuclideanSpace ℂ ι) (k : ℕ) (hk : k ≤ q) :
    ‖evalScheduleAt A O φ₀ k hk‖ = ‖φ₀‖ := by
  induction k with
  | zero => exact norm_applyUnitary _ _
  | succ k ih =>
    rw [evalScheduleAt, norm_applyUnitary, norm_applyUnitary]
    exact ih (Nat.le_of_succ_le hk)

/-- Constant-oracle schedules coincide with `evalAt`. -/
theorem evalScheduleAt_const {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (A : Fin (q + 1) → Matrix.unitaryGroup ι ℂ) (O : Matrix.unitaryGroup ι ℂ)
    (φ₀ : EuclideanSpace ℂ ι) (k : ℕ) (hk : k ≤ q) :
    evalScheduleAt A (fun _ => O) φ₀ k hk = evalAt A O φ₀ k hk := by
  induction k with
  | zero => rw [evalScheduleAt, evalAt_zero]
  | succ k ih =>
    rw [evalScheduleAt, evalAt_succ, ih (Nat.le_of_succ_le hk)]

/-- Purified state after `k ≤ q` queries using the power-oracle schedule `exps : Fin q → ℤ`
(Remark 3.6, `main.tex:1060-1062`). -/
noncomputable def purifiedPowerEvalAt {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ)
    (hu : ‖u‖ = 1) (alg : OracleQuantumAlgorithm τ ω O q) (exps : Fin q → ℤ)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) (k : ℕ) (hk : k ≤ q) :
    EuclideanSpace ℂ (((Bool × τ) × ω) × ZMod N) :=
  evalScheduleAt (fun i => Cslib.Quantum.onFirst (κ := ZMod N) (alg.unitaries i))
    (fun j => coherentPowerOracle N u hu (exps j)) (purifiedInitState N φ₀) k hk

/-- Final purified state under power-oracle schedule `exps`. -/
noncomputable def purifiedPowerFinalState {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ)
    (hu : ‖u‖ = 1) (alg : OracleQuantumAlgorithm τ ω O q) (exps : Fin q → ℤ)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) :
    EuclideanSpace ℂ (((Bool × τ) × ω) × ZMod N) :=
  purifiedPowerEvalAt N u hu alg exps φ₀ q le_rfl

/-- Standard final state on oracle `U_y` under power-oracle schedule `exps` (using `c-U_y^{exps j}`
at query `j`). -/
noncomputable def powerFinalState {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (alg : OracleQuantumAlgorithm τ ω O q) (exps : Fin q → ℤ)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) (y : ZMod N) :
    EuclideanSpace ℂ ((Bool × τ) × ω) :=
  evalScheduleAt alg.unitaries
    (fun j => oracleOp ω ((phaseUnitary N u hu y) ^ exps j)) φ₀ q le_rfl

/-- Success probability in `PD_N` for an algorithm making power/inverse oracle queries
`c-U_y^{exps j}` (Remark 3.6, `main.tex:1060-1062`). -/
noncomputable def pdPowerSuccessProb {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ)
    (hu : ‖u‖ = 1) (alg : OracleQuantumAlgorithm τ ω (ZMod N) q) (exps : Fin q → ℤ)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) : ℝ :=
  (N : ℝ)⁻¹ *
    ∑ y : ZMod N,
      Cslib.Quantum.measureProb (powerFinalState N u hu alg exps φ₀ y)
        (Finset.univ.filter fun a => alg.readout a = y)

/-- Slice identity connecting `purifiedPowerEvalAt` to `evalScheduleAt` on oracle `U_y`. -/
private theorem purifiedPowerEvalAt_apply {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ)
    (hu : ‖u‖ = 1) (alg : OracleQuantumAlgorithm τ ω O q) (exps : Fin q → ℤ)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) (k : ℕ) (hk : k ≤ q)
    (a : (Bool × τ) × ω) (y : ZMod N) :
    (purifiedPowerEvalAt N u hu alg exps φ₀ k hk).ofLp (a, y) =
      (((Real.sqrt N)⁻¹ : ℝ) : ℂ) *
        (evalScheduleAt alg.unitaries
          (fun j => oracleOp ω ((phaseUnitary N u hu y) ^ exps j)) φ₀ k hk).ofLp a := by
  induction k generalizing a with
  | zero =>
    rw [purifiedPowerEvalAt, evalScheduleAt, evalScheduleAt, applyUnitary_onFirst_apply,
      applyUnitary_apply]
    have hslice : (fun j => (purifiedInitState N φ₀).ofLp (j, y)) =
        (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • φ₀.ofLp := by
      ext j
      rw [purifiedInitState_eq_prodState, Cslib.Quantum.prodState_apply, fourierKet_zero_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hslice, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  | succ k ih =>
    rw [purifiedPowerEvalAt, evalScheduleAt, applyUnitary_onFirst_apply]
    have hstep : (fun j => (applyUnitary (coherentPowerOracle N u hu (exps ⟨k, hk⟩))
        (purifiedPowerEvalAt N u hu alg exps φ₀ k (Nat.le_of_succ_le hk))).ofLp (j, y)) =
        (((Real.sqrt N)⁻¹ : ℝ) : ℂ) •
          (applyUnitary (oracleOp ω ((phaseUnitary N u hu y) ^ exps ⟨k, hk⟩))
            (evalScheduleAt alg.unitaries
              (fun j => oracleOp ω ((phaseUnitary N u hu y) ^ exps j)) φ₀ k
              (Nat.le_of_succ_le hk))).ofLp := by
      ext j
      rw [applyUnitary_coherentPowerOracle_apply, phaseUnitary_zpow, Pi.smul_apply, smul_eq_mul,
        applyUnitary_apply]
      have hprev :
          (fun a' =>
            (purifiedPowerEvalAt N u hu alg exps φ₀ k (Nat.le_of_succ_le hk)).ofLp (a', y)) =
            (((Real.sqrt N)⁻¹ : ℝ) : ℂ) •
              (evalScheduleAt alg.unitaries
                (fun j => oracleOp ω ((phaseUnitary N u hu y) ^ exps j)) φ₀ k
                (Nat.le_of_succ_le hk)).ofLp := by
        ext a'
        exact ih (Nat.le_of_succ_le hk) a'
      rw [hprev, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    change ((alg.unitaries ⟨k + 1, Nat.lt_succ_of_le hk⟩ : Matrix _ _ ℂ) *ᵥ
      fun j => (applyUnitary (coherentPowerOracle N u hu (exps ⟨k, hk⟩))
        (purifiedPowerEvalAt N u hu alg exps φ₀ k (Nat.le_of_succ_le hk))).ofLp (j, y)) a = _
    rw [hstep, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, evalScheduleAt, applyUnitary_apply]

/-- Purified-view equivalence for power-oracle schedules. -/
theorem pdPowerSuccessProb_eq_purified {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ)
    (hu : ‖u‖ = 1) (alg : OracleQuantumAlgorithm τ ω (ZMod N) q) (exps : Fin q → ℤ)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) :
    pdPowerSuccessProb N u hu alg exps φ₀ =
      ∑ y : ZMod N, ‖jointProj alg.readout y (purifiedPowerFinalState N u hu alg exps φ₀)‖ ^ 2 := by
  unfold pdPowerSuccessProb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hinner : ∀ a : (Bool × τ) × ω,
      ∑ z : ZMod N,
          ‖(jointProj alg.readout y (purifiedPowerFinalState N u hu alg exps φ₀)).ofLp (a, z)‖ ^ 2 =
        if alg.readout a = y then
          (N : ℝ)⁻¹ * ‖(powerFinalState N u hu alg exps φ₀ y).ofLp a‖ ^ 2
        else 0 := fun a => by
    rw [Finset.sum_eq_single y (fun z _ hz => by simp [jointProj_apply, hz]) (by simp)]
    simp only [jointProj_apply, and_true]
    by_cases ha : alg.readout a = y
    · simp only [ha, ↓reduceIte, purifiedPowerFinalState, purifiedPowerEvalAt_apply,
        powerFinalState, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg N)]
    · simp [ha]
  rw [Finset.sum_congr rfl fun a _ => hinner a, ← Finset.sum_filter, ← Finset.mul_sum]
  rfl

/-- Inductive unnormalized Fourier support lemma for arbitrary power-oracle schedules `exps`. -/
private theorem purifiedPowerEvalAt_fourier_support {q : ℕ} (N : ℕ) [NeZero N]
    (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1) (alg : OracleQuantumAlgorithm τ ω O q)
    (exps : Fin q → ℤ) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) (k : ℕ) (hk : k ≤ q) :
    ∃ v : ZMod N → EuclideanSpace ℂ ((Bool × τ) × ω),
      purifiedPowerEvalAt N u hu alg exps φ₀ k hk =
        ∑ m ∈ reachableModesAt N exps k hk, prodState (v m) (fourierKet N m) := by
  induction k with
  | zero =>
    refine ⟨fun _ => applyUnitary (alg.unitaries ⟨0, Nat.zero_lt_succ q⟩) φ₀, ?_⟩
    rw [purifiedPowerEvalAt, evalScheduleAt, purifiedInitState_eq_prodState, reachableModesAt,
      Finset.sum_singleton, applyUnitary_onFirst_prodState]
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih (Nat.le_of_succ_le hk)
    set S : Finset (ZMod N) := reachableModesAt N exps k (Nat.le_of_succ_le hk)
    set n : ℤ := exps ⟨k, hk⟩
    set step : ZMod N := (n : ZMod N)
    set S' : Finset (ZMod N) := S ∪ S.image (fun m => m + step)
    let w : ZMod N → EuclideanSpace ℂ ((Bool × τ) × ω) := fun m =>
      (if m ∈ S then v m - ctrlEigenProj u (v m) else 0) +
      (if m - step ∈ S then ctrlEigenProj u (v (m - step)) else 0)
    have hshift_eq :
        applyUnitary (coherentPowerOracle N u hu n)
          (purifiedPowerEvalAt N u hu alg exps φ₀ k (Nat.le_of_succ_le hk)) =
        ∑ m ∈ S', prodState (w m) (fourierKet N m) := by
      rw [hv, applyUnitary_sum]
      simp_rw [applyUnitary_coherentPowerOracle_prodState_fourierKet, Finset.sum_add_distrib]
      have h1 : ∑ m ∈ S, prodState (v m - ctrlEigenProj u (v m)) (fourierKet N m) =
          ∑ m ∈ S',
            prodState (if m ∈ S then v m - ctrlEigenProj u (v m) else 0) (fourierKet N m) := by
        symm
        rw [← Finset.sum_subset (Finset.subset_union_left : S ⊆ S')]
        · refine Finset.sum_congr rfl fun m hm => by simp [hm]
        · intro m _ hm
          ext ⟨a, y⟩
          simp [hm, prodState_apply]
      have h2 : ∑ m ∈ S, prodState (ctrlEigenProj u (v m)) (fourierKet N (m + step)) =
          ∑ m ∈ S',
            prodState (if m - step ∈ S then ctrlEigenProj u (v (m - step)) else 0)
              (fourierKet N m) := by
        have hinj : Function.Injective (fun m : ZMod N => m + step) :=
          add_left_injective step
        have himg : ∑ m ∈ S, prodState (ctrlEigenProj u (v m)) (fourierKet N (m + step)) =
            ∑ m' ∈ S.image (fun m => m + step),
              prodState (ctrlEigenProj u (v (m' - step))) (fourierKet N m') := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          refine Finset.sum_congr rfl fun m _ => by simp
        rw [himg]
        symm
        rw [← Finset.sum_subset (Finset.subset_union_right : S.image (fun m => m + step) ⊆ S')]
        · refine Finset.sum_congr rfl fun m' hm' => ?_
          rw [Finset.mem_image] at hm'
          obtain ⟨m, hm, rfl⟩ := hm'
          simp [hm]
        · intro m' _ hm'
          have hnot : m' - step ∉ S := by
            intro hmem
            apply hm'
            exact Finset.mem_image.mpr ⟨m' - step, hmem, sub_add_cancel m' step⟩
          ext ⟨a, y⟩
          simp [hnot, prodState_apply]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Cslib.Quantum.prodState_add_left]
    refine ⟨fun m => applyUnitary (alg.unitaries ⟨k + 1, Nat.lt_succ_of_le hk⟩) (w m), ?_⟩
    rw [purifiedPowerEvalAt, evalScheduleAt]
    change applyUnitary (Cslib.Quantum.onFirst (κ := ZMod N)
        (alg.unitaries ⟨k + 1, Nat.lt_succ_of_le hk⟩))
        (applyUnitary (coherentPowerOracle N u hu n)
          (purifiedPowerEvalAt N u hu alg exps φ₀ k (Nat.le_of_succ_le hk))) = _
    rw [hshift_eq, applyUnitary_sum]
    refine Finset.sum_congr rfl fun m _ => applyUnitary_onFirst_prodState _ _ _

/-- **Remark 3.6 (Sparsity for power/inverse oracles, `main.tex:1060-1062`)**: the purified final
state under any power/inverse oracle schedule `exps : Fin q → ℤ` admits a normalized Fourier
representation supported on `reachableModes N exps`. -/
theorem purifiedPowerFinalState_sparse {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ)
    (hu : ‖u‖ = 1) (alg : OracleQuantumAlgorithm τ ω O q) (exps : Fin q → ℤ)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) (hφ₀ : ‖φ₀‖ = 1) :
    ∃ (c : ZMod N → ℂ) (ψ : ZMod N → EuclideanSpace ℂ ((Bool × τ) × ω)),
      (∀ k, ‖ψ k‖ = 1) ∧
      (∑ k ∈ reachableModes N exps, ‖c k‖ ^ 2 = 1) ∧
      purifiedPowerFinalState N u hu alg exps φ₀ =
        ∑ k ∈ reachableModes N exps, c k • prodState (ψ k) (fourierKet N k) := by
  obtain ⟨v, hv⟩ := purifiedPowerEvalAt_fourier_support N u hu alg exps φ₀ q le_rfl
  have hnorm : ‖purifiedPowerFinalState N u hu alg exps φ₀‖ = 1 := by
    rw [purifiedPowerFinalState, purifiedPowerEvalAt, norm_evalScheduleAt, norm_purifiedInitState,
      hφ₀]
  exact exists_normalized_fourier_decomp N (reachableModes N exps)
    (purifiedPowerFinalState N u hu alg exps φ₀) hnorm φ₀ hφ₀ v hv

/-- For standard unit-step queries `exps = fun _ => 1`, `reachableModesAt` equals the image of
`{0, …, k}` in `ZMod N`. -/
private theorem reachableModesAt_ones (N : ℕ) [NeZero N] {q : ℕ} (k : ℕ) (hk : k ≤ q) :
    reachableModesAt N (fun _ : Fin q => (1 : ℤ)) k hk =
      (Finset.univ : Finset (Fin (k + 1))).image (fun i : Fin (k + 1) => (i.val : ZMod N)) := by
  induction k with
  | zero =>
    ext m
    simp [reachableModesAt]
  | succ k ih =>
    rw [reachableModesAt, ih (Nat.le_of_succ_le hk)]
    ext m
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Int.cast_one]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
      · exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, rfl⟩
      · refine ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, ?_⟩
        simp
    · rintro ⟨i, rfl⟩
      rcases eq_or_ne i.val 0 with h0 | hne
      · left
        exact ⟨⟨0, Nat.zero_lt_succ k⟩, by simp [h0]⟩
      · right
        refine ⟨((i.val - 1 : ℕ) : ZMod N), ⟨⟨i.val - 1, by omega⟩, rfl⟩, ?_⟩
        have hpos : 1 ≤ i.val := Nat.pos_of_ne_zero hne
        have hadd : (i.val - 1) + 1 = i.val := Nat.sub_add_cancel hpos
        conv_rhs => rw [← hadd]
        push_cast
        rfl

/-- **Lemma 3.5 (`lem:sparse`, `main.tex:1033-1058`)**: for any `N ≥ 1` and `0 ≤ q ≤ N - 1`, the
purified final state of any `q`-query oracle-aided quantum algorithm admits a sparse Fourier
representation `∑_{k=0}^q α_k |ψ_k⟩_A |k̂⟩_C` with unit vectors `|ψ_k⟩` and
`∑_{k=0}^q |α_k|² = 1`. -/
theorem purifiedFinalState_sparse {q : ℕ} (N : ℕ) [NeZero N] (hq : q ≤ N - 1)
    (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1) (alg : OracleQuantumAlgorithm τ ω O q)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) (hφ₀ : ‖φ₀‖ = 1) :
    ∃ (α : Fin (q + 1) → ℂ) (ψ : Fin (q + 1) → EuclideanSpace ℂ ((Bool × τ) × ω)),
      (∀ k, ‖ψ k‖ = 1) ∧
      (∑ k : Fin (q + 1), ‖α k‖ ^ 2 = 1) ∧
      purifiedFinalState N u hu alg φ₀ =
        ∑ k : Fin (q + 1), α k • prodState (ψ k) (fourierKet N (k.val : ZMod N)) := by
  have hqN : q + 1 ≤ N := by
    have hpos : 1 ≤ N := NeZero.one_le
    omega
  obtain ⟨c, ψz, hψz, hc, hdecomp⟩ :=
    purifiedPowerFinalState_sparse N u hu alg (fun _ : Fin q => (1 : ℤ)) φ₀ hφ₀
  have hpf : purifiedFinalState N u hu alg φ₀ =
      purifiedPowerFinalState N u hu alg (fun _ : Fin q => (1 : ℤ)) φ₀ := by
    rw [purifiedFinalState_eq_evalAt, purifiedEvalAt_eq_evalAt, coherentOracle_eq_power_one,
      purifiedPowerFinalState, purifiedPowerEvalAt]
    exact (evalScheduleAt_const _ _ _ q le_rfl).symm
  have hmodes : reachableModes N (fun _ : Fin q => (1 : ℤ)) =
      (Finset.univ : Finset (Fin (q + 1))).image (fun k : Fin (q + 1) => (k.val : ZMod N)) :=
    reachableModesAt_ones N q le_rfl
  have hinj : Function.Injective (fun k : Fin (q + 1) => (k.val : ZMod N)) := by
    intro i j hij
    have hi : i.val < N := lt_of_lt_of_le i.isLt hqN
    have hj : j.val < N := lt_of_lt_of_le j.isLt hqN
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
    exact Fin.ext hval
  refine ⟨fun k => c (k.val : ZMod N), fun k => ψz (k.val : ZMod N),
    fun k => hψz (k.val : ZMod N), ?_, ?_⟩
  · rw [hmodes, Finset.sum_image (fun a _ b _ h => hinj h)] at hc
    exact hc
  · rw [hpf, hdecomp, hmodes, Finset.sum_image (fun a _ b _ h => hinj h)]

end PowerScheduleAndSparsity

section MainLowerBound

variable {τ ω : Type*} [Fintype τ] [DecidableEq τ] [Fintype ω] [DecidableEq ω]

omit [DecidableEq τ] [DecidableEq ω] in
/-- Core Cauchy–Schwarz bound (equations (1)–(5) of `main.tex:1072-1082`): any purified state
supported on a finite set `S` of Fourier modes achieves success probability at most `|S| / N`. -/
private theorem sum_norm_sq_jointProj_le_of_sparse {N : ℕ} [NeZero N]
    (readout : ((Bool × τ) × ω) → ZMod N) (S : Finset (ZMod N))
    (c : ZMod N → ℂ) (ψ : ZMod N → EuclideanSpace ℂ ((Bool × τ) × ω))
    (hψ : ∀ k ∈ S, ‖ψ k‖ = 1) (hc : ∑ k ∈ S, ‖c k‖ ^ 2 = 1)
    (Ψ : EuclideanSpace ℂ (((Bool × τ) × ω) × ZMod N))
    (hΨ : Ψ = ∑ k ∈ S, c k • prodState (ψ k) (fourierKet N k)) :
    ∑ y : ZMod N, ‖jointProj readout y Ψ‖ ^ 2 ≤ (S.card : ℝ) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hfket_norm : ∀ (k y : ZMod N), ‖(fourierKet N k).ofLp y‖ ^ 2 = (N : ℝ)⁻¹ := fun k y => by
    rw [fourierKet_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg N), ZMod.stdAddChar_apply, Circle.norm_coe, one_pow, mul_one]
  -- Step 1: Rewrite `‖(Π_O^y ⊗ Π_C^y) Ψ‖²` for each `y` using the sparse Fourier decomposition.
  have hstep1 : ∀ y : ZMod N,
      ‖jointProj readout y Ψ‖ ^ 2 =
        ‖∑ k ∈ S, (c k * (fourierKet N k).ofLp y) • outputProj readout y (ψ k)‖ ^ 2 := fun y => by
    have hj : jointProj readout y Ψ =
        prodState
          (∑ k ∈ S, (c k * (fourierKet N k).ofLp y) • outputProj readout y (ψ k)) (ket y) := by
      rw [hΨ, map_sum]
      have hterm : ∀ k ∈ S,
          jointProj readout y (c k • prodState (ψ k) (fourierKet N k)) =
            prodState ((c k * (fourierKet N k).ofLp y) • outputProj readout y (ψ k)) (ket y) :=
        fun k _ => by
          rw [map_smul, jointProj_prodState, ← Cslib.Quantum.prodState_smul_left, smul_smul]
      rw [Finset.sum_congr rfl hterm]
      ext ⟨a, z⟩
      simp [WithLp.ofLp_sum, prodState_apply]
    rw [hj, Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, mul_one]
  -- Step 2: Apply Lemma 2.9 (`norm_sum_smul_sq_le`) for each `y`.
  have hstep2 : ∀ y : ZMod N,
      ‖∑ k ∈ S, (c k * (fourierKet N k).ofLp y) • outputProj readout y (ψ k)‖ ^ 2 ≤
        (N : ℝ)⁻¹ * ∑ k ∈ S, ‖outputProj readout y (ψ k)‖ ^ 2 := fun y => by
    have hcs := norm_sum_smul_sq_le S (fun k => c k * (fourierKet N k).ofLp y)
      (fun k => outputProj readout y (ψ k))
    have hcoeff : ∑ k ∈ S, ‖c k * (fourierKet N k).ofLp y‖ ^ 2 = (N : ℝ)⁻¹ := by
      have hrew : ∀ k ∈ S, ‖c k * (fourierKet N k).ofLp y‖ ^ 2 = (N : ℝ)⁻¹ * ‖c k‖ ^ 2 :=
        fun k _ => by
          rw [norm_mul, mul_pow, hfket_norm k y, mul_comm]
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, hc, mul_one]
    rwa [hcoeff] at hcs
  -- Steps 3–5: Sum over `y`, swap sums, apply completeness of `Π_O^y`, and use `‖ψ k‖ = 1`.
  calc ∑ y : ZMod N, ‖jointProj readout y Ψ‖ ^ 2
      = ∑ y : ZMod N,
          ‖∑ k ∈ S, (c k * (fourierKet N k).ofLp y) • outputProj readout y (ψ k)‖ ^ 2 :=
          Finset.sum_congr rfl fun y _ => hstep1 y
    _ ≤ ∑ y : ZMod N, (N : ℝ)⁻¹ * ∑ k ∈ S, ‖outputProj readout y (ψ k)‖ ^ 2 :=
          Finset.sum_le_sum fun y _ => hstep2 y
    _ = (N : ℝ)⁻¹ * ∑ y : ZMod N, ∑ k ∈ S, ‖outputProj readout y (ψ k)‖ ^ 2 := by
          rw [← Finset.mul_sum]
    _ = (N : ℝ)⁻¹ * ∑ k ∈ S, ∑ y : ZMod N, ‖outputProj readout y (ψ k)‖ ^ 2 := by
          rw [Finset.sum_comm]
    _ = (N : ℝ)⁻¹ * ∑ k ∈ S, ‖ψ k‖ ^ 2 := by
          congr 1
          exact Finset.sum_congr rfl fun k _ => sum_norm_sq_outputProj readout (ψ k)
    _ = (N : ℝ)⁻¹ * ∑ _k ∈ S, (1 : ℝ) := by
          congr 1
          exact Finset.sum_congr rfl fun k hk => by rw [hψ k hk, one_pow]
    _ = (S.card : ℝ) / N := by
          simp [div_eq_inv_mul]

/-- **Remark 3.6 (Query lower bound with power/inverse oracles, `main.tex:1060-1062`)**:
any algorithm using power/inverse oracle queries `c-U_y^{exps j}` solves `PD_N` with probability
at most `(reachableModes N exps).card / N`. -/
theorem pdPowerSuccessProb_le {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (alg : OracleQuantumAlgorithm τ ω (ZMod N) q) (exps : Fin q → ℤ)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) (hφ₀ : ‖φ₀‖ = 1) :
    pdPowerSuccessProb N u hu alg exps φ₀ ≤ ((reachableModes N exps).card : ℝ) / N := by
  obtain ⟨c, ψ, hψ, hc, hdecomp⟩ := purifiedPowerFinalState_sparse N u hu alg exps φ₀ hφ₀
  rw [pdPowerSuccessProb_eq_purified]
  exact sum_norm_sq_jointProj_le_of_sparse alg.readout (reachableModes N exps) c ψ
    (fun k _ => hψ k) hc _ hdecomp

/-- **Theorem 3.2 (`thm:main`, Part 1, `main.tex:1017, 1064-1083`)**: for every `N ≥ 1` and every
`q ≥ 0`, every `q`-query oracle-aided quantum algorithm solves `PD_N` with probability at most
`(q + 1) / N`. -/
theorem pdSuccessProb_le {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (alg : OracleQuantumAlgorithm τ ω (ZMod N) q) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω))
    (hφ₀ : ‖φ₀‖ = 1) :
    pdSuccessProb N u hu alg φ₀ ≤ ((q : ℝ) + 1) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  by_cases hq : q ≤ N - 1
  · have hqN : q + 1 ≤ N := by
      have h1 : 1 ≤ N := NeZero.one_le
      omega
    have hpow : pdSuccessProb N u hu alg φ₀ =
        pdPowerSuccessProb N u hu alg (fun _ : Fin q => (1 : ℤ)) φ₀ := by
      rw [pdSuccessProb_eq_purified, pdPowerSuccessProb_eq_purified]
      have hpf : purifiedFinalState N u hu alg φ₀ =
          purifiedPowerFinalState N u hu alg (fun _ : Fin q => (1 : ℤ)) φ₀ := by
        rw [purifiedFinalState_eq_evalAt, purifiedEvalAt_eq_evalAt, coherentOracle_eq_power_one,
          purifiedPowerFinalState, purifiedPowerEvalAt]
        exact (evalScheduleAt_const _ _ _ q le_rfl).symm
      rw [hpf]
    have hcard : (reachableModes N (fun _ : Fin q => (1 : ℤ))).card ≤ q + 1 := by
      rw [reachableModes, reachableModesAt_ones N q le_rfl]
      exact (Finset.card_image_le).trans (by simp)
    calc pdSuccessProb N u hu alg φ₀
        = pdPowerSuccessProb N u hu alg (fun _ : Fin q => (1 : ℤ)) φ₀ := hpow
      _ ≤ ((reachableModes N (fun _ : Fin q => (1 : ℤ))).card : ℝ) / N :=
          pdPowerSuccessProb_le N u hu alg (fun _ : Fin q => (1 : ℤ)) φ₀ hφ₀
      _ ≤ ((q : ℝ) + 1) / N := by
          gcongr
          exact_mod_cast hcard
  · have hle : (N : ℝ) ≤ (q : ℝ) + 1 := by
      have : N ≤ q + 1 := by omega
      exact_mod_cast this
    calc pdSuccessProb N u hu alg φ₀
        ≤ 1 := pdSuccessProb_le_one N u hu alg φ₀ hφ₀
      _ = (N : ℝ) / N := (div_self (ne_of_gt hNpos)).symm
      _ ≤ ((q : ℝ) + 1) / N := by gcongr

/-- **Theorem 3.2 (`thm:main`, Part 2, exact form, `main.tex:1018`)**: any `q`-query algorithm
that `p`-solves `PD_N` satisfies `p * N - 1 ≤ q` (equivalently `p * N ≤ q + 1`). -/
theorem queries_ge_of_solvesPD {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (alg : OracleQuantumAlgorithm τ ω (ZMod N) q) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω))
    (hφ₀ : ‖φ₀‖ = 1) {p : ℝ} (hsol : SolvesPD N u hu alg φ₀ p) :
    p * N - 1 ≤ (q : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hle : p ≤ ((q : ℝ) + 1) / N :=
    ((solvesPD_iff N u hu alg φ₀ p).mp hsol).trans (pdSuccessProb_le N u hu alg φ₀ hφ₀)
  have hmul : p * N ≤ (q : ℝ) + 1 := (le_div_iff₀ hNpos).mp hle
  linarith

/-- **Theorem 3.2 (`thm:main`, Part 2, `Ω(pN)` form, `main.tex:1018`)**: whenever `2 ≤ p * N`,
every algorithm that `p`-solves `PD_N` makes at least `(1 / 2) * (p * N)` queries. -/
theorem queries_omega_of_solvesPD {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ)
    (hu : ‖u‖ = 1) (alg : OracleQuantumAlgorithm τ ω (ZMod N) q)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) (hφ₀ : ‖φ₀‖ = 1) {p : ℝ}
    (hsol : SolvesPD N u hu alg φ₀ p) (hpN : 2 ≤ p * N) :
    (1 / 2 : ℝ) * (p * N) ≤ (q : ℝ) := by
  have h := queries_ge_of_solvesPD N u hu alg φ₀ hφ₀ hsol
  linarith

end MainLowerBound

end Papers.arxiv_2304_02241
