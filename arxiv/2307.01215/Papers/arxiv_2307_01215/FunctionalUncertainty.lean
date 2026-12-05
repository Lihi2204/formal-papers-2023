module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Functional Donoho-Stark
   Approximate Support Uncertainty Principle", arXiv:2307.01215,
   https://arxiv.org/abs/2307.01215. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01215.POrthonormalBasis
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Fourier.ZMod

/-!
# Functional Donoho–Stark Approximate Support Uncertainty Principle

This module formalizes the main theorems and corollaries of Section 2 of K. Mahesh Krishna,
*Functional Donoho-Stark Approximate Support Uncertainty Principle* (`arXiv:2307.01215v1`):

- `maxPairingAbs`: the mutual coherence bound `max_{j,k} ‖f_j(ω_k)‖` between two
  `p`-orthonormal bases `({f_j}, {τ_j})` and `({g_k}, {ω_k})`.
- `operatorV` and `operatorW`: the restriction–analysis–synthesis operators
  `V = P_M θ_f θ_ω P_N` and `W = P_N θ_g θ_τ P_M` on `ℓ^p([n])`, together with their upper and
  lower operator-norm bounds (`operatorV_norm_le`, `le_operatorV_norm`, `operatorW_norm_le`,
  `le_operatorW_norm`).
- `functional_donohoStark_approximateSupport`: Theorem 2.4, establishing the
  asymmetric `p`-orthonormal approximate support inequalities (`\label{ADS}` and `\label{ADS2}`).
- `orthonormalBasisToPOrthonormalBasis`, `functional_donohoStark_hilbert`, and
  `finite_donohoStark_from_functional`: Corollary 2.5 specializing Theorem 2.4 to finite-dimensional
  Hilbert spaces (`p = q = 2`) and deducing the finite Fourier Donoho–Stark inequality
  (Theorem 1.3 `\label{FDSA}`) on `EuclideanSpace ℂ (ZMod d)`.
- `functional_donohoStark_le_one` and `functional_donohoStark_exactSupport`: Corollary 2.6
  (`ε + δ ≤ 1`) and Corollary 2.7 (`\label{SC}`, exact support `ε = δ = 0`).
- `nonHilbert_p3_nonvacuity_witness`: an intended-domain non-vacuity witness on the non-Hilbert
  Banach space `ℓ^3([2])` over `ℝ` (`p = 3`, `q = 3 / 2`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2307_01215

local instance instFactTwoLe : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

local instance instFactThreeLe : Fact (1 ≤ ENNReal.ofReal (3 : ℝ)) := ⟨by norm_num⟩

section Coherence

variable {n : ℕ} {p : ℝ} {𝕜 X : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]

/-- Maximum cross-pairing modulus `max_{j,k} ‖f_j(ω_k)‖` between the coordinate functionals of
`F` and the basis vectors of `G`. -/
@[expose] noncomputable def maxPairingAbs (F G : POrthonormalBasis n p 𝕜 X) : ℝ :=
  (((Finset.univ : Finset (Fin n × Fin n)).sup
    (fun jk ↦ ‖F.coordFunctional jk.1 (G.basis jk.2)‖₊) : ℝ≥0) : ℝ)

theorem maxPairingAbs_def (F G : POrthonormalBasis n p 𝕜 X) :
    maxPairingAbs F G =
      (((Finset.univ : Finset (Fin n × Fin n)).sup
        (fun jk ↦ ‖F.coordFunctional jk.1 (G.basis jk.2)‖₊) : ℝ≥0) : ℝ) :=
  rfl

/-- `maxPairingAbs F G` is always nonnegative. -/
theorem maxPairingAbs_nonneg (F G : POrthonormalBasis n p 𝕜 X) :
    0 ≤ maxPairingAbs F G :=
  NNReal.coe_nonneg _

/-- Every cross-pairing norm `‖f_j(ω_k)‖` is bounded above by `maxPairingAbs F G`. -/
theorem norm_coordFunctional_basis_le (F G : POrthonormalBasis n p 𝕜 X) (j k : Fin n) :
    ‖F.coordFunctional j (G.basis k)‖ ≤ maxPairingAbs F G :=
  NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun jk : Fin n × Fin n ↦ ‖F.coordFunctional jk.1 (G.basis jk.2)‖₊)
      (Finset.mem_univ (j, k)))

/-- When `0 < n`, `maxPairingAbs F G` is strictly positive. -/
theorem maxPairingAbs_pos (F G : POrthonormalBasis n p 𝕜 X) (hn : 0 < n) :
    0 < maxPairingAbs F G := by
  refine lt_of_le_of_ne (maxPairingAbs_nonneg F G) fun hzero ↦ ?_
  have hk₀ : G.basis ⟨0, hn⟩ ≠ 0 := G.basis.ne_zero ⟨0, hn⟩
  have hcoord : ∀ j : Fin n, F.coordFunctional j (G.basis ⟨0, hn⟩) = 0 := by
    intro j
    have hle := norm_coordFunctional_basis_le F G j ⟨0, hn⟩
    rw [← hzero] at hle
    exact norm_le_zero_iff.mp hle
  have hsum : G.basis ⟨0, hn⟩ = 0 := by
    rw [← F.thetaTauLinear_thetaFLinear (G.basis ⟨0, hn⟩)]
    simp [POrthonormalBasis.thetaTauLinear_apply, POrthonormalBasis.thetaFLinear_apply, hcoord]
  exact hk₀ hsum

end Coherence

section Operators

variable {n : ℕ} {p q ε δ : ℝ} {𝕜 X : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
  (F G : POrthonormalBasis n p 𝕜 X) [Fact (1 ≤ ENNReal.ofReal p)]

/-- The restricted cross-basis operator `V := P_M θ_f θ_ω P_N : ℓ^p([n]) →L[𝕜] ℓ^p([n])`. -/
@[expose] noncomputable def operatorV (M N : Finset (Fin n)) :
    ellP n p 𝕜 →L[𝕜] ellP n p 𝕜 :=
  (coordProj n p 𝕜 M).comp ((F.thetaF).comp ((G.thetaTau).comp (coordProj n p 𝕜 N)))

/-- The dual restricted cross-basis operator
`W := P_N θ_g θ_τ P_M : ℓ^p([n]) →L[𝕜] ℓ^p([n])`. -/
@[expose] noncomputable def operatorW (M N : Finset (Fin n)) :
    ellP n p 𝕜 →L[𝕜] ellP n p 𝕜 :=
  (coordProj n p 𝕜 N).comp ((G.thetaF).comp ((F.thetaTau).comp (coordProj n p 𝕜 M)))

theorem operatorV_def (M N : Finset (Fin n)) :
    operatorV F G M N =
      (coordProj n p 𝕜 M).comp ((F.thetaF).comp ((G.thetaTau).comp (coordProj n p 𝕜 N))) :=
  rfl

theorem operatorW_def (M N : Finset (Fin n)) :
    operatorW F G M N =
      (coordProj n p 𝕜 N).comp ((G.thetaF).comp ((F.thetaTau).comp (coordProj n p 𝕜 M))) :=
  rfl

/-- Coordinatewise formula for `operatorV F G M N z`. -/
@[simp]
theorem operatorV_apply (M N : Finset (Fin n))
    (z : ellP n p 𝕜) (j : Fin n) :
    WithLp.ofLp (operatorV F G M N z) j =
      if j ∈ M then ∑ k ∈ N, WithLp.ofLp z k * F.coordFunctional j (G.basis k) else 0 := by
  simp only [operatorV, ContinuousLinearMap.comp_apply, coordProj_apply,
    POrthonormalBasis.thetaTau_apply, map_sum, map_smul]
  by_cases hj : j ∈ M
  · simp [hj, Finset.sum_ite_mem]
  · simp [hj]

/-- Coordinatewise formula for `operatorW F G M N z`. -/
@[simp]
theorem operatorW_apply (M N : Finset (Fin n))
    (z : ellP n p 𝕜) (k : Fin n) :
    WithLp.ofLp (operatorW F G M N z) k =
      if k ∈ N then ∑ j ∈ M, WithLp.ofLp z j * G.coordFunctional k (F.basis j) else 0 :=
  operatorV_apply G F N M z k

omit F G [Fact (1 ≤ ENNReal.ofReal p)] in
private lemma sum_norm_le_norm_mul_card_rpow (hpq : p.HolderConjugate q)
    (N : Finset (Fin n)) (z : ellP n p 𝕜) :
    ∑ k ∈ N, ‖WithLp.ofLp z k‖ ≤ ‖z‖ * (N.card : ℝ) ^ ((1 : ℝ) / q) := by
  have hp0 : 0 < p := hpq.pos
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp0.le]
    exact hp0
  have hholder := Real.inner_le_Lp_mul_Lq N (fun k ↦ ‖WithLp.ofLp z k‖) (fun _ ↦ (1 : ℝ)) hpq
  simp only [mul_one, abs_norm, abs_one, Real.one_rpow, Finset.sum_const,
    nsmul_eq_mul] at hholder
  have hsub : ∑ k ∈ N, ‖WithLp.ofLp z k‖ ^ p ≤ ∑ k : Fin n, ‖WithLp.ofLp z k‖ ^ p :=
    Finset.sum_le_univ_sum_of_nonneg fun k ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hsub_rpow : (∑ k ∈ N, ‖WithLp.ofLp z k‖ ^ p) ^ ((1 : ℝ) / p) ≤ ‖z‖ := by
    rw [PiLp.norm_eq_sum hp_pos]
    simp only [ENNReal.toReal_ofReal hp0.le]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hsub (by positivity)
  exact hholder.trans
    (mul_le_mul_of_nonneg_right hsub_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Upper bound on `‖operatorV F G M N‖` via Hölder's inequality. -/
theorem operatorV_norm_le (hpq : p.HolderConjugate q)
    (M N : Finset (Fin n)) :
    ‖operatorV F G M N‖ ≤
      maxPairingAbs F G * (M.card : ℝ) ^ ((1 : ℝ) / p) * (N.card : ℝ) ^ ((1 : ℝ) / q) := by
  have hp0 : 0 < p := hpq.pos
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp0.le]
    exact hp0
  set C : ℝ :=
    maxPairingAbs F G * (M.card : ℝ) ^ ((1 : ℝ) / p) * (N.card : ℝ) ^ ((1 : ℝ) / q)
  have hC : 0 ≤ C := by
    have hm := maxPairingAbs_nonneg F G
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun z ↦ ?_
  refine (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) hp0).mp ?_
  have hnormV : ‖operatorV F G M N z‖ ^ p =
      ∑ j ∈ M, ‖∑ k ∈ N, WithLp.ofLp z k * F.coordFunctional j (G.basis k)‖ ^ p := by
    rw [PiLp.norm_eq_sum hp_pos]
    simp only [ENNReal.toReal_ofReal hp0.le]
    rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hp0.ne', Real.rpow_one, ← Finset.sum_sdiff (Finset.subset_univ M)]
    have hzero : ∑ j ∈ Finset.univ \ M, ‖WithLp.ofLp (operatorV F G M N z) j‖ ^ p = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjM : j ∉ M := (Finset.mem_sdiff.mp hj).2
      simp [hjM, Real.zero_rpow hp0.ne']
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [hj]
  have hterm : ∀ j ∈ M,
      ‖∑ k ∈ N, WithLp.ofLp z k * F.coordFunctional j (G.basis k)‖ ^ p ≤
        (maxPairingAbs F G) ^ p * (∑ k ∈ N, ‖WithLp.ofLp z k‖) ^ p := by
    intro j _
    have htri : ‖∑ k ∈ N, WithLp.ofLp z k * F.coordFunctional j (G.basis k)‖ ≤
        maxPairingAbs F G * ∑ k ∈ N, ‖WithLp.ofLp z k‖ := by
      calc
        ‖∑ k ∈ N, WithLp.ofLp z k * F.coordFunctional j (G.basis k)‖ ≤
            ∑ k ∈ N, ‖WithLp.ofLp z k * F.coordFunctional j (G.basis k)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ N, ‖WithLp.ofLp z k‖ * maxPairingAbs F G := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_coordFunctional_basis_le F G j k) (norm_nonneg _)
        _ = maxPairingAbs F G * ∑ k ∈ N, ‖WithLp.ofLp z k‖ := by
          rw [← Finset.sum_mul, mul_comm]
    calc
      ‖∑ k ∈ N, WithLp.ofLp z k * F.coordFunctional j (G.basis k)‖ ^ p ≤
          (maxPairingAbs F G * ∑ k ∈ N, ‖WithLp.ofLp z k‖) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) htri hp0.le
      _ = (maxPairingAbs F G) ^ p * (∑ k ∈ N, ‖WithLp.ofLp z k‖) ^ p :=
        Real.mul_rpow (maxPairingAbs_nonneg F G) (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)
  have hholder_p : (∑ k ∈ N, ‖WithLp.ofLp z k‖) ^ p ≤
      ‖z‖ ^ p * ((N.card : ℝ) ^ ((1 : ℝ) / q)) ^ p := by
    calc
      (∑ k ∈ N, ‖WithLp.ofLp z k‖) ^ p ≤
          (‖z‖ * (N.card : ℝ) ^ ((1 : ℝ) / q)) ^ p :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)
          (sum_norm_le_norm_mul_card_rpow hpq N z) hp0.le
      _ = ‖z‖ ^ p * ((N.card : ℝ) ^ ((1 : ℝ) / q)) ^ p :=
        Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hMcard : (M.card : ℝ) = ((M.card : ℝ) ^ ((1 : ℝ) / p)) ^ p := by
    rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hCpow : (C * ‖z‖) ^ p =
      (maxPairingAbs F G) ^ p * ((M.card : ℝ) ^ ((1 : ℝ) / p)) ^ p *
        ((N.card : ℝ) ^ ((1 : ℝ) / q)) ^ p * ‖z‖ ^ p := by
    have h1 : 0 ≤ maxPairingAbs F G * (M.card : ℝ) ^ ((1 : ℝ) / p) :=
      mul_nonneg (maxPairingAbs_nonneg F G) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have h2 : 0 ≤ (N.card : ℝ) ^ ((1 : ℝ) / q) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [show C * ‖z‖ =
      ((maxPairingAbs F G * (M.card : ℝ) ^ ((1 : ℝ) / p)) * (N.card : ℝ) ^ ((1 : ℝ) / q)) * ‖z‖
      by rfl, Real.mul_rpow (mul_nonneg h1 h2) (norm_nonneg _),
      Real.mul_rpow h1 h2, Real.mul_rpow (maxPairingAbs_nonneg F G)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  calc
    ‖operatorV F G M N z‖ ^ p =
        ∑ j ∈ M, ‖∑ k ∈ N, WithLp.ofLp z k * F.coordFunctional j (G.basis k)‖ ^ p := hnormV
    _ ≤ ∑ _j ∈ M, (maxPairingAbs F G) ^ p * (∑ k ∈ N, ‖WithLp.ofLp z k‖) ^ p :=
      Finset.sum_le_sum hterm
    _ = (M.card : ℝ) * ((maxPairingAbs F G) ^ p * (∑ k ∈ N, ‖WithLp.ofLp z k‖) ^ p) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M.card : ℝ) *
          ((maxPairingAbs F G) ^ p * (‖z‖ ^ p * ((N.card : ℝ) ^ ((1 : ℝ) / q)) ^ p)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hholder_p (Real.rpow_nonneg (maxPairingAbs_nonneg F G) _))
        (Nat.cast_nonneg _)
    _ = (C * ‖z‖) ^ p := by
      rw [hCpow, ← hMcard]
      ring

/-- Lower bound on `‖operatorV F G M N‖` from `ε`- and `δ`-approximate support. -/
theorem le_operatorV_norm {x : X} {M N : Finset (Fin n)}
    (hx : x ≠ 0) (hM : IsEpsSupportedLp ε (F.thetaF x) M)
    (hN : IsEpsSupportedLp δ (G.thetaF x) N) :
    max (1 - ε - δ) 0 ≤ ‖operatorV F G M N‖ := by
  have happrox : ‖F.thetaF x - operatorV F G M N (G.thetaF x)‖ ≤ (ε + δ) * ‖x‖ := by
    have h1 : ‖F.thetaF x - coordProj n p 𝕜 M (F.thetaF x)‖ ≤ ε * ‖x‖ := by
      simpa only [F.norm_thetaF] using hM.norm_sub_coordProj_le
    have h2 :
        ‖coordProj n p 𝕜 M (F.thetaF x) - operatorV F G M N (G.thetaF x)‖ ≤ δ * ‖x‖ := by
      have heq : coordProj n p 𝕜 M (F.thetaF x) - operatorV F G M N (G.thetaF x) =
          coordProj n p 𝕜 M
            (F.thetaF (G.thetaTau (G.thetaF x - coordProj n p 𝕜 N (G.thetaF x)))) := by
        rw [operatorV, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, map_sub, map_sub, map_sub, G.thetaTau_thetaF]
      rw [heq]
      calc
        ‖coordProj n p 𝕜 M
            (F.thetaF (G.thetaTau (G.thetaF x - coordProj n p 𝕜 N (G.thetaF x))))‖ ≤
            ‖F.thetaF (G.thetaTau (G.thetaF x - coordProj n p 𝕜 N (G.thetaF x)))‖ :=
          norm_coordProj_le M _
        _ = ‖G.thetaF x - coordProj n p 𝕜 N (G.thetaF x)‖ := by
          rw [F.norm_thetaF, G.norm_thetaTau]
        _ ≤ δ * ‖G.thetaF x‖ := hN.norm_sub_coordProj_le
        _ = δ * ‖x‖ := by rw [G.norm_thetaF]
    calc
      ‖F.thetaF x - operatorV F G M N (G.thetaF x)‖ ≤
          ‖F.thetaF x - coordProj n p 𝕜 M (F.thetaF x)‖ +
            ‖coordProj n p 𝕜 M (F.thetaF x) - operatorV F G M N (G.thetaF x)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε * ‖x‖ + δ * ‖x‖ := add_le_add h1 h2
      _ = (ε + δ) * ‖x‖ := by ring
  have hrev : ‖x‖ ≤ ‖operatorV F G M N (G.thetaF x)‖ + (ε + δ) * ‖x‖ := by
    calc
      ‖x‖ = ‖F.thetaF x‖ := (F.norm_thetaF x).symm
      _ ≤ ‖operatorV F G M N (G.thetaF x)‖ + ‖F.thetaF x - operatorV F G M N (G.thetaF x)‖ :=
        norm_le_norm_add_norm_sub' _ _
      _ ≤ ‖operatorV F G M N (G.thetaF x)‖ + (ε + δ) * ‖x‖ := add_le_add_right happrox _
  have hop : (1 - ε - δ) * ‖x‖ ≤ ‖operatorV F G M N‖ * ‖x‖ := by
    calc
      (1 - ε - δ) * ‖x‖ ≤ ‖operatorV F G M N (G.thetaF x)‖ := by linarith
      _ ≤ ‖operatorV F G M N‖ * ‖G.thetaF x‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖operatorV F G M N‖ * ‖x‖ := by rw [G.norm_thetaF]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  exact max_le (le_of_mul_le_mul_right hop hxpos) (norm_nonneg _)

/-- Upper bound on `‖operatorW F G M N‖` via Hölder's inequality. -/
theorem operatorW_norm_le (hpq : p.HolderConjugate q)
    (M N : Finset (Fin n)) :
    ‖operatorW F G M N‖ ≤
      maxPairingAbs G F * (M.card : ℝ) ^ ((1 : ℝ) / q) * (N.card : ℝ) ^ ((1 : ℝ) / p) := by
  simpa only [operatorW_def, operatorV_def, mul_right_comm] using
    operatorV_norm_le G F hpq N M

/-- Lower bound on `‖operatorW F G M N‖` from `ε`- and `δ`-approximate support. -/
theorem le_operatorW_norm {x : X} {M N : Finset (Fin n)}
    (hx : x ≠ 0) (hM : IsEpsSupportedLp ε (F.thetaF x) M)
    (hN : IsEpsSupportedLp δ (G.thetaF x) N) :
    max (1 - ε - δ) 0 ≤ ‖operatorW F G M N‖ := by
  have h := le_operatorV_norm G F hx hN hM
  simpa only [operatorW_def, operatorV_def, sub_right_comm] using h

include F in
omit G [Fact (1 ≤ ENNReal.ofReal p)] in
private lemma pos_of_basis_ne_zero {x : X} (hx : x ≠ 0) :
    0 < n := by
  by_contra hn
  have h0 : n = 0 := Nat.eq_zero_of_not_pos hn
  subst h0
  apply hx
  rw [← F.thetaTauLinear_thetaFLinear x]
  simp [POrthonormalBasis.thetaTauLinear_apply]

/-- **Theorem 2.4 — Functional Donoho–Stark Approximate Support Uncertainty
Principle**: if `x ∈ X \ {0}`, `θ_f x` is `ε`-supported on `M`, and `θ_g x` is `δ`-supported on
`N` in `ℓ^p([n])` (`1 < p < ∞`, conjugate `q`), then inequalities and hold simultaneously. -/
theorem functional_donohoStark_approximateSupport (hpq : p.HolderConjugate q)
    {x : X} {M N : Finset (Fin n)}
    (hx : x ≠ 0) (hM : IsEpsSupportedLp ε (F.thetaF x) M)
    (hN : IsEpsSupportedLp δ (G.thetaF x) N) :
    max (1 - ε - δ) 0 / maxPairingAbs F G ≤
        (M.card : ℝ) ^ ((1 : ℝ) / p) * (N.card : ℝ) ^ ((1 : ℝ) / q) ∧
      max (1 - ε - δ) 0 / maxPairingAbs G F ≤
        (M.card : ℝ) ^ ((1 : ℝ) / q) * (N.card : ℝ) ^ ((1 : ℝ) / p) := by
  have hn : 0 < n := pos_of_basis_ne_zero F hx
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (maxPairingAbs_pos F G hn)]
    calc
      max (1 - ε - δ) 0 ≤ ‖operatorV F G M N‖ := le_operatorV_norm F G hx hM hN
      _ ≤ maxPairingAbs F G * (M.card : ℝ) ^ ((1 : ℝ) / p) * (N.card : ℝ) ^ ((1 : ℝ) / q) :=
        operatorV_norm_le F G hpq M N
      _ = ((M.card : ℝ) ^ ((1 : ℝ) / p) * (N.card : ℝ) ^ ((1 : ℝ) / q)) * maxPairingAbs F G := by
        ring
  · rw [div_le_iff₀ (maxPairingAbs_pos G F hn)]
    calc
      max (1 - ε - δ) 0 ≤ ‖operatorW F G M N‖ := le_operatorW_norm F G hx hM hN
      _ ≤ maxPairingAbs G F * (M.card : ℝ) ^ ((1 : ℝ) / q) * (N.card : ℝ) ^ ((1 : ℝ) / p) :=
        operatorW_norm_le F G hpq M N
      _ = ((M.card : ℝ) ^ ((1 : ℝ) / q) * (N.card : ℝ) ^ ((1 : ℝ) / p)) * maxPairingAbs G F := by
        ring

/-- **Corollary 2.6**: specialization of Theorem 2.4 when `ε + δ ≤ 1`. -/
theorem functional_donohoStark_le_one (hpq : p.HolderConjugate q)
    {x : X} {M N : Finset (Fin n)}
    (hx : x ≠ 0) (hM : IsEpsSupportedLp ε (F.thetaF x) M)
    (hN : IsEpsSupportedLp δ (G.thetaF x) N) (hεδ : ε + δ ≤ 1) :
    (1 - ε - δ) / maxPairingAbs F G ≤
        (M.card : ℝ) ^ ((1 : ℝ) / p) * (N.card : ℝ) ^ ((1 : ℝ) / q) ∧
      (1 - ε - δ) / maxPairingAbs G F ≤
        (M.card : ℝ) ^ ((1 : ℝ) / q) * (N.card : ℝ) ^ ((1 : ℝ) / p) := by
  have hmax : max (1 - ε - δ) 0 = 1 - ε - δ := max_eq_left (by linarith)
  simpa only [hmax] using functional_donohoStark_approximateSupport F G hpq hx hM hN

/-- **Corollary 2.7**: exact-support specialization (`ε = 0`, `δ = 0`) of
Theorem 2.4. -/
theorem functional_donohoStark_exactSupport (hpq : p.HolderConjugate q)
    {x : X} {M N : Finset (Fin n)}
    (hx : x ≠ 0) (hM : IsEpsSupportedLp 0 (F.thetaF x) M)
    (hN : IsEpsSupportedLp 0 (G.thetaF x) N) :
    1 / maxPairingAbs F G ≤
        (M.card : ℝ) ^ ((1 : ℝ) / p) * (N.card : ℝ) ^ ((1 : ℝ) / q) ∧
      1 / maxPairingAbs G F ≤
        (M.card : ℝ) ^ ((1 : ℝ) / q) * (N.card : ℝ) ^ ((1 : ℝ) / p) := by
  simpa only [sub_zero] using functional_donohoStark_le_one F G hpq hx hM hN (by norm_num)

end Operators

section Hilbert

variable {n : ℕ} {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]

/-- Every orthonormal basis `{τ_j}_{j=1}^n` of a finite-dimensional Hilbert space `H` induces a
`2`-orthonormal basis with coordinate functionals `f_j(h) = ⟪τ_j, h⟫`. -/
@[expose] noncomputable def orthonormalBasisToPOrthonormalBasis
    (b : OrthonormalBasis (Fin n) 𝕜 H) : POrthonormalBasis n 2 𝕜 H where
  basis := b.toBasis
  norm_coordFunctional j := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul, LinearMap.coe_toContinuousLinearMap', Module.Basis.dualBasis_apply,
        b.coe_toBasis_repr_apply, b.repr_apply_apply]
      calc
        ‖⟪b j, x⟫_𝕜‖ ≤ ‖b j‖ * ‖x‖ := norm_inner_le_norm _ _
        _ = ‖x‖ := by rw [b.norm_eq_one, one_mul]
    · have hval : ‖(b.toBasis.dualBasis j).toContinuousLinearMap (b j)‖ = 1 := by
        simp [b.coe_toBasis_repr_apply]
      calc
        1 = ‖(b.toBasis.dualBasis j).toContinuousLinearMap (b j)‖ := hval.symm
        _ ≤ ‖(b.toBasis.dualBasis j).toContinuousLinearMap‖ * ‖b j‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ = ‖(b.toBasis.dualBasis j).toContinuousLinearMap‖ := by rw [b.norm_eq_one, mul_one]
  norm_basis j := by
    rw [b.coe_toBasis]
    exact b.norm_eq_one j
  norm_sum_basis a := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [b.coe_toBasis, b.sum_repr_symm (WithLp.toLp 2 a), b.repr.symm.norm_map,
      PiLp.norm_eq_sum h2]
    norm_num

@[simp]
theorem orthonormalBasisToPOrthonormalBasis_basis
    (b : OrthonormalBasis (Fin n) 𝕜 H) (j : Fin n) :
    (orthonormalBasisToPOrthonormalBasis b).basis j = b j :=
  rfl

theorem orthonormalBasisToPOrthonormalBasis_coordFunctional
    (b : OrthonormalBasis (Fin n) 𝕜 H) (j : Fin n) (x : H) :
    (orthonormalBasisToPOrthonormalBasis b).coordFunctional j x = ⟪b j, x⟫_𝕜 := by
  rw [POrthonormalBasis.coordFunctional_apply]
  simp [orthonormalBasisToPOrthonormalBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]

theorem orthonormalBasisToPOrthonormalBasis_thetaF_apply
    (b : OrthonormalBasis (Fin n) 𝕜 H) (x : H) (j : Fin n) :
    WithLp.ofLp ((orthonormalBasisToPOrthonormalBasis b).thetaF x) j = ⟪b j, x⟫_𝕜 :=
  orthonormalBasisToPOrthonormalBasis_coordFunctional b j x

/-- Maximum inner-product modulus `max_{j,k} ‖⟪τ_j, ω_k⟫‖` between two orthonormal bases. -/
@[expose] noncomputable def maxOrthonormalPairingAbs
    (τ ω : OrthonormalBasis (Fin n) 𝕜 H) : ℝ :=
  (((Finset.univ : Finset (Fin n × Fin n)).sup
    (fun jk : Fin n × Fin n ↦ ‖⟪τ jk.1, ω jk.2⟫_𝕜‖₊) : ℝ≥0) : ℝ)

omit [FiniteDimensional 𝕜 H] in
theorem maxOrthonormalPairingAbs_def (τ ω : OrthonormalBasis (Fin n) 𝕜 H) :
    maxOrthonormalPairingAbs τ ω =
      (((Finset.univ : Finset (Fin n × Fin n)).sup
        (fun jk : Fin n × Fin n ↦ ‖⟪τ jk.1, ω jk.2⟫_𝕜‖₊) : ℝ≥0) : ℝ) :=
  rfl

omit [FiniteDimensional 𝕜 H] in
theorem maxOrthonormalPairingAbs_nonneg (τ ω : OrthonormalBasis (Fin n) 𝕜 H) :
    0 ≤ maxOrthonormalPairingAbs τ ω :=
  NNReal.coe_nonneg ((Finset.univ : Finset (Fin n × Fin n)).sup
    (fun jk : Fin n × Fin n ↦ ‖⟪τ jk.1, ω jk.2⟫_𝕜‖₊))

omit [FiniteDimensional 𝕜 H] in
theorem norm_inner_basis_le (τ ω : OrthonormalBasis (Fin n) 𝕜 H) (j k : Fin n) :
    ‖⟪τ j, ω k⟫_𝕜‖ ≤ maxOrthonormalPairingAbs τ ω := by
  rw [maxOrthonormalPairingAbs_def, ← coe_nnNorm, NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun jk : Fin n × Fin n ↦ ‖⟪τ jk.1, ω jk.2⟫_𝕜‖₊)
    (Finset.mem_univ (j, k))

theorem maxOrthonormalPairingAbs_pos (τ ω : OrthonormalBasis (Fin n) 𝕜 H) (hn : 0 < n) :
    0 < maxOrthonormalPairingAbs τ ω := by
  have h := maxPairingAbs_pos (orthonormalBasisToPOrthonormalBasis τ)
    (orthonormalBasisToPOrthonormalBasis ω) hn
  have heq : maxPairingAbs (orthonormalBasisToPOrthonormalBasis τ)
      (orthonormalBasisToPOrthonormalBasis ω) = maxOrthonormalPairingAbs τ ω := by
    rw [maxPairingAbs_def, maxOrthonormalPairingAbs_def]
    congr 2
    ext jk
    rw [coe_nnNorm, coe_nnNorm, orthonormalBasisToPOrthonormalBasis_coordFunctional,
      orthonormalBasisToPOrthonormalBasis_basis]
  rwa [heq] at h

/-- **Corollary 2.5**: Hilbert-space specialization (`p = q = 2`) of Theorem 2.4. -/
theorem functional_donohoStark_hilbert {ε δ : ℝ}
    (τ ω : OrthonormalBasis (Fin n) 𝕜 H) {h : H} {M N : Finset (Fin n)}
    (hh : h ≠ 0)
    (hM : IsEpsSupportedLp ε ((orthonormalBasisToPOrthonormalBasis τ).thetaF h) M)
    (hN : IsEpsSupportedLp δ ((orthonormalBasisToPOrthonormalBasis ω).thetaF h) N) :
    max (1 - ε - δ) 0 ^ 2 / (maxOrthonormalPairingAbs τ ω) ^ 2 ≤
      (M.card : ℝ) * (N.card : ℝ) := by
  have hthm := (functional_donohoStark_approximateSupport
    (orthonormalBasisToPOrthonormalBasis τ) (orthonormalBasisToPOrthonormalBasis ω)
    Real.HolderConjugate.two_two hh hM hN).1
  have hpair : maxPairingAbs (orthonormalBasisToPOrthonormalBasis τ)
      (orthonormalBasisToPOrthonormalBasis ω) = maxOrthonormalPairingAbs τ ω := by
    rw [maxPairingAbs_def, maxOrthonormalPairingAbs_def]
    congr 2
    ext jk
    rw [coe_nnNorm, coe_nnNorm, orthonormalBasisToPOrthonormalBasis_coordFunctional,
      orthonormalBasisToPOrthonormalBasis_basis]
  rw [hpair] at hthm
  have hlhs_nonneg : 0 ≤ max (1 - ε - δ) 0 / maxOrthonormalPairingAbs τ ω :=
    div_nonneg (le_max_right _ _) (maxOrthonormalPairingAbs_nonneg τ ω)
  have hsq : (max (1 - ε - δ) 0 / maxOrthonormalPairingAbs τ ω) ^ 2 ≤
      ((M.card : ℝ) ^ ((1 : ℝ) / 2) * (N.card : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 :=
    pow_le_pow_left₀ hlhs_nonneg hthm 2
  have hMsq : ((M.card : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (M.card : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hNsq : ((N.card : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (N.card : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [div_pow, mul_pow, hMsq, hNsq] at hsq
  exact hsq

/-- **Corollary 2.5 (`ε + δ ≤ 1` form)**: Hilbert-space specialization with `(1 - ε - δ)^2`. -/
theorem functional_donohoStark_hilbert_le_one {ε δ : ℝ}
    (τ ω : OrthonormalBasis (Fin n) 𝕜 H) {h : H} {M N : Finset (Fin n)}
    (hh : h ≠ 0)
    (hM : IsEpsSupportedLp ε ((orthonormalBasisToPOrthonormalBasis τ).thetaF h) M)
    (hN : IsEpsSupportedLp δ ((orthonormalBasisToPOrthonormalBasis ω).thetaF h) N)
    (hεδ : ε + δ ≤ 1) :
    (1 - ε - δ) ^ 2 / (maxOrthonormalPairingAbs τ ω) ^ 2 ≤
      (M.card : ℝ) * (N.card : ℝ) := by
  have hmax : max (1 - ε - δ) 0 = 1 - ε - δ := max_eq_left (by linarith)
  simpa only [hmax] using functional_donohoStark_hilbert τ ω hh hM hN

end Hilbert

section FiniteFourier

/-- The standard basis of `EuclideanSpace ℂ (ZMod d)`, indexed by `Fin d`. -/
@[expose] noncomputable def stdBasisZMod (d : ℕ) [NeZero d] :
    OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (ZMod d)) :=
  (EuclideanSpace.basisFun (ZMod d) ℂ).reindex (ZMod.finEquiv d).toEquiv.symm

private lemma norm_stdAddChar_eq_one (d : ℕ) [NeZero d] (y : ZMod d) :
    ‖ZMod.stdAddChar y‖ = 1 := by
  simp [ZMod.stdAddChar_apply]

private lemma star_stdAddChar_eq (d : ℕ) [NeZero d] (y : ZMod d) :
    star (ZMod.stdAddChar y) = ZMod.stdAddChar (-y) := by
  have h1 : ZMod.stdAddChar y * star (ZMod.stdAddChar y) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_stdAddChar_eq_one]
    norm_num
  have h2 : ZMod.stdAddChar y * ZMod.stdAddChar (-y) = 1 := by
    rw [← ZMod.stdAddChar.map_add_eq_mul, add_neg_cancel, ZMod.stdAddChar.map_zero_eq_one]
  have hne : ZMod.stdAddChar y ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma sum_stdAddChar_mul_eq_ite (d : ℕ) [NeZero d] (m : ZMod d) :
    ∑ x : ZMod d, ZMod.stdAddChar (x * m) = if m = 0 then (d : ℂ) else 0 := by
  have h1 : (fun _ : ZMod d ↦ (1 : ℂ)) = ZMod.dft (Pi.single (0 : ZMod d) (1 : ℂ)) := by
    ext x
    simp [ZMod.dft_apply, Pi.single_apply]
  have hsum : ∑ x : ZMod d, ZMod.stdAddChar (x * m) =
      ZMod.dft (fun _ : ZMod d ↦ (1 : ℂ)) (-m) := by
    simp [ZMod.dft_apply]
  rw [hsum, h1, ZMod.dft_dft]
  by_cases hm : m = 0
  · subst hm
    simp
  · simp [hm]

/-- Forward unitary discrete Fourier linear map on `EuclideanSpace ℂ (ZMod d)`. -/
@[expose] noncomputable def unitaryDftZModMap (d : ℕ) [NeZero d] :
    EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d) where
  toFun f := WithLp.toLp 2 fun k : ZMod d ↦
    ((Real.sqrt d : ℂ)⁻¹) * ZMod.dft (WithLp.ofLp f) k
  map_add' f g := by
    ext k
    simp [WithLp.ofLp_add, map_add, mul_add]
  map_smul' c f := by
    ext k
    simp [WithLp.ofLp_smul, map_smul, smul_eq_mul, mul_left_comm]

/-- Inverse unitary discrete Fourier linear map on `EuclideanSpace ℂ (ZMod d)`. -/
@[expose] noncomputable def invUnitaryDftZModMap (d : ℕ) [NeZero d] :
    EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d) where
  toFun g := WithLp.toLp 2 fun x : ZMod d ↦
    ((Real.sqrt d : ℂ)⁻¹) * ZMod.dft (WithLp.ofLp g) (-x)
  map_add' f g := by
    ext x
    simp [WithLp.ofLp_add, map_add, mul_add]
  map_smul' c f := by
    ext x
    simp [WithLp.ofLp_smul, map_smul, smul_eq_mul, mul_left_comm]

/-- Unitary discrete Fourier linear isometry equivalence on `EuclideanSpace ℂ (ZMod d)`. -/
@[expose] noncomputable def unitaryDftZModEquiv (d : ℕ) [NeZero d] :
    EuclideanSpace ℂ (ZMod d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod d) where
  toLinearMap := unitaryDftZModMap d
  invFun := invUnitaryDftZModMap d
  left_inv f := by
    ext x
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    change ((Real.sqrt d : ℂ)⁻¹) *
        ZMod.dft (fun k : ZMod d ↦ ((Real.sqrt d : ℂ)⁻¹) * ZMod.dft (WithLp.ofLp f) k) (-x) =
      WithLp.ofLp f x
    have hdft_smul : ZMod.dft (fun k : ZMod d ↦ ((Real.sqrt d : ℂ)⁻¹) * ZMod.dft (WithLp.ofLp f) k)
        (-x) = ((Real.sqrt d : ℂ)⁻¹) * ZMod.dft (ZMod.dft (WithLp.ofLp f)) (-x) := by
      have hfn : (fun k : ZMod d ↦ ((Real.sqrt d : ℂ)⁻¹) * ZMod.dft (WithLp.ofLp f) k) =
          ((Real.sqrt d : ℂ)⁻¹) • ZMod.dft (WithLp.ofLp f) := rfl
      rw [hfn, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [hdft_smul, ZMod.dft_dft]
    simp only [neg_neg, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hd_pos.le, Complex.ofReal_natCast, inv_mul_cancel₀ hd_ne, one_mul]
  right_inv g := by
    ext k
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    change ((Real.sqrt d : ℂ)⁻¹) *
        ZMod.dft (fun x : ZMod d ↦ ((Real.sqrt d : ℂ)⁻¹) * ZMod.dft (WithLp.ofLp g) (-x)) k =
      WithLp.ofLp g k
    have hdft_smul :
        ZMod.dft (fun x : ZMod d ↦ ((Real.sqrt d : ℂ)⁻¹) * ZMod.dft (WithLp.ofLp g) (-x)) k =
          ((Real.sqrt d : ℂ)⁻¹) * ZMod.dft (fun x : ZMod d ↦ ZMod.dft (WithLp.ofLp g) (-x)) k := by
      have hfn : (fun x : ZMod d ↦ ((Real.sqrt d : ℂ)⁻¹) * ZMod.dft (WithLp.ofLp g) (-x)) =
          ((Real.sqrt d : ℂ)⁻¹) • (fun x : ZMod d ↦ ZMod.dft (WithLp.ofLp g) (-x)) := rfl
      rw [hfn, map_smul, Pi.smul_apply, smul_eq_mul]
    have hdft_neg : ZMod.dft (fun x : ZMod d ↦ ZMod.dft (WithLp.ofLp g) (-x)) k =
        ZMod.dft (ZMod.dft (WithLp.ofLp g)) (-k) := by
      simp only [ZMod.dft_apply]
      refine Fintype.sum_equiv (Equiv.neg (ZMod d)) _ _ fun x ↦ ?_
      simp [mul_neg, neg_mul]
    rw [hdft_smul, hdft_neg, ZMod.dft_dft]
    simp only [neg_neg, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hd_pos.le, Complex.ofReal_natCast, inv_mul_cancel₀ hd_ne, one_mul]
  norm_map' f := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    change ∑ x : ZMod d, ‖((Real.sqrt d : ℂ)⁻¹) * ZMod.dft (WithLp.ofLp f) x‖ ^ 2 =
      ∑ x : ZMod d, ‖WithLp.ofLp f x‖ ^ 2
    have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    have hC : ((∑ k : ZMod d, ‖ZMod.dft (WithLp.ofLp f) k‖ ^ 2 : ℝ) : ℂ) =
        (((d : ℝ) * ∑ x : ZMod d, ‖WithLp.ofLp f x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
      simp_rw [hnorm_sq, ZMod.dft_apply, smul_eq_mul, map_sum,
        map_mul, starRingEnd_apply, star_stdAddChar_eq d, neg_neg, ← starRingEnd_apply]
      calc
        ∑ k : ZMod d, (∑ x : ZMod d, ZMod.stdAddChar (-(x * k)) * WithLp.ofLp f x) *
            (∑ y : ZMod d, ZMod.stdAddChar (y * k) * starRingEnd ℂ (WithLp.ofLp f y)) =
            ∑ k : ZMod d, ∑ x : ZMod d, ∑ y : ZMod d,
              WithLp.ofLp f x * starRingEnd ℂ (WithLp.ofLp f y) *
                ZMod.stdAddChar (k * (y - x)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have heq : ZMod.stdAddChar (-(x * k)) * ZMod.stdAddChar (y * k) =
              ZMod.stdAddChar (k * (y - x)) := by
            rw [← ZMod.stdAddChar.map_add_eq_mul]
            congr 1
            ring
          calc
            ZMod.stdAddChar (-(x * k)) * WithLp.ofLp f x *
                (ZMod.stdAddChar (y * k) * starRingEnd ℂ (WithLp.ofLp f y)) =
                WithLp.ofLp f x * starRingEnd ℂ (WithLp.ofLp f y) *
                  (ZMod.stdAddChar (-(x * k)) * ZMod.stdAddChar (y * k)) := by ring
            _ = WithLp.ofLp f x * starRingEnd ℂ (WithLp.ofLp f y) *
                  ZMod.stdAddChar (k * (y - x)) := by rw [heq]
        _ = ∑ x : ZMod d, ∑ y : ZMod d,
              WithLp.ofLp f x * starRingEnd ℂ (WithLp.ofLp f y) *
                ∑ k : ZMod d, ZMod.stdAddChar (k * (y - x)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.mul_sum]
        _ = (d : ℂ) * ∑ x : ZMod d, WithLp.ofLp f x * starRingEnd ℂ (WithLp.ofLp f x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_eq_single x
            (fun y _ hyx ↦ by simp [sum_stdAddChar_mul_eq_ite, sub_eq_zero.not.mpr hyx])
            (fun hx ↦ (hx (Finset.mem_univ x)).elim)]
          simp only [sum_stdAddChar_mul_eq_ite, sub_self, ite_true]
          ring
    have hterm : ∀ x : ZMod d,
        ‖((Real.sqrt d : ℂ)⁻¹) * ZMod.dft (WithLp.ofLp f) x‖ ^ 2 =
          (d : ℝ)⁻¹ * ‖ZMod.dft (WithLp.ofLp f) x‖ ^ 2 := by
      intro x
      rw [norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hd_pos.le]
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.mul_sum,
      Complex.ofReal_injective hC, ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]

/-- The unitary discrete Fourier orthonormal basis of `EuclideanSpace ℂ (ZMod d)`, indexed by
`Fin d`. -/
@[expose] noncomputable def fourierBasisZMod (d : ℕ) [NeZero d] :
    OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (ZMod d)) :=
  (OrthonormalBasis.ofRepr (unitaryDftZModEquiv d)).reindex (ZMod.finEquiv d).toEquiv.symm

/-- Every pairing `‖⟪stdBasisZMod d j, fourierBasisZMod d k⟫‖` equals `(Real.sqrt d)⁻¹`, so
`maxOrthonormalPairingAbs (stdBasisZMod d) (fourierBasisZMod d) = (Real.sqrt d)⁻¹`. -/
theorem maxOrthonormalPairingAbs_std_fourier (d : ℕ) [NeZero d] :
    maxOrthonormalPairingAbs (stdBasisZMod d) (fourierBasisZMod d) = (Real.sqrt d)⁻¹ := by
  have hnorm : ∀ j k : Fin d,
      ‖⟪stdBasisZMod d j, fourierBasisZMod d k⟫_ℂ‖ = (Real.sqrt d)⁻¹ := by
    intro j k
    rw [stdBasisZMod, fourierBasisZMod, OrthonormalBasis.reindex_apply,
      OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_inner, OrthonormalBasis.coe_ofRepr]
    simp only [Equiv.symm_symm]
    have hval : ((unitaryDftZModEquiv d).symm
        (EuclideanSpace.single ((ZMod.finEquiv d).toEquiv k) (1 : ℂ)))
        ((ZMod.finEquiv d).toEquiv j) =
        ((Real.sqrt d : ℂ)⁻¹) *
          ZMod.stdAddChar (ZMod.finEquiv d j * ZMod.finEquiv d k) := by
      change ((Real.sqrt d : ℂ)⁻¹) *
          ZMod.dft (WithLp.ofLp (EuclideanSpace.single (ZMod.finEquiv d k) (1 : ℂ)))
            (-(ZMod.finEquiv d j)) = _
      simp [ZMod.dft_apply, Pi.single_apply, mul_comm]
    rw [hval, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_stdAddChar_eq_one, mul_one]
  refine le_antisymm ?_ ?_
  · have hnonneg : 0 ≤ (Real.sqrt d)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    rw [maxOrthonormalPairingAbs_def, ← Real.coe_toNNReal ((Real.sqrt d)⁻¹) hnonneg,
      NNReal.coe_le_coe]
    refine Finset.sup_le fun jk _ ↦ ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hnonneg, coe_nnNorm, hnorm]
  · have hd : 0 < d := NeZero.pos d
    have hle := norm_inner_basis_le (stdBasisZMod d) (fourierBasisZMod d) ⟨0, hd⟩ ⟨0, hd⟩
    rwa [hnorm] at hle

/-- **Theorem 1.3 from Corollary 2.5**: specializing Corollary 2.5 on
`EuclideanSpace ℂ (ZMod d)` to the standard basis and unitary Fourier basis yields
`d * max (1 - ε - δ) 0 ^ 2 ≤ M.card * N.card`. -/
theorem finite_donohoStark_from_functional (d : ℕ) [NeZero d] {ε δ : ℝ}
    {h : EuclideanSpace ℂ (ZMod d)} {M N : Finset (Fin d)}
    (hh : h ≠ 0)
    (hM : IsEpsSupportedLp ε
      ((orthonormalBasisToPOrthonormalBasis (stdBasisZMod d)).thetaF h) M)
    (hN : IsEpsSupportedLp δ
      ((orthonormalBasisToPOrthonormalBasis (fourierBasisZMod d)).thetaF h) N) :
    (d : ℝ) * max (1 - ε - δ) 0 ^ 2 ≤ (M.card : ℝ) * (N.card : ℝ) := by
  have hd_nonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hhilb := functional_donohoStark_hilbert (stdBasisZMod d) (fourierBasisZMod d) hh hM hN
  rw [maxOrthonormalPairingAbs_std_fourier, inv_pow, Real.sq_sqrt hd_nonneg, div_inv_eq_mul,
    mul_comm] at hhilb
  exact hhilb

end FiniteFourier

section NonVacuity

private noncomputable def signedSwapL3 : ellP 2 (3 : ℝ) ℝ ≃ₗᵢ[ℝ] ellP 2 (3 : ℝ) ℝ where
  toFun a := WithLp.toLp (ENNReal.ofReal 3) ![-(WithLp.ofLp a 1), WithLp.ofLp a 0]
  invFun b := WithLp.toLp (ENNReal.ofReal 3) ![WithLp.ofLp b 1, -(WithLp.ofLp b 0)]
  left_inv a := by
    ext i
    fin_cases i <;> simp
  right_inv b := by
    ext i
    fin_cases i <;> simp
  map_add' a b := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c a := by
    ext i
    fin_cases i <;> simp
  norm_map' a := by
    have h3 : (0 : ℝ) < (ENNReal.ofReal (3 : ℝ)).toReal := by norm_num
    rw [PiLp.norm_eq_sum h3, PiLp.norm_eq_sum h3]
    simp [Fin.sum_univ_two, add_comm]

private noncomputable def signedSwapBasisL3 :
    POrthonormalBasis 2 (3 : ℝ) ℝ (ellP 2 (3 : ℝ) ℝ) where
  basis := (canonicalPOrthonormalBasis 2 (3 : ℝ) ℝ).basis.map signedSwapL3.toLinearEquiv
  norm_coordFunctional j := by
    let F := canonicalPOrthonormalBasis 2 (3 : ℝ) ℝ
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
      have hrepr :
          ((F.basis.map signedSwapL3.toLinearEquiv).dualBasis j).toContinuousLinearMap a =
            F.coordFunctional j (signedSwapL3.symm a) := by
        simp only [LinearMap.coe_toContinuousLinearMap', Module.Basis.dualBasis_apply,
          Module.Basis.map_repr, LinearEquiv.trans_apply, POrthonormalBasis.coordFunctional_apply]
        rfl
      rw [one_mul, hrepr]
      calc
        ‖F.coordFunctional j (signedSwapL3.symm a)‖ ≤
            ‖F.coordFunctional j‖ * ‖signedSwapL3.symm a‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖a‖ := by rw [F.norm_coordFunctional_eq, one_mul, signedSwapL3.symm.norm_map]
    · let y := signedSwapL3 (F.basis j)
      have hy : ‖y‖ = 1 := by
        rw [signedSwapL3.norm_map, F.norm_basis]
      have hval :
          ‖((F.basis.map signedSwapL3.toLinearEquiv).dualBasis j).toContinuousLinearMap y‖ = 1 := by
        simp [y]
      calc
        1 = ‖((F.basis.map signedSwapL3.toLinearEquiv).dualBasis j).toContinuousLinearMap y‖ :=
          hval.symm
        _ ≤ ‖((F.basis.map signedSwapL3.toLinearEquiv).dualBasis j).toContinuousLinearMap‖ * ‖y‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ = ‖((F.basis.map signedSwapL3.toLinearEquiv).dualBasis j).toContinuousLinearMap‖ := by
          rw [hy, mul_one]
  norm_basis j := by
    simp [signedSwapL3.norm_map]
  norm_sum_basis a := by
    let F := canonicalPOrthonormalBasis 2 (3 : ℝ) ℝ
    have hsum : ∑ j : Fin 2, a j • (F.basis.map signedSwapL3.toLinearEquiv) j =
        signedSwapL3 (∑ j : Fin 2, a j • F.basis j) := by
      simp [map_smul]
    rw [hsum, signedSwapL3.norm_map, F.norm_sum_basis]

/-- Intended-domain non-vacuity witness for Theorem 2.4 on the non-Hilbert Banach space `ℓ^3([2])`
over `ℝ` (`p = 3 ≠ 2`, conjugate index `q = 3 / 2`): there exist two `3`-orthonormal bases `F`, `G`
of `ellP 2 3 ℝ`, a nonzero vector `x`, subsets `M, N`, and `ε, δ` satisfying all hypotheses of
`functional_donohoStark_approximateSupport` jointly. -/
theorem nonHilbert_p3_nonvacuity_witness :
    ∃ (F G : POrthonormalBasis 2 (3 : ℝ) ℝ (ellP 2 (3 : ℝ) ℝ))
      (x : ellP 2 (3 : ℝ) ℝ) (M N : Finset (Fin 2)) (ε δ : ℝ),
      (3 : ℝ).HolderConjugate (3 / 2 : ℝ) ∧
      x ≠ 0 ∧
      IsEpsSupportedLp ε (F.thetaF x) M ∧
      IsEpsSupportedLp δ (G.thetaF x) N := by
  let F := canonicalPOrthonormalBasis 2 (3 : ℝ) ℝ
  let G := signedSwapBasisL3
  let x := F.basis 0
  have hpq : (3 : ℝ).HolderConjugate (3 / 2 : ℝ) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hx : x ≠ 0 := F.basis.ne_zero 0
  have hM : IsEpsSupportedLp 0 (F.thetaF x) {0} := by
    refine ⟨le_rfl, zero_lt_one, ?_⟩
    have hsdiff : Finset.univ \ ({0} : Finset (Fin 2)) = {1} := by decide
    rw [hsdiff, Finset.sum_singleton, POrthonormalBasis.thetaF_apply, F.coordFunctional_basis]
    simp [Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0)]
  have hN : IsEpsSupportedLp 0 (G.thetaF x) {1} := by
    refine ⟨le_rfl, zero_lt_one, ?_⟩
    have hsdiff : Finset.univ \ ({1} : Finset (Fin 2)) = {0} := by decide
    rw [hsdiff, Finset.sum_singleton, POrthonormalBasis.thetaF_apply]
    have hx_eq : x = -(G.basis 1) := by
      ext i
      fin_cases i <;>
        simp [x, F, G, signedSwapBasisL3, signedSwapL3, canonicalPOrthonormalBasis_basis]
    rw [hx_eq, map_neg, G.coordFunctional_basis]
    simp [Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0)]
  exact ⟨F, G, x, {0}, {1}, 0, 0, hpq, hx, hM, hN⟩

end NonVacuity

end Papers.arxiv_2307_01215
