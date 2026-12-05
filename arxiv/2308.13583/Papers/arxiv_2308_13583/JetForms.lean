module

/-
Source paper attribution (adapted work):
- Title: Orthogonality of the big -1 Jacobi polynomials for non-standard parameters
- Authors: Howard S. Cohl, Roberto S. Costas-Santos
- Source: https://arxiv.org/abs/2308.13583 (arXiv:2308.13583v1)
- Copyright / Dedication: CC0 1.0 Public Domain Dedication (2023) by the authors
- License: Creative Commons CC0 1.0 Universal
  https://creativecommons.org/publicdomain/zero/1.0/
  https://creativecommons.org/publicdomain/zero/1.0/legalcode
- Warranty disclaimer: Provided "as-is" without warranty of any kind (CC0 1.0 Section 4).
- Adaptation notice: This AI-generated Lean 4 module is an adaptation of the source paper above.
- Non-endorsement: The authors and creators do not endorse this adaptation or its use.
-/

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Coprime.Lemmas
public import Papers.arxiv_2308_13583.Norms

/-!
# Hermite Jet Representation and Discrete Jet Bilinear Forms

This module formalizes the Hermite jet representation and discrete jet bilinear forms supporting
Theorem 3.5 and Remark 3.6 of Cohl and Costas-Santos
(`arXiv:2308.13583v1`):
- Derivative-divisibility lemmas (`eval_iterate_derivative_eq_zero_of_pow_dvd`,
  `pow_sub_C_dvd_of_forall_eval_iterate_derivative_eq_zero`) and the finite-dimensional Hermite
  jet representation theorem (`exists_jetWeights_of_dvd_ker`) expressing any linear functional
  vanishing on multiples of $(X - r_1)^{N + 1} (X - r_2)^N$ ($r_1 \ne r_2$) as a two-point
  discrete jet moment functional.
- The discrete Sobolev jet bilinear forms of Remark 3.6 (`sobolevJetBilinFormAlpha`,
  `sobolevJetBilinFormBeta`), their vanishing on $Q_n^{(0)}$ for $n \ge 2N + 1$, and the errata
  counterexample for the line 896 evaluation-point typo (`remark_3_6_L1_typo_counterexample`).
- The discrete jet moment linear functionals (`jetMomentFunctionalAlpha`, `jetMomentFunctionalBeta`)
  and their induced moment bilinear forms (`jetMomentBilinFormAlpha`, `jetMomentBilinFormBeta`),
  together with rank collapse of `jetMomentBilinFormBeta` at $c = 0$ ($N \ge 1$).
-/

namespace Papers.arxiv_2308_13583

open Complex Polynomial Finset

public section

/-! ## Derivative Divisibility & Hermite Jet Representation -/

private theorem pow_sub_C_dvd_derivative_pow (m : ℕ) (r : ℂ) :
    (X - C r) ^ m ∣ derivative ((X - C r) ^ (m + 1)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 by rfl, pow_succ (X - C r) (k + 1), derivative_mul]
    refine dvd_add ?_ ?_
    · rcases ih with ⟨Q, hQ⟩
      refine ⟨Q, ?_⟩
      rw [hQ, pow_succ (X - C r) k]
      ring
    · exact ⟨derivative (X - C r), rfl⟩

private theorem pow_sub_C_dvd_derivative {m : ℕ} {r : ℂ} {P : ℂ[X]}
    (h : (X - C r) ^ (m + 1) ∣ P) :
    (X - C r) ^ m ∣ derivative P := by
  rcases h with ⟨Q, rfl⟩
  rw [derivative_mul]
  refine dvd_add ?_ ?_
  · exact (pow_sub_C_dvd_derivative_pow m r).trans (dvd_mul_right _ Q)
  · exact (pow_dvd_pow (X - C r) (Nat.le_succ m)).trans (dvd_mul_right _ (derivative Q))

/-- If $(X - r)^k \mid P(X)$, then every derivative $P^{(j)}(r)$ of order $j < k$ vanishes. -/
theorem eval_iterate_derivative_eq_zero_of_pow_dvd {j : ℕ} :
    ∀ {k : ℕ} {r : ℂ} {P : ℂ[X]},
      (X - C r) ^ k ∣ P → j < k → ((derivative^[j]) P).eval r = 0 := by
  induction j with
  | zero =>
    intro k r P hdvd hk
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
    have hdvd1 : X - C r ∣ P :=
      (dvd_pow_self (X - C r) (Nat.succ_ne_zero m)).trans hdvd
    rcases hdvd1 with ⟨Q, rfl⟩
    simp
  | succ j ih =>
    intro k r P hdvd hk
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
    rw [Function.iterate_succ_apply]
    exact ih (pow_sub_C_dvd_derivative hdvd) (by omega)

private theorem iterate_derivative_X_sub_C_mul (j : ℕ) (r : ℂ) (q : ℂ[X]) :
    (derivative^[j + 1]) ((X - C r) * q) =
      C ((j + 1 : ℕ) : ℂ) * (derivative^[j]) q + (X - C r) * (derivative^[j + 1]) q := by
  induction j with
  | zero =>
    simp [derivative_mul]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_add, derivative_mul, derivative_mul,
      derivative_C, zero_mul, zero_add, derivative_sub, derivative_X, derivative_C, sub_zero,
      one_mul, ← Function.iterate_succ_apply' derivative k q,
      ← Function.iterate_succ_apply' derivative (k + 1) q]
    have hC : C (((k + 1 : ℕ) : ℂ)) + 1 = C (((k + 1 + 1 : ℕ) : ℂ)) := by
      push_cast; simp
    calc
      C ((k + 1 : ℕ) : ℂ) * (derivative^[k + 1]) q +
          ((derivative^[k + 1]) q + (X - C r) * (derivative^[k + 2]) q)
          = (C ((k + 1 : ℕ) : ℂ) + 1) * (derivative^[k + 1]) q +
              (X - C r) * (derivative^[k + 2]) q := by ring
      _ = C ((k + 1 + 1 : ℕ) : ℂ) * (derivative^[k + 1]) q +
            (X - C r) * (derivative^[k + 2]) q := by rw [hC]

/-- Converse to `eval_iterate_derivative_eq_zero_of_pow_dvd` over $\mathbb{C}$: if
$P^{(j)}(r) = 0$ for all $j < k$, then $(X - r)^k \mid P(X)$. -/
theorem pow_sub_C_dvd_of_forall_eval_iterate_derivative_eq_zero {k : ℕ} :
    ∀ {r : ℂ} {P : ℂ[X]},
      (∀ j < k, ((derivative^[j]) P).eval r = 0) → (X - C r) ^ k ∣ P := by
  induction k with
  | zero =>
    intro _ _ _; simp
  | succ m ih =>
    intro r P hP
    have h0 : P.eval r = 0 := hP 0 (Nat.succ_pos m)
    have hdvd1 : X - C r ∣ P := Polynomial.dvd_iff_isRoot.mpr h0
    rcases hdvd1 with ⟨q, rfl⟩
    have hq : ∀ j < m, ((derivative^[j]) q).eval r = 0 := by
      intro j hj
      have hsucc := hP (j + 1) (Nat.succ_lt_succ hj)
      rw [iterate_derivative_X_sub_C_mul] at hsucc
      simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul,
        add_zero] at hsucc
      have hne : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      exact (mul_eq_zero.mp hsucc).resolve_left hne
    rcases ih hq with ⟨s, rfl⟩
    exact ⟨s, by rw [pow_succ']; ring⟩

/-- The j-th derivative evaluation functional $p \mapsto p^{(j)}(r)$ as a $\mathbb{C}$-linear map
$\mathbb{C}[X] \to_{\mathbb{C}} \mathbb{C}$. -/
noncomputable def jetEvalLinearMap (r : ℂ) (j : ℕ) : ℂ[X] →ₗ[ℂ] ℂ :=
  (Polynomial.aeval r).toLinearMap.comp ((Polynomial.derivative : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ j)

@[simp]
theorem jetEvalLinearMap_apply (r : ℂ) (j : ℕ) (p : ℂ[X]) :
    jetEvalLinearMap r j p = ((derivative^[j]) p).eval r := by
  unfold jetEvalLinearMap
  simp [pow_apply_eq_iterate]

private noncomputable def twoPointJetMap (r₁ r₂ : ℂ) (N : ℕ) :
    ℂ[X] →ₗ[ℂ] (Fin (N + 1) → ℂ) × (Fin N → ℂ) where
  toFun p := (fun j ↦ jetEvalLinearMap r₁ j p, fun j ↦ jetEvalLinearMap r₂ j p)
  map_add' p q := by ext j <;> simp
  map_smul' a p := by ext j <;> simp

/-- Hermite jet representation theorem: if $r_1 \ne r_2 \in \mathbb{C}$ and a $\mathbb{C}$-linear
functional $L : \mathbb{C}[X] \to_{\mathbb{C}} \mathbb{C}$ vanishes on all multiples of
$(X - r_1)^{N + 1} (X - r_2)^N$, then there exist weights $w_1, w_2 : \mathbb{N} \to \mathbb{C}$
such that
$$L(p) = \sum_{j = 0}^N w_1(j)\, p^{(j)}(r_1) + \sum_{j = 0}^{N - 1} w_2(j)\, p^{(j)}(r_2)$$
for all $p \in \mathbb{C}[X]$. -/
theorem exists_jetWeights_of_dvd_ker {r₁ r₂ : ℂ} (hr : r₁ ≠ r₂) (N : ℕ)
    (L : ℂ[X] →ₗ[ℂ] ℂ)
    (hL : ∀ q : ℂ[X], L ((X - C r₁) ^ (N + 1) * (X - C r₂) ^ N * q) = 0) :
    ∃ w₁ w₂ : ℕ → ℂ, ∀ p : ℂ[X],
      L p = (∑ j ∈ range (N + 1), w₁ j * ((derivative^[j]) p).eval r₁) +
        (∑ j ∈ range N, w₂ j * ((derivative^[j]) p).eval r₂) := by
  let Φ := twoPointJetMap r₁ r₂ N
  have hker : LinearMap.ker Φ ≤ LinearMap.ker L := by
    intro p hp
    rw [LinearMap.mem_ker] at hp ⊢
    have hp1 : ∀ j < N + 1, ((derivative^[j]) p).eval r₁ = 0 := by
      intro j hj
      have h := congrFun (congrArg Prod.fst hp) ⟨j, hj⟩
      simpa [Φ, twoPointJetMap] using h
    have hp2 : ∀ j < N, ((derivative^[j]) p).eval r₂ = 0 := by
      intro j hj
      have h := congrFun (congrArg Prod.snd hp) ⟨j, hj⟩
      simpa [Φ, twoPointJetMap] using h
    have hd1 : (X - C r₁) ^ (N + 1) ∣ p :=
      pow_sub_C_dvd_of_forall_eval_iterate_derivative_eq_zero hp1
    have hd2 : (X - C r₂) ^ N ∣ p :=
      pow_sub_C_dvd_of_forall_eval_iterate_derivative_eq_zero hp2
    have hcop1 : IsCoprime (X - C r₁) (X - C r₂) := by
      refine ⟨-C ((r₁ - r₂)⁻¹), C ((r₁ - r₂)⁻¹), ?_⟩
      have hne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hr
      have hcalc : -C (r₁ - r₂)⁻¹ * (X - C r₁) + C (r₁ - r₂)⁻¹ * (X - C r₂) =
          C ((r₁ - r₂)⁻¹ * (r₁ - r₂)) := by
        rw [map_mul, map_sub]; ring
      rw [hcalc, inv_mul_cancel₀ hne, map_one]
    have hcop : IsCoprime ((X - C r₁) ^ (N + 1)) ((X - C r₂) ^ N) := hcop1.pow
    rcases hcop.mul_dvd hd1 hd2 with ⟨q, rfl⟩
    exact hL q
  let Lq : (ℂ[X] ⧸ LinearMap.ker Φ) →ₗ[ℂ] ℂ := Submodule.liftQ (LinearMap.ker Φ) L hker
  let Lr : LinearMap.range Φ →ₗ[ℂ] ℂ := Lq.comp Φ.quotKerEquivRange.symm.toLinearMap
  rcases LinearMap.exists_extend Lr with ⟨ψ, hψ⟩
  have hψ_apply : ∀ p : ℂ[X], ψ (Φ p) = L p := by
    intro p
    have hmem : Φ p ∈ LinearMap.range Φ := ⟨p, rfl⟩
    have h1 := LinearMap.congr_fun hψ ⟨Φ p, hmem⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, Lr, Lq] at h1
    rw [h1, LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image Φ p hmem,
      Submodule.mkQ_apply, Submodule.liftQ_apply]
  let w₁ : ℕ → ℂ := fun j ↦ if h : j < N + 1 then ψ (Pi.single ⟨j, h⟩ 1, 0) else 0
  let w₂ : ℕ → ℂ := fun j ↦ if h : j < N then ψ (0, Pi.single ⟨j, h⟩ 1) else 0
  refine ⟨w₁, w₂, fun p ↦ ?_⟩
  rw [← hψ_apply p]
  have hdecomp : Φ p =
      (∑ j : Fin (N + 1), ((derivative^[j.1]) p).eval r₁ •
        ((Pi.single j (1 : ℂ), (0 : Fin N → ℂ)) : (Fin (N + 1) → ℂ) × (Fin N → ℂ))) +
      (∑ j : Fin N, ((derivative^[j.1]) p).eval r₂ •
        (((0 : Fin (N + 1) → ℂ), Pi.single j (1 : ℂ)) : (Fin (N + 1) → ℂ) × (Fin N → ℂ))) := by
    ext i
    · simp only [Φ, twoPointJetMap, LinearMap.coe_mk, AddHom.coe_mk, jetEvalLinearMap_apply,
        Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
        Pi.zero_apply, smul_zero, sum_const_zero, add_zero, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    · simp only [Φ, twoPointJetMap, LinearMap.coe_mk, AddHom.coe_mk, jetEvalLinearMap_apply,
        Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
        Pi.zero_apply, smul_zero, sum_const_zero, zero_add, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [hdecomp, map_add, map_sum, map_sum]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range (fun j ↦ w₁ j * ((derivative^[j]) p).eval r₁) (N + 1)]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    simp only [w₁, j.isLt, ↓reduceDIte]
  · rw [← Fin.sum_univ_eq_sum_range (fun j ↦ w₂ j * ((derivative^[j]) p).eval r₂) N]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    simp only [w₂, j.isLt, ↓reduceDIte]

/-! ## Section 3: Remark 3.6 Discrete Sobolev Jet Bilinear Forms -/

/-- Rank-one symmetric bilinear form $(p, q) \mapsto p^{(j)}(r)\, q^{(j)}(r)$ on $\mathbb{C}[X]$. -/
noncomputable def jetRankOneBilinForm (r : ℂ) (j : ℕ) : LinearMap.BilinForm ℂ ℂ[X] :=
  LinearMap.compl₁₂ (LinearMap.mul ℂ ℂ) (jetEvalLinearMap r j) (jetEvalLinearMap r j)

@[simp]
theorem jetRankOneBilinForm_apply (r : ℂ) (j : ℕ) (p q : ℂ[X]) :
    jetRankOneBilinForm r j p q =
      ((derivative^[j]) p).eval r * ((derivative^[j]) q).eval r := by
  simp [jetRankOneBilinForm]

/-- Explicit discrete Sobolev jet bilinear form $\mathscr{L}_0$ of Remark 3.6
(`\label{rem:2}`, lines 855–857):
$$\mathscr{L}_0(p, q) =
  \sum_{j = 0}^N \lambda_j\, p^{(j)}(1)\, q^{(j)}(1) +
  \sum_{j = 0}^{N - 1} \mu_j\, p^{(j)}(-1)\, q^{(j)}(-1).$$ -/
noncomputable def sobolevJetBilinFormAlpha (N : ℕ) (lam mu : ℕ → ℂ) :
    LinearMap.BilinForm ℂ ℂ[X] :=
  (∑ j ∈ range (N + 1), lam j • jetRankOneBilinForm 1 j) +
    (∑ j ∈ range N, mu j • jetRankOneBilinForm (-1) j)

theorem sobolevJetBilinFormAlpha_apply (N : ℕ) (lam mu : ℕ → ℂ) (p q : ℂ[X]) :
    sobolevJetBilinFormAlpha N lam mu p q =
      (∑ j ∈ range (N + 1),
        lam j * (((derivative^[j]) p).eval 1 * ((derivative^[j]) q).eval 1)) +
      (∑ j ∈ range N,
        mu j * (((derivative^[j]) p).eval (-1) * ((derivative^[j]) q).eval (-1))) := by
  simp [sobolevJetBilinFormAlpha]

/-- Proof of Remark 3.6 line 862: for all $n \ge 2N + 1$ and all $\pi \in \mathbb{C}[X]$,
$$\mathscr{L}_0\!\left(Q_n^{(0)}(X; -2N - 1, \beta, c), \pi(X)\right) = 0.$$ -/
theorem sobolevJetBilinFormAlpha_bigMinusOneJacobiPoly_left_of_ge
    (N n : ℕ) (lam mu : ℕ → ℂ) (β c : ℂ) (pi : ℂ[X])
    (hn : 2 * N + 1 ≤ n) (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hβ : ∀ k ≤ N,
      ((((n - (2 * N + 1)) / 2 : ℕ) : ℂ) + if Even (n - (2 * N + 1)) then 0 else 1) +
        (β + 1) / 2 + (k : ℂ) ≠ 0) :
    sobolevJetBilinFormAlpha N lam mu
      (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n) pi = 0 := by
  rcases Nat.exists_eq_add_of_le hn with ⟨m, rfl⟩
  rw [Nat.add_sub_cancel_left] at hβ
  have hfac := bigMinusOneJacobiPoly_factor_alpha_neg N m β c hc1 hcm1 hβ
  have hdvd1 : (X - C 1) ^ (N + 1) ∣
      bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c (2 * N + 1 + m) := by
    refine ⟨(-1 : ℂ[X]) ^ m * (X + 1) ^ N *
      (bigMinusOneJacobiPoly (2 * (N : ℂ) + 1) β (-c) m).comp (-X), ?_⟩
    rw [hfac, map_one, show (X : ℂ[X]) ^ 2 - 1 = (X - 1) * (X + 1) by ring,
      mul_pow, pow_succ (X - 1) N, map_pow, map_neg, map_one]
    ring
  have hdvd_neg1 : (X - C (-1)) ^ N ∣
      bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c (2 * N + 1 + m) := by
    refine ⟨(-1 : ℂ[X]) ^ m * (X - 1) ^ (N + 1) *
      (bigMinusOneJacobiPoly (2 * (N : ℂ) + 1) β (-c) m).comp (-X), ?_⟩
    rw [hfac, map_neg, map_one, sub_neg_eq_add,
      show (X : ℂ[X]) ^ 2 - 1 = (X - 1) * (X + 1) by ring,
      mul_pow, pow_succ (X - 1) N, map_pow, map_neg, map_one]
    ring
  rw [sobolevJetBilinFormAlpha_apply]
  have hs1 : (∑ j ∈ range (N + 1),
      lam j * (((derivative^[j])
        (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c (2 * N + 1 + m))).eval 1 *
        ((derivative^[j]) pi).eval 1)) = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [eval_iterate_derivative_eq_zero_of_pow_dvd hdvd1 hj, zero_mul, mul_zero]
  have hs2 : (∑ j ∈ range N,
      mu j * (((derivative^[j])
        (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c (2 * N + 1 + m))).eval (-1) *
        ((derivative^[j]) pi).eval (-1))) = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [eval_iterate_derivative_eq_zero_of_pow_dvd hdvd_neg1 hj, zero_mul, mul_zero]
  rw [hs1, hs2, add_zero]

/-- Symmetry of `sobolevJetBilinFormAlpha_bigMinusOneJacobiPoly_left_of_ge` in the second argument:
for all $n \ge 2N + 1$ and all $\pi \in \mathbb{C}[X]$,
$$\mathscr{L}_0\!\left(\pi(X), Q_n^{(0)}(X; -2N - 1, \beta, c)\right) = 0.$$ -/
theorem sobolevJetBilinFormAlpha_bigMinusOneJacobiPoly_right_of_ge
    (N n : ℕ) (lam mu : ℕ → ℂ) (β c : ℂ) (pi : ℂ[X])
    (hn : 2 * N + 1 ≤ n) (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hβ : ∀ k ≤ N,
      ((((n - (2 * N + 1)) / 2 : ℕ) : ℂ) + if Even (n - (2 * N + 1)) then 0 else 1) +
        (β + 1) / 2 + (k : ℂ) ≠ 0) :
    sobolevJetBilinFormAlpha N lam mu pi
      (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n) = 0 := by
  have hsymm : sobolevJetBilinFormAlpha N lam mu pi
      (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n) =
    sobolevJetBilinFormAlpha N lam mu
      (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n) pi := by
    simp only [sobolevJetBilinFormAlpha_apply, mul_comm (((derivative^[_]) pi).eval _)]
  rw [hsymm]
  exact sobolevJetBilinFormAlpha_bigMinusOneJacobiPoly_left_of_ge N n lam mu β c pi hn hc1 hcm1 hβ

/-- Explicit discrete Sobolev jet bilinear form $\mathscr{L}_1$ of Remark 3.6
(`\label{rem:2}`, lines 895–897, with repaired evaluation points $-c$ and $c$, the roots of
$Q_{2N + 1}^{(0)}(X; \alpha, -2N - 1, c) = (X + c)^{N + 1} (X - c)^N$):
$$\mathscr{L}_1(p, q) =
  \sum_{j = 0}^N \kappa_j\, p^{(j)}(-c)\, q^{(j)}(-c) +
  \sum_{j = 0}^{N - 1} \ell_j\, p^{(j)}(c)\, q^{(j)}(c).$$ -/
noncomputable def sobolevJetBilinFormBeta (N : ℕ) (c : ℂ) (kap ell : ℕ → ℂ) :
    LinearMap.BilinForm ℂ ℂ[X] :=
  (∑ j ∈ range (N + 1), kap j • jetRankOneBilinForm (-c) j) +
    (∑ j ∈ range N, ell j • jetRankOneBilinForm c j)

theorem sobolevJetBilinFormBeta_apply (N : ℕ) (c : ℂ) (kap ell : ℕ → ℂ) (p q : ℂ[X]) :
    sobolevJetBilinFormBeta N c kap ell p q =
      (∑ j ∈ range (N + 1),
        kap j * (((derivative^[j]) p).eval (-c) * ((derivative^[j]) q).eval (-c))) +
      (∑ j ∈ range N,
        ell j * (((derivative^[j]) p).eval c * ((derivative^[j]) q).eval c)) := by
  simp [sobolevJetBilinFormBeta]

/-- For all $n \ge 2N + 1$ and all $\pi \in \mathbb{C}[X]$,
$$\mathscr{L}_1\!\left(Q_n^{(0)}(X; \alpha, -2N - 1, c), \pi(X)\right) = 0.$$ -/
theorem sobolevJetBilinFormBeta_bigMinusOneJacobiPoly_left_of_ge
    (N n : ℕ) (kap ell : ℕ → ℂ) (α c : ℂ) (pi : ℂ[X])
    (hn : 2 * N + 1 ≤ n) (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hα : ∀ k ≤ N,
      ((α + 1) / 2 + (((n - (2 * N + 1)) / 2 : ℕ) : ℂ) +
        if Even (n - (2 * N + 1)) then 0 else 1) + (k : ℂ) ≠ 0) :
    sobolevJetBilinFormBeta N c kap ell
      (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n) pi = 0 := by
  rcases Nat.exists_eq_add_of_le hn with ⟨m, rfl⟩
  rw [Nat.add_sub_cancel_left] at hα
  have hfac := bigMinusOneJacobiPoly_factor_beta_neg N m α c hc1 hcm1 hα
  have hdvd_mc : (X - C (-c)) ^ (N + 1) ∣
      bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c (2 * N + 1 + m) := by
    refine ⟨(X - C c) ^ N * bigMinusOneJacobiPoly α (2 * (N : ℂ) + 1) (-c) m, ?_⟩
    rw [hfac, map_neg, sub_neg_eq_add,
      show (X : ℂ[X]) ^ 2 - C c ^ 2 = (X + C c) * (X - C c) by ring,
      mul_pow, pow_succ (X + C c) N]
    ring
  have hdvd_c : (X - C c) ^ N ∣
      bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c (2 * N + 1 + m) := by
    refine ⟨(X + C c) ^ (N + 1) * bigMinusOneJacobiPoly α (2 * (N : ℂ) + 1) (-c) m, ?_⟩
    rw [hfac, show (X : ℂ[X]) ^ 2 - C c ^ 2 = (X + C c) * (X - C c) by ring,
      mul_pow, pow_succ (X + C c) N]
    ring
  rw [sobolevJetBilinFormBeta_apply]
  have hs1 : (∑ j ∈ range (N + 1),
      kap j * (((derivative^[j])
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c (2 * N + 1 + m))).eval (-c) *
        ((derivative^[j]) pi).eval (-c))) = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [eval_iterate_derivative_eq_zero_of_pow_dvd hdvd_mc hj, zero_mul, mul_zero]
  have hs2 : (∑ j ∈ range N,
      ell j * (((derivative^[j])
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c (2 * N + 1 + m))).eval c *
        ((derivative^[j]) pi).eval c)) = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [eval_iterate_derivative_eq_zero_of_pow_dvd hdvd_c hj, zero_mul, mul_zero]
  rw [hs1, hs2, add_zero]

/-- Symmetry of `sobolevJetBilinFormBeta_bigMinusOneJacobiPoly_left_of_ge` in the second argument:
for all $n \ge 2N + 1$ and all $\pi \in \mathbb{C}[X]$,
$$\mathscr{L}_1\!\left(\pi(X), Q_n^{(0)}(X; \alpha, -2N - 1, c)\right) = 0.$$ -/
theorem sobolevJetBilinFormBeta_bigMinusOneJacobiPoly_right_of_ge
    (N n : ℕ) (kap ell : ℕ → ℂ) (α c : ℂ) (pi : ℂ[X])
    (hn : 2 * N + 1 ≤ n) (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hα : ∀ k ≤ N,
      ((α + 1) / 2 + (((n - (2 * N + 1)) / 2 : ℕ) : ℂ) +
        if Even (n - (2 * N + 1)) then 0 else 1) + (k : ℂ) ≠ 0) :
    sobolevJetBilinFormBeta N c kap ell pi
      (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n) = 0 := by
  have hsymm : sobolevJetBilinFormBeta N c kap ell pi
      (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n) =
    sobolevJetBilinFormBeta N c kap ell
      (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n) pi := by
    simp only [sobolevJetBilinFormBeta_apply, mul_comm (((derivative^[_]) pi).eval _)]
  rw [hsymm]
  exact sobolevJetBilinFormBeta_bigMinusOneJacobiPoly_left_of_ge N n kap ell α c pi hn hc1 hcm1 hα

/-- Errata counterexample for Remark 3.6 line 896: the verbatim formula
$$\sum_{j = 0}^N \kappa_j p^{(j)}(1) q^{(j)}(-c) +
  \sum_{j = 0}^{N - 1} \ell_j p^{(j)}(-1) q^{(j)}(c)$$
with $p^{(j)}$ evaluated at $\pm 1$ instead of $\mp c$ fails to vanish on
$(p, q) = (Q_{2N + 1}^{(0)}(X; \alpha, -2N - 1, c), 1)$ for **all** positive weights
$\kappa_j, \ell_j > 0$ (demonstrated at $N = 1, \alpha = 1, c = 2$, where $p(1) = -9$ and
$p(-1) = -3$, so the printed sum equals $-9 \kappa_0 - 3 \ell_0 < 0$). -/
theorem remark_3_6_L1_typo_counterexample (kap ell : ℕ → ℝ)
    (hkap : 0 < kap 0) (hell : 0 < ell 0) :
    let N : ℕ := 1
    let α : ℂ := 1
    let c : ℂ := 2
    let p : ℂ[X] := bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c (2 * N + 1)
    let q : ℂ[X] := 1
    (∑ j ∈ range (N + 1),
        (kap j : ℂ) * ((derivative^[j]) p).eval 1 * ((derivative^[j]) q).eval (-c)) +
      (∑ j ∈ range N,
        (ell j : ℂ) * ((derivative^[j]) p).eval (-1) * ((derivative^[j]) q).eval c) ≠ 0 := by
  dsimp only
  have hα : ∀ k ≤ (1 : ℕ), (1 + 1 : ℂ) / 2 + (k : ℂ) ≠ 0 := by
    intro k hk; interval_cases k <;> norm_num
  have hp : bigMinusOneJacobiPoly 1 (-2 * ((1 : ℕ) : ℂ) - 1) 2 (2 * 1 + 1) =
      (X ^ 2 - C (2 : ℂ) ^ 2) ^ 1 * (X + C (2 : ℂ)) :=
    bigMinusOneJacobiPoly_two_mul_add_one_beta_neg 1 1 2 (by norm_num) (by norm_num) hα
  rw [hp]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Function.iterate_zero, id_eq,
    Function.iterate_one, derivative_one, eval_zero, mul_zero, add_zero, eval_one, mul_one,
    pow_one, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C]
  have hval : (kap 0 : ℂ) * ((1 ^ 2 - 2 ^ 2) * (1 + 2)) +
      (ell 0 : ℂ) * (((-1) ^ 2 - 2 ^ 2) * (-1 + 2)) =
      ((-9 * kap 0 - 3 * ell 0 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hval]
  exact Complex.ofReal_ne_zero.mpr (by linarith)

/-! ## Section 3: Discrete Jet Moment Linear Functionals & Theorem 3.5 -/

/-- Hankel bilinear form $(p, q) \mapsto u(p \cdot q)$ associated to a linear functional
$u \in \mathbb{P}'$. -/
noncomputable def bilinFormOfFunctional (u : ℂ[X] →ₗ[ℂ] ℂ) : LinearMap.BilinForm ℂ ℂ[X] :=
  (LinearMap.mul ℂ ℂ[X]).compr₂ u

@[simp]
theorem bilinFormOfFunctional_apply (u : ℂ[X] →ₗ[ℂ] ℂ) (p q : ℂ[X]) :
    bilinFormOfFunctional u p q = u (p * q) := by
  unfold bilinFormOfFunctional
  rfl

/-- Explicit discrete jet moment linear functional $\mathscr{L}_0 \in \mathbb{P}'$ of Theorem 3.5
(lines 774–775, 797–800) and Remark 3.1 (line 510) supported at the roots $x = \pm 1$ of
$Q_{2N + 1}^{(0)}(X; -2N - 1, \beta, c) = (X - 1)^{N + 1} (X + 1)^N$:
$$\mathscr{L}_0(f) =
  \sum_{j = 0}^N \lambda_j\, f^{(j)}(1) + \sum_{j = 0}^{N - 1} \mu_j\, f^{(j)}(-1).$$ -/
noncomputable def jetMomentFunctionalAlpha (N : ℕ) (lam mu : ℕ → ℂ) : ℂ[X] →ₗ[ℂ] ℂ :=
  (∑ j ∈ range (N + 1), lam j • jetEvalLinearMap 1 j) +
    (∑ j ∈ range N, mu j • jetEvalLinearMap (-1) j)

@[simp]
theorem jetMomentFunctionalAlpha_apply (N : ℕ) (lam mu : ℕ → ℂ) (f : ℂ[X]) :
    jetMomentFunctionalAlpha N lam mu f =
      (∑ j ∈ range (N + 1), lam j * ((derivative^[j]) f).eval 1) +
        (∑ j ∈ range N, mu j * ((derivative^[j]) f).eval (-1)) := by
  simp [jetMomentFunctionalAlpha]

/-- The moment bilinear form $(p, q) \mapsto \mathscr{L}_0(p \cdot q)$ induced by the jet moment
linear functional `jetMomentFunctionalAlpha N lam mu`. -/
noncomputable def jetMomentBilinFormAlpha (N : ℕ) (lam mu : ℕ → ℂ) :
    LinearMap.BilinForm ℂ ℂ[X] :=
  bilinFormOfFunctional (jetMomentFunctionalAlpha N lam mu)

theorem jetMomentBilinFormAlpha_apply (N : ℕ) (lam mu : ℕ → ℂ) (p q : ℂ[X]) :
    jetMomentBilinFormAlpha N lam mu p q =
      jetMomentFunctionalAlpha N lam mu (p * q) := by
  unfold jetMomentBilinFormAlpha
  rfl

/-- Vanishing of the moment bilinear form `jetMomentBilinFormAlpha` in Theorem 3.5 (lines 811, 815)
and Remark 3.6 (line 862): for all $n \ge 2N + 1$ and all $\pi \in \mathbb{C}[X]$,
$$\mathscr{L}_0\!\left(Q_n^{(0)}(X; -2N - 1, \beta, c) \cdot \pi(X)\right) = 0.$$ -/
theorem jetMomentBilinFormAlpha_bigMinusOneJacobiPoly_left_of_ge
    (N n : ℕ) (lam mu : ℕ → ℂ) (β c : ℂ) (pi : ℂ[X])
    (hn : 2 * N + 1 ≤ n) (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hβ : ∀ k ≤ N,
      ((((n - (2 * N + 1)) / 2 : ℕ) : ℂ) + if Even (n - (2 * N + 1)) then 0 else 1) +
        (β + 1) / 2 + (k : ℂ) ≠ 0) :
    jetMomentBilinFormAlpha N lam mu
      (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n) pi = 0 := by
  rcases Nat.exists_eq_add_of_le hn with ⟨m, rfl⟩
  rw [Nat.add_sub_cancel_left] at hβ
  have hfac := bigMinusOneJacobiPoly_factor_alpha_neg N m β c hc1 hcm1 hβ
  have hdvd1 : (X - C 1) ^ (N + 1) ∣
      bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c (2 * N + 1 + m) * pi := by
    refine dvd_mul_of_dvd_left ?_ pi
    refine ⟨(-1 : ℂ[X]) ^ m * (X + 1) ^ N *
      (bigMinusOneJacobiPoly (2 * (N : ℂ) + 1) β (-c) m).comp (-X), ?_⟩
    rw [hfac, map_one, show (X : ℂ[X]) ^ 2 - 1 = (X - 1) * (X + 1) by ring,
      mul_pow, pow_succ (X - 1) N, map_pow, map_neg, map_one]
    ring
  have hdvd_neg1 : (X - C (-1)) ^ N ∣
      bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c (2 * N + 1 + m) * pi := by
    refine dvd_mul_of_dvd_left ?_ pi
    refine ⟨(-1 : ℂ[X]) ^ m * (X - 1) ^ (N + 1) *
      (bigMinusOneJacobiPoly (2 * (N : ℂ) + 1) β (-c) m).comp (-X), ?_⟩
    rw [hfac, map_neg, map_one, sub_neg_eq_add,
      show (X : ℂ[X]) ^ 2 - 1 = (X - 1) * (X + 1) by ring,
      mul_pow, pow_succ (X - 1) N, map_pow, map_neg, map_one]
    ring
  rw [jetMomentBilinFormAlpha_apply, jetMomentFunctionalAlpha_apply]
  have hs1 : (∑ j ∈ range (N + 1),
      lam j * ((derivative^[j])
        (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c (2 * N + 1 + m) * pi)).eval 1) = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [eval_iterate_derivative_eq_zero_of_pow_dvd hdvd1 hj, mul_zero]
  have hs2 : (∑ j ∈ range N,
      mu j * ((derivative^[j])
        (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c (2 * N + 1 + m) * pi)).eval (-1)) = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [eval_iterate_derivative_eq_zero_of_pow_dvd hdvd_neg1 hj, mul_zero]
  rw [hs1, hs2, add_zero]

/-- Symmetry of `jetMomentBilinFormAlpha_bigMinusOneJacobiPoly_left_of_ge` in the second argument:
for all $n \ge 2N + 1$ and all $\pi \in \mathbb{C}[X]$,
$$\mathscr{L}_0\!\left(\pi(X) \cdot Q_n^{(0)}(X; -2N - 1, \beta, c)\right) = 0.$$ -/
theorem jetMomentBilinFormAlpha_bigMinusOneJacobiPoly_right_of_ge
    (N n : ℕ) (lam mu : ℕ → ℂ) (β c : ℂ) (pi : ℂ[X])
    (hn : 2 * N + 1 ≤ n) (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hβ : ∀ k ≤ N,
      ((((n - (2 * N + 1)) / 2 : ℕ) : ℂ) + if Even (n - (2 * N + 1)) then 0 else 1) +
        (β + 1) / 2 + (k : ℂ) ≠ 0) :
    jetMomentBilinFormAlpha N lam mu pi
      (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n) = 0 := by
  rw [jetMomentBilinFormAlpha_apply, mul_comm, ← jetMomentBilinFormAlpha_apply]
  exact jetMomentBilinFormAlpha_bigMinusOneJacobiPoly_left_of_ge N n lam mu β c pi hn hc1 hcm1 hβ

/-- Explicit discrete jet moment linear functional $\mathscr{L}_1 \in \mathbb{P}'$ of Theorem 3.5
(lines 753, 774–775) supported at the roots $x = -c$ (multiplicity $N + 1$) and $x = c$
(multiplicity $N$) of $Q_{2N + 1}^{(0)}(X; \alpha, -2N - 1, c) = (X + c)^{N + 1} (X - c)^N$:
$$\mathscr{L}_1(f) =
  \sum_{j = 0}^N \kappa_j\, f^{(j)}(-c) + \sum_{j = 0}^{N - 1} \ell_j\, f^{(j)}(c).$$
Requires $c \ne 0$ for the two support points $-c$ and $c$ to be distinct; at $c = 0$, the
single merged support point $0$ has multiplicity $2N + 1$ (see `theorem_3_5_exists_beta_neg_favard`
and `jetMomentBilinFormBeta_zero_degenerate`). -/
noncomputable def jetMomentFunctionalBeta (N : ℕ) (c : ℂ) (kap ell : ℕ → ℂ) : ℂ[X] →ₗ[ℂ] ℂ :=
  (∑ j ∈ range (N + 1), kap j • jetEvalLinearMap (-c) j) +
    (∑ j ∈ range N, ell j • jetEvalLinearMap c j)

@[simp]
theorem jetMomentFunctionalBeta_apply (N : ℕ) (c : ℂ) (kap ell : ℕ → ℂ) (f : ℂ[X]) :
    jetMomentFunctionalBeta N c kap ell f =
      (∑ j ∈ range (N + 1), kap j * ((derivative^[j]) f).eval (-c)) +
        (∑ j ∈ range N, ell j * ((derivative^[j]) f).eval c) := by
  simp [jetMomentFunctionalBeta]

/-- The moment bilinear form $(p, q) \mapsto \mathscr{L}_1(p \cdot q)$ induced by the jet moment
linear functional `jetMomentFunctionalBeta N c kap ell`. -/
noncomputable def jetMomentBilinFormBeta (N : ℕ) (c : ℂ) (kap ell : ℕ → ℂ) :
    LinearMap.BilinForm ℂ ℂ[X] :=
  bilinFormOfFunctional (jetMomentFunctionalBeta N c kap ell)

theorem jetMomentBilinFormBeta_apply (N : ℕ) (c : ℂ) (kap ell : ℕ → ℂ) (p q : ℂ[X]) :
    jetMomentBilinFormBeta N c kap ell p q =
      jetMomentFunctionalBeta N c kap ell (p * q) := by
  unfold jetMomentBilinFormBeta
  rfl

/-- At $c = 0$ and $N \ge 1$, the two support points $\mp c$ coincide at $0$, so
`jetMomentBilinFormBeta N 0 kap ell` only samples derivatives up to order $N < 2N + 1$ and
annihilates $X^{N + 1} \cdot q$ for every $q \in \mathbb{C}[X]$. This explains the sharp $c \ne 0$
hypothesis on two-point `jetMomentBilinFormBeta` representations (whereas the Favard functional
formulation `theorem_3_5_exists_beta_neg_favard` holds for all $c \ne \pm 1$, including $c = 0$). -/
theorem jetMomentBilinFormBeta_zero_degenerate (N : ℕ) (kap ell : ℕ → ℂ) (q : ℂ[X]) :
    jetMomentBilinFormBeta N 0 kap ell (X ^ (N + 1)) q = 0 := by
  have hdvd : (X - C (0 : ℂ)) ^ (N + 1) ∣ X ^ (N + 1) * q := by
    rw [map_zero, sub_zero]
    exact dvd_mul_right _ q
  rw [jetMomentBilinFormBeta_apply, jetMomentFunctionalBeta_apply, neg_zero]
  have hs1 : (∑ j ∈ range (N + 1),
      kap j * ((derivative^[j]) (X ^ (N + 1) * q)).eval 0) = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [eval_iterate_derivative_eq_zero_of_pow_dvd hdvd hj, mul_zero]
  have hs2 : (∑ j ∈ range N,
      ell j * ((derivative^[j]) (X ^ (N + 1) * q)).eval 0) = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [eval_iterate_derivative_eq_zero_of_pow_dvd hdvd (by omega), mul_zero]
  rw [hs1, hs2, add_zero]

/-- For all $n \ge 2N + 1$ and all $\pi \in \mathbb{C}[X]$,
$$\mathscr{L}_1\!\left(Q_n^{(0)}(X; \alpha, -2N - 1, c) \cdot \pi(X)\right) = 0.$$ -/
theorem jetMomentBilinFormBeta_bigMinusOneJacobiPoly_left_of_ge
    (N n : ℕ) (kap ell : ℕ → ℂ) (α c : ℂ) (pi : ℂ[X])
    (hn : 2 * N + 1 ≤ n) (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hα : ∀ k ≤ N,
      ((α + 1) / 2 + (((n - (2 * N + 1)) / 2 : ℕ) : ℂ) +
        if Even (n - (2 * N + 1)) then 0 else 1) + (k : ℂ) ≠ 0) :
    jetMomentBilinFormBeta N c kap ell
      (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n) pi = 0 := by
  rcases Nat.exists_eq_add_of_le hn with ⟨m, rfl⟩
  rw [Nat.add_sub_cancel_left] at hα
  have hfac := bigMinusOneJacobiPoly_factor_beta_neg N m α c hc1 hcm1 hα
  have hdvd_mc : (X - C (-c)) ^ (N + 1) ∣
      bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c (2 * N + 1 + m) * pi := by
    refine dvd_mul_of_dvd_left ?_ pi
    refine ⟨(X - C c) ^ N * bigMinusOneJacobiPoly α (2 * (N : ℂ) + 1) (-c) m, ?_⟩
    rw [hfac, map_neg, sub_neg_eq_add,
      show (X : ℂ[X]) ^ 2 - C c ^ 2 = (X + C c) * (X - C c) by ring,
      mul_pow, pow_succ (X + C c) N]
    ring
  have hdvd_c : (X - C c) ^ N ∣
      bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c (2 * N + 1 + m) * pi := by
    refine dvd_mul_of_dvd_left ?_ pi
    refine ⟨(X + C c) ^ (N + 1) * bigMinusOneJacobiPoly α (2 * (N : ℂ) + 1) (-c) m, ?_⟩
    rw [hfac, show (X : ℂ[X]) ^ 2 - C c ^ 2 = (X + C c) * (X - C c) by ring,
      mul_pow, pow_succ (X + C c) N]
    ring
  rw [jetMomentBilinFormBeta_apply, jetMomentFunctionalBeta_apply]
  have hs1 : (∑ j ∈ range (N + 1),
      kap j * ((derivative^[j])
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c (2 * N + 1 + m) * pi)).eval (-c)) = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [eval_iterate_derivative_eq_zero_of_pow_dvd hdvd_mc hj, mul_zero]
  have hs2 : (∑ j ∈ range N,
      ell j * ((derivative^[j])
        (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c (2 * N + 1 + m) * pi)).eval c) = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [eval_iterate_derivative_eq_zero_of_pow_dvd hdvd_c hj, mul_zero]
  rw [hs1, hs2, add_zero]

/-- Symmetry of `jetMomentBilinFormBeta_bigMinusOneJacobiPoly_left_of_ge` in the second argument:
for all $n \ge 2N + 1$ and all $\pi \in \mathbb{C}[X]$,
$$\mathscr{L}_1\!\left(\pi(X) \cdot Q_n^{(0)}(X; \alpha, -2N - 1, c)\right) = 0.$$ -/
theorem jetMomentBilinFormBeta_bigMinusOneJacobiPoly_right_of_ge
    (N n : ℕ) (kap ell : ℕ → ℂ) (α c : ℂ) (pi : ℂ[X])
    (hn : 2 * N + 1 ≤ n) (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hα : ∀ k ≤ N,
      ((α + 1) / 2 + (((n - (2 * N + 1)) / 2 : ℕ) : ℂ) +
        if Even (n - (2 * N + 1)) then 0 else 1) + (k : ℂ) ≠ 0) :
    jetMomentBilinFormBeta N c kap ell pi
      (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n) = 0 := by
  rw [jetMomentBilinFormBeta_apply, mul_comm, ← jetMomentBilinFormBeta_apply]
  exact jetMomentBilinFormBeta_bigMinusOneJacobiPoly_left_of_ge N n kap ell α c pi hn hc1 hcm1 hα

end

end Papers.arxiv_2308_13583
