module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Mocherla, Lingling Lao, Dan E.
   Browne, "Extending Matchgate Simulation Methods to Universal Quantum Circuits",
   arXiv:2302.02654v1, https://arxiv.org/abs/2302.02654v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2302_02654.PauliBasis
public import TauCeti.Algebra.TemperleyLieb.EvenClifford.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis

/-!
# Majorana Operators, Clifford Algebra, Matchgates, and Cost Functionals

This module builds on `Papers.arxiv_2302_02654.PauliBasis` to define:

* Jordan–Wigner Majorana operators `majoranaOp` (Equations 1–2), ordered Majorana monomials
  `majoranaMonomial`, the Clifford algebra equivalence `jordanWignerEquiv` with
  `CliffordAlgebra (TauCeti.TemperleyLieb.cliffordForm (2 * n))`, and the graded subspaces
  `majoranaSpan n k` ($\mathcal{L}_n^{(k)}$).
* Quadratic Hamiltonians (`quadraticHamiltonian`, Equation 4), Gaussian unitaries
  (`gaussianUnitary`), two-qubit matchgates (`matchgateMatrix`), compound matrices
  (`compoundMatrix`, Definition 2, via `PaperLib.LinearAlgebra.Matrix.Adjugate`), non-Gaussian
  and $U_{ZZ}(	heta)$ gates, and the simulation cost functionals (`chiGeneral`, `chiLayered`,
  `stdNormalCDF`).
-/

public section

namespace Papers.arxiv_2302_02654

open scoped Matrix ComplexConjugate

/-! ### Single-qubit operators on $n$ qubits and Jordan–Wigner Majorana spinors -/

/-- Single-qubit Pauli-$X$ operator acting on qubit `k` of an $n$-qubit register. -/
noncomputable def qubitX (n : ℕ) (k : Fin n) : QubitMat n :=
  pauliString n (fun i ↦ if i = k then .X else .I)

/-- Single-qubit Pauli-$Y$ operator acting on qubit `k` of an $n$-qubit register. -/
noncomputable def qubitY (n : ℕ) (k : Fin n) : QubitMat n :=
  pauliString n (fun i ↦ if i = k then .Y else .I)

/-- Single-qubit Pauli-$Z$ operator acting on qubit `k` of an $n$-qubit register. -/
noncomputable def qubitZ (n : ℕ) (k : Fin n) : QubitMat n :=
  pauliString n (fun i ↦ if i = k then .Z else .I)

/-- The Pauli string label of the Jordan–Wigner Majorana operator $c_\mu$ (`μ : Fin (2 * n)`,
0-indexed: `2 * k` corresponds to $c_{2k+1} = Z_0 \cdots Z_{k-1} X_k$ and `2 * k + 1` corresponds
to $c_{2k+2} = Z_0 \cdots Z_{k-1} Y_k$; Equation 2, `main.tex:106-109`). -/
def majoranaPauliLabel (n : ℕ) (μ : Fin (2 * n)) : Fin n → PauliLabel :=
  fun i ↦
    if i.val < μ.val / 2 then .Z
    else if i.val = μ.val / 2 then (if μ.val % 2 = 0 then .X else .Y)
    else .I

/-- The Jordan–Wigner Majorana spinor matrix $c_\mu \in M_{2^n}(\mathbb{C})$
(Equation 2, `main.tex:106-109`). -/
noncomputable def majoranaOp (n : ℕ) (μ : Fin (2 * n)) : QubitMat n :=
  pauliString n (majoranaPauliLabel n μ)

/-- Every Majorana spinor is Hermitian. -/
theorem majoranaOp_isHermitian (n : ℕ) (μ : Fin (2 * n)) :
    (majoranaOp n μ).IsHermitian :=
  pauliString_isHermitian n (majoranaPauliLabel n μ)

/-- Every Majorana spinor squares to the identity: $c_\mu^2 = I$. -/
theorem majoranaOp_mul_self (n : ℕ) (μ : Fin (2 * n)) :
    majoranaOp n μ * majoranaOp n μ = 1 :=
  pauliString_mul_self n (majoranaPauliLabel n μ)

/-- Distinct Majorana spinors anti-commute: $c_\mu c_\nu = - c_\nu c_\mu$ for $\mu \neq \nu$. -/
theorem majoranaOp_mul_comm_of_ne (n : ℕ) {μ ν : Fin (2 * n)} (h : μ ≠ ν) :
    majoranaOp n μ * majoranaOp n ν = -(majoranaOp n ν * majoranaOp n μ) := by
  unfold majoranaOp
  rw [pauliString_mul, pauliString_mul]
  have hmul : (fun i ↦ pauliLabelMul (majoranaPauliLabel n μ i) (majoranaPauliLabel n ν i)) =
      (fun i ↦ pauliLabelMul (majoranaPauliLabel n ν i) (majoranaPauliLabel n μ i)) := by
    ext i
    cases majoranaPauliLabel n μ i <;> cases majoranaPauliLabel n ν i <;> rfl
  rw [hmul, ← neg_smul]
  congr 1
  have hprod :
      ∏ i : Fin n, pauliLabelPhase (majoranaPauliLabel n μ i) (majoranaPauliLabel n ν i) =
        (∏ i : Fin n, if majoranaPauliLabel n μ i ≠ .I ∧ majoranaPauliLabel n ν i ≠ .I ∧
            majoranaPauliLabel n μ i ≠ majoranaPauliLabel n ν i then (-1 : ℂ) else 1) *
          ∏ i : Fin n, pauliLabelPhase (majoranaPauliLabel n ν i) (majoranaPauliLabel n μ i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ pauliLabelPhase_comm_ratio _ _
  rw [hprod]
  suffices hneg :
      (∏ i : Fin n, if majoranaPauliLabel n μ i ≠ .I ∧ majoranaPauliLabel n ν i ≠ .I ∧
          majoranaPauliLabel n μ i ≠ majoranaPauliLabel n ν i then (-1 : ℂ) else 1) = -1 by
    rw [hneg, neg_one_mul]
  set k : Fin n := ⟨min (μ.val / 2) (ν.val / 2), by omega⟩
  have hne : ∀ i : Fin n, i ≠ k →
      (if majoranaPauliLabel n μ i ≠ .I ∧ majoranaPauliLabel n ν i ≠ .I ∧
          majoranaPauliLabel n μ i ≠ majoranaPauliLabel n ν i then (-1 : ℂ) else 1) = 1 := by
    intro i hik
    have hival : i.val ≠ min (μ.val / 2) (ν.val / 2) := fun h' ↦ hik (Fin.ext h')
    simp only [majoranaPauliLabel]
    by_cases hlt : i.val < min (μ.val / 2) (ν.val / 2)
    · have h1 : i.val < μ.val / 2 := lt_of_lt_of_le hlt (min_le_left _ _)
      have h2 : i.val < ν.val / 2 := lt_of_lt_of_le hlt (min_le_right _ _)
      simp [h1, h2]
    · have hgt : min (μ.val / 2) (ν.val / 2) < i.val := by omega
      rcases le_total (μ.val / 2) (ν.val / 2) with hle | hle
      · have h1 : ¬ (i.val < μ.val / 2) := by omega
        have h2 : i.val ≠ μ.val / 2 := by omega
        simp [h1, h2]
      · have h1 : ¬ (i.val < ν.val / 2) := by omega
        have h2 : i.val ≠ ν.val / 2 := by omega
        simp [h1, h2]
  rw [Finset.prod_eq_single k (fun i _ hi ↦ hne i hi) (by simp)]
  have hkv : k.val = min (μ.val / 2) (ν.val / 2) := rfl
  simp only [majoranaPauliLabel, hkv]
  rcases lt_trichotomy (μ.val / 2) (ν.val / 2) with hlt | heq | hgt
  · have hmin : min (μ.val / 2) (ν.val / 2) = μ.val / 2 := min_eq_left (le_of_lt hlt)
    rw [hmin]
    have hnl : ¬ (μ.val / 2 < μ.val / 2) := lt_irrefl _
    rw [ite_eq_right_iff.mpr (fun hc ↦ (hnl hc).elim), ite_eq_left_iff.mpr (fun hc ↦ (hc rfl).elim),
      ite_eq_left_iff.mpr (fun hc ↦ (hc hlt).elim)]
    by_cases hm : μ.val % 2 = 0 <;> simp [hm]
  · have hmin : min (μ.val / 2) (ν.val / 2) = μ.val / 2 := by rw [heq, min_self]
    rw [hmin, ← heq]
    have hnl : ¬ (μ.val / 2 < μ.val / 2) := lt_irrefl _
    rw [ite_eq_right_iff.mpr (fun hc ↦ (hnl hc).elim), ite_eq_left_iff.mpr (fun hc ↦ (hc rfl).elim)]
    have hmod : μ.val % 2 ≠ ν.val % 2 := by
      intro hmod
      apply h
      ext
      omega
    rcases Nat.mod_two_eq_zero_or_one μ.val with hμ0 | hμ1 <;>
      rcases Nat.mod_two_eq_zero_or_one ν.val with hν0 | hν1
    · exact (hmod (hμ0.trans hν0.symm)).elim
    · simp [hμ0, hν1]
    · simp [hμ1, hν0]
    · exact (hmod (hμ1.trans hν1.symm)).elim
  · have hmin : min (μ.val / 2) (ν.val / 2) = ν.val / 2 := min_eq_right (le_of_lt hgt)
    rw [hmin]
    have hnl : ¬ (ν.val / 2 < ν.val / 2) := lt_irrefl _
    rw [ite_eq_left_iff.mpr (fun hc ↦ (hc hgt).elim),
      ite_eq_right_iff.mpr (fun hc ↦ (hnl hc).elim),
      ite_eq_left_iff.mpr (fun hc ↦ (hc rfl).elim)]
    by_cases hm : ν.val % 2 = 0 <;> simp [hm]

/-- **Equation (1)** (`Equation: Anti-commutation`, `main.tex:100-101`):
$\{c_\mu, c_\nu\} = c_\mu c_\nu + c_\nu c_\mu = 2 \delta_{\mu \nu} I$. -/
theorem majoranaOp_anticomm (n : ℕ) (μ ν : Fin (2 * n)) :
    majoranaOp n μ * majoranaOp n ν + majoranaOp n ν * majoranaOp n μ =
      if μ = ν then (2 : ℂ) • 1 else 0 := by
  by_cases h : μ = ν
  · subst h
    simp [majoranaOp_mul_self, two_smul]
  · simp [h, majoranaOp_mul_comm_of_ne n h]

/-- Quadratic identity $Z_k = -i c_{2k} c_{2k+1}$ (0-indexed; `main.tex:115`). -/
theorem qubitZ_eq_majorana (n : ℕ) (k : Fin n) :
    qubitZ n k = (-Complex.I) •
      (majoranaOp n ⟨2 * k.val, by omega⟩ * majoranaOp n ⟨2 * k.val + 1, by omega⟩) := by
  unfold qubitZ majoranaOp
  rw [pauliString_mul, smul_smul]
  have hlabel :
      (fun i : Fin n ↦ pauliLabelMul (majoranaPauliLabel n ⟨2 * k.val, by omega⟩ i)
        (majoranaPauliLabel n ⟨2 * k.val + 1, by omega⟩ i)) =
        fun i ↦ if i = k then .Z else .I := by
    ext i
    simp only [majoranaPauliLabel]
    have h1 : (2 * k.val) / 2 = k.val := by omega
    have h2 : (2 * k.val + 1) / 2 = k.val := by omega
    have h3 : (2 * k.val) % 2 = 0 := by omega
    have h4 : (2 * k.val + 1) % 2 = 1 := by omega
    rw [h1, h2, h3, h4]
    rcases lt_trichotomy i.val k.val with hlt | heq | hgt
    · have hik : i ≠ k := fun h ↦ by omega
      simp [hlt, hik]
    · have hik : i = k := Fin.ext heq
      simp [hik]
    · have hik : i ≠ k := fun h ↦ by omega
      have hnl : ¬ i.val < k.val := by omega
      have hne : i.val ≠ k.val := by omega
      simp [hik, hnl, hne]
  have hphase :
      ∏ i : Fin n, pauliLabelPhase (majoranaPauliLabel n ⟨2 * k.val, by omega⟩ i)
        (majoranaPauliLabel n ⟨2 * k.val + 1, by omega⟩ i) = Complex.I := by
    rw [Finset.prod_eq_single k]
    · simp [majoranaPauliLabel, show (2 * k.val) / 2 = k.val by omega,
        show (2 * k.val + 1) / 2 = k.val by omega,
        show (2 * k.val) % 2 = 0 by omega,
        show (2 * k.val + 1) % 2 = 1 by omega]
    · intro i _ hik
      simp only [majoranaPauliLabel, show (2 * k.val) / 2 = k.val by omega,
        show (2 * k.val + 1) / 2 = k.val by omega]
      have hne : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
      by_cases hlt : i.val < k.val <;> simp [hlt, hne]
    · simp
  rw [hlabel, hphase]
  simp

/-- Nearest-neighbour identity $X_k X_{k+1} = -i c_{2k+1} c_{2k+2}$ (0-indexed; `main.tex:120`). -/
theorem qubitX_mul_qubitX_succ_eq_majorana (n : ℕ) (k : ℕ) (hk : k + 1 < n) :
    qubitX n ⟨k, by omega⟩ * qubitX n ⟨k + 1, hk⟩ = (-Complex.I) •
      (majoranaOp n ⟨2 * k + 1, by omega⟩ * majoranaOp n ⟨2 * (k + 1), by omega⟩) := by
  unfold qubitX majoranaOp
  rw [pauliString_mul, pauliString_mul, smul_smul]
  have hphaseL :
      (∏ i : Fin n, pauliLabelPhase (if i = ⟨k, by omega⟩ then .X else .I)
        (if i = ⟨k + 1, hk⟩ then .X else .I)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases h1 : i = ⟨k, by omega⟩
    · have h2 : i ≠ ⟨k + 1, hk⟩ := by intro h2; subst h1; simp at h2
      simp [h1]
    · simp [h1]
  have hphaseR :
      (∏ i : Fin n, pauliLabelPhase (majoranaPauliLabel n ⟨2 * k + 1, by omega⟩ i)
        (majoranaPauliLabel n ⟨2 * (k + 1), by omega⟩ i)) = Complex.I := by
    rw [Finset.prod_eq_single ⟨k, by omega⟩]
    · simp [majoranaPauliLabel, show (2 * k + 1) / 2 = k by omega,
        show (2 * (k + 1)) / 2 = k + 1 by omega, show (2 * k + 1) % 2 = 1 by omega]
    · intro i _ hik
      have hne : i.val ≠ k := fun h ↦ hik (Fin.ext h)
      simp only [majoranaPauliLabel, show (2 * k + 1) / 2 = k by omega,
        show (2 * (k + 1)) / 2 = k + 1 by omega]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt2 : i.val < k + 1 := by omega
        simp [hlt, hlt2]
      · have hnl : ¬ i.val < k := by omega
        have hnl2 : ¬ i.val < k + 1 := by omega
        by_cases heq : i.val = k + 1 <;> simp [hnl, hne, hnl2, heq]
    · simp
  have hlabel :
      (fun i : Fin n ↦ pauliLabelMul (if i = ⟨k, by omega⟩ then .X else .I)
        (if i = ⟨k + 1, hk⟩ then .X else .I)) =
      (fun i : Fin n ↦ pauliLabelMul (majoranaPauliLabel n ⟨2 * k + 1, by omega⟩ i)
        (majoranaPauliLabel n ⟨2 * (k + 1), by omega⟩ i)) := by
    ext i
    simp only [majoranaPauliLabel, show (2 * k + 1) / 2 = k by omega,
      show (2 * (k + 1)) / 2 = k + 1 by omega, show (2 * k + 1) % 2 = 1 by omega,
      show (2 * (k + 1)) % 2 = 0 by omega]
    by_cases h1 : i.val = k
    · have hi1 : i = ⟨k, by omega⟩ := Fin.ext h1
      simp [hi1]
    · by_cases h2 : i.val = k + 1
      · have hi2 : i = ⟨k + 1, hk⟩ := Fin.ext h2
        simp [hi2]
      · have hi1 : i ≠ ⟨k, by omega⟩ := fun h ↦ h1 (congr_arg Fin.val h)
        have hi2 : i ≠ ⟨k + 1, hk⟩ := fun h ↦ h2 (congr_arg Fin.val h)
        by_cases hlt : i.val < k
        · have hlt2 : i.val < k + 1 := by omega
          simp [hi1, hi2, hlt, hlt2]
        · have hnl2 : ¬ i.val < k + 1 := by omega
          simp [hi1, hi2, h1, h2, hlt, hnl2]
  rw [hphaseL, hphaseR, hlabel]
  simp

/-- Two-qubit $Z_a Z_b$ operator equals $- c_{2a} c_{2a+1} c_{2b} c_{2b+1}$
(Table 1, `main.tex:199`, and Section 2.2, `main.tex:432`). -/
theorem qubitZ_mul_qubitZ_eq_neg_majorana (n : ℕ) (a b : Fin n) :
    qubitZ n a * qubitZ n b =
      -(majoranaOp n ⟨2 * a.val, by omega⟩ * majoranaOp n ⟨2 * a.val + 1, by omega⟩ *
        majoranaOp n ⟨2 * b.val, by omega⟩ * majoranaOp n ⟨2 * b.val + 1, by omega⟩) := by
  rw [qubitZ_eq_majorana n a, qubitZ_eq_majorana n b, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  simp only [neg_mul, mul_neg, neg_neg, Complex.I_mul_I, neg_smul, one_smul, Matrix.mul_assoc]

/-! ### Clifford algebra representation and graded Majorana subspaces -/

/-- Canonical algebra homomorphism from the complex Clifford algebra
`CliffordAlgebra (TauCeti.TemperleyLieb.cliffordForm (2 * n))` into $n$-qubit matrices
mapping `TauCeti.TemperleyLieb.majorana (2 * n) μ ↦ majoranaOp n μ`
(Section 1.3, `main.tex:214`). -/
noncomputable def jordanWignerHom (n : ℕ) :
    CliffordAlgebra (TauCeti.TemperleyLieb.cliffordForm (2 * n)) →ₐ[ℂ] QubitMat n :=
  CliffordAlgebra.lift (TauCeti.TemperleyLieb.cliffordForm (2 * n))
    ⟨{ toFun := fun v ↦ ∑ μ : Fin (2 * n), v μ • majoranaOp n μ
       map_add' := fun v w ↦ by
         simp [add_smul, Finset.sum_add_distrib]
       map_smul' := fun r v ↦ by
         simp [mul_smul, Finset.smul_sum] }, by
      intro v
      rw [Algebra.algebraMap_eq_smul_one]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hsym :
          (∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n),
              (v μ * v ν) • (majoranaOp n μ * majoranaOp n ν)) +
          (∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n),
              (v μ * v ν) • (majoranaOp n μ * majoranaOp n ν)) =
          (2 : ℂ) • ((TauCeti.TemperleyLieb.cliffordForm (2 * n) v) • (1 : QubitMat n)) := by
        conv_lhs =>
          arg 2
          rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        have hinner : ∀ μ : Fin (2 * n),
            (∑ ν : Fin (2 * n), (v μ * v ν) • (majoranaOp n μ * majoranaOp n ν)) +
            (∑ ν : Fin (2 * n), (v ν * v μ) • (majoranaOp n ν * majoranaOp n μ)) =
            (2 : ℂ) • ((v μ * v μ) • (1 : QubitMat n)) := by
          intro μ
          rw [← Finset.sum_add_distrib]
          calc
            ∑ ν : Fin (2 * n),
                ((v μ * v ν) • (majoranaOp n μ * majoranaOp n ν) +
                  (v ν * v μ) • (majoranaOp n ν * majoranaOp n μ))
              = ∑ ν : Fin (2 * n), (v μ * v ν) •
                  (majoranaOp n μ * majoranaOp n ν + majoranaOp n ν * majoranaOp n μ) := by
                refine Finset.sum_congr rfl fun ν _ ↦ ?_
                rw [mul_comm (v ν) (v μ), smul_add]
            _ = ∑ ν : Fin (2 * n), (v μ * v ν) • (if μ = ν then (2 : ℂ) • 1 else 0) := by
                refine Finset.sum_congr rfl fun ν _ ↦ ?_
                rw [majoranaOp_anticomm]
            _ = (2 : ℂ) • ((v μ * v μ) • (1 : QubitMat n)) := by
                simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
                rw [smul_comm]
        simp_rw [hinner, ← Finset.smul_sum, ← Finset.sum_smul,
          TauCeti.TemperleyLieb.cliffordForm_apply]
      have h2 : (2 : ℂ) ≠ 0 := by norm_num
      have hsame : (2 : ℂ) • (∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n),
          (v μ * v ν) • (majoranaOp n μ * majoranaOp n ν)) =
          (2 : ℂ) • ((TauCeti.TemperleyLieb.cliffordForm (2 * n) v) • (1 : QubitMat n)) := by
        rw [two_smul]
        exact hsym
      exact smul_right_injective (QubitMat n) h2 hsame⟩

/-- `jordanWignerHom n` maps `TauCeti.TemperleyLieb.majorana (2 * n) μ` to `majoranaOp n μ`. -/
@[simp]
theorem jordanWignerHom_majorana (n : ℕ) (μ : Fin (2 * n)) :
    jordanWignerHom n (TauCeti.TemperleyLieb.majorana (2 * n) μ) = majoranaOp n μ := by
  rw [TauCeti.TemperleyLieb.majorana_def, jordanWignerHom, CliffordAlgebra.lift_ι_apply]
  simp [Pi.single_apply]

/-- Ordered Majorana monomial $c_S = c_{\alpha_1} \cdots c_{\alpha_k}$ for
$S = \{\alpha_1 < \dots < \alpha_k\} \subseteq \{0, \dots, 2n-1\}$
(Equation 7, `main.tex:211-213`). -/
noncomputable def majoranaMonomial (n : ℕ) (S : Finset (Fin (2 * n))) : QubitMat n :=
  ((S.sort (· ≤ ·)).map (majoranaOp n)).prod

/-- The empty Majorana monomial is the identity matrix. -/
@[simp]
theorem majoranaMonomial_empty (n : ℕ) : majoranaMonomial n ∅ = 1 := by
  simp [majoranaMonomial]

/-- A singleton Majorana monomial is the corresponding Majorana operator. -/
@[simp]
theorem majoranaMonomial_singleton (n : ℕ) (μ : Fin (2 * n)) :
    majoranaMonomial n {μ} = majoranaOp n μ := by
  simp [majoranaMonomial]

/-- `jordanWignerHom n` maps the canonical Clifford algebra basis element `CliffordAlgebra.basis`
to `majoranaMonomial n S`. -/
theorem jordanWignerHom_basis (n : ℕ) (S : Finset (Fin (2 * n))) :
    jordanWignerHom n
      (CliffordAlgebra.basis (TauCeti.TemperleyLieb.cliffordForm (2 * n))
        (Pi.basisFun ℂ (Fin (2 * n))) S) =
      majoranaMonomial n S := by
  rw [CliffordAlgebra.basis_eq_prod_map_sort
    (TauCeti.TemperleyLieb.isOrthoᵢ_associated_cliffordForm (2 * n))]
  rw [map_list_prod, majoranaMonomial, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun μ _ ↦ ?_
  simp only [Function.comp_apply, Pi.basisFun_apply]
  rw [← TauCeti.TemperleyLieb.majorana_def, jordanWignerHom_majorana]

/-- Product of two ordered Majorana monomials equals a sign times the symmetric-difference
monomial. -/
theorem majoranaMonomial_mul (n : ℕ) (S T : Finset (Fin (2 * n))) :
    majoranaMonomial n S * majoranaMonomial n T =
      ((-1 : ℂ) ^ (∑ i ∈ S, (T.filter (· < i)).card)) • majoranaMonomial n (symmDiff S T) := by
  rw [← jordanWignerHom_basis, ← jordanWignerHom_basis, ← map_mul,
    CliffordAlgebra.basis_mul_basis
      (TauCeti.TemperleyLieb.isOrthoᵢ_associated_cliffordForm (2 * n))]
  have hprod :
      ∏ i ∈ S ∩ T,
        TauCeti.TemperleyLieb.cliffordForm (2 * n) (Pi.basisFun ℂ (Fin (2 * n)) i) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [Pi.basisFun_apply, TauCeti.TemperleyLieb.cliffordForm_single]
  rw [hprod, mul_one, map_smul, jordanWignerHom_basis]

/-- Every ordered Majorana monomial is a nonzero scalar multiple of a single $n$-qubit Pauli
string. -/
theorem exists_pauliString_eq_majoranaMonomial (n : ℕ) (S : Finset (Fin (2 * n))) :
    ∃ (c : ℂ) (p : Fin n → PauliLabel), c ≠ 0 ∧ majoranaMonomial n S = c • pauliString n p := by
  unfold majoranaMonomial
  induction (S.sort (· ≤ ·)) with
  | nil =>
    exact ⟨1, fun _ ↦ .I, one_ne_zero, by simp [pauliString_const_I]⟩
  | cons μ l ih =>
    rcases ih with ⟨c, p, hc, hl⟩
    rw [List.map_cons, List.prod_cons, hl, Matrix.mul_smul]
    unfold majoranaOp
    rw [pauliString_mul, smul_smul]
    refine ⟨c * ∏ i : Fin n, pauliLabelPhase (majoranaPauliLabel n μ i) (p i),
      fun i ↦ pauliLabelMul (majoranaPauliLabel n μ i) (p i), ?_, rfl⟩
    exact mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pauliLabelPhase_ne_zero _ _)

private theorem sum_filter_singleton_lt {α : Type*} [LinearOrder α] (S : Finset α) (μ : α) :
    ∑ i ∈ S, (({μ} : Finset α).filter (· < i)).card = (S.filter (μ < ·)).card := by
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : μ < i
  · have hfilt : ({μ} : Finset α).filter (· < i) = {μ} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl
      exact hi
    rw [hfilt, Finset.card_singleton, ite_eq_left_iff.mpr fun hc ↦ (hc hi).elim]
  · have hfilt : ({μ} : Finset α).filter (· < i) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      exact hi
    rw [hfilt, Finset.card_empty, ite_eq_right_iff.mpr fun hc ↦ (hi hc).elim]

private theorem neg_one_pow_eq_neg_of_odd_sum {a b : ℕ} (h : Odd (a + b)) :
    (-1 : ℂ) ^ a = -((-1 : ℂ) ^ b) := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · exfalso
    have hev : Even (a + b) := ha.add hb
    exact (Nat.not_even_iff_odd.mpr h) hev
  · rw [ha.neg_one_pow, hb.neg_one_pow, neg_neg]
  · rw [ha.neg_one_pow, hb.neg_one_pow]
  · exfalso
    have hev : Even (a + b) := ha.add_odd hb
    exact (Nat.not_even_iff_odd.mpr h) hev

/-- Trace of any ordered Majorana monomial: $2^n$ if $S = \emptyset$ and $0$ otherwise. -/
theorem trace_majoranaMonomial (n : ℕ) (S : Finset (Fin (2 * n))) :
    (majoranaMonomial n S).trace = if S = ∅ then (2 : ℂ) ^ n else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp [Matrix.trace_one, Fintype.card_fin, Fintype.card_bool]
  · rw [ite_eq_right_iff.mpr fun h' ↦ (hS h').elim]
    have hex : ∃ μ : Fin (2 * n),
        majoranaOp n μ * majoranaMonomial n S = -(majoranaMonomial n S * majoranaOp n μ) := by
      by_cases heven : Even S.card
      · obtain ⟨μ, hμ⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        refine ⟨μ, ?_⟩
        rw [← majoranaMonomial_singleton, majoranaMonomial_mul, majoranaMonomial_mul,
          symmDiff_comm, sum_filter_singleton_lt]
        have h1 : ∑ i ∈ ({μ} : Finset _), (S.filter (· < i)).card = (S.filter (· < μ)).card := by
          simp
        have hcard : (S.filter (· < μ)).card + (S.filter (μ < ·)).card + 1 = S.card := by
          have hdisj : Disjoint (S.filter (· < μ)) (S.filter (μ < ·)) :=
            Finset.disjoint_filter.mpr fun _ _ hlt hgt ↦ not_lt_of_gt hgt hlt
          have hunion : S.filter (· < μ) ∪ S.filter (μ < ·) = S.erase μ := by
            ext i
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro (⟨hi, hlt⟩ | ⟨hi, hgt⟩)
              · exact ⟨ne_of_lt hlt, hi⟩
              · exact ⟨ne_of_gt hgt, hi⟩
            · rintro ⟨hne, hi⟩
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact Or.inl ⟨hi, hlt⟩
              · exact Or.inr ⟨hi, hgt⟩
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_add_one hμ]
        rw [h1, ← neg_smul]
        congr 1
        refine neg_one_pow_eq_neg_of_odd_sum ?_
        rcases heven with ⟨r, hr⟩
        refine ⟨r - 1, ?_⟩
        omega
      · have hne_univ : S ≠ Finset.univ := by
          intro hu
          subst hu
          apply heven
          rw [Finset.card_univ, Fintype.card_fin]
          exact ⟨n, by ring⟩
        obtain ⟨μ, hμ⟩ : ∃ μ : Fin (2 * n), μ ∉ S := by
          by_contra hall
          push Not at hall
          exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
        refine ⟨μ, ?_⟩
        rw [← majoranaMonomial_singleton, majoranaMonomial_mul, majoranaMonomial_mul,
          symmDiff_comm, sum_filter_singleton_lt]
        have h1 : ∑ i ∈ ({μ} : Finset _), (S.filter (· < i)).card = (S.filter (· < μ)).card := by
          simp
        have hcard : (S.filter (· < μ)).card + (S.filter (μ < ·)).card = S.card := by
          have hdisj : Disjoint (S.filter (· < μ)) (S.filter (μ < ·)) :=
            Finset.disjoint_filter.mpr fun _ _ hlt hgt ↦ not_lt_of_gt hgt hlt
          have hunion : S.filter (· < μ) ∪ S.filter (μ < ·) = S := by
            ext i
            simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
            · intro hi
              have hne : i ≠ μ := fun h ↦ hμ (h ▸ hi)
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact Or.inl ⟨hi, hlt⟩
              · exact Or.inr ⟨hi, hgt⟩
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        rw [h1, ← neg_smul]
        congr 1
        refine neg_one_pow_eq_neg_of_odd_sum ?_
        rw [hcard]
        exact Nat.not_even_iff_odd.mp heven
    obtain ⟨μ, hanti⟩ := hex
    have htr : (majoranaMonomial n S).trace = -(majoranaMonomial n S).trace := by
      calc
        (majoranaMonomial n S).trace
          = (majoranaOp n μ * majoranaOp n μ * majoranaMonomial n S).trace := by
            rw [majoranaOp_mul_self, Matrix.one_mul]
        _ = (majoranaOp n μ * (majoranaOp n μ * majoranaMonomial n S)).trace := by
            rw [Matrix.mul_assoc]
        _ = (majoranaOp n μ * -(majoranaMonomial n S * majoranaOp n μ)).trace := by
            rw [hanti]
        _ = -((majoranaOp n μ * majoranaMonomial n S) * majoranaOp n μ).trace := by
            rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc]
        _ = -(majoranaOp n μ * (majoranaOp n μ * majoranaMonomial n S)).trace := by
            rw [Matrix.trace_mul_comm (majoranaOp n μ * majoranaMonomial n S)]
        _ = -(majoranaOp n μ * majoranaOp n μ * majoranaMonomial n S).trace := by
            rw [Matrix.mul_assoc]
        _ = -(majoranaMonomial n S).trace := by
            rw [majoranaOp_mul_self, Matrix.one_mul]
    have h2 : (2 : ℂ) * (majoranaMonomial n S).trace = 0 := by
      calc
        (2 : ℂ) * (majoranaMonomial n S).trace
          = (majoranaMonomial n S).trace + (majoranaMonomial n S).trace := by ring
        _ = (majoranaMonomial n S).trace + -(majoranaMonomial n S).trace := by
            conv_lhs => arg 2; rw [htr]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Trace of the product of two Majorana monomials vanishes whenever $S \neq T$. -/
theorem trace_majoranaMonomial_mul_eq_zero_of_ne (n : ℕ) {S T : Finset (Fin (2 * n))}
    (h : S ≠ T) : (majoranaMonomial n S * majoranaMonomial n T).trace = 0 := by
  rw [majoranaMonomial_mul, Matrix.trace_smul, trace_majoranaMonomial]
  have hne : symmDiff S T ≠ ∅ := by
    intro hemp
    exact h (symmDiff_eq_bot.mp hemp)
  simp [hne]

/-- The $4^n$ ordered Majorana monomials are linearly independent over $\mathbb{C}$. -/
theorem linearIndependent_majoranaMonomial (n : ℕ) :
    LinearIndependent ℂ (majoranaMonomial n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc S
  have htr : (majoranaMonomial n S * ∑ T, c T • majoranaMonomial n T).trace = 0 := by
    rw [hc, Matrix.mul_zero, Matrix.trace_zero]
  rw [Matrix.mul_sum, Matrix.trace_sum] at htr
  simp_rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at htr
  rw [Finset.sum_eq_single S] at htr
  · rw [majoranaMonomial_mul, symmDiff_self, Matrix.trace_smul, trace_majoranaMonomial] at htr
    simp only [smul_eq_mul] at htr
    have hpow : (-1 : ℂ) ^ (∑ i ∈ S, (S.filter (· < i)).card) ≠ 0 :=
      pow_ne_zero _ (by norm_num)
    have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    exact (mul_eq_zero.mp htr).resolve_right (mul_ne_zero hpow h2)
  · intro T _ hTS
    rw [trace_majoranaMonomial_mul_eq_zero_of_ne n hTS.symm, mul_zero]
  · simp

/-- The $4^n$ ordered Majorana monomials form a $\mathbb{C}$-basis of `QubitMat n`
(Section 1.3, `main.tex:211-214`). -/
noncomputable def majoranaBasis (n : ℕ) :
    Module.Basis (Finset (Fin (2 * n))) ℂ (QubitMat n) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_majoranaMonomial n) (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_finset, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, ← pow_add, two_mul])

/-- Applying `majoranaBasis n` gives `majoranaMonomial n`. -/
@[simp]
theorem majoranaBasis_apply (n : ℕ) (S : Finset (Fin (2 * n))) :
    majoranaBasis n S = majoranaMonomial n S := by
  simp [majoranaBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- `jordanWignerHom n` is a $\mathbb{C}$-algebra isomorphism
`CliffordAlgebra (cliffordForm (2 * n)) ≃ₐ[ℂ] QubitMat n` (Section 1.3, `main.tex:214`). -/
noncomputable def jordanWignerEquiv (n : ℕ) :
    CliffordAlgebra (TauCeti.TemperleyLieb.cliffordForm (2 * n)) ≃ₐ[ℂ] QubitMat n := by
  have hbij : Function.Bijective (jordanWignerHom n) := by
    have hinj : Function.Injective (jordanWignerHom n) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      set b := CliffordAlgebra.basis (TauCeti.TemperleyLieb.cliffordForm (2 * n))
        (Pi.basisFun ℂ (Fin (2 * n)))
      have hx' : ∑ S : Finset (Fin (2 * n)), b.repr x S • majoranaMonomial n S = 0 := by
        have hsum := congr_arg (jordanWignerHom n) (b.sum_repr x)
        rw [map_sum] at hsum
        simp only [map_smul] at hsum
        have hconv : ∑ S, b.repr x S • (jordanWignerHom n) (b S) =
            ∑ S, b.repr x S • majoranaMonomial n S := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [jordanWignerHom_basis]
        rw [← hconv, hsum, hx]
      have hcoord : ∀ S, b.repr x S = 0 :=
        Fintype.linearIndependent_iff.mp (linearIndependent_majoranaMonomial n) _ hx'
      rw [← b.sum_repr x]
      exact Finset.sum_eq_zero fun S _ ↦ by rw [hcoord S, zero_smul]
    refine ⟨hinj, ?_⟩
    have hfin : Module.finrank ℂ
        (CliffordAlgebra (TauCeti.TemperleyLieb.cliffordForm (2 * n))) =
        Module.finrank ℂ (QubitMat n) := by
      rw [TauCeti.TemperleyLieb.finrank_cliffordAlgebra_cliffordForm,
        Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, ← pow_add, two_mul]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
      (f := (jordanWignerHom n).toLinearMap)).mp hinj
  exact AlgEquiv.ofBijective (jordanWignerHom n) hbij

/-- The degree-$k$ Majorana subspace
$\mathcal{L}_n^{(k)} = \mathrm{span}_{\mathbb{C}}(L_n^{(k)})$
(Section 1.3, `main.tex:249`). -/
noncomputable def majoranaSpan (n k : ℕ) : Submodule ℂ (QubitMat n) :=
  Submodule.span ℂ ((majoranaMonomial n) '' {S : Finset (Fin (2 * n)) | S.card = k})

/-- A degree-$k$ Majorana monomial belongs to `majoranaSpan n k`. -/
theorem majoranaMonomial_mem_majoranaSpan (n : ℕ) (S : Finset (Fin (2 * n))) :
    majoranaMonomial n S ∈ majoranaSpan n S.card :=
  Submodule.subset_span ⟨S, rfl, rfl⟩

/-- The subspaces $\mathcal{L}_n^{(k)}$ ($k \in \mathbb{N}$) are linearly independent, giving the
direct-sum grading $\mathcal{L}_n = \bigoplus_{k=0}^{2n} \mathcal{L}_n^{(k)}$
(Section 1.3, `main.tex:249`). -/
theorem iSupIndep_majoranaSpan (n : ℕ) :
    iSupIndep (majoranaSpan n) := by
  rw [iSupIndep_def]
  intro k
  have hle : (⨆ (j) (_ : j ≠ k), majoranaSpan n j) ≤
      Submodule.span ℂ ((majoranaMonomial n) '' {S : Finset (Fin (2 * n)) | S.card ≠ k}) := by
    refine iSup₂_le fun j hjk ↦ Submodule.span_mono ?_
    rintro _ ⟨S, hSj, rfl⟩
    refine ⟨S, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq] at hSj ⊢
    exact hSj ▸ hjk
  refine Disjoint.mono_right hle ?_
  refine (linearIndependent_majoranaMonomial n).disjoint_span_image ?_
  rw [Set.disjoint_left]
  intro S h1 h2
  exact h2 h1

/-- The graded Majorana subspaces span the entire operator space `QubitMat n`. -/
theorem iSup_majoranaSpan_eq_top (n : ℕ) :
    ⨆ k : Fin (2 * n + 1), majoranaSpan n k.val = ⊤ := by
  rw [eq_top_iff]
  intro M _
  rw [← (majoranaBasis n).sum_repr M]
  refine Submodule.sum_mem _ fun S _ ↦ Submodule.smul_mem _ _ ?_
  rw [majoranaBasis_apply]
  have hcard : S.card < 2 * n + 1 := Nat.lt_succ_of_le (by
    simpa using Finset.card_le_univ S)
  exact Submodule.mem_iSup_of_mem ⟨S.card, hcard⟩ (majoranaMonomial_mem_majoranaSpan n S)

/-- The dimension of $\mathcal{L}_n^{(k)}$ is $\binom{2n}{k}$ (`main.tex:249`). -/
theorem finrank_majoranaSpan (n k : ℕ) :
    Module.finrank ℂ (majoranaSpan n k) = (2 * n).choose k := by
  have hlin : LinearIndependent ℂ (fun S : {S : Finset (Fin (2 * n)) // S.card = k} ↦
      majoranaMonomial n S.1) :=
    (linearIndependent_majoranaMonomial n).comp Subtype.val Subtype.val_injective
  have hrange : Submodule.span ℂ
      (Set.range fun S : {S : Finset (Fin (2 * n)) // S.card = k} ↦ majoranaMonomial n S.1) =
      majoranaSpan n k := by
    unfold majoranaSpan
    congr 1
    ext x
    simp
  rw [← hrange, finrank_span_eq_card hlin]
  have hcard : Fintype.card {S : Finset (Fin (2 * n)) // S.card = k} =
      ((Finset.univ : Finset (Fin (2 * n))).powersetCard k).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext S
    simp [Finset.mem_powersetCard]
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Any operator in $\bigsqcup_{k \in K} \mathcal{L}_n^{(k)}$ has Pauli rank at most
$\sum_{k \in K} \binom{2n}{k}$. -/
theorem pauliRank_le_sum_choose_of_mem_biSup (n : ℕ) (K : Finset ℕ) {M : QubitMat n}
    (hM : M ∈ ⨆ k ∈ K, majoranaSpan n k) :
    pauliRank n M ≤ ∑ k ∈ K, (2 * n).choose k := by
  classical
  have hex : ∀ S : Finset (Fin (2 * n)), ∃ p : Fin n → PauliLabel,
      ∃ c : ℂ, c ≠ 0 ∧ majoranaMonomial n S = c • pauliString n p := by
    intro S
    obtain ⟨c, p, hc, h⟩ := exists_pauliString_eq_majoranaMonomial n S
    exact ⟨p, c, hc, h⟩
  choose pOf cOf _ hEq using hex
  let idxSet : Finset (Finset (Fin (2 * n))) :=
    K.biUnion fun k ↦ (Finset.univ : Finset (Fin (2 * n))).powersetCard k
  have hsub : ⨆ k ∈ K, majoranaSpan n k ≤
      Submodule.span ℂ ((pauliString n) '' ((idxSet.image pOf : Finset _) : Set _)) := by
    refine iSup₂_le fun k hk ↦ ?_
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨S, hSk, rfl⟩
    rw [hEq S]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨pOf S, ?_, rfl⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    refine ⟨S, ?_, rfl⟩
    simp only [idxSet, Finset.mem_biUnion, Finset.mem_powersetCard]
    exact ⟨k, hk, Finset.subset_univ S, hSk⟩
  have hrank := pauliRank_le_card_of_mem_span n (idxSet.image pOf) (hsub hM)
  calc
    pauliRank n M ≤ (idxSet.image pOf).card := hrank
    _ ≤ idxSet.card := Finset.card_image_le
    _ ≤ ∑ k ∈ K, ((Finset.univ : Finset (Fin (2 * n))).powersetCard k).card :=
      Finset.card_biUnion_le
    _ = ∑ k ∈ K, (2 * n).choose k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### Quadratic Hamiltonians, Gaussian unitaries, matchgates, and non-Gaussian gates -/

/-- General quadratic Majorana Hamiltonian
$H(\alpha) = -i \sum_{\mu,\nu} \alpha_{\mu\nu} c_\mu c_\nu$
for a real matrix $\alpha$ (Equation 4, `main.tex:134-136`). -/
noncomputable def quadraticHamiltonian (n : ℕ) (α : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    QubitMat n :=
  (-Complex.I) • ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n),
    (α μ ν : ℂ) • (majoranaOp n μ * majoranaOp n ν)

/-- Gaussian unitary operation $U(\alpha) = e^{i H(\alpha)}$ generated by a quadratic Hamiltonian
(Section 1.1–1.2, `main.tex:127, 151`). -/
noncomputable def gaussianUnitary (n : ℕ) (α : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) : QubitMat n :=
  NormedSpace.exp (Complex.I • quadraticHamiltonian n α)

/-- A quadratic Hamiltonian with real skew-symmetric coefficient matrix $\alpha^T = -\alpha$ is
Hermitian. -/
theorem quadraticHamiltonian_isHermitian (n : ℕ)
    {α : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hα : αᵀ = -α) :
    (quadraticHamiltonian n α).IsHermitian := by
  have hα' : ∀ μ ν, α ν μ = -α μ ν := fun μ ν ↦ by
    have h := congr_fun (congr_fun hα μ) ν
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  unfold Matrix.IsHermitian quadraticHamiltonian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, Complex.conj_ofReal, Matrix.conjTranspose_mul,
    (majoranaOp_isHermitian n _).eq]
  rw [Finset.sum_comm, neg_smul, ← smul_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [hα' μ ν]
  simp

/-- The Gaussian operation $U(\alpha) = e^{i H(\alpha)}$ is unitary whenever
$\alpha^T = -\alpha$. -/
theorem gaussianUnitary_mem_unitaryGroup (n : ℕ)
    {α : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hα : αᵀ = -α) :
    gaussianUnitary n α ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  have hH : (quadraticHamiltonian n α).IsHermitian := quadraticHamiltonian_isHermitian n hα
  have hconj : (gaussianUnitary n α)ᴴ =
      NormedSpace.exp (-(Complex.I • quadraticHamiltonian n α)) := by
    unfold gaussianUnitary
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
    simp
  rw [Matrix.mem_unitaryGroup_iff']
  change (gaussianUnitary n α)ᴴ * gaussianUnitary n α = 1
  have hcomm : Commute (-(Complex.I • quadraticHamiltonian n α))
      (Complex.I • quadraticHamiltonian n α) :=
    Commute.neg_left (Commute.refl _)
  rw [hconj, gaussianUnitary]
  have hmul : NormedSpace.exp (-(Complex.I • quadraticHamiltonian n α)) *
      NormedSpace.exp (Complex.I • quadraticHamiltonian n α) =
      NormedSpace.exp (-(Complex.I • quadraticHamiltonian n α) +
        Complex.I • quadraticHamiltonian n α) :=
    (Matrix.exp_add_of_commute _ _ hcomm).symm
  rw [hmul, neg_add_cancel, NormedSpace.exp_zero]

/-- Two-qubit parity-preserving gate matrix $G(A, B)$ acting on `(Bool × Bool)`
(`main.tex:69-85`). -/
def matchgateMatrix (A B : Matrix Bool Bool ℂ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = p.2 then
      if q.1 = q.2 then A p.1 q.1 else 0
    else
      if q.1 = q.2 then 0 else B p.1 q.1

/-- Single-qubit $Z$-rotation $R_z(\theta) = \mathrm{diag}(e^{-i\theta/2}, e^{i\theta/2})$. -/
noncomputable def rzGate (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    if b = c then
      Complex.exp (if b then Complex.I * (θ / 2 : ℂ) else -(Complex.I * (θ / 2 : ℂ)))
    else 0

/-- Two-qubit controlled-phase gate $\mathrm{CPhase}(\phi) = \mathrm{diag}(1, 1, 1, e^{i\phi})$.
-/
noncomputable def cphaseGate (φ : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun p q ↦
    if p = q then (if p = (true, true) then Complex.exp (Complex.I * (φ : ℂ)) else 1) else 0

/-- **Definition 2** (`main.tex:261-264`): the $k$-th order compound matrix $\mathcal{R}^{(k)}_{2n}$
of $R \in M_{2n}(\mathbb{R})$, reusing `PaperLib.LinearAlgebra.Matrix.Adjugate`'s
`Matrix.compound`. -/
noncomputable abbrev compoundMatrix (k n : ℕ) (R : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    Matrix (Fin ((2 * n).choose k)) (Fin ((2 * n).choose k)) ℝ :=
  Matrix.compound k R

/-- Degree-1 non-Gaussian unitary $V = e^{i \theta c_\mu}$ (`main.tex:378`). -/
noncomputable def oddNonGaussianUnitary (n : ℕ) (μ : Fin (2 * n)) (θ : ℝ) : QubitMat n :=
  NormedSpace.exp ((Complex.I * (θ : ℂ)) • majoranaOp n μ)

/-- Two-qubit parity-preserving non-Gaussian gate $U_{ZZ}(\theta) = e^{i \theta Z_a Z_b}$
(`main.tex:434`). -/
noncomputable def zzGate (n : ℕ) (a b : Fin n) (θ : ℝ) : QubitMat n :=
  NormedSpace.exp ((Complex.I * (θ : ℂ)) • (qubitZ n a * qubitZ n b))

/-! ### Simulation cost functionals and normal CDF (Sections 3–4 & Appendix) -/

/-- Critical number of $ZZ$ gates $m_c = \lfloor n / 2 \rfloor - 1$ (`main.tex:608, 633, 683`). -/
def criticalM (n : ℕ) : ℕ :=
  n / 2 - 1

/-- Geometric series ratio $r(n, m) = \left(\frac{2m+2}{2n-2m-1}\right)^2$
(`main.tex:656, 692`). -/
noncomputable def geomRatio (n m : ℕ) : ℝ :=
  ((2 * (m : ℝ) + 2) / (2 * (n : ℝ) - 2 * (m : ℝ) - 1)) ^ 2

/-- Partial sum of even binomial coefficients $\sum_{s=1}^{m} \binom{2n}{2m + 4 - 2s}$
(Equations 11 and 16, `main.tex:604, 653`). -/
def evenBinomPartialSum (n m : ℕ) : ℕ :=
  ∑ s ∈ Finset.Icc 1 m, (2 * n).choose (2 * m + 4 - 2 * s)

/-- Weighted partial sum of even binomial coefficients
$\sum_{s=1}^{m} s \binom{2n}{2m + 4 - 2s}$ (Equations 12 and 17, `main.tex:615, 655`). -/
def weightedEvenBinomPartialSum (n m : ℕ) : ℕ :=
  ∑ s ∈ Finset.Icc 1 m, s * (2 * n).choose (2 * m + 4 - 2 * s)

/-- General-circuit total Pauli rank bound
$\chi_t^{(general)}(N, n, m) = N \sum_{s=1}^{m} \binom{2n}{2m + 4 - 2s}$
(Equation 11, `main.tex:604`). -/
def chiGeneral (N : ℝ) (n m : ℕ) : ℝ :=
  N * (evenBinomPartialSum n m : ℝ)

/-- Layered-circuit total Pauli rank bound
$\chi_t^{(layered)}(N, n, m) = \frac{N}{m+1} \sum_{s=1}^{m} s \binom{2n}{2m + 4 - 2s}$
(Equation 12, `main.tex:615`). -/
noncomputable def chiLayered (N : ℝ) (n m : ℕ) : ℝ :=
  N / ((m : ℝ) + 1) * (weightedEvenBinomPartialSum n m : ℝ)

/-- Standard normal cumulative distribution function $\Phi(\alpha) = \mathbb{P}(Z \le \alpha)$
for $Z \sim \mathcal{N}(0, 1)$, using Mathlib's `ProbabilityTheory.cdf` and `gaussianReal`. -/
noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

/-! ### Semantic interface lemmas for downstream modules -/


/-- Formula for `qubitX` as a single-qubit Pauli string. -/
theorem qubitX_eq_pauliString (n : ℕ) (k : Fin n) :
    qubitX n k = pauliString n (fun i ↦ if i = k then .X else .I) := by
  rfl

/-- Formula for `qubitY` as a single-qubit Pauli string. -/
theorem qubitY_eq_pauliString (n : ℕ) (k : Fin n) :
    qubitY n k = pauliString n (fun i ↦ if i = k then .Y else .I) := by
  rfl

/-- Formula for `qubitZ` as a single-qubit Pauli string. -/
theorem qubitZ_eq_pauliString (n : ℕ) (k : Fin n) :
    qubitZ n k = pauliString n (fun i ↦ if i = k then .Z else .I) := by
  rfl

/-- Formula for `majoranaPauliLabel` at qubit `i`. -/
theorem majoranaPauliLabel_apply (n : ℕ) (μ : Fin (2 * n)) (i : Fin n) :
    majoranaPauliLabel n μ i =
      if i.val < μ.val / 2 then .Z
      else if i.val = μ.val / 2 then (if μ.val % 2 = 0 then .X else .Y)
      else .I := by
  rfl

/-- Formula for `majoranaOp` as a Jordan–Wigner Pauli string. -/
theorem majoranaOp_eq_pauliString (n : ℕ) (μ : Fin (2 * n)) :
    majoranaOp n μ = pauliString n (majoranaPauliLabel n μ) := by
  rfl

/-- Formula for `majoranaMonomial` as an ordered product of Majorana spinors. -/
theorem majoranaMonomial_eq_list_prod (n : ℕ) (S : Finset (Fin (2 * n))) :
    majoranaMonomial n S = ((S.sort (· ≤ ·)).map (majoranaOp n)).prod := by
  rfl

/-- Characterization of `majoranaSpan n k` as the span of degree-$k$ Majorana monomials. -/
theorem majoranaSpan_eq_span (n k : ℕ) :
    majoranaSpan n k =
      Submodule.span ℂ ((majoranaMonomial n) '' {S : Finset (Fin (2 * n)) | S.card = k}) := by
  rfl

/-- Expansion formula for `quadraticHamiltonian`. -/
theorem quadraticHamiltonian_eq_sum (n : ℕ) (α : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    quadraticHamiltonian n α =
      (-Complex.I) • ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n),
        (α μ ν : ℂ) • (majoranaOp n μ * majoranaOp n ν) := by
  rfl

/-- Matrix-exponential formula for `gaussianUnitary`. -/
theorem gaussianUnitary_eq_exp (n : ℕ) (α : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    gaussianUnitary n α = NormedSpace.exp (Complex.I • quadraticHamiltonian n α) := by
  rfl

/-- Entry formula for `matchgateMatrix`. -/
theorem matchgateMatrix_apply (A B : Matrix Bool Bool ℂ) (p q : Bool × Bool) :
    matchgateMatrix A B p q =
      if p.1 = p.2 then (if q.1 = q.2 then A p.1 q.1 else 0)
      else (if q.1 = q.2 then 0 else B p.1 q.1) := by
  rfl

/-- Entry formula for `rzGate`. -/
theorem rzGate_apply (θ : ℝ) (b c : Bool) :
    rzGate θ b c =
      if b = c then
        Complex.exp (if b then Complex.I * (θ / 2 : ℂ) else -(Complex.I * (θ / 2 : ℂ)))
      else 0 := by
  rfl

/-- Entry formula for `cphaseGate`. -/
theorem cphaseGate_apply (φ : ℝ) (p q : Bool × Bool) :
    cphaseGate φ p q =
      if p = q then (if p = (true, true) then Complex.exp (Complex.I * (φ : ℂ)) else 1)
      else 0 := by
  rfl

/-- Matrix-exponential formula for `oddNonGaussianUnitary`. -/
theorem oddNonGaussianUnitary_eq_exp (n : ℕ) (μ : Fin (2 * n)) (θ : ℝ) :
    oddNonGaussianUnitary n μ θ = NormedSpace.exp ((Complex.I * (θ : ℂ)) • majoranaOp n μ) := by
  rfl

/-- Matrix-exponential formula for `zzGate`. -/
theorem zzGate_eq_exp (n : ℕ) (a b : Fin n) (θ : ℝ) :
    zzGate n a b θ = NormedSpace.exp ((Complex.I * (θ : ℂ)) • (qubitZ n a * qubitZ n b)) := by
  rfl

/-- Formula for `criticalM`. -/
theorem criticalM_eq_div_sub_one (n : ℕ) : criticalM n = n / 2 - 1 := by
  rfl

/-- Formula for `geomRatio`. -/
theorem geomRatio_eq_sq (n m : ℕ) :
    geomRatio n m = ((2 * (m : ℝ) + 2) / (2 * (n : ℝ) - 2 * (m : ℝ) - 1)) ^ 2 := by
  rfl

/-- Sum formula for `evenBinomPartialSum`. -/
theorem evenBinomPartialSum_eq_sum (n m : ℕ) :
    evenBinomPartialSum n m = ∑ s ∈ Finset.Icc 1 m, (2 * n).choose (2 * m + 4 - 2 * s) := by
  rfl

/-- Sum formula for `weightedEvenBinomPartialSum`. -/
theorem weightedEvenBinomPartialSum_eq_sum (n m : ℕ) :
    weightedEvenBinomPartialSum n m =
      ∑ s ∈ Finset.Icc 1 m, s * (2 * n).choose (2 * m + 4 - 2 * s) := by
  rfl

/-- Product formula for `chiGeneral`. -/
theorem chiGeneral_eq_mul_sum (N : ℝ) (n m : ℕ) :
    chiGeneral N n m = N * (evenBinomPartialSum n m : ℝ) := by
  rfl

/-- Nonnegativity of `chiGeneral` for nonnegative gate count `N`. -/
theorem chiGeneral_nonneg {N : ℝ} (hN : 0 ≤ N) (n m : ℕ) : 0 ≤ chiGeneral N n m := by
  rw [chiGeneral_eq_mul_sum]
  exact mul_nonneg hN (Nat.cast_nonneg _)

/-- Product formula for `chiLayered`. -/
theorem chiLayered_eq_div_mul_sum (N : ℝ) (n m : ℕ) :
    chiLayered N n m = N / ((m : ℝ) + 1) * (weightedEvenBinomPartialSum n m : ℝ) := by
  rfl

/-- Nonnegativity of `chiLayered` for nonnegative gate count `N`. -/
theorem chiLayered_nonneg {N : ℝ} (hN : 0 ≤ N) (n m : ℕ) : 0 ≤ chiLayered N n m := by
  rw [chiLayered_eq_div_mul_sum]
  exact mul_nonneg (div_nonneg hN (by positivity)) (Nat.cast_nonneg _)

/-- Characterization of `compoundMatrix` via `Matrix.compound`. -/
theorem compoundMatrix_eq_compound (k n : ℕ) (R : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    compoundMatrix k n R = Matrix.compound k R := by
  rfl

/-- CDF characterization of `stdNormalCDF`. -/
theorem stdNormalCDF_eq_cdf (x : ℝ) :
    stdNormalCDF x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by
  rfl

end Papers.arxiv_2302_02654
