module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "Higher-order
   generalizations of the $A_6^{(1)}$- and $A_4^{(1)}$-surface type $q$-Painlev\'e equations",
   arXiv:2304.03467 (v1), https://arxiv.org/abs/2304.03467v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03467.CACLax
public import Papers.arxiv_2304_03467.OddReduction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lax Pair for the Odd-Case System $q\mathrm{P}^{(2N)}(A_4^{(1)})$ (Theorem 4 & Section 4.3)

Formalizes Theorem 4 (`\label{theorem:lax_n=odd}`, `main.tex:414-454`) and its periodic-reduction
proof in Section 4.3 (`\label{subsection:proof_Lax_n=odd}`, `main.tex:1929-2068`) of Nakazono
(`arXiv:2304.03467v1`), including the $(-1)$ modified Jacobi theta gauge remark.

## Main declarations

- `oddLaxWeight`, `diagMat2`, `oddLaxMRaw`, `oddLaxM`, `oddLaxK`, `oddLaxChainPrefix`,
  `oddLaxChain`, `oddLaxRight`, `oddLaxA`, `oddLaxB`: Theorem 4 Lax matrices and weights.
- `oddInterMat`, `oddLaxMRaw_mul_oddInterMat`, `diagMat2_mul_oddInterMat`, `theorem_lax_n_odd`:
  direct algebraic Lax compatibility for all $N \ge 1$ over any field `K` via backward
  matrix-intertwining induction.
- `theorem_lax_n_odd_solution`, `theorem_lax_n_odd_N1_iff`, `theorem_lax_n_odd_birational`:
  global `IsQP2NA4Solution` form, $N = 1$ converse equivalence, and birational realization on
  `RatFun K (OddVar N)` via `oddBiratRep`.
- `oddBasePt`, `oddPsi`, `oddSpectralX`, `oddStateF`, `oddShiftPrefixState`, `oddShiftPrefixPhi`,
  `oddShiftTxState`, `oddShiftTxPhi`, `oddPsi_shiftZero_eq`, `oddPsi_shiftSpatial_eq`,
  `oddPeriodic_mu_div_alpha`, `oddStateF_prods`, `oddPsi_shiftTx_eq`, `oddZeroEq_ratio_eq`,
  `oddPsi_shiftZero_laxB_eq`, `oddShiftTx_param_actions`, `oddShiftZero_param_actions`,
  `odd_modified_theta_gauge`: Section 4.3 periodic-reduction derivation from `CACLax`, shift
  actions on parameters and variables, and the $(-1)$ modified Jacobi theta gauge remark.
-/

public section

namespace Papers.arxiv_2304_03467

open Matrix

private lemma mat2_ext' {K : Type*} {M N : Matrix (Fin 2) (Fin 2) K}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) :
    M = N := by
  ext r s; fin_cases r <;> fin_cases s <;> assumption

section OddLaxMatrices
variable {K : Type*}

/-- Spectral weight $d_i = (\prod_{k=i}^{2N} a_k^{2N+1}) / \prod_{k=1}^{2N} a_k^k$
(0-indexed `i : Fin (2 * N + 1)`) of Theorem 4 (`main.tex:441-444`). -/
def oddLaxWeight [Field K] (N : ℕ) (a : Fin (2 * N) → K) (i : Fin (2 * N + 1)) : K :=
  (∏ k : Fin (2 * N - i.1), a ⟨i.1 + k.1, by omega⟩ ^ (2 * N + 1)) /
    (∏ k : Fin (2 * N), a k ^ (k.1 + 1))

theorem oddLaxWeight_def [Field K] (N : ℕ) (a : Fin (2 * N) → K) (i : Fin (2 * N + 1)) :
    oddLaxWeight N a i = (∏ k : Fin (2 * N - i.1), a ⟨i.1 + k.1, by omega⟩ ^ (2 * N + 1)) /
      (∏ k : Fin (2 * N), a k ^ (k.1 + 1)) := by rfl

theorem oddLaxWeight_ne_zero [Field K] (N : ℕ) {a : Fin (2 * N) → K}
    (ha : ∀ k, a k ≠ 0) (i : Fin (2 * N + 1)) : oddLaxWeight N a i ≠ 0 := by
  rw [oddLaxWeight_def]
  exact div_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (ha _))
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (ha _))

/-- Initial weight $d_0 = (\prod_{k=1}^{2N} a_k^{k - 2N - 1})^{-1}$ (`main.tex:430, 2035`). -/
theorem oddLaxWeight_zero [Field K] (N : ℕ) {a : Fin (2 * N) → K} (ha : ∀ k, a k ≠ 0) :
    oddLaxWeight N a ⟨0, by omega⟩ =
      (∏ k : Fin (2 * N), a k ^ ((k.1 + 1 : ℤ) - (2 * N + 1 : ℤ)))⁻¹ := by
  rw [oddLaxWeight_def, ← Finset.prod_inv_distrib]
  have htop : (∏ k : Fin (2 * N - 0), a ⟨0 + k.1, by omega⟩ ^ (2 * N + 1)) =
      ∏ k : Fin (2 * N), a k ^ (2 * N + 1) :=
    Fintype.prod_equiv (finCongr (Nat.sub_zero (2 * N))) _ _ fun k ↦
      congrArg (· ^ (2 * N + 1)) (congrArg a (Fin.ext (by simp)))
  rw [htop, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← _root_.zpow_neg, neg_sub, zpow_sub₀ (ha k),
    show ((2 * N : ℤ) + 1) = ((2 * N + 1 : ℕ) : ℤ) by push_cast; rfl,
    show ((k.1 : ℤ) + 1) = ((k.1 + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, zpow_natCast]

/-- Terminal weight $d_{2N} = (\prod_{k=1}^{2N} a_k^k)^{-1}$. -/
theorem oddLaxWeight_last [Field K] (N : ℕ) (a : Fin (2 * N) → K) :
    oddLaxWeight N a ⟨2 * N, by omega⟩ = (∏ k : Fin (2 * N), a k ^ (k.1 + 1))⁻¹ := by
  rw [oddLaxWeight_def]
  have htop : (∏ k : Fin (2 * N - 2 * N), a ⟨2 * N + k.1, by omega⟩ ^ (2 * N + 1)) = 1 :=
    Finset.prod_eq_one fun k _ ↦ absurd k.2 (by omega)
  rw [htop, one_div]

/-- Adjacent weight ratio $d_j = a_{j+1}^{2N+1} d_{j+1}$ (`j : Fin (2 * N)`). -/
theorem oddLaxWeight_succ_mul [Field K] (N : ℕ) (a : Fin (2 * N) → K) (j : Fin (2 * N)) :
    oddLaxWeight N a ⟨j.1, by omega⟩ =
      a j ^ (2 * N + 1) * oddLaxWeight N a ⟨j.1 + 1, by omega⟩ := by
  have hj := j.isLt
  rw [oddLaxWeight_def, oddLaxWeight_def, mul_div_assoc']; congr 1
  have heq : (∏ k : Fin (2 * N - j.1), a ⟨j.1 + k.1, by omega⟩ ^ (2 * N + 1)) =
      ∏ k : Fin ((2 * N - (j.1 + 1)) + 1), a ⟨j.1 + k.1, by omega⟩ ^ (2 * N + 1) :=
    Fintype.prod_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
  rw [heq, Fin.prod_univ_succ]; congr 1
  exact Finset.prod_congr rfl fun k _ ↦
    congrArg (· ^ (2 * N + 1)) (congrArg a (Fin.ext (by dsimp; omega)))

/-- $2 \times 2$ diagonal matrix $\mathrm{diag}(u, v)$. -/
def diagMat2 [Zero K] (u v : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun r s ↦ match r, s with | 0, 0 => u | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => v
@[simp] theorem diagMat2_00 [Zero K] (u v : K) : diagMat2 u v 0 0 = u := by rfl
@[simp] theorem diagMat2_01 [Zero K] (u v : K) : diagMat2 u v 0 1 = 0 := by rfl
@[simp] theorem diagMat2_10 [Zero K] (u v : K) : diagMat2 u v 1 0 = 0 := by rfl
@[simp] theorem diagMat2_11 [Zero K] (u v : K) : diagMat2 u v 1 1 = v := by rfl
@[simp] theorem diagMat2_mul [NonUnitalNonAssocSemiring K] (u₁ v₁ u₂ v₂ : K) :
    diagMat2 u₁ v₁ * diagMat2 u₂ v₂ = diagMat2 (u₁ * u₂) (v₁ * v₂) := by
  apply mat2_ext' <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] theorem diagMat2_one [Zero K] [One K] :
    (diagMat2 (1 : K) 1 : Matrix (Fin 2) (Fin 2) K) = 1 := by apply mat2_ext' <;> simp
@[simp] theorem diagMat2_mulVec_0 [NonUnitalNonAssocSemiring K] (u v : K) (w : Fin 2 → K) :
    (diagMat2 u v *ᵥ w) 0 = u * w 0 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp] theorem diagMat2_mulVec_1 [NonUnitalNonAssocSemiring K] (u v : K) (w : Fin 2 → K) :
    (diagMat2 u v *ᵥ w) 1 = v * w 1 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Raw $2 \times 2$ spectral matrix $\begin{pmatrix} d x & 1 \\ 1 & d x \end{pmatrix}$. -/
def oddLaxMRaw [Mul K] [One K] (d x : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun r s ↦ match r, s with | 0, 0 => d * x | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => d * x
@[simp] theorem oddLaxMRaw_00 [Mul K] [One K] (d x : K) : oddLaxMRaw d x 0 0 = d * x := by rfl
@[simp] theorem oddLaxMRaw_01 [Mul K] [One K] (d x : K) : oddLaxMRaw d x 0 1 = 1 := by rfl
@[simp] theorem oddLaxMRaw_10 [Mul K] [One K] (d x : K) : oddLaxMRaw d x 1 0 = 1 := by rfl
@[simp] theorem oddLaxMRaw_11 [Mul K] [One K] (d x : K) : oddLaxMRaw d x 1 1 = d * x := by rfl

/-- Lax factor $M_{i+1}$ (`i : Fin (2 * N + 1)`) of Theorem 4 (`main.tex:441-444`). -/
def oddLaxM [Field K] (N : ℕ) (a : Fin (2 * N) → K) (x : K) (i : Fin (2 * N + 1)) :
    Matrix (Fin 2) (Fin 2) K := oddLaxMRaw (oddLaxWeight N a i) x
theorem oddLaxM_def [Field K] (N : ℕ) (a : Fin (2 * N) → K) (x : K) (i : Fin (2 * N + 1)) :
    oddLaxM N a x i = oddLaxMRaw (oddLaxWeight N a i) x := by rfl
@[simp] theorem oddLaxM_00 [Field K] (N : ℕ) (a : Fin (2 * N) → K) (x : K)
    (i : Fin (2 * N + 1)) : oddLaxM N a x i 0 0 = oddLaxWeight N a i * x := by rfl
@[simp] theorem oddLaxM_01 [Field K] (N : ℕ) (a : Fin (2 * N) → K) (x : K)
    (i : Fin (2 * N + 1)) : oddLaxM N a x i 0 1 = 1 := by rfl
@[simp] theorem oddLaxM_10 [Field K] (N : ℕ) (a : Fin (2 * N) → K) (x : K)
    (i : Fin (2 * N + 1)) : oddLaxM N a x i 1 0 = 1 := by rfl
@[simp] theorem oddLaxM_11 [Field K] (N : ℕ) (a : Fin (2 * N) → K) (x : K)
    (i : Fin (2 * N + 1)) : oddLaxM N a x i 1 1 = oddLaxWeight N a i * x := by rfl

/-- Diagonal Lax factor $K_{j+1} = \mathrm{diag}(c^{2(-1)^{j+1}}, -G_{j+1}^{-1})$
(`j : Fin (2 * N)`) of Theorem 4 (`main.tex:445`). -/
def oddLaxK [Field K] (N : ℕ) (c : K) (G : Fin (2 * N) → K) (j : Fin (2 * N)) :
    Matrix (Fin 2) (Fin 2) K := diagMat2 (cSignPow c (j.1 + 1)) (-(G j)⁻¹)
theorem oddLaxK_def [Field K] (N : ℕ) (c : K) (G : Fin (2 * N) → K) (j : Fin (2 * N)) :
    oddLaxK N c G j = diagMat2 (cSignPow c (j.1 + 1)) (-(G j)⁻¹) := by rfl
@[simp] theorem oddLaxK_00 [Field K] (N : ℕ) (c : K) (G : Fin (2 * N) → K) (j : Fin (2 * N)) :
    oddLaxK N c G j 0 0 = cSignPow c (j.1 + 1) := by rfl
@[simp] theorem oddLaxK_01 [Field K] (N : ℕ) (c : K) (G : Fin (2 * N) → K) (j : Fin (2 * N)) :
    oddLaxK N c G j 0 1 = 0 := by rfl
@[simp] theorem oddLaxK_10 [Field K] (N : ℕ) (c : K) (G : Fin (2 * N) → K) (j : Fin (2 * N)) :
    oddLaxK N c G j 1 0 = 0 := by rfl
@[simp] theorem oddLaxK_11 [Field K] (N : ℕ) (c : K) (G : Fin (2 * N) → K) (j : Fin (2 * N)) :
    oddLaxK N c G j 1 1 = -(G j)⁻¹ := by rfl

/-- Partial chain product $M_{m+1} K_m M_m \cdots K_1 M_1$ for `m ≤ 2 * N`. -/
def oddLaxChainPrefix [Field K] (N : ℕ) (a : Fin (2 * N) → K) (c : K) (G : Fin (2 * N) → K)
    (x : K) : (m : ℕ) → m ≤ 2 * N → Matrix (Fin 2) (Fin 2) K
  | 0, _ => oddLaxM N a x ⟨0, by omega⟩
  | m + 1, hm => oddLaxM N a x ⟨m + 1, by omega⟩ * oddLaxK N c G ⟨m, by omega⟩ *
      oddLaxChainPrefix N a c G x m (by omega)
@[simp] theorem oddLaxChainPrefix_zero [Field K] (N : ℕ) (a : Fin (2 * N) → K) (c : K)
    (G : Fin (2 * N) → K) (x : K) (h0 : 0 ≤ 2 * N) :
    oddLaxChainPrefix N a c G x 0 h0 = oddLaxM N a x ⟨0, by omega⟩ := by rfl
@[simp] theorem oddLaxChainPrefix_succ [Field K] (N : ℕ) (a : Fin (2 * N) → K) (c : K)
    (G : Fin (2 * N) → K) (x : K) (m : ℕ) (hm : m + 1 ≤ 2 * N) :
    oddLaxChainPrefix N a c G x (m + 1) hm = oddLaxM N a x ⟨m + 1, by omega⟩ *
      oddLaxK N c G ⟨m, by omega⟩ * oddLaxChainPrefix N a c G x m (by omega) := by rfl

/-- Full chain product $M_{2N+1} K_{2N} M_{2N} \cdots K_1 M_1$ (`main.tex:420`). -/
def oddLaxChain [Field K] (N : ℕ) (a : Fin (2 * N) → K) (c : K) (G : Fin (2 * N) → K) (x : K) :
    Matrix (Fin 2) (Fin 2) K := oddLaxChainPrefix N a c G x (2 * N) le_rfl
theorem oddLaxChain_def [Field K] (N : ℕ) (a : Fin (2 * N) → K) (c : K) (G : Fin (2 * N) → K)
    (x : K) : oddLaxChain N a c G x = oddLaxChainPrefix N a c G x (2 * N) le_rfl := by rfl

/-- Common right factor of Theorem 4 (`main.tex:421-424, 432-435`). -/
def oddLaxRight [Field K] (N : ℕ) (p t c : K) (G : Fin (2 * N) → K) (x : K) :
    Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun r s ↦ match r, s with
    | 0, 0 => p⁻¹ * c * t * x | 0, 1 => c⁻¹
    | 1, 0 => c ^ 2 * ∏ k : Fin N, G ⟨2 * k.1 + 1, by omega⟩ | 1, 1 => 0
@[simp] theorem oddLaxRight_00 [Field K] (N : ℕ) (p t c : K) (G : Fin (2 * N) → K) (x : K) :
    oddLaxRight N p t c G x 0 0 = p⁻¹ * c * t * x := by rfl
@[simp] theorem oddLaxRight_01 [Field K] (N : ℕ) (p t c : K) (G : Fin (2 * N) → K) (x : K) :
    oddLaxRight N p t c G x 0 1 = c⁻¹ := by rfl
@[simp] theorem oddLaxRight_10 [Field K] (N : ℕ) (p t c : K) (G : Fin (2 * N) → K) (x : K) :
    oddLaxRight N p t c G x 1 0 = c ^ 2 * ∏ k : Fin N, G ⟨2 * k.1 + 1, by omega⟩ := by rfl
@[simp] theorem oddLaxRight_11 [Field K] (N : ℕ) (p t c : K) (G : Fin (2 * N) → K) (x : K) :
    oddLaxRight N p t c G x 1 1 = 0 := by rfl

/-- Spectral-shift Lax matrix $A(x, t)$ of Theorem 4 (`main.tex:418-425`). -/
def oddLaxA [Field K] (N : ℕ) (p t c : K) (a G : Fin (2 * N) → K) (x : K) :
    Matrix (Fin 2) (Fin 2) K :=
  diagMat2 c⁻¹ (∏ k : Fin N, G ⟨2 * k.1, by omega⟩) * oddLaxChain N a c G x *
    oddLaxRight N p t c G x
theorem oddLaxA_def [Field K] (N : ℕ) (p t c : K) (a G : Fin (2 * N) → K) (x : K) :
    oddLaxA N p t c a G x = diagMat2 c⁻¹ (∏ k : Fin N, G ⟨2 * k.1, by omega⟩) *
      oddLaxChain N a c G x * oddLaxRight N p t c G x := by rfl

/-- Time-evolution Lax matrix $B(x, t)$ of Theorem 4 (`main.tex:427-436`). -/
def oddLaxB [Field K] (N : ℕ) (p t c : K) (a G Gbar : Fin (2 * N) → K) (x : K) :
    Matrix (Fin 2) (Fin 2) K :=
  diagMat2 c⁻¹ ((c ^ 4)⁻¹ * (∏ k : Fin N, Gbar ⟨2 * k.1 + 1, by omega⟩) +
      (t / c ^ 3) * (∏ k : Fin (2 * N), a k ^ ((k.1 + 1 : ℤ) - (2 * N + 1 : ℤ)))) *
    oddLaxRight N p t c G x
theorem oddLaxB_def [Field K] (N : ℕ) (p t c : K) (a G Gbar : Fin (2 * N) → K) (x : K) :
    oddLaxB N p t c a G Gbar x =
      diagMat2 c⁻¹ ((c ^ 4)⁻¹ * (∏ k : Fin N, Gbar ⟨2 * k.1 + 1, by omega⟩) +
          (t / c ^ 3) * (∏ k : Fin (2 * N), a k ^ ((k.1 + 1 : ℤ) - (2 * N + 1 : ℤ)))) *
        oddLaxRight N p t c G x := by rfl

end OddLaxMatrices

section DirectLaxCompatibility

/-- $2 \times 2$ intertwining matrix $\begin{pmatrix} \alpha x & \beta \\ \gamma & 0
\end{pmatrix}$ used to propagate compatibility across the chain $M_{2N+1} K_{2N} \cdots K_1 M_1$. -/
def oddInterMat {K : Type*} [Mul K] [Zero K] (α β γ x : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun r s ↦ match r, s with | 0, 0 => α * x | 0, 1 => β | 1, 0 => γ | 1, 1 => 0
@[simp] theorem oddInterMat_00 {K : Type*} [Mul K] [Zero K] (α β γ x : K) :
    oddInterMat α β γ x 0 0 = α * x := by rfl
@[simp] theorem oddInterMat_01 {K : Type*} [Mul K] [Zero K] (α β γ x : K) :
    oddInterMat α β γ x 0 1 = β := by rfl
@[simp] theorem oddInterMat_10 {K : Type*} [Mul K] [Zero K] (α β γ x : K) :
    oddInterMat α β γ x 1 0 = γ := by rfl
@[simp] theorem oddInterMat_11 {K : Type*} [Mul K] [Zero K] (α β γ x : K) :
    oddInterMat α β γ x 1 1 = 0 := by rfl

/-- $M$-intertwining identity: if $\alpha = d(\beta - \gamma)$, then $M(d, x)$ swaps the
off-diagonal entries of `oddInterMat α β γ x`. -/
theorem oddLaxMRaw_mul_oddInterMat {K : Type*} [CommRing K] {d α β γ : K}
    (h : α = d * (β - γ)) (x : K) :
    oddLaxMRaw d x * oddInterMat α β γ x = oddInterMat α γ β x * oddLaxMRaw d x := by
  apply mat2_ext' <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h] <;> ring

/-- $K$-intertwining identity: shifting `oddInterMat` across $K_j$ and $\overline{K}_j$. -/
theorem diagMat2_mul_oddInterMat {K : Type*} [Field K] {s G Gb α₀ β₀ γ₀ α₁ β₁ γ₁ : K}
    (hs : s ≠ 0) (hG : G ≠ 0) (hGb : Gb ≠ 0)
    (hα : α₀ = s ^ 2 * α₁) (hβ : β₀ = -(s * Gb * γ₁)) (hγ : γ₀ = -(s * G⁻¹ * β₁)) (x : K) :
    diagMat2 s⁻¹ (-Gb⁻¹) * oddInterMat α₀ γ₀ β₀ x =
      oddInterMat α₁ β₁ γ₁ x * diagMat2 s (-G⁻¹) := by
  apply mat2_ext' <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hα, hβ, hγ] <;>
    field_simp [hs, hG, hGb]

private def oddBackTriple {K : Type*} [Field K] (N : ℕ) (t c : K) (a G Gbar : Fin (2 * N) → K) :
    (r : ℕ) → r ≤ 2 * N → K × K × K
  | 0, _ =>
      let α := t / c ^ 2; let γ := (∏ k : Fin N, G ⟨2 * k.1, by omega⟩) / c ^ 3
      (α, γ + α / oddLaxWeight N a ⟨2 * N, by omega⟩, γ)
  | r + 1, hr =>
      let prev := oddBackTriple N t c a G Gbar r (by omega)
      let j : Fin (2 * N) := ⟨2 * N - (r + 1), by omega⟩
      let s := cSignPow c (j.1 + 1)
      (s ^ 2 * prev.1, -(s * Gbar j * prev.2.2), -(s * (G j)⁻¹ * prev.2.1))

private lemma oddBackTriple_congr {K : Type*} [Field K] (N : ℕ) (t c : K)
    (a G Gbar : Fin (2 * N) → K) {r₁ r₂ : ℕ} (h : r₁ = r₂) (h₁ : r₁ ≤ 2 * N) (h₂ : r₂ ≤ 2 * N) :
    oddBackTriple N t c a G Gbar r₁ h₁ = oddBackTriple N t c a G Gbar r₂ h₂ := by subst h; rfl

private lemma oddBackTriple_step {K : Type*} [Field K] (N : ℕ) (t c : K)
    (a G Gbar : Fin (2 * N) → K) {m : ℕ} (hm : m < 2 * N) :
    let cur := oddBackTriple N t c a G Gbar (2 * N - m) (by omega)
    let nxt := oddBackTriple N t c a G Gbar (2 * N - (m + 1)) (by omega)
    cur.1 = cSignPow c (m + 1) ^ 2 * nxt.1 ∧
    cur.2.1 = -(cSignPow c (m + 1) * Gbar ⟨m, hm⟩ * nxt.2.2) ∧
    cur.2.2 = -(cSignPow c (m + 1) * (G ⟨m, hm⟩)⁻¹ * nxt.2.1) := by
  have hcast := oddBackTriple_congr N t c a G Gbar (r₁ := 2 * N - m)
    (r₂ := (2 * N - (m + 1)) + 1) (by omega) (by omega) (by omega)
  have hval : 2 * N - ((2 * N - (m + 1)) + 1) = m := by omega
  dsimp only; rw [hcast]; simp [oddBackTriple, hval]

private lemma oddBackTriple_invariants {K : Type*} [Field K] (N : ℕ) (hN : 1 ≤ N)
    (p t c : K) (a G Gbar : Fin (2 * N) → K) (hc : c ≠ 0) (ha : ∀ k, a k ≠ 0) (hG : ∀ i, G i ≠ 0)
    (hden1 : ∀ i : Fin (2 * N), a i ^ (2 * N + 1) - cSignPow c (i.1 + 1) * G i ≠ 0)
    (hden2 : ∀ (i : Fin (2 * N)) (hi : i.1 + 1 < 2 * N),
      1 - a ⟨i.1 + 1, hi⟩ ^ (2 * N + 1) * cSignPow c (i.1 + 1) * Gbar ⟨i.1 + 1, hi⟩ ≠ 0)
    (hstep : IsQP2NA4Step N p t c a G Gbar) :
    ∀ (r : ℕ) (hr : r ≤ 2 * N),
      let m := 2 * N - r; let tr := oddBackTriple N t c a G Gbar r hr
      let d := oddLaxWeight N a ⟨m, by omega⟩
      tr.2.1 - tr.2.2 = tr.1 / d ∧
        (∀ hm : 0 < m, a ⟨m - 1, by omega⟩ ^ (2 * N + 1) *
              (Gbar ⟨m - 1, by omega⟩ * G ⟨m - 1, by omega⟩ - 1) * tr.2.2 =
            (a ⟨m - 1, by omega⟩ ^ (2 * N + 1) - cSignPow c m * G ⟨m - 1, by omega⟩) *
              (tr.1 / d)) := by
  intro r; induction r with
  | zero =>
    intro hr; dsimp only [Nat.sub_zero, oddBackTriple]; refine ⟨by ring, fun _ ↦ ?_⟩
    have hlast := hstep ⟨2 * N - 1, by omega⟩; rw [dite_eq_right (by dsimp; omega)] at hlast
    have hidx : (⟨2 * N - 1, by omega⟩ : Fin (2 * N)).1 + 1 = 2 * N := by dsimp; omega
    rw [hidx] at hlast
    have hPo : (∏ k : Fin N, G ⟨2 * k.1, by omega⟩) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hG _
    have hhd : a ⟨2 * N - 1, by omega⟩ ^ (2 * N + 1) -
        cSignPow c (2 * N) * G ⟨2 * N - 1, by omega⟩ ≠ 0 := by
      simpa only [hidx] using hden1 ⟨2 * N - 1, by omega⟩
    rw [div_eq_div_iff hhd hPo] at hlast; rw [oddLaxWeight_last]
    have hpa : (∏ k : Fin (2 * N), a k ^ (k.1 + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (ha _)
    field_simp [hc, hPo, hpa]; linear_combination hlast
  | succ r ih =>
    intro hr; obtain ⟨ih1, ih2⟩ := ih (by omega)
    let j : Fin (2 * N) := ⟨2 * N - (r + 1), by omega⟩
    set prev := oddBackTriple N t c a G Gbar r (by omega)
    set s := cSignPow c (j.1 + 1); set aj := a j ^ (2 * N + 1)
    set dj := oddLaxWeight N a ⟨j.1, by omega⟩; set dj1 := oddLaxWeight N a ⟨j.1 + 1, by omega⟩
    have haj : aj ≠ 0 := pow_ne_zero _ (ha j); have hdj1 : dj1 ≠ 0 := oddLaxWeight_ne_zero N ha _
    have hGj : G j ≠ 0 := hG j; have hsj : s ≠ 0 := cSignPow_ne_zero hc _
    have hd_rel : dj = aj * dj1 := oddLaxWeight_succ_mul N a j
    have hI1_prev : prev.2.1 - prev.2.2 = prev.1 / dj1 := by
      simpa only [show (⟨2 * N - r, by omega⟩ : Fin (2 * N + 1)) = ⟨j.1 + 1, by omega⟩ from
        Fin.ext (by dsimp [j]; omega)] using ih1
    have hI2_prev : aj * (Gbar j * G j - 1) * prev.2.2 = (aj - s * G j) * (prev.1 / dj1) := by
      have hraw := ih2 (by omega)
      rw [show (⟨2 * N - r - 1, by omega⟩ : Fin (2 * N)) = j from Fin.ext (by dsimp [j]; omega),
        show (⟨2 * N - r, by omega⟩ : Fin (2 * N + 1)) = ⟨j.1 + 1, by omega⟩ from
          Fin.ext (by dsimp [j]; omega), show 2 * N - r = j.1 + 1 by dsimp [j]; omega] at hraw
      exact hraw
    have htr_val : oddBackTriple N t c a G Gbar (r + 1) hr =
        (s ^ 2 * prev.1, -(s * Gbar j * prev.2.2), -(s * (G j)⁻¹ * prev.2.1)) := rfl
    have hI1_cur : -(s * Gbar j * prev.2.2) - -(s * (G j)⁻¹ * prev.2.1) = s ^ 2 * prev.1 / dj := by
      rw [hd_rel]
      have h1 : G j * (-(s * Gbar j * prev.2.2) - -(s * (G j)⁻¹ * prev.2.1)) =
          s * ((prev.2.1 - prev.2.2) - (Gbar j * G j - 1) * prev.2.2) := by
        field_simp [hGj]; ring
      have hkey : aj * G j * (-(s * Gbar j * prev.2.2) - -(s * (G j)⁻¹ * prev.2.1)) =
          s ^ 2 * G j * (prev.1 / dj1) := by
        calc aj * G j * (-(s * Gbar j * prev.2.2) - -(s * (G j)⁻¹ * prev.2.1))
            = s * (aj * (prev.2.1 - prev.2.2) - aj * (Gbar j * G j - 1) * prev.2.2) := by
                rw [mul_assoc, h1]; ring
          _ = s * (aj * (prev.1 / dj1) - (aj - s * G j) * (prev.1 / dj1)) := by
                rw [hI1_prev, hI2_prev]
          _ = s ^ 2 * G j * (prev.1 / dj1) := by ring
      apply mul_left_cancel₀ (mul_ne_zero haj hGj); rw [hkey]; field_simp [haj, hGj, hdj1]
    refine ⟨by simpa only [htr_val] using hI1_cur, fun hm ↦ ?_⟩
    let j0 : Fin (2 * N) := ⟨j.1 - 1, by omega⟩
    have hj0_lt : j0.1 + 1 < 2 * N := by dsimp [j0, j]; omega
    have hj0_succ : (⟨j0.1 + 1, hj0_lt⟩ : Fin (2 * N)) = j := Fin.ext (by dsimp [j0, j]; omega)
    have hs_inv : cSignPow c (j0.1 + 1) = s⁻¹ := by
      have h := cSignPow_succ c (j0.1 + 1)
      rw [show (j0.1 + 1) + 1 = j.1 + 1 by dsimp [j0, j]; omega] at h
      exact (inv_eq_iff_eq_inv.mp h.symm)
    have hstep_j0 := hstep j0; rw [dite_eq_left hj0_lt, hj0_succ, hs_inv] at hstep_j0
    have hd1 : a j0 ^ (2 * N + 1) - s⁻¹ * G j0 ≠ 0 := by rw [← hs_inv]; exact hden1 j0
    have hd2 : 1 - aj * s⁻¹ * Gbar j ≠ 0 := by simpa only [hj0_succ, hs_inv] using hden2 j0 hj0_lt
    have hbridge : (Gbar j * G j - 1) * (-(s * (G j)⁻¹ * prev.2.1)) =
        (1 - aj * s⁻¹ * Gbar j) * (s ^ 2 * prev.1 / dj) := by
      rw [hd_rel]
      have h1 : G j * ((Gbar j * G j - 1) * (-(s * (G j)⁻¹ * prev.2.1))) =
          -s * (Gbar j * G j - 1) * (prev.2.2 + prev.1 / dj1) := by
        rw [show prev.2.1 = prev.2.2 + prev.1 / dj1 by linear_combination hI1_prev]
        field_simp [hGj]
      have h2 : aj * ((1 - aj * s⁻¹ * Gbar j) * (s ^ 2 * prev.1 / (aj * dj1))) =
          (s ^ 2 - aj * s * Gbar j) * (prev.1 / dj1) := by field_simp [haj, hsj, hdj1]
      have hmul : aj * G j * ((Gbar j * G j - 1) * (-(s * (G j)⁻¹ * prev.2.1)) -
          (1 - aj * s⁻¹ * Gbar j) * (s ^ 2 * prev.1 / (aj * dj1))) = 0 := by
        rw [mul_sub, mul_assoc aj (G j), h1,
          show aj * G j * ((1 - aj * s⁻¹ * Gbar j) * (s ^ 2 * prev.1 / (aj * dj1))) =
            G j * (aj * ((1 - aj * s⁻¹ * Gbar j) * (s ^ 2 * prev.1 / (aj * dj1)))) by ring, h2]
        linear_combination -s * hI2_prev
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero haj hGj))
    have hratio : (Gbar j * G j - 1) / (1 - aj * s⁻¹ * Gbar j) * (-(s * (G j)⁻¹ * prev.2.1)) =
        s ^ 2 * prev.1 / dj := by
      rw [div_mul_eq_mul_div, div_eq_iff hd2, mul_comm _ (1 - aj * s⁻¹ * Gbar j), hbridge]
    have hgoal_j0 : a j0 ^ (2 * N + 1) * (Gbar j0 * G j0 - 1) * (-(s * (G j)⁻¹ * prev.2.1)) =
        (a j0 ^ (2 * N + 1) - cSignPow c (j0.1 + 1) * G j0) * (s ^ 2 * prev.1 / dj) := by
      rw [← hratio, ← mul_assoc, ← hstep_j0, hs_inv, mul_div_cancel₀ _ hd1]
    rw [htr_val, show (⟨2 * N - (r + 1) - 1, by omega⟩ : Fin (2 * N)) = j0 from Fin.ext rfl,
      congrArg (cSignPow c) (show 2 * N - (r + 1) = j0.1 + 1 by dsimp [j0, j]; omega)]
    exact hgoal_j0

private lemma oddBackTriple_even_telescope {K : Type*} [Field K] (N : ℕ) (t c : K)
    (a G Gbar : Fin (2 * N) → K) (hc : c ≠ 0) (hG : ∀ i, G i ≠ 0) :
    let tr0 := oddBackTriple N t c a G Gbar (2 * N) le_rfl
    let trN := oddBackTriple N t c a G Gbar 0 (Nat.zero_le _)
    tr0.1 = trN.1 ∧
    (∏ k : Fin N, G ⟨2 * k.1, by omega⟩) * tr0.2.2 =
      (∏ k : Fin N, Gbar ⟨2 * k.1 + 1, by omega⟩) * trN.2.2 ∧
    (∏ k : Fin N, G ⟨2 * k.1 + 1, by omega⟩) * tr0.2.1 =
      (∏ k : Fin N, Gbar ⟨2 * k.1, by omega⟩) * trN.2.1 := by
  have hstep2 (k : ℕ) (hk : k < N) :
      let cur := oddBackTriple N t c a G Gbar (2 * N - 2 * k) (by omega)
      let nxt := oddBackTriple N t c a G Gbar (2 * N - 2 * (k + 1)) (by omega)
      cur.1 = nxt.1 ∧ G ⟨2 * k, by omega⟩ * cur.2.2 = Gbar ⟨2 * k + 1, by omega⟩ * nxt.2.2 ∧
        G ⟨2 * k + 1, by omega⟩ * cur.2.1 = Gbar ⟨2 * k, by omega⟩ * nxt.2.1 := by
    have h1 := oddBackTriple_step N t c a G Gbar (m := 2 * k) (by omega)
    have h2 := oddBackTriple_step N t c a G Gbar (m := 2 * k + 1) (by omega)
    have hcast := oddBackTriple_congr N t c a G Gbar (r₁ := 2 * N - (2 * k + 1 + 1))
      (r₂ := 2 * N - 2 * (k + 1)) (by omega) (by omega) (by omega)
    dsimp only at h1 h2 ⊢; rw [hcast] at h2
    rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2,
      cSignPow_of_odd c ⟨k, rfl⟩, cSignPow_of_even c ⟨k + 1, by omega⟩]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp [hc, hG ⟨2 * k, by omega⟩, hG ⟨2 * k + 1, by omega⟩]
  suffices hrec : ∀ (m : ℕ) (hm : m ≤ N),
      let tr := oddBackTriple N t c a G Gbar (2 * N - 2 * m) (by omega)
      let tr0 := oddBackTriple N t c a G Gbar (2 * N) le_rfl
      tr0.1 = tr.1 ∧
      (∏ k : Fin m, G ⟨2 * k.1, by omega⟩) * tr0.2.2 =
        (∏ k : Fin m, Gbar ⟨2 * k.1 + 1, by omega⟩) * tr.2.2 ∧
      (∏ k : Fin m, G ⟨2 * k.1 + 1, by omega⟩) * tr0.2.1 =
        (∏ k : Fin m, Gbar ⟨2 * k.1, by omega⟩) * tr.2.1 by
    have hN' := hrec N le_rfl
    have h0 := oddBackTriple_congr N t c a G Gbar (r₁ := 2 * N - 2 * N) (r₂ := 0)
      (by omega) (by omega) (Nat.zero_le _)
    dsimp only at hN' ⊢; rwa [h0] at hN'
  intro m; induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm; obtain ⟨ihA, ihG, ihB⟩ := ih (by omega); obtain ⟨sA, sG, sB⟩ := hstep2 m (by omega)
    dsimp only at ihA ihG ihB sA sG sB ⊢
    refine ⟨ihA.trans sA, ?_, ?_⟩
    · rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      calc _ = G ⟨2 * m, by omega⟩ * ((∏ i : Fin m, G ⟨2 * i.1, by omega⟩) *
              (oddBackTriple N t c a G Gbar (2 * N) le_rfl).2.2) := by ring
        _ = (∏ i : Fin m, Gbar ⟨2 * i.1 + 1, by omega⟩) * (G ⟨2 * m, by omega⟩ *
              (oddBackTriple N t c a G Gbar (2 * N - 2 * m) (by omega)).2.2) := by rw [ihG]; ring
        _ = _ := by rw [sG]; ring
    · rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      calc _ = G ⟨2 * m + 1, by omega⟩ * ((∏ i : Fin m, G ⟨2 * i.1 + 1, by omega⟩) *
              (oddBackTriple N t c a G Gbar (2 * N) le_rfl).2.1) := by ring
        _ = (∏ i : Fin m, Gbar ⟨2 * i.1, by omega⟩) * (G ⟨2 * m + 1, by omega⟩ *
              (oddBackTriple N t c a G Gbar (2 * N - 2 * m) (by omega)).2.1) := by rw [ihB]; ring
        _ = _ := by rw [sB]; ring

private lemma oddLaxChainPrefix_intertwine {K : Type*} [Field K] (N : ℕ) (hN : 1 ≤ N)
    (p t c : K) (a G Gbar : Fin (2 * N) → K)
    (hc : c ≠ 0) (ha : ∀ k, a k ≠ 0) (hG : ∀ i, G i ≠ 0) (hGbar : ∀ i, Gbar i ≠ 0)
    (hden1 : ∀ i : Fin (2 * N), a i ^ (2 * N + 1) - cSignPow c (i.1 + 1) * G i ≠ 0)
    (hden2 : ∀ (i : Fin (2 * N)) (hi : i.1 + 1 < 2 * N),
      1 - a ⟨i.1 + 1, hi⟩ ^ (2 * N + 1) * cSignPow c (i.1 + 1) * Gbar ⟨i.1 + 1, hi⟩ ≠ 0)
    (hstep : IsQP2NA4Step N p t c a G Gbar) (x : K) :
    ∀ (m : ℕ) (hm : m ≤ 2 * N),
      let tr0 := oddBackTriple N t c a G Gbar (2 * N) le_rfl
      let trm := oddBackTriple N t c a G Gbar (2 * N - m) (by omega)
      oddLaxChainPrefix N a c⁻¹ Gbar x m hm * oddInterMat tr0.1 tr0.2.1 tr0.2.2 x =
        oddInterMat trm.1 trm.2.2 trm.2.1 x * oddLaxChainPrefix N a c G x m hm := by
  have hinv := oddBackTriple_invariants N hN p t c a G Gbar hc ha hG hden1 hden2 hstep
  have hI1 (m : ℕ) (hm : m ≤ 2 * N) :
      let trm := oddBackTriple N t c a G Gbar (2 * N - m) (by omega)
      trm.1 = oddLaxWeight N a ⟨m, by omega⟩ * (trm.2.1 - trm.2.2) := by
    have hraw := (hinv (2 * N - m) (by omega)).1
    rw [show (⟨2 * N - (2 * N - m), by omega⟩ : Fin (2 * N + 1)) = ⟨m, by omega⟩ from
      Fin.ext (by dsimp; omega)] at hraw
    exact ((eq_div_iff (oddLaxWeight_ne_zero N ha ⟨m, by omega⟩)).mp hraw).symm.trans (mul_comm _ _)
  intro m; induction m with
  | zero =>
    intro hm; simp only [oddLaxChainPrefix_zero, oddLaxM_def]
    have h0 := oddBackTriple_congr N t c a G Gbar (r₁ := 2 * N - 0) (r₂ := 2 * N)
      (Nat.sub_zero _) (by omega) le_rfl
    have hI := hI1 0 (by omega); dsimp only at hI; rw [h0] at hI ⊢
    exact oddLaxMRaw_mul_oddInterMat hI x
  | succ m ih =>
    intro hm; simp only [oddLaxChainPrefix_succ]
    have hK := oddBackTriple_step N t c a G Gbar (m := m) (by omega)
    have hKmat : oddLaxK N c⁻¹ Gbar ⟨m, by omega⟩ *
          oddInterMat (oddBackTriple N t c a G Gbar (2 * N - m) (by omega)).1
            (oddBackTriple N t c a G Gbar (2 * N - m) (by omega)).2.2
            (oddBackTriple N t c a G Gbar (2 * N - m) (by omega)).2.1 x =
        oddInterMat (oddBackTriple N t c a G Gbar (2 * N - (m + 1)) (by omega)).1
            (oddBackTriple N t c a G Gbar (2 * N - (m + 1)) (by omega)).2.1
            (oddBackTriple N t c a G Gbar (2 * N - (m + 1)) (by omega)).2.2 x *
          oddLaxK N c G ⟨m, by omega⟩ := by
      rw [oddLaxK_def, oddLaxK_def, cSignPow_inv]
      exact diagMat2_mul_oddInterMat (cSignPow_ne_zero hc _) (hG _) (hGbar _) hK.1 hK.2.1 hK.2.2 x
    have hMmat := oddLaxMRaw_mul_oddInterMat (hI1 (m + 1) hm) x
    calc _ = oddLaxM N a x ⟨m + 1, by omega⟩ * (oddLaxK N c⁻¹ Gbar ⟨m, by omega⟩ *
            (oddLaxChainPrefix N a c⁻¹ Gbar x m (by omega) *
              oddInterMat (oddBackTriple N t c a G Gbar (2 * N) le_rfl).1
                (oddBackTriple N t c a G Gbar (2 * N) le_rfl).2.1
                (oddBackTriple N t c a G Gbar (2 * N) le_rfl).2.2 x)) := by
            simp only [Matrix.mul_assoc]
      _ = (oddLaxM N a x ⟨m + 1, by omega⟩ *
            oddInterMat (oddBackTriple N t c a G Gbar (2 * N - (m + 1)) (by omega)).1
              (oddBackTriple N t c a G Gbar (2 * N - (m + 1)) (by omega)).2.1
              (oddBackTriple N t c a G Gbar (2 * N - (m + 1)) (by omega)).2.2 x) *
            oddLaxK N c G ⟨m, by omega⟩ * oddLaxChainPrefix N a c G x m (by omega) := by
            rw [ih (by omega), ← Matrix.mul_assoc (oddLaxK N c⁻¹ Gbar _), hKmat]
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [oddLaxM_def, hMmat]; simp only [Matrix.mul_assoc]

/-- **Main Theorem 4** (`\label{theorem:lax_n=odd}`, `main.tex:414-447`): for all $N \ge 1$,
every field `K`, and every one-step solution `IsQP2NA4Step N p t c a G Gbar` with non-vanishing
parameters, variables, and step denominators, the Lax matrices satisfy
$B(px, t)\, A(x, t) = A(x, pt; c^{-1}, \overline{G})\, B(x, t)$ for all `x : K`. -/
theorem theorem_lax_n_odd {K : Type*} [Field K] (N : ℕ) (hN : 1 ≤ N)
    (p t c : K) (a G Gbar : Fin (2 * N) → K)
    (hp : p ≠ 0) (hc : c ≠ 0) (ha : ∀ k, a k ≠ 0) (hG : ∀ i, G i ≠ 0) (hGbar : ∀ i, Gbar i ≠ 0)
    (hden1 : ∀ i : Fin (2 * N), a i ^ (2 * N + 1) - cSignPow c (i.1 + 1) * G i ≠ 0)
    (hden2 : ∀ (i : Fin (2 * N)) (hi : i.1 + 1 < 2 * N),
      1 - a ⟨i.1 + 1, hi⟩ ^ (2 * N + 1) * cSignPow c (i.1 + 1) * Gbar ⟨i.1 + 1, hi⟩ ≠ 0)
    (hstep : IsQP2NA4Step N p t c a G Gbar) (x : K) :
    oddLaxB N p t c a G Gbar (p * x) * oddLaxA N p t c a G x =
      oddLaxA N p (p * t) c⁻¹ a Gbar x * oddLaxB N p t c a G Gbar x := by
  let P_o := ∏ k : Fin N, G ⟨2 * k.1, by omega⟩
  let P_e := ∏ k : Fin N, G ⟨2 * k.1 + 1, by omega⟩
  let P_ob := ∏ k : Fin N, Gbar ⟨2 * k.1, by omega⟩
  let P_eb := ∏ k : Fin N, Gbar ⟨2 * k.1 + 1, by omega⟩
  let invD0 := ∏ k : Fin (2 * N), a k ^ ((k.1 + 1 : ℤ) - (2 * N + 1 : ℤ))
  let δ := (c ^ 4)⁻¹ * P_eb + (t / c ^ 3) * invD0
  have hPo : P_o ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hG _
  have hd0_inv : (oddLaxWeight N a ⟨0, by omega⟩)⁻¹ = invD0 := by
    rw [oddLaxWeight_zero N ha, inv_inv]
  obtain ⟨htelA, htelG, htelB⟩ := oddBackTriple_even_telescope N t c a G Gbar hc hG
  have hinv0 := (oddBackTriple_invariants N hN p t c a G Gbar hc ha hG hden1 hden2 hstep
    (2 * N) le_rfl).1
  set tr0 := oddBackTriple N t c a G Gbar (2 * N) le_rfl
  set trN := oddBackTriple N t c a G Gbar 0 (Nat.zero_le _)
  have htrN_1 : trN.1 = t / c ^ 2 := rfl; have htrN_22 : trN.2.2 = P_o / c ^ 3 := rfl
  have htr0_1 : tr0.1 = t / c ^ 2 := htelA.trans htrN_1
  have htr0_22 : tr0.2.2 = P_eb / c ^ 3 := by
    apply mul_left_cancel₀ hPo; rw [htelG, htrN_22]; ring
  have htr0_21 : tr0.2.1 = c * δ := by
    rw [show (⟨2 * N - 2 * N, by omega⟩ : Fin (2 * N + 1)) = ⟨0, by omega⟩ from
      Fin.ext (by dsimp; omega)] at hinv0
    have hbe0 : tr0.2.1 = tr0.2.2 + tr0.1 / oddLaxWeight N a ⟨0, by omega⟩ := by
      linear_combination hinv0
    rw [hbe0, htr0_22, htr0_1, div_eq_mul_inv (t / c ^ 2), hd0_inv]; dsimp only [δ]; field_simp [hc]
  have hPob_beN : P_ob * trN.2.1 = δ * c * P_e := by
    have hB : P_e * tr0.2.1 = P_ob * trN.2.1 := htelB; rw [← hB, htr0_21]; ring
  have hEnd0 : oddLaxRight N p (p * t) c⁻¹ Gbar x * diagMat2 c⁻¹ δ =
      oddInterMat tr0.1 tr0.2.1 tr0.2.2 x := by
    apply mat2_ext' <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, htr0_1, htr0_21, htr0_22, P_eb] <;>
      field_simp [hp, hc]
  have hEnd2N : diagMat2 (c⁻¹)⁻¹ P_ob * oddInterMat trN.1 trN.2.2 trN.2.1 x =
      diagMat2 c⁻¹ δ * oddLaxRight N p t c G (p * x) * diagMat2 c⁻¹ P_o := by
    apply mat2_ext' <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, diagMat2_00, diagMat2_01, diagMat2_10,
        diagMat2_11, oddInterMat_00, oddInterMat_01, oddInterMat_10, oddInterMat_11,
        oddLaxRight_00, oddLaxRight_01, oddLaxRight_10, oddLaxRight_11, htrN_1, htrN_22,
        zero_mul, mul_zero, add_zero, zero_add, inv_inv]
    · field_simp [hp, hc]
    · field_simp [hc]
    · rw [hPob_beN]; dsimp only [P_e]; field_simp [hc]
  have hChain := oddLaxChainPrefix_intertwine N hN p t c a G Gbar hc ha hG hGbar hden1 hden2
    hstep x (2 * N) le_rfl
  dsimp only at hChain
  rw [oddBackTriple_congr N t c a G Gbar (Nat.sub_self _) (by omega) (Nat.zero_le _)] at hChain
  rw [oddLaxA_def, oddLaxA_def, oddLaxB_def, oddLaxB_def, oddLaxChain_def, oddLaxChain_def]
  change diagMat2 c⁻¹ δ * oddLaxRight N p t c G (p * x) *
      (diagMat2 c⁻¹ P_o * oddLaxChainPrefix N a c G x (2 * N) le_rfl * oddLaxRight N p t c G x) =
    diagMat2 (c⁻¹)⁻¹ P_ob * oddLaxChainPrefix N a c⁻¹ Gbar x (2 * N) le_rfl *
      oddLaxRight N p (p * t) c⁻¹ Gbar x * (diagMat2 c⁻¹ δ * oddLaxRight N p t c G x)
  calc _ = (diagMat2 c⁻¹ δ * oddLaxRight N p t c G (p * x) * diagMat2 c⁻¹ P_o) *
          oddLaxChainPrefix N a c G x (2 * N) le_rfl * oddLaxRight N p t c G x := by
          simp only [Matrix.mul_assoc]
    _ = diagMat2 (c⁻¹)⁻¹ P_ob *
          (oddInterMat trN.1 trN.2.2 trN.2.1 x * oddLaxChainPrefix N a c G x (2 * N) le_rfl) *
          oddLaxRight N p t c G x := by rw [← hEnd2N]; simp only [Matrix.mul_assoc]
    _ = diagMat2 (c⁻¹)⁻¹ P_ob * (oddLaxChainPrefix N a c⁻¹ Gbar x (2 * N) le_rfl *
          oddInterMat tr0.1 tr0.2.1 tr0.2.2 x) * oddLaxRight N p t c G x := by rw [← hChain]
    _ = _ := by rw [← hEnd0]; simp only [Matrix.mul_assoc]

/-- Global-solution form of Theorem 4 on `IsQP2NA4Solution`. -/
theorem theorem_lax_n_odd_solution {K : Type*} [Field K] (N : ℕ) (hN : 1 ≤ N)
    (p : K) (a : Fin (2 * N) → K) (G : Fin (2 * N) → K → K → K)
    (hp : p ≠ 0) (ha : ∀ k, a k ≠ 0) (hsol : IsQP2NA4Solution N p a G)
    (t c : K) (hc : c ≠ 0) (hG : ∀ i, G i t c ≠ 0) (hGbar : ∀ i, G i (p * t) c⁻¹ ≠ 0)
    (hden1 : ∀ i : Fin (2 * N), a i ^ (2 * N + 1) - cSignPow c (i.1 + 1) * G i t c ≠ 0)
    (hden2 : ∀ (i : Fin (2 * N)) (hi : i.1 + 1 < 2 * N),
      1 - a ⟨i.1 + 1, hi⟩ ^ (2 * N + 1) * cSignPow c (i.1 + 1) *
        G ⟨i.1 + 1, hi⟩ (p * t) c⁻¹ ≠ 0) (x : K) :
    oddLaxB N p t c a (fun i ↦ G i t c) (fun i ↦ G i (p * t) c⁻¹) (p * x) *
        oddLaxA N p t c a (fun i ↦ G i t c) x =
      oddLaxA N p (p * t) c⁻¹ a (fun i ↦ G i (p * t) c⁻¹) x *
        oddLaxB N p t c a (fun i ↦ G i t c) (fun i ↦ G i (p * t) c⁻¹) x :=
  theorem_lax_n_odd N hN p t c a (fun i ↦ G i t c) (fun i ↦ G i (p * t) c⁻¹)
    hp hc ha hG hGbar hden1 hden2 (hsol t c) x

/-- Exact $N = 1$ converse equivalence of Theorem 4: whenever `K`
contains two non-zero elements with distinct squares (`x₁ ^ 2 ≠ x₂ ^ 2`), Lax compatibility holds
for all `x : K` iff `IsQP2NA4Step 1 p t c ![a₁, a₂] ![G₁, G₂] ![Gb₁, Gb₂]`. -/
theorem theorem_lax_n_odd_N1_iff {K : Type*} [Field K] (p t c a₁ a₂ G₁ G₂ Gb₁ Gb₂ : K)
    (hp : p ≠ 0) (hc : c ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hG₁ : G₁ ≠ 0) (hG₂ : G₂ ≠ 0) (hGb₁ : Gb₁ ≠ 0) (hGb₂ : Gb₂ ≠ 0)
    (hd₁ : a₁ ^ 3 - (c ^ 2)⁻¹ * G₁ ≠ 0) (hd₂ : 1 - a₂ ^ 3 * (c ^ 2)⁻¹ * Gb₂ ≠ 0)
    (hd₃ : a₂ ^ 3 - c ^ 2 * G₂ ≠ 0)
    (hx : ∃ x₁ x₂ : K, x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₁ ^ 2 ≠ x₂ ^ 2) :
    (∀ x : K,
      oddLaxB 1 p t c ![a₁, a₂] ![G₁, G₂] ![Gb₁, Gb₂] (p * x) *
          oddLaxA 1 p t c ![a₁, a₂] ![G₁, G₂] x =
        oddLaxA 1 p (p * t) c⁻¹ ![a₁, a₂] ![Gb₁, Gb₂] x *
          oddLaxB 1 p t c ![a₁, a₂] ![G₁, G₂] ![Gb₁, Gb₂] x) ↔
    IsQP2NA4Step 1 p t c ![a₁, a₂] ![G₁, G₂] ![Gb₁, Gb₂] := by
  constructor
  · intro hcompat; obtain ⟨x₁, x₂, hx₁, hx₂, hx12⟩ := hx
    have hcoeff (u v : K) (huv : ∀ x : K, u * x ^ 3 + v * x = 0) : u = 0 ∧ v = 0 := by
      have h1 : u * x₁ ^ 2 + v = 0 := (mul_eq_zero.mp (show x₁ * (u * x₁ ^ 2 + v) = 0 by
        linear_combination huv x₁)).resolve_left hx₁
      have h2 : u * x₂ ^ 2 + v = 0 := (mul_eq_zero.mp (show x₂ * (u * x₂ ^ 2 + v) = 0 by
        linear_combination huv x₂)).resolve_left hx₂
      have hu : u = 0 := (mul_eq_zero.mp (show u * (x₁ ^ 2 - x₂ ^ 2) = 0 by
        linear_combination h1 - h2)).resolve_right (sub_ne_zero.mpr hx12)
      exact ⟨hu, by linear_combination h1 - x₁ ^ 2 * hu⟩
    have hA0 : (![a₁, a₂] : Fin 2 → K) ⟨0, by omega⟩ = a₁ := rfl
    have hA1 : (![a₁, a₂] : Fin 2 → K) ⟨1, by omega⟩ = a₂ := rfl
    have hG0 : (![G₁, G₂] : Fin 2 → K) ⟨0, by omega⟩ = G₁ := rfl
    have hG1 : (![G₁, G₂] : Fin 2 → K) ⟨1, by omega⟩ = G₂ := rfl
    have hGb0 : (![Gb₁, Gb₂] : Fin 2 → K) ⟨0, by omega⟩ = Gb₁ := rfl
    have hGb1 : (![Gb₁, Gb₂] : Fin 2 → K) ⟨1, by omega⟩ = Gb₂ := rfl
    have hW0 : oddLaxWeight 1 ![a₁, a₂] ⟨0, by omega⟩ = a₁ ^ 2 * a₂ := by
      rw [oddLaxWeight_def]; simp only [Nat.reduceMul, Nat.sub_zero, Fin.prod_univ_two,
        Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, hA0, hA1, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; field_simp [ha₁, ha₂]
    have hW1 : oddLaxWeight 1 ![a₁, a₂] ⟨1, by omega⟩ = a₂ / a₁ := by
      rw [oddLaxWeight_def]; simp only [Nat.reduceMul, Nat.reduceSub, Fin.prod_univ_one,
        Fin.prod_univ_two, Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, hA1,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; field_simp [ha₁, ha₂]
    have hW2 : oddLaxWeight 1 ![a₁, a₂] ⟨2, by omega⟩ = (a₁ * a₂ ^ 2)⁻¹ := by
      rw [oddLaxWeight_last]; simp only [Nat.reduceMul, Fin.prod_univ_two, Fin.val_zero,
        Fin.val_one, zero_add, Nat.reduceAdd, pow_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    have hD0' : (∏ k : Fin (2 * 1),
        (![a₁, a₂] : Fin (2 * 1) → K) k ^ ((k.1 + 1 : ℤ) - (2 * (1 : ℕ) + 1 : ℤ))) =
        (a₁ ^ 2 * a₂)⁻¹ := by
      have hw := oddLaxWeight_zero 1 (a := ![a₁, a₂]) (fun k ↦ by fin_cases k <;> assumption)
      rw [hW0] at hw; have hi := congrArg Inv.inv hw; rw [inv_inv] at hi; exact hi.symm
    have hE (x : K) :
        let δ := (c ^ 4)⁻¹ * Gb₂ + (t / c ^ 3) * (a₁ ^ 2 * a₂)⁻¹
        diagMat2 c⁻¹ δ * oddLaxRight 1 p t c ![G₁, G₂] (p * x) *
            diagMat2 c⁻¹ G₁ * oddLaxChain 1 ![a₁, a₂] c ![G₁, G₂] x =
          diagMat2 (c⁻¹)⁻¹ Gb₁ * oddLaxChain 1 ![a₁, a₂] c⁻¹ ![Gb₁, Gb₂] x *
            oddLaxRight 1 p (p * t) c⁻¹ ![Gb₁, Gb₂] x * diagMat2 c⁻¹ δ := by
      dsimp only
      let R' : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r s ↦ match r, s with
        | 0, 0 => 0 | 0, 1 => (c ^ 2 * G₂)⁻¹ | 1, 0 => c | 1, 1 => -(p⁻¹ * t * x / G₂)
      have hRR' : oddLaxRight 1 p t c ![G₁, G₂] x * R' = 1 := by
        apply mat2_ext' <;> simp [R', Matrix.mul_apply, Fin.sum_univ_two] <;>
          field_simp [hp, hc, hG₂]; · ring
      have hmul := congrArg (· * R') (hcompat x)
      simp only [oddLaxA_def, oddLaxB_def] at hmul
      rw [show (∏ k : Fin 1, (![G₁, G₂] : Fin 2 → K) ⟨2 * k.1, by omega⟩) = G₁ by simp,
        show (∏ k : Fin 1, (![Gb₁, Gb₂] : Fin 2 → K) ⟨2 * k.1, by omega⟩) = Gb₁ by simp,
        show (∏ k : Fin 1, (![Gb₁, Gb₂] : Fin 2 → K) ⟨2 * k.1 + 1, by omega⟩) = Gb₂ by simp,
        hD0'] at hmul
      calc _ = _ * (oddLaxRight 1 p t c ![G₁, G₂] x * R') := by rw [hRR', Matrix.mul_one]
        _ = (diagMat2 c⁻¹ ((c ^ 4)⁻¹ * Gb₂ + t / c ^ 3 * (a₁ ^ 2 * a₂)⁻¹) *
              oddLaxRight 1 p t c ![G₁, G₂] (p * x) *
              (diagMat2 c⁻¹ G₁ * oddLaxChain 1 ![a₁, a₂] c ![G₁, G₂] x *
                oddLaxRight 1 p t c ![G₁, G₂] x)) * R' := by simp only [Matrix.mul_assoc]
        _ = (diagMat2 c⁻¹⁻¹ Gb₁ * oddLaxChain 1 ![a₁, a₂] c⁻¹ ![Gb₁, Gb₂] x *
              oddLaxRight 1 p (p * t) c⁻¹ ![Gb₁, Gb₂] x *
              (diagMat2 c⁻¹ ((c ^ 4)⁻¹ * Gb₂ + t / c ^ 3 * (a₁ ^ 2 * a₂)⁻¹) *
                oddLaxRight 1 p t c ![G₁, G₂] x)) * R' := hmul
        _ = (diagMat2 c⁻¹⁻¹ Gb₁ * oddLaxChain 1 ![a₁, a₂] c⁻¹ ![Gb₁, Gb₂] x *
              oddLaxRight 1 p (p * t) c⁻¹ ![Gb₁, Gb₂] x *
              diagMat2 c⁻¹ ((c ^ 4)⁻¹ * Gb₂ + t / c ^ 3 * (a₁ ^ 2 * a₂)⁻¹)) *
              (oddLaxRight 1 p t c ![G₁, G₂] x * R') := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hRR', Matrix.mul_one]
    have hPeG : (∏ k : Fin 1, (![G₁, G₂] : Fin 2 → K) ⟨2 * k.1 + 1, by omega⟩) = G₂ := by simp
    have hPeGb : (∏ k : Fin 1, (![Gb₁, Gb₂] : Fin 2 → K) ⟨2 * k.1 + 1, by omega⟩) = Gb₂ := by simp
    have h01_zero (x : K) :
        ((-(G₁ * G₂ * Gb₂ * a₂) + G₁ * a₂ - G₂ * a₁ * c ^ 3 * t + a₁ * a₂ ^ 3 * c * t) /
            (G₁ * G₂ * a₂ * c ^ 2)) * x ^ 3 +
        ((G₁ * G₂ * Gb₁ * Gb₂ * a₁ ^ 2 * a₂ ^ 4 * c ^ 2 - G₁ * Gb₁ * Gb₂ * a₁ ^ 2 * a₂ +
            G₂ * Gb₁ * a₁ ^ 3 * a₂ ^ 3 * c ^ 5 * t + G₂ * Gb₂ ^ 2 * a₁ ^ 2 * a₂ -
            G₂ * Gb₂ * a₁ ^ 2 * a₂ ^ 4 * c ^ 2 + G₂ * Gb₂ * c * t - G₂ * a₂ ^ 3 * c ^ 3 * t -
            Gb₁ * Gb₂ * a₁ ^ 3 * a₂ ^ 3 * c * t) /
          (G₂ * Gb₁ * Gb₂ * a₁ ^ 3 * a₂ ^ 3 * c ^ 4)) * x = 0 := by
      rw [← sub_eq_zero.mpr (congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 1) (hE x))]
      simp only [oddLaxChain_def, oddLaxChainPrefix_succ, oddLaxChainPrefix_zero, oddLaxM_00,
        oddLaxM_01, oddLaxM_10, oddLaxM_11, oddLaxK_00, oddLaxK_01, oddLaxK_10, oddLaxK_11,
        diagMat2_00, diagMat2_01, diagMat2_10, diagMat2_11, oddLaxRight_00, oddLaxRight_01,
        oddLaxRight_10, oddLaxRight_11, Matrix.mul_apply, Fin.sum_univ_two, cSignPow_inv,
        hW0, hW1, hW2, hG0, hG1, hGb0, hGb1, hPeG, hPeGb]
      rw [show (⟨0, by omega⟩ : Fin 2).1 + 1 = 1 from rfl,
        show (⟨1, by omega⟩ : Fin 2).1 + 1 = 2 from rfl, cSignPow_one, cSignPow_two]
      field_simp [hp, hc, ha₁, ha₂, hG₁, hG₂, hGb₁, hGb₂]; ring
    have h10_zero (x : K) :
        (-((-(G₂ * Gb₂ ^ 2 * a₁ ^ 2 * a₂) - G₂ * Gb₂ * c * t +
            Gb₁ * Gb₂ * a₁ ^ 3 * a₂ ^ 3 * c * t - Gb₁ * a₁ ^ 3 * c ^ 3 * t +
            Gb₂ * a₁ ^ 2 * a₂ + c * t) / (Gb₂ * a₁ ^ 2 * a₂ * c ^ 3))) * x ^ 3 +
        ((-(G₁ * Gb₁ * Gb₂ * a₁ ^ 2 * a₂ ^ 4) + G₁ * Gb₁ * a₁ ^ 2 * a₂ * c ^ 2 -
            G₂ * Gb₂ * a₁ ^ 2 * a₂ * c ^ 2 - G₂ * c ^ 3 * t + Gb₂ * a₁ ^ 2 * a₂ ^ 4 +
            a₂ ^ 3 * c * t) / (G₁ * a₁ ^ 3 * a₂ ^ 3 * c ^ 3)) * x = 0 := by
      rw [← sub_eq_zero.mpr (congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 0) (hE x))]
      simp only [oddLaxChain_def, oddLaxChainPrefix_succ, oddLaxChainPrefix_zero, oddLaxM_00,
        oddLaxM_01, oddLaxM_10, oddLaxM_11, oddLaxK_00, oddLaxK_01, oddLaxK_10, oddLaxK_11,
        diagMat2_00, diagMat2_01, diagMat2_10, diagMat2_11, oddLaxRight_00, oddLaxRight_01,
        oddLaxRight_10, oddLaxRight_11, Matrix.mul_apply, Fin.sum_univ_two, cSignPow_inv,
        hW0, hW1, hW2, hG0, hG1, hGb0, hGb1, hPeG, hPeGb]
      rw [show (⟨0, by omega⟩ : Fin 2).1 + 1 = 1 from rfl,
        show (⟨1, by omega⟩ : Fin 2).1 + 1 = 2 from rfl, cSignPow_one, cSignPow_two]
      field_simp [hp, hc, ha₁, ha₂, hG₁, hG₂, hGb₁, hGb₂]; ring
    have heq2 : -(G₁ * G₂ * Gb₂ * a₂) + G₁ * a₂ - G₂ * a₁ * c ^ 3 * t + a₁ * a₂ ^ 3 * c * t = 0 :=
      (div_eq_zero_iff.mp (hcoeff _ _ h01_zero).1).resolve_right
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hG₁ hG₂) ha₂) (pow_ne_zero 2 hc))
    have heq10 : -(G₁ * Gb₁ * Gb₂ * a₁ ^ 2 * a₂ ^ 4) + G₁ * Gb₁ * a₁ ^ 2 * a₂ * c ^ 2 -
        G₂ * Gb₂ * a₁ ^ 2 * a₂ * c ^ 2 - G₂ * c ^ 3 * t + Gb₂ * a₁ ^ 2 * a₂ ^ 4 +
        a₂ ^ 3 * c * t = 0 :=
      (div_eq_zero_iff.mp (hcoeff _ _ h10_zero).2).resolve_right
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hG₁ (pow_ne_zero 3 ha₁)) (pow_ne_zero 3 ha₂))
          (pow_ne_zero 3 hc))
    have heq1 : a₁ ^ 3 * (Gb₁ * G₁ - 1) * (c ^ 2 - a₂ ^ 3 * Gb₂) =
        (Gb₂ * G₂ - 1) * (a₁ ^ 3 * c ^ 2 - G₁) := by
      apply mul_left_cancel₀ ha₂; linear_combination -heq2 + a₁ * heq10
    rw [isQP2NA4Step_iff]; intro i; fin_cases i
    · simp only [Nat.reduceMul, Nat.reduceAdd, zero_add, Nat.one_lt_ofNat, ↓reduceDIte,
        cSignPow_one, hA0, hA1, hG0, hG1, hGb0, hGb1]
      rw [div_eq_div_iff hd₁ hd₂]
      apply mul_left_cancel₀ (pow_ne_zero 2 hc); field_simp [hc]; linear_combination heq1
    · simp only [Nat.reduceMul, Nat.reduceAdd, Fin.val_one, lt_self_iff_false, ↓reduceDIte,
        cSignPow_two, Fin.prod_univ_two, Fin.prod_univ_one, Fin.val_zero, zero_add, pow_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, hA1, hG0, hG1, hGb1]
      rw [div_eq_div_iff hd₃ hG₁]; linear_combination -a₂ ^ 2 * heq2
  · intro hstep x
    refine theorem_lax_n_odd 1 le_rfl p t c ![a₁, a₂] ![G₁, G₂] ![Gb₁, Gb₂]
      hp hc (fun k ↦ by fin_cases k <;> assumption)
      (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
      (fun i ↦ by fin_cases i <;> simpa [cSignPow_one, cSignPow_two] using ‹_›)
      (fun i hi ↦ ?_) hstep x
    fin_cases i
    · simpa [cSignPow_one] using hd₂
    · simp at hi

/-- Birational realization of Theorem 4 on `RatFun K (OddVar N)`
connecting directly to `oddBiratRep K N hN (tHat0Gen (2 * N + 1))` from `OddReduction.lean`. -/
theorem theorem_lax_n_odd_birational (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (x : RatFun K (OddVar N)) :
    let T0 := oddBiratRep K N hN (tHat0Gen (2 * N + 1))
    let p := (oddQ K N ^ (2 * N + 1))⁻¹
    let a : Fin (2 * N) → RatFun K (OddVar N) := fun k ↦ oddA K N ⟨k.1 + 1, by omega⟩
    let G := oddF K N
    let Gbar : Fin (2 * N) → RatFun K (OddVar N) := fun k ↦ T0 (oddF K N k)
    oddLaxB N p (oddB K N) (oddC K N) a G Gbar (p * x) *
        oddLaxA N p (oddB K N) (oddC K N) a G x =
      oddLaxA N p (p * oddB K N) (oddC K N)⁻¹ a Gbar x *
        oddLaxB N p (oddB K N) (oddC K N) a G Gbar x := by
  dsimp only; let T0 := oddBiratRep K N hN (tHat0Gen (2 * N + 1))
  have hT0_inj : Function.Injective T0 := T0.injective
  have hden1 (i : Fin (2 * N)) :
      oddA K N ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1) -
        cSignPow (oddC K N) (i.1 + 1) * oddF K N i ≠ 0 := by
    have hc1 := cSignPow_ne_zero (oddC_ne_zero K N) (i.1 + 1)
    have h1 := pow_mul_cSignPow_sub_oddF_ne_zero K N (i.1 + 2) ⟨i.1 + 1, by omega⟩ i
    have h12 : cSignPow (oddC K N) (i.1 + 2) = (cSignPow (oddC K N) (i.1 + 1))⁻¹ :=
      cSignPow_succ _ (i.1 + 1)
    rw [show oddA K N ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1) -
          cSignPow (oddC K N) (i.1 + 1) * oddF K N i =
        cSignPow (oddC K N) (i.1 + 1) *
          (oddA K N ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1) * cSignPow (oddC K N) (i.1 + 2) -
            oddF K N i) by rw [h12]; field_simp [hc1]]
    exact mul_ne_zero hc1 h1
  have hden2 (i : Fin (2 * N)) (hi : i.1 + 1 < 2 * N) :
      1 - oddA K N ⟨i.1 + 2, by omega⟩ ^ (2 * N + 1) * cSignPow (oddC K N) (i.1 + 1) *
        T0 (oddF K N ⟨i.1 + 1, hi⟩) ≠ 0 := by
    have hmap : T0 (cSignPow (oddC K N) (i.1 + 1) -
        oddA K N ⟨i.1 + 2, by omega⟩ ^ (2 * N + 1) * oddF K N ⟨i.1 + 1, hi⟩) ≠ 0 :=
      (map_ne_zero_iff T0 hT0_inj).mpr
        (cSignPow_sub_pow_mul_oddF_ne_zero K N (i.1 + 1) ⟨i.1 + 2, by omega⟩ ⟨i.1 + 1, hi⟩)
    have hT0c : T0 (cSignPow (oddC K N) (i.1 + 1)) = (cSignPow (oddC K N) (i.1 + 1))⁻¹ := by
      rw [cSignPow_def]; split_ifs <;> simp [T0, oddBiratRep_tHat0_oddC]
    have hT0a : T0 (oddA K N ⟨i.1 + 2, by omega⟩) = oddA K N ⟨i.1 + 2, by omega⟩ :=
      oddBiratRep_tHat0_oddA K N hN ⟨i.1 + 2, by omega⟩
    simp only [map_sub, map_mul, map_pow, hT0c, hT0a] at hmap
    have hc1 := cSignPow_ne_zero (oddC_ne_zero K N) (i.1 + 1)
    intro h0; apply hmap
    have hm : (cSignPow (oddC K N) (i.1 + 1))⁻¹ *
        (1 - oddA K N ⟨i.1 + 2, by omega⟩ ^ (2 * N + 1) * cSignPow (oddC K N) (i.1 + 1) *
          T0 (oddF K N ⟨i.1 + 1, hi⟩)) = 0 := by rw [h0, mul_zero]
    rw [mul_sub, mul_one, show (cSignPow (oddC K N) (i.1 + 1))⁻¹ *
        (oddA K N ⟨i.1 + 2, by omega⟩ ^ (2 * N + 1) * cSignPow (oddC K N) (i.1 + 1) *
          T0 (oddF K N ⟨i.1 + 1, hi⟩)) =
        oddA K N ⟨i.1 + 2, by omega⟩ ^ (2 * N + 1) * T0 (oddF K N ⟨i.1 + 1, hi⟩) by
          field_simp [hc1]] at hm
    exact hm
  exact theorem_lax_n_odd N hN (oddQ K N ^ (2 * N + 1))⁻¹ (oddB K N) (oddC K N)
    (fun k ↦ oddA K N ⟨k.1 + 1, by omega⟩) (oddF K N) (fun k ↦ T0 (oddF K N k))
    (inv_ne_zero (pow_ne_zero _ (oddQ_ne_zero K N))) (oddC_ne_zero K N)
    (fun k ↦ oddA_ne_zero K N _) (fun i ↦ oddF_ne_zero K N i)
    (fun i ↦ (map_ne_zero_iff T0 hT0_inj).mpr (oddF_ne_zero K N i))
    hden1 hden2 (theorem_symmetry_n_odd K N hN).2.2.2.2 x

end DirectLaxCompatibility

section PeriodicReductionDerivation

/-- Base lattice vertex $(0, \dots, 0, -1) \in \mathbb{Z}^{2N+2}$ (`main.tex:1941`). -/
def oddBasePt (N : ℕ) : LatticeCoord (2 * N + 1) := (fun _ ↦ 0, -1)
@[simp] theorem oddBasePt_fst (N : ℕ) (j : Fin (2 * N + 1)) : (oddBasePt N).1 j = 0 := by rfl
@[simp] theorem oddBasePt_snd (N : ℕ) : (oddBasePt N).2 = -1 := by rfl
@[simp] theorem coordSum_oddBasePt (N : ℕ) : coordSum (oddBasePt N) = -1 := by
  simp [coordSum_def, spatialSum_def]

/-- Gauged column vector $\Psi = \mathrm{diag}(\omega_{2N+1}^{-1}, \omega_0)\,
\phi(0, \dots, 0, -1)$ (`main.tex:1937-1941`). -/
def oddPsi {K : Type*} [Field K] {N : ℕ} (S : ABSState K (2 * N + 1))
    (φ : LatticeCoord (2 * N + 1) → Fin 2 → K) : Fin 2 → K :=
  diagMat2 (absOmega S ⟨2 * N + 1, by omega⟩)⁻¹ (absOmega S ⟨0, by omega⟩) *ᵥ φ (oddBasePt N)
theorem oddPsi_def {K : Type*} [Field K] {N : ℕ} (S : ABSState K (2 * N + 1))
    (φ : LatticeCoord (2 * N + 1) → Fin 2 → K) :
    oddPsi S φ = diagMat2 (absOmega S ⟨2 * N + 1, by omega⟩)⁻¹ (absOmega S ⟨0, by omega⟩) *ᵥ
      φ (oddBasePt N) := by rfl

/-- Spectral variable $x = (\prod_{k=1}^{2N+1} r_k)^{-1} \mu$ (`main.tex:1942`). -/
def oddSpectralX {K : Type*} [Field K] {N : ℕ} (r : Fin (2 * N + 1) → K) (μ : K) : K :=
  (∏ k : Fin (2 * N + 1), r k)⁻¹ * μ
theorem oddSpectralX_def {K : Type*} [Field K] {N : ℕ} (r : Fin (2 * N + 1) → K) (μ : K) :
    oddSpectralX r μ = (∏ k : Fin (2 * N + 1), r k)⁻¹ * μ := by rfl

/-- Periodic-reduction variables $f_j = \omega_{j-1} / \omega_{j+1}$ (`main.tex:1489`). -/
def oddStateF {K : Type*} [Field K] {N : ℕ} (S : ABSState K (2 * N + 1)) (j : Fin (2 * N)) : K :=
  absOmega S ⟨j.1, by omega⟩ / absOmega S ⟨j.1 + 2, by omega⟩
theorem oddStateF_def {K : Type*} [Field K] {N : ℕ} (S : ABSState K (2 * N + 1))
    (j : Fin (2 * N)) :
    oddStateF S j = absOmega S ⟨j.1, by omega⟩ / absOmega S ⟨j.1 + 2, by omega⟩ := by rfl

/-- Partial staircase shift $T_m \cdots T_1 T_0$ on `ABSState K (2 * N + 1)` (`m ≤ 2 * N + 1`). -/
def oddShiftPrefixState {K : Type*} [Field K] {N : ℕ} :
    (m : ℕ) → m ≤ 2 * N + 1 → ABSState K (2 * N + 1) → ABSState K (2 * N + 1)
  | 0, _, S => stateShiftT (0 : Fin (2 * N + 2)) S
  | m + 1, hm, S =>
      stateShiftT (⟨m, by omega⟩ : Fin (2 * N + 1)).succ (oddShiftPrefixState m (by omega) S)

/-- Partial staircase shift $T_m \cdots T_1 T_0$ on `φ : LatticeCoord (2 * N + 1) → Fin 2 → K`. -/
def oddShiftPrefixPhi {K : Type*} {N : ℕ} :
    (m : ℕ) → m ≤ 2 * N + 1 →
      (LatticeCoord (2 * N + 1) → Fin 2 → K) → LatticeCoord (2 * N + 1) → Fin 2 → K
  | 0, _, φ => laxShiftT (0 : Fin (2 * N + 2)) φ
  | m + 1, hm, φ =>
      laxShiftT (⟨m, by omega⟩ : Fin (2 * N + 1)).succ (oddShiftPrefixPhi m (by omega) φ)

/-- Spectral shift $T_x = T_{2N+1} \cdots T_1 T_0$ on `ABSState K (2 * N + 1)` (`main.tex:1943`). -/
def oddShiftTxState {K : Type*} [Field K] {N : ℕ} (S : ABSState K (2 * N + 1)) :
    ABSState K (2 * N + 1) := oddShiftPrefixState (2 * N + 1) le_rfl S

/-- Spectral shift $T_x$ on the Lax vector `φ`. -/
def oddShiftTxPhi {K : Type*} {N : ℕ} (φ : LatticeCoord (2 * N + 1) → Fin 2 → K) :
    LatticeCoord (2 * N + 1) → Fin 2 → K := oddShiftPrefixPhi (2 * N + 1) le_rfl φ

/-- Single-step $T_0(\Psi)$ matrix formula (`main.tex:1960-1965`). -/
theorem oddPsi_shiftZero_eq {K : Type*} [Field K] {N : ℕ}
    {S : ABSState K (2 * N + 1)} {μ : K} {φ : LatticeCoord (2 * N + 1) → Fin 2 → K}
    (hP : IsPeriodicABS S) (hLax : IsABSLaxSolution S μ φ)
    (hlam : S.lam0 ≠ 0) (hU : ∀ x, S.U x ≠ 0) :
    oddPsi (stateShiftT (0 : Fin (2 * N + 2)) S) (laxShiftT (0 : Fin (2 * N + 2)) φ) =
      Matrix.of (fun r s ↦
        match r, s with
        | 0, 0 => -(μ * S.kappa (-1)) | 0, 1 => -((S.lam0 ^ 2)⁻¹)
        | 1, 0 => S.lam0 ^ 2 * absOmega (stateShiftT 0 S) ⟨0, by omega⟩ /
            absOmega S ⟨2 * N + 1, by omega⟩ | 1, 1 => 0) *ᵥ oddPsi S φ := by
  rw [isPeriodicABS_iff] at hP; rw [isABSLaxSolution_iff] at hLax
  have hsh0 : shiftZero (oddBasePt N) = staircaseCoord 0 :=
    Prod.ext (funext fun _ ↦ by simp) (by simp)
  have hshAll_base : shiftAll (oddBasePt N) = staircaseCoord ⟨2 * N + 1, by omega⟩ :=
    Prod.ext (funext fun j ↦ by simp [j.isLt]) (by simp)
  have hshAll_last : shiftZero (staircaseCoord (n := 2 * N + 1) ⟨2 * N + 1, by omega⟩) =
      shiftAll (staircaseCoord 0) := Prod.ext (funext fun j ↦ by simp [j.isLt]) (by simp)
  have hUbase : S.U (oddBasePt N) = absOmega S ⟨2 * N + 1, by omega⟩ := by
    rw [absOmega_def, ← hP (oddBasePt N), hshAll_base]
  have hU0 : S.U (staircaseCoord 0) = absOmega S ⟨0, by omega⟩ := by rw [absOmega_def]; rfl
  have hT0last : absOmega (stateShiftT (0 : Fin (2 * N + 2)) S) ⟨2 * N + 1, by omega⟩ =
      absOmega S ⟨0, by omega⟩ := by
    rw [absOmega_def, stateShiftT_zero_U, hshAll_last, hP, absOmega_def]; rfl
  have hw0 : absOmega S 0 ≠ 0 := by rw [absOmega_def]; exact hU _
  have hwn : absOmega S ⟨2 * N + 1, by omega⟩ ≠ 0 := by rw [absOmega_def]; exact hU _
  have hlam1 : S.lam (-1) = S.lam0⁻¹ := by rw [ABSState.lam_def, altLambda_neg, altLambda_one]
  rw [oddPsi_def, oddPsi_def, laxShiftT_zero, hLax.2 (oddBasePt N),
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1; apply mat2_ext' <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hT0last, hsh0, hUbase, hU0, hlam1] <;>
    field_simp [hlam, hw0, hwn]

/-- Single-step $T_i(\Psi)$ matrix formula (`i : Fin (2 * N + 1)`, `main.tex:1952-1959`). -/
theorem oddPsi_shiftSpatial_eq {K : Type*} [Field K] {N : ℕ}
    {S : ABSState K (2 * N + 1)} {μ : K} {φ : LatticeCoord (2 * N + 1) → Fin 2 → K}
    (hP : IsPeriodicABS S) (hLax : IsABSLaxSolution S μ φ)
    (hlam : S.lam0 ≠ 0) (hα : ∀ i, S.alpha i 0 ≠ 0) (hU : ∀ x, S.U x ≠ 0)
    (i : Fin (2 * N + 1)) :
    let Si := stateShiftT i.succ S
    oddPsi Si (laxShiftT i.succ φ) =
      Matrix.of (fun r s ↦
        match r, s with
        | 0, 0 => μ / S.alpha i 0
        | 0, 1 => -(S.lam0 * absOmega Si ⟨2 * N + 1, by omega⟩ / absOmega S ⟨0, by omega⟩)
        | 1, 0 => absOmega Si ⟨0, by omega⟩ / (S.lam0 * absOmega S ⟨2 * N + 1, by omega⟩)
        | 1, 1 => -(μ * absOmega Si ⟨0, by omega⟩ * absOmega Si ⟨2 * N + 1, by omega⟩ /
            (S.alpha i 0 * absOmega S ⟨0, by omega⟩ * absOmega S ⟨2 * N + 1, by omega⟩))) *ᵥ
        oddPsi S φ := by
  dsimp only; rw [isPeriodicABS_iff] at hP; rw [isABSLaxSolution_iff] at hLax
  have hshAll_base : shiftAll (oddBasePt N) = staircaseCoord ⟨2 * N + 1, by omega⟩ :=
    Prod.ext (funext fun j ↦ by simp [j.isLt]) (by simp)
  have hshAll_sp : shiftAll (shiftSpatial i (oddBasePt N)) =
      shiftSpatial i (staircaseCoord ⟨2 * N + 1, by omega⟩) :=
    Prod.ext (funext fun j ↦ by
      simp only [shiftAll_fst, shiftSpatial_fst, oddBasePt_fst, staircaseCoord_fst, j.isLt,
        ↓reduceIte]; split_ifs <;> ring) (by simp)
  have hUbase : S.U (oddBasePt N) = absOmega S ⟨2 * N + 1, by omega⟩ := by
    rw [absOmega_def, ← hP (oddBasePt N), hshAll_base]
  have hUsp : S.U (shiftSpatial i (oddBasePt N)) =
      absOmega (stateShiftT i.succ S) ⟨2 * N + 1, by omega⟩ := by
    rw [absOmega_def, stateShiftT_succ_U, ← hP (shiftSpatial i (oddBasePt N)), hshAll_sp]
  have hlam1 : S.lam (-1) = S.lam0⁻¹ := by rw [ABSState.lam_def, altLambda_neg, altLambda_one]
  have hw0 : absOmega S 0 ≠ 0 := by rw [absOmega_def]; exact hU _
  have hwn : absOmega S ⟨2 * N + 1, by omega⟩ ≠ 0 := by rw [absOmega_def]; exact hU _
  have hTin : absOmega (stateShiftT i.succ S) ⟨2 * N + 1, by omega⟩ ≠ 0 := by
    rw [absOmega_def, stateShiftT_succ_U]; exact hU _
  have hαi := hα i
  rw [oddPsi_def, oddPsi_def, laxShiftT_succ, hLax.1 i (oddBasePt N),
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1; apply mat2_ext' <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hUbase, hUsp, hlam1] <;>
    field_simp [hlam, hαi, hw0, hwn, hTin]

private lemma oddShiftPrefixState_props {K : Type*} [Field K] {N : ℕ}
    (S : ABSState K (2 * N + 1)) (hP : IsPeriodicABS S) :
    ∀ (m : ℕ) (hm : m ≤ 2 * N + 1),
      let Sm := oddShiftPrefixState m hm S
      IsPeriodicABS Sm ∧ Sm.lam0 = altLambda S.lam0 (m + 1) ∧
      (∀ j : Fin (2 * N + 1), ∀ l : ℤ,
        Sm.alpha j l = if j.1 < m then S.alpha j (l + 1) else S.alpha j l) ∧
      (∀ l : ℤ, Sm.kappa l = S.kappa (l + 1)) ∧
      (∀ x : LatticeCoord (2 * N + 1),
        Sm.U x = S.U (fun j ↦ if j.1 < m then x.1 j + 1 else x.1 j, x.2 + 1)) ∧
      absOmega Sm ⟨0, by omega⟩ = absOmega (stateShiftT 0 S) ⟨m, by omega⟩ ∧
      absOmega Sm ⟨2 * N + 1, by omega⟩ = absOmega S ⟨m, by omega⟩ := by
  rw [isPeriodicABS_iff] at hP
  intro m; induction m with
  | zero =>
    intro _
    refine ⟨(isPeriodicABS_iff _).mpr fun x ↦ ?_, by simp [oddShiftPrefixState],
      fun j l ↦ by simp [oddShiftPrefixState], fun l ↦ by simp [oddShiftPrefixState],
      fun x ↦ by simp [oddShiftPrefixState, shiftZero_def], rfl, ?_⟩
    · have hsh : shiftZero (shiftAll x) = shiftAll (shiftZero x) :=
        Prod.ext (funext fun _ ↦ by simp) (by simp)
      rw [oddShiftPrefixState, stateShiftT_zero_U, stateShiftT_zero_U, hsh, hP]
    · have hsh : shiftZero (staircaseCoord (n := 2 * N + 1) ⟨2 * N + 1, by omega⟩) =
          shiftAll (staircaseCoord ⟨0, by omega⟩) :=
        Prod.ext (funext fun j ↦ by simp [j.isLt]) (by simp)
      rw [absOmega_def, oddShiftPrefixState, stateShiftT_zero_U, hsh, hP, absOmega_def]
  | succ m ih =>
    intro hm; obtain ⟨_, ihL, ihA, ihK, ihU, _, _⟩ := ih (by omega)
    have hUeq (x : LatticeCoord (2 * N + 1)) : (oddShiftPrefixState (m + 1) hm S).U x =
        S.U (fun j ↦ if j.1 < m + 1 then x.1 j + 1 else x.1 j, x.2 + 1) := by
      simp only [oddShiftPrefixState, stateShiftT_succ_U, ihU]
      congr 1; apply Prod.ext
      · funext j; simp only [shiftSpatial_fst, Fin.ext_iff]; split_ifs <;> omega
      · rfl
    refine ⟨(isPeriodicABS_iff _).mpr fun x ↦ ?_, ?_, fun j l ↦ ?_,
      fun l ↦ by rw [oddShiftPrefixState, stateShiftT_succ_kappa, ihK], hUeq, ?_, ?_⟩
    · rw [hUeq, hUeq, ← hP (fun j ↦ if j.1 < m + 1 then x.1 j + 1 else x.1 j, x.2 + 1)]
      congr 1; apply Prod.ext
      · funext j; simp only [shiftAll_fst]; split_ifs <;> ring
      · simp
    · rw [oddShiftPrefixState, stateShiftT_succ_lam0, ihL, ← altLambda_add_one]; push_cast; rfl
    · simp only [oddShiftPrefixState, stateShiftT_succ_alpha, ihA, Fin.ext_iff]
      split_ifs <;> first | rfl | omega
    · rw [absOmega_def, hUeq, absOmega_def, stateShiftT_zero_U]
      congr 1; apply Prod.ext
      · funext j; simp only [staircaseCoord_fst, shiftZero_fst]; split_ifs <;> omega
      · simp
    · rw [absOmega_def, hUeq, absOmega_def]
      have hsh : (fun j : Fin (2 * N + 1) ↦
          if j.1 < m + 1 then (staircaseCoord ⟨2 * N + 1, by omega⟩).1 j + 1
          else (staircaseCoord ⟨2 * N + 1, by omega⟩).1 j,
          (staircaseCoord (n := 2 * N + 1) ⟨2 * N + 1, by omega⟩).2 + 1) =
        shiftAll (staircaseCoord ⟨m + 1, by omega⟩) :=
        Prod.ext (funext fun j ↦ by
          simp only [staircaseCoord_fst, shiftAll_fst, j.isLt, ↓reduceIte]
          split_ifs <;> omega) (by simp)
      rw [hsh, hP]

/-- Periodic-parameter weight identity $\mu / \alpha^{(i)}(0) = d_i x$ (`main.tex:2007-2011`). -/
theorem oddPeriodic_mu_div_alpha {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    {S : ABSState K (2 * N + 1)} {q κ₀ : K} {r a : Fin (2 * N + 1) → K}
    (hp : IsPeriodicParam (by omega) S q κ₀ r a) (μ : K) (i : Fin (2 * N + 1)) :
    let aSub : Fin (2 * N) → K := fun k ↦ a ⟨k.1 + 1, by omega⟩
    μ / S.alpha i 0 = oddLaxWeight N aSub i * oddSpectralX r μ := by
  dsimp only; rw [isPeriodicParam_iff] at hp
  have hr := hp.1; have hai := hp.2.2.2.2
  have hαi : S.alpha i 0 = r i ^ (2 * N + 1) := by simpa using hp.2.1 i 0
  rw [hαi, oddSpectralX_def]
  have hprod_ak : ∀ (m : ℕ) (hm : m ≤ 2 * N),
      (∏ k : Fin m, (r ⟨k.1 + 1, by omega⟩ / r ⟨k.1, by omega⟩) ^ (k.1 + 1)) =
        r ⟨m, by omega⟩ ^ (m + 1) / (∏ k : Fin (m + 1), r ⟨k.1, by omega⟩) := by
    intro m; induction m with
    | zero => intro _; simp [div_self (hr 0)]
    | succ m ih =>
      intro hm; rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]; rw [ih (by omega), div_pow]
      have hP : (∏ k : Fin (m + 1), r ⟨k.1, by omega⟩) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ hr ⟨k.1, by omega⟩
      field_simp [hr ⟨m, by omega⟩, hr ⟨m + 1, by omega⟩, hP]; ring
  have hbase : (∏ k : Fin (2 * N + 1), r k) / r ⟨2 * N, by omega⟩ ^ (2 * N + 1) =
      oddLaxWeight N (fun k ↦ a ⟨k.1 + 1, by omega⟩) ⟨2 * N, by omega⟩ := by
    rw [oddLaxWeight_last]
    have hsub : (∏ k : Fin (2 * N), a ⟨k.1 + 1, by omega⟩ ^ (k.1 + 1)) =
        r ⟨2 * N, by omega⟩ ^ (2 * N + 1) / ∏ k : Fin (2 * N + 1), r k :=
      (Finset.prod_congr rfl fun k _ ↦ by rw [hai k]).trans (hprod_ak (2 * N) le_rfl)
    rw [hsub, inv_div]
  have hrec : ∀ (d : ℕ) (hd : d ≤ 2 * N),
      (∏ k : Fin (2 * N + 1), r k) / r ⟨2 * N - d, by omega⟩ ^ (2 * N + 1) =
        oddLaxWeight N (fun k ↦ a ⟨k.1 + 1, by omega⟩) ⟨2 * N - d, by omega⟩ := by
    intro d; induction d with
    | zero => intro _; exact hbase
    | succ d ih =>
      intro hd; let j : Fin (2 * N) := ⟨2 * N - (d + 1), by omega⟩
      have ih' := ih (by omega)
      rw [show (⟨2 * N - d, by omega⟩ : Fin (2 * N + 1)) = ⟨j.1 + 1, by omega⟩ from
        Fin.ext (by dsimp [j]; omega)] at ih'
      rw [show (⟨2 * N - (d + 1), by omega⟩ : Fin (2 * N + 1)) = ⟨j.1, by omega⟩ from rfl,
        oddLaxWeight_succ_mul N (fun k ↦ a ⟨k.1 + 1, by omega⟩) j, ← ih', hai j, div_pow]
      field_simp [hr ⟨j.1, by omega⟩, hr ⟨j.1 + 1, by dsimp [j]; omega⟩]
  rcases i with ⟨m, hm⟩
  have hkey : (∏ k : Fin (2 * N + 1), r k) / r ⟨m, hm⟩ ^ (2 * N + 1) =
      oddLaxWeight N (fun k ↦ a ⟨k.1 + 1, by omega⟩) ⟨m, hm⟩ := by
    simpa only [show (⟨2 * N - (2 * N - m), by omega⟩ : Fin (2 * N + 1)) = ⟨m, hm⟩ from
      Fin.ext (by dsimp; omega)] using hrec (2 * N - m) (by omega)
  rw [← hkey]
  have hP : (∏ k : Fin (2 * N + 1), r k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hr k
  field_simp [hP, hr ⟨m, hm⟩]

/-- Telescoping odd/even products of `oddStateF S` (`main.tex:2026-2035`). -/
theorem oddStateF_prods {K : Type*} [Field K] {N : ℕ} (S : ABSState K (2 * N + 1))
    (hU : ∀ x, S.U x ≠ 0) :
    (∏ k : Fin N, oddStateF S ⟨2 * k.1, by omega⟩) =
      absOmega S ⟨0, by omega⟩ / absOmega S ⟨2 * N, by omega⟩ ∧
    (∏ k : Fin N, oddStateF S ⟨2 * k.1 + 1, by omega⟩) =
      absOmega S ⟨1, by omega⟩ / absOmega S ⟨2 * N + 1, by omega⟩ := by
  have htel (r₀ : ℕ) (hr₀ : r₀ ≤ 1) :
      (∏ k : Fin N, absOmega S ⟨2 * k.1 + r₀, by omega⟩ /
          absOmega S ⟨2 * k.1 + r₀ + 2, by omega⟩) =
        absOmega S ⟨r₀, by omega⟩ / absOmega S ⟨2 * N + r₀, by omega⟩ := by
    suffices ∀ (m : ℕ) (hm : m ≤ N),
        (∏ k : Fin m, absOmega S ⟨2 * k.1 + r₀, by omega⟩ /
            absOmega S ⟨2 * k.1 + r₀ + 2, by omega⟩) =
          absOmega S ⟨r₀, by omega⟩ / absOmega S ⟨2 * m + r₀, by omega⟩ from this N le_rfl
    intro m; induction m with
    | zero => intro _; simp [absOmega_def, div_self (hU _)]
    | succ m ih =>
      intro hm; rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega), show (⟨2 * m + r₀ + 2, by omega⟩ : Fin (2 * N + 2)) =
        ⟨2 * (m + 1) + r₀, by omega⟩ from Fin.ext (by dsimp; omega)]
      have hu : absOmega S ⟨2 * m + r₀, by omega⟩ ≠ 0 := by rw [absOmega_def]; exact hU _
      field_simp [hu]
  exact ⟨by simpa only [oddStateF_def, add_zero] using htel 0 (by omega),
    by simpa only [oddStateF_def] using htel 1 (by omega)⟩

private lemma oddPsi_shiftPrefix_eq {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    {S : ABSState K (2 * N + 1)} {μ q κ₀ c : K} {r a : Fin (2 * N + 1) → K}
    {φ : LatticeCoord (2 * N + 1) → Fin 2 → K}
    (hP : IsPeriodicABS S) (hp : IsPeriodicParam (by omega) S q κ₀ r a)
    (hlam0 : S.lam0 = c) (hc : c ≠ 0) (hq : q ≠ 0) (hU : ∀ x, S.U x ≠ 0)
    (hLax : IsABSLaxSolution S μ φ) :
    let aSub : Fin (2 * N) → K := fun k ↦ a ⟨k.1 + 1, by omega⟩
    let b := (∏ k : Fin (2 * N + 1), r k) * κ₀
    let x := oddSpectralX r μ
    let p := (q ^ (2 * N + 1))⁻¹
    ∀ (m : ℕ) (hm : m ≤ 2 * N),
      oddPsi (oddShiftPrefixState (m + 1) (by omega) S)
          (oddShiftPrefixPhi (m + 1) (by omega) φ) =
        -(diagMat2 (altLambda c (m + 1))
            (absOmega (stateShiftT 0 S) ⟨m + 1, by omega⟩ / absOmega S ⟨m, by omega⟩) *
          oddLaxChainPrefix N aSub c (oddStateF S) x m hm *
          oddLaxRight N p b c (oddStateF S) x) *ᵥ oddPsi S φ := by
  dsimp only; have hp' := (isPeriodicParam_iff _ _ _ _ _ _).mp hp
  have hprops := oddShiftPrefixState_props S hP; have hPe := (oddStateF_prods S hU).2
  have hkm1 : S.kappa (-1) = q ^ (2 * N + 1) * κ₀ := by
    have h := hp'.2.2.1 (-1)
    rw [show -(((2 * N + 1 : ℕ) : ℤ) * (-1)) = ((2 * N + 1 : ℕ) : ℤ) by ring, zpow_natCast] at h
    exact h
  have hμκ : ((q ^ (2 * N + 1))⁻¹)⁻¹ * c * ((∏ k : Fin (2 * N + 1), r k) * κ₀) *
      oddSpectralX r μ = μ * S.kappa (-1) * c := by
    have hPr : (∏ k : Fin (2 * N + 1), r k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hp'.1 k
    rw [hkm1, oddSpectralX_def, inv_inv]; field_simp [hPr]
  have hLaxPrefix : ∀ (m : ℕ) (hm : m ≤ 2 * N + 1),
      IsABSLaxSolution (oddShiftPrefixState m hm S) μ (oddShiftPrefixPhi m hm φ) := by
    intro m; induction m with
    | zero => intro _; exact (isABSLaxSolution_laxShiftT_iff 0 S μ φ).mpr hLax
    | succ k ihk => intro hk; exact (isABSLaxSolution_laxShiftT_iff _ _ μ _).mpr (ihk (by omega))
  have hL0 : oddPsi (oddShiftPrefixState 0 (Nat.zero_le _) S)
        (oddShiftPrefixPhi 0 (Nat.zero_le _) φ) =
      -(diagMat2 c⁻¹ (-(absOmega (stateShiftT 0 S) ⟨0, by omega⟩ / absOmega S ⟨1, by omega⟩)) *
        oddLaxRight N (q ^ (2 * N + 1))⁻¹ ((∏ k : Fin (2 * N + 1), r k) * κ₀) c
          (oddStateF S) (oddSpectralX r μ)) *ᵥ oddPsi S φ := by
    rw [oddShiftPrefixState, oddShiftPrefixPhi,
      oddPsi_shiftZero_eq hP hLax (hlam0.symm ▸ hc) hU, hlam0]
    congr 1
    have hw1 : absOmega S ⟨1, by omega⟩ ≠ 0 := by rw [absOmega_def]; exact hU _
    have hwn : absOmega S ⟨2 * N + 1, by omega⟩ ≠ 0 := by rw [absOmega_def]; exact hU _
    apply mat2_ext' <;> simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two,
      diagMat2_00, diagMat2_01, diagMat2_10, diagMat2_11, oddLaxRight_00, oddLaxRight_01,
      oddLaxRight_10, oddLaxRight_11, Matrix.of_apply, hPe, hμκ] <;>
      field_simp [hc, hw1, hwn] <;> ring
  have hstepL (m : ℕ) (hm : m ≤ 2 * N) :
      let Sm := oddShiftPrefixState m (by omega) S
      let φm := oddShiftPrefixPhi m (by omega) φ
      let j : Fin (2 * N + 1) := ⟨m, by omega⟩
      oddPsi (stateShiftT j.succ Sm) (laxShiftT j.succ φm) =
        (diagMat2 (altLambda c (m + 1))
            (absOmega (stateShiftT 0 S) ⟨m + 1, by omega⟩ / absOmega S ⟨m, by omega⟩) *
          oddLaxM N (fun k ↦ a ⟨k.1 + 1, by omega⟩) (oddSpectralX r μ) ⟨m, by omega⟩ *
          diagMat2 (altLambda c (m + 1))⁻¹
            (-(absOmega S ⟨m + 1, by omega⟩ / absOmega (stateShiftT 0 S) ⟨m, by omega⟩))) *ᵥ
          oddPsi Sm φm := by
    dsimp only
    obtain ⟨hPm, hLm, hAm, _, hUm, hω0m, hωnm⟩ := hprops m (by omega)
    obtain ⟨_, _, _, _, _, hω0m1, hωnm1⟩ := hprops (m + 1) (by omega)
    have hUm_ne : ∀ x, (oddShiftPrefixState m (by omega) S).U x ≠ 0 := fun x ↦ by
      rw [hUm]; exact hU _
    have hαm_ne (i : Fin (2 * N + 1)) : (oddShiftPrefixState m (by omega) S).alpha i 0 ≠ 0 := by
      rw [hAm]; split_ifs
      · rw [hp'.2.1]; exact mul_ne_zero (zpow_ne_zero _ hq) (pow_ne_zero _ (hp'.1 i))
      · rw [hp'.2.1]; simpa using pow_ne_zero (2 * N + 1) (hp'.1 i)
    have hLm_eq : (oddShiftPrefixState m (by omega) S).lam0 = altLambda c (m + 1) := by
      rw [hLm, hlam0]
    have hαm_eq : (oddShiftPrefixState m (by omega) S).alpha ⟨m, by omega⟩ 0 =
        S.alpha ⟨m, by omega⟩ 0 := by rw [hAm]; simp
    rw [oddPsi_shiftSpatial_eq hPm (hLaxPrefix m (by omega))
      (hLm_eq.symm ▸ altLambda_ne_zero hc _) hαm_ne hUm_ne ⟨m, by omega⟩]
    congr 1
    have hmu := oddPeriodic_mu_div_alpha hN hp μ ⟨m, by omega⟩; dsimp only at hmu
    have hl := altLambda_ne_zero hc ((m : ℤ) + 1)
    have hw1 : absOmega (stateShiftT 0 S) ⟨m, by omega⟩ ≠ 0 := by
      rw [absOmega_def, stateShiftT_zero_U]; exact hU _
    have hw2 : absOmega S ⟨m, by omega⟩ ≠ 0 := by rw [absOmega_def]; exact hU _
    have hω0m1' : absOmega (stateShiftT (⟨m, by omega⟩ : Fin (2 * N + 1)).succ
        (oddShiftPrefixState m (by omega) S)) ⟨0, by omega⟩ =
        absOmega (stateShiftT 0 S) ⟨m + 1, by omega⟩ := hω0m1
    have hωnm1' : absOmega (stateShiftT (⟨m, by omega⟩ : Fin (2 * N + 1)).succ
        (oddShiftPrefixState m (by omega) S)) ⟨2 * N + 1, by omega⟩ =
        absOmega S ⟨m + 1, by omega⟩ := hωnm1
    apply mat2_ext' <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, diagMat2_00, diagMat2_01,
      diagMat2_10, diagMat2_11, oddLaxM_00, oddLaxM_01, oddLaxM_10, oddLaxM_11, Matrix.of_apply,
      hLm_eq, hαm_eq, hω0m, hωnm, hω0m1', hωnm1']
    · rw [← hmu]; field_simp [hl, hw1, hw2]; ring
    · field_simp [hl, hw1, hw2]; ring
    · field_simp [hl, hw1, hw2]; ring
    · rw [show μ * absOmega (stateShiftT 0 S) ⟨m + 1, by omega⟩ * absOmega S ⟨m + 1, by omega⟩ /
          (S.alpha ⟨m, by omega⟩ 0 * absOmega (stateShiftT 0 S) ⟨m, by omega⟩ *
            absOmega S ⟨m, by omega⟩) =
          (μ / S.alpha ⟨m, by omega⟩ 0) * (absOmega (stateShiftT 0 S) ⟨m + 1, by omega⟩ *
            absOmega S ⟨m + 1, by omega⟩ / (absOmega (stateShiftT 0 S) ⟨m, by omega⟩ *
              absOmega S ⟨m, by omega⟩)) by ring, hmu]
      field_simp [hl, hw1, hw2]; ring
  intro m; induction m with
  | zero =>
    intro hm
    rw [oddShiftPrefixState, oddShiftPrefixPhi, hstepL 0 hm, hL0, Matrix.mulVec_mulVec,
      oddLaxChainPrefix_zero]
    congr 1
    have hw0 : absOmega (stateShiftT 0 S) ⟨0, by omega⟩ ≠ 0 := by
      rw [absOmega_def, stateShiftT_zero_U]; exact hU _
    have hw1 : absOmega S ⟨1, by omega⟩ ≠ 0 := by rw [absOmega_def]; exact hU _
    have hdiag : diagMat2 (altLambda c ((0 : ℕ) + 1))⁻¹
          (-(absOmega S ⟨0 + 1, by omega⟩ / absOmega (stateShiftT 0 S) ⟨0, by omega⟩)) *
        diagMat2 c⁻¹ (-(absOmega (stateShiftT 0 S) ⟨0, by omega⟩ / absOmega S ⟨1, by omega⟩)) =
        1 := by
      rw [diagMat2_mul, show ((0 : ℕ) : ℤ) + 1 = 1 by rfl, altLambda_one, inv_inv,
        mul_inv_cancel₀ hc, show (⟨0 + 1, by omega⟩ : Fin (2 * N + 2)) = ⟨1, by omega⟩ from rfl,
        show -(absOmega S ⟨1, by omega⟩ / absOmega (stateShiftT 0 S) ⟨0, by omega⟩) *
            -(absOmega (stateShiftT 0 S) ⟨0, by omega⟩ / absOmega S ⟨1, by omega⟩) = 1 by
          field_simp [hw0, hw1], diagMat2_one]
    simp only [Matrix.mul_neg, Matrix.mul_assoc]
    congr 1; rw [← Matrix.mul_assoc (diagMat2 (altLambda c ((0 : ℕ) + 1))⁻¹ _), hdiag,
      Matrix.one_mul]
  | succ m ih =>
    intro hm
    rw [oddShiftPrefixState, oddShiftPrefixPhi, hstepL (m + 1) hm, ih (by omega),
      Matrix.mulVec_mulVec, oddLaxChainPrefix_succ]
    congr 1
    have hw0 : absOmega (stateShiftT 0 S) ⟨m + 1, by omega⟩ ≠ 0 := by
      rw [absOmega_def, stateShiftT_zero_U]; exact hU _
    have hwm : absOmega S ⟨m, by omega⟩ ≠ 0 := by rw [absOmega_def]; exact hU _
    have hwm2 : absOmega S ⟨m + 2, by omega⟩ ≠ 0 := by rw [absOmega_def]; exact hU _
    have hKdiag : diagMat2 (altLambda c ((m + 1 : ℕ) + 1))⁻¹
          (-(absOmega S ⟨m + 1 + 1, by omega⟩ / absOmega (stateShiftT 0 S) ⟨m + 1, by omega⟩)) *
        diagMat2 (altLambda c (m + 1))
          (absOmega (stateShiftT 0 S) ⟨m + 1, by omega⟩ / absOmega S ⟨m, by omega⟩) =
        oddLaxK N c (oddStateF S) ⟨m, by omega⟩ := by
      rw [diagMat2_mul, oddLaxK_def, oddStateF_def]; congr 1
      · push_cast
        rw [show (m : ℤ) + 1 + 1 = ((m : ℤ) + 1) + 1 by ring, altLambda_add_one, inv_inv, ← sq,
          altLambda_def, cSignPow_def]
        have hpar : Even ((m : ℤ) + 1) ↔ Even (m + 1) := by norm_cast
        by_cases he : Even (m + 1)
        · rw [ite_eq_left (hpar.mpr he), ite_eq_left he]
        · rw [ite_eq_right (mt hpar.mp he), ite_eq_right he, inv_pow]
      · field_simp [hw0, hwm, hwm2]
    simp only [Matrix.mul_neg, Matrix.mul_assoc]
    congr 1; rw [← Matrix.mul_assoc (diagMat2 (altLambda c ((m + 1 : ℕ) + 1))⁻¹ _), hKdiag]

/-- Staircase Lax equation `\eqref{eqn:TxT0_Phi_n=odd_1}` (`main.tex:2019-2030`):
$T_x(\Psi) = -A(x, b)\, \Psi$ under periodic reduction of `CACLax`. -/
theorem oddPsi_shiftTx_eq {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    {S : ABSState K (2 * N + 1)} {μ q κ₀ c : K} {r a : Fin (2 * N + 1) → K}
    {φ : LatticeCoord (2 * N + 1) → Fin 2 → K}
    (hP : IsPeriodicABS S) (hp : IsPeriodicParam (by omega) S q κ₀ r a)
    (hlam0 : S.lam0 = c) (hc : c ≠ 0) (hq : q ≠ 0) (hU : ∀ x, S.U x ≠ 0)
    (hLax : IsABSLaxSolution S μ φ) :
    let aSub : Fin (2 * N) → K := fun k ↦ a ⟨k.1 + 1, by omega⟩
    let b := (∏ k : Fin (2 * N + 1), r k) * κ₀
    let x := oddSpectralX r μ
    let p := (q ^ (2 * N + 1))⁻¹
    oddPsi (oddShiftTxState S) (oddShiftTxPhi φ) =
      -(oddLaxA N p b c aSub (oddStateF S) x) *ᵥ oddPsi S φ := by
  dsimp only
  have hpref := oddPsi_shiftPrefix_eq hN hP hp hlam0 hc hq hU hLax (2 * N) le_rfl
  rw [oddShiftTxState, oddShiftTxPhi, hpref, oddLaxA_def, oddLaxChain_def]
  have hodd : altLambda c ((2 * N : ℕ) + 1 : ℤ) = c⁻¹ :=
    altLambda_of_odd c ⟨(N : ℤ), by push_cast; ring⟩
  have hT0last : absOmega (stateShiftT (0 : Fin (2 * N + 2)) S) ⟨2 * N + 1, by omega⟩ =
      absOmega S ⟨0, by omega⟩ := by
    have hsh : shiftZero (staircaseCoord (n := 2 * N + 1) ⟨2 * N + 1, by omega⟩) =
        shiftAll (staircaseCoord ⟨0, by omega⟩) :=
      Prod.ext (funext fun j ↦ by simp [j.isLt]) (by simp)
    rw [absOmega_def, stateShiftT_zero_U, hsh, (isPeriodicABS_iff S).mp hP, absOmega_def]
  rw [hodd, hT0last, (oddStateF_prods S hU).1]

/-- The $0k$-equation identity (`main.tex:2031-2036`): $-T_0(\omega_0) / \omega_1 =
c^{-4} \prod_{k=1}^N T_0(f_{2k}) + (b / c^3) \prod_{k=1}^{2N} a_k^{k - 2N - 1}$. -/
theorem oddZeroEq_ratio_eq {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    {S : ABSState K (2 * N + 1)} {q κ₀ c : K} {r a : Fin (2 * N + 1) → K}
    (hP : IsPeriodicABS S) (hp : IsPeriodicParam (by omega) S q κ₀ r a)
    (hlam0 : S.lam0 = c) (hc : c ≠ 0) (hU : ∀ x, S.U x ≠ 0) (hSol : IsABSSolution S) :
    let aSub : Fin (2 * N) → K := fun k ↦ a ⟨k.1 + 1, by omega⟩
    let b := (∏ k : Fin (2 * N + 1), r k) * κ₀
    let S0 := stateShiftT (0 : Fin (2 * N + 2)) S;
    -(absOmega S0 ⟨0, by omega⟩ / absOmega S ⟨1, by omega⟩) =
      (c ^ 4)⁻¹ * (∏ k : Fin N, oddStateF S0 ⟨2 * k.1 + 1, by omega⟩) +
        (b / c ^ 3) * (∏ k : Fin (2 * N), aSub k ^ ((k.1 + 1 : ℤ) - (2 * N + 1 : ℤ))) := by
  dsimp only; have hp' := (isPeriodicParam_iff _ _ _ _ _ _).mp hp
  have h00 := ((isABSSolution_iff S).mp hSol).2 ⟨0, by omega⟩ (staircaseCoord ⟨0, by omega⟩)
  rw [absZeroEq_iff] at h00
  have hsh0 : shiftSpatial (⟨0, by omega⟩ : Fin (2 * N + 1)) (staircaseCoord ⟨0, by omega⟩) =
      staircaseCoord ⟨1, by omega⟩ :=
    Prod.ext (funext fun j ↦ by
      simp only [shiftSpatial_fst, staircaseCoord_fst, Fin.ext_iff]; split_ifs <;> omega) (by simp)
  have hcs : coordSum (staircaseCoord (n := 2 * N + 1) ⟨0, by omega⟩) = 0 := by
    simp [coordSum_def, spatialSum_def]
  have hT0last : absOmega (stateShiftT (0 : Fin (2 * N + 2)) S) ⟨2 * N + 1, by omega⟩ =
      absOmega S ⟨0, by omega⟩ := by
    have hsh : shiftZero (staircaseCoord (n := 2 * N + 1) ⟨2 * N + 1, by omega⟩) =
        shiftAll (staircaseCoord ⟨0, by omega⟩) :=
      Prod.ext (funext fun j ↦ by simp [j.isLt]) (by simp)
    rw [absOmega_def, stateShiftT_zero_U, hsh, (isPeriodicABS_iff S).mp hP, absOmega_def]
  have hPe0 : (∏ k : Fin N, oddStateF (stateShiftT 0 S) ⟨2 * k.1 + 1, by omega⟩) =
      absOmega (stateShiftT 0 S) ⟨1, by omega⟩ / absOmega S ⟨0, by omega⟩ := by
    rw [(oddStateF_prods (stateShiftT 0 S) (fun x ↦ by
      rw [stateShiftT_zero_U]; exact hU (shiftZero x))).2, hT0last]
  have haSub_ne (k : Fin (2 * N)) : a ⟨k.1 + 1, Nat.succ_lt_succ k.isLt⟩ ≠ 0 := by
    rw [hp'.2.2.2.2 ⟨k.1, by omega⟩]; exact div_ne_zero (hp'.1 _) (hp'.1 _)
  have hα0 : S.alpha ⟨0, by omega⟩ 0 = (∏ k : Fin (2 * N + 1), r k) *
      (∏ k : Fin (2 * N), a ⟨k.1 + 1, by omega⟩ ^ ((k.1 + 1 : ℤ) - (2 * N + 1 : ℤ))) := by
    have hmu := oddPeriodic_mu_div_alpha hN hp 1 ⟨0, by omega⟩
    dsimp only at hmu; rw [oddSpectralX_def, mul_one, oddLaxWeight_zero N haSub_ne] at hmu
    have hinv := congrArg Inv.inv hmu; simp only [one_div, inv_inv, mul_inv] at hinv
    rw [hinv, mul_comm]
  have hκ0 : S.kappa 0 = κ₀ := by simpa using hp'.2.2.1 0
  rw [hsh0, hcs, ABSState.lam_zero, hlam0] at h00
  have h00' : absOmega (stateShiftT 0 S) ⟨1, by omega⟩ / absOmega S ⟨0, by omega⟩ +
      c ^ 4 * (absOmega (stateShiftT 0 S) ⟨0, by omega⟩ / absOmega S ⟨1, by omega⟩) +
      S.alpha ⟨0, by omega⟩ 0 * S.kappa 0 * c = 0 := by
    simpa only [absOmega_def, stateShiftT_zero_U, staircaseCoord_fst, staircaseCoord_snd,
      Nat.not_lt_zero, ↓reduceIte] using h00
  rw [hα0, hκ0] at h00'; rw [hPe0]
  apply mul_left_cancel₀ (pow_ne_zero 4 hc)
  have h1 : c ^ 4 * ((c ^ 4)⁻¹ * (absOmega (stateShiftT 0 S) ⟨1, by omega⟩ /
        absOmega S ⟨0, by omega⟩) + (∏ k : Fin (2 * N + 1), r k) * κ₀ / c ^ 3 *
        ∏ k : Fin (2 * N), a ⟨k.1 + 1, by omega⟩ ^ ((k.1 + 1 : ℤ) - (2 * N + 1 : ℤ))) =
      absOmega (stateShiftT 0 S) ⟨1, by omega⟩ / absOmega S ⟨0, by omega⟩ +
        (∏ k : Fin (2 * N + 1), r k) *
        (∏ k : Fin (2 * N), a ⟨k.1 + 1, by omega⟩ ^ ((k.1 + 1 : ℤ) - (2 * N + 1 : ℤ))) *
        κ₀ * c := by
    field_simp [hc]
  rw [h1]; linear_combination -h00'

/-- Time-evolution Lax equation `\eqref{eqn:TxT0_Phi_n=odd_2}` (`main.tex:2038-2045`):
$T_0(\Psi) = -B(x, b)\, \Psi$ under periodic reduction of `CACLax`. -/
theorem oddPsi_shiftZero_laxB_eq {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    {S : ABSState K (2 * N + 1)} {μ q κ₀ c : K} {r a : Fin (2 * N + 1) → K}
    {φ : LatticeCoord (2 * N + 1) → Fin 2 → K}
    (hP : IsPeriodicABS S) (hp : IsPeriodicParam (by omega) S q κ₀ r a)
    (hlam0 : S.lam0 = c) (hc : c ≠ 0) (hU : ∀ x, S.U x ≠ 0)
    (hSol : IsABSSolution S) (hLax : IsABSLaxSolution S μ φ) :
    let aSub : Fin (2 * N) → K := fun k ↦ a ⟨k.1 + 1, by omega⟩
    let b := (∏ k : Fin (2 * N + 1), r k) * κ₀
    let x := oddSpectralX r μ
    let p := (q ^ (2 * N + 1))⁻¹
    let S0 := stateShiftT (0 : Fin (2 * N + 2)) S
    oddPsi S0 (laxShiftT (0 : Fin (2 * N + 2)) φ) =
      -(oddLaxB N p b c aSub (oddStateF S) (oddStateF S0) x) *ᵥ oddPsi S φ := by
  dsimp only; have hp' := (isPeriodicParam_iff _ _ _ _ _ _).mp hp
  have hPe := (oddStateF_prods S hU).2
  have hkm1 : S.kappa (-1) = q ^ (2 * N + 1) * κ₀ := by
    have h := hp'.2.2.1 (-1)
    rw [show -(((2 * N + 1 : ℕ) : ℤ) * (-1)) = ((2 * N + 1 : ℕ) : ℤ) by ring, zpow_natCast] at h
    exact h
  have hμκ : ((q ^ (2 * N + 1))⁻¹)⁻¹ * c * ((∏ k : Fin (2 * N + 1), r k) * κ₀) *
      oddSpectralX r μ = μ * S.kappa (-1) * c := by
    have hPr : (∏ k : Fin (2 * N + 1), r k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hp'.1 k
    rw [hkm1, oddSpectralX_def, inv_inv]; field_simp [hPr]
  rw [oddPsi_shiftZero_eq hP hLax (hlam0.symm ▸ hc) hU, hlam0, oddLaxB_def,
    ← oddZeroEq_ratio_eq hN hP hp hlam0 hc hU hSol]
  congr 1
  have hw1 : absOmega S ⟨1, by omega⟩ ≠ 0 := by rw [absOmega_def]; exact hU _
  have hwn : absOmega S ⟨2 * N + 1, by omega⟩ ≠ 0 := by rw [absOmega_def]; exact hU _
  apply mat2_ext' <;> simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two,
    diagMat2_00, diagMat2_01, diagMat2_10, diagMat2_11, oddLaxRight_00, oddLaxRight_01,
    oddLaxRight_10, oddLaxRight_11, Matrix.of_apply, hPe, hμκ] <;>
    field_simp [hc, hw1, hwn] <;> ring

/-- Parameter and variable actions of $T_x$ (`main.tex:2049, 2053`): $T_x$ preserves
`(a, b, c, q)` and every `oddStateF S j`, while scaling $x \mapsto q^{-(2N+1)} x$. -/
theorem oddShiftTx_param_actions {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    {S : ABSState K (2 * N + 1)} {μ q κ₀ c : K} {r a : Fin (2 * N + 1) → K}
    (hP : IsPeriodicABS S) (hp : IsPeriodicParam (by omega) S q κ₀ r a)
    (hlam0 : S.lam0 = c) (hq : q ≠ 0) :
    let Stx := oddShiftTxState S
    let rTx : Fin (2 * N + 1) → K := fun j ↦ q * r j
    let κ0Tx : K := (q ^ (2 * N + 1))⁻¹ * κ₀
    IsPeriodicABS Stx ∧ IsPeriodicParam (by omega) Stx q κ0Tx rTx a ∧ Stx.lam0 = c ∧
    (∏ j : Fin (2 * N + 1), rTx j) * κ0Tx = (∏ j : Fin (2 * N + 1), r j) * κ₀ ∧
    oddSpectralX rTx μ = (q ^ (2 * N + 1))⁻¹ * oddSpectralX r μ ∧
    (∀ j : Fin (2 * N), oddStateF Stx j = oddStateF S j) := by
  dsimp only; have hp' := (isPeriodicParam_iff _ _ _ _ _ _).mp hp
  obtain ⟨hPTx, hLTx, hATx, hKTx, hUTx, _, _⟩ := oddShiftPrefixState_props S hP (2 * N + 1) le_rfl
  have hprod_rTx : (∏ j : Fin (2 * N + 1), q * r j) =
      q ^ (2 * N + 1) * ∏ j : Fin (2 * N + 1), r j := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hUTx_eq (x : LatticeCoord (2 * N + 1)) : (oddShiftTxState S).U x = S.U x := by
    rw [oddShiftTxState, hUTx]
    have hsh : (fun j : Fin (2 * N + 1) ↦ if j.1 < 2 * N + 1 then x.1 j + 1 else x.1 j,
        x.2 + 1) = shiftAll x := Prod.ext (funext fun j ↦ by simp [j.isLt]) (by simp)
    rw [hsh, (isPeriodicABS_iff S).mp hP]
  refine ⟨hPTx, (isPeriodicParam_iff _ _ _ _ _ _).mpr ⟨fun j ↦ mul_ne_zero hq (hp'.1 j), ?_, ?_,
    by rw [hp'.2.2.2.1]; field_simp [hq, hp'.1 _],
    fun k ↦ by rw [hp'.2.2.2.2 k]; field_simp [hq, hp'.1 _]⟩,
    by rw [oddShiftTxState, hLTx, hlam0]; exact altLambda_of_even c ⟨N + 1, by push_cast; ring⟩,
    by rw [hprod_rTx]; field_simp [hq],
    by rw [oddSpectralX_def, oddSpectralX_def, hprod_rTx, mul_inv]; ring,
    fun j ↦ by simp only [oddStateF_def, absOmega_def, hUTx_eq]⟩
  · intro j l; rw [oddShiftTxState, hATx, ite_eq_left j.isLt, hp'.2.1 j (l + 1), mul_pow]
    rw [show ((2 * N + 1 : ℕ) : ℤ) * (l + 1) = ((2 * N + 1 : ℕ) : ℤ) * l + (2 * N + 1 : ℕ) by ring,
      zpow_add₀ hq, zpow_natCast]; ring
  · intro l; rw [oddShiftTxState, hKTx, hp'.2.2.1 (l + 1)]
    rw [show -(((2 * N + 1 : ℕ) : ℤ) * (l + 1)) =
        -(((2 * N + 1 : ℕ) : ℤ) * l) + -((2 * N + 1 : ℕ) : ℤ) by ring,
      zpow_add₀ hq, _root_.zpow_neg q ((2 * N + 1 : ℕ) : ℤ), zpow_natCast]; ring

/-- Parameter actions of $T_0$ (`main.tex:2050`): $T_0$ fixes `(a, q, x)`, inverts `c ↦ c⁻¹`,
and scales `b ↦ q^{-(2N+1)} b`. -/
theorem oddShiftZero_param_actions {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    {S : ABSState K (2 * N + 1)} {μ q κ₀ c : K} {r a : Fin (2 * N + 1) → K}
    (hP : IsPeriodicABS S) (hp : IsPeriodicParam (by omega) S q κ₀ r a)
    (hlam0 : S.lam0 = c) (hq : q ≠ 0) :
    let S0 := stateShiftT (0 : Fin (2 * N + 2)) S
    let κ0' : K := (q ^ (2 * N + 1))⁻¹ * κ₀
    IsPeriodicABS S0 ∧ IsPeriodicParam (by omega) S0 q κ0' r a ∧ S0.lam0 = c⁻¹ ∧
    (∏ j : Fin (2 * N + 1), r j) * κ0' =
      (q ^ (2 * N + 1))⁻¹ * ((∏ j : Fin (2 * N + 1), r j) * κ₀) ∧
    oddSpectralX r μ = oddSpectralX r μ := by
  dsimp only; have hp' := (isPeriodicParam_iff _ _ _ _ _ _).mp hp
  refine ⟨(isPeriodicABS_iff _).mpr fun x ↦ ?_,
    (isPeriodicParam_iff _ _ _ _ _ _).mpr ⟨hp'.1,
      fun j l ↦ by rw [stateShiftT_zero_alpha]; exact hp'.2.1 j l,
      fun l ↦ ?_, hp'.2.2.2.1, hp'.2.2.2.2⟩, by simp [hlam0], by ring, rfl⟩
  · have hsh : shiftZero (shiftAll x) = shiftAll (shiftZero x) :=
      Prod.ext (funext fun _ ↦ by simp) (by simp)
    rw [stateShiftT_zero_U, stateShiftT_zero_U, hsh, (isPeriodicABS_iff S).mp hP]
  · rw [stateShiftT_zero_kappa, hp'.2.2.1 (l + 1),
      show -(((2 * N + 1 : ℕ) : ℤ) * (l + 1)) =
        -(((2 * N + 1 : ℕ) : ℤ) * l) + -((2 * N + 1 : ℕ) : ℤ) by ring,
      zpow_add₀ hq, _root_.zpow_neg q ((2 * N + 1 : ℕ) : ℤ), zpow_natCast]; ring

/-- Modified Jacobi theta $(-1)$ gauge remark (`main.tex:2060-2068`): for any `Θ : K → K`
satisfying $\Theta(p a) / \Theta(a) = -a^{-1}$, scaling $\Psi(x, t)$ by
$g(x, t) = \Theta(-x t) / \Theta(x t)$ simultaneously removes the $-1$ factor from both
`\eqref{eqn:TxT0_Phi_n=odd_1}` and `\eqref{eqn:TxT0_Phi_n=odd_2}`. -/
theorem odd_modified_theta_gauge {K : Type*} [Field K] {p x t : K}
    (Θ : K → K) (hΘ : ∀ a : K, a ≠ 0 → Θ (p * a) / Θ a = -a⁻¹)
    (hxt : x * t ≠ 0) (hΘpos : Θ (x * t) ≠ 0) (hΘneg : Θ (-(x * t)) ≠ 0)
    (A B : Matrix (Fin 2) (Fin 2) K) (Ψ : K → K → Fin 2 → K)
    (hTx : Ψ (p * x) t = (-A) *ᵥ Ψ x t) (hT0 : Ψ x (p * t) = (-B) *ᵥ Ψ x t) :
    let g : K → K → K := fun u v ↦ Θ (-(u * v)) / Θ (u * v)
    let Ψ' : K → K → Fin 2 → K := fun u v ↦ g u v • Ψ u v
    g (p * x) t / g x t = -1 ∧ g x (p * t) / g x t = -1 ∧
    Ψ' (p * x) t = A *ᵥ Ψ' x t ∧ Ψ' x (p * t) = B *ᵥ Ψ' x t := by
  dsimp only
  have hpos_eq : Θ (p * (x * t)) = -(x * t)⁻¹ * Θ (x * t) := (div_eq_iff hΘpos).mp (hΘ (x * t) hxt)
  have hneg_eq : Θ (p * -(x * t)) = -(-(x * t))⁻¹ * Θ (-(x * t)) :=
    (div_eq_iff hΘneg).mp (hΘ (-(x * t)) (neg_ne_zero.mpr hxt))
  have hgx : Θ (-(p * x * t)) / Θ (p * x * t) = -(Θ (-(x * t)) / Θ (x * t)) := by
    rw [show -(p * x * t) = p * -(x * t) by ring, show p * x * t = p * (x * t) by ring,
      hneg_eq, hpos_eq, inv_neg]; field_simp [hxt, hΘpos]; rw [div_self hxt]
  have hgt : Θ (-(x * (p * t))) / Θ (x * (p * t)) = -(Θ (-(x * t)) / Θ (x * t)) := by
    rw [show -(x * (p * t)) = p * -(x * t) by ring, show x * (p * t) = p * (x * t) by ring,
      hneg_eq, hpos_eq, inv_neg]; field_simp [hxt, hΘpos]; rw [div_self hxt]
  have hg_ne : Θ (-(x * t)) / Θ (x * t) ≠ 0 := div_ne_zero hΘneg hΘpos
  refine ⟨by rw [hgx, neg_div, div_self hg_ne], by rw [hgt, neg_div, div_self hg_ne],
    by rw [hgx, hTx, Matrix.neg_mulVec, neg_smul, smul_neg, neg_neg, Matrix.mulVec_smul],
    by rw [hgt, hT0, Matrix.neg_mulVec, neg_smul, smul_neg, neg_neg, Matrix.mulVec_smul]⟩

end PeriodicReductionDerivation

end Papers.arxiv_2304_03467
