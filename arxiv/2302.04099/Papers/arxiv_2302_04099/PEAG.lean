module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh,
   "Extragradient-Type Methods with O(1/k) Last-Iterate Convergence Rates for Co-Hypomonotone
   Inclusions", arXiv:2302.04099 (v2), https://arxiv.org/abs/2302.04099v2. Original paper
   copyright (c) 2023 Quoc Tran-Dinh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Cohypomonotone

/-!
# Past Extra-Anchored Gradient Method (PEAG) for Co-Hypomonotone Inclusions

Formalization of the past extra-anchored gradient scheme (PEAG) for solving structured
co-hypomonotone inclusions $0 \in F x + T x$ on arbitrary real inner product spaces $H$, where
$F : H \to H$ is $L$-Lipschitz continuous, $T : H \to \mathcal{P}(H)$ is a set-valued operator,
and $F + T$ is $\rho$-co-hypomonotone with $2 \sqrt{34}\, L \rho < 1$.

## Main declarations

- **Parameters & auxiliary vectors**: `Papers.arxiv_2302_04099.peagTau`,
  `Papers.arxiv_2302_04099.peagBeta`, `Papers.arxiv_2302_04099.peagEta`,
  `Papers.arxiv_2302_04099.peagEtaHat`, `Papers.arxiv_2302_04099.peagYPrev`,
  `Papers.arxiv_2302_04099.peagW`, `Papers.arxiv_2302_04099.peagWHat`,
  `Papers.arxiv_2302_04099.peagWHat_zero`.
- **Sequence predicate, resolvent equivalence, and explicit generator**:
  `Papers.arxiv_2302_04099.IsPEAGSeq`, `Papers.arxiv_2302_04099.IsPEAGSeq.w_mem`,
  `Papers.arxiv_2302_04099.isPEAGSeq_iff_setResolvent`,
  `Papers.arxiv_2302_04099.peagIterState`, `Papers.arxiv_2302_04099.peagIter`,
  `Papers.arxiv_2302_04099.isPEAGSeq_peagIter`.
- **Lyapunov potential & descent**: `Papers.arxiv_2302_04099.peagPotential`,
  `Papers.arxiv_2302_04099.peagA`, `Papers.arxiv_2302_04099.peagB`,
  `Papers.arxiv_2302_04099.peagC`,
  `Papers.arxiv_2302_04099.peagPotential_sub_succ_ge`,
  `Papers.arxiv_2302_04099.peagPotential_succ_le`,
  `Papers.arxiv_2302_04099.peagPotential_le_zero`,
  `Papers.arxiv_2302_04099.peagPotential_zero_eq`,
  `Papers.arxiv_2302_04099.peagA_lower_identity`,
  `Papers.arxiv_2302_04099.peagPotential_lower_bound`.
- **Convergence theorems & witness**: `Papers.arxiv_2302_04099.peag_convergence`,
  `Papers.arxiv_2302_04099.peag_convergence_fbResidual`,
  `Papers.arxiv_2302_04099.exists_nontrivial_peag_convergence_witness`.

## Source correspondence

Anchored to `main.tex`, Section 5.2:
- `\label{eq:cPEAG}` and `\label{eq:cPEAG_ex3}`: `IsPEAGSeq`, `peagYPrev`, `peagW`, `peagWHat`,
  `IsPEAGSeq.y_eq_wHat`, `IsPEAGSeq.x_succ_wHat`.
- Line 1183: `isPEAGSeq_iff_setResolvent`, `peagIter`,
  `isPEAGSeq_peagIter`.
- `\label{eq:cPEAG_potential_func}`: `peagPotential`, `peagA`, `peagB`, `peagC`.
- `\label{eq:cPEAG_proof3_b}` and `\label{eq:cPEAG_proof4}`: `peagPotential_sub_succ_ge`,
  `peagPotential_succ_le`, `peagEta_sq_cond`, `four_mul_lt_peagEta`, `peagEta_omega_cond`.
- `\label{th:cPEAG_convergence}`, `\label{eq:cPEAG_convergence1b}`: `peagTau`, `peagBeta`,
  `peagEta`, `peagEtaHat`, `peag_convergence`, `peag_convergence_fbResidual`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_04099

open MonotoneOperator Set
open scoped InnerProductSpace NNReal

/-! ### PEAG Parameter Sequences -/

section Parameters

/-- Anchor weight sequence $\tau_k := 1 / (k + 2)$ for PEAG. -/
noncomputable def peagTau (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)

/-- Definitional unfolding of `Papers.arxiv_2302_04099.peagTau`. -/
theorem peagTau_def : peagTau = fun k : ℕ ↦ 1 / ((k : ℝ) + 2) := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.peagTau`. -/
@[simp, grind =]
theorem peagTau_apply (k : ℕ) : peagTau k = 1 / ((k : ℝ) + 2) := by rfl

/-- For every $k \in \mathbb{N}$, $0 < \tau_k$. -/
theorem peagTau_pos (k : ℕ) : 0 < peagTau k := by
  rw [peagTau_apply]
  positivity

/-- For every $k \in \mathbb{N}$, $1 - \tau_k = (k + 1) / (k + 2)$. -/
theorem one_sub_peagTau (k : ℕ) : 1 - peagTau k = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  rw [peagTau_apply]
  field_simp [h2]
  ring

/-- For every $k \in \mathbb{N}$, $1 + \tau_k = (k + 3) / (k + 2)$. -/
theorem one_add_peagTau (k : ℕ) : 1 + peagTau k = ((k : ℝ) + 3) / ((k : ℝ) + 2) := by
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  rw [peagTau_apply]
  field_simp [h2]
  ring

/-- For every $k \in \mathbb{N}$, $\tau_k < 1$. -/
theorem peagTau_lt_one (k : ℕ) : peagTau k < 1 := by
  rw [← sub_pos, one_sub_peagTau]
  positivity

/-- Past-residual coupling sequence
$\beta_k := 4 \rho (1 - \tau_k) / (1 + \tau_k)$ for PEAG. -/
noncomputable def peagBeta (ρ : ℝ) (k : ℕ) : ℝ :=
  4 * ρ * (1 - peagTau k) / (1 + peagTau k)

/-- Definitional unfolding of `Papers.arxiv_2302_04099.peagBeta`. -/
theorem peagBeta_def (ρ : ℝ) :
    peagBeta ρ = fun k : ℕ ↦ 4 * ρ * (1 - peagTau k) / (1 + peagTau k) := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.peagBeta`. -/
@[simp, grind =]
theorem peagBeta_apply (ρ : ℝ) (k : ℕ) :
    peagBeta ρ k = 4 * ρ * (1 - peagTau k) / (1 + peagTau k) := by rfl

/-- Simplified rational formula $\beta_k = 4 \rho (k + 1) / (k + 3)$. -/
theorem peagBeta_eq (ρ : ℝ) (k : ℕ) :
    peagBeta ρ k = 4 * ρ * ((k : ℝ) + 1) / ((k : ℝ) + 3) := by
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
  rw [peagBeta_apply, one_sub_peagTau, one_add_peagTau]
  field_simp [h2, h3]

/-- Nonnegativity of `peagBeta` when $\rho \ge 0$. -/
theorem peagBeta_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) : 0 ≤ peagBeta ρ k := by
  rw [peagBeta_eq]
  positivity

/-- Constant PEAG stepsize $\eta := L^{-1} \sqrt{2 / 17}$. -/
noncomputable def peagEta (L : ℝ) : ℝ := L⁻¹ * Real.sqrt (2 / 17)

/-- Definitional unfolding of `Papers.arxiv_2302_04099.peagEta`. -/
theorem peagEta_def (L : ℝ) : peagEta L = L⁻¹ * Real.sqrt (2 / 17) := by rfl

/-- Positivity of `peagEta L` when $0 < L$. -/
theorem peagEta_pos {L : ℝ} (hL : 0 < L) : 0 < peagEta L := by
  rw [peagEta_def]
  exact mul_pos (inv_pos.mpr hL) (Real.sqrt_pos.mpr (by norm_num))

/-- Auxiliary stepsize sequence $\hat{\eta}_k := (1 - \tau_k) \eta$ for PEAG. -/
noncomputable def peagEtaHat (η : ℝ) (k : ℕ) : ℝ := (1 - peagTau k) * η

/-- Definitional unfolding of `Papers.arxiv_2302_04099.peagEtaHat`. -/
theorem peagEtaHat_def (η : ℝ) : peagEtaHat η = fun k : ℕ ↦ (1 - peagTau k) * η := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.peagEtaHat`. -/
@[simp, grind =]
theorem peagEtaHat_apply (η : ℝ) (k : ℕ) : peagEtaHat η k = (1 - peagTau k) * η := by rfl

end Parameters

/-! ### PEAG Sequence Specification, Resolvent Equivalence, and Generator -/

section SequenceAndResolvent

/-- Shifted extrapolation iterate $y^{k-1}$ with $y^{-1} := x^0$. -/
def peagYPrev {H : Type*} (x y : ℕ → H) : ℕ → H
  | 0 => x 0
  | k + 1 => y k

/-- Definitional unfolding of `Papers.arxiv_2302_04099.peagYPrev`. -/
theorem peagYPrev_def {H : Type*} (x y : ℕ → H) :
    ∀ k : ℕ, peagYPrev x y k = match k with | 0 => x 0 | m + 1 => y m := by
  intro k
  cases k <;> rfl

/-- Base value `peagYPrev x y 0 = x 0`. -/
@[simp, grind =]
theorem peagYPrev_zero {H : Type*} (x y : ℕ → H) : peagYPrev x y 0 = x 0 := by rfl

/-- Step value `peagYPrev x y (k + 1) = y k`. -/
@[simp, grind =]
theorem peagYPrev_succ {H : Type*} (x y : ℕ → H) (k : ℕ) :
    peagYPrev x y (k + 1) = y k := by rfl

section AddGroup

variable {H : Type*} [AddCommGroup H]

/-- Exact inclusion residual $w^k := F x^k + \xi^k$ along a PEAG sequence. -/
def peagW (F : H → H) (x ξ : ℕ → H) (k : ℕ) : H := F (x k) + ξ k

/-- Definitional unfolding of `Papers.arxiv_2302_04099.peagW`. -/
theorem peagW_def (F : H → H) (x ξ : ℕ → H) :
    peagW F x ξ = fun k ↦ F (x k) + ξ k := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.peagW`. -/
@[simp, grind =]
theorem peagW_apply (F : H → H) (x ξ : ℕ → H) (k : ℕ) :
    peagW F x ξ k = F (x k) + ξ k := by rfl

/-- Past-extrapolation residual $\hat{w}^k := F y^{k-1} + \xi^k$ along a PEAG sequence. -/
def peagWHat (F : H → H) (x y ξ : ℕ → H) (k : ℕ) : H := F (peagYPrev x y k) + ξ k

/-- Definitional unfolding of `Papers.arxiv_2302_04099.peagWHat`. -/
theorem peagWHat_def (F : H → H) (x y ξ : ℕ → H) :
    peagWHat F x y ξ = fun k ↦ F (peagYPrev x y k) + ξ k := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.peagWHat`. -/
@[simp, grind =]
theorem peagWHat_apply (F : H → H) (x y ξ : ℕ → H) (k : ℕ) :
    peagWHat F x y ξ k = F (peagYPrev x y k) + ξ k := by rfl

/-- At $k = 0$, $\hat{w}^0 = w^0$ since $y^{-1} = x^0$. -/
theorem peagWHat_zero (F : H → H) (x y ξ : ℕ → H) :
    peagWHat F x y ξ 0 = peagW F x ξ 0 := by rfl

/-- At $k + 1$, $\hat{w}^{k+1} = F y^k + \xi^{k+1}$. -/
theorem peagWHat_succ (F : H → H) (x y ξ : ℕ → H) (k : ℕ) :
    peagWHat F x y ξ (k + 1) = F (y k) + ξ (k + 1) := by rfl

end AddGroup

section ModuleSpace

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Predicate specifying that sequences $(x, y, \xi)$ follow the Past Extra-Anchored Gradient
(PEAG) recursion for $F + T$ with parameters $(\eta, \tau, \hat{\eta}, \beta)$. -/
structure IsPEAGSeq (F : H → H) (T : H → Set H) (η : ℝ) (τ ηHat β : ℕ → ℝ)
    (x y ξ : ℕ → H) : Prop where
  /-- Each $\xi^k$ selects a value from $T(x^k)$. -/
  xi_mem : ∀ k : ℕ, ξ k ∈ T (x k)
  /-- Extrapolation step
  $y^k = x^k + \tau_k(x^0 - x^k) - (\hat{\eta}_k - \beta_k)(F y^{k-1} + \xi^k)$. -/
  y_eq : ∀ k : ℕ,
    y k = x k + τ k • (x 0 - x k) - (ηHat k - β k) • (F (peagYPrev x y k) + ξ k)
  /-- Main update
  $x^{k+1} = x^k + \tau_k(x^0 - x^k) - \eta(F y^k + \xi^{k+1}) + \beta_k(F y^{k-1} + \xi^k)$. -/
  x_succ : ∀ k : ℕ,
    x (k + 1) = x k + τ k • (x 0 - x k) - η • (F (y k) + ξ (k + 1)) +
      β k • (F (peagYPrev x y k) + ξ k)

/-- Along a PEAG sequence, $w^k \in (F + T)(x^k)$ for every $k \in \mathbb{N}$. -/
theorem IsPEAGSeq.w_mem {F : H → H} {T : H → Set H} {η : ℝ} {τ ηHat β : ℕ → ℝ}
    {x y ξ : ℕ → H} (hseq : IsPEAGSeq F T η τ ηHat β x y ξ) (k : ℕ) :
    peagW F x ξ k ∈ opAdd (ofFun F) T (x k) := by
  exact ⟨F (x k), rfl, ξ k, hseq.xi_mem k, rfl⟩

/-- Rewritten $y^k$-update in terms of $\hat{w}^k$. -/
theorem IsPEAGSeq.y_eq_wHat {F : H → H} {T : H → Set H} {η : ℝ} {τ ηHat β : ℕ → ℝ}
    {x y ξ : ℕ → H} (hseq : IsPEAGSeq F T η τ ηHat β x y ξ) (k : ℕ) :
    y k = x k + τ k • (x 0 - x k) - (ηHat k - β k) • peagWHat F x y ξ k := by
  exact hseq.y_eq k

/-- Rewritten $x^{k+1}$-update in terms of $\hat{w}^{k+1}$ and $\hat{w}^k$. -/
theorem IsPEAGSeq.x_succ_wHat {F : H → H} {T : H → Set H} {η : ℝ} {τ ηHat β : ℕ → ℝ}
    {x y ξ : ℕ → H} (hseq : IsPEAGSeq F T η τ ηHat β x y ξ) (k : ℕ) :
    x (k + 1) =
      x k + τ k • (x 0 - x k) - η • peagWHat F x y ξ (k + 1) +
        β k • peagWHat F x y ξ k := by
  exact hseq.x_succ k

/-- Equivalence between the implicit PEAG specification `IsPEAGSeq` and its resolvent form for
$\eta \neq 0$. -/
theorem isPEAGSeq_iff_setResolvent {F : H → H} {T : H → Set H} {η : ℝ} (hη : η ≠ 0)
    {τ ηHat β : ℕ → ℝ} {x y ξ : ℕ → H} :
    IsPEAGSeq F T η τ ηHat β x y ξ ↔
      ξ 0 ∈ T (x 0) ∧
        ∀ k : ℕ,
          y k = x k + τ k • (x 0 - x k) - (ηHat k - β k) • peagWHat F x y ξ k ∧
            x (k + 1) ∈ setResolvent T η (y k - η • F (y k) + ηHat k • peagWHat F x y ξ k) ∧
            peagWHat F x y ξ (k + 1) = η⁻¹ • (y k - x (k + 1) + ηHat k • peagWHat F x y ξ k) := by
  constructor
  · intro hseq
    refine ⟨hseq.xi_mem 0, fun k ↦ ?_⟩
    have hyk := hseq.y_eq_wHat k
    have hxk1 := hseq.x_succ_wHat k
    have hwh : peagWHat F x y ξ (k + 1) =
        η⁻¹ • (y k - x (k + 1) + ηHat k • peagWHat F x y ξ k) := by
      have hmul : y k - x (k + 1) + ηHat k • peagWHat F x y ξ k =
          η • peagWHat F x y ξ (k + 1) := by
        rw [hyk, hxk1, sub_smul]
        abel
      rw [hmul, inv_smul_smul₀ hη]
    refine ⟨hyk, ?_, hwh⟩
    rw [mem_setResolvent_iff_mem hη]
    have hmem : η⁻¹ • ((y k - η • F (y k) + ηHat k • peagWHat F x y ξ k) - x (k + 1)) =
        ξ (k + 1) := by
      have hrew : (y k - η • F (y k) + ηHat k • peagWHat F x y ξ k) - x (k + 1) =
          (y k - x (k + 1) + ηHat k • peagWHat F x y ξ k) - η • F (y k) := by
        abel
      rw [hrew, smul_sub, ← hwh, inv_smul_smul₀ hη, peagWHat_succ]
      abel
    rw [hmem]
    exact hseq.xi_mem (k + 1)
  · rintro ⟨hξ0, hstep⟩
    refine ⟨?_, fun k ↦ (hstep k).1, fun k ↦ ?_⟩
    · intro k
      cases k with
      | zero => exact hξ0
      | succ k =>
        obtain ⟨_, hres, hwh⟩ := hstep k
        rw [mem_setResolvent_iff_mem hη] at hres
        have hrew : η⁻¹ • ((y k - η • F (y k) + ηHat k • peagWHat F x y ξ k) - x (k + 1)) =
            ξ (k + 1) := by
          have hsub : (y k - η • F (y k) + ηHat k • peagWHat F x y ξ k) - x (k + 1) =
              (y k - x (k + 1) + ηHat k • peagWHat F x y ξ k) - η • F (y k) := by
            abel
          rw [hsub, smul_sub, ← hwh, inv_smul_smul₀ hη, peagWHat_succ]
          abel
        rwa [hrew] at hres
    · obtain ⟨hyk, _, hwh⟩ := hstep k
      have hmul : η • (F (y k) + ξ (k + 1)) =
          y k - x (k + 1) + ηHat k • peagWHat F x y ξ k := by
        calc η • (F (y k) + ξ (k + 1))
            = η • peagWHat F x y ξ (k + 1) := rfl
          _ = η • (η⁻¹ • (y k - x (k + 1) + ηHat k • peagWHat F x y ξ k)) := by rw [hwh]
          _ = y k - x (k + 1) + ηHat k • peagWHat F x y ξ k := smul_inv_smul₀ hη _
      have hsub : x (k + 1) =
          y k + ηHat k • peagWHat F x y ξ k - η • (F (y k) + ξ (k + 1)) := by
        rw [hmul]
        abel
      rw [hsub, hyk, sub_smul]
      dsimp only [peagWHat]
      abel

/-- Internal state $(x^k, y^{k-1}, \xi^k)$ carried across steps of `peagIter`. -/
noncomputable def peagIterState (F J : H → H) (η : ℝ) (τ ηHat β : ℕ → ℝ)
    (x₀ ξ₀ : H) : ℕ → H × H × H
  | 0 => (x₀, x₀, ξ₀)
  | k + 1 =>
      let s := peagIterState F J η τ ηHat β x₀ ξ₀ k
      let wh := F s.2.1 + s.2.2
      let yk := s.1 + τ k • (x₀ - s.1) - (ηHat k - β k) • wh
      let xnext := J (yk - η • F yk + ηHat k • wh)
      let xinext := η⁻¹ • (yk - xnext + ηHat k • wh) - F yk
      (xnext, yk, xinext)

/-- Definitional unfolding of `Papers.arxiv_2302_04099.peagIterState`. -/
theorem peagIterState_def (F J : H → H) (η : ℝ) (τ ηHat β : ℕ → ℝ) (x₀ ξ₀ : H) :
    ∀ k : ℕ, peagIterState F J η τ ηHat β x₀ ξ₀ k =
      match k with
      | 0 => (x₀, x₀, ξ₀)
      | m + 1 =>
          let s := peagIterState F J η τ ηHat β x₀ ξ₀ m
          let wh := F s.2.1 + s.2.2
          let yk := s.1 + τ m • (x₀ - s.1) - (ηHat m - β m) • wh
          let xnext := J (yk - η • F yk + ηHat m • wh)
          (xnext, yk, η⁻¹ • (yk - xnext + ηHat m • wh) - F yk) := by
  intro k
  cases k <;> rfl

/-- Base state of `peagIterState`. -/
@[simp, grind =]
theorem peagIterState_zero (F J : H → H) (η : ℝ) (τ ηHat β : ℕ → ℝ) (x₀ ξ₀ : H) :
    peagIterState F J η τ ηHat β x₀ ξ₀ 0 = (x₀, x₀, ξ₀) := by rfl

/-- Step recurrence of `peagIterState`. -/
@[simp, grind =]
theorem peagIterState_succ (F J : H → H) (η : ℝ) (τ ηHat β : ℕ → ℝ) (x₀ ξ₀ : H) (k : ℕ) :
    peagIterState F J η τ ηHat β x₀ ξ₀ (k + 1) =
      let s := peagIterState F J η τ ηHat β x₀ ξ₀ k
      let wh := F s.2.1 + s.2.2
      let yk := s.1 + τ k • (x₀ - s.1) - (ηHat k - β k) • wh
      let xnext := J (yk - η • F yk + ηHat k • wh)
      (xnext, yk, η⁻¹ • (yk - xnext + ηHat k • wh) - F yk) := by rfl

/-- Explicit PEAG iterate generator given a resolvent selection $J : H \to H$ and initial
$(x_0, \xi_0)$, returning $(x^k, y^k, \xi^k)$ at step $k$. -/
noncomputable def peagIter (F J : H → H) (η : ℝ) (τ ηHat β : ℕ → ℝ) (x₀ ξ₀ : H)
    (k : ℕ) : H × H × H :=
  let s := peagIterState F J η τ ηHat β x₀ ξ₀ k
  let yk := s.1 + τ k • (x₀ - s.1) - (ηHat k - β k) • (F s.2.1 + s.2.2)
  (s.1, yk, s.2.2)

/-- Definitional unfolding of `Papers.arxiv_2302_04099.peagIter`. -/
theorem peagIter_def (F J : H → H) (η : ℝ) (τ ηHat β : ℕ → ℝ) (x₀ ξ₀ : H) (k : ℕ) :
    peagIter F J η τ ηHat β x₀ ξ₀ k =
      let s := peagIterState F J η τ ηHat β x₀ ξ₀ k
      (s.1, s.1 + τ k • (x₀ - s.1) - (ηHat k - β k) • (F s.2.1 + s.2.2), s.2.2) := by
  rfl

/-- Initial primal iterate generated by `peagIter` equals `x₀`. -/
@[simp]
theorem peagIter_zero_fst (F J : H → H) (η : ℝ) (τ ηHat β : ℕ → ℝ) (x₀ ξ₀ : H) :
    (peagIter F J η τ ηHat β x₀ ξ₀ 0).1 = x₀ := by rfl

/-- Initial dual iterate generated by `peagIter` equals `ξ₀`. -/
@[simp]
theorem peagIter_zero_snd_snd (F J : H → H) (η : ℝ) (τ ηHat β : ℕ → ℝ) (x₀ ξ₀ : H) :
    (peagIter F J η τ ηHat β x₀ ξ₀ 0).2.2 = ξ₀ := by rfl

private lemma peagIterState_yPrev (F J : H → H) (η : ℝ) (τ ηHat β : ℕ → ℝ) (x₀ ξ₀ : H)
    (k : ℕ) :
    (peagIterState F J η τ ηHat β x₀ ξ₀ k).2.1 =
      peagYPrev (fun m ↦ (peagIter F J η τ ηHat β x₀ ξ₀ m).1)
        (fun m ↦ (peagIter F J η τ ηHat β x₀ ξ₀ m).2.1) k := by
  cases k <;> rfl

/-- Whenever $J(u) \in J_{\eta T}(u)$ for all $u \in H$, $\eta \neq 0$, and $\xi_0 \in T(x_0)$,
the sequence generated by `peagIter` satisfies `IsPEAGSeq`. -/
theorem isPEAGSeq_peagIter {F J : H → H} {T : H → Set H} {η : ℝ} (hη : η ≠ 0)
    (hJ : ∀ u : H, J u ∈ setResolvent T η u) {τ ηHat β : ℕ → ℝ} {x₀ ξ₀ : H}
    (hξ₀ : ξ₀ ∈ T x₀) :
    IsPEAGSeq F T η τ ηHat β
      (fun k ↦ (peagIter F J η τ ηHat β x₀ ξ₀ k).1)
      (fun k ↦ (peagIter F J η τ ηHat β x₀ ξ₀ k).2.1)
      (fun k ↦ (peagIter F J η τ ηHat β x₀ ξ₀ k).2.2) := by
  let x : ℕ → H := fun k ↦ (peagIter F J η τ ηHat β x₀ ξ₀ k).1
  let y : ℕ → H := fun k ↦ (peagIter F J η τ ηHat β x₀ ξ₀ k).2.1
  let ξ : ℕ → H := fun k ↦ (peagIter F J η τ ηHat β x₀ ξ₀ k).2.2
  rw [isPEAGSeq_iff_setResolvent hη]
  refine ⟨hξ₀, fun k ↦ ?_⟩
  have hyPrev : (peagIterState F J η τ ηHat β x₀ ξ₀ k).2.1 = peagYPrev x y k :=
    peagIterState_yPrev F J η τ ηHat β x₀ ξ₀ k
  have hyk : y k = x k + τ k • (x 0 - x k) - (ηHat k - β k) • peagWHat F x y ξ k := by
    change (peagIter F J η τ ηHat β x₀ ξ₀ k).2.1 =
      (peagIter F J η τ ηHat β x₀ ξ₀ k).1 +
        τ k • (x₀ - (peagIter F J η τ ηHat β x₀ ξ₀ k).1) -
        (ηHat k - β k) • (F (peagYPrev x y k) + (peagIter F J η τ ηHat β x₀ ξ₀ k).2.2)
    rw [← hyPrev]
    rfl
  have hxk1 : x (k + 1) = J (y k - η • F (y k) + ηHat k • peagWHat F x y ξ k) := by
    change (peagIterState F J η τ ηHat β x₀ ξ₀ (k + 1)).1 = _
    dsimp only [peagIterState, y, x, ξ, peagWHat]
    rw [← hyPrev]
    rfl
  have hwh1 : peagWHat F x y ξ (k + 1) =
      η⁻¹ • (y k - x (k + 1) + ηHat k • peagWHat F x y ξ k) := by
    rw [peagWHat_succ]
    change F (y k) + (η⁻¹ • (y k - x (k + 1) +
        ηHat k • (F (peagIterState F J η τ ηHat β x₀ ξ₀ k).2.1 +
          (peagIterState F J η τ ηHat β x₀ ξ₀ k).2.2)) - F (y k)) = _
    rw [hyPrev]
    abel
  refine ⟨hyk, ?_, hwh1⟩
  change x (k + 1) ∈ setResolvent T η (y k - η • F (y k) + ηHat k • peagWHat F x y ξ k)
  rw [hxk1]
  exact hJ _

end ModuleSpace

end SequenceAndResolvent

/-! ### PEAG Lyapunov Function, Coefficients, and One-Step Descent -/

section LyapunovAndDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- PEAG Lyapunov potential function
$\hat{\mathcal{V}}_k := a_k \|w^k\|^2 + b_k \langle w^k, x^k - x^0 \rangle +
c_k \|w^k - \hat{w}^k\|^2$. -/
noncomputable def peagPotential (a b c : ℕ → ℝ) (F : H → H) (x y ξ : ℕ → H) (k : ℕ) : ℝ :=
  a k * ‖peagW F x ξ k‖ ^ 2 + b k * ⟪peagW F x ξ k, x k - x 0⟫_ℝ +
    c k * ‖peagW F x ξ k - peagWHat F x y ξ k‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2302_04099.peagPotential`. -/
theorem peagPotential_def (a b c : ℕ → ℝ) (F : H → H) (x y ξ : ℕ → H) :
    peagPotential a b c F x y ξ = fun k ↦
      a k * ‖peagW F x ξ k‖ ^ 2 + b k * ⟪peagW F x ξ k, x k - x 0⟫_ℝ +
        c k * ‖peagW F x ξ k - peagWHat F x y ξ k‖ ^ 2 := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.peagPotential`. -/
@[simp, grind =]
theorem peagPotential_apply (a b c : ℕ → ℝ) (F : H → H) (x y ξ : ℕ → H) (k : ℕ) :
    peagPotential a b c F x y ξ k =
      a k * ‖peagW F x ξ k‖ ^ 2 + b k * ⟪peagW F x ξ k, x k - x 0⟫_ℝ +
        c k * ‖peagW F x ξ k - peagWHat F x y ξ k‖ ^ 2 := by rfl

/-- Linear weight sequence $b_k := b_0 (k + 1)$ in the PEAG potential. -/
noncomputable def peagB (b₀ : ℝ) (k : ℕ) : ℝ := b₀ * ((k : ℝ) + 1)

/-- Definitional unfolding of `Papers.arxiv_2302_04099.peagB`. -/
theorem peagB_def (b₀ : ℝ) : peagB b₀ = fun k : ℕ ↦ b₀ * ((k : ℝ) + 1) := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.peagB`. -/
@[simp, grind =]
theorem peagB_apply (b₀ : ℝ) (k : ℕ) : peagB b₀ k = b₀ * ((k : ℝ) + 1) := by rfl

/-- Recurrence relation $b_{k+1} (1 - \tau_k) = b_k$ for `peagB`. -/
theorem peagB_succ_mul_one_sub_peagTau (b₀ : ℝ) (k : ℕ) :
    peagB b₀ (k + 1) * (1 - peagTau k) = peagB b₀ k := by
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  rw [peagB_apply, peagB_apply, one_sub_peagTau]
  push_cast
  field_simp [h2]
  ring

/-- Nonnegativity of `peagB` when $0 \le b_0$. -/
theorem peagB_nonneg {b₀ : ℝ} (hb₀ : 0 ≤ b₀) (k : ℕ) : 0 ≤ peagB b₀ k := by
  rw [peagB_apply]
  positivity

/-- Residual-norm weight sequence $a_k$ in the PEAG potential. -/
noncomputable def peagA (η ρ b₀ : ℝ) (k : ℕ) : ℝ :=
  peagB b₀ k / 2 *
    (η * ((k : ℝ) + 1) - 4 * ρ * (k : ℝ) + 2 * ρ * ((k : ℝ) - 1) / ((k : ℝ) + 3))

/-- Definitional unfolding of `Papers.arxiv_2302_04099.peagA`. -/
theorem peagA_def (η ρ b₀ : ℝ) :
    peagA η ρ b₀ = fun k : ℕ ↦
      peagB b₀ k / 2 *
        (η * ((k : ℝ) + 1) - 4 * ρ * (k : ℝ) + 2 * ρ * ((k : ℝ) - 1) / ((k : ℝ) + 3)) := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.peagA`. -/
@[simp, grind =]
theorem peagA_apply (η ρ b₀ : ℝ) (k : ℕ) :
    peagA η ρ b₀ k =
      peagB b₀ k / 2 *
        (η * ((k : ℝ) + 1) - 4 * ρ * (k : ℝ) + 2 * ρ * ((k : ℝ) - 1) / ((k : ℝ) + 3)) := by rfl

/-- Initial value `peagA η ρ b₀ 0 = b₀ * (η / 2 - ρ / 3)`. -/
theorem peagA_zero (η ρ b₀ : ℝ) : peagA η ρ b₀ 0 = b₀ * (η / 2 - ρ / 3) := by
  rw [peagA_apply, peagB_apply]
  norm_num
  ring

/-- Past-residual correction weight sequence $c_k$ in the PEAG potential. -/
noncomputable def peagC (M η ρ b₀ : ℝ) (k : ℕ) : ℝ :=
  peagB b₀ k / 2 * (M * η ^ 3 * ((k : ℝ) + 1) + 8 * ρ * ((k : ℝ) + 2) ^ 2 / ((k : ℝ) + 3))

/-- Definitional unfolding of `Papers.arxiv_2302_04099.peagC`. -/
theorem peagC_def (M η ρ b₀ : ℝ) :
    peagC M η ρ b₀ = fun k : ℕ ↦
      peagB b₀ k / 2 *
        (M * η ^ 3 * ((k : ℝ) + 1) + 8 * ρ * ((k : ℝ) + 2) ^ 2 / ((k : ℝ) + 3)) := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.peagC`. -/
@[simp, grind =]
theorem peagC_apply (M η ρ b₀ : ℝ) (k : ℕ) :
    peagC M η ρ b₀ k =
      peagB b₀ k / 2 *
        (M * η ^ 3 * ((k : ℝ) + 1) + 8 * ρ * ((k : ℝ) + 2) ^ 2 / ((k : ℝ) + 3)) := by rfl

/-- Nonnegativity of `peagC` when $0 \le M, \eta, \rho, b_0$. -/
theorem peagC_nonneg {M η ρ b₀ : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hb₀ : 0 ≤ b₀)
    (k : ℕ) : 0 ≤ peagC M η ρ b₀ k := by
  rw [peagC_apply, peagB_apply]
  positivity

private lemma peag_step_diff_inner {F : H → H} {T : H → Set H} {η ρ b₀ : ℝ}
    {x y ξ : ℕ → H} (hseq : IsPEAGSeq F T η peagTau (peagEtaHat η) (peagBeta ρ) x y ξ)
    (k : ℕ) :
    peagB b₀ k * ⟪peagW F x ξ k, x k - x 0⟫_ℝ -
        peagB b₀ (k + 1) * ⟪peagW F x ξ (k + 1), x (k + 1) - x 0⟫_ℝ =
      peagB b₀ k / peagTau k * ⟪peagW F x ξ (k + 1) - peagW F x ξ k, x (k + 1) - x k⟫_ℝ +
        peagB b₀ (k + 1) * η / peagTau k * ⟪peagW F x ξ (k + 1), peagWHat F x y ξ (k + 1)⟫_ℝ -
        peagB b₀ k * η / peagTau k * ⟪peagW F x ξ k, peagWHat F x y ξ (k + 1)⟫_ℝ -
        peagB b₀ (k + 1) * peagBeta ρ k / peagTau k *
          ⟪peagW F x ξ (k + 1) - (1 - peagTau k) • peagW F x ξ k, peagWHat F x y ξ k⟫_ℝ := by
  set w0 := peagW F x ξ k
  set w1 := peagW F x ξ (k + 1)
  set wh0 := peagWHat F x y ξ k
  set wh1 := peagWHat F x y ξ (k + 1)
  set τk := peagTau k
  set βk := peagBeta ρ k
  set bk := peagB b₀ k
  set bk1 := peagB b₀ (k + 1)
  have hx := hseq.x_succ_wHat k
  have hdiff1 : x (k + 1) - x k = -(τk • (x k - x 0)) - η • wh1 + βk • wh0 := by
    rw [hx, show x 0 - x k = -(x k - x 0) by abel, smul_neg]
    abel
  have hdiff2 : (1 - τk) • (x (k + 1) - x k) + τk • (x (k + 1) - x 0) =
      -(η • wh1) + βk • wh0 := by
    have hcomb : (1 - τk) • (x (k + 1) - x k) + τk • (x (k + 1) - x 0) =
        x (k + 1) - x k + τk • (x k - x 0) := by
      rw [sub_smul, one_smul]
      have hsub : -(τk • (x (k + 1) - x k)) + τk • (x (k + 1) - x 0) = τk • (x k - x 0) := by
        rw [← smul_neg, ← smul_add]
        congr 1
        abel
      calc (x (k + 1) - x k) - τk • (x (k + 1) - x k) + τk • (x (k + 1) - x 0)
          = (x (k + 1) - x k) + (-(τk • (x (k + 1) - x k)) + τk • (x (k + 1) - x 0)) := by abel
        _ = (x (k + 1) - x k) + τk • (x k - x 0) := by rw [hsub]
    rw [hcomb, hdiff1]
    abel
  have h1 : ⟪w0, x (k + 1) - x k⟫_ℝ =
      -τk * ⟪w0, x k - x 0⟫_ℝ - η * ⟪w0, wh1⟫_ℝ + βk * ⟪w0, wh0⟫_ℝ := by
    rw [hdiff1, inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right]
    ring
  have h2 : (1 - τk) * ⟪w1, x (k + 1) - x k⟫_ℝ + τk * ⟪w1, x (k + 1) - x 0⟫_ℝ =
      -η * ⟪w1, wh1⟫_ℝ + βk * ⟪w1, wh0⟫_ℝ := by
    calc (1 - τk) * ⟪w1, x (k + 1) - x k⟫_ℝ + τk * ⟪w1, x (k + 1) - x 0⟫_ℝ
        = ⟪w1, (1 - τk) • (x (k + 1) - x k) + τk • (x (k + 1) - x 0)⟫_ℝ := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ = ⟪w1, -(η • wh1) + βk • wh0⟫_ℝ := by rw [hdiff2]
      _ = -η * ⟪w1, wh1⟫_ℝ + βk * ⟪w1, wh0⟫_ℝ := by
          rw [inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right]
          ring
  have hb : bk1 * (1 - τk) = bk := peagB_succ_mul_one_sub_peagTau b₀ k
  have hτ : τk ≠ 0 := (peagTau_pos k).ne'
  rw [inner_sub_left, inner_sub_left, real_inner_smul_left]
  have hmul : τk * (bk * ⟪w0, x k - x 0⟫_ℝ - bk1 * ⟪w1, x (k + 1) - x 0⟫_ℝ) =
      τk * (bk / τk * (⟪w1, x (k + 1) - x k⟫_ℝ - ⟪w0, x (k + 1) - x k⟫_ℝ) +
        bk1 * η / τk * ⟪w1, wh1⟫_ℝ - bk * η / τk * ⟪w0, wh1⟫_ℝ -
        bk1 * βk / τk * (⟪w1, wh0⟫_ℝ - (1 - τk) * ⟪w0, wh0⟫_ℝ)) := by
    field_simp [hτ]
    have hmul' :
        τk * bk * ⟪w0, x k - x 0⟫_ℝ - bk1 * (τk * ⟪w1, x (k + 1) - x 0⟫_ℝ) =
          bk * (⟪w1, x (k + 1) - x k⟫_ℝ - ⟪w0, x (k + 1) - x k⟫_ℝ) +
            bk1 * η * ⟪w1, wh1⟫_ℝ - bk * η * ⟪w0, wh1⟫_ℝ -
            bk1 * βk * ⟪w1, wh0⟫_ℝ + (bk1 * (1 - τk)) * βk * ⟪w0, wh0⟫_ℝ := by
      have h1' : τk * ⟪w0, x k - x 0⟫_ℝ =
          -⟪w0, x (k + 1) - x k⟫_ℝ - η * ⟪w0, wh1⟫_ℝ + βk * ⟪w0, wh0⟫_ℝ := by linarith
      have h2' : τk * ⟪w1, x (k + 1) - x 0⟫_ℝ =
          -(1 - τk) * ⟪w1, x (k + 1) - x k⟫_ℝ - η * ⟪w1, wh1⟫_ℝ + βk * ⟪w1, wh0⟫_ℝ := by
        linarith
      have hbk1' : bk1 * τk = bk1 - bk := by linarith [hb]
      rw [mul_comm τk bk, mul_assoc bk, h1', h2', hb]
      linear_combination -(⟪w1, x (k + 1) - x k⟫_ℝ) * hbk1'
    linarith [hb]
  exact mul_left_cancel₀ hτ hmul

private lemma norm_add_sq_le_two_mul_norm_sq {u v : H} :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have hnn : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at hnn
  rw [norm_add_sq_real]
  linarith

private lemma peag_lipschitz_bound {F : H → H} {T : H → Set H} {L : NNReal} {η ρ ω : ℝ}
    {x y ξ : ℕ → H} (hF : LipschitzWith L F) (hω : 0 ≤ 1 + ω)
    (hseq : IsPEAGSeq F T η peagTau (peagEtaHat η) (peagBeta ρ) x y ξ) (k : ℕ) :
    0 ≤ (2 * (1 + ω) * (L : ℝ) ^ 2) *
        ‖η • peagWHat F x y ξ (k + 1) - peagEtaHat η k • peagW F x ξ k‖ ^ 2 +
      (2 * (1 + ω) * (L : ℝ) ^ 2) * peagEtaHat η k ^ 2 *
        ‖peagW F x ξ k - peagWHat F x y ξ k‖ ^ 2 -
      (1 + ω) * ‖peagW F x ξ (k + 1) - peagWHat F x y ξ (k + 1)‖ ^ 2 := by
  set w0 := peagW F x ξ k
  set w1 := peagW F x ξ (k + 1)
  set wh0 := peagWHat F x y ξ k
  set wh1 := peagWHat F x y ξ (k + 1)
  set ηHatk := peagEtaHat η k
  have hwdiff : w1 - wh1 = F (x (k + 1)) - F (y k) := by
    simp only [w1, wh1, peagW_apply, peagWHat_succ]
    abel
  have hxy : x (k + 1) - y k = -(η • wh1 - ηHatk • wh0) := by
    rw [hseq.x_succ_wHat k, hseq.y_eq_wHat k, sub_smul]
    abel
  have hlip : ‖w1 - wh1‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖η • wh1 - ηHatk • wh0‖ ^ 2 := by
    rw [hwdiff, ← norm_neg (η • wh1 - ηHatk • wh0), ← hxy]
    have hd : ‖F (x (k + 1)) - F (y k)‖ ≤ (L : ℝ) * ‖x (k + 1) - y k‖ := by
      simpa [dist_eq_norm] using hF.dist_le_mul (x (k + 1)) (y k)
    have hmul : ‖F (x (k + 1)) - F (y k)‖ ^ 2 ≤ ((L : ℝ) * ‖x (k + 1) - y k‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hd 2
    linarith [show ((L : ℝ) * ‖x (k + 1) - y k‖) ^ 2 = (L : ℝ) ^ 2 * ‖x (k + 1) - y k‖ ^ 2 by ring]
  have hsplit : η • wh1 - ηHatk • wh0 = (η • wh1 - ηHatk • w0) + ηHatk • (w0 - wh0) := by
    rw [smul_sub]
    abel
  have htri : ‖η • wh1 - ηHatk • wh0‖ ^ 2 ≤
      2 * ‖η • wh1 - ηHatk • w0‖ ^ 2 + 2 * ηHatk ^ 2 * ‖w0 - wh0‖ ^ 2 := by
    calc ‖η • wh1 - ηHatk • wh0‖ ^ 2
        = ‖(η • wh1 - ηHatk • w0) + ηHatk • (w0 - wh0)‖ ^ 2 := by rw [hsplit]
      _ ≤ 2 * ‖η • wh1 - ηHatk • w0‖ ^ 2 + 2 * ‖ηHatk • (w0 - wh0)‖ ^ 2 :=
          norm_add_sq_le_two_mul_norm_sq
      _ = 2 * ‖η • wh1 - ηHatk • w0‖ ^ 2 + 2 * ηHatk ^ 2 * ‖w0 - wh0‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          ring
  have hLsq : 0 ≤ (L : ℝ) ^ 2 := sq_nonneg _
  have hcomb : ‖w1 - wh1‖ ^ 2 ≤
      2 * (L : ℝ) ^ 2 * ‖η • wh1 - ηHatk • w0‖ ^ 2 +
        2 * (L : ℝ) ^ 2 * ηHatk ^ 2 * ‖w0 - wh0‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left htri hLsq]
  have hmult := mul_le_mul_of_nonneg_left hcomb hω
  linarith

private lemma peag_potential_diff_eq {F : H → H} {T : H → Set H} {η ρ ω b₀ M : ℝ}
    {x y ξ : ℕ → H} (hseq : IsPEAGSeq F T η peagTau (peagEtaHat η) (peagBeta ρ) x y ξ)
    (k : ℕ) :
    (peagPotential (peagA η ρ b₀) (peagB b₀) (peagC M η ρ b₀) F x y ξ k -
        peagPotential (peagA η ρ b₀) (peagB b₀) (peagC M η ρ b₀) F x y ξ (k + 1)) -
      (η * (1 - M * η ^ 2) * peagB b₀ (k + 1) / (2 * peagTau k) *
          ‖peagWHat F x y ξ (k + 1) - (1 - peagTau k) • peagW F x ξ k‖ ^ 2 +
        2 * ρ * peagB b₀ (k + 1) * ((k : ℝ) + 2) / (((k : ℝ) + 3) * ((k : ℝ) + 4)) *
          ‖peagW F x ξ (k + 1)‖ ^ 2 +
        peagB b₀ (k + 1) * ((k : ℝ) + 2) / 2 *
          (ω * η - M * η ^ 3 - 8 * ρ * ((k : ℝ) + 3) ^ 2 / (((k : ℝ) + 2) * ((k : ℝ) + 4))) *
          ‖peagW F x ξ (k + 1) - peagWHat F x y ξ (k + 1)‖ ^ 2) =
      peagB b₀ k / peagTau k *
          (⟪peagW F x ξ (k + 1) - peagW F x ξ k, x (k + 1) - x k⟫_ℝ +
            ρ * ‖peagW F x ξ (k + 1) - peagW F x ξ k‖ ^ 2) +
        peagB b₀ (k + 1) * peagBeta ρ k / peagTau k *
          ‖(1 / 2 : ℝ) • (peagW F x ξ (k + 1) - (1 - peagTau k) • peagW F x ξ k) -
            (peagWHat F x y ξ k - peagW F x ξ k)‖ ^ 2 +
        η * peagB b₀ (k + 1) / (2 * peagTau k) *
          (M * ‖η • peagWHat F x y ξ (k + 1) - peagEtaHat η k • peagW F x ξ k‖ ^ 2 +
            M * peagEtaHat η k ^ 2 * ‖peagW F x ξ k - peagWHat F x y ξ k‖ ^ 2 -
            (1 + ω) * ‖peagW F x ξ (k + 1) - peagWHat F x y ξ (k + 1)‖ ^ 2) := by
  set w0 := peagW F x ξ k
  set w1 := peagW F x ξ (k + 1)
  set wh0 := peagWHat F x y ξ k
  set wh1 := peagWHat F x y ξ (k + 1)
  have hinner := peag_step_diff_inner (b₀ := b₀) hseq k
  dsimp only [peagPotential]
  have hrew : peagA η ρ b₀ k * ‖w0‖ ^ 2 + peagB b₀ k * ⟪w0, x k - x 0⟫_ℝ +
        peagC M η ρ b₀ k * ‖w0 - wh0‖ ^ 2 -
      (peagA η ρ b₀ (k + 1) * ‖w1‖ ^ 2 + peagB b₀ (k + 1) * ⟪w1, x (k + 1) - x 0⟫_ℝ +
        peagC M η ρ b₀ (k + 1) * ‖w1 - wh1‖ ^ 2) =
      peagA η ρ b₀ k * ‖w0‖ ^ 2 - peagA η ρ b₀ (k + 1) * ‖w1‖ ^ 2 +
        peagC M η ρ b₀ k * ‖w0 - wh0‖ ^ 2 - peagC M η ρ b₀ (k + 1) * ‖w1 - wh1‖ ^ 2 +
        (peagB b₀ k * ⟪w0, x k - x 0⟫_ℝ - peagB b₀ (k + 1) * ⟪w1, x (k + 1) - x 0⟫_ℝ) := by
    ring
  rw [hrew, hinner]
  set X := peagB b₀ k / peagTau k * ⟪w1 - w0, x (k + 1) - x k⟫_ℝ
  have hX : peagB b₀ k / peagTau k *
        (⟪w1 - w0, x (k + 1) - x k⟫_ℝ + ρ * ‖w1 - w0‖ ^ 2) =
      X + peagB b₀ k / peagTau k * ρ * ‖w1 - w0‖ ^ 2 := by
    dsimp only [X]
    ring
  rw [hX]
  simp only [peagA_apply, peagB_apply, peagC_apply, peagTau_apply, peagBeta_apply, peagEtaHat_apply]
  have h1s : ‖w1 - wh1‖ ^ 2 = ‖w1‖ ^ 2 - 2 * ⟪w1, wh1⟫_ℝ + ‖wh1‖ ^ 2 := norm_sub_sq_real w1 wh1
  have h0s : ‖w0 - wh0‖ ^ 2 = ‖w0‖ ^ 2 - 2 * ⟪w0, wh0⟫_ℝ + ‖wh0‖ ^ 2 := norm_sub_sq_real w0 wh0
  have h10s : ‖w1 - w0‖ ^ 2 = ‖w1‖ ^ 2 - 2 * ⟪w1, w0⟫_ℝ + ‖w0‖ ^ 2 := norm_sub_sq_real w1 w0
  have hwh1w0 : ‖wh1 - (1 - 1 / ((k : ℝ) + 2)) • w0‖ ^ 2 =
      ‖wh1‖ ^ 2 - 2 * (1 - 1 / ((k : ℝ) + 2)) * ⟪wh1, w0⟫_ℝ +
        (1 - 1 / ((k : ℝ) + 2)) ^ 2 * ‖w0‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hlipN : ‖η • wh1 - ((1 - 1 / ((k : ℝ) + 2)) * η) • w0‖ ^ 2 =
      η ^ 2 * ‖wh1‖ ^ 2 - 2 * η * ((1 - 1 / ((k : ℝ) + 2)) * η) * ⟪wh1, w0⟫_ℝ +
        ((1 - 1 / ((k : ℝ) + 2)) * η) ^ 2 * ‖w0‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have hY :
      ‖(1 / 2 : ℝ) • (w1 - (1 - 1 / ((k : ℝ) + 2)) • w0) - (wh0 - w0)‖ ^ 2 =
        (1 / 4 : ℝ) * (‖w1‖ ^ 2 - 2 * (1 - 1 / ((k : ℝ) + 2)) * ⟪w1, w0⟫_ℝ +
          (1 - 1 / ((k : ℝ) + 2)) ^ 2 * ‖w0‖ ^ 2) -
          (⟪w1, wh0⟫_ℝ - ⟪w1, w0⟫_ℝ - (1 - 1 / ((k : ℝ) + 2)) * ⟪w0, wh0⟫_ℝ +
            (1 - 1 / ((k : ℝ) + 2)) * ‖w0‖ ^ 2) +
          (‖wh0‖ ^ 2 - 2 * ⟪wh0, w0⟫_ℝ + ‖w0‖ ^ 2) := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      mul_pow, norm_sub_sq_real, real_inner_smul_left, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have h1c : ⟪w1 - (1 - 1 / ((k : ℝ) + 2)) • w0, wh0⟫_ℝ =
      ⟪w1, wh0⟫_ℝ - (1 - 1 / ((k : ℝ) + 2)) * ⟪w0, wh0⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left]
  have hcomm1 : ⟪wh1, w0⟫_ℝ = ⟪w0, wh1⟫_ℝ := real_inner_comm w0 wh1
  have hcomm2 : ⟪wh0, w0⟫_ℝ = ⟪w0, wh0⟫_ℝ := real_inner_comm w0 wh0
  have hcomm3 : ⟪w1, w0⟫_ℝ = ⟪w0, w1⟫_ℝ := real_inner_comm w0 w1
  rw [h1s, h0s, h10s, hwh1w0, hlipN, hY, h1c, hcomm1, hcomm2, hcomm3]
  have h1pos : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2pos : (k : ℝ) + 2 ≠ 0 := by positivity
  have h3pos : (k : ℝ) + 3 ≠ 0 := by positivity
  have h4pos : (k : ℝ) + 4 ≠ 0 := by positivity
  have h1τ : 1 + 1 / ((k : ℝ) + 2) ≠ 0 := by positivity
  push_cast
  field_simp [h1pos, h2pos, h3pos, h4pos, h1τ]
  ring

/-- General one-step PEAG Lyapunov descent inequality (`\eqref{eq:cPEAG_proof3_b}`). -/
theorem peagPotential_sub_succ_ge {F : H → H} {T : H → Set H} {L : NNReal} {ρ η ω b₀ : ℝ}
    {x y ξ : ℕ → H} (hF : LipschitzWith L F)
    (hFT : IsSetCohypomonotone ρ (opAdd (ofFun F) T)) (hρ : 0 ≤ ρ) (hη : 0 < η)
    (hω : 0 < ω) (hb₀ : 0 < b₀)
    (hseq : IsPEAGSeq F T η peagTau (peagEtaHat η) (peagBeta ρ) x y ξ) (k : ℕ) :
    η * (1 - 2 * (1 + ω) * (L : ℝ) ^ 2 * η ^ 2) * peagB b₀ (k + 1) / (2 * peagTau k) *
        ‖peagWHat F x y ξ (k + 1) - (1 - peagTau k) • peagW F x ξ k‖ ^ 2 +
      2 * ρ * peagB b₀ (k + 1) * ((k : ℝ) + 2) / (((k : ℝ) + 3) * ((k : ℝ) + 4)) *
        ‖peagW F x ξ (k + 1)‖ ^ 2 +
      peagB b₀ (k + 1) * ((k : ℝ) + 2) / 2 *
        (ω * η - 2 * (1 + ω) * (L : ℝ) ^ 2 * η ^ 3 -
          8 * ρ * ((k : ℝ) + 3) ^ 2 / (((k : ℝ) + 2) * ((k : ℝ) + 4))) *
        ‖peagW F x ξ (k + 1) - peagWHat F x y ξ (k + 1)‖ ^ 2 ≤
      peagPotential (peagA η ρ b₀) (peagB b₀)
          (peagC (2 * (1 + ω) * (L : ℝ) ^ 2) η ρ b₀) F x y ξ k -
        peagPotential (peagA η ρ b₀) (peagB b₀)
          (peagC (2 * (1 + ω) * (L : ℝ) ^ 2) η ρ b₀) F x y ξ (k + 1) := by
  set M := 2 * (1 + ω) * (L : ℝ) ^ 2
  have hid := peag_potential_diff_eq (b₀ := b₀) (M := M) (ω := ω) hseq k
  have hcohypo : 0 ≤ ⟪peagW F x ξ (k + 1) - peagW F x ξ k, x (k + 1) - x k⟫_ℝ +
      ρ * ‖peagW F x ξ (k + 1) - peagW F x ξ k‖ ^ 2 := by
    have hin := (isSetCohypomonotone_iff.mp hFT) (hseq.w_mem (k + 1)) (hseq.w_mem k)
    linarith
  have hI1 : 0 ≤ peagB b₀ k / peagTau k *
      (⟪peagW F x ξ (k + 1) - peagW F x ξ k, x (k + 1) - x k⟫_ℝ +
        ρ * ‖peagW F x ξ (k + 1) - peagW F x ξ k‖ ^ 2) :=
    mul_nonneg (div_nonneg (peagB_nonneg hb₀.le k) (peagTau_pos k).le) hcohypo
  have hI2 : 0 ≤ peagB b₀ (k + 1) * peagBeta ρ k / peagTau k *
      ‖(1 / 2 : ℝ) • (peagW F x ξ (k + 1) - (1 - peagTau k) • peagW F x ξ k) -
        (peagWHat F x y ξ k - peagW F x ξ k)‖ ^ 2 :=
    mul_nonneg
      (div_nonneg (mul_nonneg (peagB_nonneg hb₀.le (k + 1)) (peagBeta_nonneg hρ k))
        (peagTau_pos k).le)
      (sq_nonneg _)
  have hlip := peag_lipschitz_bound hF (by linarith : 0 ≤ 1 + ω) hseq k
  have hI3 : 0 ≤ η * peagB b₀ (k + 1) / (2 * peagTau k) *
      (M * ‖η • peagWHat F x y ξ (k + 1) - peagEtaHat η k • peagW F x ξ k‖ ^ 2 +
        M * peagEtaHat η k ^ 2 * ‖peagW F x ξ k - peagWHat F x y ξ k‖ ^ 2 -
        (1 + ω) * ‖peagW F x ξ (k + 1) - peagWHat F x y ξ (k + 1)‖ ^ 2) :=
    mul_nonneg
      (div_nonneg (mul_nonneg hη.le (peagB_nonneg hb₀.le (k + 1)))
        (mul_nonneg (by norm_num) (peagTau_pos k).le))
      hlip
  linarith

private lemma peag_eight_sq_div_le_nine (ρ : ℝ) (hρ : 0 ≤ ρ) (k : ℕ) :
    8 * ρ * ((k : ℝ) + 3) ^ 2 / (((k : ℝ) + 2) * ((k : ℝ) + 4)) ≤ 9 * ρ := by
  have hden : 0 < ((k : ℝ) + 2) * ((k : ℝ) + 4) := by positivity
  rw [div_le_iff₀ hden]
  have hid : 9 * ρ * (((k : ℝ) + 2) * ((k : ℝ) + 4)) - 8 * ρ * ((k : ℝ) + 3) ^ 2 =
      ρ * ((k : ℝ) * ((k : ℝ) + 6)) := by ring
  have hnn : 0 ≤ ρ * ((k : ℝ) * ((k : ℝ) + 6)) := by positivity
  linarith

/-- Monotonicity of the PEAG Lyapunov potential along any `IsPEAGSeq` trajectory under the
stepsize conditions. -/
theorem peagPotential_succ_le {F : H → H} {T : H → Set H} {L : NNReal} {ρ η ω b₀ : ℝ}
    {x y ξ : ℕ → H} (hF : LipschitzWith L F)
    (hFT : IsSetCohypomonotone ρ (opAdd (ofFun F) T)) (hρ : 0 ≤ ρ) (hη : 0 < η)
    (hω : 0 < ω) (hb₀ : 0 < b₀)
    (hcond1 : 2 * (1 + ω) * (L : ℝ) ^ 2 * η ^ 2 ≤ 1)
    (hcond2 : 2 * (1 + ω) * (L : ℝ) ^ 2 * η ^ 3 + 9 * ρ ≤ ω * η)
    (hseq : IsPEAGSeq F T η peagTau (peagEtaHat η) (peagBeta ρ) x y ξ) (k : ℕ) :
    peagPotential (peagA η ρ b₀) (peagB b₀)
        (peagC (2 * (1 + ω) * (L : ℝ) ^ 2) η ρ b₀) F x y ξ (k + 1) ≤
      peagPotential (peagA η ρ b₀) (peagB b₀)
        (peagC (2 * (1 + ω) * (L : ℝ) ^ 2) η ρ b₀) F x y ξ k := by
  have hge := peagPotential_sub_succ_ge hF hFT hρ hη hω hb₀ hseq k
  have h1 : 0 ≤ η * (1 - 2 * (1 + ω) * (L : ℝ) ^ 2 * η ^ 2) * peagB b₀ (k + 1) /
      (2 * peagTau k) * ‖peagWHat F x y ξ (k + 1) - (1 - peagTau k) • peagW F x ξ k‖ ^ 2 := by
    have h1a : 0 ≤ 1 - 2 * (1 + ω) * (L : ℝ) ^ 2 * η ^ 2 := sub_nonneg.mpr hcond1
    have hb1 : 0 ≤ peagB b₀ (k + 1) := peagB_nonneg hb₀.le (k + 1)
    have hτ : 0 < peagTau k := peagTau_pos k
    positivity
  have h2 : 0 ≤ 2 * ρ * peagB b₀ (k + 1) * ((k : ℝ) + 2) / (((k : ℝ) + 3) * ((k : ℝ) + 4)) *
      ‖peagW F x ξ (k + 1)‖ ^ 2 := by
    have hb1 : 0 ≤ peagB b₀ (k + 1) := peagB_nonneg hb₀.le (k + 1)
    positivity
  have h3 : 0 ≤ peagB b₀ (k + 1) * ((k : ℝ) + 2) / 2 *
      (ω * η - 2 * (1 + ω) * (L : ℝ) ^ 2 * η ^ 3 -
        8 * ρ * ((k : ℝ) + 3) ^ 2 / (((k : ℝ) + 2) * ((k : ℝ) + 4))) *
      ‖peagW F x ξ (k + 1) - peagWHat F x y ξ (k + 1)‖ ^ 2 := by
    have hb1 : 0 ≤ peagB b₀ (k + 1) := peagB_nonneg hb₀.le (k + 1)
    have hcoeff : 0 ≤ ω * η - 2 * (1 + ω) * (L : ℝ) ^ 2 * η ^ 3 -
        8 * ρ * ((k : ℝ) + 3) ^ 2 / (((k : ℝ) + 2) * ((k : ℝ) + 4)) := by
      linarith [peag_eight_sq_div_le_nine ρ hρ k]
    positivity
  linarith

/-- Telescoping upper bound $\hat{\mathcal{V}}_k \le \hat{\mathcal{V}}_0$ for all
$k \in \mathbb{N}$. -/
theorem peagPotential_le_zero {F : H → H} {T : H → Set H} {L : NNReal} {ρ η ω b₀ : ℝ}
    {x y ξ : ℕ → H} (hF : LipschitzWith L F)
    (hFT : IsSetCohypomonotone ρ (opAdd (ofFun F) T)) (hρ : 0 ≤ ρ) (hη : 0 < η)
    (hω : 0 < ω) (hb₀ : 0 < b₀)
    (hcond1 : 2 * (1 + ω) * (L : ℝ) ^ 2 * η ^ 2 ≤ 1)
    (hcond2 : 2 * (1 + ω) * (L : ℝ) ^ 2 * η ^ 3 + 9 * ρ ≤ ω * η)
    (hseq : IsPEAGSeq F T η peagTau (peagEtaHat η) (peagBeta ρ) x y ξ) (k : ℕ) :
    peagPotential (peagA η ρ b₀) (peagB b₀)
        (peagC (2 * (1 + ω) * (L : ℝ) ^ 2) η ρ b₀) F x y ξ k ≤
      peagPotential (peagA η ρ b₀) (peagB b₀)
        (peagC (2 * (1 + ω) * (L : ℝ) ^ 2) η ρ b₀) F x y ξ 0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact (peagPotential_succ_le hF hFT hρ hη hω hb₀ hcond1 hcond2 hseq k).trans ih

/-- Initial value $\hat{\mathcal{V}}_0 = b_0 (\eta / 2 - \rho / 3) \|F x^0 + \xi^0\|^2$. -/
theorem peagPotential_zero_eq (M η ρ b₀ : ℝ) (F : H → H) (x y ξ : ℕ → H) :
    peagPotential (peagA η ρ b₀) (peagB b₀) (peagC M η ρ b₀) F x y ξ 0 =
      b₀ * (η / 2 - ρ / 3) * ‖F (x 0) + ξ 0‖ ^ 2 := by
  rw [peagPotential_apply, peagA_zero, peagWHat_zero, sub_self, inner_zero_right,
    mul_zero, add_zero, sub_self, norm_zero, peagW_apply]
  ring

/-- Exact algebraic remainder in the lower bound for `peagA`:
$a_k - \rho b_k - \frac{(\eta - 4\rho)b_k^2}{4 b_0} - \frac{b_0(\eta - 4\rho)(k+1)^2}{4} =
\frac{2 b_0 \rho (k+1)^2}{k+3}$. -/
theorem peagA_lower_identity {η ρ b₀ : ℝ} (hb₀ : b₀ ≠ 0) (k : ℕ) :
    peagA η ρ b₀ k - peagB b₀ k * ρ - (η - 4 * ρ) * (peagB b₀ k) ^ 2 / (4 * b₀) -
        b₀ * (η - 4 * ρ) * ((k : ℝ) + 1) ^ 2 / 4 =
      2 * b₀ * ρ * ((k : ℝ) + 1) ^ 2 / ((k : ℝ) + 3) := by
  have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
  rw [peagA_apply, peagB_apply]
  field_simp [hb₀, h3]
  ring

/-- Quadratic lower bound on the PEAG Lyapunov potential $\hat{\mathcal{V}}_k$. -/
theorem peagPotential_lower_bound {F : H → H} {T : H → Set H} {M η ρ b₀ : ℝ}
    {x y ξ : ℕ → H} {xStar : H}
    (hFT : IsSetCohypomonotone ρ (opAdd (ofFun F) T)) (hρ : 0 ≤ ρ) (hηρ : 4 * ρ < η)
    (hb₀ : 0 < b₀) (hM : 0 ≤ M) (hxStar : xStar ∈ zeroSet (opAdd (ofFun F) T))
    (hseq : IsPEAGSeq F T η peagTau (peagEtaHat η) (peagBeta ρ) x y ξ) (k : ℕ) :
    b₀ * (η - 4 * ρ) * ((k : ℝ) + 1) ^ 2 / 4 * ‖peagW F x ξ k‖ ^ 2 -
        b₀ / (η - 4 * ρ) * ‖x 0 - xStar‖ ^ 2 ≤
      peagPotential (peagA η ρ b₀) (peagB b₀) (peagC M η ρ b₀) F x y ξ k := by
  set wk := peagW F x ξ k
  set bk := peagB b₀ k
  have hgap : 0 < η - 4 * ρ := sub_pos.mpr hηρ
  have hη : 0 < η := by linarith
  have hwm : -ρ * ‖wk‖ ^ 2 ≤ ⟪wk, x k - xStar⟫_ℝ :=
    hFT.isWeakMintyAt hxStar (hseq.w_mem k)
  have hbk_nn : 0 ≤ bk := peagB_nonneg hb₀.le k
  have hminty : -bk * ρ * ‖wk‖ ^ 2 ≤ bk * ⟪wk, x k - xStar⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hwm hbk_nn
    linarith
  have hyoung_sq : 0 ≤ ‖((η - 4 * ρ) * bk / (2 * b₀)) • wk + (xStar - x 0)‖ ^ 2 :=
    sq_nonneg _
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left] at hyoung_sq
  have hyoung : -((η - 4 * ρ) * bk ^ 2 / (4 * b₀)) * ‖wk‖ ^ 2 -
      b₀ / (η - 4 * ρ) * ‖x 0 - xStar‖ ^ 2 ≤ bk * ⟪wk, xStar - x 0⟫_ℝ := by
    have hmult := mul_le_mul_of_nonneg_left hyoung_sq (div_nonneg hb₀.le hgap.le)
    rw [norm_sub_rev xStar (x 0)] at hmult
    have hsimp : b₀ / (η - 4 * ρ) *
          (((η - 4 * ρ) * bk / (2 * b₀)) ^ 2 * ‖wk‖ ^ 2 +
            2 * (((η - 4 * ρ) * bk / (2 * b₀)) * ⟪wk, xStar - x 0⟫_ℝ) +
            ‖x 0 - xStar‖ ^ 2) =
        (η - 4 * ρ) * bk ^ 2 / (4 * b₀) * ‖wk‖ ^ 2 +
          bk * ⟪wk, xStar - x 0⟫_ℝ +
          b₀ / (η - 4 * ρ) * ‖x 0 - xStar‖ ^ 2 := by
      field_simp [hb₀.ne', hgap.ne']
      ring
    linarith
  have hsplit : ⟪wk, x k - x 0⟫_ℝ = ⟪wk, x k - xStar⟫_ℝ + ⟪wk, xStar - x 0⟫_ℝ := by
    rw [← inner_add_right, sub_add_sub_cancel]
  have hC : 0 ≤ peagC M η ρ b₀ k * ‖wk - peagWHat F x y ξ k‖ ^ 2 :=
    mul_nonneg (peagC_nonneg hM hη.le hρ hb₀.le k) (sq_nonneg _)
  have hrem : 0 ≤ 2 * b₀ * ρ * ((k : ℝ) + 1) ^ 2 / ((k : ℝ) + 3) := by positivity
  have ha := peagA_lower_identity (η := η) (ρ := ρ) hb₀.ne' k
  rw [peagPotential_apply]
  have hinner_eq : bk * ⟪wk, x k - x 0⟫_ℝ =
      bk * ⟪wk, x k - xStar⟫_ℝ + bk * ⟪wk, xStar - x 0⟫_ℝ := by
    rw [hsplit, mul_add]
  nlinarith [norm_nonneg wk]

end LyapunovAndDescent

/-! ### Verification of Parameter Choice and Convergence Rate -/

section Convergence

/-- With $\omega = 13/4$ and $\eta = \mathrm{peagEta}(L)$, $2(1+\omega) L^2 \eta^2 = 1$ for
$L > 0$. -/
theorem peagEta_sq_cond {L : ℝ} (hL : 0 < L) :
    2 * (1 + (13 / 4 : ℝ)) * L ^ 2 * (peagEta L) ^ 2 = 1 := by
  rw [peagEta_def, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 17)]
  field_simp [hL.ne']
  norm_num

/-- Under $2 \sqrt{34}\, L \rho < 1$ with $L > 0$, the PEAG stepsize satisfies
$4 \rho < \mathrm{peagEta}(L)$. -/
theorem four_mul_lt_peagEta {L ρ : ℝ} (hL : 0 < L) (hLρ : 2 * Real.sqrt 34 * L * ρ < 1) :
    4 * ρ < peagEta L := by
  have hsqrt : Real.sqrt (2 / 17) * Real.sqrt 34 = 2 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 17),
      show (2 / 17 : ℝ) * 34 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs34 : 0 < Real.sqrt 34 := Real.sqrt_pos.mpr (by norm_num)
  have hmul : 4 * L * ρ * Real.sqrt 34 < Real.sqrt (2 / 17) * Real.sqrt 34 := by
    calc 4 * L * ρ * Real.sqrt 34
        = 2 * (2 * Real.sqrt 34 * L * ρ) := by ring
      _ < 2 * 1 := by linarith
      _ = Real.sqrt (2 / 17) * Real.sqrt 34 := by rw [mul_one, hsqrt]
  have h1 : 4 * L * ρ < Real.sqrt (2 / 17) := lt_of_mul_lt_mul_right hmul hs34.le
  rw [peagEta_def]
  calc 4 * ρ = L⁻¹ * (4 * L * ρ) := by field_simp [hL.ne']
    _ < L⁻¹ * Real.sqrt (2 / 17) := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hL)

/-- Under $2 \sqrt{34}\, L \rho < 1$ with $L > 0$, $\omega = 13/4$ and $\eta = \mathrm{peagEta}(L)$
satisfy $2(1+\omega)L^2\eta^3 + 9\rho \le \omega\eta$. -/
theorem peagEta_omega_cond {L ρ : ℝ} (hL : 0 < L) (hLρ : 2 * Real.sqrt 34 * L * ρ < 1) :
    2 * (1 + (13 / 4 : ℝ)) * L ^ 2 * (peagEta L) ^ 3 + 9 * ρ ≤ (13 / 4 : ℝ) * peagEta L := by
  have hsq := peagEta_sq_cond hL
  have hlt := four_mul_lt_peagEta hL hLρ
  have hcube : 2 * (1 + (13 / 4 : ℝ)) * L ^ 2 * (peagEta L) ^ 3 = peagEta L := by
    calc 2 * (1 + (13 / 4 : ℝ)) * L ^ 2 * (peagEta L) ^ 3
        = (2 * (1 + (13 / 4 : ℝ)) * L ^ 2 * (peagEta L) ^ 2) * peagEta L := by ring
      _ = 1 * peagEta L := by rw [hsq]
      _ = peagEta L := one_mul _
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **PEAG $O(1/k)$ last-iterate residual convergence rate**: for $L$-Lipschitz $F$,
$\rho$-co-hypomonotone $F + T$ with $2\sqrt{34}\, L\rho < 1$ and $\rho \ge 0$, any PEAG sequence
generated with $\eta = L^{-1}\sqrt{2/17}$, $\tau_k = (k+2)^{-1}$,
$\hat{\eta}_k = (1-\tau_k)\eta$, and $\beta_k = 4\rho(1-\tau_k)/(1+\tau_k)$ satisfies the
$O(1/(k+1)^2)$ squared-residual decay bound relative to any $x^\star \in \mathrm{zer}(F + T)$. -/
theorem peag_convergence {F : H → H} {T : H → Set H} {L : NNReal} {ρ : ℝ} {x y ξ : ℕ → H}
    {xStar : H} (hF : LipschitzWith L F) (hL : 0 < (L : ℝ))
    (hFT : IsSetCohypomonotone ρ (opAdd (ofFun F) T)) (hρ : 0 ≤ ρ)
    (hLρ : 2 * Real.sqrt 34 * (L : ℝ) * ρ < 1)
    (hxStar : xStar ∈ zeroSet (opAdd (ofFun F) T))
    (hseq : IsPEAGSeq F T (peagEta (L : ℝ)) peagTau (peagEtaHat (peagEta (L : ℝ)))
      (peagBeta ρ) x y ξ)
    (k : ℕ) :
    ‖F (x k) + ξ k‖ ^ 2 ≤
      (1 / ((k : ℝ) + 1) ^ 2) *
        (4 / (peagEta (L : ℝ) - 4 * ρ) ^ 2 * ‖x 0 - xStar‖ ^ 2 +
          2 * (3 * peagEta (L : ℝ) - 2 * ρ) / (3 * (peagEta (L : ℝ) - 4 * ρ)) *
            ‖F (x 0) + ξ 0‖ ^ 2) := by
  set η := peagEta (L : ℝ)
  set ω : ℝ := 13 / 4
  set M : ℝ := 2 * (1 + ω) * (L : ℝ) ^ 2
  have hη : 0 < η := peagEta_pos hL
  have hω : 0 < ω := by norm_num
  have hM : 0 ≤ M := by positivity
  have hηρ : 4 * ρ < η := four_mul_lt_peagEta hL hLρ
  have hgap : 0 < η - 4 * ρ := sub_pos.mpr hηρ
  have hcond1 : M * η ^ 2 ≤ 1 := (peagEta_sq_cond hL).le
  have hcond2 : M * η ^ 3 + 9 * ρ ≤ ω * η := peagEta_omega_cond hL hLρ
  have hle0 := peagPotential_le_zero (b₀ := 1) hF hFT hρ hη hω zero_lt_one hcond1 hcond2 hseq k
  have h0eq := peagPotential_zero_eq M η ρ 1 F x y ξ
  have hlb := peagPotential_lower_bound (M := M) (b₀ := 1) hFT hρ hηρ zero_lt_one hM hxStar hseq k
  have hcomb : (η - 4 * ρ) * ((k : ℝ) + 1) ^ 2 / 4 * ‖F (x k) + ξ k‖ ^ 2 ≤
      1 / (η - 4 * ρ) * ‖x 0 - xStar‖ ^ 2 + (η / 2 - ρ / 3) * ‖F (x 0) + ξ 0‖ ^ 2 := by
    have htmp : 1 * (η - 4 * ρ) * ((k : ℝ) + 1) ^ 2 / 4 * ‖peagW F x ξ k‖ ^ 2 -
        1 / (η - 4 * ρ) * ‖x 0 - xStar‖ ^ 2 ≤
        1 * (η / 2 - ρ / 3) * ‖F (x 0) + ξ 0‖ ^ 2 := by
      linarith [hlb, hle0, h0eq]
    rw [peagW_apply] at htmp
    linarith
  have hden : 0 < (η - 4 * ρ) * ((k : ℝ) + 1) ^ 2 / 4 := by positivity
  have hdiv : ‖F (x k) + ξ k‖ ^ 2 ≤
      (1 / (η - 4 * ρ) * ‖x 0 - xStar‖ ^ 2 + (η / 2 - ρ / 3) * ‖F (x 0) + ξ 0‖ ^ 2) /
        ((η - 4 * ρ) * ((k : ℝ) + 1) ^ 2 / 4) :=
    (le_div_iff₀ hden).mpr (by linarith)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have heq_rhs :
      (1 / (η - 4 * ρ) * ‖x 0 - xStar‖ ^ 2 + (η / 2 - ρ / 3) * ‖F (x 0) + ξ 0‖ ^ 2) /
          ((η - 4 * ρ) * ((k : ℝ) + 1) ^ 2 / 4) =
        (1 / ((k : ℝ) + 1) ^ 2) *
          (4 / (η - 4 * ρ) ^ 2 * ‖x 0 - xStar‖ ^ 2 +
            2 * (3 * η - 2 * ρ) / (3 * (η - 4 * ρ)) * ‖F (x 0) + ξ 0‖ ^ 2) := by
    field_simp [hk1, hgap.ne']
    ring
  linarith

/-- **PEAG $O(1/k)$ forward-backward residual convergence rate**: when $J$ is a nonexpansive
single-valued resolvent of $T$ at step $\eta = L^{-1}\sqrt{2/17}$, the forward-backward residual
`fbResidual F J η (x k)` satisfies the same $O(1/(k+1)^2)$ squared-norm bound. -/
theorem peag_convergence_fbResidual {F J : H → H} {T : H → Set H} {L : NNReal} {ρ : ℝ}
    {x y ξ : ℕ → H} {xStar : H} (hF : LipschitzWith L F) (hL : 0 < (L : ℝ))
    (hFT : IsSetCohypomonotone ρ (opAdd (ofFun F) T)) (hρ : 0 ≤ ρ)
    (hLρ : 2 * Real.sqrt 34 * (L : ℝ) * ρ < 1)
    (hxStar : xStar ∈ zeroSet (opAdd (ofFun F) T))
    (hJ : HasSingleValuedResolvent T (peagEta (L : ℝ)) J)
    (hJ_lip : LipschitzWith 1 J)
    (hseq : IsPEAGSeq F T (peagEta (L : ℝ)) peagTau (peagEtaHat (peagEta (L : ℝ)))
      (peagBeta ρ) x y ξ)
    (k : ℕ) :
    ‖fbResidual F J (peagEta (L : ℝ)) (x k)‖ ^ 2 ≤
      (1 / ((k : ℝ) + 1) ^ 2) *
        (4 / (peagEta (L : ℝ) - 4 * ρ) ^ 2 * ‖x 0 - xStar‖ ^ 2 +
          2 * (3 * peagEta (L : ℝ) - 2 * ρ) / (3 * (peagEta (L : ℝ) - 4 * ρ)) *
            ‖F (x 0) + ξ 0‖ ^ 2) := by
  have hfb : ‖fbResidual F J (peagEta (L : ℝ)) (x k)‖ ≤ ‖peagW F x ξ k‖ :=
    norm_fbResidual_le_norm_of_mem (peagEta_pos hL) hJ hJ_lip (hseq.w_mem k)
  have hfb_sq : ‖fbResidual F J (peagEta (L : ℝ)) (x k)‖ ^ 2 ≤ ‖F (x k) + ξ k‖ ^ 2 := by
    rw [peagW_apply] at hfb
    exact pow_le_pow_left₀ (norm_nonneg _) hfb 2
  exact hfb_sq.trans (peag_convergence hF hL hFT hρ hLρ hxStar hseq k)

end Convergence

/-! ### Non-Degenerate Intended-Domain Witness -/

section Witness

/-- Concrete non-degenerate witness for PEAG convergence on `EuclideanSpace ℝ (Fin 2)` using
$F = S_{-1/20, 1}$ (genuinely non-monotone and co-hypomonotone with $2\sqrt{34}\, L \rho < 1$),
$T(x) = \{0\}$, $J = \mathrm{id}$, and $x_0 = (1, 0) \neq 0$, verifying `peagIter` satisfies
`IsPEAGSeq` and both convergence bounds. -/
theorem exists_nontrivial_peag_convergence_witness :
    ∃ (F J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (L : NNReal) (ρ : ℝ) (x y ξ : ℕ → EuclideanSpace ℝ (Fin 2))
      (xStar : EuclideanSpace ℝ (Fin 2)),
      LipschitzWith L F ∧ 0 < (L : ℝ) ∧
      IsSetCohypomonotone ρ (opAdd (ofFun F) T) ∧ 0 ≤ ρ ∧
      2 * Real.sqrt 34 * (L : ℝ) * ρ < 1 ∧
      ¬ IsSetMonotone (opAdd (ofFun F) T) ∧
      xStar ∈ zeroSet (opAdd (ofFun F) T) ∧
      HasSingleValuedResolvent T (peagEta (L : ℝ)) J ∧ LipschitzWith 1 J ∧
      x 0 ≠ 0 ∧ F (x 0) + ξ 0 ≠ 0 ∧
      IsPEAGSeq F T (peagEta (L : ℝ)) peagTau (peagEtaHat (peagEta (L : ℝ)))
        (peagBeta ρ) x y ξ ∧
      (∀ k : ℕ, ‖F (x k) + ξ k‖ ^ 2 ≤
        (1 / ((k : ℝ) + 1) ^ 2) *
          (4 / (peagEta (L : ℝ) - 4 * ρ) ^ 2 * ‖x 0 - xStar‖ ^ 2 +
            2 * (3 * peagEta (L : ℝ) - 2 * ρ) / (3 * (peagEta (L : ℝ) - 4 * ρ)) *
              ‖F (x 0) + ξ 0‖ ^ 2)) ∧
      (∀ k : ℕ, ‖fbResidual F J (peagEta (L : ℝ)) (x k)‖ ^ 2 ≤
        (1 / ((k : ℝ) + 1) ^ 2) *
          (4 / (peagEta (L : ℝ) - 4 * ρ) ^ 2 * ‖x 0 - xStar‖ ^ 2 +
            2 * (3 * peagEta (L : ℝ) - 2 * ρ) / (3 * (peagEta (L : ℝ) - 4 * ρ)) *
              ‖F (x 0) + ξ 0‖ ^ 2)) := by
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := planarSpiralOp (-1 / 20) 1
  let J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ {0}
  let L : NNReal := ⟨Real.sqrt ((-1 / 20 : ℝ) ^ 2 + 1 ^ 2), Real.sqrt_nonneg _⟩
  let ρ : ℝ := -((-1 / 20 : ℝ)) / ((-1 / 20 : ℝ) ^ 2 + 1 ^ 2)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let η : ℝ := peagEta (L : ℝ)
  let seq := peagIter F J η peagTau (peagEtaHat η) (peagBeta ρ) x₀ 0
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (seq k).1
  let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (seq k).2.1
  let ξ : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (seq k).2.2
  have hF_lip : LipschitzWith L F := lipschitzWith_planarSpiralOp (-1 / 20) 1
  have hL_pos : 0 < (L : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hop_eq : opAdd (ofFun F) T = ofFun F := by
    funext z
    ext u
    simp only [mem_opAdd_iff, mem_ofFun_iff, T, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hf, _, hv, hu⟩ ↦ by rw [← hu, hf, hv, add_zero],
      fun hu ↦ ⟨F z, rfl, 0, rfl, by rw [add_zero, hu]⟩⟩
  have hFT_cohypo : IsSetCohypomonotone ρ (opAdd (ofFun F) T) := by
    rw [hop_eq]
    exact isSetCohypomonotone_planarSpiralOp (by norm_num)
  have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; norm_num
  have hLρ : 2 * Real.sqrt 34 * (L : ℝ) * ρ < 1 := by
    have hnn : 0 ≤ 2 * Real.sqrt 34 * (L : ℝ) * ρ := by positivity
    have hLval : (L : ℝ) = Real.sqrt ((-1 / 20 : ℝ) ^ 2 + 1 ^ 2) := rfl
    have hsq : (2 * Real.sqrt 34 * (L : ℝ) * ρ) ^ 2 < 1 ^ 2 := by
      rw [hLval]
      dsimp only [ρ]
      rw [mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 34),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (-1 / 20 : ℝ) ^ 2 + 1 ^ 2)]
      norm_num
    nlinarith
  have hnot_mono : ¬ IsSetMonotone (opAdd (ofFun F) T) := by
    rw [hop_eq]
    exact not_isSetMonotone_planarSpiralOp (by norm_num)
  have hxStar : (0 : EuclideanSpace ℝ (Fin 2)) ∈ zeroSet (opAdd (ofFun F) T) := by
    rw [mem_zeroSet_iff, hop_eq, mem_ofFun_iff]
    dsimp only [F]
    rw [planarSpiralOp_zero]
  have hJ_res : HasSingleValuedResolvent T η J := by
    intro u
    ext z
    rw [mem_setResolvent_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨v, hv, hz⟩ ↦ ?_, fun hz ↦ ⟨0, rfl, by rw [hz, smul_zero, add_zero]; rfl⟩⟩
    have hv0 : v = 0 := hv
    rw [hv0, smul_zero, add_zero] at hz
    exact hz
  have hJ_lip : LipschitzWith 1 J := LipschitzWith.id
  have hx0_ne : x 0 ≠ 0 := by
    intro h0
    have h00 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    have hx00 : x 0 0 = 1 := by
      dsimp only [x, seq]
      rw [peagIter_zero_fst]
      rfl
    rw [hx00] at h00
    norm_num at h00
  have hres0_ne : F (x 0) + ξ 0 ≠ 0 := by
    intro h0
    have h01 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0
    have hx00 : x 0 0 = 1 := by
      dsimp only [x, seq]
      rw [peagIter_zero_fst]
      rfl
    have hx01 : x 0 1 = 0 := by
      dsimp only [x, seq]
      rw [peagIter_zero_fst]
      rfl
    have hξ01 : ξ 0 1 = 0 := by
      dsimp only [ξ, seq]
      rw [peagIter_zero_snd_snd]
      rfl
    simp only [PiLp.add_apply, F, planarSpiralOp_apply_one, hx00, hx01, hξ01,
      PiLp.zero_apply] at h01
    norm_num at h01
  have hseq : IsPEAGSeq F T η peagTau (peagEtaHat η) (peagBeta ρ) x y ξ :=
    isPEAGSeq_peagIter (peagEta_pos hL_pos).ne' hJ_res.mem_setResolvent (by rfl)
  exact ⟨F, J, T, L, ρ, x, y, ξ, 0, hF_lip, hL_pos, hFT_cohypo, hρ_nn, hLρ, hnot_mono, hxStar,
    hJ_res, hJ_lip, hx0_ne, hres0_ne, hseq,
    peag_convergence hF_lip hL_pos hFT_cohypo hρ_nn hLρ hxStar hseq,
    peag_convergence_fbResidual hF_lip hL_pos hFT_cohypo hρ_nn hLρ hxStar hJ_res hJ_lip hseq⟩

end Witness

end Papers.arxiv_2302_04099
