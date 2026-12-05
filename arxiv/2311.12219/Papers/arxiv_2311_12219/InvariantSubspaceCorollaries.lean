/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2311_12219.InvariantSubspace

import PaperLib.Analysis.Spectral.RiccatiDecoupling.PolynomialPencil
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Invariant Subspace Corollaries, Omitted-Hypothesis Counterexample, and Witness

Formalizes the simple-eigenvector and extreme-order specializations in Section 3 of Hongguo Xu's
*Invariant subspace perturbation of a
matrix with Jordan blocks* (`main.tex`, `arXiv:2311.12219`),
together with a concrete `3 \times 3` counterexample to the omitted `W_{\rho+1}` invertibility
hypothesis (`Erratum 2`) and a joint fractional `t^{1/2}` non-vacuity witness, all proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_12219.rootMultiplicity_charpoly_hatV22_eq_one`,
  `Papers.arxiv_2311_12219.corollary_1_simple_eigenvector`: simple-eigenvalue specialization
  producing a perturbed eigenpair with fractional block asymptotics.
* `Papers.arxiv_2311_12219.corollary_2_rho_eq_one`: `\rho = 0` (`1`-based `\rho = 1`) Lipschitz
  invariant subspace specialization.
* `Papers.arxiv_2311_12219.jordanWtXi_mul_jordanStackIG_last`,
  `Papers.arxiv_2311_12219.corollary_3_rho_eq_last`: `\rho = k - 1` (`1`-based `\rho = k`) maximal
  Jordan-block specialization.
* `Papers.arxiv_2311_12219.erratum_2_missing_WSucc_unit_counterexample`: concrete `3 \times 3`
  Jordan counterexample with `W_1` invertible and `W_2 = 0` singular disproving `\label{thm2.5}`
  without `IsUnit (jordanWSucc Ξ Ξc D ρ)`.
* `Papers.arxiv_2311_12219.witness_theorem_2_fractional_fin_two`: concrete `k = 2` fractional
  `t^{1/2}` witness jointly instantiating the hypotheses of `\label{thm2.5}`, and `\label{cor3}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.12219`, Section 3):
* `\label{cor1}` (`lines 1618-1658`): `rootMultiplicity_charpoly_hatV22_eq_one`,
  `corollary_1_simple_eigenvector`.
* `\label{cor2}` (`lines 1663-1673`): `corollary_2_rho_eq_one`.
* `\label{cor3}` (`lines 1675-1694`): `jordanWtXi_mul_jordanStackIG_last`,
  `corollary_3_rho_eq_last`.

## Formalization Notes

In `\label{thm2.5}` (`line 1408`) and `\label{thm2}` (`line 1511`), the source assumes only that
`W_1, \dots, W_\rho` are invertible. However, both statements and proofs construct
`G_\rho^{(\rho)} = -W_{\rho+1}^{-1} Z_{\rho+1,\rho}` and invert `V_{33} = [W_{\rho+1}, Z; 0, I]`
when `\rho < k`, requiring `W_{\rho+1}` (`jordanWSucc Ξ Ξc D ρ`) to be invertible as well.
`erratum_2_missing_WSucc_unit_counterexample` exhibits a `k = 2, s = ![1, 1], \rho = 0` (`1`-based
`\rho = 1`) example with `W_1` invertible (`W_1^2 = I_2`) and `W_2 = 0` where
`(A + t D)^3 = t^2 I_3`, so the eigenvalues of `A + t D` scale as `t^{2/3}` and no `O(1)` matrix
`\wh\Theta_1` can satisfy `(A + t D) X = X (t \wh\Theta_1)` with `\mathrm{rank}(X) = 1`. Adding
`IsUnit (jordanWSucc Ξ Ξc D ρ)` repairs `\label{thm2.5}`, and
`\label{cor2}` (while `IsUnit (jordanWSucc Ξ Ξc D ρ)` holds automatically for `\rho = k - 1` in
`\label{cor3}`).
-/

public section

namespace Papers.arxiv_2311_12219

open Matrix Polynomial Filter Topology Asymptotics
open scoped Matrix Matrix.Norms.Elementwise Topology

/-! ### 1. Simple-eigenvector and extreme-order corollaries -/

section Corollaries

private lemma isBigO_univ_sum' {α ι E F : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {L : Filter α} {f : ι → α → E} {g : α → F}
    (hf : ∀ i, f i =O[L] g) :
    (fun x ↦ ∑ i : ι, f i x) =O[L] g :=
  (Asymptotics.IsBigO.sum (s := Finset.univ) fun i _ ↦ hf i).congr'
    (Eventually.of_forall fun x ↦ Finset.sum_apply x Finset.univ f)
    (Eventually.of_forall fun _ ↦ rfl)

private lemma isBigO_matrix_mul' {α : Type*} {l₁ l₂ l₃ : Type*} [Fintype l₁] [Fintype l₂]
    [Fintype l₃] {L : Filter α} {A : α → Matrix l₁ l₂ ℂ} {B : α → Matrix l₂ l₃ ℂ}
    {f g : α → ℂ} (hA : A =O[L] f) (hB : B =O[L] g) :
    (fun x ↦ A x * B x) =O[L] fun x ↦ f x * g x := by
  rw [Matrix.isBigO_iff_entrywise] at hA hB ⊢
  intro i j
  simp only [Matrix.mul_apply]
  exact isBigO_univ_sum' fun u ↦ (hA i u).mul (hB u j)

variable {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
  {k : ℕ} {s : Fin k → ℕ}

/-- When `jordanW` and `jordanWSucc` are units and `γ` is a simple root of
`(jordanS Ξ Ξc D ρ ρ).charpoly`, every `(ρ.1 + 1)`-th root `μ` of `γ` is a simple root of
`(hatV22 Ξ Ξc D ρ).charpoly`. -/
theorem rootMultiplicity_charpoly_hatV22_eq_one {Ξ : Matrix n (JordanIdx s) ℂ}
    {Ξc : Matrix n mc ℂ} {D : Matrix n n ℂ} {ρ : Fin k} {γ μ : ℂ}
    (hW : IsUnit (jordanW Ξ Ξc D ρ)) (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ))
    (hSimple : (jordanS Ξ Ξc D ρ ρ).charpoly.rootMultiplicity γ = 1)
    (hμ : μ ^ (ρ.1 + 1) = γ) :
    (hatV22 Ξ Ξc D ρ).charpoly.rootMultiplicity μ = 1 := by
  have hUnitS : IsUnit (jordanS Ξ Ξc D ρ ρ) := (isUnit_jordanS_iff_of_isUnit hWSucc).mpr hW
  obtain ⟨hS_r, hS_d⟩ := rootMultiplicity_eq_one_iff.mp hSimple
  have hγ_ne : γ ≠ 0 := by
    rintro rfl
    have hev : (jordanS Ξ Ξc D ρ ρ).charpoly.eval 0 = 0 := hS_r.eq_zero
    rw [eval_charpoly] at hev
    simp only [map_zero, zero_sub] at hev
    exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hUnitS.neg) hev
  have hμ_ne : μ ≠ 0 := fun h0 ↦ hγ_ne (by simpa [h0] using hμ.symm)
  rw [charpoly_hatV22, charpoly_jordanTheta, rootMultiplicity_eq_one_iff]
  refine ⟨by simpa [IsRoot, hμ] using hS_r, ?_⟩
  simp only [derivative_comp, derivative_X_pow, eval_mul, eval_comp, eval_pow, eval_X, eval_C,
    Nat.add_sub_cancel, hμ]
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero ρ.1))
    (pow_ne_zero _ hμ_ne)) hS_d

private lemma isCoprime_X_sub_C_divByMonic_of_rootMultiplicity_eq_one {p : ℂ[X]} {μ : ℂ}
    (hmult : p.rootMultiplicity μ = 1) :
    IsCoprime (X - C μ) (p /ₘ (X - C μ)) := by
  obtain ⟨hroot, hderiv⟩ := rootMultiplicity_eq_one_iff.mp hmult
  let q : ℂ[X] := p /ₘ (X - C μ)
  have hp_eq : p = (X - C μ) * q := by
    have hdiv := Polynomial.modByMonic_add_div p (X - C μ)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hroot.eq_zero, C_0, zero_add] at hdiv
    exact hdiv.symm
  have hq_ne : q.eval μ ≠ 0 := by
    rw [hp_eq, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hderiv
    exact hderiv
  have hdiv_q : (X - C μ) * (q /ₘ (X - C μ)) + C (q.eval μ) = q := by
    rw [add_comm, ← Polynomial.modByMonic_X_sub_C_eq_C_eval q μ]
    exact Polynomial.modByMonic_add_div q (X - C μ)
  have hsub : q - (X - C μ) * (q /ₘ (X - C μ)) = C (q.eval μ) :=
    sub_eq_iff_eq_add'.mpr hdiv_q.symm
  refine ⟨-C (q.eval μ)⁻¹ * (q /ₘ (X - C μ)), C (q.eval μ)⁻¹, ?_⟩
  calc
    (-C (q.eval μ)⁻¹ * (q /ₘ (X - C μ))) * (X - C μ) + C (q.eval μ)⁻¹ * q
      = C (q.eval μ)⁻¹ * (q - (X - C μ) * (q /ₘ (X - C μ))) := by ring
    _ = C (q.eval μ)⁻¹ * C (q.eval μ) := by rw [hsub]
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hq_ne, C_1]

/-- Simple-eigenvector perturbation specialization: for a simple eigenvalue `γ` of `jordanS` with
eigenvector `φ ≠ 0` and `(ρ.1 + 1)`-th root `μ`, constructs a perturbed eigenvalue
`lam(t) = lam₀ + z(t) * μ + O(t^{2/(ρ+1)})` and eigenvector `h(t)` of `A + t D` with explicit
fractional block asymptotics. -/
theorem corollary_1_simple_eigenvector {A D : Matrix n n ℂ}
    {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ} {A₂₂ : Matrix mc mc ℂ}
    {lam₀ γ μ : ℂ} (ρ : Fin k) {φ : Fin (s ρ) → ℂ}
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin')
    (hA : A * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks (lam₀ • 1 + jordanNilp s) 0 0 A₂₂)
    (hSpec : lam₀ ∉ spectrum ℂ A₂₂)
    (hW : IsUnit (jordanW Ξ Ξc D ρ)) (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ))
    (hSimple : (jordanS Ξ Ξc D ρ ρ).charpoly.rootMultiplicity γ = 1)
    (hEig : jordanS Ξ Ξc D ρ ρ *ᵥ φ = γ • φ) (hφ : φ ≠ 0)
    (hμ : μ ^ (ρ.1 + 1) = γ) :
    let z : ℝ → ℂ := fun t ↦ (t : ℂ) ^ ((1 : ℂ) / (ρ.1 + 1 : ℂ))
    (hatV22 Ξ Ξc D ρ).charpoly.rootMultiplicity μ = 1 ∧
      ∃ (lam : ℝ → ℂ) (h : ℝ → n → ℂ)
        (h_blk : (i : Fin k) → ℝ → Fin (i.1 + 1) × Fin (s i) → ℂ)
        (r_h : ℝ → n → ℂ),
        (∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (A + (t : ℂ) • D) *ᵥ h t = lam t • h t ∧ h t ≠ 0) ∧
        ((fun t ↦ lam t - (lam₀ + z t * μ)) =O[𝓝[>] (0 : ℝ)]
          fun t ↦ (t : ℂ) ^ ((2 : ℂ) / (ρ.1 + 1 : ℂ))) ∧
        (∀ t > 0, h t = jordanWtXi Ξ ρ *ᵥ (jordanStackIG Ξ Ξc D ρ *ᵥ φ) +
          (∑ i : Fin k, jordanColGroup Ξ i *ᵥ h_blk i t) + r_h t) ∧
        (r_h =O[𝓝[>] (0 : ℝ)] fun t ↦ (t : ℂ)) ∧
        (∀ l u, (fun t ↦ h_blk ρ t (l, u) -
            (if 0 < l.1 then (z t * μ) ^ l.1 * φ u else 0)) =O[𝓝[>] (0 : ℝ)]
          fun t ↦ (t : ℂ) ^ (((l.1 + 1 : ℕ) : ℂ) / (ρ.1 + 1 : ℂ))) ∧
        (∀ (i : Fin k), i < ρ → ∀ l u,
          (fun t ↦ h_blk i t (l, u)) =O[𝓝[>] (0 : ℝ)]
            fun t ↦ (t : ℂ) ^ (((ρ.1 - i.1 + l.1 : ℕ) : ℂ) / (ρ.1 + 1 : ℂ))) ∧
        (∀ (i : Fin k), ρ < i → ∀ l u,
          (fun t ↦ h_blk i t (l, u)) =O[𝓝[>] (0 : ℝ)]
            fun t ↦ (t : ℂ) ^
              (((if l.1 = 0 then 1 else min l.1 (ρ.1 + 1) : ℕ) : ℂ) / (ρ.1 + 1 : ℂ))) := by
  intro z
  have hmult := rootMultiplicity_charpoly_hatV22_eq_one hW hWSucc hSimple hμ
  refine ⟨hmult, ?_⟩
  let Q₁ : Matrix (Fin (s ρ)) Unit ℂ := Matrix.of fun u _ ↦ φ u
  let S₁₁ : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ γ
  let Ω : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ μ
  let Φ₀ : Matrix (HatIdx2 s ρ) Unit ℂ := jordanCompanionBasis s ρ Q₁ Ω
  have hSQ : jordanS Ξ Ξc D ρ ρ * Q₁ = Q₁ * S₁₁ := by
    ext u ⟨⟩
    simpa [Q₁, S₁₁, Matrix.mul_apply, mulVec, dotProduct, mul_comm] using congrFun hEig u
  have hQ₁_rk : Q₁.rank = Fintype.card Unit := by
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hφ
    refine le_antisymm (rank_le_card_width _) ?_
    have hL : (Matrix.of fun (_ : Unit) u ↦ if u = u₀ then (φ u₀)⁻¹ else 0) * Q₁ = 1 := by
      ext ⟨⟩ ⟨⟩
      rw [Matrix.mul_apply, Finset.sum_eq_single u₀]
      · simp [Q₁, inv_mul_cancel₀ hu₀]
      · intro u _ hu; simp [hu]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    rw [← rank_one (R := ℂ) (n := Unit), ← hL]
    exact rank_mul_le_right _ Q₁
  have hpow_Ω : ∀ d : ℕ, Ω ^ d = Matrix.of fun _ _ ↦ μ ^ d := fun d ↦ by
    induction d with
    | zero => ext ⟨⟩ ⟨⟩; simp
    | succ d ih =>
      rw [pow_succ, ih]
      ext ⟨⟩ ⟨⟩
      simp [Ω, Matrix.mul_apply, pow_succ]
  have hΩ_pow : Ω ^ (ρ.1 + 1) = S₁₁ := by rw [hpow_Ω, hμ]
  obtain ⟨_, hΦ₀_rk, hΦ₀_inv⟩ := companionBasis_of_single_eigenvalue hSQ hQ₁_rk hΩ_pow
  have hΩ_char : Ω.charpoly = X - C μ := by
    simp [Matrix.charpoly, Matrix.charmatrix, Ω]
  have hCop : IsCoprime Ω.charpoly ((hatV22 Ξ Ξc D ρ).charpoly /ₘ Ω.charpoly) := by
    rw [hΩ_char]
    exact isCoprime_X_sub_C_divByMonic_of_rootMultiplicity_eq_one hmult
  have hQ₁_top : (Matrix.of fun u c ↦ Φ₀ ⟨0, u⟩ c) = Q₁ := by
    ext u ⟨⟩; simp [Φ₀, Q₁]
  obtain ⟨_, _, H, C, H_blk, R_H, hHC_ev, hC_ord, hH_eq, hRH_ord, hBlk_eq, hBlk_lt, hBlk_gt⟩ :=
    theorem_2_invariant_subspace ρ Φ₀ Ω hBij hA hSpec hW hWSucc hΦ₀_rk hΦ₀_inv hCop
  rw [hQ₁_top] at hH_eq hBlk_eq
  let lam : ℝ → ℂ := fun t ↦ C t () ()
  let h : ℝ → n → ℂ := fun t r ↦ H t r ()
  let h_blk : (i : Fin k) → ℝ → Fin (i.1 + 1) × Fin (s i) → ℂ := fun i t lu ↦ H_blk i t lu ()
  let r_h : ℝ → n → ℂ := fun t r ↦ R_H t r ()
  refine ⟨lam, h, h_blk, r_h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hHC_ev] with t ⟨hHC, hHrk⟩
    refine ⟨?_, fun hh0 ↦ ?_⟩
    · ext r
      have hr := congrFun (congrFun hHC r) ()
      simpa [h, lam, mulVec, dotProduct, Matrix.mul_apply, mul_comm] using hr
    · have hH0 : H t = 0 := by ext r ⟨⟩; exact congrFun hh0 r
      rw [hH0, rank_zero, Fintype.card_unit] at hHrk
      exact zero_ne_one hHrk
  · refine (Matrix.isBigO_iff_entrywise.mp hC_ord () ()).congr'
      (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
      smul_eq_mul, mul_one, lam, Ω, Matrix.of_apply]
    rfl
  · intro t ht
    ext r
    have hr := congrFun (congrFun (hH_eq t ht) r) ()
    have hlead : (jordanWtXi Ξ ρ * jordanStackIG Ξ Ξc D ρ * Q₁) r () =
        (jordanWtXi Ξ ρ *ᵥ (jordanStackIG Ξ Ξc D ρ *ᵥ φ)) r := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [Q₁, Matrix.mul_apply, mulVec, dotProduct]
    have hsum : (∑ i : Fin k, jordanColGroup Ξ i * H_blk i t) r () =
        (∑ i : Fin k, jordanColGroup Ξ i *ᵥ h_blk i t) r := by
      simp [Matrix.sum_apply, Matrix.mul_apply, mulVec, dotProduct, h_blk]
    simpa [h, r_h, hlead, hsum] using hr
  · rw [Asymptotics.isBigO_pi]
    intro r
    exact Matrix.isBigO_iff_entrywise.mp hRH_ord r ()
  · intro l u
    have hpow_zΩ : ∀ t : ℝ, (Q₁ * (z t • Ω) ^ l.1) u () = (z t * μ) ^ l.1 * φ u := fun t ↦ by
      rw [smul_pow, hpow_Ω, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
      simp [Q₁, mul_pow, mul_assoc, mul_comm]
    refine (hBlk_eq l u ()).congr' (Eventually.of_forall fun t ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only [h_blk]
    split_ifs with hl0
    · rw [← hpow_zΩ t]
    · rfl
  · intro i hi l u
    exact hBlk_lt i hi l u ()
  · intro i hi l u
    exact hBlk_gt i hi l u ()

/-- Extreme-order specialization `ρ = ⟨0, hk⟩` (`1`-based `ρ = 1`): all fractional powers become
integer powers of `t`, yielding `C(t) = lam₀ • 1 + t • Ω + O(t^2)` and
`H(t) = jordanWtXi Ξ ⟨0, hk⟩ * jordanStackIG Ξ Ξc D ⟨0, hk⟩ * Q₁ + O(t)`. -/
theorem corollary_2_rho_eq_one {m : Type*} [Fintype m] [DecidableEq m]
    {A D : Matrix n n ℂ} {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {A₂₂ : Matrix mc mc ℂ} {lam₀ : ℂ} (hk : 0 < k)
    (Φ₀ : Matrix (HatIdx2 s ⟨0, hk⟩) m ℂ) (Ω : Matrix m m ℂ)
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin')
    (hA : A * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks (lam₀ • 1 + jordanNilp s) 0 0 A₂₂)
    (hSpec : lam₀ ∉ spectrum ℂ A₂₂)
    (hW : IsUnit (jordanW Ξ Ξc D ⟨0, hk⟩)) (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ⟨0, hk⟩))
    (hΦ₀_rk : Φ₀.rank = Fintype.card m)
    (hΦ₀_inv : hatV22 Ξ Ξc D ⟨0, hk⟩ * Φ₀ = Φ₀ * Ω)
    (hCop : IsCoprime Ω.charpoly ((hatV22 Ξ Ξc D ⟨0, hk⟩).charpoly /ₘ Ω.charpoly)) :
    let ρ : Fin k := ⟨0, hk⟩
    let Q₁ : Matrix (Fin (s ρ)) m ℂ := Matrix.of fun u c ↦ Φ₀ ⟨0, u⟩ c
    ∃ (H : ℝ → Matrix n m ℂ) (C : ℝ → Matrix m m ℂ),
      (∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (A + (t : ℂ) • D) * H t = H t * C t ∧ (H t).rank = Fintype.card m) ∧
      ((fun t ↦ C t - (lam₀ • 1 + (t : ℂ) • Ω)) =O[𝓝[>] (0 : ℝ)] fun t ↦ (t : ℂ) ^ 2) ∧
      ((fun t ↦ H t - jordanWtXi Ξ ρ * jordanStackIG Ξ Ξc D ρ * Q₁) =O[𝓝[>] (0 : ℝ)]
        fun t ↦ (t : ℂ)) := by
  intro ρ Q₁
  obtain ⟨_, _, H, C, H_blk, R_H, hHC_ev, hC_ord, hH_eq, hRH_ord, hBlk_eq, _, hBlk_gt⟩ :=
    theorem_2_invariant_subspace ρ Φ₀ Ω hBij hA hSpec hW hWSucc hΦ₀_rk hΦ₀_inv hCop
  have hz1 : ∀ (t : ℝ), (t : ℂ) ^ ((1 : ℂ) / (ρ.1 + 1 : ℂ)) = (t : ℂ) := fun t ↦ by
    simp [ρ]
  have hz2 : ∀ (t : ℝ), (t : ℂ) ^ ((2 : ℂ) / (ρ.1 + 1 : ℂ)) = (t : ℂ) ^ 2 := fun t ↦ by
    simp [ρ]
  refine ⟨H, C, hHC_ev, ?_, ?_⟩
  · refine hC_ord.congr' (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun t ↦ hz2 t)
    dsimp only
    rw [hz1 t]
  · have hsum_ord : (fun t ↦ ∑ i : Fin k, jordanColGroup Ξ i * H_blk i t) =O[𝓝[>] (0 : ℝ)]
        fun t ↦ (t : ℂ) := by
      refine isBigO_univ_sum' fun i ↦ ?_
      have hHi : H_blk i =O[𝓝[>] (0 : ℝ)] fun t ↦ (t : ℂ) := by
        rw [Matrix.isBigO_iff_entrywise]
        intro ⟨l, u⟩ c
        by_cases hi0 : i = ρ
        · subst hi0
          have hl_lt : l.1 < 1 := by simp [ρ]
          have hl0 : l.1 = 0 := by omega
          have hnot : ¬ 0 < l.1 := by omega
          have hb := hBlk_eq l u c
          refine hb.congr' (Eventually.of_forall fun _ ↦ by simp only [hnot, ↓reduceIte, sub_zero])
            (Eventually.of_forall fun t ↦ ?_)
          dsimp only
          simp only [hl0, zero_add, Nat.cast_one]
          exact hz1 t
        · have hgt : ρ < i := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
          have hmin : (if l.1 = 0 then 1 else min l.1 (ρ.1 + 1)) = 1 := by
            simp only [ρ]
            split_ifs with hl0
            · rfl
            · omega
          have hb := hBlk_gt i hgt l u c
          refine hb.congr' (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun t ↦ ?_)
          dsimp only
          rw [hmin, Nat.cast_one]
          exact hz1 t
      simpa using isBigO_matrix_mul'
        (Asymptotics.isBigO_const_const (jordanColGroup Ξ i) one_ne_zero (𝓝[>] (0 : ℝ))) hHi
    refine (hsum_ord.add hRH_ord).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hH_eq t ht]
    abel

/-- At the maximal Jordan block index `ρ = ⟨k - 1, _⟩`, the stacked eigenvector block
`jordanWtXi Ξ ρ * jordanStackIG Ξ Ξc D ρ` collapses to `jordanColBlock Ξ ρ 0`. -/
theorem jordanWtXi_mul_jordanStackIG_last (hk : 0 < k)
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ) :
    let ρ : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
    jordanWtXi Ξ ρ * jordanStackIG Ξ Ξc D ρ = jordanColBlock Ξ ρ 0 := by
  intro ρ
  ext r v
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨⟨ρ, le_rfl⟩, v⟩]
  · simp [jordanWtXi_apply, jordanStackIG_apply, jordanColBlock_apply]
  · rintro ⟨⟨j, hj⟩, u⟩ _ hne
    have hj_le : k - 1 ≤ j.1 := hj
    have hj_eq : j = ρ := Fin.ext (by dsimp [ρ]; have := j.isLt; omega)
    subst hj_eq
    have huv : (u : ℕ) ≠ (v : ℕ) := fun he ↦ hne (Sigma.ext rfl (heq_of_eq (Fin.ext he)))
    simp [jordanStackIG_apply, huv]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- Maximal Jordan-block specialization `ρ = ⟨k - 1, _⟩` (`1`-based `ρ = k`): `jordanWSucc` is
automatically a unit, the leading constant matrix simplifies to `jordanColBlock Ξ ρ 0 * Q₁`, and
only the `i < ρ` and `i = ρ` block terms appear. -/
theorem corollary_3_rho_eq_last {m : Type*} [Fintype m] [DecidableEq m]
    {A D : Matrix n n ℂ} {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {A₂₂ : Matrix mc mc ℂ} {lam₀ : ℂ} (hk : 0 < k)
    (Φ₀ : Matrix (HatIdx2 s ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) m ℂ) (Ω : Matrix m m ℂ)
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin')
    (hA : A * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks (lam₀ • 1 + jordanNilp s) 0 0 A₂₂)
    (hSpec : lam₀ ∉ spectrum ℂ A₂₂)
    (hW : IsUnit (jordanW Ξ Ξc D ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩))
    (hΦ₀_rk : Φ₀.rank = Fintype.card m)
    (hΦ₀_inv : hatV22 Ξ Ξc D ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ * Φ₀ = Φ₀ * Ω)
    (hCop : IsCoprime Ω.charpoly
      ((hatV22 Ξ Ξc D ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩).charpoly /ₘ Ω.charpoly)) :
    let ρ : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
    let z : ℝ → ℂ := fun t ↦ (t : ℂ) ^ ((1 : ℂ) / (k : ℂ))
    let Q₁ : Matrix (Fin (s ρ)) m ℂ := Matrix.of fun u c ↦ Φ₀ ⟨0, u⟩ c
    jordanWtXi Ξ ρ * jordanStackIG Ξ Ξc D ρ * Q₁ = jordanColBlock Ξ ρ 0 * Q₁ ∧
      ∃ (H : ℝ → Matrix n m ℂ) (C : ℝ → Matrix m m ℂ)
        (H_blk : (i : Fin k) → ℝ → Matrix (Fin (i.1 + 1) × Fin (s i)) m ℂ)
        (R_H : ℝ → Matrix n m ℂ),
        (∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          (A + (t : ℂ) • D) * H t = H t * C t ∧ (H t).rank = Fintype.card m) ∧
        ((fun t ↦ C t - (lam₀ • 1 + z t • Ω)) =O[𝓝[>] (0 : ℝ)]
          fun t ↦ (t : ℂ) ^ ((2 : ℂ) / (k : ℂ))) ∧
        (∀ t > 0, H t = jordanColBlock Ξ ρ 0 * Q₁ +
          (∑ i : Fin k, jordanColGroup Ξ i * H_blk i t) + R_H t) ∧
        (R_H =O[𝓝[>] (0 : ℝ)] fun t ↦ (t : ℂ)) ∧
        (∀ (i : Fin k), i < ρ → ∀ l u c,
          (fun t ↦ H_blk i t (l, u) c) =O[𝓝[>] (0 : ℝ)]
            fun t ↦ (t : ℂ) ^ (((k - 1 - i.1 + l.1 : ℕ) : ℂ) / (k : ℂ))) ∧
        (∀ l u c, (fun t ↦ H_blk ρ t (l, u) c -
            (if 0 < l.1 then (Q₁ * (z t • Ω) ^ l.1) u c else 0)) =O[𝓝[>] (0 : ℝ)]
          fun t ↦ (t : ℂ) ^ (((l.1 + 1 : ℕ) : ℂ) / (k : ℂ))) := by
  intro ρ z Q₁
  have hlead_eq : jordanWtXi Ξ ρ * jordanStackIG Ξ Ξc D ρ * Q₁ = jordanColBlock Ξ ρ 0 * Q₁ := by
    rw [jordanWtXi_mul_jordanStackIG_last hk Ξ Ξc D]
  have hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ) :=
    (isUnit_jordanWSucc_iff Ξ Ξc D ρ).mpr fun hlt ↦ absurd hlt (by dsimp [ρ]; omega)
  have hρ_succ : (ρ.1 + 1 : ℂ) = (k : ℂ) := by
    have hk_nat : ρ.1 + 1 = k := Nat.sub_add_cancel hk
    exact_mod_cast hk_nat
  obtain ⟨_, _, H, C, H_blk, R_H, hHC_ev, hC_ord, hH_eq, hRH_ord, hBlk_eq, hBlk_lt, _⟩ :=
    theorem_2_invariant_subspace ρ Φ₀ Ω hBij hA hSpec hW hWSucc hΦ₀_rk hΦ₀_inv hCop
  rw [hlead_eq] at hH_eq
  refine ⟨hlead_eq, H, C, H_blk, R_H, hHC_ev, ?_, hH_eq, hRH_ord, ?_, ?_⟩
  · refine hC_ord.congr' (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun _ ↦ ?_)
    · dsimp only [z]; rw [hρ_succ]
    · rw [hρ_succ]
  · intro i hi l u c
    refine (hBlk_lt i hi l u c).congr' (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun _ ↦ ?_)
    dsimp only [ρ]
    rw [hρ_succ]
  · intro l u c
    refine (hBlk_eq l u c).congr' (Eventually.of_forall fun t ↦ ?_)
      (Eventually.of_forall fun _ ↦ ?_)
    · dsimp only [z]; rw [hρ_succ]
    · rw [hρ_succ]

end Corollaries

/-! ### 2. Counterexample for omitted `W_{\rho+1}` invertibility and joint fractional witness -/

section CounterexampleAndWitness

/-- Concrete `k = 2`, `s = ![1, 1]`, `ρ = 0` (`1`-based `ρ = 1`) counterexample where `A` and `D`
are in exact Jordan form with `jordanW Ξ Ξc D 0` invertible (`W_1^2 = I_2`) and
`jordanWSucc Ξ Ξc D 0` singular (`W_2 = 0`), yet `(A + t • D) ^ 3 = t ^ 2 • 1` precludes any
`O(1)` matrix `Θhat` and rank-`1` basis `X` satisfying `(A + t • D) * X t = X t * (t • Θhat t)`. -/
theorem erratum_2_missing_WSucc_unit_counterexample :
    let s : Fin 2 → ℕ := ![1, 1]
    let Ξ : Matrix (JordanIdx s) (JordanIdx s) ℂ := 1
    let Ξc : Matrix (JordanIdx s) (Fin 0) ℂ := 0
    let A₂₂ : Matrix (Fin 0) (Fin 0) ℂ := 0
    let A : Matrix (JordanIdx s) (JordanIdx s) ℂ := jordanNilp s
    let D : Matrix (JordanIdx s) (JordanIdx s) ℂ := Matrix.of fun p q ↦
      if (p.1 = 0 ∧ p.2.1.1 = 0 ∧ q.1 = 1 ∧ q.2.1.1 = 0) ∨
         (p.1 = 1 ∧ p.2.1.1 = 1 ∧ q.1 = 0 ∧ q.2.1.1 = 0) then 1 else 0
    Function.Bijective (fromCols Ξ Ξc).toLin' ∧
      A * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks ((0 : ℂ) • 1 + jordanNilp s) 0 0 A₂₂ ∧
      (0 : ℂ) ∉ spectrum ℂ A₂₂ ∧
      IsUnit (jordanW Ξ Ξc D 0) ∧
      ¬ IsUnit (jordanWSucc Ξ Ξc D 0) ∧
      ¬ ∃ (X : ℝ → Matrix (JordanIdx s) (HatIdx2 s 0) ℂ)
          (Θhat : ℝ → Matrix (HatIdx2 s 0) (HatIdx2 s 0) ℂ),
          (Θhat =O[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℂ)) ∧
          (∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
            (A + (t : ℂ) • D) * X t = X t * ((t : ℂ) • Θhat t) ∧
            (X t).rank = Fintype.card (HatIdx2 s 0)) := by
  intro s Ξ Ξc A₂₂ A D
  have hBij : Function.Bijective (fromCols Ξ Ξc).toLin' := by
    refine ⟨fun u v huv ↦ ?_, fun y ↦ ⟨Sum.elim y Fin.elim0, ?_⟩⟩
    · ext (p | c)
      · have hp := congrFun huv p
        simpa [Matrix.toLin'_apply, fromCols_mulVec, Ξ, Ξc] using hp
      · exact Fin.elim0 c
    · ext p
      simp [Matrix.toLin'_apply, fromCols_mulVec, Ξ, Ξc]
  have hA : A * fromCols Ξ Ξc =
      fromCols Ξ Ξc * fromBlocks ((0 : ℂ) • 1 + jordanNilp s) 0 0 A₂₂ := by
    rw [fromCols_mul_fromBlocks]
    ext r (q | c)
    · simp [A, Ξ, Ξc]
    · exact Fin.elim0 c
  have hSpec : (0 : ℂ) ∉ spectrum ℂ A₂₂ := by
    rw [spectrum.mem_iff, not_not]
    have hsub : Subsingleton (Matrix (Fin 0) (Fin 0) ℂ) := inferInstance
    rw [hsub.elim (algebraMap ℂ (Matrix (Fin 0) (Fin 0) ℂ) 0 - A₂₂) 1]
    exact isUnit_one
  have hSig : (jordanSigma Ξ Ξc)ᴴ = 1 := by
    have h := jordanSigma_conjTranspose_mul_xi hBij
    simpa [Ξ] using h
  have hD11 : jordanD11 Ξ Ξc D = D := by
    rw [jordanD11_def, hSig]
    simp [Ξ]
  have hjordanIdx_cases : ∀ p : JordanIdx s,
      p = ⟨0, ⟨0, by decide⟩, ⟨0, by decide⟩⟩ ∨
      p = ⟨1, ⟨0, by decide⟩, ⟨0, by decide⟩⟩ ∨
      p = ⟨1, ⟨1, by decide⟩, ⟨0, by decide⟩⟩ := by
    rintro ⟨j, l, u⟩
    have hj2 : j = 0 ∨ j = 1 := by
      rcases j with ⟨jv, hjv⟩
      have : jv = 0 ∨ jv = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hj2 with rfl | rfl
    · have hl : l = ⟨0, by decide⟩ := Fin.ext (by have := l.isLt; omega)
      have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; simp [s] at this; omega)
      subst hl hu; exact Or.inl rfl
    · have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; simp [s] at this; omega)
      subst hu
      have hl2 : l.1 = 0 ∨ l.1 = 1 := by have := l.isLt; omega
      rcases hl2 with hl0 | hl1
      · exact Or.inr (Or.inl (Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hl0) rfl))))
      · exact Or.inr (Or.inr (Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hl1) rfl))))
  let t₀ : TailTopIdx s 0 := ⟨⟨0, le_rfl⟩, ⟨0, by decide⟩⟩
  let t₁ : TailTopIdx s 0 := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
  have htail_cases : ∀ p : TailTopIdx s 0, p = t₀ ∨ p = t₁ := by
    rintro ⟨⟨j, hj⟩, u⟩
    have hj2 : j = 0 ∨ j = 1 := by
      rcases j with ⟨jv, hjv⟩
      have : jv = 0 ∨ jv = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hj2 with rfl | rfl
    · refine Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext ?_)))
      have hu := u.isLt; simp [s] at hu; dsimp [t₀]; omega
    · refine Or.inr (Sigma.ext rfl (heq_of_eq (Fin.ext ?_)))
      have hu := u.isLt; simp [s] at hu; dsimp [t₁]; omega
  have hW0_apply : ∀ p q : TailTopIdx s 0,
      jordanW Ξ Ξc D 0 p q = D ⟨p.1.1, Fin.last p.1.1.1, p.2⟩ ⟨q.1.1, 0, q.2⟩ := fun p q ↦ by
    rw [jordanW_apply, jordanB_apply, hD11]
  have hsum2 : ∀ f : TailTopIdx s 0 → ℂ, ∑ x : TailTopIdx s 0, f x = f t₀ + f t₁ := fun f ↦ by
    have huniv : (Finset.univ : Finset (TailTopIdx s 0)) = {t₀, t₁} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact htail_cases x
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_singleton]
  have hW0_sq : jordanW Ξ Ξc D 0 * jordanW Ξ Ξc D 0 = 1 := by
    ext p q
    rw [Matrix.mul_apply, hsum2]
    simp only [hW0_apply]
    rcases htail_cases p with rfl | rfl <;> rcases htail_cases q with rfl | rfl <;>
      simp [t₀, t₁, D]
  have hW0 : IsUnit (jordanW Ξ Ξc D 0) :=
    ⟨⟨jordanW Ξ Ξc D 0, jordanW Ξ Ξc D 0, hW0_sq, hW0_sq⟩, rfl⟩
  have hWSucc0_eq : jordanWSucc Ξ Ξc D 0 = 0 := by
    ext ⟨⟨j₁, hj₁⟩, u₁⟩ ⟨⟨j₂, hj₂⟩, u₂⟩
    have hj₁' : j₁ = 1 := Fin.ext (by have := j₁.isLt; have : 0 < j₁.1 := hj₁; omega)
    have hj₂' : j₂ = 1 := Fin.ext (by have := j₂.isLt; have : 0 < j₂.1 := hj₂; omega)
    subst hj₁' hj₂'
    rw [jordanWSucc_apply, jordanB_apply, hD11]
    simp [D]
  have hNotWSucc : ¬ IsUnit (jordanWSucc Ξ Ξc D 0) := by
    rw [hWSucc0_eq]
    rintro ⟨u, hu⟩
    have hmul : (0 : Matrix (TailSuccTopIdx s 0) (TailSuccTopIdx s 0) ℂ) * u.inv = 1 :=
      hu ▸ u.val_inv
    rw [Matrix.zero_mul] at hmul
    let q₀ : TailSuccTopIdx s 0 := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
    have h01 := congrFun (congrFun hmul q₀) q₀
    simp at h01
  have hcube : ∀ z : ℂ, (A + z • D) ^ 3 = z ^ 2 • (1 : Matrix (JordanIdx s) (JordanIdx s) ℂ) := by
    intro z
    let e₀ : JordanIdx s := ⟨0, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
    let e₁ : JordanIdx s := ⟨1, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
    let e₂ : JordanIdx s := ⟨1, ⟨1, by decide⟩, ⟨0, by decide⟩⟩
    have hsum3 : ∀ f : JordanIdx s → ℂ, ∑ x : JordanIdx s, f x = f e₀ + f e₁ + f e₂ := fun f ↦ by
      have huniv : (Finset.univ : Finset (JordanIdx s)) = {e₀, e₁, e₂} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact hjordanIdx_cases x
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton, add_assoc]
    have hsq : ∀ p q : JordanIdx s, ((A + z • D) * (A + z • D)) p q =
        (if p = e₀ ∧ q = e₂ then z else if p = e₁ ∧ q = e₀ then z
         else if p = e₂ ∧ q = e₁ then z ^ 2 else 0) := by
      intro p q
      rw [Matrix.mul_apply, hsum3]
      rcases hjordanIdx_cases p with rfl | rfl | rfl <;>
        rcases hjordanIdx_cases q with rfl | rfl | rfl <;>
        simp [e₀, e₁, e₂, A, D, jordanNilp_apply]; ring
    ext p q
    rw [pow_succ, pow_two, Matrix.mul_apply, hsum3]
    simp only [hsq]
    rcases hjordanIdx_cases p with rfl | rfl | rfl <;>
      rcases hjordanIdx_cases q with rfl | rfl | rfl <;>
      simp [e₀, e₁, e₂, A, D, jordanNilp_apply] <;> ring
  refine ⟨hBij, hA, hSpec, hW0, hNotWSucc, ?_⟩
  rintro ⟨X, Θhat, hΘ_bd, hev⟩
  let q₀ : HatIdx2 s 0 := ⟨0, ⟨0, by decide⟩⟩
  have hhat_uniq : ∀ q : HatIdx2 s 0, q = q₀ := by
    rintro ⟨l, u⟩
    have hl : l = 0 := Fin.ext (by have := l.isLt; omega)
    have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; simp [s] at this; omega)
    subst hl hu; rfl
  have hcard_hat : Fintype.card (HatIdx2 s 0) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨q₀, hhat_uniq⟩
  obtain ⟨M, hM_ev⟩ := (Matrix.isBigO_iff_entrywise.mp hΘ_bd q₀ q₀).bound
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' ^ 3 + 1 := by positivity
  have hIoo_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) (M' ^ 3 + 1)⁻¹ :=
    Ioo_mem_nhdsGT (inv_pos.mpr hM'_pos)
  obtain ⟨t, ⟨⟨ht0, ht_lt⟩, hM_t, hX_eq, hX_rk⟩⟩ :=
    (hIoo_ev.and (hM_ev.and hev)).exists
  have hmul_step (M : Matrix (HatIdx2 s 0) (HatIdx2 s 0) ℂ) :
      (A + (t : ℂ) • D) * (X t * M) = X t * (((t : ℂ) • Θhat t) * M) := by
    rw [← Matrix.mul_assoc, hX_eq, Matrix.mul_assoc]
  have hB3 : (A + (t : ℂ) • D) ^ 3 * X t = X t * ((t : ℂ) • Θhat t) ^ 3 := by
    calc
      (A + (t : ℂ) • D) ^ 3 * X t
        = (A + (t : ℂ) • D) * ((A + (t : ℂ) • D) * ((A + (t : ℂ) • D) * X t)) := by
            simp [pow_succ, Matrix.mul_assoc]
      _ = (A + (t : ℂ) • D) * ((A + (t : ℂ) • D) * (X t * ((t : ℂ) • Θhat t))) := by rw [hX_eq]
      _ = (A + (t : ℂ) • D) * (X t * (((t : ℂ) • Θhat t) * ((t : ℂ) • Θhat t))) := by
            rw [hmul_step]
      _ = X t * (((t : ℂ) • Θhat t) * (((t : ℂ) • Θhat t) * ((t : ℂ) • Θhat t))) := by
            rw [hmul_step]
      _ = X t * ((t : ℂ) • Θhat t) ^ 3 := by
            simp [pow_succ, Matrix.mul_assoc]
  rw [hcube (t : ℂ), Matrix.smul_mul, Matrix.one_mul] at hB3
  have hX_ne : X t ≠ 0 := by
    intro h0
    rw [h0, rank_zero, hcard_hat] at hX_rk
    exact zero_ne_one hX_rk
  have hex_r : ∃ r, X t r q₀ ≠ 0 := by
    by_contra! hall
    apply hX_ne
    ext r q
    rw [hhat_uniq q]
    exact hall r
  obtain ⟨r, hrq⟩ := hex_r
  have hentry := congrFun (congrFun hB3 r) q₀
  have hpow3_q₀ : (((t : ℂ) • Θhat t) ^ 3) q₀ q₀ = (t : ℂ) ^ 3 * (Θhat t q₀ q₀) ^ 3 := by
    have hmul1 : ∀ B₁ B₂ : Matrix (HatIdx2 s 0) (HatIdx2 s 0) ℂ,
        (B₁ * B₂) q₀ q₀ = B₁ q₀ q₀ * B₂ q₀ q₀ := fun B₁ B₂ ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single q₀]
      · intro q _ hq; exact absurd (hhat_uniq q) hq
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    rw [pow_succ, pow_two, hmul1, hmul1]
    simp [smul_eq_mul]
    ring
  have hrhs : (X t * ((t : ℂ) • Θhat t) ^ 3 : Matrix (JordanIdx s) (HatIdx2 s 0) ℂ) r q₀ =
      X t r q₀ * ((t : ℂ) ^ 3 * (Θhat t q₀ q₀) ^ 3) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single q₀]
    · rw [hpow3_q₀]
    · intro q _ hq; exact absurd (hhat_uniq q) hq
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  rw [hrhs, Matrix.smul_apply, smul_eq_mul, mul_comm ((t : ℂ) ^ 2)] at hentry
  have hscalar : (t : ℂ) ^ 2 = (t : ℂ) ^ 3 * (Θhat t q₀ q₀) ^ 3 :=
    mul_left_cancel₀ hrq hentry
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hunit_eq : (1 : ℂ) = (t : ℂ) * (Θhat t q₀ q₀) ^ 3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ht_ne)
    calc
      (t : ℂ) ^ 2 * 1 = (t : ℂ) ^ 2 := mul_one _
      _ = (t : ℂ) ^ 3 * (Θhat t q₀ q₀) ^ 3 := hscalar
      _ = (t : ℂ) ^ 2 * ((t : ℂ) * (Θhat t q₀ q₀) ^ 3) := by ring
  have hnorm1 : (1 : ℝ) = t * ‖Θhat t q₀ q₀‖ ^ 3 := by
    have hn := congrArg norm hunit_eq
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le] using hn
  have hΘ_le : ‖Θhat t q₀ q₀‖ ≤ M' := by
    have h1 : ‖Θhat t q₀ q₀‖ ≤ M := by simpa using hM_t
    exact h1.trans (le_max_left M 1)
  have hpow_le : ‖Θhat t q₀ q₀‖ ^ 3 ≤ M' ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) hΘ_le 3
  have hprod_lt : t * ‖Θhat t q₀ q₀‖ ^ 3 < 1 := by
    calc
      t * ‖Θhat t q₀ q₀‖ ^ 3 ≤ t * M' ^ 3 :=
        mul_le_mul_of_nonneg_left hpow_le ht0.le
      _ ≤ (M' ^ 3 + 1)⁻¹ * M' ^ 3 :=
        mul_le_mul_of_nonneg_right ht_lt.le (by positivity)
      _ < (M' ^ 3 + 1)⁻¹ * (M' ^ 3 + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hM'_pos)
      _ = 1 := inv_mul_cancel₀ hM'_pos.ne'
  linarith

/-- Concrete `k = 2`, `s = ![1, 1]`, `mc = Fin 1`, `ρ = 1` (`1`-based `ρ = 2`) fractional witness
with nonzero Jordan nilpotent block `jordanNilp ![1, 1] ≠ 0` and `t^{1/2}` perturbation, jointly
instantiating the hypotheses of the full invariant subspace expansion, the partial invariant
subspace expansion (splitting `+1` from `-1` in `Θ_2`), and the simple-eigenvector corollary. -/
theorem witness_theorem_2_fractional_fin_two :
    let s : Fin 2 → ℕ := ![1, 1]
    let Ξ : Matrix (JordanIdx s ⊕ Fin 1) (JordanIdx s) ℂ := fromRows 1 0
    let Ξc : Matrix (JordanIdx s ⊕ Fin 1) (Fin 1) ℂ := fromRows 0 1
    let A₂₂ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let A : Matrix (JordanIdx s ⊕ Fin 1) (JordanIdx s ⊕ Fin 1) ℂ :=
      fromBlocks (jordanNilp s) 0 0 A₂₂
    let D₁₁ : Matrix (JordanIdx s) (JordanIdx s) ℂ := Matrix.of fun p q ↦
      if (p.1 = 0 ∧ p.2.1.1 = 0 ∧ q.1 = 0 ∧ q.2.1.1 = 0) ∨
         (p.1 = 1 ∧ p.2.1.1 = 1 ∧ q.1 = 1 ∧ q.2.1.1 = 0) then 1 else 0
    let D₂₁ : Matrix (Fin 1) (JordanIdx s) ℂ := Matrix.of fun _ _ ↦ 1
    let D : Matrix (JordanIdx s ⊕ Fin 1) (JordanIdx s ⊕ Fin 1) ℂ :=
      fromBlocks D₁₁ 0 D₂₁ 0
    jordanNilp s ≠ 0 ∧
      Fintype.card (HatIdx2 s 1) = 2 ∧
      (hatV22 Ξ Ξc D 1).charpoly.rootMultiplicity 1 = 1 ∧
      ∃ (lam : ℝ → ℂ) (h : ℝ → JordanIdx s ⊕ Fin 1 → ℂ),
        (∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (A + (t : ℂ) • D) *ᵥ h t = lam t • h t ∧ h t ≠ 0) ∧
        ((fun t ↦ lam t - (t : ℂ) ^ ((1 : ℂ) / (2 : ℂ))) =O[𝓝[>] (0 : ℝ)]
          fun t ↦ (t : ℂ)) := by
  intro s Ξ Ξc A₂₂ A D₁₁ D₂₁ D
  let φ : Fin (s 1) → ℂ := fun _ ↦ 1
  obtain ⟨hN0, hBij, hAll, _⟩ := witness_jordan_riccati_fin_two_by_two
  obtain ⟨hW1, _, _⟩ := hAll 1
  have hWSucc1 : IsUnit (jordanWSucc Ξ Ξc D 1) :=
    (isUnit_jordanWSucc_iff Ξ Ξc D 1).mpr fun h ↦ absurd h (by omega)
  have hA : A * fromCols Ξ Ξc =
      fromCols Ξ Ξc * fromBlocks ((0 : ℂ) • 1 + jordanNilp s) 0 0 A₂₂ := by
    have hS1 : fromCols Ξ Ξc = 1 := by
      ext (p | c) (q | c') <;> simp [Ξ, Ξc, Matrix.one_apply]
    rw [hS1, Matrix.mul_one, Matrix.one_mul, zero_smul, zero_add]
  have hSpec : (0 : ℂ) ∉ spectrum ℂ A₂₂ := by
    rw [show A₂₂ = 1 from rfl, spectrum.one_eq]; simp
  have hS1_eq : jordanS Ξ Ξc D 1 1 = 1 := by
    have hS_col : fromCols Ξ Ξc = 1 := by
      ext (p | c) (q | c') <;> simp [Ξ, Ξc, Matrix.one_apply]
    have hinvS : jordanInv Ξ Ξc = 1 := by
      rw [jordanInv_eq_inv (by rw [hS_col]; exact isUnit_one), hS_col, inv_one]
    have hSig : jordanSigma Ξ Ξc = Ξ := by
      ext (p | c) q <;> simp [jordanSigma_apply, hinvS, Ξ, Matrix.one_apply, eq_comm]
    have hD11 : jordanD11 Ξ Ξc D = D₁₁ := by
      rw [jordanD11_def, hSig]
      simp [Ξ, D, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
        fromCols_mul_fromRows]
    ext u v
    have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; simp [s] at this; omega)
    have hv : v = ⟨0, by decide⟩ := Fin.ext (by have := v.isLt; simp [s] at this; omega)
    subst hu hv
    have hempty : IsEmpty (TailSuccTopIdx s 1) :=
      ⟨fun p ↦ by have := p.1.1.isLt; have : 1 < p.1.1.1 := p.1.2; omega⟩
    have hG0 : jordanWTopRight Ξ Ξc D 1 * jordanG Ξ Ξc D 1 1 = 0 := by
      ext x y; rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun p _ ↦ isEmptyElim p
    rw [jordanS_def, hG0, add_zero, jordanB_apply, hD11]
    simp [D₁₁]
  have hSimple : (jordanS Ξ Ξc D 1 1).charpoly.rootMultiplicity 1 = 1 := by
    rw [hS1_eq, Matrix.charpoly_one, Fintype.card_fin]
    have hs1 : s 1 = 1 := rfl
    rw [hs1, pow_one]
    exact Polynomial.rootMultiplicity_X_sub_C_self
  have hEig : jordanS Ξ Ξc D 1 1 *ᵥ φ = (1 : ℂ) • φ := by
    rw [hS1_eq, one_mulVec, one_smul]
  have hφ : φ ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, by decide⟩)
  have hcard : Fintype.card (HatIdx2 s 1) = 2 := by
    rw [Fintype.card_congr (hatIdx2Equiv s 1), Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    simp [s]
  obtain ⟨hmult, lam, h, _, _, hev, hlam_ord, _, _, _, _, _⟩ :=
    corollary_1_simple_eigenvector (lam₀ := 0) (γ := 1) (μ := 1) 1 hBij hA hSpec hW1 hWSucc1
      hSimple hEig hφ (by norm_num)
  refine ⟨hN0, hcard, hmult, lam, h, hev, ?_⟩
  refine hlam_ord.congr' (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun t ↦ ?_)
  · norm_num
  · dsimp only
    have hdiv : ((2 : ℂ) / ((1 : Fin 2).1 + 1 : ℂ)) = 1 := by norm_num
    rw [hdiv, Complex.cpow_one]

end CounterexampleAndWitness

end Papers.arxiv_2311_12219
