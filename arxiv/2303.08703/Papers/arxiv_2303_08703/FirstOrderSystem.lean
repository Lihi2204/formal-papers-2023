module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. A. Veliev, "On the differential
   operators of odd order with PT-symmetric periodic matrix coefficients", arXiv:2303.08703,
   https://arxiv.org/abs/2303.08703. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2303_08703.Basic
public import TauCeti.Analysis.ODE.DysonSeries

import PaperLib.Analysis.Matrix.HyperbolicSplitting
import PaperLib.Analysis.ODE.ComplexFloquet
import PaperLib.Analysis.ODE.LinearAsymptotics
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# First-Order Companion Reduction, Monodromy Determinant, and Floquet Modes

Reduces the `n`-th order `m × m` matrix eigenvalue ODE to a `1`-st order `nm × nm` companion
system, constructs the fundamental matrix and canonical `m × m` matrix solutions, proves equality
of the boundary-value and monodromy characteristic determinants, and establishes the Floquet
normal-form expansion, half-line `L²` decay of stable/unstable modes, uniform integer-knot jet
bounds, and hyperbolic `L²(ℝ)` uniqueness under standard Lean axioms.

## Main declarations
* `jetVec`, `companionMat`, `isODESolution_iff_hasDerivAt_jetVec`: companion reduction (`Eq. (9)`).
* `fundMatrix`, `solSubmoduleEquiv`, `finrank_solSubmodule`: propagator, dimension `nm`, uniqueness.
* `fundMatrixSol`, `det_fundMatrixSol_eq_det_fundMatrix_sub`,
  `det_fundMatrixSol_transpose_eq_det_fundMatrix_sub`: canonical matrix solutions and equivalence
  of characteristic equations `Eq. (8)` and `Eq. (11)`.
* `floquetMultipliers`, `IsFloquetMode`, `solSubmodule_eq_span_floquetModes`,
  `memLp_Ioi_of_floquetMode_im_pos`, `memLp_Iio_of_floquetMode_im_neg`,
  `exists_norm_jetVec_le_l2_Ioo`, `eq_zero_of_isODESolution_memLp_volume`: multipliers (`Eq. (11)`),
  quasiperiodic modes (`Eq. (12)`), Floquet normal form (`Eq. (10)`), half-line `L²` decay, and
  hyperbolic uniqueness (`Theorem 2(b)`, `main.tex` lines 241–324).
-/

public section
noncomputable section
namespace Papers.arxiv_2303_08703

open Filter MeasureTheory Polynomial Set TopologicalSpace
open scoped ENNReal Matrix Matrix.Norms.Operator Topology

/-! ### 1. First-Order Companion Reduction -/
section CompanionReduction

private lemma continuous_matrix_entry {I J : Type*} [Finite I] [Finite J] {M : ℝ → Matrix I J ℂ}
    (hM : Continuous M) (i : I) (j : J) : Continuous (fun x ↦ M x i j) := by
  cases nonempty_fintype I; cases nonempty_fintype J
  exact (⟨⟨fun A : Matrix I J ℂ ↦ A i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ :
    Matrix I J ℂ →ₗ[ℂ] ℂ).continuous_of_finiteDimensional.comp hM
private lemma continuous_matrix_of_apply {I J : Type*} [Finite I] [Finite J] {M : ℝ → Matrix I J ℂ}
    (h : ∀ i j, Continuous (fun x ↦ M x i j)) : Continuous M := by
  cases nonempty_fintype I; cases nonempty_fintype J
  exact (⟨⟨Matrix.of, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ :
    (I → J → ℂ) →ₗ[ℂ] Matrix I J ℂ).continuous_of_finiteDimensional.comp
      (continuous_pi fun i ↦ continuous_pi fun j ↦ h i j)
private lemma hasDerivAt_matrix_of_apply {I J : Type*} [Finite I] [Finite J]
    {M : ℝ → Matrix I J ℂ} {M' : Matrix I J ℂ} {x : ℝ}
    (h : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) x) : HasDerivAt M M' x := by
  cases nonempty_fintype I; cases nonempty_fintype J
  let L : (I → J → ℂ) →L[ℝ] Matrix I J ℂ := (⟨⟨Matrix.of, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ :
    (I → J → ℂ) →ₗ[ℂ] Matrix I J ℂ).toContinuousLinearMap.restrictScalars ℝ
  exact L.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j)
private lemma vec_sum_apply {ι : Type*} {m : ℕ} (s : Finset ι) (f : ι → Vec m) (a : Fin m) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := map_sum (EuclideanSpace.proj a) f s

/-- First-order jet vector `(y(x), y'(x), …, y^(n-1)(x))` indexed by `Fin n × Fin m`. -/
noncomputable def jetVec {n m : ℕ} (y : ℝ → Vec m) (x : ℝ) : Fin n × Fin m → ℂ :=
  fun p ↦ iteratedDeriv p.1.val y x p.2
/-- Definitional unfolding of `jetVec`. -/
theorem jetVec_def {n m : ℕ} (y : ℝ → Vec m) (x : ℝ) :
    jetVec (n := n) y x = fun p : Fin n × Fin m ↦ iteratedDeriv p.1.val y x p.2 := by rfl
/-- Coordinate evaluation of `jetVec`. -/
@[simp, grind =] theorem jetVec_apply {n m : ℕ} (y : ℝ → Vec m) (x : ℝ) (p : Fin n × Fin m) :
    jetVec y x p = iteratedDeriv p.1.val y x p.2 := by rfl
/-- The jet vector of `0` vanishes identically. -/
@[simp] theorem jetVec_zero {n m : ℕ} (x : ℝ) : jetVec (n := n) (0 : ℝ → Vec m) x = 0 := by
  ext p; change iteratedDeriv p.1.val (fun _ : ℝ ↦ (0 : Vec m)) x p.2 = 0
  rw [@iteratedDeriv_const ℝ _ (Vec m) _ _ p.1.val 0 x]; split_ifs <;> rfl
/-- Complex scalar homogeneity of `jetVec`. -/
theorem jetVec_smul {n m : ℕ} (c : ℂ) (y : ℝ → Vec m) (x : ℝ) :
    jetVec (n := n) (c • y) x = c • jetVec (n := n) y x := by
  ext p; simp [iteratedDeriv_const_smul_field]
/-- Companion matrix `A(x, λ)` associated to coefficients `P` and spectral parameter `lam`. -/
noncomputable def companionMat {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ)
    (x : ℝ) : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  Matrix.of fun ja kb ↦ if ja.1.val + 1 < n then
      if kb.1.val = ja.1.val + 1 ∧ ja.2 = kb.2 then 1 else 0
    else (-Complex.I) ^ n * ((if kb.1.val = 0 ∧ ja.2 = kb.2 then lam else 0) -
      Complex.I ^ (kb.1 : ℕ) * P kb.1.rev x ja.2 kb.2)
/-- Definitional unfolding of `companionMat`. -/
theorem companionMat_def {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ) (x : ℝ) :
    companionMat P lam x = Matrix.of fun ja kb ↦ if ja.1.val + 1 < n then
        if kb.1.val = ja.1.val + 1 ∧ ja.2 = kb.2 then 1 else 0
      else (-Complex.I) ^ n * ((if kb.1.val = 0 ∧ ja.2 = kb.2 then lam else 0) -
        Complex.I ^ (kb.1 : ℕ) * P kb.1.rev x ja.2 kb.2) := by rfl
/-- Entrywise evaluation of `companionMat`. -/
@[simp, grind =] theorem companionMat_apply {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (lam : ℂ) (x : ℝ) (ja kb : Fin n × Fin m) : companionMat P lam x ja kb =
      if ja.1.val + 1 < n then if kb.1.val = ja.1.val + 1 ∧ ja.2 = kb.2 then 1 else 0
      else (-Complex.I) ^ n * ((if kb.1.val = 0 ∧ ja.2 = kb.2 then lam else 0) -
        Complex.I ^ (kb.1 : ℕ) * P kb.1.rev x ja.2 kb.2) := by rfl
/-- Action of `companionMat P lam x` on `v` in a sub-top block row `j.val + 1 < n`. -/
theorem companionMat_mulVec_of_lt {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ)
    (x : ℝ) (v : Fin n × Fin m → ℂ) {j : Fin n} (hj : j.val + 1 < n) (a : Fin m) :
    (companionMat P lam x *ᵥ v) (j, a) = v (⟨j.val + 1, hj⟩, a) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (⟨j.val + 1, hj⟩, a)]
  · simp [companionMat_apply, hj]
  · intro kb _ hne; simp only [companionMat_apply, hj, ↓reduceIte, ite_mul, one_mul, zero_mul]
    exact ite_eq_right_iff.mpr fun ⟨hk, ha⟩ ↦ absurd (Prod.ext (Fin.ext hk) ha.symm) hne
  · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
/-- Action of `companionMat P lam x` on `v` in the final block row `j.val + 1 = n`. -/
theorem companionMat_mulVec_of_eq {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ)
    (x : ℝ) (v : Fin n × Fin m → ℂ) {j : Fin n} (hj : j.val + 1 = n) (a : Fin m) :
    (companionMat P lam x *ᵥ v) (j, a) = (-Complex.I) ^ n *
      (lam * v (⟨0, Nat.zero_lt_of_lt j.isLt⟩, a) -
        ∑ k : Fin n, Complex.I ^ (k : ℕ) * ∑ b : Fin m, P k.rev x a b * v (k, b)) := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt; have hnotlt : ¬ j.val + 1 < n := by omega
  rw [Matrix.mulVec, dotProduct]
  simp only [companionMat_apply, hnotlt, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
  congr 1; simp only [sub_mul, Finset.sum_sub_distrib]; congr 1
  · rw [Finset.sum_eq_single (⟨0, hn⟩, a)]
    · simp
    · intro kb _ hne; simp only [ite_mul, zero_mul]
      exact ite_eq_right_iff.mpr fun ⟨hk, ha⟩ ↦ absurd (Prod.ext (Fin.ext hk) ha.symm) hne
    · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum]
/-- Continuity of `companionMat P lam` when every coefficient `P k` is continuous. -/
theorem continuous_companionMat {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ)
    (hP_cont : ∀ k, Continuous (P k)) : Continuous (companionMat P lam) := by
  refine continuous_matrix_of_apply fun ja kb ↦ ?_; simp only [companionMat_apply]; split_ifs
  · exact continuous_const
  · exact continuous_const
  all_goals exact continuous_const.mul (continuous_const.sub
    (continuous_const.mul (continuous_matrix_entry (hP_cont kb.1.rev) ja.2 kb.2)))
/-- `1`-periodicity of `companionMat P lam` when every coefficient `P k` is `1`-periodic. -/
theorem periodic_companionMat {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ)
    (hP_per : ∀ k, Function.Periodic (P k) 1) : Function.Periodic (companionMat P lam) 1 :=
  fun x ↦ by ext ja kb; simp [companionMat_apply, hP_per kb.1.rev x]
private lemma neg_I_pow_mul_I_pow (n : ℕ) : (-Complex.I) ^ n * Complex.I ^ n = 1 := by
  rw [← mul_pow]; simp
private lemma hasDerivAt_vec_coord {m : ℕ} {f : ℝ → Vec m} {f' : Vec m} {x : ℝ}
    (hf : HasDerivAt f f' x) (a : Fin m) : HasDerivAt (fun s ↦ f s a) (f' a) x := by
  change HasDerivAt (⇑((EuclideanSpace.proj a).restrictScalars ℝ) ∘ f)
    (((EuclideanSpace.proj a).restrictScalars ℝ) f') x
  exact ((EuclideanSpace.proj a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hf
private lemma hasDerivAt_toLp_of_coord {m : ℕ} {g : ℝ → Fin m → ℂ} {g' : Fin m → ℂ} {x : ℝ}
    (hg : ∀ a : Fin m, HasDerivAt (fun s ↦ g s a) (g' a) x) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 (g s) : Vec m)) (WithLp.toLp 2 g' : Vec m) x := by
  let e : (Fin m → ℂ) →L[ℝ] Vec m := ((PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin m ↦ ℂ
    ).symm.toContinuousLinearMap).restrictScalars ℝ
  change HasDerivAt (⇑e ∘ g) (e g') x; exact e.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_pi.mpr hg)
/-- Every classical solution `IsODESolution P lam y` has `jetVec y` solving the companion system. -/
theorem hasDerivAt_jetVec_of_isODESolution {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    {lam : ℂ} {y : ℝ → Vec m} (hy : IsODESolution P lam y) (x : ℝ) :
    HasDerivAt (jetVec y) (companionMat P lam x *ᵥ jetVec y x) x := by
  obtain ⟨hy_diff, hy_ode⟩ := isODESolution_iff.mp hy; rw [hasDerivAt_pi]; rintro ⟨j, a⟩
  have hcoord : HasDerivAt (fun s ↦ jetVec (n := n) y s (j, a))
      (iteratedDeriv (j.val + 1) y x a) x :=
    hasDerivAt_vec_coord (by rw [iteratedDeriv_succ]; exact (hy_diff j x).hasDerivAt) a
  by_cases hj : j.val + 1 < n
  · rwa [companionMat_mulVec_of_lt P lam x (jetVec y x) hj a]
  · have hjeq : j.val + 1 = n := by omega
    rw [companionMat_mulVec_of_eq P lam x (jetVec y x) hjeq a]; rw [hjeq] at hcoord
    have heq := congrArg (fun v : Vec m ↦ v a) (hy_ode x)
    rw [diffExpr_def, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, vec_sum_apply] at heq
    simp only [PiLp.smul_apply, smul_eq_mul, matCLM_apply_coord] at heq
    rwa [← show iteratedDeriv n y x a = (-Complex.I) ^ n *
        (lam * jetVec y x (⟨0, Nat.zero_lt_of_lt j.isLt⟩, a) -
          ∑ k : Fin n, Complex.I ^ (k : ℕ) * ∑ b : Fin m, P k.rev x a b * jetVec y x (k, b)) by
      rw [← one_mul (iteratedDeriv n y x a), ← neg_I_pow_mul_I_pow n, mul_assoc,
        eq_sub_of_add_eq heq]; simp [jetVec_apply]]
private lemma iteratedDeriv_proj_of_hasDerivAt_companionMat {n m : ℕ}
    {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} (hn : 0 < n) {lam : ℂ} {X : ℝ → Fin n × Fin m → ℂ}
    (hX : ∀ x : ℝ, HasDerivAt X (companionMat P lam x *ᵥ X x) x) : ∀ (r : ℕ) (hr : r < n),
      iteratedDeriv r (fun x ↦ (WithLp.toLp 2 (fun a ↦ X x (⟨0, hn⟩, a)) : Vec m)) =
        fun x ↦ (WithLp.toLp 2 (fun a ↦ X x (⟨r, hr⟩, a)) : Vec m)
  | 0, _ => by ext x a; simp
  | r + 1, hr1 => by
      have hr : r < n := Nat.lt_of_succ_lt hr1
      ext x a; rw [iteratedDeriv_succ, iteratedDeriv_proj_of_hasDerivAt_companionMat hn hX r hr]
      exact congrArg (fun v : Vec m ↦ v a) (hasDerivAt_toLp_of_coord fun b ↦ by
        have hb := (hasDerivAt_pi.mp (hX x)) (⟨r, hr⟩, b)
        rwa [companionMat_mulVec_of_lt P lam x (X x) hr1 b] at hb).deriv
/-- Projecting the `0`-th block of any global solution `X` of the companion system yields a
classical `n`-th order solution `y` with `jetVec y = X`. -/
theorem isODESolution_of_hasDerivAt_companionMat {n m : ℕ}
    {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} (hn : 0 < n) {lam : ℂ} {X : ℝ → Fin n × Fin m → ℂ}
    (hX : ∀ x : ℝ, HasDerivAt X (companionMat P lam x *ᵥ X x) x) :
    let y : ℝ → Vec m := fun x ↦ WithLp.toLp 2 (fun a ↦ X x (⟨0, hn⟩, a))
    jetVec (n := n) y = X ∧ IsODESolution P lam y := by
  intro y; have hiter := iteratedDeriv_proj_of_hasDerivAt_companionMat hn hX
  refine ⟨by
    ext x ⟨k, a⟩; rw [jetVec_apply]; change (iteratedDeriv k.val y x) a = _
    rw [hiter k.val k.isLt], isODESolution_iff.mpr ⟨fun k x ↦ ?_, fun x ↦ ?_⟩⟩
  · rw [hiter k.val k.isLt]
    exact (hasDerivAt_toLp_of_coord fun a ↦ (hasDerivAt_pi.mp (hX x)) (k, a)).differentiableAt
  · have hlt : n - 1 < n := Nat.sub_lt hn zero_lt_one
    have heq_n : (⟨n - 1, hlt⟩ : Fin n).val + 1 = n := Nat.sub_add_cancel hn
    have hderiv_last : HasDerivAt (iteratedDeriv (n - 1) y)
        (WithLp.toLp 2 fun a ↦ (companionMat P lam x *ᵥ X x) (⟨n - 1, hlt⟩, a) : Vec m) x := by
      rw [hiter (n - 1) hlt]
      exact hasDerivAt_toLp_of_coord fun a ↦ (hasDerivAt_pi.mp (hX x)) (⟨n - 1, hlt⟩, a)
    ext a; rw [diffExpr_def, ← congrArg (fun r ↦ iteratedDeriv r y x) heq_n, iteratedDeriv_succ,
      hderiv_last.deriv, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, vec_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, matCLM_apply_coord]
    change Complex.I ^ n * (companionMat P lam x *ᵥ X x) (⟨n - 1, hlt⟩, a) +
      ∑ r : Fin n, Complex.I ^ (r : ℕ) * ∑ b : Fin m, P r.rev x a b * (iteratedDeriv r.val y x) b =
      lam * X x (⟨0, hn⟩, a)
    rw [companionMat_mulVec_of_eq P lam x (X x) heq_n a, ← mul_assoc, mul_comm (Complex.I ^ n),
      neg_I_pow_mul_I_pow, one_mul,
      show (∑ r : Fin n, Complex.I ^ (r : ℕ) *
          ∑ b : Fin m, P r.rev x a b * (iteratedDeriv r.val y x) b) =
        ∑ k : Fin n, Complex.I ^ (k : ℕ) * ∑ b : Fin m, P k.rev x a b * X x (k, b) from
        Finset.sum_congr rfl fun r _ ↦ by rw [hiter r.val r.isLt], sub_add_cancel]
/-- Equivalence between `IsODESolution P lam y` (`0 < n`) and the companion ODE for `jetVec y`. -/
theorem isODESolution_iff_hasDerivAt_jetVec {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hn : 0 < n) {lam : ℂ} {y : ℝ → Vec m} : IsODESolution P lam y ↔
      ∀ x : ℝ, HasDerivAt (jetVec y) (companionMat P lam x *ᵥ jetVec y x) x := by
  refine ⟨hasDerivAt_jetVec_of_isODESolution, fun hjet ↦ ?_⟩
  simpa only [show (fun x ↦ (WithLp.toLp 2 (fun a ↦ jetVec y x (⟨0, hn⟩, a)) : Vec m)) = y by
    ext x a; simp [jetVec_apply]] using (isODESolution_of_hasDerivAt_companionMat hn hjet).2
/-- Every classical solution `IsODESolution P lam y` (`0 < n`, continuous `P`) is `C^n`. -/
theorem contDiff_of_isODESolution {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) {lam : ℂ} {y : ℝ → Vec m} (hy : IsODESolution P lam y) :
    ContDiff ℝ n y := by
  obtain ⟨hy_diff, hy_ode⟩ := isODESolution_iff.mp hy
  have hcont_n : Continuous (iteratedDeriv n y) := by
    have hsum : ∀ s : Finset (Fin n), Continuous (fun x ↦ ∑ k ∈ s,
        Complex.I ^ (k : ℕ) • matCLM (P k.rev x) (iteratedDeriv (k : ℕ) y x)) := fun s ↦ by
      classical
      refine Finset.induction_on s (by simpa using continuous_const) fun a s ha ih ↦ ?_
      simp_rw [Finset.sum_insert ha]
      exact (((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := Vec m) (F := Vec m)).continuous.comp
        ((continuous_matCLM.comp (hP_cont a.rev)).prodMk (hy_diff a).continuous)).const_smul
        (Complex.I ^ (a : ℕ))).add ih
    rw [show iteratedDeriv n y = fun x ↦ (-Complex.I) ^ n • (lam • y x -
        ∑ k : Fin n, Complex.I ^ (k : ℕ) • matCLM (P k.rev x) (iteratedDeriv (k : ℕ) y x)) by
      ext x a; have heq := congrArg (fun v : Vec m ↦ v a) (hy_ode x)
      rw [diffExpr_def, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply] at heq
      rw [PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply]; simp only [smul_eq_mul] at heq ⊢
      rw [← one_mul (iteratedDeriv n y x a), ← neg_I_pow_mul_I_pow n, mul_assoc,
        eq_sub_of_add_eq heq]]
    exact (((by simpa using (hy_diff ⟨0, hn⟩).continuous : Continuous y).const_smul lam).sub
      (hsum Finset.univ)).const_smul ((-Complex.I) ^ n)
  have haux : ∀ k : ℕ, k ≤ n → ContDiff ℝ k (iteratedDeriv (n - k) y) := fun k hk ↦ by
    induction k with
    | zero => rw [Nat.sub_zero, Nat.cast_zero, contDiff_zero]; exact hcont_n
    | succ k ih =>
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        refine ⟨hy_diff ⟨n - (k + 1), by omega⟩, by simp, ?_⟩
        rw [show deriv (iteratedDeriv (n - (k + 1)) y) = iteratedDeriv (n - k) y by
          rw [← iteratedDeriv_succ]; exact congrArg (fun r ↦ iteratedDeriv r y) (by omega)]
        exact ih (by omega)
  simpa using haux n le_rfl
end CompanionReduction

/-! ### 2. Fundamental Matrix, Solution Space Dimension, and Uniqueness -/
section FundamentalMatrix
/-- Fundamental matrix `X(x, λ)` solving `X'(x, λ) = A(x, λ) X(x, λ)` with `X(0, λ) = 1`. -/
noncomputable def fundMatrix {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ)
    (x : ℝ) : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  TauCeti.dysonSeriesLeft (companionMat P lam) x
/-- Definitional unfolding of `fundMatrix`. -/
theorem fundMatrix_def {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ) (x : ℝ) :
    fundMatrix P lam x = TauCeti.dysonSeriesLeft (companionMat P lam) x := by rfl
/-- Initial condition `fundMatrix P lam 0 = 1`. -/
@[simp, grind =] theorem fundMatrix_zero {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (lam : ℂ) : fundMatrix P lam 0 = 1 := TauCeti.dysonSeriesLeft_zero (companionMat P lam)
/-- Continuity of `fundMatrix P lam` for continuous coefficients `P`. -/
theorem continuous_fundMatrix {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ)
    (hP_cont : ∀ k, Continuous (P k)) : Continuous (fundMatrix P lam) :=
  TauCeti.continuous_dysonSeriesLeft (continuous_companionMat P lam hP_cont)
/-- Matrix differential equation `X'(x, λ) = A(x, λ) X(x, λ)` for `fundMatrix`. -/
theorem hasDerivAt_fundMatrix {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ)
    (hP_cont : ∀ k, Continuous (P k)) (x : ℝ) :
    HasDerivAt (fundMatrix P lam) (companionMat P lam x * fundMatrix P lam x) x :=
  TauCeti.hasDerivAt_dysonSeriesLeft (continuous_companionMat P lam hP_cont) x
/-- Vector differential equation for `x ↦ fundMatrix P lam x *ᵥ v`. -/
theorem hasDerivAt_fundMatrix_mulVec {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ)
    (hP_cont : ∀ k, Continuous (P k)) (v : Fin n × Fin m → ℂ) (x : ℝ) :
    HasDerivAt (fun s ↦ fundMatrix P lam s *ᵥ v)
      (companionMat P lam x *ᵥ (fundMatrix P lam x *ᵥ v)) x :=
  TauCeti.hasDerivAt_dysonSeriesLeft_mulVec_complex (continuous_companionMat P lam hP_cont) v x
/-- Propagator formula `jetVec y x = fundMatrix P lam x *ᵥ jetVec y 0`. -/
theorem jetVec_eq_fundMatrix_mulVec {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} {lam : ℂ}
    (hP_cont : ∀ k, Continuous (P k)) {y : ℝ → Vec m} (hy : IsODESolution P lam y) (x : ℝ) :
    jetVec y x = fundMatrix P lam x *ᵥ jetVec y 0 :=
  TauCeti.eq_dysonSeriesLeft_mulVec_complex (continuous_companionMat P lam hP_cont)
    (hasDerivAt_jetVec_of_isODESolution hy) x
/-- Invertibility of `fundMatrix P lam x` at every `x : ℝ`. -/
theorem isUnit_fundMatrix {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ)
    (hP_cont : ∀ k, Continuous (P k)) (x : ℝ) : IsUnit (fundMatrix P lam x) :=
  TauCeti.isUnit_dysonSeriesLeft (continuous_companionMat P lam hP_cont) x
/-- Period-shift identity `X(x + 1, λ) = X(x, λ) X(1, λ)` under `1`-periodic coefficients. -/
theorem fundMatrix_add_one {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1) (x : ℝ) :
    fundMatrix P lam (x + 1) = fundMatrix P lam x * fundMatrix P lam 1 :=
  TauCeti.dysonSeriesLeft_add_of_periodic (continuous_companionMat P lam hP_cont)
    (periodic_companionMat P lam hP_per) x
/-- Natural-number period-shift identity `X(x + k, λ) = X(x, λ) X(1, λ)^k`. -/
theorem fundMatrix_add_natCast {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1) (x : ℝ) (k : ℕ) :
    fundMatrix P lam (x + k) = fundMatrix P lam x * fundMatrix P lam 1 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, fundMatrix_add_one P lam hP_cont hP_per,
        ih, mul_assoc, ← pow_succ]
/-- Integer-shift factorization `X(x + k, λ) = X(x, λ) X(1, λ)^k` in the unit group of matrices. -/
theorem fundMatrix_add_intCast {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1) (x : ℝ) (k : ℤ) :
    fundMatrix P lam (x + k) =
      fundMatrix P lam x * ((isUnit_fundMatrix P lam hP_cont 1).unit ^ k).val := by
  let u := (isUnit_fundMatrix P lam hP_cont 1).unit
  have hu : u.val = fundMatrix P lam 1 := IsUnit.unit_spec _
  change fundMatrix P lam (x + k) = fundMatrix P lam x * (u ^ k).val
  cases k with
  | ofNat k =>
      rw [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast, Units.val_pow_eq_pow_val, hu]
      exact fundMatrix_add_natCast P lam hP_cont hP_per x k
  | negSucc k =>
      have hpos := fundMatrix_add_natCast P lam hP_cont hP_per (x + Int.negSucc k) (k + 1)
      rw [show x + (Int.negSucc k : ℝ) + ((k + 1 : ℕ) : ℝ) = x by push_cast; ring] at hpos
      rw [zpow_negSucc, ← mul_one (fundMatrix P lam (x + Int.negSucc k)),
        ← show (u ^ (k + 1) * (u ^ (k + 1))⁻¹).val = 1 by simp, Units.val_mul,
        Units.val_pow_eq_pow_val, hu, ← mul_assoc, hpos]
/-- Integer-shift invariance of `IsODESolution` for `1`-periodic coefficients `P`. -/
theorem isODESolution_comp_add_intCast {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hP_per : ∀ k, Function.Periodic (P k) 1) {lam : ℂ} {y : ℝ → Vec m}
    (hy : IsODESolution P lam y) (k : ℤ) : IsODESolution P lam (fun x ↦ y (x + k)) := by
  obtain ⟨hy_diff, hy_ode⟩ := isODESolution_iff.mp hy
  refine isODESolution_iff.mpr ⟨fun r ↦ ?_, fun x ↦ ?_⟩
  · rw [iteratedDeriv_comp_add_const]
    exact (hy_diff r).comp (differentiable_id.add (differentiable_const _))
  · simpa only [diffExpr_def, iteratedDeriv_comp_add_const,
      show ∀ r : Fin n, P r.rev (x + k) = P r.rev x from fun r ↦ by
        simpa using (hP_per r.rev).int_mul k x] using hy_ode (x + k)
/-- Propagator relation `jetVec y (x + k) = fundMatrix P lam x *ᵥ jetVec y k` for integer shifts. -/
theorem jetVec_add_intCast {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} {lam : ℂ}
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1) {y : ℝ → Vec m}
    (hy : IsODESolution P lam y) (x : ℝ) (k : ℤ) :
    jetVec y (x + k) = fundMatrix P lam x *ᵥ jetVec y k := by
  have hjet : ∀ s : ℝ, jetVec (n := n) (fun t ↦ y (t + k)) s = jetVec (n := n) y (s + k) :=
    fun s ↦ by ext p; simp [jetVec_apply, iteratedDeriv_comp_add_const]
  have hprop := jetVec_eq_fundMatrix_mulVec hP_cont (isODESolution_comp_add_intCast hP_per hy k) x
  rwa [hjet x, hjet 0, zero_add] at hprop
/-- Discrete-time monodromy step `jetVec y (k + 1) = fundMatrix P lam 1 *ᵥ jetVec y k` (`k : ℤ`). -/
theorem jetVec_intCast_add_one {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} {lam : ℂ}
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1) {y : ℝ → Vec m}
    (hy : IsODESolution P lam y) (k : ℤ) :
    jetVec y (↑(k + 1) : ℝ) = fundMatrix P lam 1 *ᵥ jetVec y k := by
  rw [Int.cast_add, Int.cast_one, add_comm]; exact jetVec_add_intCast hP_cont hP_per hy 1 k
/-- Linear isomorphism between `solSubmodule P lam` and initial jet vectors at `x = 0` (`0 < n`). -/
noncomputable def solSubmoduleEquiv {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k)) (lam : ℂ) :
    solSubmodule P lam ≃ₗ[ℂ] (Fin n × Fin m → ℂ) where
  toFun y := jetVec y.1 0
  invFun v := ⟨fun x ↦ WithLp.toLp 2 (fun a ↦ (fundMatrix P lam x *ᵥ v) (⟨0, hn⟩, a)),
    mem_solSubmodule_iff.mpr (isODESolution_of_hasDerivAt_companionMat hn
      (hasDerivAt_fundMatrix_mulVec P lam hP_cont v)).2⟩
  left_inv y := by
    ext x a; simpa [jetVec_apply] using (congrFun (jetVec_eq_fundMatrix_mulVec hP_cont
      (mem_solSubmodule_iff.mp y.2) x) (⟨0, hn⟩, a)).symm
  right_inv v := by
    change jetVec (n := n) _ 0 = v
    rw [congrFun (isODESolution_of_hasDerivAt_companionMat hn
      (hasDerivAt_fundMatrix_mulVec P lam hP_cont v)).1 0, fundMatrix_zero, Matrix.one_mulVec]
  map_add' y₁ y₂ := by
    ext ⟨k, a⟩
    have hjet_add := (isODESolution_of_hasDerivAt_companionMat hn (X := fun s ↦
      jetVec (n := n) y₁.1 s + jetVec (n := n) y₂.1 s) fun x ↦ by
        rw [Matrix.mulVec_add]
        exact (hasDerivAt_jetVec_of_isODESolution (mem_solSubmodule_iff.mp y₁.2) x).add
          (hasDerivAt_jetVec_of_isODESolution (mem_solSubmodule_iff.mp y₂.2) x)).1
    rw [show (fun x ↦ (WithLp.toLp 2 (fun b ↦ (jetVec (n := n) y₁.1 x +
      jetVec (n := n) y₂.1 x) (⟨0, hn⟩, b)) : Vec m)) = y₁.1 + y₂.1 by
      ext x b; simp [jetVec_apply]] at hjet_add
    exact congrFun (congrFun hjet_add 0) (k, a)
  map_smul' c y := by simpa using jetVec_smul (n := n) c y.1 0
/-- Evaluation of `solSubmoduleEquiv` at `y ∈ solSubmodule P lam`. -/
@[simp] theorem solSubmoduleEquiv_apply {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k)) (lam : ℂ) (y : solSubmodule P lam) :
    solSubmoduleEquiv P hn hP_cont lam y = jetVec y.1 0 := by rfl
/-- Evaluation of `(solSubmoduleEquiv P hn hP_cont lam).symm` at `v` and `x`. -/
@[simp] theorem solSubmoduleEquiv_symm_apply {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k)) (lam : ℂ) (v : Fin n × Fin m → ℂ) (x : ℝ) :
    ((solSubmoduleEquiv P hn hP_cont lam).symm v).1 x =
      WithLp.toLp 2 (fun a ↦ (fundMatrix P lam x *ᵥ v) (⟨0, hn⟩, a)) := by rfl
/-- Jet vector of `(solSubmoduleEquiv P hn hP_cont lam).symm v` at `x : ℝ`. -/
theorem jetVec_solSubmoduleEquiv_symm {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k)) (lam : ℂ) (v : Fin n × Fin m → ℂ) (x : ℝ) :
    jetVec ((solSubmoduleEquiv P hn hP_cont lam).symm v).1 x = fundMatrix P lam x *ᵥ v :=
  congrFun (isODESolution_of_hasDerivAt_companionMat hn
    (hasDerivAt_fundMatrix_mulVec P lam hP_cont v)).1 x
/-- Finite-dimensionality of `solSubmodule P lam` (`0 < n`, continuous coefficients). -/
theorem finiteDimensional_solSubmodule {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k)) (lam : ℂ) :
    FiniteDimensional ℂ (solSubmodule P lam) :=
  (solSubmoduleEquiv P hn hP_cont lam).symm.finiteDimensional
/-- Dimension formula `dim_ℂ S(λ) = n * m` (`0 < n`, continuous coefficients). -/
theorem finrank_solSubmodule {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (lam : ℂ) :
    Module.finrank ℂ (solSubmodule P lam) = n * m := by
  rw [(solSubmoduleEquiv P hn hP_cont lam).finrank_eq, Module.finrank_pi, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
/-- Any classical solution `IsODESolution P lam y` (`0 < n`) vanishing a.e. on `(a, b)` is `0`. -/
theorem eq_zero_of_isODESolution_ae_eq_zero_Ioo_of_lt {n m : ℕ}
    {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    {lam : ℂ} {y : ℝ → Vec m} (hy : IsODESolution P lam y) {a b : ℝ} (hab : a < b)
    (hzero : y =ᵐ[volume.restrict (Set.Ioo a b)] 0) : y = 0 := by
  have hy_cont : Continuous y := by simpa using ((isODESolution_iff.mp hy).1 ⟨0, hn⟩).continuous
  let c : ℝ := (a + b) / 2
  have hev : y =ᶠ[𝓝 c] (0 : ℝ → Vec m) := Filter.eventuallyEq_of_mem
    (isOpen_Ioo.mem_nhds ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩)
    (Measure.eqOn_of_ae_eq hzero hy_cont.continuousOn continuousOn_const
      (by rw [isOpen_Ioo.interior_eq]; exact subset_closure))
  have hjet_c : fundMatrix P lam c *ᵥ jetVec (n := n) y 0 = 0 := by
    rw [← jetVec_eq_fundMatrix_mulVec hP_cont hy c]; ext ⟨k, i⟩
    rw [jetVec_apply, hev.iteratedDeriv_eq k]; exact congrFun (jetVec_zero (n := n) c) (k, i)
  let u := (isUnit_fundMatrix P lam hP_cont c).unit
  have hjet0 : jetVec (n := n) y 0 = 0 := by
    calc jetVec (n := n) y 0 = (u⁻¹ * u).val *ᵥ jetVec (n := n) y 0 := by simp
      _ = u⁻¹.val *ᵥ (fundMatrix P lam c *ᵥ jetVec (n := n) y 0) := by
          rw [Units.val_mul, Matrix.mulVec_mulVec, IsUnit.unit_spec]
      _ = 0 := by rw [hjet_c, Matrix.mulVec_zero]
  exact congrArg Subtype.val ((solSubmoduleEquiv P hn hP_cont lam).injective
    (a₁ := ⟨y, mem_solSubmodule_iff.mpr hy⟩) (a₂ := 0) (by simpa using hjet0))
/-- Uniqueness of classical ODE solutions from a.e. vanishing on `(0, 1)`. -/
theorem eq_zero_of_isODESolution_ae_eq_zero_Ioo {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k)) {lam : ℂ} {y : ℝ → Vec m}
    (hy : IsODESolution P lam y) (hzero : y =ᵐ[volume.restrict (Set.Ioo 0 1)] 0) : y = 0 :=
  eq_zero_of_isODESolution_ae_eq_zero_Ioo_of_lt hn hP_cont hy zero_lt_one hzero
/-- Uniqueness of classical ODE solutions from a.e. vanishing on `(0, ∞)`. -/
theorem eq_zero_of_isODESolution_ae_eq_zero_Ioi {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k)) {lam : ℂ} {y : ℝ → Vec m}
    (hy : IsODESolution P lam y) (hzero : y =ᵐ[volume.restrict (Set.Ioi 0)] 0) : y = 0 :=
  eq_zero_of_isODESolution_ae_eq_zero_Ioo hn hP_cont hy
    (ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioi_self hzero)
/-- Uniqueness of classical ODE solutions from a.e. vanishing on `(-∞, 0)`. -/
theorem eq_zero_of_isODESolution_ae_eq_zero_Iio {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k)) {lam : ℂ} {y : ℝ → Vec m}
    (hy : IsODESolution P lam y) (hzero : y =ᵐ[volume.restrict (Set.Iio 0)] 0) : y = 0 :=
  eq_zero_of_isODESolution_ae_eq_zero_Ioo_of_lt hn hP_cont hy (neg_lt_zero.mpr zero_lt_one)
    (ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Iio_self hzero)
end FundamentalMatrix

/-! ### 3. Matrix Fundamental Solutions and Characteristic Determinant Identity -/
section MatrixSolutions
/-- Canonical `m × m` matrix solution `Y_k(x, λ)` (`k : Fin n`) extracted from `fundMatrix`. -/
noncomputable def fundMatrixSol {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ)
    (k : Fin n) (x : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a b ↦ fundMatrix P lam x (⟨0, Nat.zero_lt_of_lt k.isLt⟩, a) (k, b)
/-- Definitional unfolding of `fundMatrixSol`. -/
theorem fundMatrixSol_def {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ) (k : Fin n)
    (x : ℝ) : fundMatrixSol P lam k x =
      Matrix.of fun a b ↦ fundMatrix P lam x (⟨0, Nat.zero_lt_of_lt k.isLt⟩, a) (k, b) := by rfl
/-- Entrywise evaluation of `fundMatrixSol`. -/
@[simp, grind =] theorem fundMatrixSol_apply {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (lam : ℂ) (k : Fin n) (x : ℝ) (a b : Fin m) : fundMatrixSol P lam k x a b =
      fundMatrix P lam x (⟨0, Nat.zero_lt_of_lt k.isLt⟩, a) (k, b) := by rfl
private lemma fundMatrix_mulVec_single {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (lam : ℂ) (x : ℝ) (ja kb : Fin n × Fin m) :
    (fundMatrix P lam x *ᵥ Pi.single kb 1) ja = fundMatrix P lam x ja kb := by
  rw [Matrix.mulVec, dotProduct,
    Fintype.sum_eq_single kb (fun q hq ↦ by simp [Pi.single_eq_of_ne hq])]; simp
/-- Each column `b : Fin m` of `fundMatrixSol P lam k` satisfies `IsODESolution P lam`. -/
theorem isODESolution_fundMatrixSol_col {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hP_cont : ∀ r, Continuous (P r)) (lam : ℂ) (k : Fin n) (b : Fin m) :
    IsODESolution P lam (fun x ↦ WithLp.toLp 2 (fun a ↦ fundMatrixSol P lam k x a b)) := by
  have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
  rw [show (fun x ↦ (WithLp.toLp 2 (fun a ↦ fundMatrixSol P lam k x a b) : Vec m)) =
      ((solSubmoduleEquiv P hn hP_cont lam).symm (Pi.single (k, b) 1)).1 by
    ext x a; simp [fundMatrixSol_apply, fundMatrix_mulVec_single]]
  exact mem_solSubmodule_iff.mp ((solSubmoduleEquiv P hn hP_cont lam).symm (Pi.single (k, b) 1)).2
private lemma iteratedDeriv_fundMatrixSol_aux {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hP_cont : ∀ r, Continuous (P r)) (lam : ℂ) (k : Fin n) : ∀ (r : ℕ) (hr : r < n),
      iteratedDeriv r (fundMatrixSol P lam k) =
        fun x ↦ Matrix.of fun a b ↦ fundMatrix P lam x (⟨r, hr⟩, a) (k, b)
  | 0, _ => by ext x a b; simp [fundMatrixSol_apply]
  | r + 1, hr1 => by
      have hr : r < n := Nat.lt_of_succ_lt hr1
      ext x a b; rw [iteratedDeriv_succ, iteratedDeriv_fundMatrixSol_aux P hP_cont lam k r hr]
      exact congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M a b) (hasDerivAt_matrix_of_apply
        fun a' b' ↦ by
          have hvec := (hasDerivAt_pi.mp
            (hasDerivAt_fundMatrix_mulVec P lam hP_cont (Pi.single (k, b') 1) x)) (⟨r, hr⟩, a')
          rw [companionMat_mulVec_of_lt P lam x _ hr1 a', fundMatrix_mulVec_single] at hvec
          simpa [fundMatrix_mulVec_single] using hvec).deriv
/-- The `j`-th derivative of `fundMatrixSol P lam k` (`j : Fin n`) is the `(j, k)` block. -/
theorem iteratedDeriv_fundMatrixSol {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hP_cont : ∀ r, Continuous (P r)) (lam : ℂ) (j k : Fin n) (x : ℝ) :
    iteratedDeriv (j : ℕ) (fundMatrixSol P lam k) x =
      Matrix.of fun a b ↦ fundMatrix P lam x (j, a) (k, b) :=
  congrFun (iteratedDeriv_fundMatrixSol_aux P hP_cont lam k j.val j.isLt) x
/-- Initial-value conditions `Y_k^(j)(0, λ) = δ_{j, k} I_m` for `j, k : Fin n`. -/
theorem iteratedDeriv_fundMatrixSol_zero {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hP_cont : ∀ r, Continuous (P r)) (lam : ℂ) (j k : Fin n) :
    iteratedDeriv (j : ℕ) (fundMatrixSol P lam k) 0 = if j = k then 1 else 0 := by
  rw [iteratedDeriv_fundMatrixSol P hP_cont lam j k 0, fundMatrix_zero]
  ext a b; by_cases hjk : j = k <;> [subst hjk; skip] <;> simp [Matrix.one_apply, *]
/-- Matrix differential equation satisfied by `fundMatrixSol P lam k`. -/
theorem fundMatrixSol_ode {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hP_cont : ∀ r, Continuous (P r)) (lam : ℂ) (k : Fin n) (x : ℝ) :
    Complex.I ^ n • iteratedDeriv n (fundMatrixSol P lam k) x + ∑ r : Fin n,
      Complex.I ^ (r : ℕ) • (P r.rev x * iteratedDeriv (r : ℕ) (fundMatrixSol P lam k) x) =
      lam • fundMatrixSol P lam k x := by
  have hn : 0 < n := Nat.zero_lt_of_lt k.isLt; have hlt : n - 1 < n := Nat.sub_lt hn zero_lt_one
  have heq_n : (⟨n - 1, hlt⟩ : Fin n).val + 1 = n := Nat.sub_add_cancel hn
  have hderiv_last : HasDerivAt (iteratedDeriv (n - 1) (fundMatrixSol P lam k))
      (Matrix.of fun a b ↦ (companionMat P lam x *ᵥ
        (fundMatrix P lam x *ᵥ Pi.single (k, b) 1)) (⟨n - 1, hlt⟩, a)) x := by
    rw [iteratedDeriv_fundMatrixSol_aux P hP_cont lam k (n - 1) hlt]
    exact hasDerivAt_matrix_of_apply fun a b ↦ by
      simpa [fundMatrix_mulVec_single] using (hasDerivAt_pi.mp
        (hasDerivAt_fundMatrix_mulVec P lam hP_cont (Pi.single (k, b) 1) x)) (⟨n - 1, hlt⟩, a)
  ext a b; rw [← congrArg (fun r ↦ iteratedDeriv r (fundMatrixSol P lam k) x) heq_n,
    iteratedDeriv_succ, hderiv_last.deriv]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.of_apply, smul_eq_mul, companionMat_mulVec_of_eq P lam x _ heq_n a,
    fundMatrix_mulVec_single, iteratedDeriv_fundMatrixSol P hP_cont lam _ k x, fundMatrixSol_apply]
  rw [← mul_assoc, mul_comm (Complex.I ^ n), neg_I_pow_mul_I_pow, one_mul, sub_add_cancel]
/-- Exact identity between the block boundary matrix of `fundMatrixSol` and `X(1, λ) - μI`. -/
theorem matrix_fundMatrixSol_eq_fundMatrix_sub {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hP_cont : ∀ r, Continuous (P r)) (lam μ : ℂ) :
    Matrix.of (fun νa jb : Fin n × Fin m ↦ (iteratedDeriv (νa.1 : ℕ) (fundMatrixSol P lam jb.1) 1 -
      μ • iteratedDeriv (νa.1 : ℕ) (fundMatrixSol P lam jb.1) 0) νa.2 jb.2) =
      fundMatrix P lam 1 - μ • 1 := by
  ext ⟨ν, a⟩ ⟨j, b⟩; rw [Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
    iteratedDeriv_fundMatrixSol P hP_cont lam ν j 1,
    iteratedDeriv_fundMatrixSol_zero P hP_cont lam ν j]
  by_cases hνj : ν = j <;> [subst hνj; skip] <;> simp [Matrix.one_apply, *]
/-- Equality between the boundary-value determinant and `(fundMatrix P lam 1 - μ • 1).det`. -/
theorem det_fundMatrixSol_eq_det_fundMatrix_sub {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hP_cont : ∀ r, Continuous (P r)) (lam μ : ℂ) :
    (Matrix.of fun νa jb : Fin n × Fin m ↦ (iteratedDeriv (νa.1 : ℕ) (fundMatrixSol P lam jb.1) 1 -
      μ • iteratedDeriv (νa.1 : ℕ) (fundMatrixSol P lam jb.1) 0) νa.2 jb.2).det =
      (fundMatrix P lam 1 - μ • 1).det := by
  rw [matrix_fundMatrixSol_eq_fundMatrix_sub P hP_cont lam μ]
/-- Transpose-indexed boundary-value determinant matches `(fundMatrix P lam 1 - μ • 1).det`. -/
theorem det_fundMatrixSol_transpose_eq_det_fundMatrix_sub {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ r, Continuous (P r)) (lam μ : ℂ) :
    (Matrix.of fun jb νa : Fin n × Fin m ↦ (iteratedDeriv (νa.1 : ℕ) (fundMatrixSol P lam jb.1) 1 -
      μ • iteratedDeriv (νa.1 : ℕ) (fundMatrixSol P lam jb.1) 0) νa.2 jb.2).det =
      (fundMatrix P lam 1 - μ • 1).det := by
  rw [show (Matrix.of fun jb νa : Fin n × Fin m ↦
      (iteratedDeriv (νa.1 : ℕ) (fundMatrixSol P lam jb.1) 1 -
        μ • iteratedDeriv (νa.1 : ℕ) (fundMatrixSol P lam jb.1) 0) νa.2 jb.2) =
      (fundMatrix P lam 1 - μ • 1).transpose by
    rw [← matrix_fundMatrixSol_eq_fundMatrix_sub P hP_cont lam μ]; rfl, Matrix.det_transpose]
end MatrixSolutions

/-! ### 4. Floquet Multipliers, Floquet Normal Form, and Hyperbolic Decay -/
section FloquetTheory
/-- Set `M(λ)` of Floquet multipliers: roots `μ : ℂ` of `det (fundMatrix P lam 1 - μ • 1) = 0`. -/
def floquetMultipliers {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ) : Set ℂ :=
  {μ : ℂ | (fundMatrix P lam 1 - μ • 1).det = 0}
/-- Definitional unfolding of `floquetMultipliers`. -/
theorem floquetMultipliers_def {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ) :
    floquetMultipliers P lam = {μ : ℂ | (fundMatrix P lam 1 - μ • 1).det = 0} := by rfl
/-- Membership characterization for `floquetMultipliers`. -/
@[simp, grind =] theorem mem_floquetMultipliers_iff {n m : ℕ}
    {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} {lam μ : ℂ} :
    μ ∈ floquetMultipliers P lam ↔ (fundMatrix P lam 1 - μ • 1).det = 0 := by rfl
/-- Equivalence between `μ ∈ floquetMultipliers P lam` and `(X(1, λ)).charpoly.IsRoot μ`. -/
theorem mem_floquetMultipliers_iff_isRoot_charpoly {n m : ℕ}
    {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} {lam μ : ℂ} :
    μ ∈ floquetMultipliers P lam ↔ (fundMatrix P lam 1).charpoly.IsRoot μ := by
  rw [mem_floquetMultipliers_iff, Polynomial.IsRoot.def, Matrix.eval_charpoly,
    show Matrix.scalar (Fin n × Fin m) μ - fundMatrix P lam 1 = -(fundMatrix P lam 1 - μ • 1) by
      ext ja kb; by_cases h : ja = kb <;> simp [h, Matrix.scalar_apply],
    Matrix.det_neg, mul_eq_zero]
  exact (or_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))).symm
/-- Zero is never a Floquet multiplier when `P` is continuous (`X(1, λ)` is invertible). -/
theorem zero_notMem_floquetMultipliers {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hP_cont : ∀ k, Continuous (P k)) (lam : ℂ) : (0 : ℂ) ∉ floquetMultipliers P lam := by
  rw [mem_floquetMultipliers_iff, zero_smul, sub_zero]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_fundMatrix P lam hP_cont 1)).ne_zero
/-- Quasiperiodic solution characterization of Floquet multipliers (`0 < n`, `1`-periodic `P`). -/
theorem mem_floquetMultipliers_iff_exists_quasiperiodic_sol {n m : ℕ}
    {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (hP_per : ∀ k, Function.Periodic (P k) 1) {lam μ : ℂ} : μ ∈ floquetMultipliers P lam ↔
      ∃ y ∈ solSubmodule P lam, y ≠ 0 ∧ ∀ x : ℝ, y (x + 1) = μ • y x := by
  rw [show (μ ∈ floquetMultipliers P lam) ↔ ∃ v : Fin n × Fin m → ℂ, v ≠ 0 ∧
      TauCeti.dysonSeriesLeft (companionMat P lam) 1 *ᵥ v = μ • v by
    rw [mem_floquetMultipliers_iff, ← fundMatrix_def, ← Matrix.exists_mulVec_eq_zero_iff]
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero],
    ← TauCeti.exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff_complex
      (continuous_companionMat P lam hP_cont) (periodic_companionMat P lam hP_per) μ]
  refine ⟨fun ⟨X, hX_ne, hX_deriv, hX_per⟩ ↦ ?_, fun ⟨y, hy_mem, hy_ne, hy_per⟩ ↦ ?_⟩
  · obtain ⟨hjet, hy_sol⟩ := isODESolution_of_hasDerivAt_companionMat hn hX_deriv
    refine ⟨_, mem_solSubmodule_iff.mpr hy_sol, fun hy0 ↦ hX_ne ?_,
      fun x ↦ by ext a; exact congrFun (hX_per x) (⟨0, hn⟩, a)⟩
    rw [← hjet, hy0]; ext s p; exact congrFun (jetVec_zero (n := n) s) p
  · refine ⟨jetVec (n := n) y, fun hjet0 ↦ hy_ne
      (by ext x a; simpa [jetVec_apply] using congrFun (congrFun hjet0 x) (⟨0, hn⟩, a)),
      hasDerivAt_jetVec_of_isODESolution (mem_solSubmodule_iff.mp hy_mem), fun x ↦ ?_⟩
    ext ⟨k, a⟩; simpa [jetVec_apply, iteratedDeriv_comp_add_const,
      iteratedDeriv_const_smul_field] using
      congrArg (fun f : ℝ → Vec m ↦ iteratedDeriv k.val f x a) (funext hy_per)
private lemma quasiperiodic_iff_exists_periodic_aux {m : ℕ} (t : ℂ) (y : ℝ → Vec m) :
    (∀ x : ℝ, y (x + 1) = Complex.exp (Complex.I * t) • y x) ↔ ∃ p : ℝ → Vec m,
      Function.Periodic p 1 ∧ ∀ x : ℝ, y x = Complex.exp (Complex.I * t * x) • p x := by
  refine ⟨fun hy ↦ ⟨fun x ↦ Complex.exp (-(Complex.I * t * x)) • y x, fun x ↦ ?_, fun x ↦ ?_⟩, ?_⟩
  · push_cast; rw [hy x, smul_smul, ← Complex.exp_add]; congr 2; ring
  · rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
  · rintro ⟨p, hp_per, hy_eq⟩ x; rw [hy_eq (x + 1), hy_eq x, hp_per x, smul_smul]
    push_cast; rw [← Complex.exp_add]; congr 2; ring
/-- Bloch-envelope characterization of `exp(i t) ∈ M(λ)` via `1`-periodic envelopes. -/
theorem mem_floquetMultipliers_exp_iff_exists_periodic_sol {n m : ℕ}
    {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (hP_per : ∀ k, Function.Periodic (P k) 1) {lam t : ℂ} :
    Complex.exp (Complex.I * t) ∈ floquetMultipliers P lam ↔ ∃ y ∈ solSubmodule P lam, y ≠ 0 ∧
      ∃ p : ℝ → Vec m, Function.Periodic p 1 ∧
        ∀ x : ℝ, y x = Complex.exp (Complex.I * t * x) • p x := by
  rw [mem_floquetMultipliers_iff_exists_quasiperiodic_sol hn hP_cont hP_per]
  exact exists_congr fun y ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ quasiperiodic_iff_exists_periodic_aux t y
/-- Elementary Floquet-Jordan mode `y(x) = exp(i t x) ∑_{j = 0}^s x^j p_j(x)` with
`exp(i t) ∈ floquetMultipliers P lam` and continuous `1`-periodic vector coefficients `p_j`. -/
def IsFloquetMode {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ)
    (y : ℝ → Vec m) : Prop :=
  ∃ (t : ℂ) (s : ℕ) (p : Fin (s + 1) → ℝ → Vec m),
    Complex.exp (Complex.I * t) ∈ floquetMultipliers P lam ∧
    (∀ j, Continuous (p j) ∧ Function.Periodic (p j) 1) ∧
    ∀ x : ℝ, y x = Complex.exp (Complex.I * t * x) • ∑ j : Fin (s + 1), (x : ℂ) ^ (j : ℕ) • p j x
/-- Definitional unfolding of `IsFloquetMode`. -/
theorem isFloquetMode_def {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ)
    (y : ℝ → Vec m) : IsFloquetMode P lam y = ∃ (t : ℂ) (s : ℕ) (p : Fin (s + 1) → ℝ → Vec m),
      Complex.exp (Complex.I * t) ∈ floquetMultipliers P lam ∧
      (∀ j, Continuous (p j) ∧ Function.Periodic (p j) 1) ∧ ∀ x : ℝ, y x =
        Complex.exp (Complex.I * t * x) • ∑ j : Fin (s + 1), (x : ℂ) ^ (j : ℕ) • p j x := by rfl
/-- Membership characterization for `IsFloquetMode`. -/
@[simp, grind =] theorem isFloquetMode_iff {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    {lam : ℂ} {y : ℝ → Vec m} : IsFloquetMode P lam y ↔
      ∃ (t : ℂ) (s : ℕ) (p : Fin (s + 1) → ℝ → Vec m),
        Complex.exp (Complex.I * t) ∈ floquetMultipliers P lam ∧
        (∀ j, Continuous (p j) ∧ Function.Periodic (p j) 1) ∧ ∀ x : ℝ, y x =
          Complex.exp (Complex.I * t * x) • ∑ j : Fin (s + 1), (x : ℂ) ^ (j : ℕ) • p j x := by rfl
private noncomputable def mulVecAlgHom (N : Type*) [Fintype N] [DecidableEq N] :
    Matrix N N ℂ →ₐ[ℂ] ((N → ℂ) →L[ℂ] (N → ℂ)) where
  toFun M := M.mulVecLin.toContinuousLinearMap
  map_one' := by ext v i; simp
  map_mul' M₁ M₂ := by ext v i; simp [Matrix.mulVec_mulVec]
  map_zero' := by ext v i; simp
  map_add' M₁ M₂ := by ext v i; simp
  commutes' c := by ext v i; simp [Algebra.algebraMap_eq_smul_one]
private lemma exp_algHom_apply {n m : ℕ} {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (φ : B →ₐ[ℂ] ((Fin n × Fin m → ℂ) →L[ℂ] (Fin n × Fin m → ℂ)))
    (hφ : Continuous φ) (M : B) (v : Fin n × Fin m → ℂ) :
    φ (NormedSpace.exp M) v = NormedSpace.exp (φ M) v := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ ((Fin n × Fin m → ℂ) →L[ℂ] (Fin n × Fin m → ℂ)) :=
    .restrictScalars ℚ ℂ _
  exact congrFun (congrArg DFunLike.coe (NormedSpace.map_exp φ hφ M)) v
private lemma exists_eigenvector_of_pow_sub_smul_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (α : ℂ) :
    ∀ (k : ℕ) {v : V}, v ≠ 0 → ((T - α • 1) ^ k) v = 0 → ∃ w : V, w ≠ 0 ∧ T w = α • w
  | 0, _, hv, h0 => absurd h0 hv
  | k + 1, v, hv, h0 => by
      by_cases h1 : (T - α • 1) v = 0
      · exact ⟨v, hv, sub_eq_zero.mp (by simpa [LinearMap.sub_apply] using h1)⟩
      · exact exists_eigenvector_of_pow_sub_smul_eq_zero T α k h1
          (by rwa [pow_succ, mul_apply_eq_comp] at h0)

/-- Floquet normal-form theorem (`0 < n`, continuous `1`-periodic coefficients): `solSubmodule`
is spanned over `ℂ` by elementary Floquet-Jordan modes satisfying `IsFloquetMode P lam`. -/
theorem solSubmodule_eq_span_floquetModes {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    (lam : ℂ) : Submodule.span ℂ {y | y ∈ solSubmodule P lam ∧ IsFloquetMode P lam y} =
      solSubmodule P lam := by
  refine le_antisymm (Submodule.span_le.mpr fun y hy ↦ hy.1) ?_
  obtain ⟨P_fl, Q, hfl, _, hP_deriv⟩ :=
    TauCeti.exists_isFloquetRepresentation_of_continuous_periodic
      (continuous_companionMat P lam hP_cont) one_ne_zero (periodic_companionMat P lam hP_per)
  obtain ⟨hP_fl_per, _, hfl_eq⟩ := TauCeti.isFloquetRepresentation_iff.mp hfl
  have hP_fl_cont : Continuous P_fl :=
    continuous_iff_continuousAt.mpr fun x ↦ (hP_deriv x).continuousAt
  have hmonodromy := hfl.dysonSeriesLeft_period; rw [one_smul, ← fundMatrix_def] at hmonodromy
  let E_clm := (Fin n × Fin m → ℂ) →L[ℂ] (Fin n × Fin m → ℂ); let φ := mulVecAlgHom (Fin n × Fin m)
  have hφ_cont : @Continuous _ _
      SeminormedRing.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ φ :=
    AddMonoidHomClass.continuous_of_bound φ 1 fun M ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) (Matrix.linfty_opNorm_mulVec M)
  let e := solSubmoduleEquiv P hn hP_cont lam
  let emb : (Fin n × Fin m → ℂ) →ₗ[ℂ] (ℝ → Vec m) :=
    (solSubmodule P lam).subtype.comp e.symm.toLinearMap
  let S := Submodule.span ℂ {y | y ∈ solSubmodule P lam ∧ IsFloquetMode P lam y}
  let Q_clm : E_clm := φ Q
  have hgen_le : ∀ α : ℂ, Module.End.maxGenEigenspace Q.mulVecLin α ≤ S.comap emb := by
    intro α v hv; rw [Submodule.mem_comap]
    by_cases hv0 : v = 0
    · rw [hv0, map_zero]; exact S.zero_mem
    · obtain ⟨s, hs⟩ := (Module.End.mem_maxGenEigenspace Q.mulVecLin α v).mp hv
      obtain ⟨w, hw_ne, hw_eig⟩ := exists_eigenvector_of_pow_sub_smul_eq_zero Q.mulVecLin α s hv0 hs
      have hw_ker : ((Q_clm - α • (1 : E_clm)) ^ 1) w = 0 := by
        rw [pow_one]; change Q.mulVecLin w - α • w = 0; exact sub_eq_zero.mpr hw_eig
      have hexp_w : fundMatrix P lam 1 *ᵥ w = Complex.exp α • w := by
        rw [hmonodromy]; change φ _ w = _; rw [exp_algHom_apply φ hφ_cont Q w]
        simpa using ContinuousLinearMap.exp_smul_apply_of_sub_smul_pow_apply_eq_zero Q_clm hw_ker 1
      have hα_mult : Complex.exp α ∈ floquetMultipliers P lam :=
        mem_floquetMultipliers_iff.mpr (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hexp_w, sub_self]⟩)
      have hv_gen : v ∈ Module.End.genEigenspace Q_clm.toLinearMap α (s + 1) := by
        change v ∈ Module.End.genEigenspace Q.mulVecLin α (s + 1)
        rw [← Nat.cast_add_one, Module.End.mem_genEigenspace_nat, LinearMap.mem_ker,
          pow_succ', mul_apply_eq_comp, hs, map_zero]
      let t : ℂ := -Complex.I * α
      have hIt : Complex.I * t = α := by dsimp [t]; rw [← mul_assoc]; simp
      let w_j : Fin (s + 1) → (Fin n × Fin m → ℂ) := fun j ↦
        ((j.val.factorial : ℂ)⁻¹) • (((Q_clm - α • (1 : E_clm)) ^ j.val) v)
      let p : Fin (s + 1) → ℝ → Vec m := fun j x ↦
        WithLp.toLp 2 (fun a ↦ (P_fl x *ᵥ w_j j) (⟨0, hn⟩, a))
      have hp_props : ∀ j : Fin (s + 1), Continuous (p j) ∧ Function.Periodic (p j) 1 := fun j ↦
        ⟨(⟨⟨fun M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ ↦
            WithLp.toLp 2 (fun a ↦ (M *ᵥ w_j j) (⟨0, hn⟩, a)),
          fun _ _ ↦ by ext a; simp [Matrix.add_mulVec]⟩,
          fun _ _ ↦ by ext a; simp [Matrix.smul_mulVec]⟩ :
          Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ →ₗ[ℂ] Vec m
          ).continuous_of_finiteDimensional.comp hP_fl_cont,
        fun x ↦ by ext a; simp [p, hP_fl_per x]⟩
      refine Submodule.subset_span ⟨(e.symm v).2, t, s, p, by rwa [hIt], hp_props, fun x ↦ ?_⟩
      have hfund_x := hfl_eq x; rw [← fundMatrix_def] at hfund_x
      have hexp_v := exp_algHom_apply φ hφ_cont (x • Q) v
      rw [show φ (x • Q) = (x : ℂ) • Q_clm by ext u q; simp [φ, Q_clm, mulVecAlgHom,
          Complex.real_smul],
        ContinuousLinearMap.exp_smul_apply_of_mem_genEigenspace Q_clm hv_gen x,
        ← Fin.sum_univ_eq_sum_range,
        show (∑ j : Fin (s + 1), ((x : ℂ) ^ (j : ℕ) / ((j : ℕ).factorial : ℂ)) •
            (((Q_clm - α • (1 : E_clm)) ^ (j : ℕ)) v)) =
          ∑ j : Fin (s + 1), (x : ℂ) ^ (j : ℕ) • w_j j from
          Finset.sum_congr rfl fun j _ ↦ by dsimp [w_j]; rw [smul_smul, div_eq_mul_inv]] at hexp_v
      change _ *ᵥ v = _ at hexp_v; ext a; change ((e.symm v).1 x) a = _
      rw [solSubmoduleEquiv_symm_apply, hfund_x, ← Matrix.mulVec_mulVec, hexp_v,
        Matrix.mulVec_smul, Matrix.mulVec_sum, hIt, PiLp.smul_apply, vec_sum_apply]
      simp only [Pi.smul_apply, Finset.sum_apply, Matrix.mulVec_smul, PiLp.smul_apply, p]
  have htop : (⊤ : Submodule ℂ (Fin n × Fin m → ℂ)) ≤ S.comap emb := by
    rw [← Module.End.iSup_maxGenEigenspace_eq_top Q.mulVecLin]; exact iSup_le hgen_le
  intro y hy; have hmem : e ⟨y, hy⟩ ∈ S.comap emb := htop Submodule.mem_top
  rw [Submodule.mem_comap] at hmem
  rwa [show emb (e ⟨y, hy⟩) = y by change ((e.symm (e ⟨y, hy⟩)).1) = y; rw [e.symm_apply_apply]]
    at hmem
private lemma exists_periodic_vec_norm_le {m : ℕ} {q : ℝ → Vec m} (hq_cont : Continuous q)
    (hq_per : Function.Periodic q 1) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ‖q x‖ ≤ B := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr zero_le_one) hq_cont.norm.continuousOn
  refine ⟨max ‖q x₀‖ 0, le_max_right _ _, fun x ↦ ?_⟩
  rw [show q x = q (Int.fract x) by rw [Int.fract, ← hq_per.sub_int_mul_eq ⌊x⌋, mul_one]]
  exact (hx₀ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩).trans (le_max_left _ _)
/-- Half-line `L²(0, ∞)` membership of a Floquet-Jordan mode when `0 < t.im`. -/
theorem memLp_Ioi_of_floquetMode_im_pos {m s : ℕ} {t : ℂ} (ht : 0 < t.im)
    {p : Fin (s + 1) → ℝ → Vec m} (hp : ∀ j, Continuous (p j) ∧ Function.Periodic (p j) 1) :
    MemLp (fun x : ℝ ↦ Complex.exp (Complex.I * t * x) •
      ∑ j : Fin (s + 1), (x : ℂ) ^ (j : ℕ) • p j x) 2 (volume.restrict (Set.Ioi 0)) := by
  have hterm : ∀ j : Fin (s + 1), MemLp (fun x : ℝ ↦
      Complex.exp (Complex.I * t * x) • ((x : ℂ) ^ (j : ℕ) • p j x))
        2 (volume.restrict (Set.Ioi 0)) := fun j ↦ by
    set k : ℕ := (j : ℕ); obtain ⟨B, hB, hBp⟩ := exists_periodic_vec_norm_le (hp j).1 (hp j).2
    let g : ℝ → Vec m := fun x ↦ Complex.exp (Complex.I * t * x) • ((x : ℂ) ^ k • p j x)
    have hg_cont : Continuous g := (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).smul
      ((Complex.continuous_ofReal.pow k).smul (hp j).1)
    rw [memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable]
    let α : ℝ := t.im; have hα : 0 < α := ht
    let C : ℝ := ((k.factorial : ℝ) / (α / 2) ^ k) * B; have hC : 0 ≤ C := by positivity
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul (C ^ 2)).mono'
      (hg_cont.norm.pow 2).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall fun x (hx : 0 < x) ↦ ?_))
    have hpow_le : x ^ k ≤ ((k.factorial : ℝ) / (α / 2) ^ k) * Real.exp ((α / 2) * x) := by
      have hfac := Real.pow_div_factorial_le_exp (x := (α / 2) * x) (by positivity) k
      rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)] at hfac
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    have hgx : ‖g x‖ ≤ C * Real.exp (-(α / 2) * x) := by
      dsimp [g]; rw [norm_smul, norm_smul, Complex.norm_exp,
        show (Complex.I * t * (x : ℂ)).re = -α * x by simp [α, Complex.mul_re],
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le]
      calc Real.exp (-α * x) * (x ^ k * ‖p j x‖)
          ≤ Real.exp (-α * x) *
              ((((k.factorial : ℝ) / (α / 2) ^ k) * Real.exp ((α / 2) * x)) * B) := by
            gcongr; exact hBp x
        _ = C * Real.exp (-(α / 2) * x) := by
            rw [show Real.exp (-α * x) *
              ((((k.factorial : ℝ) / (α / 2) ^ k) * Real.exp ((α / 2) * x)) * B) =
              C * (Real.exp (-α * x) * Real.exp ((α / 2) * x)) by dsimp [C]; ring, ← Real.exp_add]
            congr 2; ring
    simpa [Real.norm_of_nonneg (sq_nonneg ‖g x‖)] using
      (pow_le_pow_left₀ (norm_nonneg _) hgx 2).trans_eq (by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring)
  have hsum : ∀ u : Finset (Fin (s + 1)), MemLp (fun x : ℝ ↦ ∑ j ∈ u,
      Complex.exp (Complex.I * t * x) • ((x : ℂ) ^ (j : ℕ) • p j x))
        2 (volume.restrict (Set.Ioi 0)) := fun u ↦ by
    classical
    refine Finset.induction_on u (by simp) fun a u ha ih ↦ ((hterm a).add ih).ae_eq
      (Filter.Eventually.of_forall fun x ↦ by simp [Finset.sum_insert ha])
  exact (hsum Finset.univ).ae_eq (Filter.Eventually.of_forall fun x ↦ by simp [Finset.smul_sum])
/-- Half-line `L²(-∞, 0)` membership of a Floquet-Jordan mode when `t.im < 0`. -/
theorem memLp_Iio_of_floquetMode_im_neg {m s : ℕ} {t : ℂ} (ht : t.im < 0)
    {p : Fin (s + 1) → ℝ → Vec m} (hp : ∀ j, Continuous (p j) ∧ Function.Periodic (p j) 1) :
    MemLp (fun x : ℝ ↦ Complex.exp (Complex.I * t * x) •
      ∑ j : Fin (s + 1), (x : ℂ) ^ (j : ℕ) • p j x) 2 (volume.restrict (Set.Iio 0)) := by
  let q : Fin (s + 1) → ℝ → Vec m := fun j u ↦ (-1 : ℂ) ^ (j : ℕ) • p j (-u)
  have hmp : MeasurePreserving (fun x : ℝ ↦ -x)
      (volume.restrict (Set.Iio (0 : ℝ))) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    rw [show Set.Iio (0 : ℝ) = (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (0 : ℝ) by ext x; simp]
    exact (Measure.measurePreserving_neg volume).restrict_preimage_emb measurableEmbedding_neg _
  refine ((memLp_Ioi_of_floquetMode_im_pos (t := -t) (by simp [ht]) (p := q) fun j ↦
      ⟨Continuous.const_smul ((hp j).1.comp continuous_neg) ((-1 : ℂ) ^ (j : ℕ)), fun u ↦ by
        dsimp [q]; rw [neg_add, ← sub_eq_add_neg, (hp j).2.sub_eq]⟩
    ).comp_measurePreserving hmp).ae_eq (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp [Function.comp, q]; rw [show Complex.exp (Complex.I * -t * (-x : ℝ)) =
    Complex.exp (Complex.I * t * x) by push_cast; congr 1; ring]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [neg_neg, smul_smul, ← mul_pow]; congr 1; push_cast; ring
/-- Hyperbolic decomposition of `solSubmodule P lam`: when no Floquet multiplier has modulus `1`,
every `y ∈ solSubmodule P lam` splits into `L²(0, ∞)` and `L²(-∞, 0)` solutions. -/
theorem exists_add_memLp_Ioi_Iio_of_norm_ne_one {n m : ℕ}
    {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (hP_per : ∀ k, Function.Periodic (P k) 1) {lam : ℂ}
    (hmult : ∀ μ ∈ floquetMultipliers P lam, ‖μ‖ ≠ 1) {y : ℝ → Vec m}
    (hy : y ∈ solSubmodule P lam) : ∃ y_plus y_minus : ℝ → Vec m,
      y_plus ∈ solSubmodule P lam ∧ y_minus ∈ solSubmodule P lam ∧
      MemLp y_plus 2 (volume.restrict (Set.Ioi 0)) ∧
      MemLp y_minus 2 (volume.restrict (Set.Iio 0)) ∧ y = y_plus + y_minus := by
  let halfSub (U : Set ℝ) : Submodule ℂ (ℝ → Vec m) :=
    { carrier := {z | z ∈ solSubmodule P lam ∧ MemLp z 2 (volume.restrict U)}
      zero_mem' := ⟨(solSubmodule P lam).zero_mem, MemLp.zero⟩
      add_mem' := fun hz₁ hz₂ ↦ ⟨(solSubmodule P lam).add_mem hz₁.1 hz₂.1, hz₁.2.add hz₂.2⟩
      smul_mem' := fun c _ hz ↦ ⟨(solSubmodule P lam).smul_mem c hz.1, hz.2.const_smul c⟩ }
  have hle : solSubmodule P lam ≤ halfSub (Set.Ioi 0) ⊔ halfSub (Set.Iio 0) := by
    rw [← solSubmodule_eq_span_floquetModes P hn hP_cont hP_per lam, Submodule.span_le]
    rintro z ⟨hz_sol, t, s, p, ht_mult, hp, hz_eq⟩
    have him_ne : t.im ≠ 0 := fun him0 ↦ hmult _ ht_mult (by
      rw [Complex.norm_exp]; simp [Complex.mul_re, him0])
    have hz_fun : z = fun x : ℝ ↦ Complex.exp (Complex.I * t * x) •
        ∑ j : Fin (s + 1), (x : ℂ) ^ (j : ℕ) • p j x := funext hz_eq
    rcases lt_or_gt_of_ne him_ne with him_neg | him_pos
    · exact Submodule.mem_sup_right ⟨hz_sol, hz_fun ▸ memLp_Iio_of_floquetMode_im_neg him_neg hp⟩
    · exact Submodule.mem_sup_left ⟨hz_sol, hz_fun ▸ memLp_Ioi_of_floquetMode_im_pos him_pos hp⟩
  obtain ⟨y_plus, hy_plus, y_minus, hy_minus, rfl⟩ := Submodule.mem_sup.mp (hle hy)
  exact ⟨y_plus, y_minus, hy_plus.1, hy_minus.1, hy_plus.2, hy_minus.2, rfl⟩
/-- Uniform finite-dimensional norm bound controlling integer-knot jet vectors `jetVec y k` by the
`L²(k, k + 1)` norm of `y` (`0 < n`, continuous `1`-periodic coefficients). -/
theorem exists_norm_jetVec_le_l2_Ioo {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    (lam : ℂ) : ∃ C > 0, ∀ y ∈ solSubmodule P lam, ∀ k : ℤ,
      ‖jetVec (n := n) y k‖ ^ 2 ≤ C * ∫ x in Set.Ioo (k : ℝ) (k + 1), ‖y x‖ ^ 2 := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let e := solSubmoduleEquiv P hn hP_cont lam
  have hmemLp : ∀ y : solSubmodule P lam, MemLp y.1 2 μ₀ := fun y ↦ by
    have hy_cont : Continuous y.1 := by
      simpa using ((isODESolution_iff.mp (mem_solSubmodule_iff.mp y.2)).1 ⟨0, hn⟩).continuous
    exact (memLp_two_iff_integrable_sq_norm hy_cont.aestronglyMeasurable).mpr
      ((hy_cont.norm.pow 2).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
  let L : (Fin n × Fin m → ℂ) →ₗ[ℂ] Lp (Vec m) 2 μ₀ :=
    { toFun := fun v ↦ (hmemLp (e.symm v)).toLp (e.symm v).1
      map_add' := fun _ _ ↦ by rw [map_add, ← MemLp.toLp_add]; rfl
      map_smul' := fun _ _ ↦ by rw [RingHom.id_apply, map_smul, ← MemLp.toLp_const_smul]; rfl }
  have hker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot'.mpr fun v hv ↦ by
    have hv' : (hmemLp (e.symm v)).toLp (e.symm v).1 = 0 := hv
    exact e.symm.map_eq_zero_iff.mp (Subtype.ext (eq_zero_of_isODESolution_ae_eq_zero_Ioo
      hn hP_cont (mem_solSubmodule_iff.mp (e.symm v).2)
      ((MemLp.coeFn_toLp (hmemLp (e.symm v))).symm.trans (by rw [hv']; exact Lp.coeFn_zero _ _ _))))
  obtain ⟨K, _, hanti⟩ := L.exists_antilipschitzWith hker
  refine ⟨(K : ℝ) ^ 2, by positivity, fun y hy k ↦ ?_⟩
  let yk : solSubmodule P lam := ⟨fun s ↦ y (s + k),
    mem_solSubmodule_iff.mpr (isODESolution_comp_add_intCast hP_per (mem_solSubmodule_iff.mp hy) k)⟩
  have hsymm_yk : e.symm (jetVec (n := n) y k) = yk := by
    rw [show jetVec (n := n) y k = e yk by
      ext p; simp [e, yk, jetVec_apply, iteratedDeriv_comp_add_const], e.symm_apply_apply]
  have hsq : ‖jetVec (n := n) y k‖ ^ 2 ≤ (K : ℝ) ^ 2 * ‖L (jetVec (n := n) y k)‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [dist_zero_right] using hanti.le_mul_dist (jetVec (n := n) y k) 0) 2).trans
      (mul_pow _ _ _).le
  rwa [show ‖L (jetVec (n := n) y k)‖ ^ 2 = ∫ s in Set.Ioo (0 : ℝ) 1, ‖y (s + k)‖ ^ 2 by
      dsimp [L]; rw [MemLp.norm_toLp_sq, hsymm_yk],
    show Set.Ioo (0 : ℝ) 1 = (fun s : ℝ ↦ s + (k : ℝ)) ⁻¹' Set.Ioo (k : ℝ) (k + 1) by
      ext s; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith,
    (MeasureTheory.measurePreserving_add_right volume (k : ℝ)).setIntegral_preimage_emb
      (measurableEmbedding_addRight (k : ℝ)) (fun x ↦ ‖y x‖ ^ 2) (Set.Ioo (k : ℝ) (k + 1))] at hsq
/-- Hyperbolic `L²(ℝ)` uniqueness (`0 < n`, continuous `1`-periodic coefficients): if no Floquet
multiplier has modulus `1`, every global `L²(ℝ)` solution `y` of the ODE vanishes identically. -/
theorem eq_zero_of_isODESolution_memLp_volume {n m : ℕ}
    {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (hP_per : ∀ k, Function.Periodic (P k) 1) {lam : ℂ}
    (hmult : ∀ μ ∈ floquetMultipliers P lam, ‖μ‖ ≠ 1) {y : ℝ → Vec m} (hy : IsODESolution P lam y)
    (hy_lp : MemLp y 2 volume) : y = 0 := by
  obtain ⟨C, hC_pos, hjet_le⟩ := exists_norm_jetVec_le_l2_Ioo P hn hP_cont hP_per lam
  have hint := (memLp_two_iff_integrable_sq_norm hy_lp.aestronglyMeasurable).mp hy_lp
  have hv0 : (fun k : ℤ ↦ jetVec (n := n) y k) = 0 :=
    Matrix.hyperbolicSplitting_eq_zero_of_bdd_orbit (fundMatrix P lam 1)
      (fun μ hμ ↦ hmult μ (mem_floquetMultipliers_iff_isRoot_charpoly.mpr hμ))
      (jetVec_intCast_add_one hP_cont hP_per hy) ⟨Real.sqrt (C * ∫ x : ℝ, ‖y x‖ ^ 2), fun k ↦
        Real.le_sqrt_of_sq_le ((hjet_le y (mem_solSubmodule_iff.mpr hy) k).trans
          (mul_le_mul_of_nonneg_left (setIntegral_le_integral hint
            (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)) hC_pos.le))⟩
  exact congrArg Subtype.val ((solSubmoduleEquiv P hn hP_cont lam).injective
    (a₁ := ⟨y, mem_solSubmodule_iff.mpr hy⟩) (a₂ := 0) (by simpa using congrFun hv0 0))
/-- Intersection triviality of half-line `L²` solution spaces in the hyperbolic regime. -/
theorem eq_zero_of_isODESolution_memLp_Ioi_and_Iio {n m : ℕ}
    {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (hP_per : ∀ k, Function.Periodic (P k) 1) {lam : ℂ}
    (hmult : ∀ μ ∈ floquetMultipliers P lam, ‖μ‖ ≠ 1) {y : ℝ → Vec m} (hy : IsODESolution P lam y)
    (hy_pos : MemLp y 2 (volume.restrict (Set.Ioi 0)))
    (hy_neg : MemLp y 2 (volume.restrict (Set.Iio 0))) : y = 0 := by
  have hy_cont : Continuous y := by simpa using ((isODESolution_iff.mp hy).1 ⟨0, hn⟩).continuous
  have hint_pos : IntegrableOn (fun x : ℝ ↦ ‖y x‖ ^ 2) (Set.Ioi 0) volume :=
    (memLp_two_iff_integrable_sq_norm hy_pos.aestronglyMeasurable).mp hy_pos
  have hint_neg : IntegrableOn (fun x : ℝ ↦ ‖y x‖ ^ 2) (Set.Iio 0) volume :=
    (memLp_two_iff_integrable_sq_norm hy_neg.aestronglyMeasurable).mp hy_neg
  refine eq_zero_of_isODESolution_memLp_volume hn hP_cont hP_per hmult hy
    ((memLp_two_iff_integrable_sq_norm hy_cont.aestronglyMeasurable).mpr ?_)
  rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iio 0 ∪ Set.Icc (-1) 1 ∪ Set.Ioi 0 by
    ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, true_iff]
    rcases lt_trichotomy x 0 with h | rfl | h
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨by norm_num, by norm_num⟩)
    · exact .inr h]
  exact (hint_neg.union (hy_cont.norm.pow 2).integrableOn_Icc).union hint_pos
end FloquetTheory
end Papers.arxiv_2303_08703
end
