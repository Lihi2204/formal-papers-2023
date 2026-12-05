module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Fotopoulos, Nikos I. Karachalios,
   Vassilis Koukouloyannis, Paris Kyriazopoulos, Kostas Vetas, "The discrete nonlinear
   Schr\"odinger equation with linear gain and nonlinear loss: the infinite lattice with nonzero
   boundary conditions and its finite dimensional approximations", arXiv:2312.03683 (v1),
   https://arxiv.org/abs/2312.03683. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03683.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Periodic Ablowitz–Ladik Lattice and A Priori Norm Bounds

Formalization of Section 5.3, Lemma 5.1 (`ALper`) of
Fotopoulos–Karachalios–Koukouloyannis–Kyriazopoulos–Vetas (`arXiv:2312.03683v1`), establishing:

- `C¹`-regularity of the periodic Ablowitz–Ladik vector field `perALVF`;
- conservation of the parameter-generalized logarithmic functional `alConservedN h k` along
  periodic Ablowitz–Ladik trajectories for all `k > 0`;
- the elementary exponential-sum inequality and the resulting uniform `ℓ²_per`-norm bound
  `lemma_5_1_al_norm_bound_gen` (and its `k = 1` specialization `lemma_5_1_al_norm_bound_k_one`);
- global forward existence, uniqueness, and semiflow `perALFlow` for all `k > 0`;
- a concrete counterexample `lemma_5_1_counterexample_k_ne_one` demonstrating that the literal
  `k`-independent bound with `𝒩(0) = alConservedN h 1 (φ 0)` fails when `k = 1 / h² ≠ 1`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2312_03683

open scoped BigOperators ComplexConjugate
open Filter Topology Set Metric

/-! ### Smoothness and Conservation of the Ablowitz–Ladik Functional -/

/-- The periodic Ablowitz–Ladik vector field `perALVF k` is continuously differentiable (`C¹`)
on `PerSpace N`. -/
theorem contDiff_perALVF {N : ℕ} [NeZero N] (k : ℝ) :
    ContDiff ℝ 1 (perALVF (N := N) k) := by
  have hproj : ∀ m : ZMod N, ContDiff ℝ 1 (fun φ : PerSpace N ↦ φ m) := fun m ↦
    ((EuclideanSpace.proj (𝕜 := ℂ) m).restrictScalars ℝ).contDiff
  have hcoord : ∀ n : ZMod N, ContDiff ℝ 1 (fun φ : PerSpace N ↦ perALVF k φ n) := by
    intro n
    have hfun : (fun φ : PerSpace N ↦ perALVF k φ n) =
        fun φ ↦ Complex.I * ((k : ℂ) * (φ (n + 1) - 2 * φ n + φ (n - 1))) +
          Complex.I * (φ n * Complex.conjCLE (φ n)) * (φ (n - 1) + φ (n + 1)) := by
      ext φ
      simp only [perALVF_apply, perLaplacian_apply]
      have hsq : ((‖φ n‖ ^ 2 : ℝ) : ℂ) = φ n * Complex.conjCLE (φ n) := by
        change ((‖φ n‖ ^ 2 : ℝ) : ℂ) = φ n * conj (φ n)
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq]
    rw [hfun]
    have hlap : ContDiff ℝ 1
        (fun φ : PerSpace N ↦ (k : ℂ) * (φ (n + 1) - 2 * φ n + φ (n - 1))) :=
      contDiff_const.mul (((hproj (n + 1)).sub (contDiff_const.mul (hproj n))).add
        (hproj (n - 1)))
    have hnl : ContDiff ℝ 1
        (fun φ : PerSpace N ↦
          Complex.I * (φ n * Complex.conjCLE (φ n)) * (φ (n - 1) + φ (n + 1))) :=
      (contDiff_const.mul ((hproj n).mul (Complex.conjCLE.contDiff.comp (hproj n)))).mul
        ((hproj (n - 1)).add (hproj (n + 1)))
    exact (contDiff_const.mul hlap).add hnl
  have hpi : ContDiff ℝ 1 (fun φ : PerSpace N ↦ fun n : ZMod N ↦ perALVF k φ n) :=
    contDiff_pi.mpr hcoord
  have heq : perALVF (N := N) k =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ZMod N ↦ ℂ)).symm ∘
        fun φ : PerSpace N ↦ fun n : ZMod N ↦ perALVF k φ n := by
    ext φ n
    rfl
  rw [heq]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ZMod N ↦ ℂ)).symm.contDiff.comp hpi

/-- Upper bound on the conserved logarithmic functional in terms of the weighted `ℓ²_per`-norm
squared: `𝒩_k(φ) ≤ ‖φ‖_{ℓ²_per}² / k` (for `k = 1`, this is `𝒩(φ) ≤ ‖φ‖_{ℓ²_per}²`). -/
theorem alConservedN_le_perL2Norm_sq {N : ℕ} [NeZero N] {h k : ℝ}
    (hh : 0 ≤ h) (hk : 0 < k) (φ : PerSpace N) :
    alConservedN h k φ ≤ perL2Norm h φ ^ 2 / k := by
  rw [alConservedN_def, perL2Norm_sq hh]
  have hsum : ∑ n : ZMod N, Real.log (1 + ‖φ n‖ ^ 2 / k) ≤
      ∑ n : ZMod N, ‖φ n‖ ^ 2 / k := by
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hpos : 0 < 1 + ‖φ n‖ ^ 2 / k := by positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  calc h * ∑ n : ZMod N, Real.log (1 + ‖φ n‖ ^ 2 / k)
      ≤ h * ∑ n : ZMod N, ‖φ n‖ ^ 2 / k := mul_le_mul_of_nonneg_left hsum hh
    _ = h * ∑ n : ZMod N, ‖φ n‖ ^ 2 / k := rfl
    _ = (h * ∑ n : ZMod N, ‖φ n‖ ^ 2) / k := by
        rw [← Finset.sum_div, mul_div_assoc]

private lemma hasDerivWithinAt_norm_sq_complex_al {z : ℝ → ℂ} {dz : ℂ} {I : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z dz I t) :
    HasDerivWithinAt (fun s ↦ ‖z s‖ ^ 2) (2 * (dz * conj (z t)).re) I t := by
  have hre : HasDerivWithinAt (fun s ↦ (z s).re) dz.re I t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hz
  have him : HasDerivWithinAt (fun s ↦ (z s).im) dz.im I t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hz
  have hsq : (fun s ↦ ‖z s‖ ^ 2) = fun s ↦ (z s).re ^ 2 + (z s).im ^ 2 := by
    ext s
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hsq]
  have hd := (hre.pow 2).add (him.pow 2)
  convert hd using 1
  simp only [Nat.cast_ofNat, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma sum_re_I_mul_neighbor_conj {N : ℕ} [NeZero N] (φ : PerSpace N) :
    ∑ n : ZMod N, (Complex.I * (φ (n + 1) + φ (n - 1)) * conj (φ n)).re = 0 := by
  have hsplit : ∑ n : ZMod N, (Complex.I * (φ (n + 1) + φ (n - 1)) * conj (φ n)).re =
      ∑ n : ZMod N, (Complex.I * φ (n + 1) * conj (φ n)).re +
        ∑ n : ZMod N, (Complex.I * φ (n - 1) * conj (φ n)).re := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Complex.add_re]
    congr 1
    ring
  have hshift : ∑ n : ZMod N, (Complex.I * φ (n - 1) * conj (φ n)).re =
      ∑ n : ZMod N, (Complex.I * φ n * conj (φ (n + 1))).re := by
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)).symm _ _ fun n ↦ ?_
    simp [Equiv.addRight_symm_apply, sub_eq_add_neg]
  rw [hsplit, hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
    Complex.mul_im]
  ring

/-- The derivative of `alConservedN h k (φ s)` vanishes along any solution of the periodic
Ablowitz–Ladik lattice `perALVF k` with `k > 0`. -/
theorem hasDerivWithinAt_alConservedN {N : ℕ} [NeZero N] {h k : ℝ} (hk : 0 < k)
    {φ : ℝ → PerSpace N} {I : Set ℝ} {t : ℝ}
    (hφ : HasDerivWithinAt φ (perALVF k (φ t)) I t) :
    HasDerivWithinAt (fun s ↦ alConservedN h k (φ s)) 0 I t := by
  have hfun : (fun s ↦ alConservedN h k (φ s)) =
      fun s ↦ h * ∑ n : ZMod N, Real.log (1 + ‖φ s n‖ ^ 2 / k) := by
    ext s
    exact alConservedN_def h k (φ s)
  rw [hfun]
  have hterm : ∀ n : ZMod N,
      HasDerivWithinAt (fun s ↦ Real.log (1 + ‖φ s n‖ ^ 2 / k))
        (2 * (Complex.I * (φ t (n + 1) + φ t (n - 1)) * conj (φ t n)).re) I t := by
    intro n
    have hcoord : HasDerivWithinAt (fun s ↦ φ s n) (perALVF k (φ t) n) I t := by
      simpa [Function.comp_def] using
        ((EuclideanSpace.proj n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hφ
    have hnorm := hasDerivWithinAt_norm_sq_complex_al hcoord
    have harg : HasDerivWithinAt (fun s ↦ 1 + ‖φ s n‖ ^ 2 / k)
        (2 * (perALVF k (φ t) n * conj (φ t n)).re / k) I t := by
      simpa using (hnorm.div_const k).const_add 1
    have hpos : 1 + ‖φ t n‖ ^ 2 / k ≠ 0 := by positivity
    have hlog := harg.log hpos
    convert hlog using 1
    have hre : (perALVF k (φ t) n * conj (φ t n)).re =
        (k + ‖φ t n‖ ^ 2) *
          (Complex.I * (φ t (n + 1) + φ t (n - 1)) * conj (φ t n)).re := by
      have hmul : φ t n * conj (φ t n) = ((‖φ t n‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hexp : perALVF k (φ t) n * conj (φ t n) =
          (((k + ‖φ t n‖ ^ 2 : ℝ) : ℂ)) *
            (Complex.I * (φ t (n + 1) + φ t (n - 1)) * conj (φ t n)) -
            Complex.I * (((2 * k * ‖φ t n‖ ^ 2 : ℝ) : ℂ)) := by
        simp only [perALVF_apply, perLaplacian_apply]
        push_cast at hmul ⊢
        linear_combination -(2 : ℂ) * Complex.I * (k : ℂ) * hmul
      simp only [hexp, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [hre]
    have hkn : k ≠ 0 := hk.ne'
    have hden : k + ‖φ t n‖ ^ 2 ≠ 0 := by positivity
    field_simp [hkn, hden]
  have hsum : HasDerivWithinAt (fun s ↦ ∑ n : ZMod N, Real.log (1 + ‖φ s n‖ ^ 2 / k))
      (∑ n : ZMod N, 2 * (Complex.I * (φ t (n + 1) + φ t (n - 1)) * conj (φ t n)).re) I t :=
    HasDerivWithinAt.fun_sum fun n _ ↦ hterm n
  have hmul_sum := hsum.const_mul h
  convert hmul_sum using 1
  rw [← Finset.mul_sum, sum_re_I_mul_neighbor_conj, mul_zero, mul_zero]

/-- Conservation of `alConservedN h k` along any periodic Ablowitz–Ladik solution on a convex
time interval `I` containing `0`. -/
theorem alConservedN_conserved {N : ℕ} [NeZero N] {h k : ℝ} (hk : 0 < k)
    {φ : ℝ → PerSpace N} {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hφ : ∀ t ∈ I, HasDerivWithinAt φ (perALVF k (φ t)) I t) :
    ∀ t ∈ I, alConservedN h k (φ t) = alConservedN h k (φ 0) := by
  have hd : ∀ t ∈ I, HasDerivWithinAt (fun s ↦ alConservedN h k (φ s)) 0 I t :=
    fun t ht ↦ hasDerivWithinAt_alConservedN hk (hφ t ht)
  intro t ht
  exact hI.is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hd s hs).hasFDerivWithinAt.differentiableWithinAt)
    (fun s hs ↦ by
      by_cases hacc : UniqueDiffWithinAt ℝ I s
      · rw [(hd s hs).hasFDerivWithinAt.fderivWithin hacc]
        simp
      · simp [fderivWithin_zero_of_not_uniqueDiffWithinAt hacc])
    ht h0

/-! ### Exponential-Sum Inequality and A Priori Norm Bound -/

/-- Superadditivity of `x ↦ e^x - 1` on nonnegative reals:
`∑ i ∈ s, (exp (y i) - 1) ≤ exp (∑ i ∈ s, y i) - 1` whenever `y i ≥ 0` on `s`. -/
theorem sum_exp_sub_one_le_exp_sum_sub_one {ι : Type*} (s : Finset ι) {y : ι → ℝ}
    (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∑ i ∈ s, (Real.exp (y i) - 1) ≤ Real.exp (∑ i ∈ s, y i) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hya : 0 ≤ y a := hy a (Finset.mem_insert_self a s)
    have hys : ∀ i ∈ s, 0 ≤ y i := fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, y i := Finset.sum_nonneg hys
    have hstep := ih hys
    have hprod : 0 ≤ (Real.exp (y a) - 1) * (Real.exp (∑ i ∈ s, y i) - 1) :=
      mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hya))
        (sub_nonneg.mpr (Real.one_le_exp hsum_nonneg))
    rw [Real.exp_add]
    nlinarith

/-- Pointwise bound of the weighted `ℓ²_per`-norm squared in terms of `alConservedN h k`:
`‖φ‖_{ℓ²_per}² ≤ k h (exp (h⁻¹ 𝒩_k(φ)) - 1)`. -/
theorem perL2Norm_sq_le_exp_alConservedN {N : ℕ} [NeZero N] {h k : ℝ}
    (hh : 0 < h) (hk : 0 < k) (φ : PerSpace N) :
    perL2Norm h φ ^ 2 ≤ k * h * (Real.exp (h⁻¹ * alConservedN h k φ) - 1) := by
  let y : ZMod N → ℝ := fun n ↦ Real.log (1 + ‖φ n‖ ^ 2 / k)
  have hy_nonneg : ∀ n ∈ (Finset.univ : Finset (ZMod N)), 0 ≤ y n := fun n _ ↦
    Real.log_nonneg (by have : 0 ≤ ‖φ n‖ ^ 2 / k := div_nonneg (sq_nonneg _) hk.le; linarith)
  have hsum_y : ∑ n : ZMod N, y n = h⁻¹ * alConservedN h k φ := by
    rw [alConservedN_def, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]
  have hexp_y : ∀ n : ZMod N, Real.exp (y n) - 1 = ‖φ n‖ ^ 2 / k := fun n ↦ by
    have hpos : 0 < 1 + ‖φ n‖ ^ 2 / k := by positivity
    simp only [y, Real.exp_log hpos]
    ring
  have hineq := sum_exp_sub_one_le_exp_sum_sub_one Finset.univ hy_nonneg
  rw [hsum_y] at hineq
  have hdiv : ∑ n : ZMod N, ‖φ n‖ ^ 2 / k ≤ Real.exp (h⁻¹ * alConservedN h k φ) - 1 := by
    simpa only [hexp_y] using hineq
  have hmul := mul_le_mul_of_nonneg_left hdiv (mul_pos hk hh).le
  refine (le_of_eq ?_).trans hmul
  rw [perL2Norm_sq hh.le, ← Finset.sum_div]
  have hkn : k ≠ 0 := hk.ne'
  field_simp [hkn]

/-! ### Global Forward Existence, Uniqueness, and Semiflow -/

/-- Global forward existence and uniqueness of solutions to the periodic Ablowitz–Ladik lattice
initial value problem for every `k > 0`. -/
theorem existsUnique_globalForward_perAL {N : ℕ} [NeZero N] {k : ℝ} (hk : 0 < k)
    (φ₀ : PerSpace N) :
    ∃ φ : ℝ → PerSpace N,
      φ 0 = φ₀ ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivAt φ (perALVF k (φ t)) t) ∧
      ∀ ψ : ℝ → PerSpace N, ψ 0 = φ₀ →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt ψ (perALVF k (ψ t)) (Ici 0) t) →
        EqOn ψ φ (Ici 0) := by
  let B : ℝ := k * (Real.exp (alConservedN 1 k φ₀) - 1)
  let R : ℝ := Real.sqrt B
  have htrap : ∀ (T : ℝ) (ψ : ℝ → PerSpace N), 0 < T → ψ 0 = φ₀ →
      (∀ t ∈ Ico 0 T, ψ t ∈ (univ : Set (PerSpace N)) ∧
        HasDerivWithinAt ψ (perALVF k (ψ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, ψ t ∈ closedBall (0 : PerSpace N) R := by
    intro T ψ _ hψ0 hψ t ht
    have hIcc : ∀ s ∈ Icc 0 t, HasDerivWithinAt ψ (perALVF k (ψ s)) (Icc 0 t) s := by
      intro s hs
      have hsIco : s ∈ Ico 0 T := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
      exact (hψ s hsIco).2.mono fun r hr ↦ hr.1
    have hcons : alConservedN 1 k (ψ t) = alConservedN 1 k φ₀ := by
      rw [← hψ0]
      exact alConservedN_conserved hk (convex_Icc 0 t) ⟨le_rfl, ht.1⟩ hIcc t ⟨ht.1, le_rfl⟩
    have hbound : perL2Norm 1 (ψ t) ^ 2 ≤ B := by
      have h1 := perL2Norm_sq_le_exp_alConservedN zero_lt_one hk (ψ t)
      simpa only [inv_one, one_mul, mul_one, hcons, B] using h1
    rw [mem_closedBall_zero_iff]
    have hsq : ‖ψ t‖ ^ 2 ≤ B := by
      rwa [perL2Norm_sq zero_le_one, one_mul, ← EuclideanSpace.norm_sq_eq] at hbound
    calc ‖ψ t‖ = Real.sqrt (‖ψ t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt B := Real.sqrt_le_sqrt hsq
  obtain ⟨φ, hφ0, hφ_sol, hφ_uniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ
      (contDiff_perALVF (N := N) k).contDiffOn (mem_univ φ₀)
      (isCompact_closedBall 0 R) (subset_univ _) htrap
  refine ⟨φ, hφ0, fun t ht ↦ (hφ_sol t ht).2.2, fun ψ hψ0 hψ ↦ ?_⟩
  exact hφ_uniq ψ hψ0 fun t ht ↦ ⟨mem_univ _, hψ t ht⟩

/-- Forward semiflow `φ(t, φ₀)` of the periodic Ablowitz–Ladik lattice for `k > 0`. -/
noncomputable def perALFlow {N : ℕ} [NeZero N] (k : ℝ) (hk : 0 < k) (t : ℝ)
    (φ₀ : PerSpace N) : PerSpace N :=
  (existsUnique_globalForward_perAL hk φ₀).choose t

/-- Initial condition for the periodic Ablowitz–Ladik semiflow: `perALFlow k hk 0 φ₀ = φ₀`. -/
@[simp]
theorem perALFlow_zero {N : ℕ} [NeZero N] (k : ℝ) (hk : 0 < k) (φ₀ : PerSpace N) :
    perALFlow k hk 0 φ₀ = φ₀ :=
  (existsUnique_globalForward_perAL hk φ₀).choose_spec.1

/-- Forward differentiability and ODE satisfaction for `perALFlow`. -/
theorem perALFlow_hasDerivAt {N : ℕ} [NeZero N] (k : ℝ) (hk : 0 < k)
    (φ₀ : PerSpace N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ perALFlow k hk s φ₀) (perALVF k (perALFlow k hk t φ₀)) t :=
  (existsUnique_globalForward_perAL hk φ₀).choose_spec.2.1 t ht

/-- Forward uniqueness: any solution on `[0, ∞)` with initial datum `φ₀` coincides with
`perALFlow` on `[0, ∞)`. -/
theorem perALFlow_unique {N : ℕ} [NeZero N] (k : ℝ) (hk : 0 < k)
    {φ : ℝ → PerSpace N} {φ₀ : PerSpace N} (hφ0 : φ 0 = φ₀)
    (hφ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (perALVF k (φ t)) (Ici 0) t) :
    EqOn φ (fun t ↦ perALFlow k hk t φ₀) (Ici 0) :=
  (existsUnique_globalForward_perAL hk φ₀).choose_spec.2.2 φ hφ0 hφ

/-! ### Lemma 5.1: General Bound, `k = 1` Specialization, and `k ≠ 1` Counterexample -/

/-- Parameter-generalized periodic Ablowitz–Ladik `ℓ²_per`-norm bound: for all `k > 0`, `h > 0`,
and `t ≥ 0`, every solution `φ` of `perALVF k` on `[0, ∞)` satisfies
`‖φ(t)‖_{ℓ²_per}² ≤ k h (exp (h⁻¹ 𝒩_k(φ(0))) - 1)`. -/
theorem lemma_5_1_al_norm_bound_gen {N : ℕ} [NeZero N] {h k : ℝ}
    (hh : 0 < h) (hk : 0 < k) {φ : ℝ → PerSpace N}
    (hφ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (perALVF k (φ t)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    perL2Norm h (φ t) ^ 2 ≤ k * h * (Real.exp (h⁻¹ * alConservedN h k (φ 0)) - 1) := by
  have hcons := alConservedN_conserved (h := h) hk (convex_Ici 0) le_rfl hφ t ht
  rw [← hcons]
  exact perL2Norm_sq_le_exp_alConservedN hh hk (φ t)

/-- Exact `k = 1` specialization matching the periodic Ablowitz–Ladik `ℓ²_per`-norm bound
`‖φ(t)‖_{ℓ²_per}² ≤ h exp(h⁻¹ 𝒩(0)) - h` for all `t ≥ 0`. -/
theorem lemma_5_1_al_norm_bound_k_one {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h)
    {φ : ℝ → PerSpace N}
    (hφ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (perALVF 1 (φ t)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    perL2Norm h (φ t) ^ 2 ≤ h * Real.exp (h⁻¹ * alConservedN h 1 (φ 0)) - h := by
  have hgen := lemma_5_1_al_norm_bound_gen hh zero_lt_one hφ ht
  linarith

private lemma zmod2_sum {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ n : ZMod 2, f n = f 0 + f 1 :=
  Fin.sum_univ_two f

private lemma perALVF_zmod2_zero (k : ℝ) (φ : PerSpace 2) :
    perALVF k φ 0 =
      2 * Complex.I * (((k + ‖φ 0‖ ^ 2 : ℝ) : ℂ)) * φ 1 -
        2 * Complex.I * (k : ℂ) * φ 0 := by
  simp only [perALVF_apply, perLaplacian_apply]
  have h1 : (0 : ZMod 2) + 1 = 1 := rfl
  have h2 : (0 : ZMod 2) - 1 = 1 := rfl
  rw [h1, h2]
  push_cast
  ring

private lemma perALVF_zmod2_one (k : ℝ) (φ : PerSpace 2) :
    perALVF k φ 1 =
      2 * Complex.I * (((k + ‖φ 1‖ ^ 2 : ℝ) : ℂ)) * φ 0 -
        2 * Complex.I * (k : ℂ) * φ 1 := by
  simp only [perALVF_apply, perLaplacian_apply]
  have h1 : (1 : ZMod 2) + 1 = 0 := rfl
  have h2 : (1 : ZMod 2) - 1 = 0 := rfl
  rw [h1, h2]
  push_cast
  ring

/-- Counterexample showing that the literal `k`-independent bound with `𝒩(0) = alConservedN h 1`
fails when `k = 1 / h² ≠ 1`: for genuine standing parameters `N = 2`, `L = 4`, `h = 2 L / N = 4`,
`k = 1 / h² = 1 / 16`, and initial datum `φ₀ = (1, i)`, the periodic Ablowitz–Ladik trajectory
exceeds `h exp(h⁻¹ 𝒩_1(φ₀)) - h` at some positive time `t ≥ 0`. -/
theorem lemma_5_1_counterexample_k_ne_one :
    let h : ℝ := 2 * (4 : ℝ) / (2 : ℕ)
    let k : ℝ := 1 / h ^ 2
    let φ₀ : PerSpace 2 := WithLp.toLp 2 fun n : ZMod 2 ↦ if n = 0 then (1 : ℂ) else Complex.I
    let φ : ℝ → PerSpace 2 := fun t ↦ perALFlow (N := 2) k (by positivity) t φ₀
    ∃ t ≥ 0, h * Real.exp (h⁻¹ * alConservedN h 1 (φ 0)) - h < perL2Norm h (φ t) ^ 2 := by
  intro h k φ₀ φ
  have hh_val : h = 4 := by norm_num [h]
  have hk_val : k = 1 / 16 := by norm_num [k, hh_val]
  have hh : 0 < h := by rw [hh_val]; norm_num
  have hk : 0 < k := by rw [hk_val]; norm_num
  have hφ_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (perALVF k (φ t)) (Ici 0) t :=
    fun t ht ↦ (perALFlow_hasDerivAt k hk φ₀ ht).hasDerivWithinAt
  have hz0_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ φ s 0) (perALVF k (φ t) 0) (Ici 0) t := fun t ht ↦ by
    simpa [Function.comp_def] using
      ((EuclideanSpace.proj (0 : ZMod 2)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt
        t (hφ_deriv t ht)
  have hz1_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ φ s 1) (perALVF k (φ t) 1) (Ici 0) t := fun t ht ↦ by
    simpa [Function.comp_def] using
      ((EuclideanSpace.proj (1 : ZMod 2)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt
        t (hφ_deriv t ht)
  have hφ0_0 : φ 0 0 = 1 := by simp [φ, φ₀]
  have hφ0_1 : φ 0 1 = Complex.I := by simp [φ, φ₀]
  let X : ℝ → ℝ := fun t ↦ (φ t 0 * conj (φ t 1)).re
  let Y : ℝ → ℝ := fun t ↦ (φ t 0 * conj (φ t 1)).im
  let r0 : ℝ → ℝ := fun t ↦ ‖φ t 0‖ ^ 2
  let r1 : ℝ → ℝ := fun t ↦ ‖φ t 1‖ ^ 2
  have hprod_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ φ s 0 * conj (φ s 1))
        (2 * Complex.I * (k : ℂ) * (((r1 t - r0 t : ℝ) : ℂ))) (Ici 0) t := by
    intro t ht
    have hconj1 : HasDerivWithinAt (fun s ↦ conj (φ s 1)) (conj (perALVF k (φ t) 1)) (Ici 0) t :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt t (hz1_deriv t ht)
    have hmul := (hz0_deriv t ht).mul hconj1
    convert hmul using 1
    simp only [perALVF_zmod2_zero, perALVF_zmod2_one, map_sub, map_mul, map_ofNat, Complex.conj_I,
      Complex.conj_ofReal]
    have h0 : φ t 0 * conj (φ t 0) = ((r0 t : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1 : φ t 1 * conj (φ t 1) = ((r1 t : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    dsimp only [r0, r1] at h0 h1 ⊢
    push_cast at h0 h1 ⊢
    linear_combination
      -(2 * Complex.I * ((k : ℂ) + ((‖φ t 0‖ : ℂ) ^ 2))) * h1 +
        (2 * Complex.I * ((k : ℂ) + ((‖φ t 1‖ : ℂ) ^ 2))) * h0
  have hX_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt X 0 (Ici 0) t := by
    intro t ht
    have hd : HasDerivWithinAt X
        ((2 * Complex.I * (k : ℂ) * (((r1 t - r0 t : ℝ) : ℂ))).re) (Ici 0) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hprod_deriv t ht)
    convert hd using 1
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hX_zero : ∀ t ≥ 0, X t = 0 := by
    intro t ht
    have hconst := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hX_deriv s hs).hasFDerivWithinAt.differentiableWithinAt)
      (fun s hs ↦ by
        by_cases hacc : UniqueDiffWithinAt ℝ (Ici 0) s
        · rw [(hX_deriv s hs).hasFDerivWithinAt.fderivWithin hacc]
          simp
        · simp [fderivWithin_zero_of_not_uniqueDiffWithinAt hacc])
      ht le_rfl
    rw [hconst]
    simp [X, hφ0_0, hφ0_1]
  have hY_sq : ∀ t ≥ 0, Y t ^ 2 = r0 t * r1 t := by
    intro t ht
    have hnorm : ‖φ t 0 * conj (φ t 1)‖ ^ 2 = X t ^ 2 + Y t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [X, Y]
      ring
    rw [hX_zero t ht, zero_pow two_ne_zero, zero_add] at hnorm
    rw [← hnorm, norm_mul, Complex.norm_conj, mul_pow]
  have hsum_r : ∀ t ≥ 0, r0 t + r1 t = 2 + 16 * (1 - Y t ^ 2) := by
    intro t ht
    have hcons := alConservedN_conserved (h := h) hk (convex_Ici 0) le_rfl hφ_deriv t ht
    rw [alConservedN_def, alConservedN_def, zmod2_sum, zmod2_sum] at hcons
    have hlog_eq : Real.log (1 + r0 t / k) + Real.log (1 + r1 t / k) =
        Real.log (1 + r0 0 / k) + Real.log (1 + r1 0 / k) :=
      mul_left_cancel₀ hh.ne' hcons
    have hp0t : 0 < 1 + r0 t / k := by positivity
    have hp1t : 0 < 1 + r1 t / k := by positivity
    have hp00 : 0 < 1 + r0 0 / k := by positivity
    have hp10 : 0 < 1 + r1 0 / k := by positivity
    rw [← Real.log_mul hp0t.ne' hp1t.ne', ← Real.log_mul hp00.ne' hp10.ne'] at hlog_eq
    have hprod_eq := Real.log_injOn_pos (mul_pos hp0t hp1t) (mul_pos hp00 hp10) hlog_eq
    have hr00 : r0 0 = 1 := by simp [r0, hφ0_0]
    have hr10 : r1 0 = 1 := by simp [r1, hφ0_1]
    rw [hr00, hr10, hk_val] at hprod_eq
    have hY := hY_sq t ht
    nlinarith
  have hrhs_val : h * Real.exp (h⁻¹ * alConservedN h 1 (φ 0)) - h = 3 * h := by
    rw [alConservedN_def, zmod2_sum, hφ0_0, hφ0_1]
    simp only [norm_one, Complex.norm_I, one_pow, div_one]
    have hlog2 : Real.log (1 + 1) + Real.log (1 + 1) = Real.log 4 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul, hlog2, Real.exp_log (by norm_num)]
    ring
  by_contra hnot
  push Not at hnot
  have hsum_le : ∀ t ≥ 0, r0 t + r1 t ≤ 3 := by
    intro t ht
    have hle := hnot t ht
    rw [hrhs_val, perL2Norm_sq hh.le, zmod2_sum] at hle
    nlinarith
  have hY_sq_ge : ∀ t ≥ 0, (15 : ℝ) / 16 ≤ Y t ^ 2 := by
    intro t ht
    linarith [hsum_r t ht, hsum_le t ht]
  have hY_cont : ContinuousOn Y (Ici 0) := by
    intro t ht
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t (hprod_deriv t ht)).continuousWithinAt
  have hY_lt : ∀ t ≥ 0, Y t < -(1 / 2 : ℝ) := by
    intro t ht
    by_contra hge
    push Not at hge
    have hY0 : Y 0 = -1 := by simp [Y, hφ0_0, hφ0_1]
    have hmem : (-(1 / 2 : ℝ)) ∈ Icc (Y 0) (Y t) := ⟨by linarith, hge⟩
    have hivt := intermediate_value_Icc ht (hY_cont.mono fun s hs ↦ hs.1) hmem
    obtain ⟨c, hc, hcval⟩ := hivt
    have hsq := hY_sq_ge c hc.1
    rw [hcval] at hsq
    norm_num at hsq
  have hr0_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt r0 (4 * (k + r0 t) * Y t) (Ici 0) t := by
    intro t ht
    have hd := hasDerivWithinAt_norm_sq_complex_al (hz0_deriv t ht)
    convert hd using 1
    rw [perALVF_zmod2_zero]
    dsimp only [r0, Y]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]
    ring
  let g : ℝ → ℝ := fun s ↦ r0 s + (1 / 8 : ℝ) * s
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 16,
      HasDerivWithinAt g (4 * (k + r0 s) * Y s + 1 / 8) (Icc 0 16) s := fun s hs ↦ by
    have h1 := (hr0_deriv s hs.1).mono (fun x hx ↦ hx.1 : Icc (0 : ℝ) 16 ⊆ Ici 0)
    have h2 : HasDerivWithinAt (fun x ↦ (1 / 8 : ℝ) * x) (1 / 8) (Icc 0 16) s := by
      simpa using ((hasDerivAt_id s).const_mul (1 / 8 : ℝ)).hasDerivWithinAt
    exact h1.add h2
  have hg_anti : AntitoneOn g (Icc (0 : ℝ) 16) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 16)
      (fun s hs ↦ (hg_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ by
        have hs0 : 0 ≤ s := (interior_subset hs).1
        have hY_neg : Y s < -(1 / 2 : ℝ) := hY_lt s hs0
        have hr0_nn : 0 ≤ r0 s := sq_nonneg _
        rw [hk_val]
        nlinarith)
  have hle16 : g 16 ≤ g 0 := hg_anti ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  have hr0_16_nonneg : 0 ≤ r0 16 := sq_nonneg _
  have hr0_0 : r0 0 = 1 := by simp [r0, hφ0_0]
  dsimp only [g] at hle16
  linarith

end Papers.arxiv_2312_03683
