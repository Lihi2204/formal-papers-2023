module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Battarbee, Delaram Kahrobaei,
   Ludovic Perret, Siamak F. Shahandashti, "SPDH-Sign: towards Efficient, Post-quantum
   Group-based Signatures", arXiv:2304.12900, https://arxiv.org/abs/2304.12900. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Primitives for the Abelian Hidden Shift Problem (Section 4.1)

This module formalizes the Abelian Hidden Shift Problem definition (`main.tex:916-918`) and the
exact Hilbert-space quantum primitives used in Kuperberg's subexponential quantum algorithm on
`ℤ_n`:

* The Quantum Fourier Transform `qftUnitary n` on `EuclideanSpace ℂ (ZMod n)` (proved unitary).
* The one-query hidden-shift oracle unitary `oracleUnitary f₀ f₁` and exact state preparation
  `preparedState`, proving that measuring `(k, y)` produces a uniformly random frequency
  `k : ZMod n` and collapses the first qubit (up to a unit global phase) to the phase state
  `phaseQubit n s k = (|0⟩ + ω_n^{k s} |1⟩) / √2`.
* The two-qubit CNOT combination unitary `cnotUnitary`, proving that measuring the target qubit
  yields `true` with exact probability `1 / 2` and collapses the control qubit (up to a unit
  global phase) to `phaseQubit n s (k₁ - k₂)`.
* Single-qubit `X`-basis (`hadamardUnitary`) and `Y`-basis (`yBasisUnitary`) measurement gates
  with exact Born probabilities `(1 + cos(2πks/n)) / 2` and `(1 + sin(2πks/n)) / 2`, and exact
  certainty for parity extraction when `n = 2m` and `k = m`.

## Main definitions

* `Papers.arxiv_2304_12900.HidesShift`: Abelian Hidden Shift relation `f(a) = g(a + h)`.
* `Papers.arxiv_2304_12900.omega`, `Papers.arxiv_2304_12900.qftUnitary`: roots of unity and
  the Quantum Fourier Transform on `ℤ_n`.
* `Papers.arxiv_2304_12900.phaseQubit`: single-qubit phase state `(|0⟩ + ω_n^{k s} |1⟩) / √2`.
* `Papers.arxiv_2304_12900.oracleUnitary`, `Papers.arxiv_2304_12900.preparedState`:
  one-query quantum phase-state preparation from hidden-shift oracles `(f₀, f₁)`.
* `Papers.arxiv_2304_12900.cnotUnitary`, `Papers.arxiv_2304_12900.hadamardUnitary`,
  `Papers.arxiv_2304_12900.yBasisUnitary`: elementary quantum gates.

## Main results

* `Papers.arxiv_2304_12900.HidesShift.unique`: uniqueness of the hidden shift.
* `Papers.arxiv_2304_12900.preparedState_apply_of_mem`,
  `Papers.arxiv_2304_12900.preparedState_freqProb`: exact uniform frequency marginal `1 / n`
  and exact post-measurement phase qubit up to unit global phase.
* `Papers.arxiv_2304_12900.cnot_phaseQubit_prob_true`,
  `Papers.arxiv_2304_12900.cnot_phaseQubit_post_true`: exact `1 / 2` CNOT combination law.
* `Papers.arxiv_2304_12900.hadamard_phaseQubit_prob_false`,
  `Papers.arxiv_2304_12900.hadamard_phaseQubit_half_exact`,
  `Papers.arxiv_2304_12900.yBasis_phaseQubit_prob_false`: exact Born measurement laws.
-/

public section

namespace Papers.arxiv_2304_12900

open Finset Cslib.Quantum

/-! ### Section 4.1 Definition: Abelian Hidden Shift Problem -/

/-- Two injective functions `f, g : A → S` on an abelian group `A` hide a shift `h ∈ A` if
`f(a) = g(a + h)` for all `a ∈ A` (Section 4.1, Definition, `main.tex:916-918`). -/
def HidesShift {A S : Type*} [AddCommGroup A] (f g : A → S) (h : A) : Prop :=
  Function.Injective f ∧ Function.Injective g ∧ ∀ a : A, f a = g (a + h)

/-- Construct a `HidesShift` witness from injectivity of both oracles and the shift identity. -/
theorem HidesShift.mk {A S : Type*} [AddCommGroup A] {f g : A → S} {h : A}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hshift : ∀ a : A, f a = g (a + h)) : HidesShift f g h :=
  ⟨hf, hg, hshift⟩

theorem HidesShift.injective_fst {A S : Type*} [AddCommGroup A] {f g : A → S} {h : A}
    (H : HidesShift f g h) : Function.Injective f := H.1

theorem HidesShift.injective_snd {A S : Type*} [AddCommGroup A] {f g : A → S} {h : A}
    (H : HidesShift f g h) : Function.Injective g := H.2.1

theorem HidesShift.shift_eq {A S : Type*} [AddCommGroup A] {f g : A → S} {h : A}
    (H : HidesShift f g h) (a : A) : f a = g (a + h) := H.2.2 a

/-- A hidden shift between injective functions on a group is unique. -/
theorem HidesShift.unique {A S : Type*} [AddCommGroup A] {f g : A → S} {h₁ h₂ : A}
    (H₁ : HidesShift f g h₁) (H₂ : HidesShift f g h₂) : h₁ = h₂ := by
  have heq : g (0 + h₁) = g (0 + h₂) := (H₁.2.2 0).symm.trans (H₂.2.2 0)
  have hadd := H₁.2.1 heq
  simpa only [zero_add] using hadd

/-- Hidden-shift functions have equal images: every `f a` equals `g (a + h)` and every `g b`
equals `f (b - h)`. -/
theorem HidesShift.exists_preimage_iff {A S : Type*} [AddCommGroup A] {f g : A → S} {h : A}
    (H : HidesShift f g h) (y : S) :
    (∃ a : A, f a = y) ↔ (∃ b : A, g b = y) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a + h, (H.2.2 a).symm⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b - h, by rw [H.2.2, sub_add_cancel]⟩

/-! ### Roots of Unity on `ZMod n` and Quantum Fourier Transform -/

/-- Primitive `n`-th root phase `ω_n^z = exp(2πi · z.val / n)` for `z : ZMod n`. -/
noncomputable def omega (n : ℕ) (z : ZMod n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (z.val : ℂ) / (n : ℂ))

theorem omega_zero (n : ℕ) : omega n 0 = 1 := by
  simp [omega]

theorem norm_omega (n : ℕ) (z : ZMod n) : ‖omega n z‖ = 1 := by
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * (z.val : ℂ) / (n : ℂ) =
        ((2 * Real.pi * (z.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [omega, harg, Complex.norm_exp_ofReal_mul_I]

theorem omega_add (n : ℕ) [NeZero n] (a b : ZMod n) :
    omega n (a + b) = omega n a * omega n b := by
  rw [omega, omega, omega, ← Complex.exp_add]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hmod : (a + b).val + n * ((a.val + b.val) / n) = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (a.val + b.val) n
  have hcast : ((a + b).val : ℂ) + (n : ℂ) * (((a.val + b.val) / n : ℕ) : ℂ) =
      (a.val : ℂ) + (b.val : ℂ) := by
    exact_mod_cast hmod
  have hdiff :
      2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (n : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (b.val : ℂ) / (n : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((a + b).val : ℂ) / (n : ℂ) +
        (((a.val + b.val) / n : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hsum :
        2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) + (b.val : ℂ)) / (n : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I *
          (((a + b).val : ℂ) + (n : ℂ) * (((a.val + b.val) / n : ℕ) : ℂ)) / (n : ℂ) := by
      rw [hcast]
    calc 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (n : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (b.val : ℂ) / (n : ℂ)
        = 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) + (b.val : ℂ)) / (n : ℂ) := by ring
      _ = 2 * (Real.pi : ℂ) * Complex.I *
          (((a + b).val : ℂ) + (n : ℂ) * (((a.val + b.val) / n : ℕ) : ℂ)) / (n : ℂ) := hsum
      _ = _ := by field_simp [hn]
  rw [hdiff, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem omega_neg (n : ℕ) [NeZero n] (a : ZMod n) :
    omega n (-a) = starRingEnd ℂ (omega n a) := by
  have hmul : omega n (-a) * omega n a = 1 := by
    rw [← omega_add, neg_add_cancel, omega_zero]
  have hconj : starRingEnd ℂ (omega n a) * omega n a = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_omega, one_pow,
      Complex.ofReal_one]
  have hne : omega n a ≠ 0 := by
    intro h0
    have := norm_omega n a
    rw [h0, norm_zero] at this
    norm_num at this
  exact mul_right_cancel₀ hne (hmul.trans hconj.symm)

theorem omega_sub (n : ℕ) [NeZero n] (a b : ZMod n) :
    omega n (a - b) = omega n a * starRingEnd ℂ (omega n b) := by
  rw [sub_eq_add_neg, omega_add, omega_neg]

theorem omega_ne_one_of_ne_zero {n : ℕ} [NeZero n] {a : ZMod n} (ha : a ≠ 0) :
    omega n a ≠ 1 := by
  have hpos : 0 < a.val := Nat.pos_of_ne_zero fun h0 =>
    ha (by rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero])
  have hlt : a.val < n := ZMod.val_lt a
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
    Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have hpow : omega n a = (Complex.exp (2 * Real.pi * Complex.I / n)) ^ a.val := by
    rw [omega, ← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hpow]
  intro h1
  have hdvd : n ∣ a.val := hprim.dvd_of_pow_eq_one a.val h1
  exact Nat.not_lt.mpr (Nat.le_of_dvd hpos hdvd) hlt

/-- Character orthogonality on `ZMod n`: `∑ k : ZMod n, ω_n^{k a} = n` if `a = 0`, else `0`. -/
theorem sum_omega (n : ℕ) [NeZero n] (a : ZMod n) :
    ∑ k : ZMod n, omega n (k * a) = if a = 0 then (n : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp only [mul_zero, omega_zero, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one,
      ↓reduceIte]
  · simp only [ha, ↓reduceIte]
    have hshift : omega n a * ∑ k : ZMod n, omega n (k * a) =
        ∑ k : ZMod n, omega n (k * a) := by
      rw [mul_sum]
      calc ∑ k : ZMod n, omega n a * omega n (k * a)
          = ∑ k : ZMod n, omega n ((k + 1) * a) := by
              refine sum_congr rfl fun k _ => ?_
              rw [add_mul, one_mul, omega_add, mul_comm]
        _ = ∑ k : ZMod n, omega n (k * a) :=
              Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun k => omega n (k * a))
    have hzero : (omega n a - 1) * ∑ k : ZMod n, omega n (k * a) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (omega_ne_one_of_ne_zero ha))

/-- Parseval identity for the discrete Fourier transform on `ZMod n`. -/
private theorem sum_norm_sq_dft (n : ℕ) [NeZero n] (f : ZMod n → ℂ) :
    ∑ k : ZMod n, ‖∑ a : ZMod n, omega n (k * a) * f a‖ ^ 2 =
      (n : ℝ) * ∑ a : ZMod n, ‖f a‖ ^ 2 := by
  have hC : ((∑ k : ZMod n, ‖∑ a : ZMod n, omega n (k * a) * f a‖ ^ 2 : ℝ) : ℂ) =
      (((n : ℝ) * ∑ a : ZMod n, ‖f a‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hsq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := fun z => by
      rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hsq, map_sum, map_mul, sum_mul_sum]
    calc ∑ k : ZMod n, ∑ a : ZMod n, ∑ b : ZMod n,
          omega n (k * a) * f a * (starRingEnd ℂ (omega n (k * b)) * starRingEnd ℂ (f b))
        = ∑ a : ZMod n, ∑ b : ZMod n,
            (∑ k : ZMod n, omega n (k * (a - b))) * (f a * starRingEnd ℂ (f b)) := by
          rw [sum_comm]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun b _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun k _ => ?_
          rw [mul_sub, omega_sub]
          ring
      _ = ∑ a : ZMod n, ∑ b : ZMod n,
            (if a - b = 0 then (n : ℂ) else 0) * (f a * starRingEnd ℂ (f b)) := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [sum_omega]
      _ = ∑ a : ZMod n, (n : ℂ) * (f a * starRingEnd ℂ (f a)) := by
          refine sum_congr rfl fun a _ => ?_
          rw [sum_eq_single a]
          · simp only [sub_self, ↓reduceIte]
          · intro b _ hba
            have hne : a - b ≠ 0 := sub_ne_zero.mpr hba.symm
            simp [hne]
          · intro ha; exact absurd (mem_univ a) ha
      _ = (n : ℂ) * ∑ a : ZMod n, f a * starRingEnd ℂ (f a) := by
          rw [mul_sum]
  exact Complex.ofReal_injective hC

/-- The Quantum Fourier Transform `QFT_n` on `EuclideanSpace ℂ (ZMod n)`, proved to be an
exact linear isometry equivalence (`≃ₗᵢ[ℂ]`). -/
noncomputable def qftUnitary (n : ℕ) [NeZero n] :
    EuclideanSpace ℂ (ZMod n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod n) :=
  LinearIsometryEquiv.ofLinearIsometry
    { toFun := fun ψ => WithLp.toLp 2 fun k =>
        (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * ∑ a : ZMod n, omega n (k * a) * ψ.ofLp a
      map_add' := fun ψ φ => by
        ext k
        simp only [PiLp.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun c ψ => by
        ext k
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun a _ => by ring
      norm_map' := fun ψ => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [norm_mul, mul_pow, ← mul_sum]
        rw [sum_norm_sq_dft n (fun a => ψ.ofLp a), Complex.norm_real, Real.norm_eq_abs, sq_abs,
          inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_mul] }
    { toFun := fun ψ => WithLp.toLp 2 fun a =>
        (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * ∑ k : ZMod n, omega n (-(k * a)) * ψ.ofLp k
      map_add' := fun ψ φ => by
        ext a
        simp only [PiLp.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun c ψ => by
        ext a
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun k _ => by ring }
    (by
      ext ψ k
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, LinearMap.coe_mk,
        AddHom.coe_mk, PiLp.toLp_apply]
      have hsqrt : (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * (((Real.sqrt n)⁻¹ : ℝ) : ℂ) = (n : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n),
          Complex.ofReal_inv, Complex.ofReal_natCast]
      calc (((Real.sqrt n)⁻¹ : ℝ) : ℂ) *
            ∑ a : ZMod n, omega n (k * a) *
              ((((Real.sqrt n)⁻¹ : ℝ) : ℂ) * ∑ l : ZMod n, omega n (-(l * a)) * ψ.ofLp l)
          = (n : ℂ)⁻¹ *
              ∑ l : ZMod n, (∑ a : ZMod n, omega n (a * (k - l))) * ψ.ofLp l := by
            rw [← hsqrt, mul_assoc]
            congr 1
            calc ∑ a : ZMod n, omega n (k * a) *
                    ((((Real.sqrt n)⁻¹ : ℝ) : ℂ) *
                      ∑ l : ZMod n, omega n (-(l * a)) * ψ.ofLp l)
                = (((Real.sqrt n)⁻¹ : ℝ) : ℂ) *
                    ∑ a : ZMod n, ∑ l : ZMod n,
                      omega n (k * a) * (omega n (-(l * a)) * ψ.ofLp l) := by
                  rw [mul_sum]
                  refine sum_congr rfl fun a _ => ?_
                  rw [mul_left_comm, mul_sum]
              _ = (((Real.sqrt n)⁻¹ : ℝ) : ℂ) *
                    ∑ l : ZMod n, (∑ a : ZMod n, omega n (a * (k - l))) * ψ.ofLp l := by
                  congr 1
                  rw [sum_comm]
                  refine sum_congr rfl fun l _ => ?_
                  rw [sum_mul]
                  refine sum_congr rfl fun a _ => ?_
                  rw [mul_sub, sub_eq_add_neg, omega_add, mul_comm a k, mul_comm a l]
                  ring
        _ = ψ.ofLp k := by
            simp_rw [sum_omega]
            rw [sum_eq_single k]
            · simp [Nat.cast_ne_zero.mpr (NeZero.ne n)]
            · intro l _ hlk
              have hne : k - l ≠ 0 := sub_ne_zero.mpr hlk.symm
              simp [hne]
            · intro hk; exact absurd (mem_univ k) hk)
    (by
      ext ψ a
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, LinearMap.coe_mk,
        AddHom.coe_mk, PiLp.toLp_apply]
      have hsqrt : (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * (((Real.sqrt n)⁻¹ : ℝ) : ℂ) = (n : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n),
          Complex.ofReal_inv, Complex.ofReal_natCast]
      calc (((Real.sqrt n)⁻¹ : ℝ) : ℂ) *
            ∑ k : ZMod n, omega n (-(k * a)) *
              ((((Real.sqrt n)⁻¹ : ℝ) : ℂ) * ∑ b : ZMod n, omega n (k * b) * ψ.ofLp b)
          = (n : ℂ)⁻¹ *
              ∑ b : ZMod n, (∑ k : ZMod n, omega n (k * (b - a))) * ψ.ofLp b := by
            rw [← hsqrt, mul_assoc]
            congr 1
            calc ∑ k : ZMod n, omega n (-(k * a)) *
                    ((((Real.sqrt n)⁻¹ : ℝ) : ℂ) *
                      ∑ b : ZMod n, omega n (k * b) * ψ.ofLp b)
                = (((Real.sqrt n)⁻¹ : ℝ) : ℂ) *
                    ∑ k : ZMod n, ∑ b : ZMod n,
                      omega n (-(k * a)) * (omega n (k * b) * ψ.ofLp b) := by
                  rw [mul_sum]
                  refine sum_congr rfl fun k _ => ?_
                  rw [mul_left_comm, mul_sum]
              _ = (((Real.sqrt n)⁻¹ : ℝ) : ℂ) *
                    ∑ b : ZMod n, (∑ k : ZMod n, omega n (k * (b - a))) * ψ.ofLp b := by
                  congr 1
                  rw [sum_comm]
                  refine sum_congr rfl fun b _ => ?_
                  rw [sum_mul]
                  refine sum_congr rfl fun k _ => ?_
                  rw [mul_sub, sub_eq_add_neg, omega_add]
                  ring
        _ = ψ.ofLp a := by
            simp_rw [sum_omega]
            rw [sum_eq_single a]
            · simp [Nat.cast_ne_zero.mpr (NeZero.ne n)]
            · intro b _ hba
              have hne : b - a ≠ 0 := sub_ne_zero.mpr hba
              simp [hne]
            · intro ha; exact absurd (mem_univ a) ha)

theorem qftUnitary_apply (n : ℕ) [NeZero n] (ψ : EuclideanSpace ℂ (ZMod n)) (k : ZMod n) :
    (qftUnitary n ψ).ofLp k =
      (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * ∑ a : ZMod n, omega n (k * a) * ψ.ofLp a := by
  rfl

/-! ### Phase Qubits and One-Query Hidden-Shift Preparation -/

/-- The single-qubit phase state `|ψ_k⟩ = (|0⟩ + ω_n^{k s} |1⟩) / √2` on `EuclideanSpace ℂ Bool`.
-/
noncomputable def phaseQubit (n : ℕ) (s k : ZMod n) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b =>
    if b then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * omega n (k * s)
    else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

@[simp]
theorem phaseQubit_false (n : ℕ) (s k : ZMod n) :
    (phaseQubit n s k).ofLp false = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by rfl

@[simp]
theorem phaseQubit_true (n : ℕ) (s k : ZMod n) :
    (phaseQubit n s k).ofLp true = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * omega n (k * s) := by rfl

theorem norm_phaseQubit (n : ℕ) (s k : ZMod n) :
    ‖phaseQubit n s k‖ = 1 := by
  have hsq : ‖phaseQubit n s k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [phaseQubit_false, phaseQubit_true, norm_mul, norm_omega, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg (phaseQubit n s k)]

/-- Involutive basis permutation implementing a coherent quantum oracle call to `(f₀, f₁)` on
register `Bool × ZMod n × Option S`: swaps `none ↔ some (f_b a)`. -/
def oracleSwap {n : ℕ} {S : Type*} [DecidableEq S] (f₀ f₁ : ZMod n → S) :
    Bool × ZMod n × Option S ≃ Bool × ZMod n × Option S where
  toFun := fun (b, a, opt) =>
    let y := if b then f₁ a else f₀ a
    match opt with
    | none => (b, a, some y)
    | some z => if z = y then (b, a, none) else (b, a, some z)
  invFun := fun (b, a, opt) =>
    let y := if b then f₁ a else f₀ a
    match opt with
    | none => (b, a, some y)
    | some z => if z = y then (b, a, none) else (b, a, some z)
  left_inv := fun (b, a, opt) => by
    cases opt with
    | none => cases b <;> simp
    | some z =>
      cases b
      · dsimp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hz : z = f₀ a <;> simp [hz]
      · dsimp only [↓reduceIte]
        by_cases hz : z = f₁ a <;> simp [hz]
  right_inv := fun (b, a, opt) => by
    cases opt with
    | none => cases b <;> simp
    | some z =>
      cases b
      · dsimp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hz : z = f₀ a <;> simp [hz]
      · dsimp only [↓reduceIte]
        by_cases hz : z = f₁ a <;> simp [hz]

/-- Exact unitary operator implementing one coherent quantum query to `(f₀, f₁)`. -/
noncomputable def oracleUnitary {n : ℕ} [NeZero n] {S : Type*} [Fintype S] [DecidableEq S]
    (f₀ f₁ : ZMod n → S) :
    EuclideanSpace ℂ (Bool × ZMod n × Option S) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Bool × ZMod n × Option S) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (oracleSwap f₀ f₁)

/-- Initial uniform superposition `|Φ₀⟩ = (2n)^{-1/2} ∑_{b, a} |b, a, none⟩`. -/
noncomputable def initSuperposition (n : ℕ) (S : Type*) :
    EuclideanSpace ℂ (Bool × ZMod n × Option S) :=
  WithLp.toLp 2 fun (_, _, opt) =>
    match opt with
    | none => (((Real.sqrt (2 * n))⁻¹ : ℝ) : ℂ)
    | some _ => 0

theorem norm_initSuperposition (n : ℕ) [NeZero n] (S : Type*) [Fintype S] :
    ‖initSuperposition n S‖ = 1 := by
  have hsq : ‖initSuperposition n S‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_option, initSuperposition, PiLp.toLp_apply,
      norm_zero, zero_pow two_ne_zero, sum_const_zero, add_zero, sum_const, card_univ,
      ZMod.card, Fintype.card_bool, nsmul_eq_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * n), Nat.cast_ofNat]
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    field_simp [hn]
  nlinarith [norm_nonneg (initSuperposition n S)]

/-- Applying `QFT_n` to the middle `ZMod n` register of `Bool × ZMod n × Option S`. -/
noncomputable def qftMiddle (n : ℕ) [NeZero n] (S : Type*) [Fintype S] :
    EuclideanSpace ℂ (Bool × ZMod n × Option S) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Bool × ZMod n × Option S) :=
  let e : Bool × ZMod n × Option S ≃ (_ : Bool × Option S) × ZMod n :=
    { toFun := fun (b, a, opt) => ⟨(b, opt), a⟩
      invFun := fun ⟨(b, opt), a⟩ => (b, a, opt)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).trans <|
    (LinearIsometryEquiv.piLpCurry ℂ 2 (fun _ : Bool × Option S => fun _ : ZMod n => ℂ)).trans <|
      (LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Bool × Option S => qftUnitary n)).trans <|
        ((LinearIsometryEquiv.piLpCurry ℂ 2
          (fun _ : Bool × Option S => fun _ : ZMod n => ℂ)).symm).trans
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm)

theorem qftMiddle_apply (n : ℕ) [NeZero n] (S : Type*) [Fintype S]
    (ψ : EuclideanSpace ℂ (Bool × ZMod n × Option S)) (b : Bool) (k : ZMod n) (opt : Option S) :
    (qftMiddle n S ψ).ofLp (b, k, opt) =
      (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * ∑ a : ZMod n, omega n (k * a) * ψ.ofLp (b, a, opt) := by
  rfl

/-- The quantum state after 1 coherent query to `(f₀, f₁)` followed by `QFT_n` on the input
register. -/
noncomputable def preparedState {n : ℕ} [NeZero n] {S : Type*} [Fintype S] [DecidableEq S]
    (f₀ f₁ : ZMod n → S) : EuclideanSpace ℂ (Bool × ZMod n × Option S) :=
  qftMiddle n S (oracleUnitary f₀ f₁ (initSuperposition n S))

theorem norm_preparedState {n : ℕ} [NeZero n] {S : Type*} [Fintype S] [DecidableEq S]
    (f₀ f₁ : ZMod n → S) :
    ‖preparedState f₀ f₁‖ = 1 := by
  rw [preparedState, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    norm_initSuperposition]

/-- Exact amplitudes of `preparedState f₀ f₁` at every basis state `(b, k, some y)`. -/
theorem preparedState_apply_some {n : ℕ} [NeZero n] {S : Type*} [Fintype S] [DecidableEq S]
    (f₀ f₁ : ZMod n → S) (b : Bool) (k : ZMod n) (y : S) :
    (preparedState f₀ f₁).ofLp (b, k, some y) =
      (((Real.sqrt 2 : ℝ) * (n : ℝ))⁻¹ : ℂ) *
        ∑ a : ZMod n, if (if b then f₁ a else f₀ a) = y then omega n (k * a) else 0 := by
  have hsqrt :
      (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 * n))⁻¹ : ℝ) : ℂ) =
        (((Real.sqrt 2 : ℝ) * (n : ℝ))⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2),
      mul_left_comm, Real.mul_self_sqrt (Nat.cast_nonneg n)]
    push_cast
    ring
  rw [preparedState, qftMiddle_apply, ← hsqrt, mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change omega n (k * a) * (initSuperposition n S).ofLp ((oracleSwap f₀ f₁).symm (b, a, some y)) = _
  dsimp only [oracleSwap, initSuperposition, Equiv.coe_fn_symm_mk]
  by_cases hy : (if b then f₁ a else f₀ a) = y
  · simp only [hy.symm, ↓reduceIte]
    ring
  · have hne : y ≠ (if b then f₁ a else f₀ a) := Ne.symm hy
    simp [hy, hne]

/-- Exact post-measurement qubit factorization when `HidesShift f₀ f₁ s`: for `y = f₀ a₀`,
the amplitude fiber over `b : Bool` at `(k, some y)` is `(1 / n) * ω_n^{k a₀} * |ψ_k⟩`. -/
theorem preparedState_apply_of_mem {n : ℕ} [NeZero n] {S : Type*} [Fintype S] [DecidableEq S]
    {f₀ f₁ : ZMod n → S} {s : ZMod n} (H : HidesShift f₀ f₁ s)
    (k a₀ : ZMod n) (b : Bool) :
    (preparedState f₀ f₁).ofLp (b, k, some (f₀ a₀)) =
      (n : ℂ)⁻¹ * omega n (k * a₀) * (phaseQubit n s k).ofLp b := by
  rw [preparedState_apply_some]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, phaseQubit_false]
    rw [sum_eq_single a₀]
    · simp only [↓reduceIte]
      push_cast
      ring
    · intro a _ ha
      have hne : f₀ a ≠ f₀ a₀ := fun h => ha (H.1 h)
      simp [hne]
    · intro ha; exact absurd (mem_univ a₀) ha
  | true =>
    simp only [↓reduceIte, phaseQubit_true]
    rw [sum_eq_single (a₀ + s)]
    · rw [← H.2.2 a₀]
      simp only [↓reduceIte, mul_add, omega_add]
      push_cast
      ring
    · intro a _ ha
      have hne : f₁ a ≠ f₀ a₀ := fun h => ha (H.2.1 (h.trans (H.2.2 a₀)))
      simp [hne]
    · intro ha; exact absurd (mem_univ (a₀ + s)) ha

/-- Outside the image of `f₀`, `preparedState` has zero amplitude. -/
theorem preparedState_apply_of_not_mem {n : ℕ} [NeZero n] {S : Type*} [Fintype S] [DecidableEq S]
    {f₀ f₁ : ZMod n → S} {s : ZMod n} (H : HidesShift f₀ f₁ s)
    (b : Bool) (k : ZMod n) {y : S} (hy : ¬ ∃ a₀ : ZMod n, f₀ a₀ = y) :
    (preparedState f₀ f₁).ofLp (b, k, some y) = 0 := by
  rw [preparedState_apply_some]
  suffices h : (∑ a : ZMod n, if (if b then f₁ a else f₀ a) = y then omega n (k * a) else 0) = 0 by
    rw [h, mul_zero]
  refine sum_eq_zero fun a _ => ?_
  cases b
  · have hne : f₀ a ≠ y := fun h => hy ⟨a, h⟩
    simp [hne]
  · have hne : f₁ a ≠ y := fun h => hy ((H.exists_preimage_iff y).mpr ⟨a, h⟩)
    simp [hne]

/-- Exact Born-rule probability of measuring frequency `k : ZMod n` in `preparedState f₀ f₁`:
for every `k`, the marginal measurement probability is exactly `1 / n`. -/
theorem preparedState_freqProb {n : ℕ} [NeZero n] {S : Type*} [Fintype S] [DecidableEq S]
    {f₀ f₁ : ZMod n → S} {s : ZMod n} (H : HidesShift f₀ f₁ s) (k : ZMod n) :
    measureProb (preparedState f₀ f₁)
      (univ.filter fun p : Bool × ZMod n × Option S => p.2.1 = k) = (n : ℝ)⁻¹ := by
  classical
  have hnone : ∀ b : Bool, (preparedState f₀ f₁).ofLp (b, k, none) = 0 := by
    intro b
    rw [preparedState, qftMiddle_apply]
    suffices h : (∑ a : ZMod n,
        omega n (k * a) * (oracleUnitary f₀ f₁ (initSuperposition n S)).ofLp (b, a, none)) = 0 by
      rw [h, mul_zero]
    refine sum_eq_zero fun a _ => ?_
    change omega n (k * a) * (initSuperposition n S).ofLp ((oracleSwap f₀ f₁).symm (b, a, none)) = 0
    simp [oracleSwap, initSuperposition]
  have hsum :
      measureProb (preparedState f₀ f₁)
        (univ.filter fun p : Bool × ZMod n × Option S => p.2.1 = k) =
      ∑ y : S, ∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, k, some y)‖ ^ 2 := by
    rw [measureProb, sum_filter]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_option]
    rw [sum_comm]
    calc ∑ a : ZMod n, ∑ b : Bool,
          ((if a = k then ‖(preparedState f₀ f₁).ofLp (b, a, none)‖ ^ 2 else 0) +
            ∑ y : S, if a = k then ‖(preparedState f₀ f₁).ofLp (b, a, some y)‖ ^ 2 else 0)
        = ∑ b : Bool,
            (‖(preparedState f₀ f₁).ofLp (b, k, none)‖ ^ 2 +
              ∑ y : S, ‖(preparedState f₀ f₁).ofLp (b, k, some y)‖ ^ 2) := by
          rw [sum_eq_single k]
          · simp
          · intro a _ hak
            simp [hak]
          · intro hk; exact absurd (mem_univ k) hk
      _ = ∑ y : S, ∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, k, some y)‖ ^ 2 := by
          simp_rw [hnone, norm_zero, zero_pow two_ne_zero, zero_add]
          rw [sum_comm]
  rw [hsum]
  have him :
      (∑ y : S, ∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, k, some y)‖ ^ 2) =
        ∑ y ∈ univ.image f₀, ∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, k, some y)‖ ^ 2 := by
    symm
    refine sum_subset (subset_univ _) fun y _ hy => ?_
    have hnot : ¬ ∃ a₀ : ZMod n, f₀ a₀ = y := by
      rintro ⟨a₀, rfl⟩
      exact hy (mem_image.mpr ⟨a₀, mem_univ a₀, rfl⟩)
    simp [preparedState_apply_of_not_mem H _ k hnot]
  rw [him, sum_image (fun a _ b _ hab => H.1 hab)]
  have hterm : ∀ a₀ : ZMod n,
      ∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, k, some (f₀ a₀))‖ ^ 2 = ((n : ℝ) ^ 2)⁻¹ := by
    intro a₀
    have h1 : ∀ b : Bool,
        ‖(preparedState f₀ f₁).ofLp (b, k, some (f₀ a₀))‖ ^ 2 =
          ((n : ℝ) ^ 2)⁻¹ * ‖(phaseQubit n s k).ofLp b‖ ^ 2 := by
      intro b
      rw [preparedState_apply_of_mem H k a₀ b, norm_mul, norm_mul, norm_omega, mul_one,
        norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
    simp_rw [h1, ← mul_sum]
    have hnorm := norm_phaseQubit n s k
    have hsum1 : ∑ b : Bool, ‖(phaseQubit n s k).ofLp b‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hnorm, one_pow]
    rw [hsum1, mul_one]
  simp_rw [hterm]
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp [hn]

/-! ### Two-Qubit CNOT Combination Gate -/

/-- Tensor product of two single-qubit states in `EuclideanSpace ℂ (Bool × Bool)`. -/
noncomputable def qubitTensor (ψ₁ ψ₂ : EuclideanSpace ℂ Bool) :
    EuclideanSpace ℂ (Bool × Bool) :=
  WithLp.toLp 2 fun (b₁, b₂) => ψ₁.ofLp b₁ * ψ₂.ofLp b₂

/-- Involutive basis permutation `(b₁, b₂) ↦ (b₁, b₁ ⊕ b₂)` of the two-qubit CNOT gate. -/
def cnotEquiv : Bool × Bool ≃ Bool × Bool where
  toFun := fun (b₁, b₂) => (b₁, xor b₁ b₂)
  invFun := fun (b₁, b₂) => (b₁, xor b₁ b₂)
  left_inv := fun (b₁, b₂) => by cases b₁ <;> cases b₂ <;> rfl
  right_inv := fun (b₁, b₂) => by cases b₁ <;> cases b₂ <;> rfl

/-- Exact two-qubit CNOT unitary gate on `EuclideanSpace ℂ (Bool × Bool)`. -/
noncomputable def cnotUnitary :
    EuclideanSpace ℂ (Bool × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Bool) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ cnotEquiv

/-- Exact amplitudes after applying CNOT to `(u₁ • |ψ_{k₁}⟩) ⊗ (u₂ • |ψ_{k₂}⟩)` and projecting
onto target outcome `true`: the normalized control qubit is `(u₁ * u₂ * ω_n^{k₂ s}) • |ψ_{k₁-k₂}⟩`.
-/
theorem cnot_phaseQubit_post_true {n : ℕ} [NeZero n] (s k₁ k₂ : ZMod n) (u₁ u₂ : ℂ) (b : Bool) :
    (cnotUnitary (qubitTensor (u₁ • phaseQubit n s k₁) (u₂ • phaseQubit n s k₂))).ofLp (b, true) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((u₁ * u₂ * omega n (k₂ * s)) • phaseQubit n s (k₁ - k₂)).ofLp b := by
  change (u₁ • phaseQubit n s k₁).ofLp b * (u₂ • phaseQubit n s k₂).ofLp (xor b true) = _
  cases b with
  | false =>
    simp only [Bool.false_xor, PiLp.smul_apply, smul_eq_mul, phaseQubit_false, phaseQubit_true]
    ring
  | true =>
    simp only [Bool.true_xor, PiLp.smul_apply, smul_eq_mul, phaseQubit_true]
    have hom : omega n (k₂ * s) * omega n ((k₁ - k₂) * s) = omega n (k₁ * s) := by
      rw [← omega_add, ← add_mul, add_sub_cancel]
    calc u₁ * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * omega n (k₁ * s)) *
          (u₂ * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
        = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (u₁ * u₂ * (omega n (k₂ * s) * omega n ((k₁ - k₂) * s)) *
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by rw [hom]; ring
      _ = _ := by ring

/-- Exact Born-rule probability `1 / 2` of measuring `true` on the second qubit after CNOT on
two unit-phase-shifted phase qubits. -/
theorem cnot_phaseQubit_prob_true {n : ℕ} [NeZero n] (s k₁ k₂ : ZMod n) {u₁ u₂ : ℂ}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    measureProb (cnotUnitary (qubitTensor (u₁ • phaseQubit n s k₁) (u₂ • phaseQubit n s k₂)))
      (univ.filter fun p : Bool × Bool => p.2 = true) = 1 / 2 := by
  rw [measureProb, sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, add_zero]
  have hterm : ∀ b : Bool,
      ‖(cnotUnitary (qubitTensor (u₁ • phaseQubit n s k₁)
        (u₂ • phaseQubit n s k₂))).ofLp (b, true)‖ ^ 2 =
      (1 / 2 : ℝ) * ‖(phaseQubit n s (k₁ - k₂)).ofLp b‖ ^ 2 := by
    intro b
    rw [cnot_phaseQubit_post_true, PiLp.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_mul,
      norm_mul, hu₁, hu₂, norm_omega, one_mul, one_mul, one_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2), one_div]
  rw [hterm true, hterm false, ← mul_add]
  have hsum :
      ‖(phaseQubit n s (k₁ - k₂)).ofLp true‖ ^ 2 +
        ‖(phaseQubit n s (k₁ - k₂)).ofLp false‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (phaseQubit n s (k₁ - k₂))
    rw [norm_phaseQubit, one_pow, Fintype.sum_bool] at h
    exact h.symm
  rw [hsum, mul_one]

/-! ### Single-Qubit Hadamard (`X`-Basis) and `Y`-Basis Measurements -/

/-- Exact single-qubit Hadamard unitary `H` on `EuclideanSpace ℂ Bool`. -/
noncomputable def hadamardUnitary :
    EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool :=
  LinearIsometryEquiv.ofLinearIsometry
    { toFun := fun ψ => WithLp.toLp 2 fun b =>
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          if b then (ψ.ofLp false - ψ.ofLp true) else (ψ.ofLp false + ψ.ofLp true)
      map_add' := fun ψ φ => by
        ext b
        cases b <;> simp only [PiLp.add_apply, Bool.false_eq_true, ↓reduceIte] <;> ring
      map_smul' := fun c ψ => by
        ext b
        cases b <;> simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
          Bool.false_eq_true, ↓reduceIte] <;> ring
      norm_map' := fun ψ => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_bool,
          Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true, norm_mul, mul_pow,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
        have hpar := parallelogram_law_with_norm ℂ (ψ.ofLp false) (ψ.ofLp true)
        linarith }
    { toFun := fun ψ => WithLp.toLp 2 fun b =>
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          if b then (ψ.ofLp false - ψ.ofLp true) else (ψ.ofLp false + ψ.ofLp true)
      map_add' := fun ψ φ => by
        ext b
        cases b <;> simp only [PiLp.add_apply, Bool.false_eq_true, ↓reduceIte] <;> ring
      map_smul' := fun c ψ => by
        ext b
        cases b <;> simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
          Bool.false_eq_true, ↓reduceIte] <;> ring }
    (by
      ext ψ b
      have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]
        push_cast; rfl
      cases b <;>
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, LinearMap.coe_mk,
          AddHom.coe_mk, PiLp.toLp_apply, Bool.false_eq_true, ↓reduceIte]
      · calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ.ofLp false + ψ.ofLp true) +
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ.ofLp false - ψ.ofLp true))
            = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
                (2 * ψ.ofLp false) := by ring
          _ = ψ.ofLp false := by rw [h2]; ring
      · calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ.ofLp false + ψ.ofLp true) -
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ.ofLp false - ψ.ofLp true))
            = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
                (2 * ψ.ofLp true) := by ring
          _ = ψ.ofLp true := by rw [h2]; ring)
    (by
      ext ψ b
      have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]
        push_cast; rfl
      cases b <;>
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, LinearMap.coe_mk,
          AddHom.coe_mk, PiLp.toLp_apply, Bool.false_eq_true, ↓reduceIte]
      · calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ.ofLp false + ψ.ofLp true) +
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ.ofLp false - ψ.ofLp true))
            = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
                (2 * ψ.ofLp false) := by ring
          _ = ψ.ofLp false := by rw [h2]; ring
      · calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ.ofLp false + ψ.ofLp true) -
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ.ofLp false - ψ.ofLp true))
            = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
                (2 * ψ.ofLp true) := by ring
          _ = ψ.ofLp true := by rw [h2]; ring)

/-- Single-qubit phase gate `S† : |0⟩ ↦ |0⟩, |1⟩ ↦ -i |1⟩`. -/
noncomputable def phaseDagUnitary :
    EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool :=
  LinearIsometryEquiv.ofLinearIsometry
    { toFun := fun ψ => WithLp.toLp 2 fun b =>
        if b then -Complex.I * ψ.ofLp true else ψ.ofLp false
      map_add' := fun ψ φ => by
        ext b
        cases b <;> simp [mul_add]
      map_smul' := fun c ψ => by
        ext b
        cases b
        · simp
        · simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ↓reduceIte]
          ring
      norm_map' := fun ψ => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_bool,
          Fintype.sum_bool]
        simp }
    { toFun := fun ψ => WithLp.toLp 2 fun b =>
        if b then Complex.I * ψ.ofLp true else ψ.ofLp false
      map_add' := fun ψ φ => by
        ext b
        cases b <;> simp [mul_add]
      map_smul' := fun c ψ => by
        ext b
        cases b
        · simp
        · simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ↓reduceIte]
          ring }
    (by
      ext ψ b
      cases b <;> simp [← mul_assoc])
    (by
      ext ψ b
      cases b <;> simp [← mul_assoc])

/-- Exact `Y`-basis rotation unitary `H ∘ S†` on `EuclideanSpace ℂ Bool`. -/
noncomputable def yBasisUnitary :
    EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool :=
  phaseDagUnitary.trans hadamardUnitary

/-- Exact Born-rule probability of outcome `false` when measuring `u • |ψ_k⟩` in the `X`-basis
(`hadamardUnitary`): equals `(1 + cos(2π · (k * s).val / n)) / 2`. -/
theorem hadamard_phaseQubit_prob_false {n : ℕ} (s k : ZMod n) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖(hadamardUnitary (u • phaseQubit n s k)).ofLp false‖ ^ 2 =
      (1 + Real.cos (2 * Real.pi * ((k * s).val : ℝ) / n)) / 2 := by
  set θ : ℝ := 2 * Real.pi * ((k * s).val : ℝ) / n
  have hom : omega n (k * s) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [omega]
    congr 1
    simp only [θ]
    push_cast
    ring
  have hamp :
      (hadamardUnitary (u • phaseQubit n s k)).ofLp false =
        u * ((2 : ℂ)⁻¹ * (1 + Complex.exp ((θ : ℂ) * Complex.I))) := by
    change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (u * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
        u * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * omega n (k * s))) = _
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]
      push_cast; rfl
    rw [hom]
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (u * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
            u * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        = u * (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (1 + Complex.exp ((θ : ℂ) * Complex.I))) := by ring
      _ = _ := by rw [h2]
  rw [hamp, norm_mul, hu, one_mul, norm_mul, norm_inv, Complex.norm_ofNat, mul_pow, inv_pow,
    Complex.sq_norm, Complex.normSq_apply]
  rw [Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.one_re, Complex.cos_ofReal_re, Complex.mul_re,
    Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one,
    sub_zero, add_zero, Complex.add_im, Complex.one_im, Complex.cos_ofReal_im, Complex.mul_im,
    zero_add]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Exact parity extraction when `n = 2 * m` (`m > 0`) and `k = m`: measuring `u • |ψ_m⟩` in the
Hadamard basis returns `decide (s.val % 2 = 1)` with probability `1`. -/
theorem hadamard_phaseQubit_half_exact {m : ℕ} (hm : 0 < m) (s : ZMod (2 * m)) {u : ℂ}
    (hu : ‖u‖ = 1) :
    ‖(hadamardUnitary (u • phaseQubit (2 * m) s (m : ZMod (2 * m)))).ofLp
      (decide (s.val % 2 = 1))‖ ^ 2 = 1 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hsum :
      ‖(hadamardUnitary (u • phaseQubit (2 * m) s (m : ZMod (2 * m)))).ofLp false‖ ^ 2 +
        ‖(hadamardUnitary (u • phaseQubit (2 * m) s (m : ZMod (2 * m)))).ofLp true‖ ^ 2 = 1 := by
    have hnorm : ‖hadamardUnitary (u • phaseQubit (2 * m) s (m : ZMod (2 * m)))‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, norm_smul, hu, norm_phaseQubit, mul_one]
    have h := EuclideanSpace.norm_sq_eq
      (hadamardUnitary (u • phaseQubit (2 * m) s (m : ZMod (2 * m))))
    rw [hnorm, one_pow, Fintype.sum_bool] at h
    linarith
  have hfalse := hadamard_phaseQubit_prob_false s (m : ZMod (2 * m)) hu
  have hm_val : ((m : ZMod (2 * m)) * s).val = (m * s.val) % (2 * m) := by
    rw [ZMod.val_mul, ZMod.val_natCast_of_lt (by omega)]
  have hmod2 : s.val % 2 = 0 ∨ s.val % 2 = 1 := Nat.mod_two_eq_zero_or_one s.val
  rcases hmod2 with heven | hodd
  · have hdvd : 2 * m ∣ m * s.val := by
      obtain ⟨q, hq⟩ : 2 ∣ s.val := Nat.dvd_of_mod_eq_zero heven
      exact ⟨q, by rw [hq]; ring⟩
    have hval0 : ((m : ZMod (2 * m)) * s).val = 0 := by
      rw [hm_val, Nat.mod_eq_zero_of_dvd hdvd]
    simp only [heven, Nat.zero_ne_one, decide_false]
    rw [hfalse, hval0]
    simp
  · have hmodm : (m * s.val) % (2 * m) = m := by
      have hdiv := Nat.div_add_mod s.val 2
      rw [hodd] at hdiv
      have hmul : m * s.val = m + (2 * m) * (s.val / 2) := by
        calc m * s.val = m * (2 * (s.val / 2) + 1) := congrArg (m * ·) hdiv.symm
          _ = m + (2 * m) * (s.val / 2) := by ring
      rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hvalm : ((m : ZMod (2 * m)) * s).val = m := by rw [hm_val, hmodm]
    have hcos : Real.cos (2 * Real.pi * (m : ℝ) / ((2 * m : ℕ) : ℝ)) = -1 := by
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have harg : 2 * Real.pi * (m : ℝ) / ((2 * m : ℕ) : ℝ) = Real.pi := by
        push_cast
        field_simp [hmR]
      rw [harg, Real.cos_pi]
    simp only [hodd, decide_true]
    rw [hvalm, hcos] at hfalse
    linarith

/-- Exact Born-rule probability of outcome `false` when measuring `u • |ψ_k⟩` in the `Y`-basis
(`yBasisUnitary`): equals `(1 + sin(2π · (k * s).val / n)) / 2`. -/
theorem yBasis_phaseQubit_prob_false {n : ℕ} (s k : ZMod n) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖(yBasisUnitary (u • phaseQubit n s k)).ofLp false‖ ^ 2 =
      (1 + Real.sin (2 * Real.pi * ((k * s).val : ℝ) / n)) / 2 := by
  set θ : ℝ := 2 * Real.pi * ((k * s).val : ℝ) / n
  have hom : omega n (k * s) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [omega]
    congr 1
    simp only [θ]
    push_cast
    ring
  have hamp :
      (yBasisUnitary (u • phaseQubit n s k)).ofLp false =
        u * ((2 : ℂ)⁻¹ * (1 - Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) := by
    change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (u * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
        (-Complex.I) * (u * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * omega n (k * s)))) = _
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]
      push_cast; rfl
    rw [hom]
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (u * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
            (-Complex.I) *
              (u * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))
        = u * (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (1 - Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) := by ring
      _ = _ := by rw [h2]
  rw [hamp, norm_mul, hu, one_mul, norm_mul, norm_inv, Complex.norm_ofNat, mul_pow, inv_pow,
    Complex.sq_norm, Complex.normSq_apply]
  rw [Complex.exp_mul_I]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re, Complex.I_im,
    mul_one, Complex.sin_ofReal_im, mul_zero, add_zero, zero_add, zero_sub, sub_neg_eq_add,
    Complex.sub_im, Complex.one_im, Complex.add_re, Complex.cos_ofReal_re, sub_zero, one_mul]
  nlinarith [Real.sin_sq_add_cos_sq θ]

end Papers.arxiv_2304_12900
