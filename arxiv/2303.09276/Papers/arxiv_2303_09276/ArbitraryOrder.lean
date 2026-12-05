module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Li, "On coupled envelope evolution
   equations in the Hamiltonian theory of nonlinear surface gravity waves", arXiv:2303.09276
   (v1), https://arxiv.org/abs/2303.09276v1, DOI: https://doi.org/10.1017/jfm.2023.205. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09276.Defs
public import Papers.arxiv_2303_09276.PotentialFlow
public import Papers.arxiv_2303_09276.EnvelopeCalculus
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arbitrary-Order Coupled Envelope Evolution Equations (Appendix A)

Formalization of Appendix A (`app:Morder`, `app:vel`, `sub:appforce`) of Yan Li,
*On coupled envelope evolution equations in the Hamiltonian theory of nonlinear surface gravity
waves* (`arXiv:2303.09276v1`).

## Main declarations
- `harmonicSum`, `phiOrderHarmonic`, `wOrderHarmonic_eq_deriv`,
  `phiOrderHarmonic_mode_properties`: arbitrary-order harmonic decompositions and 3D modal
  structure (`eq:hos_ceees`).
- `binomWeight`, `zetaPowTerm`, `zeta_pow_harmonic_expansion`, `zeta_pow_harmonic_expansion_re`,
  `discrepancy_L2451_carrier_power`, `discrepancy_L2453_middle_double_count`: arbitrary-order
  binomial harmonic expansion of `ζ^n` (`eq:zetan_phin`) and literal typo witnesses.
- `harmonicMulKernel`, `phiBarArb`, `wBarArb`, `phiBarArb_reconstruct`, `wBarArb_reconstruct`,
  `hos_reconstruct_via_envelopes`, `phiBarArb_eq_zero_of_odd`, `wBarArb_eq_zero_of_odd`,
  `parity_vanishing_induction`, `parity_vanishing_low_orders`: arbitrary-order envelopes
  (`eqapp:phim0`, `eqs:BW_mj`, `eqapp:wcm`) and odd-parity vanishing.
- `gradDot_harmonic`, `gradSq_harmonic`, `grad_real_eq_shiftedGrad_re`, `gradSqMulEnv`,
  `harmonicProdEnv`, `wConvBarArb`, `scriptWBarArb`, `scriptTBarArb`,
  `scriptWBarArb_reconstruct`, `scriptTBarArb_reconstruct`: arbitrary-order nonlinear forcing
  envelopes (`sub:appforce`).
- `discrepancy_L2561_hosScriptT_index`, `scriptWBar_L2580_literal`,
  `discrepancy_L2592_scriptWBar_heaviside_and_missing_terms`, `scriptTBar_L2606_literal`,
  `discrepancy_L2608_scriptTBar_gradPsi_sign`, `discrepancy_L2616_scriptTBar_j0_double_count`,
  `discrepancy_L2626_scriptTBar_quartic_terms`: analysis of literal Appendix A.2 discrepancies.

## Axiom usage
All declarations are proved using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2303_09276

open MeasureTheory Complex
open scoped InnerProductSpace

public section

/-! ### 1. Arbitrary-order harmonic decompositions and modal structure (`eq:hos_ceees`) -/

/-- Real field reconstructed from harmonic envelopes `C 0, ..., C m` and carrier phase `Ξ`:
`∑_{j=0}^m Re(C j * Ξ^j)`. -/
def harmonicSum (m : ℕ) (C : ℕ → ℂ) (Ξ : ℂ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (C j * Ξ ^ j).re

theorem harmonicSum_def :
    harmonicSum = fun m C Ξ ↦ ∑ j ∈ Finset.range (m + 1), (C j * Ξ ^ j).re := by
  funext m C Ξ; unfold harmonicSum; rfl

@[simp] theorem harmonicSum_apply (m : ℕ) (C : ℕ → ℂ) (Ξ : ℂ) :
    harmonicSum m C Ξ = ∑ j ∈ Finset.range (m + 1), (C j * Ξ ^ j).re := by
  rw [harmonicSum_def]

private lemma half_add_star_eq_re (z : ℂ) :
    (1 / 2 : ℂ) * z + star ((1 / 2 : ℂ) * z) = (z.re : ℂ) := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  ring

private lemma re_eq_half_add_star (z : ℂ) : (z.re : ℂ) = (1 / 2 : ℂ) * (z + star z) := by
  have hh : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, RCLike.star_def, Complex.conj_ofReal]
  rw [mul_add, ← half_add_star_eq_re z, star_mul, hh, mul_comm (star z)]

private lemma sum_range_ite_re {m k : ℕ} (hk : k ≤ m) (z Ξ : ℂ) :
    ∑ j ∈ Finset.range (m + 1), ((if k = j then z else 0) * Ξ ^ j).re = (z * Ξ ^ k).re := by
  have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have hc : ∀ j ∈ Finset.range (m + 1),
      ((if k = j then z else 0) * Ξ ^ j).re = if j = k then (z * Ξ ^ k).re else 0 := fun j _ ↦ by
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]

private lemma sum_range_ite_pred_re {m k : ℕ} (hk : k ≤ m) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ j, P j ↔ k = j) (z Ξ : ℂ) :
    ∑ j ∈ Finset.range (m + 1), ((if P j then z else 0) * Ξ ^ j).re = (z * Ξ ^ k).re := by
  have hc : ∀ j ∈ Finset.range (m + 1),
      ((if P j then z else 0) * Ξ ^ j).re = ((if k = j then z else 0) * Ξ ^ j).re := fun j _ ↦ by
    simp only [hP j]
  rw [Finset.sum_congr rfl hc, sum_range_ite_re hk]

/-- Equivalence between `harmonicSum` and `∑_{j=0}^m ((1/2) C_j Ξ^j + c.c.)` (`eq:hos_ceees`). -/
theorem harmonicSum_eq_half_cc (m : ℕ) (C : ℕ → ℂ) (Ξ : ℂ) :
    (harmonicSum m C Ξ : ℂ) =
      ∑ j ∈ Finset.range (m + 1),
        ((1 / 2 : ℂ) * C j * Ξ ^ j + star ((1 / 2 : ℂ) * C j * Ξ ^ j)) := by
  rw [harmonicSum_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc, half_add_star_eq_re]

/-- Order-`m` 3D velocity potential assembled from modal surface spectra (`eq:hos_ceees`). -/
noncomputable def phiOrderHarmonic (h α : ℝ) (k₀ : Vec2) (ω₀ β : ℝ)
    (b0Hat : ℕ → ℕ → Vec2 → ℂ) (m : ℕ) (x : Vec2) (z t : ℝ) : ℝ :=
  harmonicSum m (fun j ↦ modalPotential h j α k₀ (b0Hat m j) x z) (carrierPhase k₀ ω₀ α β x t)

theorem phiOrderHarmonic_def :
    phiOrderHarmonic = fun h α k₀ ω₀ β b0Hat m x z t ↦
      harmonicSum m (fun j ↦ modalPotential h j α k₀ (b0Hat m j) x z)
        (carrierPhase k₀ ω₀ α β x t) := by
  funext h α k₀ ω₀ β b0Hat m x z t; unfold phiOrderHarmonic; rfl

@[simp] theorem phiOrderHarmonic_apply (h α : ℝ) (k₀ : Vec2) (ω₀ β : ℝ)
    (b0Hat : ℕ → ℕ → Vec2 → ℂ) (m : ℕ) (x : Vec2) (z t : ℝ) :
    phiOrderHarmonic h α k₀ ω₀ β b0Hat m x z t =
      harmonicSum m (fun j ↦ modalPotential h j α k₀ (b0Hat m j) x z)
        (carrierPhase k₀ ω₀ α β x t) := by
  rw [phiOrderHarmonic_def]

/-- Vertical differentiation commutes with the finite harmonic sum, giving
`w^{(m)} = ∂_z Φ^{(m)} = ∑_{j=0}^m Re(∂_z B^{(mj)} Ξ^j)` (`eq:hos_ceees`). -/
theorem wOrderHarmonic_eq_deriv (m : ℕ) (B : ℕ → ℝ → ℂ) (Ξ : ℂ) (z : ℝ)
    (hB : ∀ j ∈ Finset.range (m + 1), DifferentiableAt ℝ (B j) z) :
    deriv (fun w ↦ harmonicSum m (fun j ↦ B j w) Ξ) z =
      harmonicSum m (fun j ↦ deriv (B j) z) Ξ := by
  have hfn : (fun w ↦ harmonicSum m (fun j ↦ B j w) Ξ) =
      ∑ j ∈ Finset.range (m + 1), fun w ↦ (B j w * Ξ ^ j).re := by
    funext w; rw [harmonicSum_apply, Finset.sum_apply]
  rw [hfn, harmonicSum_apply]
  refine (HasDerivAt.sum fun j hj ↦ ?_).deriv
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt z ((hB j hj).hasDerivAt.mul_const (Ξ ^ j))

/-- Each `(m, j)` modal potential in `phiOrderHarmonic` satisfies still-water recovery,
the seabed boundary condition at `z = -h`, and the 3D Laplace equation (`eq:hos_ceees`). -/
theorem phiOrderHarmonic_mode_properties (h α : ℝ) (k₀ : Vec2) (ω₀ β : ℝ)
    (b0Hat : ℕ → ℕ → Vec2 → ℂ) (m j : ℕ) {R z : ℝ}
    (hb_meas : AEStronglyMeasurable (b0Hat m j)) (hR : |h| < R) (hz : |z| < R)
    (hb_int : Integrable (fun k : Vec2 ↦
      ‖b0Hat m j k‖ * (1 + ‖k + (j : ℝ) • (α • k₀)‖ ^ 2) *
        Real.exp (‖k + (j : ℝ) • (α • k₀)‖ * R)))
    (x : Vec2) (t : ℝ) :
    modalPotential h j α k₀ (b0Hat m j) x 0 = physFourierInv (b0Hat m j) x ∧
    deriv (fun w ↦ modalPotential h j α k₀ (b0Hat m j) x w) (-h) = 0 ∧
    partialVec2 0 (partialVec2 0 (fun y ↦
        modalPotential h j α k₀ (b0Hat m j) y z * carrierPhase k₀ ω₀ α β y t ^ j)) x +
      partialVec2 1 (partialVec2 1 (fun y ↦
        modalPotential h j α k₀ (b0Hat m j) y z * carrierPhase k₀ ω₀ α β y t ^ j)) x +
      iteratedDeriv 2 (fun w ↦
        modalPotential h j α k₀ (b0Hat m j) x w * carrierPhase k₀ ω₀ α β x t ^ j) z = 0 := by
  have hb_int1 : Integrable (fun k : Vec2 ↦
      ‖b0Hat m j k‖ * (1 + ‖k + (j : ℝ) • (α • k₀)‖) *
        Real.exp (‖k + (j : ℝ) • (α • k₀)‖ * R)) := by
    have hnorm : Continuous (fun k : Vec2 ↦ ‖k + (j : ℝ) • (α • k₀)‖) :=
      continuous_norm.comp (continuous_id.add continuous_const)
    have hm : AEStronglyMeasurable (fun k : Vec2 ↦
        ‖b0Hat m j k‖ * (1 + ‖k + (j : ℝ) • (α • k₀)‖) *
          Real.exp (‖k + (j : ℝ) • (α • k₀)‖ * R)) :=
      (hb_meas.norm.mul (continuous_const.add hnorm).aestronglyMeasurable).mul
        (Real.continuous_exp.comp (hnorm.mul continuous_const)).aestronglyMeasurable
    refine (hb_int.const_mul 2).mono' hm (Filter.Eventually.of_forall fun k ↦ ?_)
    have h1u : 1 + ‖k + (j : ℝ) • (α • k₀)‖ ≤ 2 * (1 + ‖k + (j : ℝ) • (α • k₀)‖ ^ 2) := by
      nlinarith [sq_nonneg (‖k + (j : ℝ) • (α • k₀)‖ - 1)]
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖b0Hat m j k‖ * (1 + ‖k + (j : ℝ) • (α • k₀)‖) *
          Real.exp (‖k + (j : ℝ) • (α • k₀)‖ * R)
      _ ≤ ‖b0Hat m j k‖ * (2 * (1 + ‖k + (j : ℝ) • (α • k₀)‖ ^ 2)) *
            Real.exp (‖k + (j : ℝ) • (α • k₀)‖ * R) := by gcongr
      _ = _ := by ring
  exact ⟨modalPotential_zero h j α k₀ (b0Hat m j) x,
    modalPotential_seabed_deriv h j α k₀ hb_meas hR hb_int1 x,
    modalPotential_laplace h j α k₀ ω₀ β hb_meas hz hb_int x t⟩

/-! ### 2. Arbitrary-order binomial harmonic expansion of `ζ^n` (`eq:zetan_phin`) -/

/-- Middle-term weight correcting the `2q = n` self-conjugate term in the folded binomial
expansion of `ζ^n`: returns `1/2` when `2q = n` and `1` otherwise. -/
noncomputable def binomWeight (n q : ℕ) : ℂ := if 2 * q = n then (1 / 2 : ℂ) else 1

theorem binomWeight_def : binomWeight = fun n q ↦ if 2 * q = n then (1 / 2 : ℂ) else 1 := by
  funext n q; unfold binomWeight; rfl

@[simp] theorem binomWeight_apply (n q : ℕ) :
    binomWeight n q = if 2 * q = n then (1 / 2 : ℂ) else 1 := by rw [binomWeight_def]

/-- Single harmonic term `(binomWeight n q) (C(n, q) / 2^n) A^q (A^*)^{n-q} Ξ^{2q-n}` in the
repaired arbitrary-order expansion of `ζ^n`. -/
noncomputable def zetaPowTerm (A Ξ : ℂ) (n q : ℕ) : ℂ :=
  binomWeight n q * ((Nat.choose n q : ℂ) / (2 : ℂ) ^ n) * A ^ q * star A ^ (n - q) *
    Ξ ^ (2 * q - n)

theorem zetaPowTerm_def :
    zetaPowTerm = fun A Ξ n q ↦
      binomWeight n q * ((Nat.choose n q : ℂ) / (2 : ℂ) ^ n) * A ^ q * star A ^ (n - q) *
        Ξ ^ (2 * q - n) := by funext A Ξ n q; unfold zetaPowTerm; rfl

@[simp] theorem zetaPowTerm_apply (A Ξ : ℂ) (n q : ℕ) :
    zetaPowTerm A Ξ n q =
      binomWeight n q * ((Nat.choose n q : ℂ) / (2 : ℂ) ^ n) * A ^ q * star A ^ (n - q) *
        Ξ ^ (2 * q - n) := by rw [zetaPowTerm_def]

private lemma phase_pow_mul_star_pow_ge {Ξ : ℂ} (hΞ : Ξ * star Ξ = 1) {a b : ℕ} (hab : b ≤ a) :
    Ξ ^ a * star Ξ ^ b = Ξ ^ (a - b) := by
  conv_lhs => rw [← Nat.sub_add_cancel hab, pow_add, mul_assoc, ← mul_pow, hΞ, one_pow, mul_one]

private lemma phase_pow_mul_star_pow_le {Ξ : ℂ} (hΞ : Ξ * star Ξ = 1) {a b : ℕ} (hab : a ≤ b) :
    Ξ ^ a * star Ξ ^ b = star Ξ ^ (b - a) := by
  conv_lhs => rw [← Nat.add_sub_cancel' hab, pow_add, ← mul_assoc, ← mul_pow, hΞ, one_pow, one_mul]

private lemma zeta_pow_full_binomial (A Ξ : ℂ) (n : ℕ) :
    (((A * Ξ).re : ℂ) ^ n) =
      ∑ q ∈ Finset.range (n + 1),
        ((Nat.choose n q : ℂ) / (2 : ℂ) ^ n) *
          A ^ q * star A ^ (n - q) * (Ξ ^ q * star Ξ ^ (n - q)) := by
  rw [re_eq_half_add_star (A * Ξ), mul_pow, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [star_mul, mul_pow, mul_pow, one_div, inv_pow, div_eq_mul_inv]; ring

/-- Repaired arbitrary-order binomial harmonic expansion of `ζ^n = (Re(A Ξ))^n`
(`eq:zetan_phin`a with exact `1/2` weight on the `2q = n` middle term). -/
theorem zeta_pow_harmonic_expansion {A Ξ : ℂ} (hΞ : Ξ * star Ξ = 1) (n : ℕ) :
    (((A * Ξ).re : ℂ) ^ n) =
      ∑ q ∈ (Finset.range (n + 1)).filter (fun q ↦ n ≤ 2 * q),
        (zetaPowTerm A Ξ n q + star (zetaPowTerm A Ξ n q)) := by
  rw [zeta_pow_full_binomial A Ξ n]
  let S := Finset.range (n + 1)
  let Slt := S.filter (fun q ↦ 2 * q < n)
  let Seq := S.filter (fun q ↦ 2 * q = n)
  let Sgt := S.filter (fun q ↦ n < 2 * q)
  let Sge := S.filter (fun q ↦ n ≤ 2 * q)
  let f : ℕ → ℂ := fun q ↦
    ((Nat.choose n q : ℂ) / (2 : ℂ) ^ n) *
      A ^ q * star A ^ (n - q) * (Ξ ^ q * star Ξ ^ (n - q))
  change ∑ q ∈ S, f q = ∑ q ∈ Sge, (zetaPowTerm A Ξ n q + star (zetaPowTerm A Ξ n q))
  have hS_split : S = Slt ∪ Sge := by
    ext q; simp only [Slt, Sge, Finset.mem_union, Finset.mem_filter]; constructor
    · intro hq; by_cases h : 2 * q < n <;> [exact Or.inl ⟨hq, h⟩; exact Or.inr ⟨hq, by omega⟩]
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hS_disj : Disjoint Slt Sge := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    simp only [Slt, Sge, Finset.mem_filter] at h1 h2; omega
  have hSge_split : Sge = Seq ∪ Sgt := by
    ext q; simp only [Sge, Seq, Sgt, Finset.mem_union, Finset.mem_filter]; constructor
    · rintro ⟨hq, hle⟩
      rcases eq_or_lt_of_le hle with h | h
      · exact Or.inl ⟨hq, h.symm⟩
      · exact Or.inr ⟨hq, h⟩
    · rintro (⟨hq, h⟩ | ⟨hq, h⟩) <;> exact ⟨hq, by omega⟩
  have hSge_disj : Disjoint Seq Sgt := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    simp only [Seq, Sgt, Finset.mem_filter] at h1 h2; omega
  have hlt_eq : ∑ q ∈ Slt, f q = ∑ q ∈ Sgt, star (f q) := by
    refine Finset.sum_nbij' (fun q ↦ n - q) (fun q ↦ n - q) ?_ ?_ ?_ ?_ ?_
    · intro q hq; simp only [Slt, Sgt, S, Finset.mem_filter, Finset.mem_range] at hq ⊢; omega
    · intro q hq; simp only [Slt, Sgt, S, Finset.mem_filter, Finset.mem_range] at hq ⊢; omega
    · intro q hq; simp only [Slt, S, Finset.mem_filter, Finset.mem_range] at hq; omega
    · intro q hq; simp only [Sgt, S, Finset.mem_filter, Finset.mem_range] at hq; omega
    · intro q hq
      simp only [Slt, S, Finset.mem_filter, Finset.mem_range] at hq
      have hqn : q ≤ n := by omega
      simp only [f, Nat.choose_symm hqn, Nat.sub_sub_self hqn, star_mul, star_div₀, star_pow,
        RCLike.star_def, Complex.conj_natCast, Complex.conj_ofNat, Complex.conj_conj]
      ring
  have hgt_term : ∀ q ∈ Sgt, f q + star (f q) = zetaPowTerm A Ξ n q + star (zetaPowTerm A Ξ n q) :=
    fun q hq ↦ by
      simp only [Sgt, S, Finset.mem_filter, Finset.mem_range] at hq
      have hphase : Ξ ^ q * star Ξ ^ (n - q) = Ξ ^ (2 * q - n) := by
        rw [phase_pow_mul_star_pow_ge hΞ (by omega), show q - (n - q) = 2 * q - n by omega]
      have hne : 2 * q ≠ n := by omega
      have hfq : f q = zetaPowTerm A Ξ n q := by
        simp only [f, zetaPowTerm_apply, binomWeight_apply, ite_eq_right hne, one_mul, hphase]
      rw [hfq]
  have heq_term : ∀ q ∈ Seq, f q = zetaPowTerm A Ξ n q + star (zetaPowTerm A Ξ n q) := by
    intro q hq
    simp only [Seq, S, Finset.mem_filter, Finset.mem_range] at hq
    have hnq : n - q = q := by omega
    have hh : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, RCLike.star_def, Complex.conj_ofReal]
    have hrhs : zetaPowTerm A Ξ n q =
        (1 / 2 : ℂ) * ((Nat.choose n q : ℂ) / (2 : ℂ) ^ n) * (A ^ q * star A ^ q) := by
      rw [zetaPowTerm_apply, binomWeight_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hq.2 h),
        hnq, show 2 * q - n = 0 by omega, pow_zero, mul_one]; ring
    have hlhs : f q = ((Nat.choose n q : ℂ) / (2 : ℂ) ^ n) * (A ^ q * star A ^ q) := by
      simp only [f]; rw [hnq, show Ξ ^ q * star Ξ ^ q = 1 by rw [← mul_pow, hΞ, one_pow]]; ring
    rw [hlhs, hrhs]
    simp only [star_mul, star_div₀, star_pow, hh, RCLike.star_def, Complex.conj_natCast,
      Complex.conj_ofNat, Complex.conj_conj]; ring
  rw [hS_split, Finset.sum_union hS_disj, hlt_eq, hSge_split, Finset.sum_union hSge_disj,
    Finset.sum_union hSge_disj, Finset.sum_congr rfl heq_term, ← Finset.sum_congr rfl hgt_term]
  simp_rw [Finset.sum_add_distrib]
  abel

/-- Real-valued form of `zeta_pow_harmonic_expansion`. -/
theorem zeta_pow_harmonic_expansion_re {A Ξ : ℂ} (hΞ : Ξ * star Ξ = 1) (n : ℕ) :
    (A * Ξ).re ^ n =
      ∑ q ∈ (Finset.range (n + 1)).filter (fun q ↦ n ≤ 2 * q),
        (2 * zetaPowTerm A Ξ n q).re := by
  have h := congrArg Complex.re (zeta_pow_harmonic_expansion (A := A) hΞ n)
  rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.re_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Complex.add_re, RCLike.star_def, Complex.conj_re,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  ring

/-- Literal L2451 (`eq:zetan_phin`a LHS) prints `Ξ^j` instead of `Ξ`, disagreeing with `ζ^n`
when `j ≠ 1` (witnessed at `j = 0, n = 1, A = 1, Ξ = i`). -/
theorem discrepancy_L2451_carrier_power :
    let A : ℂ := 1
    let Ξ : ℂ := Complex.I
    let j : ℕ := 0
    let n : ℕ := 1
    Ξ * star Ξ = 1 ∧
      ((1 / 2 : ℂ) * (A * Ξ + star (A * Ξ))) ^ n ≠
        ((1 / 2 : ℂ) * (A * Ξ ^ j + star (A * Ξ ^ j))) ^ n := by
  refine ⟨by simp, ?_⟩
  simp only [pow_zero, pow_one, one_mul, RCLike.star_def, Complex.conj_I, map_one,
    add_neg_cancel, mul_zero]
  norm_num

/-- Literal L2453–2455 (`eq:zetan_phin`a RHS) omits the `1/2` weight on `2q = n`, strictly
exceeding `ζ^n` for every even `n = 2k ≥ 2` at `A = 1, Ξ = 1`. -/
theorem discrepancy_L2453_middle_double_count (k : ℕ) (hk : 1 ≤ k) :
    let n := 2 * k
    let A : ℂ := 1
    let Ξ : ℂ := 1
    let literalRhs : ℂ :=
      ∑ q ∈ (Finset.range (n + 1)).filter (fun q ↦ n ≤ 2 * q),
        (((Nat.choose n q : ℂ) / (2 : ℂ) ^ n) * A ^ q * star A ^ (n - q) * Ξ ^ (2 * q - n) +
          star (((Nat.choose n q : ℂ) / (2 : ℂ) ^ n) *
            A ^ q * star A ^ (n - q) * Ξ ^ (2 * q - n)))
    literalRhs = (((A * Ξ).re : ℂ) ^ n) + (Nat.choose (2 * k) k : ℂ) / (2 : ℂ) ^ (2 * k) ∧
      literalRhs ≠ (((A * Ξ).re : ℂ) ^ n) := by
  intro n A Ξ literalRhs
  have hΞ : Ξ * star Ξ = 1 := by simp [Ξ]
  have hmem : k ∈ (Finset.range (n + 1)).filter (fun q ↦ n ≤ 2 * q) := by
    simp only [Finset.mem_filter, Finset.mem_range, n]; omega
  have hdiff : literalRhs - (((A * Ξ).re : ℂ) ^ n) =
      (Nat.choose (2 * k) k : ℂ) / (2 : ℂ) ^ (2 * k) := by
    rw [zeta_pow_harmonic_expansion (A := A) hΞ n]
    dsimp only [literalRhs]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ q ∈ (Finset.range (n + 1)).filter (fun q ↦ n ≤ 2 * q),
        (((Nat.choose n q : ℂ) / (2 : ℂ) ^ n) * A ^ q * star A ^ (n - q) * Ξ ^ (2 * q - n) +
          star (((Nat.choose n q : ℂ) / (2 : ℂ) ^ n) *
            A ^ q * star A ^ (n - q) * Ξ ^ (2 * q - n))) -
          (zetaPowTerm A Ξ n q + star (zetaPowTerm A Ξ n q)) =
        if q = k then (Nat.choose (2 * k) k : ℂ) / (2 : ℂ) ^ (2 * k) else 0 := by
      intro q _
      by_cases hqk : q = k
      · subst hqk
        have hh : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
          rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, RCLike.star_def,
            Complex.conj_ofReal]
        simp only [zetaPowTerm_apply, binomWeight_apply, show 2 * q = n from rfl, ↓reduceIte,
          A, Ξ, one_pow, star_one, mul_one, star_mul, star_div₀, star_pow, hh, RCLike.star_def,
          Complex.conj_natCast, Complex.conj_ofNat]
        ring
      · have hne : 2 * q ≠ n := by dsimp [n]; omega
        simp only [hqk, ↓reduceIte, zetaPowTerm_apply, binomWeight_apply, hne, one_mul, sub_self]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
  have hpos : (Nat.choose (2 * k) k : ℂ) / (2 : ℂ) ^ (2 * k) ≠ 0 :=
    div_ne_zero (by exact_mod_cast (Nat.choose_pos (by omega : k ≤ 2 * k)).ne')
      (pow_ne_zero _ two_ne_zero)
  refine ⟨eq_add_of_sub_eq' (by simpa [sub_eq_add_neg] using hdiff), fun heq ↦ ?_⟩
  rw [heq, sub_self] at hdiff; exact hpos hdiff.symm

/-! ### 3. Arbitrary-order envelopes `Φ̄_0^{(mj)}` and `W̄^{(mj)}` (`eqs:BW_mj`, `eqapp:wcm`) -/

private def kernelTerm (U C : ℂ) (d r j : ℕ) : ℂ :=
  U * ((if (d : ℤ) - (r : ℤ) = (j : ℤ) then star C else 0) +
       (if 0 < j ∧ d + r = j then C else 0)) +
  (if 0 < j ∧ 0 < d ∧ (r : ℤ) - (d : ℤ) = (j : ℤ) then star U * C else 0)

/-- Exact harmonic-product envelope kernel collecting harmonic `j` from
`(1 / n!) ζ^n ∑_{r=0}^p Re(C p r Ξ^r)` (matching `eqs:BW_mj` and L2510–2530 with standard
`sgn(0) = 0`, `sgn(k) = 1` for `k > 0`). -/
noncomputable def harmonicMulKernel (A : ℂ) (C : ℕ → ℕ → ℂ) (n p j : ℕ) : ℂ :=
  ∑ q ∈ (Finset.range (n + 1)).filter (fun q ↦ n ≤ 2 * q),
    ∑ r ∈ Finset.range (p + 1),
      (((Nat.factorial q * Nat.factorial (n - q) : ℂ) * (2 : ℂ) ^ n)⁻¹) *
        (A ^ q * star A ^ (n - q) *
          ((if (2 * q - n : ℤ) - (r : ℤ) = (j : ℤ) then star (C p r) else 0) +
           (if 0 < j ∧ 2 * q - n + r = j then C p r else 0)) +
         (if 0 < j ∧ n < 2 * q ∧ (r : ℤ) - (2 * q - n : ℤ) = (j : ℤ) then
           star A ^ q * A ^ (n - q) * C p r else 0))

theorem harmonicMulKernel_def :
    harmonicMulKernel = fun (A : ℂ) (C : ℕ → ℕ → ℂ) (n p j : ℕ) ↦
      ∑ q ∈ (Finset.range (n + 1)).filter (fun q ↦ n ≤ 2 * q),
        ∑ r ∈ Finset.range (p + 1),
          (((Nat.factorial q * Nat.factorial (n - q) : ℂ) * (2 : ℂ) ^ n)⁻¹) *
            (A ^ q * star A ^ (n - q) *
              ((if (2 * q - n : ℤ) - (r : ℤ) = (j : ℤ) then star (C p r) else 0) +
               (if 0 < j ∧ 2 * q - n + r = j then C p r else 0)) +
             (if 0 < j ∧ n < 2 * q ∧ (r : ℤ) - (2 * q - n : ℤ) = (j : ℤ) then
               star A ^ q * A ^ (n - q) * C p r else 0)) := by
  funext A C n p j; unfold harmonicMulKernel; rfl

@[simp] theorem harmonicMulKernel_apply (A : ℂ) (C : ℕ → ℕ → ℂ) (n p j : ℕ) :
    harmonicMulKernel A C n p j =
      ∑ q ∈ (Finset.range (n + 1)).filter (fun q ↦ n ≤ 2 * q),
        ∑ r ∈ Finset.range (p + 1),
          (((Nat.factorial q * Nat.factorial (n - q) : ℂ) * (2 : ℂ) ^ n)⁻¹) *
            (A ^ q * star A ^ (n - q) *
              ((if (2 * q - n : ℤ) - (r : ℤ) = (j : ℤ) then star (C p r) else 0) +
               (if 0 < j ∧ 2 * q - n + r = j then C p r else 0)) +
             (if 0 < j ∧ n < 2 * q ∧ (r : ℤ) - (2 * q - n : ℤ) = (j : ℤ) then
               star A ^ q * A ^ (n - q) * C p r else 0)) := by
  rw [harmonicMulKernel_def]

private lemma re_mul_re_phase {U C Ξ : ℂ} (hΞ : Ξ * star Ξ = 1) (d r : ℕ) :
    2 * (U * Ξ ^ d).re * (C * Ξ ^ r).re =
      (U * C * Ξ ^ (d + r)).re +
        if r ≤ d then (U * star C * Ξ ^ (d - r)).re
        else (star U * C * Ξ ^ (r - d)).re := by
  have h1 : ((2 * (U * Ξ ^ d).re * (C * Ξ ^ r).re : ℝ) : ℂ) =
      (1 / 2 : ℂ) * ((U * Ξ ^ d + star (U * Ξ ^ d)) * (C * Ξ ^ r + star (C * Ξ ^ r))) := by
    push_cast; rw [re_eq_half_add_star (U * Ξ ^ d), re_eq_half_add_star (C * Ξ ^ r)]; ring
  have hre := congrArg Complex.re h1
  rw [Complex.ofReal_re] at hre; rw [hre]
  have hprod : (U * Ξ ^ d + star (U * Ξ ^ d)) * (C * Ξ ^ r + star (C * Ξ ^ r)) =
      (U * C * Ξ ^ (d + r) + star (U * C * Ξ ^ (d + r))) +
        (U * star C * (Ξ ^ d * star Ξ ^ r) + star (U * star C * (Ξ ^ d * star Ξ ^ r))) := by
    simp only [star_mul, star_pow, star_star, pow_add]; ring
  have hre_half : ∀ z : ℂ, ((1 / 2 : ℂ) * (z + star z)).re = z.re := fun z ↦ by
    rw [← re_eq_half_add_star z, Complex.ofReal_re]
  rw [hprod, mul_add, Complex.add_re, hre_half, hre_half]
  congr 1
  split_ifs with hrd
  · rw [phase_pow_mul_star_pow_ge hΞ hrd]
  · rw [phase_pow_mul_star_pow_le hΞ (by omega)]
    have hc : star (U * star C * star Ξ ^ (r - d)) = star U * C * Ξ ^ (r - d) := by
      simp only [star_mul, star_pow, star_star]; ring
    rw [← Complex.conj_re, ← RCLike.star_def, hc]

private lemma harmonicMulKernel_single_pair {Ξ : ℂ} (hΞ : Ξ * star Ξ = 1)
    (U C : ℂ) (m d r : ℕ) (hdr : d + r ≤ m) (hU0 : d = 0 → star U = U) :
    let w : ℂ := if d = 0 then (1 / 2 : ℂ) else 1
    2 * (w * U * Ξ ^ d).re * (C * Ξ ^ r).re =
      ∑ j ∈ Finset.range (m + 1), (kernelTerm U C d r j * Ξ ^ j).re := by
  intro w
  have hrew : ∀ j, kernelTerm U C d r j =
      (if (d : ℤ) - (r : ℤ) = (j : ℤ) then U * star C else 0) +
      (if 0 < j ∧ d + r = j then U * C else 0) +
      (if 0 < j ∧ 0 < d ∧ (r : ℤ) - (d : ℤ) = (j : ℤ) then star U * C else 0) := by
    intro j; unfold kernelTerm; split_ifs <;> ring
  simp_rw [hrew, add_mul, Complex.add_re, Finset.sum_add_distrib]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hUim : U.im = 0 := by
      have h := congrArg Complex.im (hU0 rfl)
      simp only [RCLike.star_def, Complex.conj_im] at h; linarith
    have hUreal : U = (U.re : ℂ) := Complex.ext rfl (by simp [hUim])
    have hw_lhs : 2 * (w * U * Ξ ^ 0).re * (C * Ξ ^ r).re = (U * C * Ξ ^ r).re := by
      simp only [w, ↓reduceIte, pow_zero, mul_one]
      rw [hUreal, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
        Complex.ofReal_re, mul_assoc (U.re : ℂ), Complex.re_ofReal_mul]; ring
    have h3 : ∑ j ∈ Finset.range (m + 1),
        ((if 0 < j ∧ 0 < 0 ∧ (r : ℤ) - ((0 : ℕ) : ℤ) = (j : ℤ) then
          star U * C else 0) * Ξ ^ j).re = 0 := Finset.sum_eq_zero fun j _ ↦ by simp
    rw [hw_lhs, h3, add_zero]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [sum_range_ite_pred_re (k := 0) (by omega) _ (fun j ↦ by omega),
        Finset.sum_eq_zero (fun j _ ↦ by
          have : ¬(0 < j ∧ 0 + 0 = j) := by omega
          simp [this]),
        add_zero, pow_zero, mul_one, mul_one, hUreal, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, RCLike.star_def, Complex.conj_re]
    · rw [Finset.sum_eq_zero (fun j _ ↦ by
          have hne : ((0 : ℕ) : ℤ) - (r : ℤ) ≠ (j : ℤ) := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; simp),
        zero_add, sum_range_ite_pred_re (k := r) (by omega) _ (fun j ↦ by omega)]
  · have hw1 : w = 1 := ite_eq_right_iff.mpr (fun h ↦ absurd h hd.ne')
    rw [hw1, one_mul, re_mul_re_phase hΞ d r,
      sum_range_ite_pred_re (k := d + r) hdr _ (fun j ↦ by omega) (U * C) Ξ]
    by_cases hrd : r ≤ d
    · rw [ite_eq_left hrd, sum_range_ite_pred_re (k := d - r) (by omega) _ (fun j ↦ by omega),
        Finset.sum_eq_zero (fun j _ ↦ by
          have hne : ¬(0 < j ∧ 0 < d ∧ (r : ℤ) - (d : ℤ) = (j : ℤ)) := by omega
          rw [ite_eq_right hne, zero_mul, Complex.zero_re]),
        add_zero, add_comm]
    · rw [ite_eq_right hrd, Finset.sum_eq_zero (fun j _ ↦ by
          have hne : (d : ℤ) - (r : ℤ) ≠ (j : ℤ) := by omega
          rw [ite_eq_right hne, zero_mul, Complex.zero_re]),
        zero_add, sum_range_ite_pred_re (k := r - d) (by omega) _ (fun j ↦ by omega),
        add_comm]

/-- Core arbitrary-order reconstruction lemma: multiplying `(1 / n!) ζ^n` by an order-`p`
harmonic sum reproduces `harmonicSum (n + p) (harmonicMulKernel A C n p) Ξ`. -/
theorem harmonicMulKernel_reconstruct {A Ξ : ℂ} (hΞ : Ξ * star Ξ = 1)
    (C : ℕ → ℕ → ℂ) (n p : ℕ) :
    (Nat.factorial n : ℝ)⁻¹ * (A * Ξ).re ^ n * harmonicSum p (C p) Ξ =
      harmonicSum (n + p) (harmonicMulKernel A C n p) Ξ := by
  rw [zeta_pow_harmonic_expansion_re hΞ n, harmonicSum_apply, harmonicSum_apply, Finset.mul_sum]
  rw [show (∑ x ∈ Finset.range (p + 1),
        (Nat.factorial n : ℝ)⁻¹ *
          (∑ q ∈ (Finset.range (n + 1)).filter (fun q ↦ n ≤ 2 * q), (2 * zetaPowTerm A Ξ n q).re) *
          (C p x * Ξ ^ x).re) =
      ∑ q ∈ (Finset.range (n + 1)).filter (fun q ↦ n ≤ 2 * q), ∑ r ∈ Finset.range (p + 1),
        (Nat.factorial n : ℝ)⁻¹ * (2 * zetaPowTerm A Ξ n q).re * (C p r * Ξ ^ r).re by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]]
  have hinner : ∀ q ∈ (Finset.range (n + 1)).filter (fun q ↦ n ≤ 2 * q),
      ∑ r ∈ Finset.range (p + 1),
        (Nat.factorial n : ℝ)⁻¹ * (2 * zetaPowTerm A Ξ n q).re * (C p r * Ξ ^ r).re =
      ∑ r ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (n + p + 1),
        ((((Nat.factorial q * Nat.factorial (n - q) : ℂ) * (2 : ℂ) ^ n)⁻¹) *
          (A ^ q * star A ^ (n - q) *
            ((if (2 * q - n : ℤ) - (r : ℤ) = (j : ℤ) then star (C p r) else 0) +
             (if 0 < j ∧ 2 * q - n + r = j then C p r else 0)) +
           (if 0 < j ∧ n < 2 * q ∧ (r : ℤ) - (2 * q - n : ℤ) = (j : ℤ) then
             star A ^ q * A ^ (n - q) * C p r else 0)) * Ξ ^ j).re := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrp : r ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    set cReal : ℝ := ((Nat.factorial q * Nat.factorial (n - q) : ℝ) * (2 : ℝ) ^ n)⁻¹
    have hc_eq : (Nat.factorial n : ℝ)⁻¹ * ((Nat.choose n q : ℝ) / (2 : ℝ) ^ n) = cReal := by
      have hfacR : (Nat.choose n q : ℝ) * (Nat.factorial q : ℝ) * (Nat.factorial (n - q) : ℝ) =
          (Nat.factorial n : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
      have hne_n : (Nat.factorial n : ℝ) ≠ 0 := by positivity
      have hne_q : (Nat.factorial q : ℝ) ≠ 0 := by positivity
      have hne_nq : (Nat.factorial (n - q) : ℝ) ≠ 0 := by positivity
      have hne_2 : (2 : ℝ) ^ n ≠ 0 := by positivity
      dsimp only [cReal]; field_simp; linarith
    have hc_cast : (cReal : ℂ) =
        (((Nat.factorial q * Nat.factorial (n - q) : ℂ) * (2 : ℂ) ^ n)⁻¹) := by
      dsimp only [cReal]; push_cast; rfl
    have hcoeff_pull : (Nat.factorial n : ℝ)⁻¹ * (2 * zetaPowTerm A Ξ n q).re =
        cReal * (2 * (binomWeight n q * (A ^ q * star A ^ (n - q)) * Ξ ^ (2 * q - n)).re) := by
      have hz : 2 * zetaPowTerm A Ξ n q =
          (((Nat.choose n q : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) *
            (2 * (binomWeight n q * (A ^ q * star A ^ (n - q)) * Ξ ^ (2 * q - n))) := by
        simp only [zetaPowTerm_apply]; push_cast; ring
      rw [hz, Complex.re_ofReal_mul, ← mul_assoc, hc_eq,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    rw [hcoeff_pull, mul_assoc]
    have hU0 : 2 * q - n = 0 → star (A ^ q * star A ^ (n - q)) = A ^ q * star A ^ (n - q) := by
      intro hd0; rw [show n - q = q by omega, star_mul, star_pow, star_pow, star_star, mul_comm]
    have hpair := harmonicMulKernel_single_pair hΞ (A ^ q * star A ^ (n - q)) (C p r) (n + p)
      (2 * q - n) r (by omega) hU0
    have hw_eq : (if 2 * q - n = 0 then (1 / 2 : ℂ) else 1) = binomWeight n q := by
      rw [binomWeight_apply]
      by_cases h2q : 2 * q = n <;> [simp [h2q]; simp [h2q, show 2 * q - n ≠ 0 by omega]]
    rw [hw_eq] at hpair
    rw [hpair, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.re_ofReal_mul, hc_cast]
    have hstarU : star (A ^ q * star A ^ (n - q)) = star A ^ q * A ^ (n - q) := by
      simp only [star_mul, star_pow, star_star, mul_comm]
    have hcast_d : ((2 * q - n : ℕ) : ℤ) = (2 * q - n : ℤ) := by omega
    have hpos_d : (0 < 2 * q - n) ↔ (n < 2 * q) := by omega
    congr 1; simp only [kernelTerm, hstarU, hcast_d, hpos_d]; ring
  rw [Finset.sum_congr rfl hinner]
  simp_rw [harmonicMulKernel_apply, Finset.sum_mul, Complex.re_sum]
  conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Arbitrary-order velocity potential surface envelope `Φ̄_0^{(mj)}` (`eqs:BW_mj`, L2468–2487). -/
noncomputable def phiBarArb (A : ℂ) (dB : ℕ → ℕ → ℕ → ℂ) (m j : ℕ) : ℂ :=
  -∑ n ∈ Finset.Icc 1 (m - 1), harmonicMulKernel A (dB n) n (m - n) j

theorem phiBarArb_def :
    phiBarArb = fun A dB m j ↦
      -∑ n ∈ Finset.Icc 1 (m - 1), harmonicMulKernel A (dB n) n (m - n) j := by
  funext A dB m j; unfold phiBarArb; rfl

@[simp] theorem phiBarArb_apply (A : ℂ) (dB : ℕ → ℕ → ℕ → ℂ) (m j : ℕ) :
    phiBarArb A dB m j =
      -∑ n ∈ Finset.Icc 1 (m - 1), harmonicMulKernel A (dB n) n (m - n) j := by
  rw [phiBarArb_def]

/-- Arbitrary-order vertical velocity surface envelope `W̄^{(mj)}` (`eqapp:wcm`, L2510–2530). -/
noncomputable def wBarArb (A : ℂ) (dB : ℕ → ℕ → ℕ → ℂ) (m j : ℕ) : ℂ :=
  ∑ n ∈ Finset.range m, harmonicMulKernel A (dB (n + 1)) n (m - n) j

theorem wBarArb_def :
    wBarArb = fun A dB m j ↦
      ∑ n ∈ Finset.range m, harmonicMulKernel A (dB (n + 1)) n (m - n) j := by
  funext A dB m j; unfold wBarArb; rfl

@[simp] theorem wBarArb_apply (A : ℂ) (dB : ℕ → ℕ → ℕ → ℂ) (m j : ℕ) :
    wBarArb A dB m j =
      ∑ n ∈ Finset.range m, harmonicMulKernel A (dB (n + 1)) n (m - n) j := by
  rw [wBarArb_def]

/-- Exact arbitrary-order reconstruction of `Φ_0^{(m)}` from `phiBarArb` (`eqapp:phim0`,
`eqs:BW_mj`). -/
theorem phiBarArb_reconstruct {A Ξ : ℂ} (hΞ : Ξ * star Ξ = 1)
    (dB : ℕ → ℕ → ℕ → ℂ) (m : ℕ) :
    -∑ n ∈ Finset.Icc 1 (m - 1),
        (Nat.factorial n : ℝ)⁻¹ * (A * Ξ).re ^ n * harmonicSum (m - n) (dB n (m - n)) Ξ =
      harmonicSum m (phiBarArb A dB m) Ξ := by
  have hterm : ∀ n ∈ Finset.Icc 1 (m - 1),
      (Nat.factorial n : ℝ)⁻¹ * (A * Ξ).re ^ n * harmonicSum (m - n) (dB n (m - n)) Ξ =
        harmonicSum m (harmonicMulKernel A (dB n) n (m - n)) Ξ := fun n hn ↦ by
    have hnm : n + (m - n) = m := by simp only [Finset.mem_Icc] at hn; omega
    simpa only [hnm] using harmonicMulKernel_reconstruct hΞ (dB n) n (m - n)
  rw [Finset.sum_congr rfl hterm]
  simp only [harmonicSum_apply, phiBarArb_apply, neg_mul, Complex.neg_re, Finset.sum_neg_distrib,
    Finset.sum_mul, Complex.re_sum]
  rw [Finset.sum_comm]

/-- Exact arbitrary-order reconstruction of `W^{(m)}` from `wBarArb` (`eqapp:wcm`, L2510–2530). -/
theorem wBarArb_reconstruct {A Ξ : ℂ} (hΞ : Ξ * star Ξ = 1)
    (dB : ℕ → ℕ → ℕ → ℂ) (m : ℕ) :
    ∑ n ∈ Finset.range m,
        (Nat.factorial n : ℝ)⁻¹ * (A * Ξ).re ^ n * harmonicSum (m - n) (dB (n + 1) (m - n)) Ξ =
      harmonicSum m (wBarArb A dB m) Ξ := by
  have hterm : ∀ n ∈ Finset.range m,
      (Nat.factorial n : ℝ)⁻¹ * (A * Ξ).re ^ n * harmonicSum (m - n) (dB (n + 1) (m - n)) Ξ =
        harmonicSum m (harmonicMulKernel A (dB (n + 1)) n (m - n)) Ξ := fun n hn ↦ by
    have hnm : n + (m - n) = m := by simp only [Finset.mem_range] at hn; omega
    simpa only [hnm] using harmonicMulKernel_reconstruct hΞ (dB (n + 1)) n (m - n)
  rw [Finset.sum_congr rfl hterm]
  simp only [harmonicSum_apply, wBarArb_apply, Finset.sum_mul, Complex.re_sum]
  rw [Finset.sum_comm]

/-- Connection to `PotentialFlow.hosPhi0Rec` and `PotentialFlow.hosWDef`. -/
theorem hos_reconstruct_via_envelopes {A Ξ : ℂ} (hΞ : Ξ * star Ξ = 1)
    (Φ_series : ℕ → ℝ → ℝ) (dB : ℕ → ℕ → ℕ → ℂ) (ψ : ℝ)
    (hdB : ∀ k p, iteratedDeriv k (Φ_series p) 0 = harmonicSum p (dB k p) Ξ) :
    (∀ m, 2 ≤ m → hosPhi0Rec Φ_series ψ (A * Ξ).re m = harmonicSum m (phiBarArb A dB m) Ξ) ∧
    (∀ m, hosWDef Φ_series (A * Ξ).re m = harmonicSum m (wBarArb A dB m) Ξ) := by
  refine ⟨fun m hm ↦ ?_, fun m ↦ ?_⟩
  · rw [hosPhi0Rec_of_two_le _ _ _ hm]; simp_rw [hdB]; exact phiBarArb_reconstruct hΞ dB m
  · rw [hosWDef_apply]; simp_rw [hdB]; exact wBarArb_reconstruct hΞ dB m

/-- Parity vanishing of `harmonicMulKernel`: if `C p r = 0` for all odd `p + r`, then
`harmonicMulKernel A C n p j = 0` whenever `n + p + j` is odd. -/
theorem harmonicMulKernel_eq_zero_of_odd (A : ℂ) (C : ℕ → ℕ → ℂ) (n p j : ℕ)
    (hC : ∀ r ≤ p, Odd (p + r) → C p r = 0) (hodd : Odd (n + p + j)) :
    harmonicMulKernel A C n p j = 0 := by
  rw [harmonicMulKernel_apply]
  refine Finset.sum_eq_zero fun q hq ↦ Finset.sum_eq_zero fun r hr ↦ ?_
  have hq2 : n ≤ 2 * q := (Finset.mem_filter.mp hq).2
  have hrp : r ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rcases hodd with ⟨k, hk⟩
  have h1 : (if (2 * q - n : ℤ) - (r : ℤ) = (j : ℤ) then star (C p r) else 0) = 0 := by
    split_ifs with h
    · rw [hC r hrp ⟨(p + r) / 2, by omega⟩, star_zero]
    · rfl
  have h2 : (if 0 < j ∧ 2 * q - n + r = j then C p r else 0) = 0 := by
    split_ifs with h
    · exact hC r hrp ⟨(p + r) / 2, by omega⟩
    · rfl
  have h3 : (if 0 < j ∧ n < 2 * q ∧ (r : ℤ) - (2 * q - n : ℤ) = (j : ℤ) then
      star A ^ q * A ^ (n - q) * C p r else 0) = 0 := by
    split_ifs with h
    · rw [hC r hrp ⟨(p + r) / 2, by omega⟩, mul_zero]
    · rfl
  rw [h1, h2, h3]; ring

/-- Odd-parity vanishing of `phiBarArb` (L2491). -/
theorem phiBarArb_eq_zero_of_odd (A : ℂ) (dB : ℕ → ℕ → ℕ → ℂ) (m j : ℕ)
    (hodd : Odd (m + j))
    (hB : ∀ n ∈ Finset.Icc 1 (m - 1), ∀ r ≤ m - n, Odd (m - n + r) → dB n (m - n) r = 0) :
    phiBarArb A dB m j = 0 := by
  rw [phiBarArb_apply, Finset.sum_eq_zero, neg_zero]
  intro n hn
  have hnm : n + (m - n) = m := by simp only [Finset.mem_Icc] at hn; omega
  exact harmonicMulKernel_eq_zero_of_odd A (dB n) n (m - n) j (hB n hn) (by rwa [hnm])

/-- Odd-parity vanishing of `wBarArb` (L2491 / L2510–2530). -/
theorem wBarArb_eq_zero_of_odd (A : ℂ) (dB : ℕ → ℕ → ℕ → ℂ) (m j : ℕ)
    (hodd : Odd (m + j))
    (hB : ∀ n ∈ Finset.range m, ∀ r ≤ m - n, Odd (m - n + r) → dB (n + 1) (m - n) r = 0) :
    wBarArb A dB m j = 0 := by
  rw [wBarArb_apply]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hnm : n + (m - n) = m := by simp only [Finset.mem_range] at hn; omega
  exact harmonicMulKernel_eq_zero_of_odd A (dB (n + 1)) n (m - n) j (hB n hn) (by rwa [hnm])

/-- Strong-induction parity vanishing theorem (L2491): starting from `B^{(10)} = 0` and linear
determination of `B^{(mj)}` from `Φ̄_0^{(mj)}` for `m ≥ 2`, all odd-parity components (`m + j` odd)
vanish identically. -/
theorem parity_vanishing_induction (A : ℂ) (dB : ℕ → ℕ → ℕ → ℂ)
    (h10 : ∀ k, dB k 1 0 = 0)
    (hstep : ∀ m, 2 ≤ m → ∀ j ≤ m, phiBarArb A dB m j = 0 → ∀ k, dB k m j = 0) :
    (∀ m, 1 ≤ m → ∀ j ≤ m, Odd (m + j) → ∀ k, dB k m j = 0) ∧
    (∀ m, 1 ≤ m → ∀ j ≤ m, Odd (m + j) → phiBarArb A dB m j = 0) ∧
    (∀ m, 1 ≤ m → ∀ j ≤ m, Odd (m + j) → wBarArb A dB m j = 0) := by
  have hdB_van : ∀ m, 1 ≤ m → ∀ j ≤ m, Odd (m + j) → ∀ k, dB k m j = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm1 j hjm hodd k
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · have hj0 : j = 0 := by rcases hodd with ⟨t, ht⟩; omega
        subst hj0; exact h10 k
      · have hphi0 : phiBarArb A dB m j = 0 :=
          phiBarArb_eq_zero_of_odd A dB m j hodd fun n hn r hr hrodd ↦ by
            simp only [Finset.mem_Icc] at hn
            exact ih (m - n) (by omega) (by omega) r hr hrodd n
        exact hstep m (by omega) j hjm hphi0 k
  refine ⟨hdB_van, fun m hm1 j _ hodd ↦ ?_, fun m hm1 j _ hodd ↦ ?_⟩
  · exact phiBarArb_eq_zero_of_odd A dB m j hodd fun n hn r hr hrodd ↦ by
      simp only [Finset.mem_Icc] at hn; exact hdB_van (m - n) (by omega) r hr hrodd n
  · exact wBarArb_eq_zero_of_odd A dB m j hodd fun n hn r hr hrodd ↦ by
      simp only [Finset.mem_range] at hn; exact hdB_van (m - n) (by omega) r hr hrodd (n + 1)

/-- Concrete odd-parity vanishing cases (`mj = 21, 30, 32, 41, 43`, L2491). -/
theorem parity_vanishing_low_orders (A : ℂ) (dB : ℕ → ℕ → ℕ → ℂ)
    (h10 : ∀ k, dB k 1 0 = 0)
    (hstep : ∀ m, 2 ≤ m → ∀ j ≤ m, phiBarArb A dB m j = 0 → ∀ k, dB k m j = 0) :
    phiBarArb A dB 2 1 = 0 ∧ phiBarArb A dB 3 0 = 0 ∧ phiBarArb A dB 3 2 = 0 ∧
    phiBarArb A dB 4 1 = 0 ∧ phiBarArb A dB 4 3 = 0 := by
  have h := (parity_vanishing_induction A dB h10 hstep).2.1
  exact ⟨h 2 (by omega) 1 (by omega) ⟨1, by omega⟩, h 3 (by omega) 0 (by omega) ⟨1, by omega⟩,
    h 3 (by omega) 2 (by omega) ⟨2, by omega⟩, h 4 (by omega) 1 (by omega) ⟨2, by omega⟩,
    h 4 (by omega) 3 (by omega) ⟨3, by omega⟩⟩

/-! ### 4. Arbitrary-order nonlinear forcing envelopes (`sub:appforce`, L2535–2660) -/

/-- Harmonic separation of `∇ψ · ∇ζ` from shifted envelope gradients `gB` and `gA`. -/
theorem gradDot_harmonic (gB gA : Fin 2 → ℂ) {Ξ : ℂ} (hΞ : Ξ * star Ξ = 1) :
    (∑ l : Fin 2, (gB l * Ξ).re * (gA l * Ξ).re) =
      ((1 / 2 : ℂ) * cdot2 gB gA * Ξ ^ 2).re +
        ((1 / 2 : ℂ) * cdot2 (star gB) gA).re := by
  have hcomp : ∀ u v : ℂ, (u * Ξ).re * (v * Ξ).re =
      ((1 / 2 : ℂ) * (u * v) * Ξ ^ 2).re + ((1 / 2 : ℂ) * (star u * v)).re := fun u v ↦ by
    have h := re_mul_re_phase (U := u) (C := v) hΞ 1 1
    simp only [pow_one, le_refl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one] at h
    have hconj : (u * star v).re = (star u * v).re := by
      rw [← Complex.conj_re, ← RCLike.star_def, star_mul, star_star, mul_comm]
    rw [hconj] at h
    have h2 : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = (1 / 2 : ℝ) * z.re := fun z ↦ by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    rw [mul_assoc (1 / 2 : ℂ), h2, h2]; linarith
  rw [Fin.sum_univ_two, hcomp, hcomp, cdot2_apply, cdot2_apply]
  simp only [Pi.star_apply, mul_add, add_mul, Complex.add_re]; ring

/-- Harmonic separation of `(∇ζ)² = ‖∇ζ‖²` from the shifted envelope gradient `gA`. -/
theorem gradSq_harmonic (gA : Fin 2 → ℂ) {Ξ : ℂ} (hΞ : Ξ * star Ξ = 1) :
    (∑ l : Fin 2, (gA l * Ξ).re ^ 2) =
      ((1 / 2 : ℂ) * cdot2 gA gA * Ξ ^ 2).re + (1 / 2 : ℝ) * cnormSq2 gA := by
  have h := gradDot_harmonic gA gA hΞ
  rw [show (∑ l : Fin 2, (gA l * Ξ).re ^ 2) = ∑ l : Fin 2, (gA l * Ξ).re * (gA l * Ξ).re from
    Finset.sum_congr rfl fun _ _ ↦ sq _, h]
  congr 1
  rw [cdot2_apply, cnormSq2_apply, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    Complex.re_ofReal_mul]
  simp only [Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.add_re,
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Pointwise gradient connection: for `χ(y) = Re(A(y) Ξ(y, t))`, the `l`-th partial derivative
equals `Re((shiftedGrad k₀ α A x l) * Ξ(x, t))`. -/
theorem grad_real_eq_shiftedGrad_re (k₀ : Vec2) (ω₀ α β t : ℝ) (l : Fin 2)
    {A : Vec2 → ℂ} {x : Vec2} (hA : DifferentiableAt ℝ A x) :
    fderiv ℝ (fun y ↦ (A y * carrierPhase k₀ ω₀ α β y t).re) x
        (EuclideanSpace.single l (1 : ℝ)) =
      (shiftedGrad k₀ α A x l * carrierPhase k₀ ω₀ α β x t).re := by
  have hphase : HasFDerivAt (fun y ↦ carrierPhase k₀ ω₀ α β y t)
      ((innerSL ℝ k₀).smulRight (Complex.I * (α : ℂ) * carrierPhase k₀ ω₀ α β x t)) x := by
    have hinner : HasFDerivAt (fun y : Vec2 ↦ α * ⟪k₀, y⟫_ℝ - β * ω₀ * t)
        (α • innerSL ℝ k₀) x := by
      simpa using ((innerSL ℝ k₀).hasFDerivAt.const_mul α).sub_const (β * ω₀ * t)
    have harg : HasFDerivAt
        (fun y : Vec2 ↦ Complex.I * ((α * ⟪k₀, y⟫_ℝ - β * ω₀ * t : ℝ) : ℂ))
        ((Complex.I • Complex.ofRealCLM).comp (α • innerSL ℝ k₀)) x := by
      refine ((Complex.ofRealCLM.hasFDerivAt.comp x hinner).const_smul Complex.I).congr_fderiv ?_
      ext v; simp [smul_eq_mul]; ring
    have hexp : HasFDerivAt
        (fun y : Vec2 ↦ Complex.exp (Complex.I * ((α * ⟪k₀, y⟫_ℝ - β * ω₀ * t : ℝ) : ℂ)))
        ((innerSL ℝ k₀).smulRight (Complex.I * (α : ℂ) * carrierPhase k₀ ω₀ α β x t)) x := by
      refine (((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp x harg).congr_fderiv
        ?_
      ext v; simp [carrierPhase_apply, smul_eq_mul, Complex.real_smul]; ring
    have hfn : (fun y ↦ Complex.exp (Complex.I * ((α * ⟪k₀, y⟫_ℝ - β * ω₀ * t : ℝ) : ℂ))) =
        fun y ↦ carrierPhase k₀ ω₀ α β y t := funext fun y ↦ (carrierPhase_apply ..).symm
    rwa [← hfn]
  have hre := Complex.reCLM.hasFDerivAt.comp x (hA.hasFDerivAt.mul hphase)
  have hfn : (fun y ↦ (A y * carrierPhase k₀ ω₀ α β y t).re) =
      Complex.reCLM ∘ (A * fun y ↦ carrierPhase k₀ ω₀ α β y t) := rfl
  rw [hfn, hre.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply ℝ,
    EuclideanSpace.inner_single_right, RCLike.conj_to_real, shiftedGrad_apply,
    shiftedPartial_apply, partialVec2_apply, smul_eq_mul, Complex.real_smul]
  congr 1; push_cast; ring

/-- Exact harmonic-`j` envelope of `(∇ζ)² · ∑_{k=0}^r Re(U_k Ξ^k)`. -/
noncomputable def gradSqMulEnv (gA : Fin 2 → ℂ) (r : ℕ) (U : ℕ → ℂ) (j : ℕ) : ℂ :=
  (if j ≤ r then (1 / 2 : ℂ) * (cnormSq2 gA : ℂ) * U j else 0) +
  (if 2 ≤ j ∧ j - 2 ≤ r then (1 / 4 : ℂ) * cdot2 gA gA * U (j - 2) else 0) +
  (if j = 2 then (1 / 4 : ℂ) * cdot2 gA gA * star (U 0) else 0) +
  (if j = 1 ∧ 1 ≤ r then (1 / 4 : ℂ) * cdot2 gA gA * star (U 1) else 0) +
  (if j = 0 ∧ 2 ≤ r then (1 / 4 : ℂ) * cdot2 gA gA * star (U 2) else 0) +
  (if 1 ≤ j ∧ j + 2 ≤ r then (1 / 4 : ℂ) * star (cdot2 gA gA) * U (j + 2) else 0)

theorem gradSqMulEnv_def :
    gradSqMulEnv = fun (gA : Fin 2 → ℂ) (r : ℕ) (U : ℕ → ℂ) (j : ℕ) ↦
      (if j ≤ r then (1 / 2 : ℂ) * (cnormSq2 gA : ℂ) * U j else 0) +
      (if 2 ≤ j ∧ j - 2 ≤ r then (1 / 4 : ℂ) * cdot2 gA gA * U (j - 2) else 0) +
      (if j = 2 then (1 / 4 : ℂ) * cdot2 gA gA * star (U 0) else 0) +
      (if j = 1 ∧ 1 ≤ r then (1 / 4 : ℂ) * cdot2 gA gA * star (U 1) else 0) +
      (if j = 0 ∧ 2 ≤ r then (1 / 4 : ℂ) * cdot2 gA gA * star (U 2) else 0) +
      (if 1 ≤ j ∧ j + 2 ≤ r then (1 / 4 : ℂ) * star (cdot2 gA gA) * U (j + 2) else 0) := by
  funext gA r U j; unfold gradSqMulEnv; rfl

@[simp] theorem gradSqMulEnv_apply (gA : Fin 2 → ℂ) (r : ℕ) (U : ℕ → ℂ) (j : ℕ) :
    gradSqMulEnv gA r U j =
      (if j ≤ r then (1 / 2 : ℂ) * (cnormSq2 gA : ℂ) * U j else 0) +
      (if 2 ≤ j ∧ j - 2 ≤ r then (1 / 4 : ℂ) * cdot2 gA gA * U (j - 2) else 0) +
      (if j = 2 then (1 / 4 : ℂ) * cdot2 gA gA * star (U 0) else 0) +
      (if j = 1 ∧ 1 ≤ r then (1 / 4 : ℂ) * cdot2 gA gA * star (U 1) else 0) +
      (if j = 0 ∧ 2 ≤ r then (1 / 4 : ℂ) * cdot2 gA gA * star (U 2) else 0) +
      (if 1 ≤ j ∧ j + 2 ≤ r then (1 / 4 : ℂ) * star (cdot2 gA gA) * U (j + 2) else 0) := by
  rw [gradSqMulEnv_def]

/-- Exact harmonic reconstruction of `(∇ζ)² · harmonicSum r U Ξ`. -/
theorem gradSqMulEnv_reconstruct (gA : Fin 2 → ℂ) {Ξ : ℂ} (hΞ : Ξ * star Ξ = 1)
    (r : ℕ) (U : ℕ → ℂ) :
    (∑ l : Fin 2, (gA l * Ξ).re ^ 2) * harmonicSum r U Ξ =
      harmonicSum (r + 2) (gradSqMulEnv gA r U) Ξ := by
  rw [gradSq_harmonic gA hΞ, harmonicSum_apply, harmonicSum_apply, add_mul, Finset.mul_sum,
    Finset.mul_sum]
  set G : ℂ := cdot2 gA gA
  set N : ℝ := cnormSq2 gA
  have hN : (∑ k ∈ Finset.range (r + 1), (1 / 2 : ℝ) * N * (U k * Ξ ^ k).re) =
      ∑ j ∈ Finset.range (r + 3),
        ((if j ≤ r then (1 / 2 : ℂ) * (N : ℂ) * U j else 0) * Ξ ^ j).re := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ r + 3))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), ↓reduceIte]
      rw [show (1 / 2 : ℂ) * (N : ℂ) * U j * Ξ ^ j =
        (((1 / 2 : ℝ) * N : ℝ) : ℂ) * (U j * Ξ ^ j) by push_cast; ring,
        Complex.re_ofReal_mul]
    · intro j hj hnj
      have : ¬(j ≤ r) := by simp only [Finset.mem_range] at hj hnj; omega
      simp [this]
  have hG_step : ∀ k : ℕ,
      ((1 / 2 : ℂ) * G * Ξ ^ 2).re * (U k * Ξ ^ k).re =
        ((1 / 4 : ℂ) * G * U k * Ξ ^ (k + 2)).re +
          if k ≤ 2 then ((1 / 4 : ℂ) * G * star (U k) * Ξ ^ (2 - k)).re
          else ((1 / 4 : ℂ) * star G * U k * Ξ ^ (k - 2)).re := fun k ↦ by
    have h := re_mul_re_phase (U := G) (C := U k) hΞ 2 k
    have h2 : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = (1 / 2 : ℝ) * z.re := fun z ↦ by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    have h4 : ∀ z : ℂ, ((1 / 4 : ℂ) * z).re = (1 / 4 : ℝ) * z.re := fun z ↦ by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    rw [mul_assoc (1 / 2 : ℂ), h2,
      show (1 / 2 : ℝ) * (G * Ξ ^ 2).re * (U k * Ξ ^ k).re =
        (1 / 4 : ℝ) * (2 * (G * Ξ ^ 2).re * (U k * Ξ ^ k).re) by ring, h, mul_add]
    congr 1
    · rw [mul_assoc (1 / 4 : ℂ), mul_assoc (1 / 4 : ℂ), h4, add_comm 2 k]
    · split_ifs <;> rw [mul_assoc (1 / 4 : ℂ), mul_assoc (1 / 4 : ℂ), h4]
  simp_rw [hG_step, Finset.sum_add_distrib]
  have hUp : (∑ k ∈ Finset.range (r + 1), ((1 / 4 : ℂ) * G * U k * Ξ ^ (k + 2)).re) =
      ∑ j ∈ Finset.range (r + 3),
        ((if 2 ≤ j ∧ j - 2 ≤ r then (1 / 4 : ℂ) * G * U (j - 2) else 0) * Ξ ^ j).re := by
    have hrew : ∀ j ∈ Finset.range (r + 3),
        ((if 2 ≤ j ∧ j - 2 ≤ r then (1 / 4 : ℂ) * G * U (j - 2) else 0) * Ξ ^ j).re =
        if 2 ≤ j ∧ j - 2 ≤ r then ((1 / 4 : ℂ) * G * U (j - 2) * Ξ ^ j).re else 0 := fun j _ ↦ by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
    refine Finset.sum_nbij' (· + 2) (· - 2) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
    · intro k _; omega
    · intro j hj; simp only [Finset.mem_filter] at hj; omega
    · intro k _; simp
  have hLow : (∑ k ∈ Finset.range (r + 1),
        if k ≤ 2 then ((1 / 4 : ℂ) * G * star (U k) * Ξ ^ (2 - k)).re
        else ((1 / 4 : ℂ) * star G * U k * Ξ ^ (k - 2)).re) =
      (∑ j ∈ Finset.range (r + 3),
          ((if j = 2 then (1 / 4 : ℂ) * G * star (U 0) else 0) * Ξ ^ j).re) +
      (∑ j ∈ Finset.range (r + 3),
          ((if j = 1 ∧ 1 ≤ r then (1 / 4 : ℂ) * G * star (U 1) else 0) * Ξ ^ j).re) +
      (∑ j ∈ Finset.range (r + 3),
          ((if j = 0 ∧ 2 ≤ r then (1 / 4 : ℂ) * G * star (U 2) else 0) * Ξ ^ j).re) +
      (∑ j ∈ Finset.range (r + 3),
          ((if 1 ≤ j ∧ j + 2 ≤ r then (1 / 4 : ℂ) * star G * U (j + 2) else 0) * Ξ ^ j).re) := by
    have hsplit : Finset.range (r + 1) =
        ((Finset.range (r + 1)).filter (· ≤ 2)) ∪ ((Finset.range (r + 1)).filter (2 < ·)) := by
      ext k; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · intro hk; by_cases h : k ≤ 2 <;> [exact Or.inl ⟨hk, h⟩; exact Or.inr ⟨hk, by omega⟩]
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    have hdisj : Disjoint ((Finset.range (r + 1)).filter (· ≤ 2))
        ((Finset.range (r + 1)).filter (2 < ·)) := Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_filter] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hgt2 : (∑ k ∈ (Finset.range (r + 1)).filter (2 < ·),
        if k ≤ 2 then ((1 / 4 : ℂ) * G * star (U k) * Ξ ^ (2 - k)).re
        else ((1 / 4 : ℂ) * star G * U k * Ξ ^ (k - 2)).re) =
        ∑ j ∈ Finset.range (r + 3),
          ((if 1 ≤ j ∧ j + 2 ≤ r then (1 / 4 : ℂ) * star G * U (j + 2) else 0) * Ξ ^ j).re := by
      have hrew : ∀ j ∈ Finset.range (r + 3),
          ((if 1 ≤ j ∧ j + 2 ≤ r then (1 / 4 : ℂ) * star G * U (j + 2) else 0) * Ξ ^ j).re =
          if 1 ≤ j ∧ j + 2 ≤ r then ((1 / 4 : ℂ) * star G * U (j + 2) * Ξ ^ j).re else 0 :=
        fun j _ ↦ by split_ifs <;> simp
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
      refine Finset.sum_nbij' (· - 2) (· + 2) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
      · intro k hk; simp only [Finset.mem_filter] at hk; omega
      · intro j _; omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        simp [show ¬(k ≤ 2) by omega, show k - 2 + 2 = k by omega]
    have hle2 : (∑ k ∈ (Finset.range (r + 1)).filter (· ≤ 2),
        if k ≤ 2 then ((1 / 4 : ℂ) * G * star (U k) * Ξ ^ (2 - k)).re
        else ((1 / 4 : ℂ) * star G * U k * Ξ ^ (k - 2)).re) =
        ((1 / 4 : ℂ) * G * star (U 0) * Ξ ^ 2).re +
        (if 1 ≤ r then ((1 / 4 : ℂ) * G * star (U 1) * Ξ ^ 1).re else 0) +
        (if 2 ≤ r then ((1 / 4 : ℂ) * G * star (U 2) * Ξ ^ 0).re else 0) := by
      have hset : (Finset.range (r + 1)).filter (· ≤ 2) = (Finset.range 3).filter (· ≤ r) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hset]
      have hite : ∀ k ∈ (Finset.range 3).filter (· ≤ r),
          (if k ≤ 2 then ((1 / 4 : ℂ) * G * star (U k) * Ξ ^ (2 - k)).re
            else ((1 / 4 : ℂ) * star G * U k * Ξ ^ (k - 2)).re) =
          ((1 / 4 : ℂ) * G * star (U k) * Ξ ^ (2 - k)).re := fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
      rw [Finset.sum_congr rfl hite, Finset.sum_filter, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]; simp
    have hpt : ∀ (a : ℕ) (ha : a < r + 3) (P : Prop) [Decidable P] (z : ℂ),
        (∑ j ∈ Finset.range (r + 3), ((if j = a ∧ P then z else 0) * Ξ ^ j).re) =
          if P then (z * Ξ ^ a).re else 0 := fun a ha P _ z ↦ by
      by_cases hP : P
      · simp only [hP, and_true, ↓reduceIte]
        exact sum_range_ite_pred_re (k := a) (by omega) _ (fun j ↦ eq_comm) z Ξ
      · simp [hP]
    have hpt2 : (∑ j ∈ Finset.range (r + 3),
        ((if j = 2 then (1 / 4 : ℂ) * G * star (U 0) else 0) * Ξ ^ j).re) =
        ((1 / 4 : ℂ) * G * star (U 0) * Ξ ^ 2).re :=
      sum_range_ite_pred_re (k := 2) (by omega) _ (fun j ↦ eq_comm) _ Ξ
    rw [hle2, hgt2, hpt2, hpt 1 (by omega) (1 ≤ r), hpt 0 (by omega) (2 ≤ r)]
  rw [hUp, hLow, hN]
  simp only [gradSqMulEnv_apply, add_mul, Complex.add_re, Finset.sum_add_distrib]; ring

/-- Exact harmonic-`j` envelope of `(1 / 2) (harmonicSum n U Ξ) (harmonicSum q V Ξ)`. -/
noncomputable def harmonicProdEnv (n q : ℕ) (U V : ℕ → ℂ) (j : ℕ) : ℂ :=
  (1 / 4 : ℂ) * ∑ p ∈ Finset.range (n + 1), ∑ γ ∈ Finset.range (q + 1),
    ((if p + γ = j then U p * V γ else 0) +
     (if (p : ℤ) - (γ : ℤ) = (j : ℤ) then U p * star (V γ) else 0) +
     (if 0 < j ∧ (γ : ℤ) - (p : ℤ) = (j : ℤ) then star (U p) * V γ else 0))

theorem harmonicProdEnv_def :
    harmonicProdEnv = fun (n q : ℕ) (U V : ℕ → ℂ) (j : ℕ) ↦
      (1 / 4 : ℂ) * ∑ p ∈ Finset.range (n + 1), ∑ γ ∈ Finset.range (q + 1),
        ((if p + γ = j then U p * V γ else 0) +
         (if (p : ℤ) - (γ : ℤ) = (j : ℤ) then U p * star (V γ) else 0) +
         (if 0 < j ∧ (γ : ℤ) - (p : ℤ) = (j : ℤ) then star (U p) * V γ else 0)) := by
  funext n q U V j; unfold harmonicProdEnv; rfl

@[simp] theorem harmonicProdEnv_apply (n q : ℕ) (U V : ℕ → ℂ) (j : ℕ) :
    harmonicProdEnv n q U V j =
      (1 / 4 : ℂ) * ∑ p ∈ Finset.range (n + 1), ∑ γ ∈ Finset.range (q + 1),
        ((if p + γ = j then U p * V γ else 0) +
         (if (p : ℤ) - (γ : ℤ) = (j : ℤ) then U p * star (V γ) else 0) +
         (if 0 < j ∧ (γ : ℤ) - (p : ℤ) = (j : ℤ) then star (U p) * V γ else 0)) := by
  rw [harmonicProdEnv_def]

/-- Exact harmonic reconstruction of `(1/2) (harmonicSum n U Ξ) (harmonicSum q V Ξ)`. -/
theorem harmonicProdEnv_reconstruct {Ξ : ℂ} (hΞ : Ξ * star Ξ = 1)
    (n q : ℕ) (U V : ℕ → ℂ) :
    (1 / 2 : ℝ) * harmonicSum n U Ξ * harmonicSum q V Ξ =
      harmonicSum (n + q) (harmonicProdEnv n q U V) Ξ := by
  rw [harmonicSum_apply, harmonicSum_apply, harmonicSum_apply, Finset.mul_sum]
  rw [show (∑ x ∈ Finset.range (q + 1),
        (1 / 2 : ℝ) * (∑ j ∈ Finset.range (n + 1), (U j * Ξ ^ j).re) * (V x * Ξ ^ x).re) =
      ∑ p ∈ Finset.range (n + 1), ∑ γ ∈ Finset.range (q + 1),
        (1 / 2 : ℝ) * (U p * Ξ ^ p).re * (V γ * Ξ ^ γ).re by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]]
  have hpair : ∀ p ∈ Finset.range (n + 1), ∀ γ ∈ Finset.range (q + 1),
      (1 / 2 : ℝ) * (U p * Ξ ^ p).re * (V γ * Ξ ^ γ).re =
        ∑ j ∈ Finset.range (n + q + 1),
          ((1 / 4 : ℂ) *
            ((if p + γ = j then U p * V γ else 0) +
             (if (p : ℤ) - (γ : ℤ) = (j : ℤ) then U p * star (V γ) else 0) +
             (if 0 < j ∧ (γ : ℤ) - (p : ℤ) = (j : ℤ) then star (U p) * V γ else 0)) *
            Ξ ^ j).re := fun p hp γ hγ ↦ by
    have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hγq : γ ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hγ)
    have h4 : ∀ z : ℂ, ((1 / 4 : ℂ) * z).re = (1 / 4 : ℝ) * z.re := fun z ↦ by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    rw [show (1 / 2 : ℝ) * (U p * Ξ ^ p).re * (V γ * Ξ ^ γ).re =
      (1 / 4 : ℝ) * (2 * (U p * Ξ ^ p).re * (V γ * Ξ ^ γ).re) by ring, re_mul_re_phase hΞ p γ]
    simp_rw [mul_assoc (1 / 4 : ℂ), h4, ← Finset.mul_sum]
    congr 1
    simp_rw [add_mul, Complex.add_re, Finset.sum_add_distrib]
    rw [sum_range_ite_re (by omega : p + γ ≤ n + q), add_assoc]
    congr 1
    by_cases hγp : γ ≤ p
    · rw [ite_eq_left hγp, sum_range_ite_pred_re (k := p - γ) (by omega) _ (fun j ↦ by omega),
        Finset.sum_eq_zero (fun j _ ↦ by
          have hne : ¬(0 < j ∧ (γ : ℤ) - (p : ℤ) = (j : ℤ)) := by omega
          rw [ite_eq_right hne, zero_mul, Complex.zero_re]), add_zero]
    · rw [ite_eq_right hγp, Finset.sum_eq_zero (fun j _ ↦ by
          have hne : (p : ℤ) - (γ : ℤ) ≠ (j : ℤ) := by omega
          rw [ite_eq_right hne, zero_mul, Complex.zero_re]),
        zero_add, sum_range_ite_pred_re (k := γ - p) (by omega) _ (fun j ↦ by omega)]
  have hcongr : ∀ p ∈ Finset.range (n + 1),
      (∑ γ ∈ Finset.range (q + 1), (1 / 2 : ℝ) * (U p * Ξ ^ p).re * (V γ * Ξ ^ γ).re) =
        ∑ γ ∈ Finset.range (q + 1), ∑ j ∈ Finset.range (n + q + 1),
          ((1 / 4 : ℂ) *
            ((if p + γ = j then U p * V γ else 0) +
             (if (p : ℤ) - (γ : ℤ) = (j : ℤ) then U p * star (V γ) else 0) +
             (if 0 < j ∧ (γ : ℤ) - (p : ℤ) = (j : ℤ) then star (U p) * V γ else 0)) *
            Ξ ^ j).re := fun p hp ↦ Finset.sum_congr rfl fun γ hγ ↦ hpair p hp γ hγ
  rw [Finset.sum_congr rfl hcongr]
  simp_rw [harmonicProdEnv_apply, Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
  conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Repaired arbitrary-order kinematic forcing envelope `𝒲̄^{(mj)}` (`eq:bmwmj_M`). -/
noncomputable def scriptWBarArb (gA gB : Fin 2 → ℂ) (Wbar : ℕ → ℕ → ℂ) (m j : ℕ) : ℂ :=
  (if 2 ≤ m then Wbar m j else 0) -
  (if m = 2 ∧ j = 2 then (1 / 2 : ℂ) * cdot2 gB gA else 0) -
  (if m = 2 ∧ j = 0 then (1 / 2 : ℂ) * cdot2 (star gB) gA else 0) +
  (if 3 ≤ m then gradSqMulEnv gA (m - 2) (Wbar (m - 2)) j else 0)

theorem scriptWBarArb_def :
    scriptWBarArb = fun gA gB Wbar m j ↦
      (if 2 ≤ m then Wbar m j else 0) -
      (if m = 2 ∧ j = 2 then (1 / 2 : ℂ) * cdot2 gB gA else 0) -
      (if m = 2 ∧ j = 0 then (1 / 2 : ℂ) * cdot2 (star gB) gA else 0) +
      (if 3 ≤ m then gradSqMulEnv gA (m - 2) (Wbar (m - 2)) j else 0) := by
  funext gA gB Wbar m j; unfold scriptWBarArb; rfl

@[simp] theorem scriptWBarArb_apply (gA gB : Fin 2 → ℂ) (Wbar : ℕ → ℕ → ℂ) (m j : ℕ) :
    scriptWBarArb gA gB Wbar m j =
      (if 2 ≤ m then Wbar m j else 0) -
      (if m = 2 ∧ j = 2 then (1 / 2 : ℂ) * cdot2 gB gA else 0) -
      (if m = 2 ∧ j = 0 then (1 / 2 : ℂ) * cdot2 (star gB) gA else 0) +
      (if 3 ≤ m then gradSqMulEnv gA (m - 2) (Wbar (m - 2)) j else 0) := by
  rw [scriptWBarArb_def]

/-- Exact arbitrary-order harmonic reconstruction of `𝒲^{(m)}` (`sub:appforce`). -/
theorem scriptWBarArb_reconstruct (gA gB : Fin 2 → ℂ) (Wbar : ℕ → ℕ → ℂ)
    {Ξ : ℂ} (hΞ : Ξ * star Ξ = 1) (m : ℕ) :
    hosScriptW (fun k ↦ harmonicSum k (Wbar k) Ξ)
        (∑ l : Fin 2, (gB l * Ξ).re * (gA l * Ξ).re)
        (∑ l : Fin 2, (gA l * Ξ).re ^ 2) m =
      harmonicSum m (scriptWBarArb gA gB Wbar m) Ξ := by
  rw [hosScriptW_apply]
  have hrhs : harmonicSum m (scriptWBarArb gA gB Wbar m) Ξ =
      (∑ j ∈ Finset.range (m + 1), ((if 2 ≤ m then Wbar m j else 0) * Ξ ^ j).re) -
      (∑ j ∈ Finset.range (m + 1),
        ((if m = 2 ∧ j = 2 then (1 / 2 : ℂ) * cdot2 gB gA else 0) * Ξ ^ j).re) -
      (∑ j ∈ Finset.range (m + 1),
        ((if m = 2 ∧ j = 0 then (1 / 2 : ℂ) * cdot2 (star gB) gA else 0) * Ξ ^ j).re) +
      (∑ j ∈ Finset.range (m + 1),
        ((if 3 ≤ m then gradSqMulEnv gA (m - 2) (Wbar (m - 2)) j else 0) * Ξ ^ j).re) := by
    rw [harmonicSum_apply]
    simp only [scriptWBarArb_apply, add_mul, sub_mul, Complex.add_re, Complex.sub_re,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hrhs]
  have h1 : (if 2 ≤ m then harmonicSum m (Wbar m) Ξ else 0) =
      ∑ j ∈ Finset.range (m + 1), ((if 2 ≤ m then Wbar m j else 0) * Ξ ^ j).re := by
    split_ifs <;> simp [harmonicSum_apply]
  have h2 : (if m = 2 then ∑ l : Fin 2, (gB l * Ξ).re * (gA l * Ξ).re else 0) =
      (∑ j ∈ Finset.range (m + 1),
          ((if m = 2 ∧ j = 2 then (1 / 2 : ℂ) * cdot2 gB gA else 0) * Ξ ^ j).re) +
      (∑ j ∈ Finset.range (m + 1),
          ((if m = 2 ∧ j = 0 then (1 / 2 : ℂ) * cdot2 (star gB) gA else 0) * Ξ ^ j).re) := by
    by_cases hm2 : m = 2
    · subst hm2
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), gradDot_harmonic gB gA hΞ]
      simp [Finset.sum_range_succ]
    · simp [hm2]
  have h3 : (if 3 ≤ m then harmonicSum (m - 2) (Wbar (m - 2)) Ξ *
        (∑ l : Fin 2, (gA l * Ξ).re ^ 2) else 0) =
      ∑ j ∈ Finset.range (m + 1),
        ((if 3 ≤ m then gradSqMulEnv gA (m - 2) (Wbar (m - 2)) j else 0) * Ξ ^ j).re := by
    by_cases hm3 : 3 ≤ m
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm3 h), mul_comm,
        gradSqMulEnv_reconstruct gA hΞ (m - 2) (Wbar (m - 2)),
        show m - 2 + 2 = m by omega, harmonicSum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [hm3]
    · simp [hm3]
  rw [h1, h2, h3]; ring

/-- Order-`s` harmonic convolution envelope of `(1/2) ∑_{n=1}^{s-1} W^{(n)} W^{(s-n)}`. -/
noncomputable def wConvBarArb (Wbar : ℕ → ℕ → ℂ) (s j : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 (s - 1), harmonicProdEnv n (s - n) (Wbar n) (Wbar (s - n)) j

theorem wConvBarArb_def : wConvBarArb = fun Wbar s j ↦
    ∑ n ∈ Finset.Icc 1 (s - 1), harmonicProdEnv n (s - n) (Wbar n) (Wbar (s - n)) j := by
  funext Wbar s j; unfold wConvBarArb; rfl

@[simp] theorem wConvBarArb_apply (Wbar : ℕ → ℕ → ℂ) (s j : ℕ) :
    wConvBarArb Wbar s j =
      ∑ n ∈ Finset.Icc 1 (s - 1), harmonicProdEnv n (s - n) (Wbar n) (Wbar (s - n)) j := by
  rw [wConvBarArb_def]

/-- Exact reconstruction of `(1/2) ∑_{n=1}^{s-1} W^{(n)} W^{(s-n)}` via `wConvBarArb`. -/
theorem wConvBarArb_reconstruct (Wbar : ℕ → ℕ → ℂ) {Ξ : ℂ} (hΞ : Ξ * star Ξ = 1) (s : ℕ) :
    (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 1 (s - 1),
        harmonicSum n (Wbar n) Ξ * harmonicSum (s - n) (Wbar (s - n)) Ξ =
      harmonicSum s (wConvBarArb Wbar s) Ξ := by
  rw [Finset.mul_sum]
  have hterm : ∀ n ∈ Finset.Icc 1 (s - 1),
      (1 / 2 : ℝ) * (harmonicSum n (Wbar n) Ξ * harmonicSum (s - n) (Wbar (s - n)) Ξ) =
        harmonicSum s (harmonicProdEnv n (s - n) (Wbar n) (Wbar (s - n))) Ξ := fun n hn ↦ by
    have hns : n + (s - n) = s := by simp only [Finset.mem_Icc] at hn; omega
    rw [← mul_assoc]
    simpa only [hns] using harmonicProdEnv_reconstruct hΞ n (s - n) (Wbar n) (Wbar (s - n))
  rw [Finset.sum_congr rfl hterm]
  simp only [harmonicSum_apply, wConvBarArb_apply, Finset.sum_mul, Complex.re_sum]
  rw [Finset.sum_comm]

/-- Repaired arbitrary-order dynamic forcing envelope `𝒯̄^{(mj)}` (`eq:bmtmj_M`). -/
noncomputable def scriptTBarArb (gA gB : Fin 2 → ℂ) (Wbar : ℕ → ℕ → ℂ) (m j : ℕ) : ℂ :=
  -(if m = 2 ∧ j = 2 then (1 / 4 : ℂ) * cdot2 gB gB else 0) -
  (if m = 2 ∧ j = 0 then (1 / 4 : ℂ) * (cnormSq2 gB : ℂ) else 0) +
  (if 2 ≤ m then wConvBarArb Wbar m j else 0) +
  (if 4 ≤ m then gradSqMulEnv gA (m - 2) (wConvBarArb Wbar (m - 2)) j else 0)

theorem scriptTBarArb_def :
    scriptTBarArb = fun gA gB Wbar m j ↦
      -(if m = 2 ∧ j = 2 then (1 / 4 : ℂ) * cdot2 gB gB else 0) -
      (if m = 2 ∧ j = 0 then (1 / 4 : ℂ) * (cnormSq2 gB : ℂ) else 0) +
      (if 2 ≤ m then wConvBarArb Wbar m j else 0) +
      (if 4 ≤ m then gradSqMulEnv gA (m - 2) (wConvBarArb Wbar (m - 2)) j else 0) := by
  funext gA gB Wbar m j; unfold scriptTBarArb; rfl

@[simp] theorem scriptTBarArb_apply (gA gB : Fin 2 → ℂ) (Wbar : ℕ → ℕ → ℂ) (m j : ℕ) :
    scriptTBarArb gA gB Wbar m j =
      -(if m = 2 ∧ j = 2 then (1 / 4 : ℂ) * cdot2 gB gB else 0) -
      (if m = 2 ∧ j = 0 then (1 / 4 : ℂ) * (cnormSq2 gB : ℂ) else 0) +
      (if 2 ≤ m then wConvBarArb Wbar m j else 0) +
      (if 4 ≤ m then gradSqMulEnv gA (m - 2) (wConvBarArb Wbar (m - 2)) j else 0) := by
  rw [scriptTBarArb_def]

/-- Exact arbitrary-order harmonic reconstruction of `𝒯^{(m)}` (`sub:appforce`). -/
theorem scriptTBarArb_reconstruct (gA gB : Fin 2 → ℂ) (Wbar : ℕ → ℕ → ℂ)
    {Ξ : ℂ} (hΞ : Ξ * star Ξ = 1) (m : ℕ) :
    hosScriptT (fun k ↦ harmonicSum k (Wbar k) Ξ)
        (∑ l : Fin 2, (gB l * Ξ).re ^ 2)
        (∑ l : Fin 2, (gA l * Ξ).re ^ 2) m =
      harmonicSum m (scriptTBarArb gA gB Wbar m) Ξ := by
  rw [hosScriptT_apply, harmonicSum_apply]
  simp_rw [scriptTBarArb_apply, add_mul, sub_mul, neg_mul, Complex.add_re, Complex.sub_re,
    Complex.neg_re, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have h1 : (if m = 2 then (1 / 2 : ℝ) * ∑ l : Fin 2, (gB l * Ξ).re ^ 2 else 0) =
      (∑ j ∈ Finset.range (m + 1),
          ((if m = 2 ∧ j = 2 then (1 / 4 : ℂ) * cdot2 gB gB else 0) * Ξ ^ j).re) +
      (∑ j ∈ Finset.range (m + 1),
          ((if m = 2 ∧ j = 0 then (1 / 4 : ℂ) * (cnormSq2 gB : ℂ) else 0) * Ξ ^ j).re) := by
    by_cases hm2 : m = 2
    · subst hm2
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), gradSq_harmonic gB hΞ]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceEqDiff, and_false,
        and_true, ↓reduceIte, zero_mul, Complex.zero_re, add_zero, zero_add, pow_zero, mul_one]
      have h2 : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = (1 / 2 : ℝ) * z.re := fun z ↦ by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      have h4 : ∀ z : ℂ, ((1 / 4 : ℂ) * z).re = (1 / 4 : ℝ) * z.re := fun z ↦ by
        rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      rw [mul_assoc (1 / 2 : ℂ), mul_assoc (1 / 4 : ℂ), h2, h4, h4, Complex.ofReal_re]; ring
    · simp [hm2]
  have h2 : (if 2 ≤ m then (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 1 (m - 1),
        harmonicSum n (Wbar n) Ξ * harmonicSum (m - n) (Wbar (m - n)) Ξ else 0) =
      ∑ j ∈ Finset.range (m + 1), ((if 2 ≤ m then wConvBarArb Wbar m j else 0) * Ξ ^ j).re := by
    by_cases hm2 : 2 ≤ m
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm2 h), wConvBarArb_reconstruct Wbar hΞ m,
        harmonicSum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [hm2]
    · simp [hm2]
  have h3 : (if 4 ≤ m then (1 / 2 : ℝ) * (∑ l : Fin 2, (gA l * Ξ).re ^ 2) *
        ∑ n ∈ Finset.Icc 1 (m - 3),
          harmonicSum n (Wbar n) Ξ * harmonicSum (m - 2 - n) (Wbar (m - 2 - n)) Ξ else 0) =
      ∑ j ∈ Finset.range (m + 1),
        ((if 4 ≤ m then gradSqMulEnv gA (m - 2) (wConvBarArb Wbar (m - 2)) j else 0) *
          Ξ ^ j).re := by
    by_cases hm4 : 4 ≤ m
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm4 h)]
      have hrew : (1 / 2 : ℝ) * (∑ l : Fin 2, (gA l * Ξ).re ^ 2) *
            ∑ n ∈ Finset.Icc 1 (m - 3),
              harmonicSum n (Wbar n) Ξ * harmonicSum (m - 2 - n) (Wbar (m - 2 - n)) Ξ =
          (∑ l : Fin 2, (gA l * Ξ).re ^ 2) *
            ((1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 1 (m - 2 - 1),
              harmonicSum n (Wbar n) Ξ * harmonicSum (m - 2 - n) (Wbar (m - 2 - n)) Ξ) := by
        rw [show m - 2 - 1 = m - 3 by omega]; ring
      rw [hrew, wConvBarArb_reconstruct Wbar hΞ (m - 2),
        gradSqMulEnv_reconstruct gA hΞ (m - 2) (wConvBarArb Wbar (m - 2)),
        show m - 2 + 2 = m by omega, harmonicSum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [hm4]
    · simp [hm4]
  rw [h1, h2, h3]; ring

/-! ### 5. Verification of literal Appendix A.2 discrepancies (`sub:appforce`) -/

/-- Literal L2561 prints `∑_{n=1}^{m-3} W^{(n)} W^{(m-n)}` instead of
`∑_{n=1}^{m-3} W^{(n)} W^{(m-2-n)}` in the `(∇ζ)²` contribution to `𝒯^{(m)}`. -/
theorem discrepancy_L2561_hosScriptT_index :
    let W_seq : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0
    let gradPsiSq : ℝ := 0
    let gradZetaSq : ℝ := 2
    let literalT4 : ℝ :=
      -(if (4 : ℕ) = 2 then (1 / 2 : ℝ) * gradPsiSq else 0) +
        (1 / 2 : ℝ) * heaviside ((4 : ℝ) - 3 / 2) *
          ∑ n ∈ Finset.Icc 1 (4 - 1), W_seq n * W_seq (4 - n) +
        (1 / 2 : ℝ) * heaviside ((4 : ℝ) - 7 / 2) * gradZetaSq *
          ∑ n ∈ Finset.Icc 1 (4 - 3), W_seq n * W_seq (4 - n)
    hosScriptT W_seq gradPsiSq gradZetaSq 4 = 1 ∧ literalT4 = 0 ∧
      literalT4 ≠ hosScriptT W_seq gradPsiSq gradZetaSq 4 := by
  intro W_seq gradPsiSq gradZetaSq literalT4
  have htrue : hosScriptT W_seq gradPsiSq gradZetaSq 4 = 1 := by
    rw [hosScriptT_four]; simp [W_seq, gradZetaSq]
  have hlit : literalT4 = 0 := by
    dsimp only [literalT4]
    rw [heaviside_pos (by norm_num : (0 : ℝ) < 4 - 3 / 2),
      heaviside_pos (by norm_num : (0 : ℝ) < 4 - 7 / 2)]
    simp [W_seq, gradZetaSq, Finset.sum_Icc_succ_top]
  exact ⟨htrue, hlit, by rw [htrue, hlit]; norm_num⟩

/-- Literal `eq:bmwmj_M` (L2580–2601) formula for `𝒲̄^{(mj)}`. -/
noncomputable def scriptWBar_L2580_literal (gA gB : Fin 2 → ℂ) (Wbar : ℕ → ℕ → ℂ)
    (m j : ℕ) : ℂ :=
  (heaviside ((m : ℝ) - 3 / 2) : ℂ) * Wbar m j -
  (if m = 2 ∧ j = 2 then (1 / 2 : ℂ) * cdot2 gB gA else 0) -
  (if m = 2 ∧ j = 0 then (1 / 2 : ℂ) * cdot2 (star gB) gA else 0) +
  (1 / 2 : ℂ) * (heaviside ((m : ℝ) - 5 / 2) : ℂ) *
    (heaviside (((m - 2 : ℕ) : ℝ) - 3 / 2 - (j : ℝ)) : ℂ) *
    (cnormSq2 gA : ℂ) * Wbar (m - 2) j +
  (1 / 4 : ℂ) * (heaviside ((m : ℝ) - 5 / 2) : ℂ) *
    (heaviside ((j : ℝ) - 5 / 2) : ℂ) * cdot2 gA gA * Wbar (m - 2) (j - 2)

theorem scriptWBar_L2580_literal_def :
    scriptWBar_L2580_literal = fun (gA gB : Fin 2 → ℂ) (Wbar : ℕ → ℕ → ℂ) (m j : ℕ) ↦
      (heaviside ((m : ℝ) - 3 / 2) : ℂ) * Wbar m j -
      (if m = 2 ∧ j = 2 then (1 / 2 : ℂ) * cdot2 gB gA else 0) -
      (if m = 2 ∧ j = 0 then (1 / 2 : ℂ) * cdot2 (star gB) gA else 0) +
      (1 / 2 : ℂ) * (heaviside ((m : ℝ) - 5 / 2) : ℂ) *
        (heaviside (((m - 2 : ℕ) : ℝ) - 3 / 2 - (j : ℝ)) : ℂ) *
        (cnormSq2 gA : ℂ) * Wbar (m - 2) j +
      (1 / 4 : ℂ) * (heaviside ((m : ℝ) - 5 / 2) : ℂ) *
        (heaviside ((j : ℝ) - 5 / 2) : ℂ) * cdot2 gA gA * Wbar (m - 2) (j - 2) := by
  funext gA gB Wbar m j; unfold scriptWBar_L2580_literal; rfl

@[simp] theorem scriptWBar_L2580_literal_apply (gA gB : Fin 2 → ℂ) (Wbar : ℕ → ℕ → ℂ)
    (m j : ℕ) :
    scriptWBar_L2580_literal gA gB Wbar m j =
      (heaviside ((m : ℝ) - 3 / 2) : ℂ) * Wbar m j -
      (if m = 2 ∧ j = 2 then (1 / 2 : ℂ) * cdot2 gB gA else 0) -
      (if m = 2 ∧ j = 0 then (1 / 2 : ℂ) * cdot2 (star gB) gA else 0) +
      (1 / 2 : ℂ) * (heaviside ((m : ℝ) - 5 / 2) : ℂ) *
        (heaviside (((m - 2 : ℕ) : ℝ) - 3 / 2 - (j : ℝ)) : ℂ) *
        (cnormSq2 gA : ℂ) * Wbar (m - 2) j +
      (1 / 4 : ℂ) * (heaviside ((m : ℝ) - 5 / 2) : ℂ) *
        (heaviside ((j : ℝ) - 5 / 2) : ℂ) * cdot2 gA gA * Wbar (m - 2) (j - 2) := by
  rw [scriptWBar_L2580_literal_def]

/-- Literal `eq:bmwmj_M` (L2592–2600) fails at `m = 3`: `ℋ(r - 1.5 - j)` vanishes at `r = 1, j = 1`
and `ℋ(j - 2.5)` omits the `j = 1` conjugate term `(1/4) g_A² (W̄^{(11)})^*`. -/
theorem discrepancy_L2592_scriptWBar_heaviside_and_missing_terms :
    let gA : Fin 2 → ℂ := fun l ↦ if l = 0 then 1 else 0
    let gB : Fin 2 → ℂ := 0
    let Wbar : ℕ → ℕ → ℂ := fun m j ↦ if m = 1 ∧ j = 1 then 1 else 0
    let Ξ : ℂ := 1
    scriptWBar_L2580_literal gA gB Wbar 3 1 = 0 ∧
      scriptWBarArb gA gB Wbar 3 1 = (3 / 4 : ℂ) ∧
      harmonicSum 3 (scriptWBar_L2580_literal gA gB Wbar 3) Ξ = (1 / 4 : ℝ) ∧
      hosScriptW (fun k ↦ harmonicSum k (Wbar k) Ξ)
        (∑ l : Fin 2, (gB l * Ξ).re * (gA l * Ξ).re)
        (∑ l : Fin 2, (gA l * Ξ).re ^ 2) 3 = 1 := by
  intro gA gB Wbar Ξ
  have hgA_dot : cdot2 gA gA = 1 := by simp [cdot2_apply, gA]
  have hgA_norm : cnormSq2 gA = 1 := by simp [cnormSq2_apply, gA]
  have h1 : scriptWBar_L2580_literal gA gB Wbar 3 1 = 0 := by
    rw [scriptWBar_L2580_literal_apply]
    simp only [Nat.reduceSub, Nat.cast_one, Nat.cast_ofNat, Wbar, Nat.reduceEqDiff, false_and,
      ↓reduceIte, mul_zero, sub_zero, zero_add, and_self, mul_one, hgA_dot, hgA_norm]
    rw [heaviside_nonpos (by norm_num : (1 : ℝ) - 3 / 2 - 1 ≤ 0),
      heaviside_nonpos (by norm_num : (1 : ℝ) - 5 / 2 ≤ 0)]
    simp
  have h2 : scriptWBarArb gA gB Wbar 3 1 = (3 / 4 : ℂ) := by
    rw [scriptWBarArb_apply, gradSqMulEnv_apply, hgA_dot, hgA_norm]; simp [Wbar]; norm_num
  have h3 : harmonicSum 3 (scriptWBar_L2580_literal gA gB Wbar 3) Ξ = (1 / 4 : ℝ) := by
    have h0 : scriptWBar_L2580_literal gA gB Wbar 3 0 = 0 := by
      rw [scriptWBar_L2580_literal_apply]; simp [Wbar]
    have h2' : scriptWBar_L2580_literal gA gB Wbar 3 2 = 0 := by
      rw [scriptWBar_L2580_literal_apply]; simp [Wbar]
    have h3' : scriptWBar_L2580_literal gA gB Wbar 3 3 = (1 / 4 : ℂ) := by
      rw [scriptWBar_L2580_literal_apply, hgA_dot]
      simp only [Nat.reduceSub, Nat.cast_ofNat, Wbar, Nat.reduceEqDiff, ↓reduceIte, mul_zero,
        sub_zero, zero_add, and_self, mul_one, heaviside_pos (by norm_num : (0 : ℝ) < 3 - 5 / 2)]
      norm_num
    rw [harmonicSum_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Ξ, one_pow, mul_one,
      h0, h1, h2', h3']
    norm_num
  have h4 : hosScriptW (fun k ↦ harmonicSum k (Wbar k) Ξ)
      (∑ l : Fin 2, (gB l * Ξ).re * (gA l * Ξ).re)
      (∑ l : Fin 2, (gA l * Ξ).re ^ 2) 3 = 1 := by
    rw [hosScriptW_three, Fin.sum_univ_two]
    simp [harmonicSum_apply, Finset.sum_range_succ, Wbar, gA, Ξ]
  exact ⟨h1, h2, h3, h4⟩

/-- Literal `eq:bmtmj_M` (L2606–2655) formula for `𝒯̄^{(mj)}`, preserving the printed `+1/4` signs
(L2608–2611), the `j = 0` double-counting (L2618–2622), the `1/16` prefactor and `ℋ(j - 2.5)`
cutoff (L2626–2645), and the `γ ≤ m - n` upper bound (L2650). -/
noncomputable def scriptTBar_L2606_literal (gA gB : Fin 2 → ℂ) (Wbar : ℕ → ℕ → ℂ)
    (m j : ℕ) : ℂ :=
  let blk (n q upperΓ k : ℕ) : ℂ :=
    ∑ p ∈ Finset.range (n + 1), ∑ γ ∈ Finset.range (upperΓ + 1),
      ((if p + γ = k then Wbar n p * Wbar q γ else 0) +
       (if (p : ℤ) - (γ : ℤ) = (k : ℤ) then Wbar n p * star (Wbar q γ) else 0) +
       (if (p : ℤ) - (γ : ℤ) = -(k : ℤ) then star (Wbar n p) * Wbar q γ else 0))
  (if m = 2 ∧ j = 2 then (1 / 4 : ℂ) * cdot2 gB gB else 0) +
  (if m = 2 ∧ j = 0 then (1 / 4 : ℂ) * (cnormSq2 gB : ℂ) else 0) +
  (1 / 4 : ℂ) * (heaviside ((m : ℝ) - 3 / 2) : ℂ) *
    ∑ n ∈ Finset.Icc 1 (m - 1), blk n (m - n) (m - n) j +
  (1 / 16 : ℂ) * (heaviside ((m : ℝ) - 7 / 2) : ℂ) * (heaviside ((j : ℝ) - 5 / 2) : ℂ) *
    cdot2 gA gA * ∑ n ∈ Finset.Icc 1 (m - 3), blk n (m - n - 2) (m - n - 2) (j - 2) +
  (1 / 16 : ℂ) * (heaviside ((m : ℝ) - 7 / 2) : ℂ) * (cnormSq2 gA : ℂ) *
    ∑ n ∈ Finset.Icc 1 (m - 3), blk n (m - n - 2) (m - n) j

theorem scriptTBar_L2606_literal_def :
    scriptTBar_L2606_literal = fun (gA gB : Fin 2 → ℂ) (Wbar : ℕ → ℕ → ℂ) (m j : ℕ) ↦
      let blk (n q upperΓ k : ℕ) : ℂ :=
        ∑ p ∈ Finset.range (n + 1), ∑ γ ∈ Finset.range (upperΓ + 1),
          ((if p + γ = k then Wbar n p * Wbar q γ else 0) +
           (if (p : ℤ) - (γ : ℤ) = (k : ℤ) then Wbar n p * star (Wbar q γ) else 0) +
           (if (p : ℤ) - (γ : ℤ) = -(k : ℤ) then star (Wbar n p) * Wbar q γ else 0))
      (if m = 2 ∧ j = 2 then (1 / 4 : ℂ) * cdot2 gB gB else 0) +
      (if m = 2 ∧ j = 0 then (1 / 4 : ℂ) * (cnormSq2 gB : ℂ) else 0) +
      (1 / 4 : ℂ) * (heaviside ((m : ℝ) - 3 / 2) : ℂ) *
        ∑ n ∈ Finset.Icc 1 (m - 1), blk n (m - n) (m - n) j +
      (1 / 16 : ℂ) * (heaviside ((m : ℝ) - 7 / 2) : ℂ) * (heaviside ((j : ℝ) - 5 / 2) : ℂ) *
        cdot2 gA gA * ∑ n ∈ Finset.Icc 1 (m - 3), blk n (m - n - 2) (m - n - 2) (j - 2) +
      (1 / 16 : ℂ) * (heaviside ((m : ℝ) - 7 / 2) : ℂ) * (cnormSq2 gA : ℂ) *
        ∑ n ∈ Finset.Icc 1 (m - 3), blk n (m - n - 2) (m - n) j := by
  funext gA gB Wbar m j; unfold scriptTBar_L2606_literal; rfl

@[simp] theorem scriptTBar_L2606_literal_apply (gA gB : Fin 2 → ℂ) (Wbar : ℕ → ℕ → ℂ)
    (m j : ℕ) :
    scriptTBar_L2606_literal gA gB Wbar m j =
      (if m = 2 ∧ j = 2 then (1 / 4 : ℂ) * cdot2 gB gB else 0) +
      (if m = 2 ∧ j = 0 then (1 / 4 : ℂ) * (cnormSq2 gB : ℂ) else 0) +
      (1 / 4 : ℂ) * (heaviside ((m : ℝ) - 3 / 2) : ℂ) *
        ∑ n ∈ Finset.Icc 1 (m - 1), ∑ p ∈ Finset.range (n + 1), ∑ γ ∈ Finset.range (m - n + 1),
          ((if p + γ = j then Wbar n p * Wbar (m - n) γ else 0) +
           (if (p : ℤ) - (γ : ℤ) = (j : ℤ) then Wbar n p * star (Wbar (m - n) γ) else 0) +
           (if (p : ℤ) - (γ : ℤ) = -(j : ℤ) then star (Wbar n p) * Wbar (m - n) γ else 0)) +
      (1 / 16 : ℂ) * (heaviside ((m : ℝ) - 7 / 2) : ℂ) * (heaviside ((j : ℝ) - 5 / 2) : ℂ) *
        cdot2 gA gA * ∑ n ∈ Finset.Icc 1 (m - 3), ∑ p ∈ Finset.range (n + 1),
          ∑ γ ∈ Finset.range (m - n - 2 + 1),
            ((if p + γ = j - 2 then Wbar n p * Wbar (m - n - 2) γ else 0) +
             (if (p : ℤ) - (γ : ℤ) = ((j - 2 : ℕ) : ℤ) then
               Wbar n p * star (Wbar (m - n - 2) γ) else 0) +
             (if (p : ℤ) - (γ : ℤ) = -((j - 2 : ℕ) : ℤ) then
               star (Wbar n p) * Wbar (m - n - 2) γ else 0)) +
      (1 / 16 : ℂ) * (heaviside ((m : ℝ) - 7 / 2) : ℂ) * (cnormSq2 gA : ℂ) *
        ∑ n ∈ Finset.Icc 1 (m - 3), ∑ p ∈ Finset.range (n + 1), ∑ γ ∈ Finset.range (m - n + 1),
          ((if p + γ = j then Wbar n p * Wbar (m - n - 2) γ else 0) +
           (if (p : ℤ) - (γ : ℤ) = (j : ℤ) then Wbar n p * star (Wbar (m - n - 2) γ) else 0) +
           (if (p : ℤ) - (γ : ℤ) = -(j : ℤ) then
             star (Wbar n p) * Wbar (m - n - 2) γ else 0)) := by
  rw [scriptTBar_L2606_literal_def]

/-- Literal `eq:bmtmj_M` (L2608–2611) prints `+1/4` instead of `-1/4` on both `(∇ψ)²` terms,
producing `+(1/2)(∇ψ)²` instead of `-(1/2)(∇ψ)²` at `m = 2`. -/
theorem discrepancy_L2608_scriptTBar_gradPsi_sign :
    let gA : Fin 2 → ℂ := 0
    let gB : Fin 2 → ℂ := fun l ↦ if l = 0 then 1 else 0
    let Wbar : ℕ → ℕ → ℂ := fun _ _ ↦ 0
    let Ξ : ℂ := 1
    harmonicSum 2 (scriptTBar_L2606_literal gA gB Wbar 2) Ξ = (1 / 2 : ℝ) ∧
      hosScriptT (fun k ↦ harmonicSum k (Wbar k) Ξ)
        (∑ l : Fin 2, (gB l * Ξ).re ^ 2)
        (∑ l : Fin 2, (gA l * Ξ).re ^ 2) 2 = -(1 / 2 : ℝ) := by
  intro gA gB Wbar Ξ
  have hgB_dot : cdot2 gB gB = 1 := by simp [cdot2_apply, gB]
  have hgB_norm : cnormSq2 gB = 1 := by simp [cnormSq2_apply, gB]
  have h1 : harmonicSum 2 (scriptTBar_L2606_literal gA gB Wbar 2) Ξ = (1 / 2 : ℝ) := by
    rw [harmonicSum_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Ξ, one_pow, mul_one,
      scriptTBar_L2606_literal_apply, hgB_dot, hgB_norm]
    simp [Wbar]; norm_num
  have h2 : hosScriptT (fun k ↦ harmonicSum k (Wbar k) Ξ)
      (∑ l : Fin 2, (gB l * Ξ).re ^ 2)
      (∑ l : Fin 2, (gA l * Ξ).re ^ 2) 2 = -(1 / 2 : ℝ) := by
    rw [hosScriptT_two, Fin.sum_univ_two]; simp [harmonicSum_apply, Wbar, gB, Ξ]
  exact ⟨h1, h2⟩

/-- Literal `eq:bmtmj_M` (L2616–2623) double-counts the `p = γ` contribution at `j = 0`. -/
theorem discrepancy_L2616_scriptTBar_j0_double_count :
    let gA : Fin 2 → ℂ := 0
    let gB : Fin 2 → ℂ := 0
    let Wbar : ℕ → ℕ → ℂ := fun m j ↦ if m = 1 ∧ j = 1 then 1 else 0
    let Ξ : ℂ := 1
    scriptTBar_L2606_literal gA gB Wbar 2 0 = (1 / 2 : ℂ) ∧
      scriptTBarArb gA gB Wbar 2 0 = (1 / 4 : ℂ) ∧
      harmonicSum 2 (scriptTBar_L2606_literal gA gB Wbar 2) Ξ = (3 / 4 : ℝ) ∧
      hosScriptT (fun k ↦ harmonicSum k (Wbar k) Ξ)
        (∑ l : Fin 2, (gB l * Ξ).re ^ 2)
        (∑ l : Fin 2, (gA l * Ξ).re ^ 2) 2 = (1 / 2 : ℝ) := by
  intro gA gB Wbar Ξ
  have hh2 : heaviside (((2 : ℕ) : ℝ) - 3 / 2) = 1 := heaviside_pos (by norm_num)
  have hh4 : heaviside (((2 : ℕ) : ℝ) - 7 / 2) = 0 := heaviside_nonpos (by norm_num)
  have hlit0 : scriptTBar_L2606_literal gA gB Wbar 2 0 = (1 / 2 : ℂ) := by
    rw [scriptTBar_L2606_literal_apply, hh2, hh4]
    simp [Wbar, gA, gB, cdot2_apply, cnormSq2_apply, Finset.sum_range_succ]; norm_num
  have hrep0 : scriptTBarArb gA gB Wbar 2 0 = (1 / 4 : ℂ) := by
    rw [scriptTBarArb_apply, wConvBarArb_apply]
    simp [harmonicProdEnv_apply, Wbar, gB, cnormSq2_apply, Finset.sum_range_succ]
  have hlit_sum : harmonicSum 2 (scriptTBar_L2606_literal gA gB Wbar 2) Ξ = (3 / 4 : ℝ) := by
    have hlit1 : scriptTBar_L2606_literal gA gB Wbar 2 1 = 0 := by
      rw [scriptTBar_L2606_literal_apply, hh2, hh4]
      simp [Wbar, gA, cdot2_apply, cnormSq2_apply, Finset.sum_range_succ]
    have hlit2 : scriptTBar_L2606_literal gA gB Wbar 2 2 = (1 / 4 : ℂ) := by
      rw [scriptTBar_L2606_literal_apply, hh2, hh4]
      simp [Wbar, gA, gB, cdot2_apply, cnormSq2_apply, Finset.sum_range_succ]
    rw [harmonicSum_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Ξ, one_pow, mul_one,
      hlit0, hlit1, hlit2]; norm_num
  have htrue : hosScriptT (fun k ↦ harmonicSum k (Wbar k) Ξ)
      (∑ l : Fin 2, (gB l * Ξ).re ^ 2)
      (∑ l : Fin 2, (gA l * Ξ).re ^ 2) 2 = (1 / 2 : ℝ) := by
    rw [hosScriptT_two, Fin.sum_univ_two]; simp [harmonicSum_apply, Finset.sum_range_succ, Wbar, gB,
      Ξ]
  exact ⟨hlit0, hrep0, hlit_sum, htrue⟩

/-- Literal `eq:bmtmj_M` (L2626–2655) fails for the quartic `(∇ζ)² ∑ W^{(n)} W^{(m-2-n)}`
contribution at `m = 4`: the `1/16` prefactor halves the `|g_A|²` term at `j = 2` and the
`ℋ(j - 2.5)` cutoff omits both the `j = 2` and `j = 0` contributions of `g_A²`. -/
theorem discrepancy_L2626_scriptTBar_quartic_terms :
    let gA : Fin 2 → ℂ := fun l ↦ if l = 0 then 1 else 0
    let gB : Fin 2 → ℂ := 0
    let Wbar : ℕ → ℕ → ℂ := fun m j ↦ if m = 1 ∧ j = 1 then 1 else 0
    let Ξ : ℂ := 1
    scriptTBar_L2606_literal gA gB Wbar 4 2 = (1 / 16 : ℂ) ∧
      scriptTBarArb gA gB Wbar 4 2 = (1 / 4 : ℂ) ∧
      harmonicSum 4 (scriptTBar_L2606_literal gA gB Wbar 4) Ξ = (1 / 4 : ℝ) ∧
      hosScriptT (fun k ↦ harmonicSum k (Wbar k) Ξ)
        (∑ l : Fin 2, (gB l * Ξ).re ^ 2)
        (∑ l : Fin 2, (gA l * Ξ).re ^ 2) 4 = (1 / 2 : ℝ) := by
  intro gA gB Wbar Ξ
  have hgA_dot : cdot2 gA gA = 1 := by simp [cdot2_apply, gA]
  have hgA_norm : cnormSq2 gA = 1 := by simp [cnormSq2_apply, gA]
  have hh2 : heaviside (((4 : ℕ) : ℝ) - 3 / 2) = 1 := heaviside_pos (by norm_num)
  have hh4 : heaviside (((4 : ℕ) : ℝ) - 7 / 2) = 1 := heaviside_pos (by norm_num)
  have hj_le (j : ℕ) (hj : j ≤ 2) : heaviside ((j : ℝ) - 5 / 2) = 0 :=
    heaviside_nonpos (by linarith [show (j : ℝ) ≤ 2 by exact_mod_cast hj])
  have hj_ge (j : ℕ) (hj : 3 ≤ j) : heaviside ((j : ℝ) - 5 / 2) = 1 :=
    heaviside_pos (by linarith [show (3 : ℝ) ≤ j by exact_mod_cast hj])
  have hlit0 : scriptTBar_L2606_literal gA gB Wbar 4 0 = (1 / 8 : ℂ) := by
    rw [scriptTBar_L2606_literal_apply, hh2, hh4, hj_le 0 (by omega), hgA_dot, hgA_norm]
    simp [Wbar, Finset.sum_Icc_succ_top, Finset.sum_range_succ]; norm_num
  have hlit1 : scriptTBar_L2606_literal gA gB Wbar 4 1 = 0 := by
    rw [scriptTBar_L2606_literal_apply, hh2, hh4, hj_le 1 (by omega), hgA_dot, hgA_norm]
    simp [Wbar, Finset.sum_Icc_succ_top, Finset.sum_range_succ]
  have hlit2 : scriptTBar_L2606_literal gA gB Wbar 4 2 = (1 / 16 : ℂ) := by
    rw [scriptTBar_L2606_literal_apply, hh2, hh4, hj_le 2 (by omega), hgA_dot, hgA_norm]
    simp [Wbar, Finset.sum_Icc_succ_top, Finset.sum_range_succ]
  have hlit3 : scriptTBar_L2606_literal gA gB Wbar 4 3 = 0 := by
    rw [scriptTBar_L2606_literal_apply, hh2, hh4, hj_ge 3 (by omega), hgA_dot, hgA_norm]
    simp [Wbar, Finset.sum_Icc_succ_top, Finset.sum_range_succ]
  have hlit4 : scriptTBar_L2606_literal gA gB Wbar 4 4 = (1 / 16 : ℂ) := by
    rw [scriptTBar_L2606_literal_apply, hh2, hh4, hj_ge 4 (by omega), hgA_dot, hgA_norm]
    simp [Wbar, Finset.sum_Icc_succ_top, Finset.sum_range_succ]
  have hrep2 : scriptTBarArb gA gB Wbar 4 2 = (1 / 4 : ℂ) := by
    rw [scriptTBarArb_apply, gradSqMulEnv_apply, hgA_dot, hgA_norm]
    simp only [wConvBarArb_apply, harmonicProdEnv_apply]
    simp [Wbar, Finset.sum_Icc_succ_top, Finset.sum_range_succ]; norm_num
  have hlit_sum : harmonicSum 4 (scriptTBar_L2606_literal gA gB Wbar 4) Ξ = (1 / 4 : ℝ) := by
    rw [harmonicSum_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Ξ, one_pow, mul_one,
      hlit0, hlit1, hlit2, hlit3, hlit4]; norm_num
  have htrue : hosScriptT (fun k ↦ harmonicSum k (Wbar k) Ξ)
      (∑ l : Fin 2, (gB l * Ξ).re ^ 2)
      (∑ l : Fin 2, (gA l * Ξ).re ^ 2) 4 = (1 / 2 : ℝ) := by
    rw [hosScriptT_four, Fin.sum_univ_two]
    simp [harmonicSum_apply, Finset.sum_range_succ, Wbar, gA, Ξ]
  exact ⟨hlit2, hrep2, hlit_sum, htrue⟩
end
end Papers.arxiv_2303_09276
