module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Humberto C. F. Lemos, Emmanuel Pereira,
   "Heat Current Properties of a Rotor Chain Type Model with Next-Nearest-Neighbor
   Interactions", arXiv:2309.03328 (v1), https://arxiv.org/abs/2309.03328. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03328.EnergyBalance
public import Papers.arxiv_2309_03328.Model
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hamiltonian Derivatives, Boundary Cross-Term Vanishing, and Dimensionless Units (Appendix A)

Formalizes coordinate partial derivatives of `hamiltonian`, the Eq. (3b) `-\partial H/\partial p_j`
erratum, vanishing of the Eq. (26) initial boundary cross-term `⟨Ω(φ(t)) F(0)⟩₀ = 0`, and Appendix A
(`app:dimless`): dimensionless rescalings, `(A1)` NNN Hamiltonian expansion, `(A2b)` `μ ≠ ν` typo
disproof, `(A6)`–`(A7)` scaling identities, `(A9)` Brownian time-rescaling and dimensionless
`IsRotorLangevinSolution` invariance, `(A8)` NN-index typo disproof, and an `N = 3` witness.
-/

namespace Papers.arxiv_2309_03328

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

public section

/-! ### 1. Hamiltonian Partial Derivatives and Eq. (3b) Erratum -/

section HamiltonianDerivatives

private lemma hasDerivAt_pairPotential_self {N : ℕ} (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    (j l : Fin N) (x : ℝ) :
    HasDerivAt (fun r : ℝ ↦ pairPotential lam κ j l r) (pairForce lam κ j l x) x := by
  have h1 : HasDerivAt (fun r : ℝ ↦ Real.cos (κ * r)) (-Real.sin (κ * x) * (κ * 1)) x :=
    (Real.hasDerivAt_cos (κ * x)).comp x ((hasDerivAt_id x).const_mul κ)
  have h2 : HasDerivAt (fun r : ℝ ↦ 1 - Real.cos (κ * r)) (0 - (-Real.sin (κ * x) * (κ * 1))) x :=
    (hasDerivAt_const x (1 : ℝ)).sub h1
  convert h2.const_mul (lam j l) using 1
  · ext r; exact pairPotential_apply lam κ j l r
  · rw [pairForce_apply]; ring

/-- Partial derivative of `hamiltonian m M lam κ · p` with respect to position `q j`, assuming
symmetric couplings `lam i l = lam l i`. -/
theorem hasDerivAt_hamiltonian_posCoord {N : ℕ} (m M : Fin N → ℝ)
    {lam : Fin N → Fin N → ℝ} (hlam : ∀ j l, lam j l = lam l j)
    (κ : ℝ) (q p : Fin N → ℝ) (j : Fin N) :
    HasDerivAt (fun x : ℝ ↦ hamiltonian m M lam κ (Function.update q j x) p)
      (M j * q j + ∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (q j - q l)) (q j) := by
  have hfn : (fun x : ℝ ↦ hamiltonian m M lam κ (Function.update q j x) p) =
      fun x ↦ ∑ i : Fin N, (p i ^ 2 / (2 * m i) + M i * Function.update q j x i ^ 2 / 2 +
        (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase i,
          pairPotential lam κ i l (Function.update q j x i - Function.update q j x l)) := by
    ext x; simp [hamiltonian_apply]
  rw [hfn]
  let d (i : Fin N) : ℝ := (if i = j then M j * q j else 0) + (1 / 2 : ℝ) *
    (if i = j then ∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (q j - q l)
      else pairForce lam κ j i (q j - q i))
  have hsum_d : ∑ i : Fin N, d i =
      M j * q j + ∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (q j - q l) := by
    simp only [d, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum]
    have hsplit : ∑ i : Fin N, (if i = j then ∑ l ∈ Finset.univ.erase j,
          pairForce lam κ j l (q j - q l) else pairForce lam κ j i (q j - q i)) =
        (∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (q j - q l)) +
          ∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (q j - q l) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hi).1
    rw [hsplit]; ring
  rw [← hsum_d]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hpin : HasDerivAt (fun x : ℝ ↦ p i ^ 2 / (2 * m i) + M i * Function.update q j x i ^ 2 / 2)
      (if i = j then M j * q j else 0) (q j) := by
    by_cases hij : i = j
    · subst hij
      rw [show (fun x : ℝ ↦ p i ^ 2 / (2 * m i) + M i * Function.update q i x i ^ 2 / 2) =
          fun x ↦ p i ^ 2 / (2 * m i) + M i * x ^ 2 / 2 from funext fun x ↦ by simp,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hd : HasDerivAt (fun x : ℝ ↦ M i * x ^ 2 / 2) (M i * q i) (q i) :=
        (((hasDerivAt_pow 2 (q i)).const_mul (M i)).div_const 2).congr_deriv
          (by simp only [Nat.cast_ofNat]; ring)
      exact ((hasDerivAt_const (q i) (p i ^ 2 / (2 * m i))).add hd).congr_deriv (by ring)
    · rw [show (fun x : ℝ ↦ p i ^ 2 / (2 * m i) + M i * Function.update q j x i ^ 2 / 2) =
          fun _ ↦ p i ^ 2 / (2 * m i) + M i * q i ^ 2 / 2 from funext fun x ↦ by simp [hij],
        ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      exact hasDerivAt_const _ _
  refine hpin.add (HasDerivAt.const_mul (1 / 2 : ℝ) ?_)
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    refine HasDerivAt.fun_sum fun l hl ↦ ?_
    have hlj : l ≠ i := (Finset.mem_erase.mp hl).1
    rw [show (fun x : ℝ ↦ pairPotential lam κ i l
          (Function.update q i x i - Function.update q i x l)) =
        fun x ↦ pairPotential lam κ i l (x - q l) from funext fun x ↦ by simp [hlj]]
    exact ((hasDerivAt_pairPotential_self lam κ i l (q i - q l)).comp (q i)
      ((hasDerivAt_id (q i)).sub_const (q l))).congr_deriv (by ring)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    rw [show (fun x : ℝ ↦ ∑ l ∈ Finset.univ.erase i,
          pairPotential lam κ i l (Function.update q j x i - Function.update q j x l)) =
        fun x ↦ pairPotential lam κ i j (q i - x) +
          ∑ l ∈ (Finset.univ.erase i).erase j, pairPotential lam κ i l (q i - q l) from by
      ext x
      rw [← Finset.add_sum_erase _ _ hj_mem, Function.update_of_ne hij, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]]
    have hd0 := (hasDerivAt_pairPotential_self lam κ i j (q i - q j)).comp (q j)
      ((hasDerivAt_const (q j) (q i)).sub (hasDerivAt_id (q j)))
    refine (hd0.add (hasDerivAt_const (q j) _)).congr_deriv ?_
    rw [pairForce_sub_symm (hlam i j) κ q]; ring

/-- Partial derivative of `hamiltonian m M lam κ q ·` with respect to momentum `p j`. -/
theorem hasDerivAt_hamiltonian_momCoord {N : ℕ} (m M : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (q p : Fin N → ℝ) (j : Fin N) (hm : m j ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ hamiltonian m M lam κ q (Function.update p j x)) (p j / m j) (p j) := by
  rw [show (fun x : ℝ ↦ hamiltonian m M lam κ q (Function.update p j x)) =
      fun x ↦ ∑ i : Fin N, (Function.update p j x i ^ 2 / (2 * m i) + M i * q i ^ 2 / 2 +
        (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase i, pairPotential lam κ i l (q i - q l)) from
    funext fun x ↦ by simp [hamiltonian_apply]]
  rw [← show ∑ i : Fin N, (if i = j then p j / m j else 0) = p j / m j by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [show (fun x : ℝ ↦ Function.update p i x i ^ 2 / (2 * m i) + M i * q i ^ 2 / 2 +
          (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase i, pairPotential lam κ i l (q i - q l)) =
        fun x ↦ x ^ 2 / (2 * m i) + (M i * q i ^ 2 / 2 + (1 / 2 : ℝ) *
          ∑ l ∈ Finset.univ.erase i, pairPotential lam κ i l (q i - q l)) from
      funext fun x ↦ by simp only [Function.update_self]; ring,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    refine (((hasDerivAt_pow 2 (p i)).div_const (2 * m i)).add
      (hasDerivAt_const (p i) _)).congr_deriv ?_
    field_simp [hm]; ring
  · rw [show (fun x : ℝ ↦ Function.update p j x i ^ 2 / (2 * m i) + M i * q i ^ 2 / 2 +
          (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase i, pairPotential lam κ i l (q i - q l)) =
        fun _ ↦ p i ^ 2 / (2 * m i) + M i * q i ^ 2 / 2 + (1 / 2 : ℝ) *
          ∑ l ∈ Finset.univ.erase i, pairPotential lam κ i l (q i - q l) from
      funext fun x ↦ by simp [hij],
      ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    exact hasDerivAt_const _ _

/-- **Erratum #1 (Eq. (3b), `2023-09-06.tex:108`)**: on a non-degenerate `N = 2` chain,
`-\partial \mathcal{H}/\partial p_0` differs from `-\partial \mathcal{H}/\partial q_0`. -/
theorem not_partial_p_eq_partial_q_eq3b :
    let m : Fin 2 → ℝ := ![1, 2];
    let M : Fin 2 → ℝ := ![2, 1];
    let lam : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]];
    let κ : ℝ := 1;
    let q : Fin 2 → ℝ := ![1, 0];
    let p : Fin 2 → ℝ := ![2, 1];
    -(p 0 / m 0) ≠
      -M 0 * q 0 - ∑ l ∈ Finset.univ.erase 0, pairForce lam κ 0 l (q 0 - q l) := by
  intro m M lam κ q p h_eq
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [he0, Finset.sum_singleton] at h_eq
  simp only [m, M, lam, κ, q, p, Matrix.cons_val_zero, Matrix.cons_val_one, pairForce_apply,
    sub_zero, mul_one, one_mul, div_one] at h_eq
  have hsin : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  linarith

end HamiltonianDerivatives

/-! ### 2. Eq. (26) Initial Boundary Cross-Term Vanishing -/

section BoundaryCrossTerm

/-- Vanishing of `girsanovBoundaryF` at `φ₀ = 0`, yielding `⟨Ω(φ(t)) F(0)⟩₀ = 0`
(`2023-09-06.tex:286`). -/
theorem girsanovBoundaryF_zero_init_eq_zero {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (m ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N)
    (φ : ℝ≥0 → Ω → PhaseSpace N) (t : ℝ≥0) :
    girsanovBoundaryF m ζ T lam κ 0 = 0 ∧
      ∫ ω, bulkObservableOmega m lam κ α (φ t ω) * girsanovBoundaryF m ζ T lam κ 0 ∂P = 0 := by
  have hF0 : girsanovBoundaryF m ζ T lam κ 0 = 0 := by
    simp [girsanovBoundaryF_apply, momCoord_apply]
  exact ⟨hF0, by simp⟩

/-- When `φ 0 =ᵐ[P] 0`, the cross-term expectation `⟨Ω(φ(t)) F(φ(0))⟩₀` vanishes. -/
theorem integral_bulkObservableOmega_mul_girsanovBoundaryF_zero_ae
    {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (m ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N)
    {φ : ℝ≥0 → Ω → PhaseSpace N} (hφ0 : φ 0 =ᵐ[P] 0) (t : ℝ≥0) :
    ∫ ω, bulkObservableOmega m lam κ α (φ t ω) * girsanovBoundaryF m ζ T lam κ (φ 0 ω) ∂P = 0 := by
  have h0 : (fun ω ↦ bulkObservableOmega m lam κ α (φ t ω) *
      girsanovBoundaryF m ζ T lam κ (φ 0 ω)) =ᵐ[P] fun _ ↦ 0 := by
    filter_upwards [hφ0] with ω hω; simp [hω, girsanovBoundaryF_apply, momCoord_apply]
  rw [integral_congr_ae h0, integral_zero]

end BoundaryCrossTerm

/-! ### 3. Appendix A: Dimensionless Rescalings, (A1)–(A2b), and (A6)–(A7) -/

section DimensionlessDefs

/-- Dimensionless position coordinate `q̂_j = √(m₁ ω² / λ₀) q_j` (Eq. `(A3)`). -/
noncomputable def dimlessPos {N : ℕ} (m₁ ω lam₀ : ℝ) (q : Fin N → ℝ) (j : Fin N) : ℝ :=
  Real.sqrt (m₁ * ω ^ 2 / lam₀) * q j
theorem dimlessPos_def {N : ℕ} :
    (@dimlessPos N) = fun m₁ ω lam₀ q j ↦ Real.sqrt (m₁ * ω ^ 2 / lam₀) * q j := by rfl
@[simp] theorem dimlessPos_apply {N : ℕ} (m₁ ω lam₀ : ℝ) (q : Fin N → ℝ) (j : Fin N) :
    dimlessPos m₁ ω lam₀ q j = Real.sqrt (m₁ * ω ^ 2 / lam₀) * q j := by rfl

/-- Dimensionless momentum coordinate `p̂_j = p_j / √(m₁ λ₀)` (Eq. `(A5)`). -/
noncomputable def dimlessMom {N : ℕ} (m₁ lam₀ : ℝ) (p : Fin N → ℝ) (j : Fin N) : ℝ :=
  (1 / Real.sqrt (m₁ * lam₀)) * p j
theorem dimlessMom_def {N : ℕ} :
    (@dimlessMom N) = fun m₁ lam₀ p j ↦ (1 / Real.sqrt (m₁ * lam₀)) * p j := by rfl
@[simp] theorem dimlessMom_apply {N : ℕ} (m₁ lam₀ : ℝ) (p : Fin N → ℝ) (j : Fin N) :
    dimlessMom m₁ lam₀ p j = (1 / Real.sqrt (m₁ * lam₀)) * p j := by rfl

/-- Dimensionless mass `m̂_j = m_j / m₁` (Eq. `(A4)`). -/
noncomputable def dimlessMass {N : ℕ} (m₁ : ℝ) (m : Fin N → ℝ) (j : Fin N) : ℝ := m j / m₁
theorem dimlessMass_def {N : ℕ} : (@dimlessMass N) = fun m₁ m j ↦ m j / m₁ := by rfl
@[simp] theorem dimlessMass_apply {N : ℕ} (m₁ : ℝ) (m : Fin N → ℝ) (j : Fin N) :
    dimlessMass m₁ m j = m j / m₁ := by rfl

/-- When `m₁ = m 0 ≠ 0`, the reference site dimensionless mass satisfies `m̂_0 = 1`. -/
theorem dimlessMass_zero_eq_one {N : ℕ} [NeZero N] {m₁ : ℝ} {m : Fin N → ℝ}
    (hm0 : m 0 = m₁) (hm1 : m₁ ≠ 0) : dimlessMass m₁ m 0 = 1 := by
  rw [dimlessMass_apply, hm0, div_self hm1]

/-- Dimensionless wavenumber `κ̂ = √(λ₀ / (m₁ ω²)) κ`. -/
noncomputable def dimlessKappa (m₁ ω lam₀ κ : ℝ) : ℝ := Real.sqrt (lam₀ / (m₁ * ω ^ 2)) * κ
theorem dimlessKappa_def :
    dimlessKappa = fun m₁ ω lam₀ κ ↦ Real.sqrt (lam₀ / (m₁ * ω ^ 2)) * κ := by rfl
@[simp] theorem dimlessKappa_apply (m₁ ω lam₀ κ : ℝ) :
    dimlessKappa m₁ ω lam₀ κ = Real.sqrt (lam₀ / (m₁ * ω ^ 2)) * κ := by rfl

/-- Dimensionless pair coupling `λ̂_{j,l} = λ_{j,l} / λ₀`. -/
noncomputable def dimlessCoupling {N : ℕ} (lam₀ : ℝ) (lam : Fin N → Fin N → ℝ) (j l : Fin N) : ℝ :=
  lam j l / lam₀
theorem dimlessCoupling_def {N : ℕ} :
    (@dimlessCoupling N) = fun lam₀ lam j l ↦ lam j l / lam₀ := by rfl
@[simp] theorem dimlessCoupling_apply {N : ℕ} (lam₀ : ℝ) (lam : Fin N → Fin N → ℝ)
    (j l : Fin N) : dimlessCoupling lam₀ lam j l = lam j l / lam₀ := by rfl

/-- Dimensionless damping constant `ζ̂_j = ζ_j / ω`. -/
noncomputable def dimlessDamping {N : ℕ} (ω : ℝ) (ζ : Fin N → ℝ) (j : Fin N) : ℝ := ζ j / ω
theorem dimlessDamping_def {N : ℕ} : (@dimlessDamping N) = fun ω ζ j ↦ ζ j / ω := by rfl
@[simp] theorem dimlessDamping_apply {N : ℕ} (ω : ℝ) (ζ : Fin N → ℝ) (j : Fin N) :
    dimlessDamping ω ζ j = ζ j / ω := by rfl

/-- Dimensionless temperature `T̂_j = T_j / λ₀`. -/
noncomputable def dimlessTemp {N : ℕ} (lam₀ : ℝ) (T : Fin N → ℝ) (j : Fin N) : ℝ := T j / lam₀
theorem dimlessTemp_def {N : ℕ} : (@dimlessTemp N) = fun lam₀ T j ↦ T j / lam₀ := by rfl
@[simp] theorem dimlessTemp_apply {N : ℕ} (lam₀ : ℝ) (T : Fin N → ℝ) (j : Fin N) :
    dimlessTemp lam₀ T j = T j / lam₀ := by rfl

end DimensionlessDefs

section AppendixAlgebra

private lemma sum_offdiag_dist_eq {N : ℕ} (d : ℕ) (hd : 1 ≤ d) (g : Fin N → Fin N → ℝ)
    (hg : ∀ j l, g j l = g l j) :
    (1 / 2 : ℝ) * ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
        (if Int.natAbs ((j : ℤ) - l) = d then g j l else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 + d < N),
        g j ⟨(j.1 + d) % N, Nat.mod_lt _ (Fin.pos j)⟩ := by
  have hsplit : ∀ j : Fin N,
      ∑ l ∈ Finset.univ.erase j, (if Int.natAbs ((j : ℤ) - l) = d then g j l else 0) =
        (∑ l ∈ Finset.univ.filter (· < j), (if l.1 + d = j.1 then g j l else 0)) +
        (∑ l ∈ Finset.univ.filter (j < ·), (if j.1 + d = l.1 then g j l else 0)) := by
    intro j
    have hdisj : Disjoint (Finset.univ.filter (· < j)) (Finset.univ.filter (j < ·)) :=
      Finset.disjoint_filter.mpr fun l _ h1 h2 ↦ lt_asymm h1 h2
    have hunion : Finset.univ.erase j =
        Finset.univ.filter (· < j) ∪ Finset.univ.filter (j < ·) := by
      ext l
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and]
      exact ne_iff_lt_or_gt
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlj : l < j := (Finset.mem_filter.mp hl).2
      congr 1; exact propext (by omega)
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hjl : j < l := (Finset.mem_filter.mp hl).2
      congr 1; exact propext (by omega)
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsymm :
      (∑ j : Fin N, ∑ l ∈ Finset.univ.filter (· < j), (if l.1 + d = j.1 then g j l else 0)) =
        ∑ j : Fin N, ∑ l ∈ Finset.univ.filter (j < ·), (if j.1 + d = l.1 then g j l else 0) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hjl : j < l <;> by_cases hadd : j.1 + d = l.1
    · simp [hjl, hadd, hg j l]
    · simp [hjl, hadd]
    · exfalso; omega
    · simp [hjl]
  rw [hsymm, ← two_mul, ← mul_assoc, one_div_mul_cancel (by norm_num), one_mul]
  have hrhs_term : ∀ j : Fin N,
      (∑ l ∈ Finset.univ.filter (j < ·), (if j.1 + d = l.1 then g j l else 0)) =
        if j.1 + d < N then g j ⟨(j.1 + d) % N, Nat.mod_lt _ (Fin.pos j)⟩ else 0 := by
    intro j
    by_cases hjN : j.1 + d < N
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjN h]
      let l₀ : Fin N := ⟨(j.1 + d) % N, Nat.mod_lt _ (Fin.pos j)⟩
      have hl₀_val : l₀.1 = j.1 + d := Nat.mod_eq_of_lt hjN
      have hl₀_mem : l₀ ∈ Finset.univ.filter (j < ·) := by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, show j.1 < l₀.1 by omega⟩
      rw [Finset.sum_eq_single_of_mem l₀ hl₀_mem]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd hl₀_val.symm h
      · intro l _ hne
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega)) hne
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjN]
      refine Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ l.2) hjN
  simp_rw [hrhs_term, Finset.sum_filter]

/-- **Eq. `(A1)` (`2023-09-06.tex:545`)**: expansion of the NNN rotor-chain Hamiltonian into
single-site, nearest-neighbor `(j, j+1)`, and next-nearest-neighbor `(j, j+2)` sums. -/
theorem hamiltonian_nnn_sum_eq {N : ℕ} (m : Fin N → ℝ) (m₁ ω lam₁ ν κ : ℝ)
    (q p : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (hlam : ∀ j l : Fin N, lam j l =
      if Int.natAbs ((j : ℤ) - l) = 1 then lam₁
      else if Int.natAbs ((j : ℤ) - l) = 2 then ν else 0) :
    hamiltonian m (fun _ ↦ m₁ * ω ^ 2) lam κ q p =
      ∑ j : Fin N, (p j ^ 2 / (2 * m j) + (1 / 2 : ℝ) * m₁ * ω ^ 2 * q j ^ 2) +
        lam₁ * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 + 1 < N),
          (1 - Real.cos (κ * (q j - q ⟨(j.1 + 1) % N, Nat.mod_lt _ (Fin.pos j)⟩))) +
        ν * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 + 2 < N),
          (1 - Real.cos (κ * (q j - q ⟨(j.1 + 2) % N, Nat.mod_lt _ (Fin.pos j)⟩))) := by
  let g (j l : Fin N) : ℝ := 1 - Real.cos (κ * (q j - q l))
  have hg : ∀ j l, g j l = g l j := fun j l ↦ by
    simp only [g]; rw [show κ * (q j - q l) = -(κ * (q l - q j)) by ring, Real.cos_neg]
  have hham : hamiltonian m (fun _ ↦ m₁ * ω ^ 2) lam κ q p =
      (∑ j : Fin N, (p j ^ 2 / (2 * m j) + (1 / 2 : ℝ) * m₁ * ω ^ 2 * q j ^ 2)) +
      lam₁ * ((1 / 2 : ℝ) * ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
        (if Int.natAbs ((j : ℤ) - l) = 1 then g j l else 0)) +
      ν * ((1 / 2 : ℝ) * ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
        (if Int.natAbs ((j : ℤ) - l) = 2 then g j l else 0)) := by
    simp only [hamiltonian_apply, pairPotential_apply]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsite : (∑ j : Fin N, (p j ^ 2 / (2 * m j) + m₁ * ω ^ 2 * q j ^ 2 / 2)) =
        ∑ j : Fin N, (p j ^ 2 / (2 * m j) + (1 / 2 : ℝ) * m₁ * ω ^ 2 * q j ^ 2) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    have hsite2 : (∑ j : Fin N, p j ^ 2 / (2 * m j)) + (∑ j : Fin N, m₁ * ω ^ 2 * q j ^ 2 / 2) =
        ∑ j : Fin N, (p j ^ 2 / (2 * m j) + (1 / 2 : ℝ) * m₁ * ω ^ 2 * q j ^ 2) := by
      rw [← Finset.sum_add_distrib]; exact hsite
    have hpair :
        (∑ j : Fin N, ∑ l ∈ Finset.univ.erase j, lam j l * g j l) =
          lam₁ * (∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
            (if Int.natAbs ((j : ℤ) - l) = 1 then g j l else 0)) +
          ν * (∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
            (if Int.natAbs ((j : ℤ) - l) = 2 then g j l else 0)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hlam j l]
      by_cases h1 : Int.natAbs ((j : ℤ) - l) = 1
      · simp [h1]
      · by_cases h2 : Int.natAbs ((j : ℤ) - l) = 2
        · simp [h2]
        · simp [h1, h2]
    rw [hsite2, show (∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      lam j l * (1 - Real.cos (κ * (q j - q l)))) = _ from hpair]
    ring
  rw [hham, sum_offdiag_dist_eq 1 (le_refl 1) g hg, sum_offdiag_dist_eq 2 (by norm_num) g hg]

/-- **Erratum in Eq. `(A2b)` (`2023-09-06.tex:555`)**: the printed `(-μ κ)` NNN prefactor
disagrees with `-\partial \mathcal{H}/\partial q_0` for `μ ≠ ν` on an `N = 3` chain. -/
theorem not_eq_rot_dynp_mu_typo {μ ν : ℝ} (hμν : μ ≠ ν) :
    let m₁ : ℝ := 1; let ω : ℝ := 1; let lam₁ : ℝ := 1; let κ : ℝ := 1;
    let q : Fin 3 → ℝ := ![1, 0, 0];
    let lam : Fin 3 → Fin 3 → ℝ := fun j l ↦
      if Int.natAbs ((j : ℤ) - l) = 1 then lam₁
      else if Int.natAbs ((j : ℤ) - l) = 2 then ν else 0;
    -m₁ * ω ^ 2 * q 0 - lam₁ * κ * Real.sin (κ * (q 0 - q 1)) +
        (-μ * κ) * Real.sin (κ * (q 0 - q 2)) ≠
      -(m₁ * ω ^ 2) * q 0 -
        ∑ l ∈ Finset.univ.erase 0, pairForce lam κ 0 l (q 0 - q l) := by
  intro m₁ ω lam₁ κ q lam h_eq
  have he0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  rw [he0, Finset.sum_pair (by decide)] at h_eq
  have hl1 : lam 0 1 = 1 := by simp [lam, lam₁]
  have hl2 : lam 0 2 = ν := by simp [lam]
  have hq0 : q 0 = 1 := rfl
  have hq1 : q 1 = 0 := rfl
  have hq2 : q 2 = 0 := rfl
  simp only [pairForce_apply, hl1, hl2, hq0, hq1, hq2] at h_eq
  have hsin : Real.sin 1 ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne'
  norm_num [m₁, ω, lam₁, κ] at h_eq
  have hmul : (μ - ν) * Real.sin 1 = 0 := by linarith
  exact hμν (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hsin))

private lemma dimlessKappa_mul_dimlessPos_sub {N : ℕ} {m₁ ω lam₀ : ℝ}
    (hm₁ : 0 < m₁) (hω : 0 < ω) (hlam₀ : 0 < lam₀) (κ : ℝ) (q : Fin N → ℝ) (j l : Fin N) :
    dimlessKappa m₁ ω lam₀ κ * (dimlessPos m₁ ω lam₀ q j - dimlessPos m₁ ω lam₀ q l) =
      κ * (q j - q l) := by
  simp only [dimlessKappa_apply, dimlessPos_apply]
  have hprod : Real.sqrt (lam₀ / (m₁ * ω ^ 2)) * Real.sqrt (m₁ * ω ^ 2 / lam₀) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show lam₀ / (m₁ * ω ^ 2) * (m₁ * ω ^ 2 / lam₀) = 1 by field_simp [hm₁.ne', hω.ne', hlam₀.ne'],
      Real.sqrt_one]
  calc
    Real.sqrt (lam₀ / (m₁ * ω ^ 2)) * κ *
        (Real.sqrt (m₁ * ω ^ 2 / lam₀) * q j - Real.sqrt (m₁ * ω ^ 2 / lam₀) * q l)
      = (Real.sqrt (lam₀ / (m₁ * ω ^ 2)) * Real.sqrt (m₁ * ω ^ 2 / lam₀)) * (κ * (q j - q l)) := by
        ring
    _ = κ * (q j - q l) := by rw [hprod, one_mul]

/-- **Eq. `(A6)` (`eq:dimless_H`)**: `H = λ₀ Ĥ` under the Appendix A dimensionless rescaling. -/
theorem hamiltonian_dimless_eq {N : ℕ} {m₁ ω lam₀ : ℝ}
    (hm₁ : 0 < m₁) (hω : 0 < ω) (hlam₀ : 0 < lam₀)
    (m : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (κ : ℝ) (q p : Fin N → ℝ) :
    hamiltonian m (fun _ ↦ m₁ * ω ^ 2) lam κ q p =
      lam₀ * hamiltonian (dimlessMass m₁ m) (fun _ ↦ 1) (dimlessCoupling lam₀ lam)
        (dimlessKappa m₁ ω lam₀ κ) (dimlessPos m₁ ω lam₀ q) (dimlessMom m₁ lam₀ p) := by
  rw [hamiltonian_apply, hamiltonian_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hkin : lam₀ * (dimlessMom m₁ lam₀ p j ^ 2 / (2 * dimlessMass m₁ m j)) =
      p j ^ 2 / (2 * m j) := by
    rw [dimlessMom_apply, dimlessMass_apply, mul_pow, one_div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hm₁.ne', hlam₀.ne']
  have hpin : lam₀ * (1 * dimlessPos m₁ ω lam₀ q j ^ 2 / 2) = m₁ * ω ^ 2 * q j ^ 2 / 2 := by
    rw [dimlessPos_apply, one_mul, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hlam₀.ne']
  have hpair : lam₀ * ((1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j,
        pairPotential (dimlessCoupling lam₀ lam) (dimlessKappa m₁ ω lam₀ κ) j l
          (dimlessPos m₁ ω lam₀ q j - dimlessPos m₁ ω lam₀ q l)) =
      (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j, pairPotential lam κ j l (q j - q l) := by
    rw [← mul_assoc, mul_comm lam₀ (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [pairPotential_apply, pairPotential_apply, dimlessCoupling_apply,
      dimlessKappa_mul_dimlessPos_sub hm₁ hω hlam₀]
    field_simp [hlam₀.ne']
  rw [mul_add, mul_add, hkin, hpin, hpair]

private lemma sqrt_ratio_id {m₁ ω lam₀ : ℝ} (hm₁ : 0 < m₁) (hω : 0 < ω) :
    Real.sqrt (m₁ * ω ^ 2 / lam₀) = ω * (m₁ / Real.sqrt (m₁ * lam₀)) := by
  rw [show m₁ * ω ^ 2 / lam₀ = ω ^ 2 * (m₁ / lam₀) by ring, Real.sqrt_mul (sq_nonneg ω),
    Real.sqrt_sq hω.le, Real.sqrt_div hm₁.le, Real.sqrt_mul hm₁.le]
  have hsq : Real.sqrt m₁ * Real.sqrt m₁ = m₁ := Real.mul_self_sqrt hm₁.le
  calc ω * (Real.sqrt m₁ / Real.sqrt lam₀)
      = ω * ((Real.sqrt m₁ * Real.sqrt m₁) / (Real.sqrt m₁ * Real.sqrt lam₀)) := by
        rw [mul_div_mul_left _ _ (Real.sqrt_pos.mpr hm₁).ne']
    _ = ω * (m₁ / (Real.sqrt m₁ * Real.sqrt lam₀)) := by rw [hsq]

/-- **Eq. `(A7)` position drift scaling**: `√(m₁ ω² / λ₀) (p_j / m_j) = ω (p̂_j / m̂_j)`. -/
theorem dimlessPos_deriv_factor {N : ℕ} {m₁ ω lam₀ : ℝ}
    (hm₁ : 0 < m₁) (hω : 0 < ω) (_hlam₀ : 0 < lam₀) (m p : Fin N → ℝ) (j : Fin N) :
    Real.sqrt (m₁ * ω ^ 2 / lam₀) * (p j / m j) =
      ω * (dimlessMom m₁ lam₀ p j / dimlessMass m₁ m j) := by
  rw [dimlessMom_apply, dimlessMass_apply, sqrt_ratio_id hm₁ hω]
  field_simp [Real.sqrt_pos.mpr (mul_pos hm₁ _hlam₀), hm₁.ne']

/-- **Eq. `(A7)` momentum drift scaling**:
`(1 / √(m₁ λ₀)) (-m₁ ω² q_j - ∑_{l≠j} U'^{(2)}_{j,l} - ζ_j p_j) =
ω (-q̂_j - ∑_{l≠j} Û'^{(2)}_{j,l} - ζ̂_j p̂_j)`. -/
theorem dimlessMom_drift_eq {N : ℕ} {m₁ ω lam₀ : ℝ}
    (hm₁ : 0 < m₁) (hω : 0 < ω) (hlam₀ : 0 < lam₀)
    (ζ : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (κ : ℝ) (q p : Fin N → ℝ) (j : Fin N) :
    (1 / Real.sqrt (m₁ * lam₀)) * (-(m₁ * ω ^ 2) * q j -
        ∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (q j - q l) - ζ j * p j) =
      ω * (-dimlessPos m₁ ω lam₀ q j -
        ∑ l ∈ Finset.univ.erase j, pairForce (dimlessCoupling lam₀ lam)
          (dimlessKappa m₁ ω lam₀ κ) j l (dimlessPos m₁ ω lam₀ q j - dimlessPos m₁ ω lam₀ q l) -
        dimlessDamping ω ζ j * dimlessMom m₁ lam₀ p j) := by
  have hpin : (1 / Real.sqrt (m₁ * lam₀)) * (-(m₁ * ω ^ 2) * q j) =
      ω * (-dimlessPos m₁ ω lam₀ q j) := by
    rw [dimlessPos_apply, sqrt_ratio_id hm₁ hω]; ring
  have hforce : (1 / Real.sqrt (m₁ * lam₀)) *
        ∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (q j - q l) =
      ω * ∑ l ∈ Finset.univ.erase j, pairForce (dimlessCoupling lam₀ lam)
        (dimlessKappa m₁ ω lam₀ κ) j l (dimlessPos m₁ ω lam₀ q j - dimlessPos m₁ ω lam₀ q l) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [pairForce_apply, pairForce_apply, dimlessCoupling_apply,
      dimlessKappa_mul_dimlessPos_sub hm₁ hω hlam₀, dimlessKappa_apply]
    have hsq : ω * (Real.sqrt (lam₀ / (m₁ * ω ^ 2)) / lam₀) = 1 / Real.sqrt (m₁ * lam₀) := by
      rw [show lam₀ / (m₁ * ω ^ 2) = (1 / ω) ^ 2 * (lam₀ / m₁) by ring,
        Real.sqrt_mul (sq_nonneg (1 / ω)), Real.sqrt_sq (by positivity),
        Real.sqrt_div hlam₀.le, Real.sqrt_mul hm₁.le]
      have hlam_sq : Real.sqrt lam₀ * Real.sqrt lam₀ = lam₀ := Real.mul_self_sqrt hlam₀.le
      calc ω * (1 / ω * (Real.sqrt lam₀ / Real.sqrt m₁) / lam₀)
          = (ω * (1 / ω)) * (Real.sqrt lam₀ / (Real.sqrt m₁ * lam₀)) := by ring
        _ = 1 * (Real.sqrt lam₀ / (Real.sqrt m₁ * (Real.sqrt lam₀ * Real.sqrt lam₀))) := by
          rw [mul_one_div_cancel hω.ne', hlam_sq]
        _ = 1 / (Real.sqrt m₁ * Real.sqrt lam₀) := by
          rw [one_mul, ← mul_assoc, div_mul_cancel_right₀ (Real.sqrt_pos.mpr hlam₀).ne', one_div]
    calc (1 / Real.sqrt (m₁ * lam₀)) * (lam j l * κ * Real.sin (κ * (q j - q l)))
        = (ω * (Real.sqrt (lam₀ / (m₁ * ω ^ 2)) / lam₀)) *
          (lam j l * κ * Real.sin (κ * (q j - q l))) := by rw [hsq]
      _ = ω * (lam j l / lam₀ * (Real.sqrt (lam₀ / (m₁ * ω ^ 2)) * κ) *
          Real.sin (κ * (q j - q l))) := by ring
  have hdamp : (1 / Real.sqrt (m₁ * lam₀)) * (ζ j * p j) =
      ω * (dimlessDamping ω ζ j * dimlessMom m₁ lam₀ p j) := by
    rw [dimlessDamping_apply, dimlessMom_apply]; field_simp [hω.ne']
  calc (1 / Real.sqrt (m₁ * lam₀)) * (-(m₁ * ω ^ 2) * q j -
        ∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (q j - q l) - ζ j * p j)
      = (1 / Real.sqrt (m₁ * lam₀)) * (-(m₁ * ω ^ 2) * q j) - (1 / Real.sqrt (m₁ * lam₀)) *
          ∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (q j - q l) -
        (1 / Real.sqrt (m₁ * lam₀)) * (ζ j * p j) := by ring
    _ = _ := by rw [hpin, hforce, hdamp]; ring

/-- **Eq. `(A7)`–`(A9)` diffusion scaling**:
`(1 / √(m₁ λ₀)) √(2 m_j ζ_j T_j) = √ω √(2 m̂_j ζ̂_j T̂_j)`. -/
theorem dimlessMom_diff_eq {N : ℕ} {m₁ ω lam₀ : ℝ}
    (hm₁ : 0 < m₁) (hω : 0 < ω) (hlam₀ : 0 < lam₀) (m ζ T : Fin N → ℝ) (j : Fin N) :
    (1 / Real.sqrt (m₁ * lam₀)) * Real.sqrt (2 * m j * ζ j * T j) =
      Real.sqrt ω * Real.sqrt (2 * dimlessMass m₁ m j * dimlessDamping ω ζ j *
        dimlessTemp lam₀ T j) := by
  simp only [dimlessMass_apply, dimlessDamping_apply, dimlessTemp_apply]
  rw [show 1 / Real.sqrt (m₁ * lam₀) = Real.sqrt (1 / (m₁ * lam₀)) by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one],
    ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul hω.le]
  congr 1; field_simp [hm₁.ne', hω.ne', hlam₀.ne']

end AppendixAlgebra

/-! ### 4. Brownian Time-Rescaling and Dimensionless Langevin Dynamics (Eq. `(A9)`) -/

section BrownianRescaling

/-- Time-rescaled filtration `ℱ̂_τ := ℱ_{τ / ω}` for dimensionless time `τ = ω t`. -/
noncomputable def rescaledFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ω : ℝ≥0) (_hω : 0 < ω) (ℱ : Filtration ℝ≥0 mΩ) : Filtration ℝ≥0 mΩ where
  seq τ := ℱ (τ / ω)
  mono' _ _ h := ℱ.mono (div_le_div_of_nonneg_right h (by positivity))
  le' τ := ℱ.le (τ / ω)

theorem rescaledFiltration_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (ω : ℝ≥0) (hω : 0 < ω)
    (ℱ : Filtration ℝ≥0 mΩ) (τ : ℝ≥0) : rescaledFiltration ω hω ℱ τ = ℱ (τ / ω) := by rfl

@[simp] theorem rescaledFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (ω : ℝ≥0)
    (hω : 0 < ω) (ℱ : Filtration ℝ≥0 mΩ) (τ : ℝ≥0) :
    rescaledFiltration ω hω ℱ τ = ℱ (τ / ω) := by rfl

/-- Time-rescaled dimensionless Brownian motion `B̂(τ) = √ω B(τ / ω)` (Eq. `(A9)`). -/
noncomputable def rescaledBrownian {Ω : Type*} (ω : ℝ≥0) (W : ℝ≥0 → Ω → ℝ)
    (τ : ℝ≥0) (x : Ω) : ℝ :=
  Real.sqrt (ω : ℝ) * W (τ / ω) x
theorem rescaledBrownian_def {Ω : Type*} (ω : ℝ≥0) :
    (@rescaledBrownian Ω) ω = fun W τ x ↦ Real.sqrt (ω : ℝ) * W (τ / ω) x := by rfl
@[simp] theorem rescaledBrownian_apply {Ω : Type*} (ω : ℝ≥0) (W : ℝ≥0 → Ω → ℝ)
    (τ : ℝ≥0) (x : Ω) : rescaledBrownian ω W τ x = Real.sqrt (ω : ℝ) * W (τ / ω) x := by rfl

/-- Time-rescaling preserves `IsFilteredPreBrownianReal` under `rescaledFiltration`. -/
theorem isFilteredPreBrownianReal_rescaledBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) {ω : ℝ≥0} (hω : 0 < ω) :
    IsFilteredPreBrownianReal (rescaledFiltration ω hω ℱ) (rescaledBrownian ω W) P := by
  refine MeasureTheory.Adapted.isFilteredPreBrownianReal
    (fun τ ↦ (hW.adapted (τ / ω)).const_mul _) ?_ (fun s t hst ↦ ?_) (fun s t hst ↦ ?_)
  · filter_upwards [hW.eval_zero_ae_eq_zero] with x hx; simp [hx]
  · have hsub := hW.toIsPreBrownianReal.hasLaw_sub_of_le
      (div_le_div_of_nonneg_right hst (by positivity))
    have hmul := gaussianReal_const_mul hsub (Real.sqrt (ω : ℝ))
    have hvar : NNReal.mk ((Real.sqrt (ω : ℝ)) ^ 2) (sq_nonneg _) * (t / ω - s / ω) = t - s := by
      apply NNReal.coe_injective
      simp only [NNReal.coe_mul, NNReal.coe_mk, Real.sq_sqrt ω.coe_nonneg, NNReal.coe_sub hst,
        NNReal.coe_div, NNReal.coe_sub (div_le_div_of_nonneg_right hst (by positivity))]
      field_simp [hω.ne']
    rw [mul_zero, hvar] at hmul
    exact hmul.congr (.of_forall fun x ↦ by simp only [Pi.sub_apply, rescaledBrownian_apply]; ring)
  · refine indep_of_indep_of_le_left
      (hW.indep_sub (div_le_div_of_nonneg_right hst (by positivity))) ?_
    have heq : rescaledBrownian ω W t - rescaledBrownian ω W s =
        (fun r : ℝ ↦ Real.sqrt (ω : ℝ) * r) ∘ (W (t / ω) - W (s / ω)) := by
      ext x; simp only [Pi.sub_apply, Function.comp_apply, rescaledBrownian_apply]; ring
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_const.mul measurable_id).comap_le

/-- Almost-sure sample-path continuity transfers to `rescaledBrownian`. -/
theorem ae_continuous_rescaledBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (ω : ℝ≥0) : ∀ᵐ x ∂P, Continuous (fun τ ↦ rescaledBrownian ω W τ x) := by
  filter_upwards [hW_cont] with x hx
  exact continuous_const.mul (hx.comp (continuous_id.div_const ω))

private lemma measurable_rescaled_predictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {ω : ℝ≥0} (hω : 0 < ω) :
    @Measurable (ℝ≥0 × Ω) (ℝ≥0 × Ω) (rescaledFiltration ω hω ℱ).predictable ℱ.predictable
      (fun p ↦ (p.1 / ω, p.2)) := by
  rw [measurable_iff_comap_le]
  refine MeasurableSpace.comap_le_iff_le_map.2 <|
    measurableSpace_le_predictable_of_measurableSet ?_ ?_
  · intro A hA
    have hpre : (fun p : ℝ≥0 × Ω ↦ (p.1 / ω, p.2)) ⁻¹' ({(⊥ : ℝ≥0)} ×ˢ A) =
        {(⊥ : ℝ≥0)} ×ˢ A := by
      ext ⟨τ, x⟩; simp [div_eq_zero_iff, hω.ne']
    rw [MeasurableSpace.map_def, hpre]
    refine measurableSet_predictable_singleton_bot_prod ?_
    rw [rescaledFiltration_apply, NNReal.bot_eq_zero, zero_div]
    exact hA
  · intro i A hA
    have hpre : (fun p : ℝ≥0 × Ω ↦ (p.1 / ω, p.2)) ⁻¹' (Set.Ioi i ×ˢ A) = Set.Ioi (i * ω) ×ˢ A := by
      ext ⟨τ, x⟩; simp [lt_div_iff₀ hω]
    rw [MeasurableSpace.map_def, hpre]
    have hAi : MeasurableSet[rescaledFiltration ω hω ℱ (i * ω)] A := by
      rwa [rescaledFiltration_apply, mul_div_cancel_right₀ _ hω.ne']
    exact measurableSet_predictable_Ioi_prod hAi

private lemma timeMeasure_map_div {ω : ℝ≥0} (hω : 0 < ω) (τ : ℝ≥0) :
    Measure.map (· / ω) (timeMeasure τ) = ω • timeMeasure (τ / ω) := by
  ext s hs
  have hm_div : Measurable (fun x : ℝ≥0 ↦ x / ω) := measurable_id'.div_const ω
  rw [Measure.map_apply hm_div hs, FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul,
    timeMeasure_apply τ (hm_div hs), timeMeasure_apply (τ / ω) hs]
  have himg : ((↑) : ℝ≥0 → ℝ) '' ((· / ω) ⁻¹' s ∩ Set.Ioc 0 τ) =
      ((ω : ℝ)⁻¹ * ·) ⁻¹' (((↑) : ℝ≥0 → ℝ) '' (s ∩ Set.Ioc 0 (τ / ω))) := by
    ext r
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
    constructor
    · rintro ⟨t, ⟨hts, ht0, htτ⟩, rfl⟩
      refine ⟨t / ω, ⟨hts, div_pos ht0 hω, div_le_div_of_nonneg_right htτ (by positivity)⟩, ?_⟩
      simp only [NNReal.coe_div]; field_simp [hω.ne']
    · rintro ⟨u, ⟨hus, hu0, huτ⟩, hur⟩
      have hr0 : 0 ≤ r := nonneg_of_mul_nonneg_right (hur ▸ u.coe_nonneg) (inv_pos.mpr hω)
      let t : ℝ≥0 := ⟨r, hr0⟩
      have ht_eq : t / ω = u := NNReal.coe_injective (by
        change r / (ω : ℝ) = (u : ℝ)
        rw [div_eq_inv_mul, ← hur])
      refine ⟨t, ⟨ht_eq ▸ hus, ?_, ?_⟩, rfl⟩
      · have hpos : (0 : ℝ≥0) < t / ω := ht_eq ▸ hu0
        exact pos_of_mul_pos_left (by simpa [div_eq_mul_inv] using hpos) (by positivity)
      · have hle : t / ω ≤ τ / ω := ht_eq ▸ huτ
        exact (div_le_div_iff_of_pos_right hω).mp hle
  rw [himg, Real.volume_preimage_mul_left (inv_ne_zero (by exact_mod_cast hω.ne')),
    inv_inv, abs_of_pos (by exact_mod_cast hω : (0 : ℝ) < ω), ENNReal.ofReal_coe_nnreal]

private lemma brownianIntegrable_rescaled {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {ω : ℝ≥0} (hω : 0 < ω)
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    BrownianIntegrable (rescaledFiltration ω hω ℱ) P (fun τ x ↦ H (τ / ω) x) := by
  refine ⟨hH.isStronglyPredictable.comp_measurable (measurable_rescaled_predictable ℱ hω),
    fun τ ↦ ?_⟩
  have hΦ_meas : Measurable (Prod.map (fun x : ℝ≥0 ↦ x / ω) (id : Ω → Ω)) :=
    (measurable_id'.div_const ω).prodMap measurable_id
  have hmap : Measure.map (Prod.map (fun x : ℝ≥0 ↦ x / ω) (id : Ω → Ω)) ((timeMeasure τ).prod P) =
      ω • ((timeMeasure (τ / ω)).prod P) := by
    rw [← Measure.map_prod_map (timeMeasure τ) P (measurable_id'.div_const ω) measurable_id,
      Measure.map_id, timeMeasure_map_div hω τ, Measure.prod_smul_left]
  have hmem_orig : MemLp (Function.uncurry H) 2 ((timeMeasure (τ / ω)).prod P) := by
    simpa only [timeMeasure_def, NNReal.comap_volume_restrict_Ioc] using hH.memLp (τ / ω)
  have hmem_smul : MemLp (Function.uncurry H) 2
      (Measure.map (Prod.map (fun x : ℝ≥0 ↦ x / ω) (id : Ω → Ω)) ((timeMeasure τ).prod P)) := by
    rw [hmap]; exact hmem_orig.smul_measure_nnreal
  have hres := (memLp_map_measure_iff hmem_smul.aestronglyMeasurable hΦ_meas.aemeasurable).mp
    hmem_smul
  have hcomp : Function.uncurry H ∘ Prod.map (fun x : ℝ≥0 ↦ x / ω) (id : Ω → Ω) =
      Function.uncurry fun τ x ↦ H (τ / ω) x := rfl
  rw [hcomp] at hres
  simpa only [timeMeasure_def, NNReal.comap_volume_restrict_Ioc] using hres

private lemma setIntegral_Ioc_rescaled {ω : ℝ≥0} (hω : 0 < ω) (f : ℝ≥0 → ℝ) (τ : ℝ≥0) :
    (∫ s in Set.Ioc 0 τ, f (s / ω) ∂nnvolume) =
      (ω : ℝ) * ∫ r in Set.Ioc 0 (τ / ω), f r ∂nnvolume := by
  have hnn : ∀ (t : ℝ≥0) (g : ℝ≥0 → ℝ),
      ∫ u in Set.Ioc 0 t, g u ∂nnvolume = ∫ x in (0 : ℝ)..(t : ℝ), g x.toNNReal := by
    intro t g
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t := by
      ext s; simp [Set.mem_Ioc]
    have hcongr : (fun u : ℝ≥0 ↦ g u) = fun u : ℝ≥0 ↦ g (u : ℝ).toNNReal := by
      ext u; simp
    rw [hcongr, intervalIntegral.integral_of_le t.coe_nonneg, ← hpre,
      ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map
        (fun x : ℝ ↦ g x.toNNReal) (Set.Ioc 0 (t : ℝ)),
      map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]
  rw [hnn τ (fun s ↦ f (s / ω)), hnn (τ / ω) f]
  have hdiv : ∀ x ∈ Set.Ioc (0 : ℝ) (τ : ℝ), f (x.toNNReal / ω) = f (x / (ω : ℝ)).toNNReal := by
    intro x hx
    congr 1; apply NNReal.coe_injective
    rw [NNReal.coe_div, Real.coe_toNNReal x hx.1.le,
      Real.coe_toNNReal (x / (ω : ℝ)) (div_nonneg hx.1.le ω.coe_nonneg)]
  rw [intervalIntegral.integral_of_le τ.coe_nonneg,
    setIntegral_congr_fun measurableSet_Ioc hdiv, ← intervalIntegral.integral_of_le τ.coe_nonneg]
  have hid := intervalIntegral.integral_comp_div (fun y : ℝ ↦ f y.toNNReal)
    (a := (0 : ℝ)) (b := (τ : ℝ)) (c := (ω : ℝ)) (by exact_mod_cast hω.ne')
  rw [zero_div, smul_eq_mul, ← NNReal.coe_div] at hid
  exact hid

/-- **Eq. `(A9)` (`isRotorLangevinSolution_dimless`)**: if `φ` solves the dimensional rotor-chain
Langevin SDE for `(m, fun _ ↦ m₁ * ω^2, ζ, T, lam, κ)` driven by `W` under `ℱ`, then
`φ̂(τ) = (q̂(τ/ω), p̂(τ/ω))` solves `IsRotorLangevinSolution` with dimensionless parameters
`(m̂, 1, ζ̂, T̂, λ̂, κ̂)` driven by `Ŵ(τ) = √ω W(τ/ω)` under `ℱ̂_τ = ℱ_{τ/ω}`. -/
theorem isRotorLangevinSolution_dimless {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j : Fin N, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {m₁ : ℝ} {ω_nn : ℝ≥0} {lam₀ : ℝ}
    (hm₁ : 0 < m₁) (hω_nn : 0 < ω_nn) (hlam₀ : 0 < lam₀)
    {m ζ T : Fin N → ℝ} {lam : Fin N → Fin N → ℝ} {κ : ℝ}
    {φ₀ : Ω → PhaseSpace N} {φ : ℝ≥0 → Ω → PhaseSpace N}
    (hφ : IsRotorLangevinSolution ℱ W P hW m (fun _ ↦ m₁ * (ω_nn : ℝ) ^ 2) ζ T lam κ φ₀ φ) :
    let ω : ℝ := ω_nn
    let ℱ_hat := rescaledFiltration ω_nn hω_nn ℱ
    let W_hat : Fin N → ℝ≥0 → Ω → ℝ := fun j ↦ rescaledBrownian ω_nn (W j)
    let hW_hat : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ_hat (W_hat j) P :=
      fun j ↦ isFilteredPreBrownianReal_rescaledBrownian (hW j) hω_nn
    let φ₀_hat : Ω → PhaseSpace N := fun x ↦
      ofPosMom (dimlessPos m₁ ω lam₀ (posCoord (φ₀ x))) (dimlessMom m₁ lam₀ (momCoord (φ₀ x)))
    let φ_hat : ℝ≥0 → Ω → PhaseSpace N := fun τ x ↦
      ofPosMom (dimlessPos m₁ ω lam₀ (posCoord (φ (τ / ω_nn) x)))
        (dimlessMom m₁ lam₀ (momCoord (φ (τ / ω_nn) x)))
    IsRotorLangevinSolution ℱ_hat W_hat P hW_hat (dimlessMass m₁ m) (fun _ ↦ 1)
      (dimlessDamping ω ζ) (dimlessTemp lam₀ T) (dimlessCoupling lam₀ lam)
      (dimlessKappa m₁ ω lam₀ κ) φ₀_hat φ_hat := by
  intro ω ℱ_hat W_hat hW_hat φ₀_hat φ_hat
  have hω : 0 < ω := hω_nn
  have hW_hat_cont : ∀ j : Fin N, ∀ᵐ x ∂P, Continuous (fun τ ↦ W_hat j τ x) :=
    fun j ↦ ae_continuous_rescaledBrownian (hW_cont j) ω_nn
  let cq : ℝ := Real.sqrt (m₁ * ω ^ 2 / lam₀)
  let cp : ℝ := 1 / Real.sqrt (m₁ * lam₀)
  rw [isRotorLangevinSolution_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have hq := hφ.isMultiItoProcess_posCoord j
    have hq_eq : (fun τ x ↦ posCoord (φ_hat τ x) j) = fun τ x ↦ cq * posCoord (φ (τ / ω_nn) x) j :=
      funext fun τ ↦ funext fun x ↦ by simp [φ_hat, cq, dimlessPos_apply]
    have hq0_eq : (fun x ↦ posCoord (φ₀_hat x) j) = fun x ↦ cq * posCoord (φ₀ x) j :=
      funext fun x ↦ by simp [φ₀_hat, cq, dimlessPos_apply]
    have ha_eq : (fun τ x ↦ momCoord (φ_hat τ x) j / dimlessMass m₁ m j) =
        fun τ x ↦ (cq / ω) * (momCoord (φ (τ / ω_nn) x) j / m j) := by
      ext τ x
      simp only [φ_hat, momCoord_ofPosMom]
      apply mul_left_cancel₀ hω.ne'
      rw [← dimlessPos_deriv_factor hm₁ hω hlam₀ m (momCoord (φ (τ / ω_nn) x)) j]
      simp only [cq]; field_simp [hω.ne']
    rw [hq_eq, hq0_eq, ha_eq, isMultiItoProcess_iff]
    refine ⟨?_, hq.memLp_init.const_mul cq,
      (hq.isStronglyPredictable_X.comp_measurable
        (measurable_rescaled_predictable ℱ hω_nn)).const_mul cq,
      ?_, fun τ ↦ (hq.memLp_X (τ / ω_nn)).const_mul cq,
      (brownianIntegrable_rescaled hω_nn hq.brownianIntegrable_drift).const_mul (cq / ω),
      fun k ↦ (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩,
      fun τ ↦ ?_⟩
    · have h0 := hq.stronglyMeasurable_init.const_mul cq
      rwa [rescaledFiltration_apply, zero_div]
    · filter_upwards [hq.ae_continuous_X] with x hx
      exact continuous_const.mul (hx.comp (continuous_id.div_const ω_nn))
    · have hzero_orig (k : Fin N) :=
        ((hW k).itoIntegral_zero_indist (hW_cont k)).ae_eq_eval (τ / ω_nn)
      have hzero_hat (k : Fin N) :=
        ((hW_hat k).itoIntegral_zero_indist (hW_hat_cont k)).ae_eq_eval τ
      filter_upwards [hq.ae_eq (τ / ω_nn), ae_all_iff.mpr hzero_orig,
        ae_all_iff.mpr hzero_hat] with x hx horig hhat
      have hs1 : ∑ k : Fin N, (hW k).itoIntegral (fun _ _ ↦ (0 : ℝ)) (τ / ω_nn) x = 0 :=
        Finset.sum_eq_zero fun k _ ↦ horig k
      have hs2 : ∑ k : Fin N, (hW_hat k).itoIntegral (fun _ _ ↦ (0 : ℝ)) τ x = 0 :=
        Finset.sum_eq_zero fun k _ ↦ hhat k
      rw [hx, hs1, add_zero, hs2, add_zero, mul_add]
      congr 1
      rw [integral_const_mul, setIntegral_Ioc_rescaled hω_nn
        (fun r ↦ momCoord (φ r x) j / m j) τ]
      change cq * ∫ s in Set.Ioc 0 (τ / ω_nn), momCoord (φ s x) j / m j ∂nnvolume =
        (cq / ω) * (ω * ∫ r in Set.Ioc 0 (τ / ω_nn), momCoord (φ r x) j / m j ∂nnvolume)
      field_simp [hω.ne']
  · have hp := hφ.isMultiItoProcess_momCoord j
    have hp_eq : (fun τ x ↦ momCoord (φ_hat τ x) j) = fun τ x ↦ cp * momCoord (φ (τ / ω_nn) x) j :=
      funext fun τ ↦ funext fun x ↦ by simp [φ_hat, cp, dimlessMom_apply]
    have hp0_eq : (fun x ↦ momCoord (φ₀_hat x) j) = fun x ↦ cp * momCoord (φ₀ x) j :=
      funext fun x ↦ by simp [φ₀_hat, cp, dimlessMom_apply]
    have ha_eq :
        (fun τ x ↦ -(1 : ℝ) * posCoord (φ_hat τ x) j -
          ∑ l ∈ Finset.univ.erase j, pairForce (dimlessCoupling lam₀ lam)
            (dimlessKappa m₁ ω lam₀ κ) j l (posCoord (φ_hat τ x) j - posCoord (φ_hat τ x) l) -
          dimlessDamping ω ζ j * momCoord (φ_hat τ x) j) =
        fun τ x ↦ (cp / ω) * (-(m₁ * ω ^ 2) * posCoord (φ (τ / ω_nn) x) j -
          ∑ l ∈ Finset.univ.erase j, pairForce lam κ j l
            (posCoord (φ (τ / ω_nn) x) j - posCoord (φ (τ / ω_nn) x) l) -
          ζ j * momCoord (φ (τ / ω_nn) x) j) := by
      ext τ x
      simp only [φ_hat, posCoord_ofPosMom, momCoord_ofPosMom, neg_one_mul]
      apply mul_left_cancel₀ hω.ne'
      rw [← dimlessMom_drift_eq hm₁ hω hlam₀ ζ lam κ
        (posCoord (φ (τ / ω_nn) x)) (momCoord (φ (τ / ω_nn) x)) j]
      simp only [cp]; field_simp [hω.ne']
    rw [hp_eq, hp0_eq, ha_eq, isMultiItoProcess_iff]
    refine ⟨?_, hp.memLp_init.const_mul cp,
      (hp.isStronglyPredictable_X.comp_measurable
        (measurable_rescaled_predictable ℱ hω_nn)).const_mul cp,
      ?_, fun τ ↦ (hp.memLp_X (τ / ω_nn)).const_mul cp,
      (brownianIntegrable_rescaled hω_nn hp.brownianIntegrable_drift).const_mul (cp / ω),
      fun k ↦ (brownianIntegrable_const_iff (P := P)).mpr
        ⟨stronglyMeasurable_const, memLp_const _⟩, fun τ ↦ ?_⟩
    · have h0 := hp.stronglyMeasurable_init.const_mul cp
      rwa [rescaledFiltration_apply, zero_div]
    · filter_upwards [hp.ae_continuous_X] with x hx
      exact continuous_const.mul (hx.comp (continuous_id.div_const ω_nn))
    · have hb_orig (k : Fin N) := ((hW k).itoIntegral_const_indist (hW_cont k)
        (stronglyMeasurable_const (b := if k = j then Real.sqrt (2 * m j * ζ j * T j) else 0))
        (memLp_const _)).ae_eq_eval (τ / ω_nn)
      have hb_hat (k : Fin N) := ((hW_hat k).itoIntegral_const_indist (hW_hat_cont k)
        (stronglyMeasurable_const (b := if k = j then Real.sqrt (2 * dimlessMass m₁ m j *
          dimlessDamping ω ζ j * dimlessTemp lam₀ T j) else 0))
        (memLp_const _)).ae_eq_eval τ
      filter_upwards [hp.ae_eq (τ / ω_nn), ae_all_iff.mpr hb_orig, ae_all_iff.mpr hb_hat,
        (hW j).eval_zero_ae_eq_zero, (hW_hat j).eval_zero_ae_eq_zero]
        with x hx horig hhat hW0 hWhat0
      have hsum_orig :
          ∑ k : Fin N, (hW k).itoIntegral (fun _ _ ↦
              if k = j then Real.sqrt (2 * m j * ζ j * T j) else 0) (τ / ω_nn) x =
            Real.sqrt (2 * m j * ζ j * T j) * W j (τ / ω_nn) x := by
        rw [Finset.sum_eq_single j]
        · rw [horig j, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hW0, sub_zero]
        · intro k _ hkj; rw [horig k, ite_eq_right_iff.mpr fun h ↦ absurd h hkj, zero_mul]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hsum_hat :
          ∑ k : Fin N, (hW_hat k).itoIntegral (fun _ _ ↦
              if k = j then Real.sqrt (2 * dimlessMass m₁ m j * dimlessDamping ω ζ j *
                dimlessTemp lam₀ T j) else 0) τ x =
            Real.sqrt (2 * dimlessMass m₁ m j * dimlessDamping ω ζ j *
              dimlessTemp lam₀ T j) * W_hat j τ x := by
        rw [Finset.sum_eq_single j]
        · rw [hhat j, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hWhat0, sub_zero]
        · intro k _ hkj; rw [hhat k, ite_eq_right_iff.mpr fun h ↦ absurd h hkj, zero_mul]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hx, hsum_orig, hsum_hat, mul_add, mul_add]
      have hdiff_match : cp * (Real.sqrt (2 * m j * ζ j * T j) * W j (τ / ω_nn) x) =
          Real.sqrt (2 * dimlessMass m₁ m j * dimlessDamping ω ζ j *
            dimlessTemp lam₀ T j) * W_hat j τ x := by
        calc cp * (Real.sqrt (2 * m j * ζ j * T j) * W j (τ / ω_nn) x)
            = (cp * Real.sqrt (2 * m j * ζ j * T j)) * W j (τ / ω_nn) x := by ring
          _ = (Real.sqrt ω * Real.sqrt (2 * dimlessMass m₁ m j * dimlessDamping ω ζ j *
              dimlessTemp lam₀ T j)) * W j (τ / ω_nn) x := by
            rw [dimlessMom_diff_eq hm₁ hω hlam₀ m ζ T j]
          _ = _ := by dsimp only [W_hat]; rw [rescaledBrownian_apply]; ring
      have hdrift_match :
          cp * ∫ s in Set.Ioc 0 (τ / ω_nn), (-(m₁ * ω ^ 2) * posCoord (φ s x) j -
            ∑ l ∈ Finset.univ.erase j, pairForce lam κ j l
              (posCoord (φ s x) j - posCoord (φ s x) l) -
            ζ j * momCoord (φ s x) j) ∂nnvolume =
          ∫ s in Set.Ioc 0 τ, (cp / ω) * (-(m₁ * ω ^ 2) * posCoord (φ (s / ω_nn) x) j -
            ∑ l ∈ Finset.univ.erase j, pairForce lam κ j l
              (posCoord (φ (s / ω_nn) x) j - posCoord (φ (s / ω_nn) x) l) -
            ζ j * momCoord (φ (s / ω_nn) x) j) ∂nnvolume := by
        rw [integral_const_mul, setIntegral_Ioc_rescaled hω_nn
          (fun r ↦ -(m₁ * ω ^ 2) * posCoord (φ r x) j -
            ∑ l ∈ Finset.univ.erase j, pairForce lam κ j l
              (posCoord (φ r x) j - posCoord (φ r x) l) -
            ζ j * momCoord (φ r x) j) τ, ← mul_assoc, div_mul_cancel₀ _ hω.ne']
      rw [hdiff_match, hdrift_match]

end BrownianRescaling

/-! ### 5. Eq. (A8) NN-Index Typo Disproof and Non-Degenerate `N = 3` Witness -/

section EqA8AndWitness

/-- **Erratum in Eq. `(A8)` (`2023-09-06.tex:596, 602`)**: the printed dimensionless NNN term
uses `q̂_j - q̂_{j+1}` instead of `q̂_j - q̂_{j+2}`. On an `N = 4` chain at `j = 0`, it disagrees
with `-∂Ĥ/∂q̂_0`. -/
theorem not_dimless_dynp_nn_index_typo_eqA8 {ν_hat : ℝ} (hν : ν_hat ≠ 0) :
    let κ_hat : ℝ := 1;
    let q_hat : Fin 4 → ℝ := ![0, 0, 1, 0];
    let lam_hat : Fin 4 → Fin 4 → ℝ := fun j l ↦
      if Int.natAbs ((j : ℤ) - l) = 1 then 1
      else if Int.natAbs ((j : ℤ) - l) = 2 then ν_hat else 0;
    -q_hat 0 - κ_hat * Real.sin (κ_hat * (q_hat 0 - q_hat 1)) -
        ν_hat * κ_hat * Real.sin (κ_hat * (q_hat 0 - q_hat 1)) ≠
      -q_hat 0 - ∑ l ∈ Finset.univ.erase 0, pairForce lam_hat κ_hat 0 l (q_hat 0 - q_hat l) := by
  intro κ_hat q_hat lam_hat h_eq
  have he0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  rw [he0, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h_eq
  have hl1 : lam_hat 0 1 = 1 := by simp [lam_hat]
  have hl2 : lam_hat 0 2 = ν_hat := by simp [lam_hat]
  have hl3 : lam_hat 0 3 = 0 := by simp [lam_hat]
  have hq0 : q_hat 0 = 0 := rfl
  have hq1 : q_hat 1 = 0 := rfl
  have hq2 : q_hat 2 = 1 := rfl
  have hq3 : q_hat 3 = 0 := rfl
  simp only [pairForce_apply, hl1, hl2, hl3, hq0, hq1, hq2, hq3, sub_zero, zero_sub,
    Real.sin_zero, mul_zero, zero_mul] at h_eq
  norm_num [κ_hat] at h_eq
  have hsin : Real.sin 1 ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne'
  exact hν (h_eq.resolve_right hsin)

/-- Non-degenerate `N = 3` witness realizing the Appendix A dimensionless rescaling with graded
masses `m = ![2, 1, 3 / 2]`, `m₁ = 2`, `ω = 2`, `λ₀ = 1 / 2`, `ν = -1 / 10`, `ζ = 1`, `κ = 1`,
and low-temperature dimensionless baths `T̂_j < 1`. -/
theorem exists_dimless_nonvacuity_witness :
    ∃ (m₁ ω lam₀ ν κ : ℝ) (m ζ T q p : Fin 3 → ℝ) (lam : Fin 3 → Fin 3 → ℝ),
      0 < m₁ ∧ 0 < ω ∧ 0 < lam₀ ∧ ν < 0 ∧ (∀ j, 0 < m j) ∧ (∀ j, 0 < ζ j) ∧
      (∀ j, 0 < T j) ∧ (∀ j, dimlessTemp lam₀ T j < 1) ∧
      dimlessMass m₁ m 0 = 1 ∧
      dimlessCoupling lam₀ lam 0 1 = 1 ∧
      dimlessCoupling lam₀ lam 0 2 = ν / lam₀ ∧
      ν / lam₀ = -1 / 5 ∧
      (∀ j, dimlessDamping ω ζ j = 1 / 2) ∧
      dimlessKappa m₁ ω lam₀ κ = 1 / 4 ∧
      hamiltonian m (fun _ ↦ m₁ * ω ^ 2) lam κ q p =
        lam₀ * hamiltonian (dimlessMass m₁ m) (fun _ ↦ 1) (dimlessCoupling lam₀ lam)
          (dimlessKappa m₁ ω lam₀ κ) (dimlessPos m₁ ω lam₀ q) (dimlessMom m₁ lam₀ p) ∧
      hamiltonian m (fun _ ↦ m₁ * ω ^ 2) lam κ q p ≠ 0 := by
  let m₁ : ℝ := 2; let ω : ℝ := 2; let lam₀ : ℝ := 1 / 2; let ν : ℝ := -1 / 10; let κ : ℝ := 1
  let m : Fin 3 → ℝ := ![2, 1, 3 / 2]
  let ζ : Fin 3 → ℝ := fun _ ↦ 1
  let T : Fin 3 → ℝ := ![1 / 4, 1 / 5, 1 / 10]
  let q : Fin 3 → ℝ := ![0, 0, 0]
  let p : Fin 3 → ℝ := ![2, 0, 0]
  let lam : Fin 3 → Fin 3 → ℝ := fun j l ↦
    if Int.natAbs ((j : ℤ) - l) = 1 then lam₀
    else if Int.natAbs ((j : ℤ) - l) = 2 then ν else 0
  refine ⟨m₁, ω, lam₀, ν, κ, m, ζ, T, q, p, lam, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num [ν, lam₀], ?_, ?_,
    hamiltonian_dimless_eq (by norm_num) (by norm_num) (by norm_num) m lam κ q p, ?_⟩
  · intro j; fin_cases j <;> norm_num [m]
  · intro j; norm_num [ζ]
  · intro j; fin_cases j <;> norm_num [T]
  · intro j; fin_cases j <;> norm_num [dimlessTemp_apply, T, lam₀]
  · exact dimlessMass_zero_eq_one (by norm_num [m, m₁]) (by norm_num [m₁])
  · simp [dimlessCoupling_apply, lam, lam₀]
  · have hl02 : lam 0 2 = ν := by
      dsimp only [lam]; rw [ite_eq_right_iff.mpr (by decide), ite_eq_left_iff.mpr (by decide)]
    rw [dimlessCoupling_apply, hl02]
  · intro j; norm_num [dimlessDamping_apply, ζ, ω]
  · rw [dimlessKappa_apply, mul_one,
      show (lam₀ / (m₁ * ω ^ 2)) = (1 / 4 : ℝ) ^ 2 by norm_num [lam₀, m₁, ω],
      Real.sqrt_sq (by norm_num)]
  · have hq0 : ∀ j : Fin 3, q j = 0 := fun j ↦ by fin_cases j <;> rfl
    simp only [hamiltonian_apply, pairPotential_apply, hq0, mul_zero, Real.cos_zero,
      sub_self, Finset.sum_const_zero, add_zero, Fin.sum_univ_three, p, m,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num

end EqA8AndWitness

end

end Papers.arxiv_2309_03328
