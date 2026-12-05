module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "On the spectra of
   multidimensional normal discrete Hausdorff operators", arXiv:2307.03271,
   https://arxiv.org/abs/2307.03271. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.BoundedOrbitSpectrum
public import Papers.arxiv_2307_03271.ScalarDiagonal

import PaperLib.Analysis.Fredholm.NormalWeyl
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.PrimeFin

/-!
# Concrete Examples and Joint Non-Vacuity Witnesses (`arXiv:2307.03271` §4)

This module formalizes Section 4 (Examples 1–6) of A. R. Mirotin,
*On the spectra of multidimensional normal discrete Hausdorff operators* (`arXiv:2307.03271`),
together with explicit non-vacuity witnesses verifying joint satisfiability of the standing
hypotheses across Sections 3–4:

1. **Non-vacuity witnesses** (`linearIndependent_log_prime_intEquivNat`,
   `nonvacuous_joint_posDef_witness`): `ℤ`-indexed prime sequence via `Nat.nth Nat.Prime`, linear
   independence of `(log p_k)_{k ∈ ℤ}` over `ℤ`, and a nonzero positive-definite discrete Hausdorff
   operator jointly satisfying Theorem 1(i), Corollaries 2–4, Theorem 2(ii), and Examples 4–6.
2. **Example 1** (`example_1_multipantograph_finite`, `example_1_multipantograph_infinite`):
   multi-pantograph equation $y'(t) = \sum_{k \in E} c(k) y(a(k) t)$ for finite `E` and `E = ℤ`.
3. **Example 2** (`example_2_cell_growth_spectrum`, `example_2_alpha_one_counterexample`):
   2D cell-growth FPDE with $A(0) = I_2, A(1) = \mathrm{diag}(\alpha, 1)$, sharp repair `α ≠ 1`,
   and counterexample at `α = 1`.
4. **Example 3** (`example_3_rossovskii_infinite`, `example_3_rossovskii_finite`, `\label{DeltaR}`):
   Rossovskii operator $R u(x) = \sum_{k \in E} c(k) u(q^{-k} x)$ ($q > 1$), spectrum
   $r(q^{d/2} \mathbb{T})$, invertibility, and operator norm formula.
5. **Examples 4–6** (`example_4_firstOrder_unbounded_solution`,
   `example_5_secondOrder_unbounded_solution`, `example_6_inhomogeneous_not_hasBoundedUniqueness`,
   `example_6_annulus_still_lacks_bounded_uniqueness`):
   unbounded solutions to $u' = (\mathcal{H}_{c, A} + K) u$ and $u'' = (\mathcal{H}_{c, A} + K) u$,
   failure of bounded uniqueness for $u' = (\mathcal{H}_{c, A} + K) u + f$, and proof that the
   paper's extra "not an annulus (or a disc)" hypothesis in Example 6 is redundant.
-/

public section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ENNReal NNReal Topology InnerProductSpace Matrix ComplexConjugate

namespace Papers.arxiv_2307_03271

section NonVacuityWitnesses

/-- The `k`-th prime indexed over `ℤ` via `Equiv.intEquivNat`. -/
noncomputable def primeSeq (k : ℤ) : ℕ :=
  Nat.nth Nat.Prime (Equiv.intEquivNat k)

/-- Every value of `primeSeq` is a prime natural number. -/
theorem primeSeq_prime (k : ℤ) : (primeSeq k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (Equiv.intEquivNat k)

/-- `primeSeq` is injective on `ℤ`. -/
theorem primeSeq_injective : Function.Injective primeSeq :=
  (Nat.nth_injective Nat.infinite_setOfPred_prime).comp Equiv.intEquivNat.injective

private lemma prime_dvd_finset_prod_pow_iff {ι : Type*} (s : Finset ι) {p : ℕ} (hp : p.Prime)
    (f : ι → ℕ) (e : ι → ℕ) :
    p ∣ ∏ i ∈ s, f i ^ e i ↔ ∃ i ∈ s, e i ≠ 0 ∧ p ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [hp.not_dvd_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    constructor
    · rintro (hpa | ⟨i, hi, hei, hpi⟩)
      · have hne : e a ≠ 0 := by
          intro h0
          rw [h0, pow_zero] at hpa
          exact hp.not_dvd_one hpa
        exact ⟨a, Finset.mem_insert_self a s, hne, hp.dvd_of_dvd_pow hpa⟩
      · exact ⟨i, Finset.mem_insert_of_mem hi, hei, hpi⟩
    · rintro ⟨i, hi, hei, hpi⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact Or.inl (hpi.pow hei)
      · exact Or.inr ⟨i, his, hei, hpi⟩

/-- Logarithms of distinct primes indexed by `ℤ` are `ℤ`-linearly independent in `ℝ`. -/
theorem linearIndependent_log_prime_intEquivNat :
    LinearIndependent ℤ (fun k : ℤ ↦ Real.log |(primeSeq k : ℝ)|) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  have habs_eq : ∀ k : ℤ, Real.log |(primeSeq k : ℝ)| = Real.log (primeSeq k : ℝ) := fun k ↦ by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
  simp_rw [habs_eq, zsmul_eq_mul] at hg
  let sPos := s.filter (fun k ↦ 0 ≤ g k)
  let sNeg := s.filter (fun k ↦ g k < 0)
  have hdisj : Disjoint sPos sNeg := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt.mpr h1 h2
  have hunion : s = sPos ∪ sNeg := by
    ext k
    simp only [sPos, sNeg, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hk
      by_cases h0 : 0 ≤ g k
      · exact Or.inl ⟨hk, h0⟩
      · exact Or.inr ⟨hk, lt_of_not_ge h0⟩
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hsum_eq :
      ∑ k ∈ sPos, ((g k).natAbs : ℝ) * Real.log (primeSeq k : ℝ) =
        ∑ k ∈ sNeg, ((g k).natAbs : ℝ) * Real.log (primeSeq k : ℝ) := by
    have hsplit : ∑ k ∈ s, (g k : ℝ) * Real.log (primeSeq k : ℝ) =
        (∑ k ∈ sPos, (g k : ℝ) * Real.log (primeSeq k : ℝ)) +
          ∑ k ∈ sNeg, (g k : ℝ) * Real.log (primeSeq k : ℝ) := by
      conv_lhs => rw [hunion, Finset.sum_union hdisj]
    have hp : ∀ k ∈ sPos, (g k : ℝ) = ((g k).natAbs : ℝ) := fun k hk ↦ by
      have h0 : 0 ≤ g k := (Finset.mem_filter.mp hk).2
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
        abs_of_nonneg (show (0 : ℝ) ≤ g k by exact_mod_cast h0)]
    have hn : ∀ k ∈ sNeg, (g k : ℝ) = -((g k).natAbs : ℝ) := fun k hk ↦ by
      have h0 : g k < 0 := (Finset.mem_filter.mp hk).2
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
        abs_of_neg (show (g k : ℝ) < 0 by exact_mod_cast h0), neg_neg]
    have hpos_rw : ∑ k ∈ sPos, (g k : ℝ) * Real.log (primeSeq k : ℝ) =
        ∑ k ∈ sPos, ((g k).natAbs : ℝ) * Real.log (primeSeq k : ℝ) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hp k hk]
    have hneg_rw : ∑ k ∈ sNeg, (g k : ℝ) * Real.log (primeSeq k : ℝ) =
        -∑ k ∈ sNeg, ((g k).natAbs : ℝ) * Real.log (primeSeq k : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hn k hk, neg_mul]
    linarith [hsplit, hg, hpos_rw, hneg_rw]
  have hexp_eq :
      ((∏ k ∈ sPos, primeSeq k ^ (g k).natAbs : ℕ) : ℝ) =
        ((∏ k ∈ sNeg, primeSeq k ^ (g k).natAbs : ℕ) : ℝ) := by
    have hL : Real.exp (∑ k ∈ sPos, ((g k).natAbs : ℝ) * Real.log (primeSeq k : ℝ)) =
        ((∏ k ∈ sPos, primeSeq k ^ (g k).natAbs : ℕ) : ℝ) := by
      rw [Real.exp_sum]
      push_cast
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr (primeSeq_prime k).pos)]
    have hR : Real.exp (∑ k ∈ sNeg, ((g k).natAbs : ℝ) * Real.log (primeSeq k : ℝ)) =
        ((∏ k ∈ sNeg, primeSeq k ^ (g k).natAbs : ℕ) : ℝ) := by
      rw [Real.exp_sum]
      push_cast
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr (primeSeq_prime k).pos)]
    rw [← hL, ← hR, hsum_eq]
  have hprod_eq : ∏ k ∈ sPos, primeSeq k ^ (g k).natAbs =
      ∏ k ∈ sNeg, primeSeq k ^ (g k).natAbs :=
    Nat.cast_injective hexp_eq
  by_contra hgi
  have hnat : (g i).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hgi
  have hpi := primeSeq_prime i
  by_cases hi0 : 0 ≤ g i
  · have hi_pos : i ∈ sPos := Finset.mem_filter.mpr ⟨hi, hi0⟩
    have hdvd_pos : primeSeq i ∣ ∏ k ∈ sPos, primeSeq k ^ (g k).natAbs :=
      (prime_dvd_finset_prod_pow_iff sPos hpi primeSeq fun k ↦ (g k).natAbs).mpr
        ⟨i, hi_pos, hnat, dvd_refl _⟩
    rw [hprod_eq, prime_dvd_finset_prod_pow_iff sNeg hpi primeSeq fun k ↦ (g k).natAbs] at hdvd_pos
    obtain ⟨j, hj_neg, _, hdvd⟩ := hdvd_pos
    have hij : i = j :=
      primeSeq_injective ((Nat.dvd_prime (primeSeq_prime j)).mp hdvd |>.resolve_left hpi.ne_one)
    have hlt : g i < 0 := hij ▸ (Finset.mem_filter.mp hj_neg).2
    omega
  · have hi_neg : i ∈ sNeg := Finset.mem_filter.mpr ⟨hi, lt_of_not_ge hi0⟩
    have hdvd_neg : primeSeq i ∣ ∏ k ∈ sNeg, primeSeq k ^ (g k).natAbs :=
      (prime_dvd_finset_prod_pow_iff sNeg hpi primeSeq fun k ↦ (g k).natAbs).mpr
        ⟨i, hi_neg, hnat, dvd_refl _⟩
    rw [← hprod_eq,
      prime_dvd_finset_prod_pow_iff sPos hpi primeSeq fun k ↦ (g k).natAbs] at hdvd_neg
    obtain ⟨j, hj_pos, _, hdvd⟩ := hdvd_neg
    have hij : i = j :=
      primeSeq_injective ((Nat.dvd_prime (primeSeq_prime j)).mp hdvd |>.resolve_left hpi.ne_one)
    have hge : 0 ≤ g i := hij ▸ (Finset.mem_filter.mp hj_pos).2
    omega

/-- Geometric coefficient sequence `c(k) = (1 / 2) ^ (Equiv.intEquivNat k)` for the concrete
non-vacuity witness. -/
noncomputable def witnessC (k : ℤ) : ℂ :=
  (((1 / 2 : ℝ) ^ (Equiv.intEquivNat k) : ℝ) : ℂ)

/-- Prime-dilation matrix family `A(k) = (primeSeq k) • I₁` for the concrete non-vacuity
witness. -/
noncomputable def witnessA (k : ℤ) : Matrix (Fin 1) (Fin 1) ℝ :=
  (primeSeq k : ℝ) • 1

/-- Determinant nonvanishing of `witnessA`. -/
theorem det_witnessA_ne_zero (k : ℤ) : (witnessA k).det ≠ 0 :=
  det_smul_one_ne_zero (fun j ↦ Nat.cast_ne_zero.mpr (primeSeq_prime j).ne_zero) k

/-- Positive definiteness of `witnessA`. -/
theorem posDef_witnessA (k : ℤ) : (witnessA k).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simp [witnessA, Matrix.IsHermitian], fun x hx ↦ ?_⟩
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by rw [Fin.fin_one_eq_zero i, h0]; rfl)
  have hmul : star x ⬝ᵥ (witnessA k *ᵥ x) = (primeSeq k : ℝ) * (x 0 * x 0) := by
    simp [witnessA, dotProduct, Matrix.mulVec]
    ring
  rw [hmul]
  exact mul_pos (Nat.cast_pos.mpr (primeSeq_prime k).pos) (mul_self_pos.mpr hx0)

/-- Finiteness of `N₂(witnessC, witnessA)`. -/
theorem hasFiniteHausdorffNorm_witness : HasFiniteHausdorffNorm 2 witnessC witnessA := by
  rw [hasFiniteHausdorffNorm_iff]
  have hpow : (-(1 / (2 : ℝ≥0∞)).toReal) = -(1 / 2 : ℝ) := by simp [ENNReal.toReal_inv]
  simp_rw [hpow]
  have hgeom : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hdom : Summable fun k : ℤ ↦ (1 / 2 : ℝ) ^ (Equiv.intEquivNat k) :=
    (Equiv.intEquivNat.summable_iff).mpr hgeom
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (abs_nonneg _) _)) (fun k ↦ ?_) hdom
  have hp1 : (1 : ℝ) ≤ (primeSeq k : ℝ) := by
    exact_mod_cast (primeSeq_prime k).one_lt.le
  have hdet_eq : |(witnessA k).det| = (primeSeq k : ℝ) := by
    simp [witnessA, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (primeSeq k))]
  have hrpow_le : (primeSeq k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hp1 (by norm_num))
  have hnorm_c : ‖witnessC k‖ = (1 / 2 : ℝ) ^ (Equiv.intEquivNat k) := by
    rw [witnessC, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hdet_eq, hnorm_c]
  exact mul_le_of_le_one_right (by positivity) hrpow_le

/-- Concrete joint witness satisfying Theorem 1(i), Corollary 2, Corollary 3 (`Weyl`),
Corollary 4 (`Pos`), Theorem 2(ii), and the `H ≠ 0` hypothesis of Examples 4–6 simultaneously. -/
theorem nonvacuous_joint_posDef_witness :
    let H := discreteHausdorffOp 2 witnessC witnessA hasFiniteHausdorffNorm_witness
      det_witnessA_ne_zero
    let a' : ℤ → Fin 1 → ℝ := fun k _ ↦ (primeSeq k : ℝ)
    (∀ k : ℤ, (witnessA k).PosDef) ∧
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ Matrix.orthogonalGroup (Fin 1) ℝ) ∧
      (∀ k : ℤ, (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * witnessA k * 1 = Matrix.diagonal (a' k)) ∧
      LinearIndependent ℤ (fun k : ℤ ↦ Real.log |a' k 0|) ∧
      H ≠ 0 ∧
      IsRotationallyInvariant (spectrum ℂ H) ∧
      ¬ IsSelfAdjoint H ∧
      weylSpectrum ℂ H = spectrum ℂ H := by
  intro H a'
  have hdiag : ∀ k : ℤ, (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * witnessA k * 1 = Matrix.diagonal (a' k) :=
    fun k ↦ by
      ext i j
      rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
      simp [witnessA, a']
  have hlin : LinearIndependent ℤ (fun k : ℤ ↦ Real.log |a' k 0|) :=
    linearIndependent_log_prime_intEquivNat
  have hH_ne : H ≠ 0 := by
    have hc' := hasFiniteHausdorffNorm_diagonal_of_orthogonal (Submonoid.one_mem _) hdiag
      hasFiniteHausdorffNorm_witness
    have hnorm_eq := (spectrum_discreteHausdorffOp_of_posDef witnessC witnessA
      hasFiniteHausdorffNorm_witness det_witnessA_ne_zero posDef_witnessA 1 a'
      (Submonoid.one_mem _) hdiag).2
    let term : ℤ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (Equiv.intEquivNat k) *
      (Real.sqrt (primeSeq k : ℝ))⁻¹
    have hterm_pos : ∀ k : ℤ, 0 < term k := fun k ↦
      mul_pos (by positivity) (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
        (primeSeq_prime k).pos)))
    have htsum : Summable fun k : ℤ ↦ scalarSymbolTerm witnessC a' 0 k :=
      (summable_norm_scalarSymbolTerm hc' 0).of_norm
    have hphi0_re : (scalarSymbol witnessC a' 0).re = ∑' k : ℤ, term k := by
      rw [scalarSymbol_def, Complex.re_tsum htsum]
      refine tsum_congr fun k ↦ ?_
      have hwt : symbolWeight (a' k) = (Real.sqrt (primeSeq k : ℝ))⁻¹ := by
        simp [symbolWeight_def, a', abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (primeSeq k))]
      rw [scalarSymbolTerm_def, inner_zero_left, Complex.ofReal_zero, neg_zero, zero_mul,
        Complex.exp_zero, mul_one, witnessC, hwt, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hterm_sum : Summable term := by
      have hre := Complex.reCLM.summable htsum
      refine hre.congr fun k ↦ ?_
      have hwt : symbolWeight (a' k) = (Real.sqrt (primeSeq k : ℝ))⁻¹ := by
        simp [symbolWeight_def, a', abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (primeSeq k))]
      rw [Complex.reCLM_apply, scalarSymbolTerm_def, inner_zero_left, Complex.ofReal_zero,
        neg_zero, zero_mul, Complex.exp_zero, mul_one, witnessC, hwt, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have hre_pos : 0 < (scalarSymbol witnessC a' 0).re := by
      rw [hphi0_re]
      exact hterm_sum.tsum_pos (fun k ↦ (hterm_pos k).le) 0 (hterm_pos 0)
    have hphi0_ne : scalarSymbol witnessC a' 0 ≠ 0 := fun h0 ↦ by
      simp [h0] at hre_pos
    have hbdd :
        BddAbove (Set.range fun s : EuclideanSpace ℝ (Fin 1) ↦ ‖scalarSymbol witnessC a' s‖) :=
      ⟨hausdorffNorm 2 witnessC (fun k ↦ Matrix.diagonal (a' k)),
        by rintro _ ⟨s, rfl⟩; exact norm_scalarSymbol_le hc' s⟩
    have hH_pos : 0 < ‖H‖ := by
      change 0 < ‖discreteHausdorffOp 2 witnessC witnessA hasFiniteHausdorffNorm_witness
        det_witnessA_ne_zero‖
      rw [hnorm_eq]
      exact lt_of_lt_of_le (norm_pos_iff.mpr hphi0_ne) (le_ciSup hbdd 0)
    exact norm_pos_iff.mp hH_pos
  have hrot := theorem_1_i witnessC witnessA hasFiniteHausdorffNorm_witness det_witnessA_ne_zero
    1 a' (Submonoid.one_mem _) hdiag 0 hlin
  have hsa := corollary_2_not_isSelfAdjoint witnessC witnessA hasFiniteHausdorffNorm_witness
    det_witnessA_ne_zero 1 a' (Submonoid.one_mem _) hdiag 0 hlin hH_ne
  have hweyl := (corollary_4_posDef witnessC witnessA hasFiniteHausdorffNorm_witness
    det_witnessA_ne_zero posDef_witnessA 1 a' (Submonoid.one_mem _) hdiag 0 hlin hH_ne).2.2.1
  exact ⟨posDef_witnessA, Submonoid.one_mem _, hdiag, hlin, hH_ne, hrot, hsa, hweyl⟩

end NonVacuityWitnesses

section MultipantographExample

/-- **Example 1 (finite `E`)**: the right-hand side operator $y \mapsto \sum_{k \in E} c(k)
y(a(k) \cdot)$ of the multi-pantograph equation on $L^2(\mathbb{R})$ is a finitely supported
1-dimensional discrete Hausdorff operator, with spectrum and norm given by Theorem 2(i). -/
theorem example_1_multipantograph_finite (E : Finset ℤ) (c : ℤ → ℂ) (a : ℤ → ℝ)
    (ha : ∀ k : ℤ, a k ≠ 0) :
    let cE : ℤ → ℂ := fun k ↦ if k ∈ E then c k else 0
    let A : ℤ → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ a k • 1
    ∃ hcE : HasFiniteHausdorffNorm 2 cE A,
      let H := discreteHausdorffOp 2 cE A hcE (det_smul_one_ne_zero ha)
      (H = ∑ k ∈ E, c k • matrixPrecomp 2 (A k) (det_smul_one_ne_zero ha k)) ∧
      (∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
        (⇑(H f) : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume]
          fun x ↦ ∑ k ∈ E, c k * f (a k • x)) ∧
      spectrum ℂ H = closure (Set.range (scalarSymbol cE fun k (_ : Fin 1) ↦ a k) ∪
        Set.range (conjScalarSymbol (d := 1) cE a)) ∧
      ‖H‖ = max (⨆ s : EuclideanSpace ℝ (Fin 1), ‖scalarSymbol cE (fun k (_ : Fin 1) ↦ a k) s‖)
        (⨆ s : EuclideanSpace ℝ (Fin 1), ‖conjScalarSymbol (d := 1) cE a s‖) := by
  intro cE A
  have hcE : HasFiniteHausdorffNorm 2 cE A := by
    rw [hasFiniteHausdorffNorm_iff]
    refine summable_of_ne_finset_zero (s := E) fun k hk ↦ ?_
    simp [cE, hk]
  refine ⟨hcE, ?_⟩
  intro H
  have hsum : H = ∑ k ∈ E, c k • matrixPrecomp 2 (A k) (det_smul_one_ne_zero ha k) := by
    ext1 f
    rw [discreteHausdorffOp_apply_eq_tsum, sum_apply, tsum_eq_sum (s := E)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [cE, hk]
    · intro k hk
      simp [cE, hk]
  have hae : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
      (⇑(H f) : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume]
        fun x ↦ ∑ k ∈ E, c k * f (a k • x) := by
    intro f
    filter_upwards [coeFn_discreteHausdorffOp_ae 2 cE A hcE (det_smul_one_ne_zero ha) f] with x hx
    rw [hx, discreteHausdorffPointwise_def, tsum_eq_sum (s := E)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hAx : Matrix.toEuclideanLin (A k) x = a k • x := by
        ext i; simp [A]
      simp [cE, hk, hAx]
    · intro k hk
      simp [cE, hk]
  obtain ⟨hspec, hnorm⟩ := theorem_2_i cE a hcE ha
  exact ⟨hsum, hae, hspec, hnorm⟩

/-- **Example 1 (`E = ℤ`)**: for the infinite multi-pantograph operator
$(\mathcal{H}_{c, a} y)(t) = \sum_{k \in \mathbb{Z}} c(k) y(a(k) t)$ on $L^2(\mathbb{R})$ with
$N_2(c, a) < \infty$ and $\mathbb{Z}$-linearly independent logarithms
$(\log |a(k)|)_{k \in \mathbb{Z}}$,
Theorem 2 applies in full: exact spectrum and norm formulas, connectedness, annulus/disc structure,
and invariance of the Weyl spectrum under compact perturbations. -/
theorem example_1_multipantograph_infinite (c : ℤ → ℂ) (a : ℤ → ℝ)
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ a k • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
    (ha : ∀ k : ℤ, a k ≠ 0)
    (hlin : LinearIndependent ℤ (fun k : ℤ ↦ Real.log |a k|)) :
    let H := discreteHausdorffOp 2 c (fun k ↦ a k • (1 : Matrix (Fin 1) (Fin 1) ℝ)) hc
      (det_smul_one_ne_zero ha)
    let φ := scalarSymbol c (fun k (_ : Fin 1) ↦ a k)
    let φs := conjScalarSymbol (d := 1) c a
    let r : ℝ := sInf (norm '' spectrum ℂ H)
    (∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
      (⇑(H f) : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume]
        fun x ↦ ∑' k : ℤ, c k * f (a k • x)) ∧
      spectrum ℂ H = closure (Set.range φ ∪ Set.range φs) ∧
      ‖H‖ = max (⨆ s, ‖φ s‖) (⨆ s, ‖φs s‖) ∧
      IsConnected (spectrum ℂ H) ∧
      spectrum ℂ H = {ζ : ℂ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ ‖H‖} ∧
      weylSpectrum ℂ H = spectrum ℂ H ∧
      ∀ K : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) →L[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
        IsCompactOperator K → weylSpectrum ℂ (H + K) = spectrum ℂ H := by
  intro H φ φs r
  have hae : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
      (⇑(H f) : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume]
        fun x ↦ ∑' k : ℤ, c k * f (a k • x) := fun f ↦ by
    filter_upwards [coeFn_discreteHausdorffOp_ae 2 c (fun k ↦ a k • 1) hc
      (det_smul_one_ne_zero ha) f] with x hx
    rw [hx, discreteHausdorffPointwise_def]
    refine tsum_congr fun k ↦ ?_
    have hAx : Matrix.toEuclideanLin (a k • (1 : Matrix (Fin 1) (Fin 1) ℝ)) x = a k • x := by
      ext i; simp
    rw [hAx]
  obtain ⟨h2i_spec, h2i_norm⟩ := theorem_2_i c a hc ha
  obtain ⟨hconn, hann, _, hweyl, hweylK⟩ := theorem_2_ii c a hc ha hlin
  exact ⟨hae, h2i_spec, h2i_norm, hconn, hann, hweyl, hweylK⟩

end MultipantographExample

section CellGrowthExample

/-- Coefficient sequence for the 2D cell-growth operator `n ↦ c₀ n(x, t) + c₁ n(α x, t)`. -/
def cellGrowthC (c₀ c₁ : ℂ) (k : ℤ) : ℂ :=
  if k = 0 then c₀ else if k = 1 then c₁ else 0

/-- Perturbation matrix family `A(0) = I₂`, `A(1) = diag(α, 1)` for the 2D cell-growth FPDE. -/
noncomputable def cellGrowthA (α : ℝ) (k : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if k = 1 then Matrix.diagonal ![α, 1] else 1

/-- Determinant nonvanishing of `cellGrowthA α` for `0 < α`. -/
theorem det_cellGrowthA_ne_zero {α : ℝ} (hα : 0 < α) (k : ℤ) : (cellGrowthA α k).det ≠ 0 := by
  by_cases hk : k = 1
  · simp [cellGrowthA, hk, Matrix.det_diagonal, hα.ne']
  · simp [cellGrowthA, hk]

/-- Positive definiteness of `cellGrowthA α` for `0 < α`. -/
theorem posDef_cellGrowthA {α : ℝ} (hα : 0 < α) (k : ℤ) : (cellGrowthA α k).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  by_cases hk : k = 1
  · refine ⟨by simp [cellGrowthA, hk, Matrix.IsHermitian], fun x hx ↦ ?_⟩
    have hmul : star x ⬝ᵥ (cellGrowthA α k *ᵥ x) = α * (x 0 * x 0) + (x 1 * x 1) := by
      simp [cellGrowthA, hk, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hmul]
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> simp [hx0, h1])
      rw [hx0, zero_mul, mul_zero, zero_add]
      exact mul_self_pos.mpr hx1
    · exact add_pos_of_pos_of_nonneg (mul_pos hα (mul_self_pos.mpr hx0)) (mul_self_nonneg _)
  · refine ⟨by simp [cellGrowthA, hk, Matrix.IsHermitian], fun x hx ↦ ?_⟩
    have hmul : star x ⬝ᵥ (cellGrowthA α k *ᵥ x) = x 0 * x 0 + x 1 * x 1 := by
      simp [cellGrowthA, hk, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hmul]
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> simp [hx0, h1])
      rw [hx0, zero_mul, zero_add]
      exact mul_self_pos.mpr hx1
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hx0) (mul_self_nonneg _)

/-- Finiteness of `N₂(cellGrowthC c₀ c₁, cellGrowthA α)`. -/
theorem hasFiniteHausdorffNorm_cellGrowth (c₀ c₁ : ℂ) (α : ℝ) :
    HasFiniteHausdorffNorm 2 (cellGrowthC c₀ c₁) (cellGrowthA α) := by
  rw [hasFiniteHausdorffNorm_iff]
  refine summable_of_ne_finset_zero (s := ({0, 1} : Finset ℤ)) fun k hk ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  simp [cellGrowthC, hk.1, hk.2]

/-- **Example 2 (counterexample at `α = 1`)**: when `α = 1`, `c₀ = 0`, `c₁ = 1`, the
cell-growth operator reduces to the identity on $L^2(\mathbb{R}^2)$ with spectrum `{1}`, rather
than the circle `{‖z‖ = 1}`. -/
theorem example_2_alpha_one_counterexample :
    let H := discreteHausdorffOp 2 (cellGrowthC 0 1) (cellGrowthA 1)
      (hasFiniteHausdorffNorm_cellGrowth 0 1 1) (det_cellGrowthA_ne_zero zero_lt_one)
    spectrum ℂ H = ({1} : Set ℂ) ∧ spectrum ℂ H ≠ Metric.sphere (0 : ℂ) 1 := by
  intro H
  let a : ℤ → Fin 2 → ℝ := fun _ _ ↦ 1
  have hdiag : ∀ k : ℤ, (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * cellGrowthA 1 k * 1 =
      Matrix.diagonal (a k) := fun k ↦ by
    ext i j
    by_cases hk : k = 1 <;> fin_cases i <;> fin_cases j <;> simp [cellGrowthA, a, hk]
  have hspec_cl := (spectrum_discreteHausdorffOp_of_posDef (cellGrowthC 0 1) (cellGrowthA 1)
    (hasFiniteHausdorffNorm_cellGrowth 0 1 1) (det_cellGrowthA_ne_zero zero_lt_one)
    (posDef_cellGrowthA zero_lt_one) 1 a (Submonoid.one_mem _) hdiag).1
  have hphi : ∀ s : EuclideanSpace ℝ (Fin 2), scalarSymbol (cellGrowthC 0 1) a s = 1 := fun s ↦ by
    rw [scalarSymbol_def, tsum_eq_sum (s := ({0, 1} : Finset ℤ))]
    · rw [Finset.sum_pair (by norm_num)]
      have ht0 : scalarSymbolTerm (cellGrowthC 0 1) a s 0 = 0 := by
        simp [scalarSymbolTerm_def, cellGrowthC]
      have ht1 : scalarSymbolTerm (cellGrowthC 0 1) a s 1 = 1 := by
        have hwt : symbolWeight (a 1) = 1 := by simp [symbolWeight_def, a]
        have hlog : logAbsVec (a 1) = 0 := by ext i; simp [logAbsVec_apply, a]
        simp [scalarSymbolTerm_def, cellGrowthC, hwt, hlog]
      rw [ht0, ht1, zero_add]
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [scalarSymbolTerm_def, cellGrowthC, hk.1, hk.2]
  have hrng : Set.range (scalarSymbol (cellGrowthC 0 1) a) = {1} := by
    ext z
    simp [hphi, eq_comm]
  have hspec : spectrum ℂ H = {1} := by
    change spectrum ℂ (discreteHausdorffOp 2 (cellGrowthC 0 1) (cellGrowthA 1)
      (hasFiniteHausdorffNorm_cellGrowth 0 1 1) (det_cellGrowthA_ne_zero zero_lt_one)) = _
    rw [hspec_cl, hrng, isClosed_singleton.closure_eq]
  have hne : spectrum ℂ H ≠ Metric.sphere (0 : ℂ) 1 := by
    intro heq
    have hmem : (-1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
    rw [← heq, hspec, Set.mem_singleton_iff] at hmem
    norm_num at hmem
  exact ⟨hspec, hne⟩

/-- **Example 2 (sharp repair `α ≠ 1`)**: for `α > 0` and `α ≠ 1`, the 2D cell-growth discrete
Hausdorff operator $H f(x, y) = c_0 f(x, y) + c_1 f(\alpha x, y)$ on $L^2(\mathbb{R}^2)$ has
spectrum equal to the circle $\{z \in \mathbb{C} : |z - c_0| = |c_1| / \sqrt{\alpha}\}$. -/
theorem example_2_cell_growth_spectrum (c₀ c₁ : ℂ) {α : ℝ} (hα : 0 < α) (hα_ne : α ≠ 1) :
    let H := discreteHausdorffOp 2 (cellGrowthC c₀ c₁) (cellGrowthA α)
      (hasFiniteHausdorffNorm_cellGrowth c₀ c₁ α) (det_cellGrowthA_ne_zero hα)
    (∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      (⇑(H f) : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
        fun x ↦ c₀ * f x + c₁ * f ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![α * x 0, x 1])) ∧
      spectrum ℂ H = Metric.sphere c₀ (‖c₁‖ / Real.sqrt α) := by
  intro H
  have hae : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      (⇑(H f) : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
        fun x ↦ c₀ * f x + c₁ * f ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![α * x 0, x 1]) := by
    intro f
    filter_upwards [coeFn_discreteHausdorffOp_ae 2 (cellGrowthC c₀ c₁) (cellGrowthA α)
      (hasFiniteHausdorffNorm_cellGrowth c₀ c₁ α) (det_cellGrowthA_ne_zero hα) f] with x hx
    rw [hx, discreteHausdorffPointwise_def, tsum_eq_sum (s := ({0, 1} : Finset ℤ))]
    · rw [Finset.sum_pair (by norm_num)]
      have hA0 : Matrix.toEuclideanLin (cellGrowthA α 0) x = x := by
        ext i; simp [cellGrowthA]
      have hA1 : Matrix.toEuclideanLin (cellGrowthA α 1) x =
          (EuclideanSpace.equiv (Fin 2) ℝ).symm ![α * x 0, x 1] := by
        ext i
        fin_cases i <;> simp [cellGrowthA, Matrix.mulVec]
      simp [cellGrowthC, hA0, hA1]
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [cellGrowthC, hk.1, hk.2]
  let a : ℤ → Fin 2 → ℝ := fun k ↦ if k = 1 then ![α, 1] else ![1, 1]
  have hdiag : ∀ k : ℤ, (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * cellGrowthA α k * 1 =
      Matrix.diagonal (a k) := fun k ↦ by
    ext i j
    by_cases hk : k = 1 <;> fin_cases i <;> fin_cases j <;> simp [cellGrowthA, a, hk]
  have hspec_cl := (spectrum_discreteHausdorffOp_of_posDef (cellGrowthC c₀ c₁) (cellGrowthA α)
    (hasFiniteHausdorffNorm_cellGrowth c₀ c₁ α) (det_cellGrowthA_ne_zero hα)
    (posDef_cellGrowthA hα) 1 a (Submonoid.one_mem _) hdiag).1
  have hphi : ∀ s : EuclideanSpace ℝ (Fin 2),
      scalarSymbol (cellGrowthC c₀ c₁) a s =
        c₀ + c₁ * ((Real.sqrt α)⁻¹ : ℝ) * Complex.exp (-((s 0 * Real.log α : ℝ) : ℂ) * Complex.I) :=
    fun s ↦ by
      rw [scalarSymbol_def, tsum_eq_sum (s := ({0, 1} : Finset ℤ))]
      · rw [Finset.sum_pair (by norm_num)]
        have ht0 : scalarSymbolTerm (cellGrowthC c₀ c₁) a s 0 = c₀ := by
          have ha0 : a 0 = ![1, 1] := by simp [a]
          have hwt : symbolWeight (a 0) = 1 := by
            simp [symbolWeight_def, ha0, Fin.prod_univ_two]
          have hlog : logAbsVec (a 0) = 0 := by
            ext i; fin_cases i <;> simp [logAbsVec_apply, ha0]
          simp [scalarSymbolTerm_def, cellGrowthC, hwt, hlog]
        have ht1 : scalarSymbolTerm (cellGrowthC c₀ c₁) a s 1 =
            c₁ * ((Real.sqrt α)⁻¹ : ℝ) *
              Complex.exp (-((s 0 * Real.log α : ℝ) : ℂ) * Complex.I) := by
          have ha1 : a 1 = ![α, 1] := by simp [a]
          have hwt : symbolWeight (a 1) = (Real.sqrt α)⁻¹ := by
            simp [symbolWeight_def, ha1, Fin.prod_univ_two, abs_of_pos hα]
          have hinner : ⟪s, logAbsVec (a 1)⟫_ℝ = s 0 * Real.log α := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp [dotProduct, logAbsVec_apply, ha1, Fin.sum_univ_two]
            ring
          rw [scalarSymbolTerm_def, show cellGrowthC c₀ c₁ 1 = c₁ by simp [cellGrowthC], hwt,
            hinner]
        rw [ht0, ht1]
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [scalarSymbolTerm_def, cellGrowthC, hk.1, hk.2]
  have hlog_ne : Real.log α ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hα hα_ne
  have hrng : Set.range (scalarSymbol (cellGrowthC c₀ c₁) a) =
      Metric.sphere c₀ (‖c₁‖ / Real.sqrt α) := by
    ext z
    rw [Set.mem_range, Metric.mem_sphere, dist_eq_norm]
    constructor
    · rintro ⟨s, rfl⟩
      rw [hphi s, add_sub_cancel_left, mul_assoc, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← Complex.ofReal_neg,
        Complex.norm_exp_ofReal_mul_I, mul_one, ← div_eq_mul_inv]
    · intro hz
      by_cases hc1 : c₁ = 0
      · have hz0 : z = c₀ := by
          have : ‖z - c₀‖ = 0 := by simpa [hc1] using hz
          exact sub_eq_zero.mp (norm_eq_zero.mp this)
        refine ⟨0, ?_⟩
        rw [hphi 0, hc1, zero_mul, zero_mul, add_zero, hz0]
      · have hsq_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
        let w : ℂ := ((Real.sqrt α : ℝ) : ℂ) * c₁⁻¹ * (z - c₀)
        have hw_norm : ‖w‖ = 1 := by
          dsimp only [w]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsq_pos.le, norm_inv, hz]
          field_simp [hsq_pos.ne', norm_ne_zero_iff.mpr hc1]
        obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff w).mp hw_norm
        let s : EuclideanSpace ℝ (Fin 2) :=
          (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(θ / Real.log α), 0]
        refine ⟨s, ?_⟩
        rw [hphi s]
        have hs0 : -(s 0 * Real.log α) = θ := by
          change -(-(θ / Real.log α) * Real.log α) = θ
          field_simp [hlog_ne]
        have hexp : Complex.exp (-((s 0 * Real.log α : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [← Complex.ofReal_neg, hs0]
        rw [hexp, hθ]
        dsimp only [w]
        have hsq_c : (Real.sqrt α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
        rw [Complex.ofReal_inv]
        field_simp [hsq_c, hc1]
        ring
  have hspec : spectrum ℂ H = Metric.sphere c₀ (‖c₁‖ / Real.sqrt α) := by
    change spectrum ℂ (discreteHausdorffOp 2 (cellGrowthC c₀ c₁) (cellGrowthA α)
      (hasFiniteHausdorffNorm_cellGrowth c₀ c₁ α) (det_cellGrowthA_ne_zero hα)) = _
    rw [hspec_cl, hrng, Metric.isClosed_sphere.closure_eq]
  exact ⟨hae, hspec⟩

end CellGrowthExample

section RossovskiiExample

/-- Scalar dilation family `A(k) = q^(-k) I_d` for Rossovskii's operator (`q > 1`). -/
noncomputable def rossA {d : ℕ} (q : ℝ) (k : ℤ) : Matrix (Fin d) (Fin d) ℝ :=
  (q ^ (-k)) • 1

/-- Laurent-type complex symbol $r(z) = \sum_{k \in \mathbb{Z}} c(k) z^k$ of Rossovskii's
operator. -/
noncomputable def rossPoly (c : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℤ, c k * z ^ k

/-- Determinant nonvanishing of `rossA q` when `0 < q`. -/
theorem det_rossA_ne_zero {d : ℕ} {q : ℝ} (hq : 0 < q) (k : ℤ) :
    (rossA (d := d) q k).det ≠ 0 :=
  det_smul_one_ne_zero (fun j ↦ (zpow_pos hq (-j)).ne') k

/-- Positive definiteness of `rossA q` when `0 < q`. -/
theorem posDef_rossA {d : ℕ} {q : ℝ} (hq : 0 < q) (k : ℤ) :
    (rossA (d := d) q k).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simp [rossA, Matrix.IsHermitian], fun x hx ↦ ?_⟩
  have hmul : star x ⬝ᵥ (rossA (d := d) q k *ᵥ x) =
      q ^ (-k) * ∑ i : Fin d, x i * x i := by
    rw [rossA, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct, smul_eq_mul,
      star_trivial]
  rw [hmul]
  have hpos : 0 < ∑ i : Fin d, x i * x i := by
    have hex : ∃ i : Fin d, x i ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hx (funext h0)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  exact mul_pos (zpow_pos hq (-k)) hpos

private lemma cexp_int_mul (z : ℂ) (k : ℤ) :
    Complex.exp ((k : ℂ) * z) = (Complex.exp z) ^ k := by
  cases k with
  | ofNat n =>
    simp [Complex.exp_nat_mul]
  | negSucc n =>
    rw [Int.cast_negSucc, neg_mul, Complex.exp_neg, zpow_negSucc, Complex.exp_nat_mul]

private lemma ross_weight_eq_rpow {d : ℕ} {q : ℝ} (hq : 0 < q) (k : ℤ) :
    symbolWeight (fun _ : Fin d ↦ q ^ (-k)) = (q ^ ((d : ℝ) / 2)) ^ k := by
  have hq0 : q ^ (-k) > 0 := zpow_pos hq (-k)
  rw [symbolWeight_def, Finset.prod_const, Finset.card_fin, abs_of_pos hq0, Real.sqrt_eq_rpow,
    ← Real.rpow_neg (by positivity)]
  calc ((q ^ (-k)) ^ d) ^ (-(1 / 2 : ℝ))
      = ((q ^ ((-k : ℤ) : ℝ)) ^ (d : ℝ)) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_intCast, Real.rpow_natCast]
    _ = q ^ (((-k : ℤ) : ℝ) * (d : ℝ) * -(1 / 2 : ℝ)) := by
          rw [← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le]
    _ = q ^ (((d : ℝ) / 2) * (k : ℝ)) := by
          congr 1
          push_cast
          ring
    _ = (q ^ ((d : ℝ) / 2)) ^ (k : ℝ) := Real.rpow_mul hq.le _ _
    _ = (q ^ ((d : ℝ) / 2)) ^ k := Real.rpow_intCast _ k

/-- **Example 3 (general infinite `E ⊆ ℤ` and finite `E`, `\label{DeltaR}`)**: for `d ≥ 1`,
`q > 1`, and $N_2(c, q^{-k} I_d) < \infty$, Rossovskii's operator $R u(x) = \sum_{k \in \mathbb{Z}}
c(k) u(q^{-k} x)$ on $L^2(\mathbb{R}^d)$ satisfies:
1. $\sigma(R) = r(q^{d/2} \mathbb{T})$ where $r(z) = \sum_{k \in \mathbb{Z}} c(k) z^k$,
2. $R$ is invertible iff $r(z) \ne 0$ for all $|z| = q^{d/2}$,
3. $\|R\| = \max_{|z| = q^{d/2}} |r(z)| = \sup \{|r(z)| : |z| = q^{d/2}\}$. -/
theorem example_3_rossovskii_infinite {d : ℕ} [NeZero d] (c : ℤ → ℂ) {q : ℝ} (hq : 1 < q)
    (hc : HasFiniteHausdorffNorm 2 c (rossA (d := d) q)) :
    let hq_pos : 0 < q := lt_trans zero_lt_one hq
    let R := discreteHausdorffOp 2 c (rossA (d := d) q) hc (det_rossA_ne_zero hq_pos)
    let Tq : Set ℂ := Metric.sphere (0 : ℂ) (q ^ ((d : ℝ) / 2))
    (∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (⇑(R f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        fun x ↦ ∑' k : ℤ, c k * f ((q ^ (-k) : ℝ) • x)) ∧
      spectrum ℂ R = rossPoly c '' Tq ∧
      (IsUnit R ↔ ∀ z ∈ Tq, rossPoly c z ≠ 0) ∧
      ‖R‖ = sSup (norm '' (rossPoly c '' Tq)) ∧
      ∃ z ∈ Tq, ‖R‖ = ‖rossPoly c z‖ := by
  intro hq_pos R Tq
  have hae : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (⇑(R f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        fun x ↦ ∑' k : ℤ, c k * f ((q ^ (-k) : ℝ) • x) := fun f ↦ by
    filter_upwards [coeFn_discreteHausdorffOp_ae 2 c (rossA q) hc
      (det_rossA_ne_zero hq_pos) f] with x hx
    rw [hx, discreteHausdorffPointwise_def]
    refine tsum_congr fun k ↦ ?_
    have hAx : Matrix.toEuclideanLin (rossA (d := d) q k) x = (q ^ (-k)) • x := by
      ext i; simp [rossA]
    rw [hAx]
  let a : ℤ → Fin d → ℝ := fun k _ ↦ q ^ (-k)
  have hdiag : ∀ k : ℤ, (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ * rossA q k * 1 =
      Matrix.diagonal (a k) := fun k ↦ by
    ext i j
    by_cases hij : i = j <;> simp [rossA, a, hij]
  obtain ⟨hspec_cl, hnorm_eq⟩ := spectrum_discreteHausdorffOp_of_posDef c (rossA q) hc
    (det_rossA_ne_zero hq_pos) (posDef_rossA hq_pos) 1 a (Submonoid.one_mem _) hdiag
  let r₀ : ℝ := q ^ ((d : ℝ) / 2)
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hq_pos _
  have hphi_eq : ∀ (s : EuclideanSpace ℝ (Fin d)),
      scalarSymbol c a s =
        rossPoly c ((r₀ : ℂ) * Complex.exp ((((∑ r : Fin d, s r) * Real.log q : ℝ) : ℂ) *
          Complex.I)) := fun s ↦ by
    rw [scalarSymbol_def, rossPoly]
    refine tsum_congr fun k ↦ ?_
    let θ : ℝ := (∑ r : Fin d, s r) * Real.log q
    have hwt : symbolWeight (a k) = r₀ ^ k := ross_weight_eq_rpow hq_pos k
    have hinner : ⟪s, logAbsVec (a k)⟫_ℝ = -(k : ℝ) * θ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, logAbsVec_apply, a]
      have hlog : Real.log |q ^ (-k)| = -(k : ℝ) * Real.log q := by
        rw [abs_of_pos (zpow_pos hq_pos (-k)), Real.log_zpow]
        push_cast
        ring
      simp_rw [hlog]
      rw [← Finset.mul_sum]
      dsimp only [θ]
      ring
    have hexp : Complex.exp (-(⟪s, logAbsVec (a k)⟫_ℝ : ℂ) * Complex.I) =
        (Complex.exp ((θ : ℂ) * Complex.I)) ^ k := by
      rw [hinner, ← cexp_int_mul]
      congr 1
      push_cast
      ring
    have hzpow : ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k =
        ((r₀ ^ k : ℝ) : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I)) ^ k := by
      rw [mul_zpow]
      push_cast
      rfl
    rw [scalarSymbolTerm_def, hwt, hexp, hzpow, mul_assoc]
  have hlog_ne : Real.log q ≠ 0 := (Real.log_pos hq).ne'
  have hrng_eq : Set.range (scalarSymbol c a) = rossPoly c '' Tq := by
    ext w
    rw [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨(r₀ : ℂ) * Complex.exp ((((∑ r : Fin d, s r) * Real.log q : ℝ) : ℂ) * Complex.I),
        ?_, (hphi_eq s).symm⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr₀_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    · rintro ⟨z, hz, rfl⟩
      rw [Metric.mem_sphere, dist_zero_right] at hz
      have hunit : ‖((r₀⁻¹ : ℝ) : ℂ) * z‖ = 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr₀_pos.le), hz,
          inv_mul_cancel₀ hr₀_pos.ne']
      obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).mp hunit
      let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
      let s : EuclideanSpace ℝ (Fin d) :=
        (EuclideanSpace.equiv (Fin d) ℝ).symm (Pi.single i₀ (θ / Real.log q))
      refine ⟨s, ?_⟩
      rw [hphi_eq s]
      have hsum_s : (∑ r : Fin d, s r) * Real.log q = θ := by
        have hs_eq : (∑ r : Fin d, s r) = θ / Real.log q := by
          change (∑ r : Fin d, Pi.single i₀ (θ / Real.log q) r) = θ / Real.log q
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro r _ hr
            simp [hr]
          · intro hnot
            exact absurd (Finset.mem_univ i₀) hnot
        rw [hs_eq, div_mul_cancel₀ _ hlog_ne]
      have hz_eq : (r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = z := by
        rw [hθ, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr₀_pos.ne', Complex.ofReal_one,
          one_mul]
      rw [hsum_s, hz_eq]
  have hs_summable : Summable fun k : ℤ ↦ ‖c k‖ * r₀ ^ k := by
    rw [hasFiniteHausdorffNorm_iff] at hc
    have hpow : (-(1 / (2 : ℝ≥0∞)).toReal) = -(1 / 2 : ℝ) := by simp [ENNReal.toReal_inv]
    simp_rw [hpow] at hc
    refine hc.congr fun k ↦ ?_
    have hdet : |(rossA (d := d) q k).det| ^ (-(1 / 2 : ℝ)) = r₀ ^ k := by
      have hq0 : q ^ (-k) > 0 := zpow_pos hq_pos (-k)
      rw [rossA, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
        abs_of_pos (pow_pos hq0 d)]
      calc ((q ^ (-k)) ^ d) ^ (-(1 / 2 : ℝ))
          = ((q ^ ((-k : ℤ) : ℝ)) ^ (d : ℝ)) ^ (-(1 / 2 : ℝ)) := by
              rw [Real.rpow_intCast, Real.rpow_natCast]
        _ = q ^ (((d : ℝ) / 2) * (k : ℝ)) := by
              rw [← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le]
              congr 1
              push_cast
              ring
        _ = r₀ ^ k := by
              rw [Real.rpow_mul hq_pos.le, Real.rpow_intCast]
    rw [hdet]
  have hcontOn_ross : ContinuousOn (rossPoly c) Tq := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f : ℤ → Tq → ℂ := fun k z ↦ c k * (z : ℂ) ^ k
    have hf_cont : ∀ k : ℤ, Continuous (f k) := fun k ↦ by
      refine continuous_const.mul ?_
      have hne : ∀ z : Tq, (z : ℂ) ≠ 0 := fun z h0 ↦ by
        have hmem := z.2
        rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hmem
        exact hr₀_pos.ne hmem
      exact continuous_subtype_val.zpow₀ k fun z ↦ Or.inl (hne z)
    have hts : (Tq.domRestrict (rossPoly c)) = fun z : Tq ↦ ∑' k : ℤ, f k z :=
      funext fun z ↦ rfl
    rw [hts]
    refine continuous_tsum hf_cont hs_summable fun k z ↦ ?_
    have hz_norm : ‖(z : ℂ)‖ = r₀ := by simp [Tq, r₀]
    simp [f, norm_zpow, hz_norm]
  have hcpt_img : IsCompact (rossPoly c '' Tq) := (isCompact_sphere 0 r₀).image_of_continuousOn
    hcontOn_ross
  have hspec_eq : spectrum ℂ R = rossPoly c '' Tq := by
    change spectrum ℂ (discreteHausdorffOp 2 c (rossA (d := d) q) hc
      (det_rossA_ne_zero hq_pos)) = _
    rw [hspec_cl, hrng_eq, hcpt_img.isClosed.closure_eq]
  have hunit : IsUnit R ↔ ∀ z ∈ Tq, rossPoly c z ≠ 0 := by
    rw [← spectrum.zero_notMem_iff (R := ℂ), hspec_eq]
    simp [Set.mem_image]
  have hnorm_sup : ‖R‖ = sSup (norm '' (rossPoly c '' Tq)) := by
    have hnorm_cl : ‖R‖ = sSup (norm '' spectrum ℂ R) := by
      have hcomm := (isSymm_and_commute_of_orthogonal_diag (Submonoid.one_mem _) hdiag).2
      exact norm_discreteHausdorffOp_eq_sSup_norm_spectrum c (rossA q) hc
        (det_rossA_ne_zero hq_pos) hcomm
    rw [hnorm_cl, hspec_eq]
  have hTq_ne : Tq.Nonempty := ⟨(r₀ : ℂ), by
    rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]⟩
  have hmax : ∃ z ∈ Tq, ‖R‖ = ‖rossPoly c z‖ := by
    have himg_ne : (norm '' (rossPoly c '' Tq)).Nonempty := (hTq_ne.image _).image _
    have hcpt_n : IsCompact (norm '' (rossPoly c '' Tq)) := hcpt_img.image continuous_norm
    obtain ⟨w, hw, hw_eq⟩ := hcpt_n.isClosed.csSup_mem himg_ne hcpt_n.bddAbove
    obtain ⟨z, hz, rfl⟩ := hw
    exact ⟨z, hz, hnorm_sup.trans hw_eq.symm⟩
  exact ⟨hae, hspec_eq, hunit, hnorm_sup, hmax⟩

/-- **Example 3 (finite `E`)**: finite-sum specialization of Rossovskii's operator
$R u(x) = \sum_{k \in E} c(k) u(q^{-k} x)$ with Laurent polynomial symbol
$r(z) = \sum_{k \in E} c(k) z^k$. -/
theorem example_3_rossovskii_finite {d : ℕ} [NeZero d] (E : Finset ℤ) (c : ℤ → ℂ) {q : ℝ}
    (hq : 1 < q) :
    let hq_pos : 0 < q := lt_trans zero_lt_one hq
    let cE : ℤ → ℂ := fun k ↦ if k ∈ E then c k else 0
    ∃ hcE : HasFiniteHausdorffNorm 2 cE (rossA (d := d) q),
      let R := discreteHausdorffOp 2 cE (rossA (d := d) q) hcE (det_rossA_ne_zero hq_pos)
      let Tq : Set ℂ := Metric.sphere (0 : ℂ) (q ^ ((d : ℝ) / 2))
      let r : ℂ → ℂ := fun z ↦ ∑ k ∈ E, c k * z ^ k
      (R = ∑ k ∈ E, c k • matrixPrecomp 2 (rossA (d := d) q k) (det_rossA_ne_zero hq_pos k)) ∧
      spectrum ℂ R = r '' Tq ∧
      (IsUnit R ↔ ∀ z ∈ Tq, r z ≠ 0) ∧
      ‖R‖ = sSup (norm '' (r '' Tq)) := by
  intro hq_pos cE
  have hcE : HasFiniteHausdorffNorm 2 cE (rossA (d := d) q) := by
    rw [hasFiniteHausdorffNorm_iff]
    refine summable_of_ne_finset_zero (s := E) fun k hk ↦ ?_
    simp [cE, hk]
  refine ⟨hcE, ?_⟩
  intro R Tq r
  have hsum :
      R = ∑ k ∈ E, c k • matrixPrecomp 2 (rossA (d := d) q k) (det_rossA_ne_zero hq_pos k) := by
    ext1 f
    rw [discreteHausdorffOp_apply_eq_tsum, sum_apply, tsum_eq_sum (s := E)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [cE, hk]
    · intro k hk
      simp [cE, hk]
  have hr_eq : rossPoly cE = r := by
    ext z
    rw [rossPoly, tsum_eq_sum (s := E)]
    · exact Finset.sum_congr rfl fun k hk ↦ by simp [cE, hk]
    · intro k hk
      simp [cE, hk]
  obtain ⟨_, hspec, hunit, hnorm, _⟩ := example_3_rossovskii_infinite cE hq hcE
  rw [hr_eq] at hspec hunit hnorm
  exact ⟨hsum, hspec, hunit, hnorm⟩

end RossovskiiExample

section PantographPDEExamples

private lemma exists_pos_real_mem_spectrum_add_compact {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (hc : HasFiniteHausdorffNorm 2 c A)
    (hA : ∀ k : ℤ, (A k).det ≠ 0) (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k))
    (ν : Fin d) (hlin : LinearIndependent ℤ (fun k : ℤ ↦ Real.log |a k ν|))
    (hH_ne : discreteHausdorffOp 2 c A hc hA ≠ 0)
    {K : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hK : IsCompactOperator K) :
    ∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ spectrum ℂ (discreteHausdorffOp 2 c A hc hA + K) := by
  let H := discreteHausdorffOp 2 c A hc hA
  obtain ⟨_, _, hrot, ⟨z, hz_weyl, hz0⟩⟩ :=
    corollary_3_weylSpectrum c A hc hA Q a hQ hdiag ν hlin hH_ne
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let ζ : ℂ := ((‖z‖ : ℝ) : ℂ) * z⁻¹
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, norm_inv,
      mul_inv_cancel₀ hz_pos.ne']
  have hmul_eq : ζ * z = ((‖z‖ : ℝ) : ℂ) := by
    dsimp only [ζ]
    rw [mul_assoc, inv_mul_cancel₀ hz0, mul_one]
  have hmem_weyl : ((‖z‖ : ℝ) : ℂ) ∈ weylSpectrum ℂ H := by
    rw [← hmul_eq]
    exact (hrot.mem_iff hζ_norm z).mpr hz_weyl
  have hmem_spec : ((‖z‖ : ℝ) : ℂ) ∈ spectrum ℂ (H + K) := by
    have h1 : ((‖z‖ : ℝ) : ℂ) ∈ weylSpectrum ℂ (H + K) := by
      rwa [weylSpectrum_add_of_isCompactOperator H hK]
    exact weylSpectrum_subset_spectrum (H + K) h1
  exact ⟨‖z‖, hz_pos, hmem_spec⟩

/-- **Example 4** (`\label{partpantograph3}`): under the hypotheses of Theorem 1(i) with
$\mathcal{H}_{c, A} \ne 0$ and any compact operator $K$, the first-order equation
$u'(t) = (\mathcal{H}_{c, A} + K) u(t)$ possesses unbounded solutions in $L^2(\mathbb{R}^d)$. -/
theorem example_4_firstOrder_unbounded_solution {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (hc : HasFiniteHausdorffNorm 2 c A)
    (hA : ∀ k : ℤ, (A k).det ≠ 0) (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k))
    (ν : Fin d) (hlin : LinearIndependent ℤ (fun k : ℤ ↦ Real.log |a k ν|))
    (hH_ne : discreteHausdorffOp 2 c A hc hA ≠ 0)
    (K : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hK : IsCompactOperator K) :
    let T := discreteHausdorffOp 2 c A hc hA + K
    ¬ (∀ u : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        Differentiable ℝ u → (∀ t : ℝ, deriv u t = T (u t)) →
        ∃ C : ℝ, ∀ t : ℝ, ‖u t‖ ≤ C) := by
  intro T h_all_bdd
  obtain ⟨r, hr_pos, hr_spec⟩ :=
    exists_pos_real_mem_spectrum_add_compact c A hc hA Q a hQ hdiag ν hlin hH_ne hK
  have hre := ContinuousLinearMap.spectrum_re_eq_zero_of_forall_bounded_ode h_all_bdd hr_spec
  rw [Complex.ofReal_re] at hre
  exact hr_pos.ne' hre

/-- **Example 5**: under the hypotheses of Theorem 1(i) with $\mathcal{H}_{c, A} \ne 0$ and any
compact operator $K$, the second-order equation $u''(t) = (\mathcal{H}_{c, A} + K) u(t)$ possesses
unbounded solutions in $L^2(\mathbb{R}^d)$. -/
theorem example_5_secondOrder_unbounded_solution {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (hc : HasFiniteHausdorffNorm 2 c A)
    (hA : ∀ k : ℤ, (A k).det ≠ 0) (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k))
    (ν : Fin d) (hlin : LinearIndependent ℤ (fun k : ℤ ↦ Real.log |a k ν|))
    (hH_ne : discreteHausdorffOp 2 c A hc hA ≠ 0)
    (K : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hK : IsCompactOperator K) :
    let T := discreteHausdorffOp 2 c A hc hA + K
    ¬ (∀ u : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        Differentiable ℝ u → Differentiable ℝ (deriv u) →
        (∀ t : ℝ, deriv (deriv u) t = T (u t)) → ∃ C : ℝ, ∀ t : ℝ, ‖u t‖ ≤ C) := by
  intro T h_all_bdd
  obtain ⟨r, hr_pos, hr_spec⟩ :=
    exists_pos_real_mem_spectrum_add_compact c A hc hA Q a hQ hdiag ν hlin hH_ne hK
  have hle :=
    (ContinuousLinearMap.spectrum_nonpos_real_of_forall_bounded_secondOrder h_all_bdd hr_spec).2
  rw [Complex.ofReal_re] at hle
  linarith

/-- **Example 6 (`\label{inhom}`, sharp repair)**: under the hypotheses of Theorem 1(i)
with $\mathcal{H}_{c, A} \ne 0$ and any compact operator $K$, the inhomogeneous equation
$u'(t) = (\mathcal{H}_{c, A} + K) u(t) + f(t)$ unconditionally fails the bounded uniqueness
property, since $\sigma_{ew}(\mathcal{H}_{c, A} + K) = \sigma_{ew}(\mathcal{H}_{c, A})$ already
meets $\imath \mathbb{R} \setminus \{0\}$ (Daleckii–Krein II.4.1 necessity does not require
disconnectedness or non-annulus spectrum). -/
theorem example_6_inhomogeneous_not_hasBoundedUniqueness {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (hc : HasFiniteHausdorffNorm 2 c A)
    (hA : ∀ k : ℤ, (A k).det ≠ 0) (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k))
    (ν : Fin d) (hlin : LinearIndependent ℤ (fun k : ℤ ↦ Real.log |a k ν|))
    (hH_ne : discreteHausdorffOp 2 c A hc hA ≠ 0)
    (K : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hK : IsCompactOperator K) :
    ¬ (discreteHausdorffOp 2 c A hc hA + K).HasBoundedUniqueness := by
  intro hbu
  let H := discreteHausdorffOp 2 c A hc hA
  obtain ⟨_, _, hrot, ⟨z, hz_weyl, hz0⟩⟩ :=
    corollary_3_weylSpectrum c A hc hA Q a hQ hdiag ν hlin hH_ne
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let ζ : ℂ := ((‖z‖ : ℝ) : ℂ) * Complex.I * z⁻¹
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, Complex.norm_I,
      mul_one, norm_inv, mul_inv_cancel₀ hz_pos.ne']
  have hmul_eq : ζ * z = ((‖z‖ : ℝ) : ℂ) * Complex.I := by
    dsimp only [ζ]
    rw [mul_assoc, inv_mul_cancel₀ hz0, mul_one]
  have hmem_weyl : ((‖z‖ : ℝ) : ℂ) * Complex.I ∈ weylSpectrum ℂ H := by
    rw [← hmul_eq]
    exact (hrot.mem_iff hζ_norm z).mpr hz_weyl
  have hmem_spec : ((‖z‖ : ℝ) : ℂ) * Complex.I ∈ spectrum ℂ (H + K) := by
    have h1 : ((‖z‖ : ℝ) : ℂ) * Complex.I ∈ weylSpectrum ℂ (H + K) := by
      rwa [weylSpectrum_add_of_isCompactOperator H hK]
    exact weylSpectrum_subset_spectrum (H + K) h1
  exact ContinuousLinearMap.notMem_spectrum_imag_of_hasBoundedUniqueness hbu ‖z‖ hmem_spec

/-- Concrete witness showing that the "not an annulus (or a disc)" hypothesis in Example 6 is
redundant: our positive-definite witness operator `H` has an annulus/disc spectrum by Corollary 4,
yet `H + K` still fails `HasBoundedUniqueness` for every compact `K`. -/
theorem example_6_annulus_still_lacks_bounded_uniqueness :
    let H := discreteHausdorffOp 2 witnessC witnessA hasFiniteHausdorffNorm_witness
      det_witnessA_ne_zero
    (∃ r R : ℝ, spectrum ℂ H = {ζ : ℂ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R}) ∧
      ∀ K : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) →L[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
        IsCompactOperator K → ¬ (H + K).HasBoundedUniqueness := by
  intro H
  let a' : ℤ → Fin 1 → ℝ := fun k _ ↦ (primeSeq k : ℝ)
  obtain ⟨_, _, hdiag, hlin, hH_ne, _, _, _⟩ := nonvacuous_joint_posDef_witness
  have hann := (corollary_4_posDef witnessC witnessA hasFiniteHausdorffNorm_witness
    det_witnessA_ne_zero posDef_witnessA 1 a' (Submonoid.one_mem _) hdiag 0 hlin hH_ne).1
  refine ⟨⟨⨅ s : EuclideanSpace ℝ (Fin 1), ‖scalarSymbol witnessC a' s‖,
    ⨆ s : EuclideanSpace ℝ (Fin 1), ‖scalarSymbol witnessC a' s‖, hann⟩, fun K hK ↦ ?_⟩
  exact example_6_inhomogeneous_not_hasBoundedUniqueness witnessC witnessA
    hasFiniteHausdorffNorm_witness det_witnessA_ne_zero 1 a' (Submonoid.one_mem _) hdiag 0 hlin
    hH_ne K hK

end PantographPDEExamples

end Papers.arxiv_2307_03271
