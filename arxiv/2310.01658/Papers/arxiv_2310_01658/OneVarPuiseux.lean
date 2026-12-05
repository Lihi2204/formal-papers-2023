module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Eterović, Adele Padgett, "Some
   equations involving the gamma function", arXiv:2310.01658, https://arxiv.org/abs/2310.01658,
   DOI: https://doi.org/10.1090/tran/9361. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2310_01658.RealAxisZeros

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Analysis.Polynomial.Puiseux.Laurent.Factorization
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# One-Variable Algebraic Puiseux Branches at Infinity

Formalization of the single-variable Puiseux Laurent branch expansion at infinity used in the
geometric proof of Theorem 3.4, Corollary 3.9, and Proposition 3.11 of Sebastian Eterović and Adele
Padgett, *Some equations involving the gamma function*, `arXiv:2310.01658`
(`transAMS.tex`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.01658».exists_algBranch_at_infinity`: for irreducible `p ∈ ℂ[X, Y]` with
  `deg_Y p ≠ 0` and `p ∉ ℂ · Y`, constructs a holomorphic algebraic branch `A` on the slit plane
  `{z | z.im > 0 ∨ z.re < 0}` satisfying `p(z, A(z)) = 0`, two-sided Puiseux norm bounds
  `c₁ ‖z‖^q ≤ ‖A(z)‖ ≤ c₂ ‖z‖^q`, and bounded-displacement relative oscillation `o(1)`.

## Source correspondence

- Section 3.2 & Section 3.3 Puiseux branch setup (`transAMS.tex`, lines 711–735, 895–910):
  `exists_algBranch_at_infinity`.

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2310_01658

open Complex Filter Metric Polynomial Set Topology
open scoped Real Interval

/-! ### Part 2: Algebraic Branches at Infinity via Nonmonic Puiseux Laurent Factorization -/

section AlgebraicBranchesAtInfinity

private lemma toPolyInY_discr_ne_zero {p : MvPolynomial (Fin 2) ℂ} (hp : Irreducible p) :
    (toPolyInY p).discr ≠ 0 :=
  (((MulEquiv.irreducible_iff toPolyInY.toMulEquiv).mpr hp).squarefree).discr_ne_zero

private lemma toPolyInY_natDegree_pos {p : MvPolynomial (Fin 2) ℂ} (hY : p.degreeOf 1 ≠ 0) :
    0 < (toPolyInY p).natDegree := by
  by_contra h0; push Not at h0
  have hQeq : toPolyInY p = Polynomial.C ((toPolyInY p).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)
  let q0 : MvPolynomial (Fin 2) ℂ :=
    Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) ((toPolyInY p).coeff 0)
  have hp_eq : p = q0 := MvPolynomial.funext fun v ↦ by
    have h1 := toPolyInY_eval p (v 0) (v 1)
    have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
    rw [hv] at h1
    rw [← h1, hQeq, Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom]
    dsimp only [q0]; rw [← MvPolynomial.aeval_eq_eval]
    induction ((toPolyInY p).coeff 0) using Polynomial.induction_on' with
    | add a b ha hb => simp [ha, hb]
    | monomial n c => simp
  apply hY; rw [hp_eq]; dsimp only [q0]
  induction ((toPolyInY p).coeff 0) using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add]
    exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le 1 _ _).trans (by simp [ha, hb]))
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    have hXn : ∀ m : ℕ, MvPolynomial.degreeOf 1
        ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ m) = 0 := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        have hle := MvPolynomial.degreeOf_mul_le 1
          ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ k) (MvPolynomial.X 0)
        have hX0 : MvPolynomial.degreeOf 1
            (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) = 0 := by
          rw [MvPolynomial.degreeOf_X]; simp
        exact Nat.eq_zero_of_le_zero (hle.trans (by rw [ih, hX0]))
    have h1 := MvPolynomial.degreeOf_mul_le 1 (MvPolynomial.C c : MvPolynomial (Fin 2) ℂ)
      ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ n)
    have hC : MvPolynomial.degreeOf 1 (MvPolynomial.C c : MvPolynomial (Fin 2) ℂ) = 0 := by simp
    change MvPolynomial.degreeOf 1 (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ n) = 0
    exact Nat.eq_zero_of_le_zero (h1.trans (by rw [hC, hXn n]))

private lemma toPolyInY_coeff_zero_ne_zero {p : MvPolynomial (Fin 2) ℂ} (hp : Irreducible p)
    (hnotY : ¬ ∃ c : ℂ, p = MvPolynomial.C c * MvPolynomial.X 1) :
    (toPolyInY p).coeff 0 ≠ 0 := by
  intro h0
  obtain ⟨R, hR⟩ := Polynomial.X_dvd_iff.mpr h0
  have heX1 : toPolyInY (MvPolynomial.X 1) = Polynomial.X := by
    simp [toPolyInY_def, MvPolynomial.finSuccEquiv_X_zero]
  have hp_eq : p = MvPolynomial.X 1 * toPolyInY.symm R := by
    apply toPolyInY.injective
    rw [map_mul, heX1, toPolyInY.apply_symm_apply, hR]
  rcases hp.isUnit_or_isUnit hp_eq with hX1u | hRu
  · obtain ⟨c, _, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hX1u
    have h1 := congrArg (fun f : MvPolynomial (Fin 2) ℂ ↦ MvPolynomial.eval ![0, 1] f) hc
    have h2 := congrArg (fun f : MvPolynomial (Fin 2) ℂ ↦ MvPolynomial.eval ![0, 0] f) hc
    simp at h1 h2
    exact one_ne_zero (h1.trans h2.symm)
  · obtain ⟨c, _, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hRu
    exact hnotY ⟨c, by rw [hp_eq, hc, mul_comm]⟩

private lemma poly_eq_pow_mul_unit_at_zero (f : Polynomial ℂ) (hf : f ≠ 0) :
    ∃ (a : ℕ) (g : Polynomial ℂ) (r : ℝ),
      0 < r ∧ f = Polynomial.X ^ a * g ∧ ∀ u ∈ ball (0 : ℂ) r, g.eval u ≠ 0 := by
  obtain ⟨g, hfg, hnotdvd⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hf 0
  simp only [map_zero, sub_zero] at hfg hnotdvd
  have hg0 : g.eval 0 ≠ 0 := fun h0 ↦ hnotdvd (by simpa using Polynomial.dvd_iff_isRoot.mpr h0)
  obtain ⟨r, hr, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (g.continuous.continuousAt.eventually_ne hg0)
  exact ⟨f.rootMultiplicity 0, g, r, hr, hfg, hball⟩

private noncomputable def recPolyOf (M : ℕ) (f : Polynomial ℂ) : Polynomial ℂ :=
  ∑ r ∈ Finset.range (M + 1), Polynomial.C (f.coeff r) * Polynomial.X ^ (M - r)

private lemma recPolyOf_eval (M : ℕ) (f : Polynomial ℂ) (hf : f.natDegree ≤ M)
    (u : ℂ) (hu : u ≠ 0) : (recPolyOf M f).eval u = u ^ M * f.eval u⁻¹ := by
  dsimp only [recPolyOf]
  rw [← Polynomial.coe_evalRingHom, map_sum,
    Polynomial.eval_eq_sum_range' (n := M + 1) (Nat.lt_succ_of_le hf), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrM : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  have hpow : u ^ M * (u⁻¹) ^ r = u ^ (M - r) := by
    have h1 : u ^ M = u ^ (M - r) * u ^ r := by rw [← pow_add, Nat.sub_add_cancel hrM]
    rw [h1, mul_assoc, ← mul_pow, mul_inv_cancel₀ hu, one_pow, mul_one]
  calc f.coeff r * u ^ (M - r) = f.coeff r * (u ^ M * (u⁻¹) ^ r) := by rw [hpow]
    _ = u ^ M * (f.coeff r * (u⁻¹) ^ r) := by ring

private lemma recPolyOf_ne_zero (M : ℕ) (f : Polynomial ℂ) (hf : f.natDegree ≤ M) (hf0 : f ≠ 0) :
    recPolyOf M f ≠ 0 := by
  intro h0; apply hf0; apply Polynomial.funext; intro z
  by_cases hz : z = 0
  · have hzero : ∀ w : ℂ, w ≠ 0 → f.eval w = 0 := fun w hw ↦ by
      have hev := recPolyOf_eval M f hf w⁻¹ (inv_ne_zero hw)
      rw [h0, Polynomial.eval_zero, inv_inv] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero M (inv_ne_zero hw))
    have hlim : Tendsto (fun w : ℂ ↦ f.eval w) (𝓝[≠] 0) (𝓝 (f.eval 0)) :=
      f.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim0 : Tendsto (fun w : ℂ ↦ f.eval w) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr'
        (by filter_upwards [self_mem_nhdsWithin] with w hw; exact (hzero w hw).symm)
    rw [hz, Polynomial.eval_zero]; exact tendsto_nhds_unique hlim hlim0
  · have hev := recPolyOf_eval M f hf z⁻¹ (inv_ne_zero hz)
    rw [h0, Polynomial.eval_zero, inv_inv] at hev
    rw [Polynomial.eval_zero]
    exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero M (inv_ne_zero hz))

private lemma exists_reciprocal_nonmonic_laurent {Q : Polynomial (Polynomial ℂ)}
    (hQd_ne : Q.coeff Q.natDegree ≠ 0) (hQ0_ne : Q.coeff 0 ≠ 0) (hQdiscr_ne : Q.discr ≠ 0) :
    let d := Q.natDegree
    ∃ (R' : ℝ) (_ : 0 < R') (r w : Fin d → (Fin 0 → ℂ) × ℂ → ℂ) (e : Fin d → ℤ),
      (∀ i, AnalyticOnNhd ℂ (r i) ((Set.univ : Set (Fin 0 → ℂ)) ×ˢ (ball 0 R' \ {0}))) ∧
      (∀ i, AnalyticOnNhd ℂ (w i) ((Set.univ : Set (Fin 0 → ℂ)) ×ˢ ball 0 R')) ∧
      (∀ i, ∀ b ∈ (Set.univ : Set (Fin 0 → ℂ)) ×ˢ ball 0 R', w i b ≠ 0) ∧
      (∀ b ∈ (Set.univ : Set (Fin 0 → ℂ)) ×ˢ (ball 0 R' \ {0}), ∀ i,
        r i b = b.2 ^ e i * w i b) ∧
      (∀ b ∈ (Set.univ : Set (Fin 0 → ℂ)) ×ˢ (ball 0 R' \ {0}), ∀ i,
        (Q.map (Polynomial.evalRingHom (b.2 ^ d.factorial)⁻¹)).eval (r i b) = 0) := by
  classical
  set d := Q.natDegree
  let M : ℕ := (Finset.range (d + 1)).sup (fun i ↦ (Q.coeff i).natDegree)
  have hM_le (i : ℕ) (hi : i ≤ d) : (Q.coeff i).natDegree ≤ M :=
    Finset.le_sup (f := fun j ↦ (Q.coeff j).natDegree) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  let F : (Fin 0 → ℂ) × ℂ → Polynomial ℂ := fun b ↦
    ∑ i ∈ Finset.range (d + 1), Polynomial.C ((recPolyOf M (Q.coeff i)).eval b.2) * Polynomial.X ^ i
  have hF_coeff : ∀ (b : (Fin 0 → ℂ) × ℂ) (i : ℕ), i ≤ d →
      (F b).coeff i = (recPolyOf M (Q.coeff i)).eval b.2 := fun b i hi ↦ by
    dsimp only [F]; rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single i]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro j _ hji; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hji.symm]
    · intro hi'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hi'
  have hF_coeff_gt : ∀ (b : (Fin 0 → ℂ) × ℂ) (i : ℕ), d < i → (F b).coeff i = 0 := fun b i hi ↦ by
    dsimp only [F]; rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, (show i ≠ j by omega)]
  have hF_eval_eq : ∀ (b : (Fin 0 → ℂ) × ℂ), b.2 ≠ 0 →
      F b = Polynomial.C (b.2 ^ M) * Q.map (Polynomial.evalRingHom b.2⁻¹) := fun b hb ↦ by
    ext i; by_cases hi : i ≤ d
    · rw [hF_coeff b i hi, Polynomial.coeff_C_mul, Polynomial.coeff_map,
        Polynomial.coe_evalRingHom, recPolyOf_eval M (Q.coeff i) (hM_le i hi) b.2 hb]
    · push Not at hi
      rw [hF_coeff_gt b i hi, Polynomial.coeff_C_mul, Polynomial.coeff_map,
        Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero, mul_zero]
  obtain ⟨aLead, gLead, rLead, hrLead_pos, hgLead_eq, hgLead_ne⟩ :=
    poly_eq_pow_mul_unit_at_zero (recPolyOf M (Q.coeff d))
      (recPolyOf_ne_zero M _ (hM_le d le_rfl) hQd_ne)
  obtain ⟨aConst, gConst, rConst, hrConst_pos, hgConst_eq, hgConst_ne⟩ :=
    poly_eq_pow_mul_unit_at_zero (recPolyOf M (Q.coeff 0))
      (recPolyOf_ne_zero M _ (hM_le 0 (Nat.zero_le d)) hQ0_ne)
  have hDiscr_large : ∃ rDiscr > (0 : ℝ), ∀ u : ℂ, u ∈ ball (0 : ℂ) rDiscr \ {0} →
      Q.discr.eval u⁻¹ ≠ 0 := by
    let Rbd : ℝ := (∑ z ∈ Q.discr.roots.toFinset, ‖z‖) + 2
    have hRbd_pos : 0 < Rbd := by
      have : 0 ≤ ∑ z ∈ Q.discr.roots.toFinset, ‖z‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    refine ⟨1 / Rbd, by positivity, fun u hu hzero ↦ ?_⟩
    have hinv_gt : Rbd < ‖u⁻¹‖ := by
      rw [norm_inv]
      exact (lt_inv_comm₀ hRbd_pos (norm_pos_iff.mpr hu.2)).mpr
        (by simpa [mem_ball_zero_iff, one_div] using hu.1)
    have hle : ‖u⁻¹‖ ≤ ∑ w ∈ Q.discr.roots.toFinset, ‖w‖ :=
      Finset.single_le_sum (f := fun w : ℂ ↦ ‖w‖) (fun _ _ ↦ norm_nonneg _)
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQdiscr_ne).mpr hzero))
    linarith
  obtain ⟨rDiscr, hrDiscr_pos, hDiscr_ne⟩ := hDiscr_large
  let R : ℝ := min rLead (min rConst rDiscr)
  have hR_pos : 0 < R := lt_min hrLead_pos (lt_min hrConst_pos hrDiscr_pos)
  let U0 : Set (Fin 0 → ℂ) := Set.univ
  have : ContractibleSpace U0 :=
    (convex_univ (𝕜 := ℝ) (E := Fin 0 → ℂ)).contractibleSpace ⟨0, Set.mem_univ 0⟩
  have : SimplyConnectedSpace U0 := SimplyConnectedSpace.ofContractible U0
  let uFn : (Fin 0 → ℂ) × ℂ → ℂ := fun b ↦ gLead.eval b.2
  let vFn : (Fin 0 → ℂ) × ℂ → ℂ := fun b ↦ gConst.eval b.2
  have hu0 : ∀ b ∈ U0 ×ˢ ball 0 R, uFn b ≠ 0 := fun b hb ↦
    hgLead_ne b.2 (ball_subset_ball (min_le_left rLead (min rConst rDiscr)) hb.2)
  have hv0 : ∀ b ∈ U0 ×ˢ ball 0 R, vFn b ≠ 0 := fun b hb ↦
    hgConst_ne b.2 (ball_subset_ball ((min_le_right rLead (min rConst rDiscr)).trans
      (min_le_left rConst rDiscr)) hb.2)
  have hlead_eq : ∀ b ∈ U0 ×ˢ ball 0 R, (F b).coeff d = b.2 ^ aLead * uFn b := fun b _ ↦ by
    rw [hF_coeff b d le_rfl, hgLead_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have hconst_eq : ∀ b ∈ U0 ×ˢ ball 0 R, (F b).coeff 0 = b.2 ^ aConst * vFn b := fun b _ ↦ by
    rw [hF_coeff b 0 (Nat.zero_le d), hgConst_eq, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X]
  have hdeg_eq : ∀ b ∈ U0 ×ˢ (ball 0 R \ {0}), (F b).natDegree = d := fun b hb ↦
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ hF_coeff_gt b i hi)
      (Polynomial.le_natDegree_of_ne_zero (by
        rw [hlead_eq b ⟨hb.1, hb.2.1⟩]
        exact mul_ne_zero (pow_ne_zero aLead hb.2.2) (hu0 b ⟨hb.1, hb.2.1⟩)))
  have hdiscr_ne' : ∀ b ∈ U0 ×ˢ (ball 0 R \ {0}), (F b).discr ≠ 0 := fun b hb ↦ by
    have hb0 : b.2 ≠ 0 := hb.2.2
    have hlc_Q : (Polynomial.evalRingHom b.2⁻¹) Q.leadingCoeff ≠ 0 := by
      have h1 := hlead_eq b ⟨hb.1, hb.2.1⟩
      rw [hF_coeff b d le_rfl, recPolyOf_eval M (Q.coeff d) (hM_le d le_rfl) b.2 hb0] at h1
      have hne := mul_ne_zero (pow_ne_zero aLead hb0) (hu0 b ⟨hb.1, hb.2.1⟩)
      rw [← h1] at hne; exact (mul_ne_zero_iff.mp hne).2
    rw [hF_eval_eq b hb0, TauCeti.discr_C_mul _ (pow_ne_zero M hb0),
      Polynomial.discr_map_of_natDegree_eq _
        (Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc_Q)]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero M hb0))
      (hDiscr_ne b.2 ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hb.2.1, hb0⟩)
  obtain ⟨R', hR'_pos, _, r, _, hr_an, _, hfac, e, w, _, hw_an, hw0, hform⟩ :=
    TauCeti.Polynomial.exists_analyticOnNhd_nonmonic_laurent
      isOpen_univ hR_pos
      (fun i hi b _ ↦ by
        have heq : (fun b' : (Fin 0 → ℂ) × ℂ ↦ (F b').coeff i) =
            fun b' ↦ (recPolyOf M (Q.coeff i)).eval b'.2 := funext fun b' ↦ hF_coeff b' i hi
        rw [heq]; exact ((AnalyticOnNhd.eval_polynomial _) b.2
          (Set.mem_univ _)).comp analyticAt_snd)
      hdeg_eq hdiscr_ne'
      (fun b _ ↦ ((AnalyticOnNhd.eval_polynomial gLead) b.2 (Set.mem_univ _)).comp analyticAt_snd)
      hu0
      (fun b _ ↦ ((AnalyticOnNhd.eval_polynomial gConst) b.2 (Set.mem_univ _)).comp analyticAt_snd)
      hv0 hlead_eq hconst_eq
  refine ⟨R', hR'_pos, r, w, e, hr_an, hw_an, hw0, hform, fun b hb i ↦ ?_⟩
  have hbm_ne : b.2 ^ d.factorial ≠ 0 := pow_ne_zero _ hb.2.2
  have hrootF : (F (b.1, b.2 ^ d.factorial)).eval (r i b) = 0 := by
    rw [(hfac b hb).2, Polynomial.eval_mul, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
  rw [hF_eval_eq (b.1, b.2 ^ d.factorial) hbm_ne, Polynomial.eval_mul, Polynomial.eval_C] at hrootF
  exact (mul_eq_zero.mp hrootF).resolve_left (pow_ne_zero M hbm_ne)

private lemma exists_rel_stability_of_power_asymptotic {R₀ : ℝ} (hR₀_pos : 0 < R₀)
    {A : ℂ → ℂ} {q : ℚ} {c : ℂ} (hc_ne : c ≠ 0)
    (hA_ne : ∀ z : ℂ, z ∈ Complex.slitPlane → R₀ < ‖z‖ → A z ≠ 0)
    (hA_asymp : ∀ ε > (0 : ℝ), ∃ R₁ ≥ R₀, ∀ z : ℂ, z ∈ Complex.slitPlane → R₁ < ‖z‖ →
      ‖A z / Complex.exp ((q : ℂ) * Complex.log z) - c‖ < ε) :
    ∀ (ε D : ℝ), 0 < ε → 0 < D → ∃ N ≥ R₀, ∀ z w : ℂ,
      z ∈ Complex.slitPlane → z + w ∈ Complex.slitPlane → |(z + w).arg - z.arg| < π →
      N ≤ ‖z‖ → ‖w‖ ≤ D → ‖A (z + w) - A z‖ < ε * ‖A z‖ := fun ε D hε hD ↦ by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  let δ₀ : ℝ := min (1 / 2) (ε / 6)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_half : δ₀ ≤ 1 / 2 := min_le_left _ _
  have hδ₀_eps : δ₀ ≤ ε / 6 := min_le_right _ _
  obtain ⟨R₁, hR₁_ge, hR₁⟩ := hA_asymp (δ₀ / 4 * ‖c‖) (by positivity)
  have hexp_cont : ContinuousAt (fun ζ : ℂ ↦ Complex.exp ((q : ℂ) * Complex.log (1 + ζ))) 0 := by
    have hlog1 : AnalyticAt ℂ Complex.log ((1 : ℂ) + 0) :=
      (analyticOnNhd_id.clog (fun _ hw ↦ hw)) _ (by simp [Complex.mem_slitPlane_iff])
    have hlog : ContinuousAt (fun ζ : ℂ ↦ Complex.log (1 + ζ)) 0 :=
      hlog1.continuousAt.comp (continuousAt_const.add continuousAt_id)
    exact Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hlog)
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hexp_cont (δ₀ / 4) (by positivity)
  let ρ' : ℝ := min ρ (1 / 2)
  have hρ'_pos : 0 < ρ' := lt_min hρ_pos (by norm_num)
  refine ⟨max (R₁ + D + 1) (D / ρ' + 1), by linarith [le_max_left (R₁ + D + 1) (D / ρ' + 1)],
    fun z w hz hzw harg hzN hwD ↦ ?_⟩
  have hz_gt_R₁ : R₁ < ‖z‖ := by linarith [le_max_left (R₁ + D + 1) (D / ρ' + 1)]
  have hzw_gt_R₁ : R₁ < ‖z + w‖ := by
    have hrev := norm_sub_norm_le z (-w); rw [sub_neg_eq_add, norm_neg] at hrev
    linarith [le_max_left (R₁ + D + 1) (D / ρ' + 1)]
  have hz_gt_R₀ : R₀ < ‖z‖ := hR₁_ge.trans_lt hz_gt_R₁
  have hz_pos : 0 < ‖z‖ := hR₀_pos.trans hz_gt_R₀
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hzw_ne : z + w ≠ 0 := norm_pos_iff.mp (hR₀_pos.trans (hR₁_ge.trans_lt hzw_gt_R₁))
  have hAz_ne : A z ≠ 0 := hA_ne z hz hz_gt_R₀
  have hwz_lt : ‖w / z‖ < ρ' := by
    rw [norm_div, div_lt_iff₀ hz_pos]
    have h1 : D / ρ' < ‖z‖ := by linarith [le_max_right (R₁ + D + 1) (D / ρ' + 1)]
    have h2 : D < ‖z‖ * ρ' := (div_lt_iff₀ hρ'_pos).mp h1
    linarith
  have hwz_half : ‖w / z‖ < 1 / 2 := hwz_lt.trans_le (min_le_right _ _)
  have hlog_sub : Complex.log (z + w) - Complex.log z = Complex.log (1 + w / z) := by
    have h1wz_ne : (1 : ℂ) + w / z ≠ 0 := fun h0 ↦ by
      have h1 : ‖w / z‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
      linarith
    have hexp_eq : Complex.exp (Complex.log (z + w) - Complex.log z) =
        Complex.exp (Complex.log (1 + w / z)) := by
      rw [Complex.exp_sub, Complex.exp_log hzw_ne, Complex.exp_log hz_ne,
        Complex.exp_log h1wz_ne]
      field_simp [hz_ne]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have him := congrArg Complex.im hk
    simp only [sub_im, Complex.log_im, add_im, mul_im, intCast_re, intCast_im,
      mul_re, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat,
      mul_zero, mul_one, zero_mul, sub_zero, add_zero] at him
    have h1wz_re : 0 < ((1 : ℂ) + w / z).re := by
      have hle := (abs_le.mp (Complex.abs_re_le_norm (w / z))).1
      simp only [add_re, one_re]; linarith
    have h1wz_arg : |((1 : ℂ) + w / z).arg| < π / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1wz_re)
    have hk0 : k = 0 := by
      have hbd1 : |(k : ℝ) * (2 * π)| < 2 * π := by
        have hdiff : (k : ℝ) * (2 * π) = ((z + w).arg - z.arg) - ((1 : ℂ) + w / z).arg := by
          linarith
        rw [hdiff]
        linarith [abs_sub ((z + w).arg - z.arg) ((1 : ℂ) + w / z).arg, Real.pi_pos]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hbd1
      have hk_int : |k| < 1 := by exact_mod_cast (show |(k : ℝ)| < 1 by nlinarith [Real.pi_pos])
      rcases abs_lt.mp hk_int with ⟨hkl, hkr⟩
      omega
    rw [hk, hk0]; simp
  let u := fun ζ : ℂ ↦ A ζ / Complex.exp ((q : ℂ) * Complex.log ζ)
  have huz := hR₁ z hz hz_gt_R₁
  have huzw := hR₁ (z + w) hzw hzw_gt_R₁
  have huz_lb : (1 / 2) * ‖c‖ < ‖u z‖ := by
    have hrev := norm_sub_norm_le c (c - u z)
    rw [sub_sub_cancel, norm_sub_rev] at hrev; nlinarith
  have huz_ne : u z ≠ 0 := norm_pos_iff.mp (by nlinarith)
  have hE_bound : ‖Complex.exp ((q : ℂ) * Complex.log (1 + w / z)) - 1‖ < δ₀ / 4 := by
    have hdist : dist (w / z) 0 < ρ := by
      rw [dist_zero_right]; exact hwz_lt.trans_le (min_le_left _ _)
    simpa [Complex.dist_eq] using hρ hdist
  have hratio : A (z + w) / A z =
      Complex.exp ((q : ℂ) * Complex.log (1 + w / z)) * (u (z + w) / u z) := by
    dsimp only [u]
    have hEz := Complex.exp_ne_zero ((q : ℂ) * Complex.log z)
    have hEzw := Complex.exp_ne_zero ((q : ℂ) * Complex.log (z + w))
    have hE_eq : Complex.exp ((q : ℂ) * Complex.log (1 + w / z)) =
        Complex.exp ((q : ℂ) * Complex.log (z + w)) /
        Complex.exp ((q : ℂ) * Complex.log z) := by
      rw [← hlog_sub, mul_sub, Complex.exp_sub]
    rw [hE_eq]
    field_simp [hAz_ne, hEz, hEzw]
  have hu_ratio : ‖u (z + w) / u z - 1‖ < δ₀ := by
    have hu_eq : u (z + w) / u z - 1 = ((u (z + w) - c) - (u z - c)) / u z := by
      field_simp [huz_ne]; ring
    rw [hu_eq, norm_div, div_lt_iff₀ (norm_pos_iff.mpr huz_ne)]
    have hnum : ‖(u (z + w) - c) - (u z - c)‖ < (δ₀ / 2) * ‖c‖ := by
      linarith [norm_sub_le (u (z + w) - c) (u z - c)]
    nlinarith
  have hratio_sub : ‖A (z + w) / A z - 1‖ < ε := by
    set E := Complex.exp ((q : ℂ) * Complex.log (1 + w / z))
    set U := u (z + w) / u z
    rw [show A (z + w) / A z - 1 = (E - 1) * (U - 1) + (E - 1) + (U - 1) by rw [hratio]; ring]
    have h1 : ‖E - 1‖ * ‖U - 1‖ < (δ₀ / 4) * δ₀ :=
      mul_lt_mul'' hE_bound hu_ratio (norm_nonneg _) (norm_nonneg _)
    calc ‖(E - 1) * (U - 1) + (E - 1) + (U - 1)‖
      _ ≤ ‖(E - 1) * (U - 1)‖ + ‖E - 1‖ + ‖U - 1‖ := by
        linarith [norm_add_le ((E - 1) * (U - 1) + (E - 1)) (U - 1),
          norm_add_le ((E - 1) * (U - 1)) (E - 1)]
      _ = ‖E - 1‖ * ‖U - 1‖ + ‖E - 1‖ + ‖U - 1‖ := by rw [norm_mul]
      _ < (δ₀ / 4) * δ₀ + (δ₀ / 4) + δ₀ := by linarith
      _ ≤ ε := by nlinarith
  rw [show A (z + w) - A z = (A (z + w) / A z - 1) * A z by field_simp [hAz_ne], norm_mul]
  exact mul_lt_mul_of_pos_right hratio_sub (norm_pos_iff.mpr hAz_ne)

/-- **Existence and asymptotics of an algebraic branch at infinity**:
for any irreducible bivariate polynomial $p \in \mathbb{C}[X, Y]$ depending on $Y$ and not in
$\mathbb{C} \cdot Y$, there exist a radius $R_0 > 0$, a holomorphic function $A : \mathbb{C} \to
\mathbb{C}$ on $\{z \in \text{slitPlane} \mid \|z\| > R_0\}$, a rational exponent
$q \in \mathbb{Q}$, and a nonzero leading constant $c \in \mathbb{C}^\times$ such that:
1. $p(z, A(z)) = 0$ and $A(z) \neq 0$ for all $z \in \text{slitPlane}$ with $\|z\| > R_0$;
2. $A(z) / \exp(q \log z) \to c$ as $\|z\| \to \infty$ within the slit plane;
3. For any $\varepsilon, D > 0$, there exists $N \ge R_0$ such that for all $z, w \in \mathbb{C}$
   with $z, z + w \in \text{slitPlane}$, $|\arg(z + w) - \arg(z)| < \pi$, $\|z\| \ge N$, and
   $\|w\| \le D$, we have $\|A(z + w) - A(z)\| < \varepsilon \|A(z)\|$. -/
theorem exists_algBranch_at_infinity {p : MvPolynomial (Fin 2) ℂ}
    (hp : Irreducible p) (hY : p.degreeOf 1 ≠ 0)
    (hnotY : ¬ ∃ c : ℂ, p = MvPolynomial.C c * MvPolynomial.X 1) :
    ∃ (R₀ : ℝ) (_ : 0 < R₀) (A : ℂ → ℂ) (q : ℚ) (c : ℂ),
      c ≠ 0 ∧
      AnalyticOnNhd ℂ A {z : ℂ | z ∈ Complex.slitPlane ∧ R₀ < ‖z‖} ∧
      (∀ z : ℂ, z ∈ Complex.slitPlane → R₀ < ‖z‖ →
        MvPolynomial.eval ![z, A z] p = 0 ∧ A z ≠ 0) ∧
      (∀ ε > (0 : ℝ), ∃ R₁ ≥ R₀, ∀ z : ℂ, z ∈ Complex.slitPlane → R₁ < ‖z‖ →
        ‖A z / Complex.exp ((q : ℂ) * Complex.log z) - c‖ < ε) ∧
      (∀ (ε D : ℝ), 0 < ε → 0 < D → ∃ N ≥ R₀, ∀ z w : ℂ,
        z ∈ Complex.slitPlane → z + w ∈ Complex.slitPlane →
        |(z + w).arg - z.arg| < π →
        N ≤ ‖z‖ → ‖w‖ ≤ D → ‖A (z + w) - A z‖ < ε * ‖A z‖) := by
  classical
  let Q := toPolyInY p
  set d := Q.natDegree
  have hd_pos : 0 < d := toPolyInY_natDegree_pos hY
  obtain ⟨R', hR'_pos, r, w, e, hr_an, hw_an, hw0, hform, hrootQ⟩ :=
    exists_reciprocal_nonmonic_laurent
      (Polynomial.leadingCoeff_ne_zero.mpr (toPolyInY_ne_zero hp.ne_zero))
      (toPolyInY_coeff_zero_ne_zero hp hnotY)
      (toPolyInY_discr_ne_zero hp)
  let i0 : Fin d := ⟨0, hd_pos⟩
  let m : ℕ := d.factorial
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'
  let t : ℂ → ℂ := fun z ↦ Complex.exp (-(Complex.log z / (m : ℂ)))
  have ht_pow : ∀ z : ℂ, z ≠ 0 → (t z) ^ m = z⁻¹ := fun z hz ↦ by
    dsimp only [t]; rw [← Complex.exp_nat_mul]
    rw [show (m : ℂ) * -(Complex.log z / (m : ℂ)) = -Complex.log z by field_simp [hm_ne],
      Complex.exp_neg, Complex.exp_log hz]
  have ht_norm : ∀ z : ℂ, z ≠ 0 → ‖t z‖ ^ m = ‖z‖⁻¹ := fun z hz ↦ by
    rw [← norm_pow, ht_pow z hz, norm_inv]
  let R₀ : ℝ := (R' ^ m)⁻¹
  have hR₀_pos : 0 < R₀ := by positivity
  have ht_mem_ball : ∀ z : ℂ, R₀ < ‖z‖ → t z ∈ ball (0 : ℂ) R' \ {0} := fun z hz ↦ by
    have hz_pos : 0 < ‖z‖ := hR₀_pos.trans hz
    refine ⟨?_, Complex.exp_ne_zero _⟩
    rw [mem_ball_zero_iff]
    refine lt_of_pow_lt_pow_left₀ m hR'_pos.le ?_
    rw [ht_norm z (norm_pos_iff.mp hz_pos)]
    exact (inv_lt_iff_one_lt_mul₀ hz_pos).mpr <| by
      have h1 : (R' ^ m)⁻¹ * R' ^ m = 1 := inv_mul_cancel₀ (pow_ne_zero m hR'_pos.ne')
      nlinarith [pow_pos hR'_pos m]
  let A : ℂ → ℂ := fun z ↦ r i0 (0, t z)
  let q : ℚ := -((e i0 : ℚ) / (m : ℚ))
  let c : ℂ := w i0 (0, 0)
  have hc_ne : c ≠ 0 := hw0 i0 (0, 0) ⟨Set.mem_univ _, mem_ball_self hR'_pos⟩
  have hA_an : AnalyticOnNhd ℂ A {z : ℂ | z ∈ Complex.slitPlane ∧ R₀ < ‖z‖} := fun z hz ↦ by
    have hlog : AnalyticAt ℂ Complex.log z := (analyticOnNhd_id.clog (fun _ hw ↦ hw)) z hz.1
    have ht_at : AnalyticAt ℂ t z := ((hlog.div analyticAt_const hm_ne).neg).cexp
    have hpair : AnalyticAt ℂ (fun w : ℂ ↦ ((0 : Fin 0 → ℂ), t w)) z :=
      analyticAt_const.prod ht_at
    exact AnalyticAt.comp (g := r i0) (f := fun w : ℂ ↦ ((0 : Fin 0 → ℂ), t w))
      (hr_an i0 (0, t z) ⟨Set.mem_univ _, ht_mem_ball z hz.2⟩) hpair
  have hA_form : ∀ z : ℂ, R₀ < ‖z‖ →
      A z = Complex.exp ((q : ℂ) * Complex.log z) * w i0 (0, t z) := fun z hz ↦ by
    dsimp only [A]; rw [hform (0, t z) ⟨Set.mem_univ _, ht_mem_ball z hz⟩ i0]
    congr 1; dsimp only [t]; rw [← Complex.exp_int_mul]; congr 1
    have hq_cast : (q : ℂ) = -((e i0 : ℂ) / (m : ℂ)) := by dsimp only [q]; push_cast; rfl
    rw [hq_cast]; ring
  have hA_root : ∀ z : ℂ, z ∈ Complex.slitPlane → R₀ < ‖z‖ →
      MvPolynomial.eval ![z, A z] p = 0 ∧ A z ≠ 0 := fun z _ hz ↦ by
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (hR₀_pos.trans hz)
    have htz := ht_mem_ball z hz
    have hroot := hrootQ (0, t z) ⟨Set.mem_univ _, htz⟩ i0
    rw [ht_pow z hz_ne, inv_inv, toPolyInY_eval p z (A z)] at hroot
    refine ⟨hroot, ?_⟩
    rw [hA_form z hz]
    exact mul_ne_zero (Complex.exp_ne_zero _) (hw0 i0 (0, t z) ⟨Set.mem_univ _, htz.1⟩)
  have hA_asymp : ∀ ε > (0 : ℝ), ∃ R₁ ≥ R₀, ∀ z : ℂ, z ∈ Complex.slitPlane → R₁ < ‖z‖ →
      ‖A z / Complex.exp ((q : ℂ) * Complex.log z) - c‖ < ε := fun ε hε ↦ by
    have hw_cont : ContinuousAt (fun u : ℂ ↦ w i0 (0, u)) 0 :=
      ((hw_an i0 (0, 0) ⟨Set.mem_univ _, mem_ball_self hR'_pos⟩).comp
        (analyticAt_const.prod analyticAt_id)).continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hw_cont ε hε
    let δ' : ℝ := min δ R'
    have hδ'_pos : 0 < δ' := lt_min hδ_pos hR'_pos
    refine ⟨max R₀ ((δ' ^ m)⁻¹), le_max_left _ _, fun z _ hz ↦ ?_⟩
    have hzR₀ : R₀ < ‖z‖ := (le_max_left _ _).trans_lt hz
    have hzδ' : (δ' ^ m)⁻¹ < ‖z‖ := (le_max_right _ _).trans_lt hz
    have hz_pos : 0 < ‖z‖ := hR₀_pos.trans hzR₀
    rw [hA_form z hzR₀, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    have ht_lt : ‖t z‖ < δ' := lt_of_pow_lt_pow_left₀ m hδ'_pos.le <| by
      rw [ht_norm z (norm_pos_iff.mp hz_pos)]
      exact (inv_lt_iff_one_lt_mul₀ hz_pos).mpr <| by
        have h1 : (δ' ^ m)⁻¹ * δ' ^ m = 1 := inv_mul_cancel₀ (pow_ne_zero m hδ'_pos.ne')
        nlinarith [pow_pos hδ'_pos m]
    have hdist : dist (t z) 0 < δ := by
      rw [dist_zero_right]; exact ht_lt.trans_le (min_le_left _ _)
    simpa [c, Complex.dist_eq] using hδ hdist
  exact ⟨R₀, hR₀_pos, A, q, c, hc_ne, hA_an, hA_root, hA_asymp,
    exists_rel_stability_of_power_asymptotic hR₀_pos hc_ne (fun z hz hzn ↦ (hA_root z hz hzn).2)
      hA_asymp⟩

end AlgebraicBranchesAtInfinity

end Papers.arxiv_2310_01658
