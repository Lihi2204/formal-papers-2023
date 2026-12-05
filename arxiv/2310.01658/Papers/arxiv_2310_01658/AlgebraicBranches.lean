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

public import Papers.arxiv_2310_01658.Polydisks
public import Papers.arxiv_2310_01658.PrimitiveParametrization

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2310_01658.HomogeneousNonvanishing
import TauCeti.Analysis.Analytic.ConstantOrder.Basic
import TauCeti.Analysis.Analytic.FactorOrder
import TauCeti.Analysis.Analytic.Laurent.Global
import TauCeti.Analysis.Polynomial.Puiseux.Laurent.Factorization
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Multivariable Algebraic Puiseux Branches at Infinity

Formalization of the multivariable Puiseux algebraic branch construction on sector polydisks
`sectorPolydisk` (Section 4.1, lines 984–996, and Lemma 4.3, lines 1036–1051) of Sebastian Eterović
and Adele Padgett, *Some equations involving the gamma function*, `arXiv:2310.01658`
(`transAMS.tex`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.01658».exists_analyticBranches_at_infinity`: for a prime ideal
  `P ⊆ ℂ[X₁..X_n, Y₁..Y_n]` with dominant first projection and no zero `Y_i`-coordinate, constructs
  a sector polydisk `D_{θ,η}(c, ε)` in `(0, π/2)^n` and holomorphic algebraic branches `A₁..A_n`
  parametrizing `Z(P)` with non-vanishing leading Puiseux asymptotics and Lemma 4.3 oscillation
  `< 1 / 4`.

## Source correspondence

- Section 4.1 algebraic-branch parametrization & Lemma 4.3 (`transAMS.tex`, lines 984–996,
  1036–1051): `exists_analyticBranches_at_infinity`.

-/

public section

namespace Papers.arxiv_2310_01658

open Filter Metric MvPolynomial Polynomial Set Topology

section AnalyticBranches

private lemma exists_homog_polyFamily_at_infinity {m : ℕ}
    (Mpoly : Polynomial (MvPolynomial (Fin (m + 1)) ℂ))
    {degLc degC0 : ℕ} {PLc PC0 : MvPolynomial (Option (Fin m)) ℂ}
    {c0' : Fin m → ℂ} {R₀ : ℝ}
    (hPLc_an : AnalyticOnNhd ℂ
      (fun b : (Fin m → ℂ) × ℂ ↦ MvPolynomial.eval (Option.elim' b.2 b.1) PLc) Set.univ)
    (hPC0_an : AnalyticOnNhd ℂ
      (fun b : (Fin m → ℂ) × ℂ ↦ MvPolynomial.eval (Option.elim' b.2 b.1) PC0) Set.univ)
    (hPLc_eq : ∀ u (t : ℂ), t ≠ 0 →
      MvPolynomial.eval (Fin.lastCases t⁻¹ (fun k ↦ u k * t⁻¹)) Mpoly.leadingCoeff =
        t⁻¹ ^ degLc * MvPolynomial.eval (Option.elim' t u) PLc)
    (hPC0_eq : ∀ u (t : ℂ), t ≠ 0 →
      MvPolynomial.eval (Fin.lastCases t⁻¹ (fun k ↦ u k * t⁻¹)) (Mpoly.coeff 0) =
        t⁻¹ ^ degC0 * MvPolynomial.eval (Option.elim' t u) PC0) :
    ∃ (K_M : ℕ) (Ffam : (Fin m → ℂ) × ℂ → Polynomial ℂ),
      degLc ≤ K_M ∧ degC0 ≤ K_M ∧
      (∀ i ≤ Mpoly.natDegree,
        AnalyticOnNhd ℂ (fun b ↦ (Ffam b).coeff i) (ball c0' R₀ ×ˢ ball (0 : ℂ) R₀)) ∧
      (∀ b : (Fin m → ℂ) × ℂ, b.2 ≠ 0 →
        Ffam b = Polynomial.C (b.2 ^ K_M) *
          Mpoly.map (MvPolynomial.eval (Fin.lastCases b.2⁻¹ (fun j ↦ b.1 j * b.2⁻¹)))) ∧
      (∀ b ∈ ball c0' R₀ ×ˢ ball (0 : ℂ) R₀,
        (Ffam b).coeff Mpoly.natDegree =
          b.2 ^ (K_M - degLc) * MvPolynomial.eval (Option.elim' b.2 b.1) PLc) ∧
      (∀ b ∈ ball c0' R₀ ×ˢ ball (0 : ℂ) R₀,
        (Ffam b).coeff 0 =
          b.2 ^ (K_M - degC0) * MvPolynomial.eval (Option.elim' b.2 b.1) PC0) := by
  classical
  let degM : ℕ := Mpoly.natDegree
  let K_M : ℕ := max (max degLc degC0) (Mpoly.support.sup fun i ↦ (Mpoly.coeff i).totalDegree)
  have hKM_ge : ∀ i ≤ degM, (Mpoly.coeff i).totalDegree ≤ K_M := fun i _ ↦ by
    by_cases h0 : Mpoly.coeff i = 0
    · simp [h0]
    · exact (Finset.le_sup (f := fun j ↦ (Mpoly.coeff j).totalDegree)
        (Polynomial.mem_support_iff.mpr h0)).trans (le_max_right _ _)
  have hdegLc_le : degLc ≤ K_M := (le_max_left _ _).trans (le_max_left _ _)
  have hdegC0_le : degC0 ≤ K_M := (le_max_right _ _).trans (le_max_left _ _)
  let coeffExt : ℕ → (Fin m → ℂ) × ℂ → ℂ := fun i b ↦
    ∑ d ∈ (Mpoly.coeff i).support,
      (Mpoly.coeff i).coeff d * b.2 ^ (K_M - (d.sum fun _ e ↦ e)) *
        ∏ j : Fin m, b.1 j ^ d j.castSucc
  have hcoeffExt_an : ∀ i, AnalyticOnNhd ℂ (coeffExt i) Set.univ := fun i b _ ↦
    analyticAt_finset_sum (Mpoly.coeff i).support fun d _ ↦
      (analyticAt_const.mul (analyticAt_snd.pow _)).mul
        (analyticAt_finset_prod Finset.univ fun j _ ↦
          ((analyticAt_pi_coord j b.1).comp analyticAt_fst).pow _)
  have hcoeffExt_eq : ∀ i ≤ degM, ∀ b : (Fin m → ℂ) × ℂ, b.2 ≠ 0 →
      coeffExt i b = b.2 ^ K_M *
        MvPolynomial.eval (Fin.lastCases b.2⁻¹ (fun j ↦ b.1 j * b.2⁻¹)) (Mpoly.coeff i) := by
    intro i hi b ht
    rw [MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_le : (d.sum fun _ e ↦ e) ≤ K_M := (MvPolynomial.le_totalDegree hd).trans (hKM_ge i hi)
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_pow, Finset.prod_mul_distrib]
    have hsum_d : (d.sum fun _ e ↦ e) = (∑ j : Fin m, d j.castSucc) + d (Fin.last m) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_castSucc]
    have hpow_t : b.2 ^ K_M * ((∏ j : Fin m, (b.2⁻¹) ^ d j.castSucc) * (b.2⁻¹) ^ d (Fin.last m)) =
        b.2 ^ (K_M - (d.sum fun _ e ↦ e)) := by
      rw [Finset.prod_pow_eq_pow_sum, ← pow_add, ← hsum_d]
      have h1 : b.2 ^ K_M = b.2 ^ (K_M - (d.sum fun _ e ↦ e)) * b.2 ^ (d.sum fun _ e ↦ e) := by
        rw [← pow_add, Nat.sub_add_cancel hd_le]
      rw [h1, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]
    linear_combination
      -((Mpoly.coeff i).coeff d * (∏ j : Fin m, b.1 j ^ d j.castSucc)) * hpow_t
  let Ffam : (Fin m → ℂ) × ℂ → Polynomial ℂ := fun b ↦
    ∑ i ∈ Finset.range (degM + 1), Polynomial.monomial i (coeffExt i b)
  have hFfam_coeff : ∀ b i, (Ffam b).coeff i = if i ≤ degM then coeffExt i b else 0 := fun b i ↦ by
    rw [show (Ffam b).coeff i = ∑ k ∈ Finset.range (degM + 1),
      (Polynomial.monomial k (coeffExt k b)).coeff i from map_sum (Polynomial.lcoeff ℂ i) _ _]
    by_cases hi : i ≤ degM
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hi), Finset.sum_eq_single i]
      · simp [Polynomial.coeff_monomial]
      · intro k _ hki; simp [Polynomial.coeff_monomial, hki]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have : k ≠ i := by have := Finset.mem_range.mp hk; omega
      simp [Polynomial.coeff_monomial, this]
  have hcoeff_homog : ∀ (idx degI : ℕ) (P : MvPolynomial (Option (Fin m)) ℂ),
      idx ≤ degM → degI ≤ K_M →
      AnalyticOnNhd ℂ (fun b : (Fin m → ℂ) × ℂ ↦ MvPolynomial.eval (Option.elim' b.2 b.1) P)
        Set.univ →
      (∀ u (t : ℂ), t ≠ 0 →
        MvPolynomial.eval (Fin.lastCases t⁻¹ (fun k ↦ u k * t⁻¹)) (Mpoly.coeff idx) =
          t⁻¹ ^ degI * MvPolynomial.eval (Option.elim' t u) P) →
      ∀ b ∈ ball c0' R₀ ×ˢ ball (0 : ℂ) R₀,
        (Ffam b).coeff idx = b.2 ^ (K_M - degI) * MvPolynomial.eval (Option.elim' b.2 b.1) P := by
    intro idx degI P hidx hdegI hP_an hP_eq
    have hEqOn : Set.EqOn (coeffExt idx)
        (fun b ↦ b.2 ^ (K_M - degI) * MvPolynomial.eval (Option.elim' b.2 b.1) P)
        ((ball c0' R₀ ×ˢ ball 0 R₀) ∩ (Set.univ ×ˢ ({(0 : ℂ)}ᶜ : Set ℂ))) := fun b hb ↦ by
      have ht : b.2 ≠ 0 := hb.2.2
      dsimp only
      rw [hcoeffExt_eq idx hidx b ht, hP_eq b.1 b.2 ht, ← mul_assoc]
      congr 1
      have hsplit : b.2 ^ K_M = b.2 ^ (K_M - degI) * b.2 ^ degI := by
        rw [← pow_add, Nat.sub_add_cancel hdegI]
      rw [hsplit, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]
    have hdense := (dense_univ.prod (dense_compl_singleton (0 : ℂ))).open_subset_closure_inter
      (isOpen_ball.prod isOpen_ball : IsOpen (ball c0' R₀ ×ˢ ball (0 : ℂ) R₀))
    have hfull := hEqOn.of_subset_closure
      ((hcoeffExt_an idx).mono (Set.subset_univ _)).continuousOn
      ((continuousOn_snd.pow _).mul (hP_an.continuousOn.mono (Set.subset_univ _)))
      Set.inter_subset_left hdense
    intro b hb
    rw [hFfam_coeff, ite_eq_left_of_eq_true _ _ (eq_true hidx)]
    exact hfull hb
  refine ⟨K_M, Ffam, hdegLc_le, hdegC0_le, fun i hi ↦ ?_, fun b ht ↦ ?_,
    hcoeff_homog degM degLc PLc le_rfl hdegLc_le hPLc_an hPLc_eq,
    hcoeff_homog 0 degC0 PC0 (Nat.zero_le _) hdegC0_le hPC0_an hPC0_eq⟩
  · have hEq : (fun b ↦ (Ffam b).coeff i) = coeffExt i := funext fun b ↦ by
      rw [hFfam_coeff, ite_eq_left_of_eq_true _ _ (eq_true hi)]
    exact hEq ▸ (hcoeffExt_an i).mono (Set.subset_univ _)
  · ext i
    rw [hFfam_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    by_cases hi : i ≤ degM
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hi), hcoeffExt_eq i hi b ht]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hi),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp only [degM] at hi; omega),
        map_zero, mul_zero]

/-- Helper: given a polynomial `Mpoly ∈ ℂ[X₁,…,X_{m+1}][W]` of degree `degM ≥ 1` whose leading
coefficient, constant coefficient, and discriminant have homogenized top parts nonvanishing on
`ball c0' R₀ ×ˢ ball 0 R₀`, construct a Puiseux Laurent root `r₀(u, s) = s ^ e₀ * w₀(u, s)` after
substituting `t = s ^ degM!`. -/
private lemma exists_puiseux_root_at_infinity {m : ℕ}
    (Mpoly : Polynomial (MvPolynomial (Fin (m + 1)) ℂ)) (hMdeg_pos : 1 ≤ Mpoly.natDegree)
    {degLc degC0 degDis : ℕ} {PLc PC0 PDis : MvPolynomial (Option (Fin m)) ℂ}
    {c0' : Fin m → ℂ} {R₀ : ℝ} (hR₀_pos : 0 < R₀)
    (hPLc_an : AnalyticOnNhd ℂ
      (fun b : (Fin m → ℂ) × ℂ ↦ MvPolynomial.eval (Option.elim' b.2 b.1) PLc) Set.univ)
    (hPC0_an : AnalyticOnNhd ℂ
      (fun b : (Fin m → ℂ) × ℂ ↦ MvPolynomial.eval (Option.elim' b.2 b.1) PC0) Set.univ)
    (hPLc_ball : ∀ b ∈ ball c0' R₀ ×ˢ ball (0 : ℂ) R₀,
      MvPolynomial.eval (Option.elim' b.2 b.1) PLc ≠ 0)
    (hPC0_ball : ∀ b ∈ ball c0' R₀ ×ˢ ball (0 : ℂ) R₀,
      MvPolynomial.eval (Option.elim' b.2 b.1) PC0 ≠ 0)
    (hPDis_ball : ∀ b ∈ ball c0' R₀ ×ˢ ball (0 : ℂ) R₀,
      MvPolynomial.eval (Option.elim' b.2 b.1) PDis ≠ 0)
    (hPLc_eq : ∀ u (t : ℂ), t ≠ 0 →
      MvPolynomial.eval (Fin.lastCases t⁻¹ (fun k ↦ u k * t⁻¹)) Mpoly.leadingCoeff =
        t⁻¹ ^ degLc * MvPolynomial.eval (Option.elim' t u) PLc)
    (hPC0_eq : ∀ u (t : ℂ), t ≠ 0 →
      MvPolynomial.eval (Fin.lastCases t⁻¹ (fun k ↦ u k * t⁻¹)) (Mpoly.coeff 0) =
        t⁻¹ ^ degC0 * MvPolynomial.eval (Option.elim' t u) PC0)
    (hPDis_eq : ∀ u (t : ℂ), t ≠ 0 →
      MvPolynomial.eval (Fin.lastCases t⁻¹ (fun k ↦ u k * t⁻¹)) Mpoly.discr =
        t⁻¹ ^ degDis * MvPolynomial.eval (Option.elim' t u) PDis) :
    ∃ (R₁ : ℝ) (r₀ w₀ : (Fin m → ℂ) × ℂ → ℂ) (e₀ : ℤ),
      0 < R₁ ∧ R₁ ^ Mpoly.natDegree.factorial ≤ R₀ ∧
      AnalyticOnNhd ℂ w₀ (ball c0' R₀ ×ˢ ball (0 : ℂ) R₁) ∧
      (∀ b ∈ ball c0' R₀ ×ˢ (ball (0 : ℂ) R₁ \ {0}), r₀ b = b.2 ^ e₀ * w₀ b) ∧
      (∀ b ∈ ball c0' R₀ ×ˢ (ball (0 : ℂ) R₁ \ {0}),
        Polynomial.eval (r₀ b)
          (Mpoly.map (MvPolynomial.eval
            (Fin.lastCases (b.2 ^ Mpoly.natDegree.factorial)⁻¹
              (fun j ↦ b.1 j * (b.2 ^ Mpoly.natDegree.factorial)⁻¹)))) = 0) := by
  classical
  let degM : ℕ := Mpoly.natDegree
  obtain ⟨K_M, Ffam, -, -, hFfam_an, hFfam_eq_map, hlead_eq, hconst_eq⟩ :=
    exists_homog_polyFamily_at_infinity Mpoly (c0' := c0') (R₀ := R₀)
      hPLc_an hPC0_an hPLc_eq hPC0_eq
  have hmap_deg : ∀ b ∈ ball c0' R₀ ×ˢ (ball (0 : ℂ) R₀ \ {0}),
      (Mpoly.map (MvPolynomial.eval (Fin.lastCases b.2⁻¹ (fun j ↦ b.1 j * b.2⁻¹)))).natDegree =
        degM := fun b hb ↦
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ <| by
      rw [hPLc_eq b.1 b.2 hb.2.2]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb.2.2)) (hPLc_ball b ⟨hb.1, hb.2.1⟩)
  have hFfam_deg : ∀ b ∈ ball c0' R₀ ×ˢ (ball (0 : ℂ) R₀ \ {0}), (Ffam b).natDegree = degM :=
    fun b hb ↦ by
      rw [hFfam_eq_map b hb.2.2, Polynomial.natDegree_C_mul (pow_ne_zero K_M hb.2.2)]
      exact hmap_deg b hb
  have hFfam_discr : ∀ b ∈ ball c0' R₀ ×ˢ (ball (0 : ℂ) R₀ \ {0}), (Ffam b).discr ≠ 0 :=
    fun b hb ↦ by
      rw [hFfam_eq_map b hb.2.2, TauCeti.discr_C_mul _ (pow_ne_zero K_M hb.2.2),
        Polynomial.discr_map_of_natDegree_eq _ (hmap_deg b hb), hPDis_eq b.1 b.2 hb.2.2]
      exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero K_M hb.2.2))
        (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb.2.2)) (hPDis_ball b ⟨hb.1, hb.2.1⟩))
  let : ContractibleSpace (ball c0' R₀) :=
    (convex_ball c0' R₀).contractibleSpace ⟨c0', mem_ball_self hR₀_pos⟩
  let : SimplyConnectedSpace (ball c0' R₀) := SimplyConnectedSpace.ofContractible _
  obtain ⟨R₁, hR₁_pos, hR₁_fit, rBranch, _, _, _, hr_fac, eBranch, wBranch,
    _, hw_an, _, hr_form⟩ :=
    TauCeti.Polynomial.exists_analyticOnNhd_nonmonic_laurent (U := ball c0' R₀)
      (F := Ffam) (d := degM) (a := K_M - degLc) (c := K_M - degC0) (R := R₀)
      (u := fun b ↦ MvPolynomial.eval (Option.elim' b.2 b.1) PLc)
      (v := fun b ↦ MvPolynomial.eval (Option.elim' b.2 b.1) PC0)
      isOpen_ball hR₀_pos hFfam_an hFfam_deg hFfam_discr
      (hPLc_an.mono (Set.subset_univ _)) hPLc_ball
      (hPC0_an.mono (Set.subset_univ _)) hPC0_ball
      hlead_eq hconst_eq
  let idx0 : Fin degM := ⟨0, hMdeg_pos⟩
  refine ⟨R₁, rBranch idx0, wBranch idx0, eBranch idx0, hR₁_pos, hR₁_fit, hw_an idx0,
    fun b hb ↦ hr_form b hb idx0, fun b hb ↦ ?_⟩
  have hsk0 : b.2 ^ degM.factorial ≠ 0 := pow_ne_zero _ hb.2.2
  have hFeval : Polynomial.eval (rBranch idx0 b) (Ffam (b.1, b.2 ^ degM.factorial)) = 0 := by
    rw [(hr_fac b hb).2, Polynomial.eval_mul, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ idx0) (by simp), mul_zero]
  rw [hFfam_eq_map (b.1, b.2 ^ degM.factorial) hsk0, Polynomial.eval_mul,
    Polynomial.eval_C] at hFeval
  exact (mul_eq_zero.mp hFeval).resolve_left (pow_ne_zero K_M hsk0)

/-- Helper: given analytic `GN, GQ` on `ball c0' R₀ ×ˢ ball 0 R₁` whose product equals
`b.2 ^ E_int * uDH b` off `b.2 = 0` with `uDH` analytic and nonzero at `(c0', 0)`, extract a
local power-times-unit factorization `GN b = b.2 ^ mN * uN b` near `(c0', 0)`. -/
private lemma exists_local_factor_pow_mul_unit {m : ℕ} {c0' : Fin m → ℂ} {R₀ R₁ : ℝ}
    (hR₀_pos : 0 < R₀) (hR₁_pos : 0 < R₁)
    {GN GQ uDH : (Fin m → ℂ) × ℂ → ℂ} {E_int : ℤ}
    (hGN_an : AnalyticOnNhd ℂ GN (ball c0' R₀ ×ˢ ball (0 : ℂ) R₁))
    (hGQ_an : AnalyticOnNhd ℂ GQ (ball c0' R₀ ×ˢ ball (0 : ℂ) R₁))
    (huDH_an : AnalyticOnNhd ℂ uDH (ball c0' R₀ ×ˢ ball (0 : ℂ) R₁))
    (huDH_ne0 : uDH (c0', (0 : ℂ)) ≠ 0)
    (hprod_eq : ∀ b ∈ ball c0' R₀ ×ˢ (ball (0 : ℂ) R₁ \ {0}),
      GN b * GQ b = b.2 ^ E_int * uDH b) :
    ∃ (mN : ℕ) (uN : (Fin m → ℂ) × ℂ → ℂ),
      AnalyticAt ℂ uN (c0', (0 : ℂ)) ∧ uN (c0', (0 : ℂ)) ≠ 0 ∧
      ∀ᶠ b in 𝓝 (c0', (0 : ℂ)), GN b = b.2 ^ mN * uN b := by
  have hc0_mem : (c0', (0 : ℂ)) ∈ ball c0' R₀ ×ˢ ball (0 : ℂ) R₁ :=
    ⟨mem_ball_self hR₀_pos, mem_ball_self hR₁_pos⟩
  have hDH_at : AnalyticAt ℂ uDH (c0', (0 : ℂ)) := huDH_an _ hc0_mem
  have hE_nonneg : 0 ≤ E_int := by
    by_contra hneg
    push Not at hneg
    let mNeg : ℕ := Int.toNat (-E_int)
    have hmNeg_pos : 0 < mNeg := by omega
    have hE_eq : E_int = -(mNeg : ℤ) := by omega
    have hcont_prod : ContinuousAt (fun s : ℂ ↦ GN (c0', s) * GQ (c0', s)) 0 :=
      ((hGN_an _ hc0_mem).mul (hGQ_an _ hc0_mem)).continuousAt.comp
        (continuous_const.prodMk continuous_id).continuousAt
    have hcont_uDH : ContinuousAt (fun s : ℂ ↦ uDH (c0', s)) 0 :=
      hDH_at.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
    have hmul_zero : Filter.Tendsto (fun s : ℂ ↦ s ^ mNeg * (GN (c0', s) * GQ (c0', s)))
        (𝓝[≠] 0) (𝓝 0) := by
      have ht1 : Filter.Tendsto (fun s : ℂ ↦ s ^ mNeg) (𝓝[≠] 0) (𝓝 0) := by
        have h1 : Filter.Tendsto (fun s : ℂ ↦ s ^ mNeg) (𝓝 (0 : ℂ)) (𝓝 ((0 : ℂ) ^ mNeg)) :=
          (continuous_pow mNeg).tendsto (0 : ℂ)
        rw [zero_pow hmNeg_pos.ne'] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      have ht2 : Filter.Tendsto (fun s : ℂ ↦ GN (c0', s) * GQ (c0', s))
          (𝓝[≠] 0) (𝓝 (GN (c0', 0) * GQ (c0', 0))) :=
        hcont_prod.tendsto.mono_left nhdsWithin_le_nhds
      simpa using ht1.mul ht2
    have heq_ev : (fun s : ℂ ↦ s ^ mNeg * (GN (c0', s) * GQ (c0', s))) =ᶠ[𝓝[≠] 0]
        (fun s : ℂ ↦ uDH (c0', s)) := by
      rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR₁_pos] with s hs hs0
      have hb : (c0', s) ∈ ball c0' R₀ ×ˢ (ball 0 R₁ \ {0}) := ⟨mem_ball_self hR₀_pos, hs, hs0⟩
      rw [hprod_eq (c0', s) hb, hE_eq, zpow_neg, zpow_natCast, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero mNeg hs0), one_mul]
    have ht_uDH : Filter.Tendsto (fun s : ℂ ↦ uDH (c0', s)) (𝓝[≠] 0) (𝓝 (uDH (c0', 0))) :=
      hcont_uDH.tendsto.mono_left nhdsWithin_le_nhds
    exact huDH_ne0 (tendsto_nhds_unique ht_uDH (hmul_zero.congr' heq_ev))
  let E_nat : ℕ := Int.toNat E_int
  have hE_nat : (E_nat : ℤ) = E_int := Int.toNat_of_nonneg hE_nonneg
  have hprod_nhds : ∀ᶠ b in 𝓝 (c0', (0 : ℂ)), GN b * GQ b = b.2 ^ E_nat * uDH b := by
    have hopen : IsOpen (ball c0' R₀ ×ˢ ball (0 : ℂ) R₁) := isOpen_ball.prod isOpen_ball
    have hEqOn : Set.EqOn (fun b ↦ GN b * GQ b) (fun b ↦ b.2 ^ E_nat * uDH b)
        ((ball c0' R₀ ×ˢ ball (0 : ℂ) R₁) ∩ (Set.univ ×ˢ ({(0 : ℂ)}ᶜ : Set ℂ))) := by
      intro b hb
      have h1 := hprod_eq b ⟨hb.1.1, hb.1.2, hb.2.2⟩
      rwa [← hE_nat, zpow_natCast] at h1
    have hdense := (dense_univ.prod (dense_compl_singleton (0 : ℂ))).open_subset_closure_inter
      hopen
    have hc1 : ContinuousOn (fun b ↦ GN b * GQ b) (ball c0' R₀ ×ˢ ball (0 : ℂ) R₁) :=
      (hGN_an.mul hGQ_an).continuousOn
    have hc2 : ContinuousOn (fun b ↦ b.2 ^ E_nat * uDH b) (ball c0' R₀ ×ˢ ball (0 : ℂ) R₁) :=
      ((continuous_snd.pow E_nat).continuousOn).mul huDH_an.continuousOn
    exact Filter.mem_of_superset (hopen.mem_nhds hc0_mem)
      (hEqOn.of_subset_closure hc1 hc2 Set.inter_subset_left hdense)
  let fac : Fin 2 → (Fin m → ℂ) × ℂ → ℂ := ![GN, GQ]
  have hfac_an : ∀ j ∈ (Finset.univ : Finset (Fin 2)), AnalyticAt ℂ (fac j) (c0', (0 : ℂ)) := by
    intro j _
    fin_cases j
    · exact hGN_an _ hc0_mem
    · exact hGQ_an _ hc0_mem
  have hprod_order : ∀ᶠ u in 𝓝 c0',
      analyticOrderAt (fun s : ℂ ↦ ∏ j : Fin 2, fac j (u, s)) 0 = (E_nat : ENat) := by
    have hGprod_at : AnalyticAt ℂ (fun b : (Fin m → ℂ) × ℂ ↦ GN b * GQ b) (c0', (0 : ℂ)) :=
      (hGN_an _ hc0_mem).mul (hGQ_an _ hc0_mem)
    have hord := (hGprod_at.eventually_analyticOrderAt_eq_natCast_iff (m := E_nat)).mpr
      ⟨uDH, hDH_at, huDH_ne0, hprod_nhds.mono fun p hp ↦ by simpa [sub_zero, smul_eq_mul] using hp⟩
    filter_upwards [hord] with u hu
    simpa [fac, Fin.prod_univ_two] using hu
  obtain ⟨mN, uN, huN_an, huN_ne0, hGN_form⟩ :=
    TauCeti.exists_factor_eq_pow_mul_unit hfac_an hprod_order 0 (Finset.mem_univ 0)
  exact ⟨mN, uN, huN_an, huN_ne0, by simpa [fac, sub_zero] using hGN_form⟩

/-- Helper: given a finite family of nonzero polynomials `F : ι → MvPolynomial (Fin (m + 1)) ℂ`,
homogenize each `F α` at infinity and find a real center `c0R ≥ 1` and radius `R₀ > 0` on which
every homogenized polynomial is analytic and nonvanishing on `ball c0' R₀ ×ˢ ball 0 R₀`. -/
private lemma exists_homog_nonvanishing_ball {m : ℕ} {ι : Type*} [Finite ι]
    (F : ι → MvPolynomial (Fin (m + 1)) ℂ) (hF : ∀ α, F α ≠ 0) :
    ∃ (c0R : Fin m → ℝ) (R₀ : ℝ) (deg : ι → ℕ) (P : ι → MvPolynomial (Option (Fin m)) ℂ),
      (∀ k, 1 ≤ c0R k) ∧ 0 < R₀ ∧
      (∀ α, AnalyticOnNhd ℂ
        (fun b : (Fin m → ℂ) × ℂ ↦ MvPolynomial.eval (Option.elim' b.2 b.1) (P α)) Set.univ) ∧
      (∀ α, ∀ b ∈ ball (fun k ↦ (c0R k : ℂ)) R₀ ×ˢ ball (0 : ℂ) R₀,
        MvPolynomial.eval (Option.elim' b.2 b.1) (P α) ≠ 0) ∧
      (∀ α, ∀ u (t : ℂ), t ≠ 0 →
        MvPolynomial.eval (Fin.lastCases t⁻¹ (fun k ↦ u k * t⁻¹)) (F α) =
          t⁻¹ ^ deg α * MvPolynomial.eval (Option.elim' t u) (P α)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  choose deg P hP0 hP_an hP_eq using fun α ↦ exists_homog_analytic_unit (F α) (hF α)
  let ev0 : MvPolynomial (Option (Fin m)) ℂ →+* MvPolynomial (Fin m) ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (Option.elim' 0 MvPolynomial.X)
  let TopProd : MvPolynomial (Fin m) ℂ := ∏ α : ι, ev0 (P α)
  have hTopProd_ne : TopProd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun α _ ↦ hP0 α
  obtain ⟨c0R, hc0R_ge, hc0_ne⟩ := exists_real_ge_one_eval_ne_zero hTopProd_ne
  let c0' : Fin m → ℂ := fun k ↦ (c0R k : ℂ)
  have hev0_eval : ∀ (Q : MvPolynomial (Option (Fin m)) ℂ),
      MvPolynomial.eval c0' (ev0 Q) = MvPolynomial.eval (Option.elim' (0 : ℂ) c0') Q := fun Q ↦ by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [ev0]
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
    | mul_X p₁ o hp₁ => simp only [map_mul, hp₁]; congr 1; cases o <;> simp [ev0]
  let allProd : (Fin m → ℂ) × ℂ → ℂ := fun b ↦
    ∏ α : ι, MvPolynomial.eval (Option.elim' b.2 b.1) (P α)
  have hall_an : AnalyticAt ℂ allProd (c0', (0 : ℂ)) :=
    analyticAt_finset_prod Finset.univ fun α _ ↦ hP_an α _ trivial
  have hall_ne0 : allProd (c0', (0 : ℂ)) ≠ 0 := by
    have hEq : allProd (c0', (0 : ℂ)) = MvPolynomial.eval c0' TopProd := by
      simp only [allProd, TopProd, map_prod, hev0_eval]
    rwa [hEq]
  obtain ⟨R₀, hR₀_pos, hR₀_ne⟩ := Metric.eventually_nhds_iff_ball.mp
    (hall_an.continuousAt.eventually_ne hall_ne0)
  rw [← ball_prod_same] at hR₀_ne
  refine ⟨c0R, R₀, deg, P, hc0R_ge, hR₀_pos, hP_an, fun α b hb h0 ↦
    hR₀_ne b hb (Finset.prod_eq_zero (Finset.mem_univ α) h0), hP_eq⟩

/-- Helper: extract a real center `c0R ≥ 1`, ramification order `kFac ≠ 0`, radius `ρ > 0`,
integer exponents `pExp`, and nonvanishing analytic units `vUnit` on `ball c0' ρ ×ˢ ball 0 ρ`
whose Laurent series `(u, s) ↦ s ^ pExp i * vUnit i (u, s)` parametrize points of `zeroLocus ℂ P`
in the chart `z = (u / s^kFac, 1 / s^kFac)`. -/
private lemma exists_puiseux_unit_branches {m : ℕ}
    {P : Ideal (MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℂ)} [P.IsPrime]
    (hdom : P.comap (inclX (m + 1)).toRingHom = ⊥)
    (hY0 : ∀ i : Fin (m + 1), MvPolynomial.X (Sum.inr i) ∉ P) :
    ∃ (c0R : Fin m → ℝ) (kFac : ℕ) (ρ : ℝ) (pExp : Fin (m + 1) → ℤ)
      (vUnit : Fin (m + 1) → (Fin m → ℂ) × ℂ → ℂ),
      (∀ k, 1 ≤ c0R k) ∧ kFac ≠ 0 ∧ 0 < ρ ∧
      (∀ i, AnalyticOnNhd ℂ (vUnit i) (ball (fun k ↦ (c0R k : ℂ)) ρ ×ˢ ball (0 : ℂ) ρ)) ∧
      (∀ i, ∀ b ∈ ball (fun k ↦ (c0R k : ℂ)) ρ ×ˢ ball (0 : ℂ) ρ, vUnit i b ≠ 0) ∧
      (∀ u ∈ ball (fun k ↦ (c0R k : ℂ)) ρ, ∀ s ∈ ball (0 : ℂ) ρ \ {0},
        let z : Fin (m + 1) → ℂ := Fin.lastCases (s ^ kFac)⁻¹ (fun j ↦ u j * (s ^ kFac)⁻¹)
        Sum.elim z (fun i ↦ s ^ pExp i * vUnit i (u, s)) ∈ MvPolynomial.zeroLocus ℂ P) := by
  classical
  obtain ⟨Mpoly, Npoly, Qpoly, Dpoly, Hpoly, Spoly,
    hMdeg_pos, hMlc, hMc0, hMdiscr, hD_ne, hH_ne, hS_ne, hInvEval, G_nz, hGnz_ne, hZeroLocus⟩ :=
    exists_specialized_primitive_parametrization hdom hY0
  let kFac : ℕ := Mpoly.natDegree.factorial
  have hkFac_ne : kFac ≠ 0 := Nat.factorial_ne_zero _
  let Ffam : Fin 4 ⊕ (Fin (m + 1) × Fin 3) → MvPolynomial (Fin (m + 1)) ℂ
    | Sum.inl 0 => Mpoly.leadingCoeff
    | Sum.inl 1 => Mpoly.coeff 0
    | Sum.inl 2 => Mpoly.discr
    | Sum.inl 3 => G_nz
    | Sum.inr (i, 0) => Dpoly i
    | Sum.inr (i, 1) => Hpoly i
    | Sum.inr (i, 2) => Spoly i
  have hFfam : ∀ α, Ffam α ≠ 0 := by
    rintro (a | ⟨i, b⟩)
    · fin_cases a <;> assumption
    · fin_cases b <;> [exact hD_ne i; exact hH_ne i; exact hS_ne i]
  obtain ⟨c0R, R₀, deg, Ph, hc0R_ge, hR₀_pos, hPh_an, hPh_ball, hPh_eq⟩ :=
    exists_homog_nonvanishing_ball Ffam hFfam
  let c0' : Fin m → ℂ := fun k ↦ (c0R k : ℂ)
  obtain ⟨R₁, r₀, w₀, e₀, hR₁_pos, hR₁_fit, hw₀_an, hr₀_form, hr₀_root⟩ :=
    exists_puiseux_root_at_infinity Mpoly hMdeg_pos hR₀_pos (hPh_an (Sum.inl 0)) (hPh_an
      (Sum.inl 1))
      (hPh_ball (Sum.inl 0)) (hPh_ball (Sum.inl 1)) (hPh_ball (Sum.inl 2))
      (hPh_eq (Sum.inl 0)) (hPh_eq (Sum.inl 1)) (hPh_eq (Sum.inl 2))
  choose L_N GN hGN_an hGN_eq using fun i : Fin (m + 1) ↦
    exists_poly_eval_laurent_numerator (k := kFac) hw₀_an hr₀_form (Npoly i)
  choose L_Q GQ hGQ_an hGQ_eq using fun i : Fin (m + 1) ↦
    exists_poly_eval_laurent_numerator (k := kFac) hw₀_an hr₀_form (Qpoly i)
  have hsk_ball : ∀ s ∈ ball (0 : ℂ) R₁, s ^ kFac ∈ ball (0 : ℂ) R₀ := fun s hs ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_pow]
    have hlt : ‖s‖ < R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hs
    exact (pow_lt_pow_left₀ hlt (norm_nonneg _) hkFac_ne).trans_le hR₁_fit
  have hGN_unit : ∀ i : Fin (m + 1),
      ∃ (mN : ℕ) (uN : (Fin m → ℂ) × ℂ → ℂ),
        AnalyticAt ℂ uN (c0', (0 : ℂ)) ∧ uN (c0', (0 : ℂ)) ≠ 0 ∧
        ∀ᶠ b in 𝓝 (c0', (0 : ℂ)), GN i b = b.2 ^ mN * uN b := fun i ↦ by
    let E_int : ℤ :=
      (L_N i + L_Q i : ℤ) - (kFac * (deg (Sum.inr (i, 0)) + deg (Sum.inr (i, 1))) : ℤ)
    let uDH : (Fin m → ℂ) × ℂ → ℂ := fun b ↦
      MvPolynomial.eval (Option.elim' (b.2 ^ kFac) b.1) (Ph (Sum.inr (i, 0))) *
        MvPolynomial.eval (Option.elim' (b.2 ^ kFac) b.1) (Ph (Sum.inr (i, 1)))
    refine exists_local_factor_pow_mul_unit (uDH := uDH) (E_int := E_int) hR₀_pos hR₁_pos
      (hGN_an i) (hGQ_an i)
      (fun b _ ↦ (analyticAt_homog_pow (k := kFac) _ b).mul (analyticAt_homog_pow (k := kFac) _ b))
      (by
        dsimp only [uDH]; rw [zero_pow hkFac_ne]
        exact mul_ne_zero
          (hPh_ball (Sum.inr (i, 0)) (c0', 0) ⟨mem_ball_self hR₀_pos, mem_ball_self hR₀_pos⟩)
          (hPh_ball (Sum.inr (i, 1)) (c0', 0) ⟨mem_ball_self hR₀_pos, mem_ball_self hR₀_pos⟩))
      fun b hb ↦ ?_
    have hs0 : b.2 ≠ 0 := hb.2.2
    have hsk0 : b.2 ^ kFac ≠ 0 := pow_ne_zero kFac hs0
    have hS_ne0 : MvPolynomial.eval
        (Fin.lastCases (b.2 ^ kFac)⁻¹ (fun j ↦ b.1 j * (b.2 ^ kFac)⁻¹)) (Spoly i) ≠ 0 := by
      rw [hPh_eq (Sum.inr (i, 2)) b.1 (b.2 ^ kFac) hsk0]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hsk0))
        (hPh_ball (Sum.inr (i, 2)) (b.1, b.2 ^ kFac) ⟨hb.1, hsk_ball b.2 hb.2.1⟩)
    have hInv := hInvEval i _ (r₀ b) (hr₀_root b hb) hS_ne0
    rw [hGN_eq i b hb, hGQ_eq i b hb, hPh_eq (Sum.inr (i, 0)) b.1 (b.2 ^ kFac) hsk0,
      hPh_eq (Sum.inr (i, 1)) b.1 (b.2 ^ kFac) hsk0] at hInv
    have hpowR : (b.2 ^ kFac)⁻¹ ^ deg (Sum.inr (i, 0)) * (b.2 ^ kFac)⁻¹ ^ deg (Sum.inr (i, 1)) =
        b.2 ^ (-((kFac * (deg (Sum.inr (i, 0)) + deg (Sum.inr (i, 1))) : ℕ) : ℤ)) := by
      rw [← pow_add, inv_pow, ← pow_mul, zpow_neg, zpow_natCast]
    have hmul := congrArg (b.2 ^ ((L_N i + L_Q i : ℕ) : ℤ) * ·) hInv
    have hL : b.2 ^ ((L_N i + L_Q i : ℕ) : ℤ) *
        (b.2 ^ (-(L_N i : ℤ)) * GN i b * (b.2 ^ (-(L_Q i : ℤ)) * GQ i b)) = GN i b * GQ i b := by
      have h1 : b.2 ^ ((L_N i + L_Q i : ℕ) : ℤ) * (b.2 ^ (-(L_N i : ℤ)) * b.2 ^ (-(L_Q i : ℤ))) =
        1 := by
        rw [← zpow_add₀ hs0, ← zpow_add₀ hs0]; push_cast
        rw [show (L_N i : ℤ) + (L_Q i : ℤ) + (-(L_N i : ℤ) + -(L_Q i : ℤ)) = 0 by ring, zpow_zero]
      linear_combination (GN i b * GQ i b) * h1
    have hR : b.2 ^ ((L_N i + L_Q i : ℕ) : ℤ) *
        ((b.2 ^ kFac)⁻¹ ^ deg (Sum.inr (i, 0)) *
            MvPolynomial.eval (Option.elim' (b.2 ^ kFac) b.1) (Ph (Sum.inr (i, 0))) *
          ((b.2 ^ kFac)⁻¹ ^ deg (Sum.inr (i, 1)) *
            MvPolynomial.eval (Option.elim' (b.2 ^ kFac) b.1) (Ph (Sum.inr (i, 1))))) =
        b.2 ^ E_int * uDH b := by
      have hre : b.2 ^ ((L_N i + L_Q i : ℕ) : ℤ) *
          ((b.2 ^ kFac)⁻¹ ^ deg (Sum.inr (i, 0)) * (b.2 ^ kFac)⁻¹ ^ deg (Sum.inr (i, 1))) =
          b.2 ^ E_int := by
        rw [hpowR, ← zpow_add₀ hs0]; congr 1
      dsimp only [uDH]; linear_combination uDH b * hre
    rw [hL, hR] at hmul; exact hmul
  choose mN uN huN_an huN_ne0 hGN_form using hGN_unit
  have hall_local : ∀ᶠ b in 𝓝 (c0', (0 : ℂ)),
      b ∈ ball c0' R₀ ×ˢ ball (0 : ℂ) R₁ ∧
      ∀ i : Fin (m + 1), AnalyticAt ℂ (uN i) b ∧ uN i b ≠ 0 ∧ GN i b = b.2 ^ mN i * uN i b :=
    Filter.Eventually.and
      ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hR₀_pos, mem_ball_self hR₁_pos⟩)
      (eventually_all.mpr fun i ↦ (huN_an i).eventually_analyticAt.and
        (((huN_an i).continuousAt.eventually_ne (huN_ne0 i)).and (hGN_form i)))
  obtain ⟨ρ, hρ_pos, hρ_prop⟩ := Metric.eventually_nhds_iff_ball.mp hall_local
  rw [← ball_prod_same] at hρ_prop
  let pExp : Fin (m + 1) → ℤ := fun i ↦ (mN i : ℤ) - (L_N i : ℤ) + (kFac * deg (Sum.inr (i, 0)) : ℤ)
  let vUnit : Fin (m + 1) → (Fin m → ℂ) × ℂ → ℂ := fun i b ↦
    uN i b / MvPolynomial.eval (Option.elim' (b.2 ^ kFac) b.1) (Ph (Sum.inr (i, 0)))
  have hPD_rho : ∀ i, ∀ b ∈ ball c0' ρ ×ˢ ball (0 : ℂ) ρ,
      MvPolynomial.eval (Option.elim' (b.2 ^ kFac) b.1) (Ph (Sum.inr (i, 0))) ≠ 0 := fun i b hb ↦
    hPh_ball (Sum.inr (i, 0)) (b.1, b.2 ^ kFac) ⟨(hρ_prop b hb).1.1,
      hsk_ball b.2 (hρ_prop b hb).1.2⟩
  refine ⟨c0R, kFac, ρ, pExp, vUnit, hc0R_ge, hkFac_ne, hρ_pos,
    fun i b hb ↦ ((hρ_prop b hb).2 i).1.div (analyticAt_homog_pow (k := kFac) _ b) (hPD_rho i b hb),
    fun i b hb ↦ div_ne_zero ((hρ_prop b hb).2 i).2.1 (hPD_rho i b hb), fun u hu s hs ↦ ?_⟩
  have hs0 : s ≠ 0 := hs.2
  have hsk0 : s ^ kFac ≠ 0 := pow_ne_zero kFac hs0
  have hb_rho : (u, s) ∈ ball c0' ρ ×ˢ ball (0 : ℂ) ρ := ⟨hu, hs.1⟩
  have hb0 : (u, s) ∈ ball c0' R₀ ×ˢ (ball (0 : ℂ) R₁ \ {0}) :=
    ⟨(hρ_prop _ hb_rho).1.1, (hρ_prop _ hb_rho).1.2, hs0⟩
  have hGnz : MvPolynomial.eval (Fin.lastCases (s ^ kFac)⁻¹ (fun j ↦ u j *
    (s ^ kFac)⁻¹)) G_nz ≠ 0 := by
    rw [hPh_eq (Sum.inl 3) u (s ^ kFac) hsk0]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hsk0))
      (hPh_ball (Sum.inl 3) (u, s ^ kFac) ⟨hb0.1, hsk_ball s hb0.2.1⟩)
  have hDz : ∀ i, MvPolynomial.eval (Fin.lastCases (s ^ kFac)⁻¹ (fun j ↦ u j * (s ^ kFac)⁻¹))
      (Dpoly i) ≠ 0 := fun i ↦ by
    rw [hPh_eq (Sum.inr (i, 0)) u (s ^ kFac) hsk0]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hsk0)) (hPD_rho i (u, s) hb_rho)
  convert hZeroLocus _ (r₀ (u, s)) (hr₀_root (u, s) hb0) hGnz hDz using 1
  ext (j | i)
  · rfl
  · simp only [Sum.elim_inr, vUnit]
    rw [hGN_eq i (u, s) hb0, ((hρ_prop (u, s) hb_rho).2 i).2.2,
      hPh_eq (Sum.inr (i, 0)) u (s ^ kFac) hsk0,
      show (s ^ kFac)⁻¹ ^ deg (Sum.inr (i, 0)) = s ^ (-((kFac * deg (Sum.inr (i, 0)) : ℕ) : ℤ)) by
        rw [inv_pow, ← pow_mul, zpow_neg, zpow_natCast]]
    have hpow_div : s ^ (-(L_N i : ℤ)) * s ^ mN i /
        s ^ (-((kFac * deg (Sum.inr (i, 0)) : ℕ) : ℤ)) = s ^ pExp i := by
      rw [← zpow_natCast s (mN i), ← zpow_add₀ hs0, ← zpow_sub₀ hs0]
      congr 1; dsimp only [pExp]; push_cast; ring
    have hPD0' := hPD_rho i (u, s) hb_rho
    have hsp0 : s ^ (-((kFac * deg (Sum.inr (i, 0)) : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hs0
    rw [← hpow_div]; field_simp [hPD0', hsp0]

/-- Helper: package Puiseux unit branches `s ^ pExp i * vUnit i (u, s)` on `ball c0' ρ ×ˢ ball 0 ρ`
into sector-polydisk holomorphic branches with asymptotic growth bounds, minimal-exponent
comparison, and uniform shift-variation bounds. -/
private lemma exists_asymptotic_bounds_of_laurent_units {m : ℕ}
    {P : Ideal (MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℂ)}
    {c0R : Fin m → ℝ} {kFac : ℕ} {ρ : ℝ} {pExp : Fin (m + 1) → ℤ}
    {vUnit : Fin (m + 1) → (Fin m → ℂ) × ℂ → ℂ}
    (hc0R_ge : ∀ k, 1 ≤ c0R k) (hkFac_ne : kFac ≠ 0) (hρ_pos : 0 < ρ)
    (hv_an : ∀ i, AnalyticOnNhd ℂ (vUnit i) (ball (fun k ↦ (c0R k : ℂ)) ρ ×ˢ ball (0 : ℂ) ρ))
    (hv_ne : ∀ i, ∀ b ∈ ball (fun k ↦ (c0R k : ℂ)) ρ ×ˢ ball (0 : ℂ) ρ, vUnit i b ≠ 0)
    (hmemV : ∀ u ∈ ball (fun k ↦ (c0R k : ℂ)) ρ, ∀ s ∈ ball (0 : ℂ) ρ \ {0},
      let z : Fin (m + 1) → ℂ := Fin.lastCases (s ^ kFac)⁻¹ (fun j ↦ u j * (s ^ kFac)⁻¹)
      Sum.elim z (fun i ↦ s ^ pExp i * vUnit i (u, s)) ∈ MvPolynomial.zeroLocus ℂ P) :
    ∃ (c : Fin (m + 1) → ℂ) (ε M : ℝ) (A : Fin (m + 1) → (Fin (m + 1) → ℂ) → ℂ)
      (a b : Fin (m + 1) → ℝ) (d : Fin (m + 1) → ℤ) (j₀ : Fin (m + 1)) (C : ℝ),
      c (Fin.last m) = 1 ∧ (∀ k, 1 ≤ (c k).re ∧ (c k).im = 0) ∧
      0 < ε ∧ ε < 1 / 2 ∧ 1 / ε < M ∧ 1 ≤ C ∧ (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      (∀ i, AnalyticOnNhd ℂ (A i) (sectorPolydisk (Fin.last m) c ε 0 (Real.pi / 2))) ∧
      (∀ z ∈ sectorPolydisk (Fin.last m) c ε 0 (Real.pi / 2),
        Sum.elim z (fun i ↦ A i z) ∈ MvPolynomial.zeroLocus ℂ P) ∧
      (∀ z ∈ sectorPolydisk (Fin.last m) c ε 0 (Real.pi / 2), M < ‖z (Fin.last m)‖ →
        ∀ i, a i * ‖z (Fin.last m)‖ ^ (d i - 1) < ‖A i z‖ ∧
          ‖A i z‖ ≤ b i * ‖z (Fin.last m)‖ ^ (d i)) ∧
      (∀ i, d j₀ ≤ d i) ∧
      (∀ z ∈ sectorPolydisk (Fin.last m) c ε 0 (Real.pi / 2), M < ‖z (Fin.last m)‖ →
        ∀ i, ‖A j₀ z‖ ≤ C * ‖A i z‖) ∧
      (∀ radius > 0, ∃ N > 0,
        ∀ z ∈ sectorPolydisk (Fin.last m) c ε 0 (Real.pi / 2), N < ‖z‖ →
          ∀ w : Fin (m + 1) → ℂ, ‖w‖ ≤ radius →
            z + w ∈ sectorPolydisk (Fin.last m) c ε 0 (Real.pi / 2) →
              ∀ i, ‖A i (z + w) - A i z‖ < ‖A i z‖ / 4) := by
  classical
  let c0' : Fin m → ℂ := fun k ↦ (c0R k : ℂ)
  have hkFac_pos : (0 : ℝ) < (kFac : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hkFac_ne)
  let r_s : ℝ := ρ / 2
  have hrs_pos : 0 < r_s := by positivity
  let ε : ℝ := min (min (1 / 4) (ρ / 2)) ((r_s ^ kFac) / 2)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_lt_half : ε < 1 / 2 :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have hε_lt_ρ : ε < ρ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hfit_rs : (1 / ε) ^ (-(1 / (kFac : ℝ))) ≤ r_s := by
    have hpow_le : r_s ^ (-((kFac : ℝ))) ≤ (1 / ε) := by
      have h2 : ε ≤ r_s ^ kFac := by
        linarith [min_le_right (min (1 / 4) (ρ / 2)) (r_s ^ kFac / 2), pow_pos hrs_pos kFac]
      rw [Real.rpow_neg hrs_pos.le, Real.rpow_natCast, one_div]; exact inv_anti₀ hε_pos h2
    have h3 := Real.rpow_le_rpow_of_nonpos (z := -(1 / (kFac : ℝ)))
      (Real.rpow_pos_of_pos hrs_pos _) hpow_le (by linarith [div_pos zero_lt_one hkFac_pos])
    rw [← Real.rpow_mul hrs_pos.le,
      show -(kFac : ℝ) * -(1 / (kFac : ℝ)) = 1 by field_simp [hkFac_pos.ne'], Real.rpow_one] at h3
    exact h3
  let c : Fin (m + 1) → ℂ := Fin.lastCases 1 c0'
  set Kset : Set ((Fin m → ℂ) × ℂ) := closedBall c0' ε ×ˢ closedBall 0 r_s
  have hK_sub : Kset ⊆ ball c0' ρ ×ˢ ball (0 : ℂ) ρ :=
    Set.prod_mono (Metric.closedBall_subset_ball hε_lt_ρ)
      (Metric.closedBall_subset_ball (by dsimp only [r_s]; linarith))
  have hK_compact : IsCompact Kset := (isCompact_closedBall c0' ε).prod (isCompact_closedBall 0 r_s)
  have hK_ne : Kset.Nonempty :=
    ⟨(c0', 0), mem_closedBall_self hε_pos.le, mem_closedBall_self hrs_pos.le⟩
  let A : Fin (m + 1) → (Fin (m + 1) → ℂ) → ℂ := fun i z ↦
    invRoot kFac (z (Fin.last m)) ^ pExp i *
      vUnit i (fun j : Fin m ↦ z j.castSucc / z (Fin.last m), invRoot kFac (z (Fin.last m)))
  have hmap_K : ∀ z ∈ sectorPolydisk (Fin.last m) c ε 0 (Real.pi / 2),
      ((fun j : Fin m ↦ z j.castSucc / z (Fin.last m)), invRoot kFac (z (Fin.last m))) ∈ Kset :=
    fun z hz ↦ ⟨Metric.mem_closedBall.mpr <| by
        rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hε_pos.le]
        exact fun j ↦ by simpa [c] using (hz.1.2 j.castSucc).le,
      Metric.mem_closedBall.mpr <| by
        rw [dist_zero_right, norm_invRoot (coord_ne_zero_of_mem_projPolydisk hε_pos hz.1)]
        exact (Real.rpow_le_rpow_of_nonpos (by positivity) hz.1.1.le
          (by linarith [div_pos zero_lt_one hkFac_pos])).trans hfit_rs⟩
  have hA_an : ∀ i, AnalyticOnNhd ℂ (A i) (sectorPolydisk (Fin.last m) c ε 0 (Real.pi / 2)) :=
    fun i z hz ↦ by
      have hz0 : z (Fin.last m) ≠ 0 := coord_ne_zero_of_mem_projPolydisk hε_pos hz.1
      have hs_an : AnalyticAt ℂ (fun w : Fin (m + 1) → ℂ ↦ invRoot kFac (w (Fin.last m))) z :=
        AnalyticAt.comp (f := fun w : Fin (m + 1) → ℂ ↦ w (Fin.last m))
          (analyticAt_invRoot hz.2.1 hz.2.2) (analyticAt_pi_coord (Fin.last m) z)
      have hu_an : AnalyticAt ℂ
          (fun w : Fin (m + 1) → ℂ ↦ fun j : Fin m ↦ w j.castSucc / w (Fin.last m)) z :=
        analyticAt_pi_iff.mpr fun j ↦
          (analyticAt_pi_coord j.castSucc z).div (analyticAt_pi_coord (Fin.last m) z) hz0
      exact (hs_an.zpow (invRoot_ne_zero kFac _)).mul
        (AnalyticAt.comp (g := vUnit i) (hv_an i _ (hK_sub (hmap_K z hz))) (hu_an.prod hs_an))
  have hA_memV : ∀ z ∈ sectorPolydisk (Fin.last m) c ε 0 (Real.pi / 2),
      Sum.elim z (fun i ↦ A i z) ∈ MvPolynomial.zeroLocus ℂ P := fun z hz ↦ by
    have hz0 : z (Fin.last m) ≠ 0 := coord_ne_zero_of_mem_projPolydisk hε_pos hz.1
    have hsk_inv : (invRoot kFac (z (Fin.last m)) ^ kFac)⁻¹ = z (Fin.last m) := by
      rw [invRoot_pow hkFac_ne hz0, inv_inv]
    have hz_recon : Fin.lastCases (invRoot kFac (z (Fin.last m)) ^ kFac)⁻¹
        (fun j ↦ (z j.castSucc / z (Fin.last m)) * (invRoot kFac (z (Fin.last m)) ^ kFac)⁻¹) = z :=
          by
      ext j; refine Fin.lastCases (by simpa using hsk_inv)
        (fun k ↦ by simp [hsk_inv, div_mul_cancel₀ _ hz0]) j
    have hb_rho := hK_sub (hmap_K z hz)
    have h := hmemV _ hb_rho.1 _ ⟨hb_rho.2, invRoot_ne_zero kFac _⟩
    rwa [hz_recon] at h
  have hv_bounds : ∀ i : Fin (m + 1), ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧
      ∀ b ∈ Kset, lo ≤ ‖vUnit i b‖ ∧ ‖vUnit i b‖ ≤ hi := fun i ↦ by
    have hcont : ContinuousOn (fun b ↦ ‖vUnit i b‖) Kset :=
      continuous_norm.comp_continuousOn ((hv_an i).continuousOn.mono hK_sub)
    obtain ⟨bmin, hbmin, hmin⟩ := hK_compact.exists_isMinOn hK_ne hcont
    obtain ⟨bmax, _, hmax⟩ := hK_compact.exists_isMaxOn hK_ne hcont
    have hlo_pos : 0 < ‖vUnit i bmin‖ := norm_pos_iff.mpr (hv_ne i bmin (hK_sub hbmin))
    exact ⟨‖vUnit i bmin‖, ‖vUnit i bmax‖, hlo_pos, lt_of_lt_of_le hlo_pos (hmax hbmin),
      fun b hb ↦ ⟨hmin hb, hmax hb⟩⟩
  choose lo hi hlo_pos hhi_pos hv_bnd using hv_bounds
  let d : Fin (m + 1) → ℤ := fun i ↦ ⌈((-pExp i : ℝ) / (kFac : ℝ))⌉
  obtain ⟨j₀, -, hj₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (m + 1))) pExp
    ⟨Fin.last m, Finset.mem_univ _⟩
  have hq_le : ∀ i, (-pExp j₀ : ℝ) / (kFac : ℝ) ≤ (-pExp i : ℝ) / (kFac : ℝ) := fun i ↦
    div_le_div_of_nonneg_right (by
      have : (pExp i : ℝ) ≤ (pExp j₀ : ℝ) := by exact_mod_cast hj₀_max i (Finset.mem_univ i)
      linarith) hkFac_pos.le
  let M : ℝ := max (1 / ε + 1) 2
  let C : ℝ := max 1 (∑ i : Fin (m + 1), hi j₀ / lo i)
  have hA_norm_eq : ∀ z ∈ sectorPolydisk (Fin.last m) c ε 0 (Real.pi / 2), ∀ i,
      ‖A i z‖ = ‖z (Fin.last m)‖ ^ ((-pExp i : ℝ) / (kFac : ℝ)) *
        ‖vUnit i (fun j : Fin m ↦ z j.castSucc / z (Fin.last m),
          invRoot kFac (z (Fin.last m)))‖ := fun z hz i ↦ by
    dsimp only [A]
    rw [norm_mul, norm_zpow, norm_invRoot (coord_ne_zero_of_mem_projPolydisk hε_pos hz.1),
      ← Real.rpow_intCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 2; ring
  refine ⟨c, ε, M, A, fun i ↦ lo i / 2, hi, d, j₀, C, Fin.lastCases_last,
    fun k ↦ Fin.lastCases (by simp [c]) (fun j ↦ by simpa [c, c0'] using hc0R_ge j) k,
    hε_pos, hε_lt_half, lt_of_lt_of_le (by linarith) (le_max_left _ _), le_max_left _ _,
    fun i ↦ half_pos (hlo_pos i), hhi_pos, hA_an, hA_memV, ?_, fun i ↦ Int.ceil_mono (hq_le i),
    ?_, ?_⟩
  · intro z hz hMz i
    have hgt1 : 1 < ‖z (Fin.last m)‖ := lt_of_lt_of_le (by norm_num) (le_max_right _ _) |>.trans hMz
    have hpos : 0 < ‖z (Fin.last m)‖ := by linarith
    have hbnd := hv_bnd i _ (hmap_K z hz)
    rw [hA_norm_eq z hz i]
    constructor
    · have hgt : ((d i - 1 : ℤ) : ℝ) < (-pExp i : ℝ) / (kFac : ℝ) := by
        have := Int.ceil_lt_add_one ((-pExp i : ℝ) / (kFac : ℝ)); push_cast; linarith
      rw [← Real.rpow_intCast]
      calc (lo i / 2) * ‖z (Fin.last m)‖ ^ ((d i - 1 : ℤ) : ℝ)
          < lo i * ‖z (Fin.last m)‖ ^ ((-pExp i : ℝ) / (kFac : ℝ)) :=
            mul_lt_mul'' (by linarith [hlo_pos i]) (Real.rpow_lt_rpow_of_exponent_lt hgt1 hgt)
              (by linarith [hlo_pos i]) (Real.rpow_pos_of_pos hpos _).le
        _ ≤ ‖z (Fin.last m)‖ ^ ((-pExp i : ℝ) / (kFac : ℝ)) * ‖vUnit i _‖ := by
            rw [mul_comm (lo i)]
            exact mul_le_mul_of_nonneg_left hbnd.1 (Real.rpow_pos_of_pos hpos _).le
    · rw [← Real.rpow_intCast, mul_comm (hi i)]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hgt1.le (Int.le_ceil _)) hbnd.2
        (norm_nonneg _) (Real.rpow_pos_of_pos hpos _).le
  · intro z hz hMz i
    have hgt1 : 1 < ‖z (Fin.last m)‖ := lt_of_lt_of_le (by norm_num) (le_max_right _ _) |>.trans hMz
    have hpos : 0 < ‖z (Fin.last m)‖ := by linarith
    have hC_ge : hi j₀ / lo i ≤ C := (Finset.single_le_sum
      (fun k _ ↦ div_nonneg (hhi_pos j₀).le (hlo_pos k).le) (Finset.mem_univ i)).trans
        (le_max_right _ _)
    rw [hA_norm_eq z hz j₀, hA_norm_eq z hz i]
    calc ‖z (Fin.last m)‖ ^ ((-pExp j₀ : ℝ) / (kFac : ℝ)) * ‖vUnit j₀ _‖
        ≤ ‖z (Fin.last m)‖ ^ ((-pExp i : ℝ) / (kFac : ℝ)) * hi j₀ :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le hgt1.le (hq_le i))
            (hv_bnd j₀ _ (hmap_K z hz)).2 (norm_nonneg _) (Real.rpow_pos_of_pos hpos _).le
      _ = (hi j₀ / lo i) * (‖z (Fin.last m)‖ ^ ((-pExp i : ℝ) / (kFac : ℝ)) * lo i) := by
          field_simp [(hlo_pos i).ne']
      _ ≤ C * (‖z (Fin.last m)‖ ^ ((-pExp i : ℝ) / (kFac : ℝ)) * ‖vUnit i _‖) :=
          mul_le_mul hC_ge
            (mul_le_mul_of_nonneg_left (hv_bnd i _ (hmap_K z hz)).1
              (Real.rpow_pos_of_pos hpos _).le)
            (mul_nonneg (Real.rpow_pos_of_pos hpos _).le (hlo_pos i).le)
            (by linarith [le_max_left 1 (∑ k : Fin (m + 1), hi j₀ / lo k)])
  · intro radius hrad
    have hc'_eq : (fun j : Fin m ↦ c j.castSucc) = c0' := by ext j; simp [c]
    choose Ni hNi_pos hNi using fun i : Fin (m + 1) ↦
      norm_laurentBranch_add_sub_lt_quarter hkFac_ne hε_pos hrs_pos
        (by rw [hc'_eq]; exact (hv_an i).continuousOn.mono hK_sub)
        (by rw [hc'_eq]; exact fun b hb ↦ hv_ne i b (hK_sub hb)) hfit_rs radius hrad
    refine ⟨1 + ∑ i : Fin (m + 1), Ni i,
      by linarith [Finset.sum_nonneg (s := Finset.univ) fun (i : Fin (m + 1)) _ ↦ (hNi_pos i).le],
      fun z hz hzn w hw hzw i ↦ hNi i z hz ?_ w hw hzw⟩
    linarith [Finset.single_le_sum (fun j _ ↦ (hNi_pos j).le) (Finset.mem_univ i)]

/-- **Analytic algebraic branches at infinity**: for any `n ≥ 1` and any irreducible affine
variety `V = zeroLocus ℂ P ⊆ ℂ^{2n}` (`P.IsPrime`) with dominant projection onto the first `n`
coordinates (`P.comap (inclX n) = ⊥`) and no identically zero `Y`-coordinate
(`∀ i, X (Sum.inr i) ∉ P`), there exist:
- a real center `c : Fin n → ℂ` with `c last = 1` and `1 ≤ (c k).re ∧ (c k).im = 0` for all `k`,
- a radius `0 < ε < 1 / 2` and threshold `M > 1 / ε`,
- complex-analytic branches `A : Fin n → (Fin n → ℂ) → ℂ` on
  `sectorPolydisk last c ε 0 (π / 2)` whose graphs `(z, A₁(z), …, Aₙ(z))` lie inside `V`,
- positive bounds `a, b : Fin n → ℝ` and integer exponents `d : Fin n → ℤ` satisfying
  `a i * ‖z last‖ ^ (d i - 1) < ‖A i z‖ ≤ b i * ‖z last‖ ^ (d i)` whenever `M < ‖z last‖`,
- a minimal-exponent index `j₀ : Fin n` and a uniform constant `C ≥ 1` with `d j₀ ≤ d i` and
  `‖A j₀ z‖ ≤ C * ‖A i z‖` for all `i` whenever `M < ‖z last‖`,
- and the uniform shift-variation estimate: for every `radius > 0`, there exists `N > 0` such that
  `‖A i (z + w) - A i z‖ < ‖A i z‖ / 4` whenever `N < ‖z‖`, `‖w‖ ≤ radius`, and
  `z, z + w ∈ sectorPolydisk last c ε 0 (π / 2)`. -/
theorem exists_analyticBranches_at_infinity {n : ℕ} (hn : 1 ≤ n)
    {P : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℂ)} [P.IsPrime]
    (hdom : P.comap (inclX n).toRingHom = ⊥)
    (hY0 : ∀ i : Fin n, MvPolynomial.X (Sum.inr i) ∉ P) :
    let last : Fin n := ⟨n - 1, by omega⟩
    ∃ (c : Fin n → ℂ) (ε M : ℝ) (A : Fin n → (Fin n → ℂ) → ℂ)
      (a b : Fin n → ℝ) (d : Fin n → ℤ) (j₀ : Fin n) (C : ℝ),
      c last = 1 ∧
      (∀ k, 1 ≤ (c k).re ∧ (c k).im = 0) ∧
      0 < ε ∧ ε < 1 / 2 ∧
      1 / ε < M ∧
      1 ≤ C ∧
      (∀ i, 0 < a i) ∧
      (∀ i, 0 < b i) ∧
      (∀ i, AnalyticOnNhd ℂ (A i) (sectorPolydisk last c ε 0 (Real.pi / 2))) ∧
      (∀ z ∈ sectorPolydisk last c ε 0 (Real.pi / 2),
        Sum.elim z (fun i ↦ A i z) ∈ MvPolynomial.zeroLocus ℂ P) ∧
      (∀ z ∈ sectorPolydisk last c ε 0 (Real.pi / 2), M < ‖z last‖ →
        ∀ i, a i * ‖z last‖ ^ (d i - 1) < ‖A i z‖ ∧ ‖A i z‖ ≤ b i * ‖z last‖ ^ (d i)) ∧
      (∀ i, d j₀ ≤ d i) ∧
      (∀ z ∈ sectorPolydisk last c ε 0 (Real.pi / 2), M < ‖z last‖ →
        ∀ i, ‖A j₀ z‖ ≤ C * ‖A i z‖) ∧
      (∀ radius > 0, ∃ N > 0,
        ∀ z ∈ sectorPolydisk last c ε 0 (Real.pi / 2), N < ‖z‖ →
          ∀ w : Fin n → ℂ, ‖w‖ ≤ radius →
            z + w ∈ sectorPolydisk last c ε 0 (Real.pi / 2) →
              ∀ i, ‖A i (z + w) - A i z‖ < ‖A i z‖ / 4) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hlast_eq : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp
  dsimp only
  rw [hlast_eq]
  obtain ⟨c0R, kFac, ρ, pExp, vUnit, hc0R_ge, hkFac_ne, hρ_pos, hv_an, hv_ne, hmemV⟩ :=
    exists_puiseux_unit_branches hdom hY0
  exact exists_asymptotic_bounds_of_laurent_units hc0R_ge hkFac_ne hρ_pos hv_an hv_ne hmemV


end AnalyticBranches

end Papers.arxiv_2310_01658
