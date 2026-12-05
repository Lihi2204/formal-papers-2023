module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Pal, Kiran Kumari, "Euler-type
   integrals for the generalized hypergeometric matrix function", arXiv:2302.14322,
   https://arxiv.org/abs/2302.14322. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14322.MatrixGammaBeta

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Euler-Type Integral Representations for `${}_3F_2` and `${}_2F_1` Matrix Functions

Formalizes Section 2 (`main.tex:146-202`) of Pal and Kumari, *"Euler-type integrals for the
generalized hypergeometric matrix function"* (`arXiv:2302.14322`):

* `thm1`, `corAfterThm1`: Euler integral for `${}_3F_2(P, Q/2, (Q+I)/2; R/2, (R+I)/2; z)`
  (`‖z‖ < 1`) and polynomial case `P = -(k : ℂ) • 1`.
* `thm2_counterexample`, `thm2_repaired_tendsto`, `thm2_repaired`: `Fin 1` counterexample
  (`P = 3I, Q = I, R = 5I`) refuting the literal `z = 1` claim, plus sharp ordered partial-sum
  and unconditional `tsum` Gauss–Clausen reductions.
* `cor1`: Terminating polynomial identity at `z = 1` under `Commute Q R`, `IsPositiveStable R`,
  and `IsPositiveStable (R - Q)`.

## Main declarations

* `thm1`, `corAfterThm1`, `thm2_counterexample`, `thm2_repaired_tendsto`, `thm2_repaired`, `cor1`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.14322`), Section 2
(`thm1`, `thm2`, `cor1`, lines 146-202).

## Formalization Notes

In `main.tex:178-195`, Theorem 2 omits `IsPositiveStable Q` and the convergence condition on
`R - Q - 2P` (`thm2_counterexample` diverges termwise as `(-1)^m (m + 2) / 2`). Adding
`IsPositiveStable Q` with `IsPositiveStable (R - Q - 2 • P + 1)` gives ordered convergence
(`thm2_repaired_tendsto`); `IsPositiveStable (R - Q - 2 • P)` gives `tsum` convergence
(`thm2_repaired`). In `cor1`, `IsPositiveStable Q` is unneeded for `P = -(k : ℂ) • 1`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2302_14322

section HypergeometricHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma norm_matrixPochhammer_le (P : Matrix n n ℂ) (m : ℕ) :
    ‖matrixPochhammer P m‖ ≤ (ascPochhammer ℝ m).eval ‖P‖ := by
  rcases isEmpty_or_nonempty n with _ | _
  · rw [Subsingleton.elim (matrixPochhammer P m) 0, norm_zero]
    exact Nat.rec (by simp) (fun _ ih ↦ by rw [ascPochhammer_succ_eval]; positivity) m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [matrixPochhammer_succ, ascPochhammer_succ_eval]
    refine (norm_mul_le _ _).trans (mul_le_mul ih
      ((norm_add_le _ _).trans_eq (by rw [norm_smul, Complex.norm_natCast, norm_one, mul_one]))
      (norm_nonneg _) (le_trans (norm_nonneg _) ih))

private lemma summable_norm_matrixPochhammer_div_factorial (P : Matrix n n ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    Summable fun m : ℕ ↦ ‖((m.factorial : ℂ)⁻¹ * z ^ m) • matrixPochhammer P m‖ := by
  have hz' : |‖z‖| < 1 := by simpa [abs_of_nonneg (norm_nonneg z)] using hz
  refine (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one hz'
    (r := ‖P‖)).summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer ‖P‖ m
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hm
  rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
  refine (mul_le_mul_of_nonneg_left (norm_matrixPochhammer_le P m)
    (by positivity : 0 ≤ (m.factorial : ℝ)⁻¹ * ‖z‖ ^ m)).trans_eq ?_
  rw [← hm]; have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  field_simp [hfac]

private lemma genHypergeomTerm_smul_pow (ps qs : List (Matrix n n ℂ)) (z : ℂ) (m : ℕ) :
    genHypergeomTerm ps qs z m = z ^ m • genHypergeomTerm ps qs 1 m := by
  simp only [genHypergeomTerm_def, one_pow, mul_one, smul_smul, mul_comm]

private lemma genHypergeomTerm_three_two_half_eq {P Q R : Matrix n n ℂ}
    (hR : IsPositiveStable R) (z : ℂ) (m : ℕ) :
    genHypergeomTerm [P, (2⁻¹ : ℂ) • Q, (2⁻¹ : ℂ) • (Q + 1)]
      [(2⁻¹ : ℂ) • R, (2⁻¹ : ℂ) • (R + 1)] z m =
      ((m.factorial : ℂ)⁻¹ * z ^ m) •
        (matrixPochhammer P m * (matrixPochhammer Q (2 * m) * (matrixPochhammer R (2 * m))⁻¹)) := by
  have h2m : (2 : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hQ_eq : matrixPochhammer ((2⁻¹ : ℂ) • Q) m * matrixPochhammer ((2⁻¹ : ℂ) • (Q + 1)) m =
      ((2 : ℂ) ^ (2 * m))⁻¹ • matrixPochhammer Q (2 * m) := by
    rw [matrixPochhammer_two_mul, smul_smul, inv_mul_cancel₀ h2m, one_smul]
  have hR_eq : (matrixPochhammer ((2⁻¹ : ℂ) • R) m)⁻¹ *
        (matrixPochhammer ((2⁻¹ : ℂ) • (R + 1)) m)⁻¹ =
      ((2 : ℂ) ^ (2 * m)) • (matrixPochhammer R (2 * m))⁻¹ := by
    have hinv := inv_paramDivList_prod_eq hR (by omega : 1 ≤ 2) m
    rw [paramDivList_two] at hinv
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Nat.cast_ofNat] using hinv
  rw [genHypergeomTerm_def]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [hQ_eq, hR_eq, Matrix.mul_assoc, smul_mul_smul_comm, inv_mul_cancel₀ h2m, one_smul]

private lemma genHypergeomTerm_two_one_eq (P Q B : Matrix n n ℂ) (z : ℂ) (m : ℕ) :
    genHypergeomTerm [P, Q] [B] z m =
      ((m.factorial : ℂ)⁻¹ * z ^ m) •
        (matrixPochhammer P m * (matrixPochhammer Q m * (matrixPochhammer B m)⁻¹)) := by
  rw [genHypergeomTerm_def]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.mul_assoc]

private lemma inv_mul_of_commute {A B : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B)
    (hAB : Commute A B) : (A * B)⁻¹ = A⁻¹ * B⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [hAB.eq, Matrix.mul_assoc, ← Matrix.mul_assoc A, Matrix.mul_nonsing_inv A
    ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mul,
    Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB)]

private lemma inv_matrixGamma_comm_matrixGamma {A B : Matrix n n ℂ} (hAB : Commute A B)
    (hA : IsPositiveStable A) (hB : IsPositiveStable B) :
    Commute (matrixGamma A)⁻¹ (matrixGamma B) :=
  matrixGamma_comm (inv_matrixGamma_comm hAB.symm
    (isUnit_add_nat_smul_one_of_isPositiveStable hA)).symm
    (isUnit_add_nat_smul_one_of_isPositiveStable hB)

private lemma inv_matrixGamma_comm_inv {A B : Matrix n n ℂ} (hAB : Commute A B)
    (hA : IsPositiveStable A) (hB : IsPositiveStable B) :
    Commute (matrixGamma A)⁻¹ (matrixGamma B)⁻¹ :=
  inv_matrixGamma_comm (inv_matrixGamma_comm hAB.symm
    (isUnit_add_nat_smul_one_of_isPositiveStable hA)).symm
    (isUnit_add_nat_smul_one_of_isPositiveStable hB)

private lemma commute_matrixPochhammer {A B : Matrix n n ℂ} (hAB : Commute A B) (j k : ℕ) :
    Commute (matrixPochhammer A j) (matrixPochhammer B k) :=
  matrixPochhammer_comm (matrixPochhammer_comm hAB.symm j).symm k

private lemma commute_gammaPrefactor_three {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R)
    (hQ : IsPositiveStable Q) (hR : IsPositiveStable R) (hRQ : IsPositiveStable (R - Q)) :
    Commute P (matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹) :=
  ((matrixGamma_comm hPR (isUnit_add_nat_smul_one_of_isPositiveStable hR)).mul_right
    (inv_matrixGamma_comm hPQ (isUnit_add_nat_smul_one_of_isPositiveStable hQ))).mul_right
    (inv_matrixGamma_comm (hPR.sub_right hPQ) (isUnit_add_nat_smul_one_of_isPositiveStable hRQ))

private lemma matrixBeta_comm {A B E : Matrix n n ℂ}
    (hAE : Commute A E) (hBE : Commute B E) (hA : IsPositiveStable A) (hB : IsPositiveStable B) :
    Commute (matrixBeta A B) E := by
  have hint := integrableOn_matrixBeta hA hB
  let Ll := ContinuousLinearMap.mul ℝ (Matrix n n ℂ) E
  let Lr := (ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip E
  have hL := (Ll.integral_comp_comm hint).symm; have hR := (Lr.integral_comp_comm hint).symm
  dsimp only [Ll, Lr, ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at hL hR
  rw [commute_iff_eq, matrixBeta_def, hL, hR]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  rw [← Matrix.mul_assoc E, (matrixPow_comm (hAE.symm.sub_right (Commute.one_right E))).eq,
    Matrix.mul_assoc _ E, (matrixPow_comm (hBE.symm.sub_right (Commute.one_right E))).eq,
    ← Matrix.mul_assoc]

private lemma matrixPow_add_nat_smul_one_sub_one (Q : Matrix n n ℂ) {u : ℂ} (hu : u ≠ 0) (k : ℕ) :
    matrixPow u (Q + (k : ℂ) • (1 : Matrix n n ℂ) - 1) = u ^ k • matrixPow u (Q - 1) := by
  rw [show Q + (k : ℂ) • (1 : Matrix n n ℂ) - 1 = (Q - 1) + (k : ℂ) • 1 by abel,
    matrixPow_add_of_commute _ ((Commute.one_right _).smul_right _),
    matrixPow_nat_smul_one hu, mul_smul_comm, Matrix.mul_one]

omit [DecidableEq n] in
private lemma mul_idem_split {A B E : Matrix n n ℂ} (hE : E * E = E) (hBE : Commute B E) :
    (A * B) * E = (A * E) * (B * E) := by
  rw [Matrix.mul_assoc A E (B * E), ← Matrix.mul_assoc E B E, hBE.symm.eq,
    Matrix.mul_assoc B E E, hE, ← Matrix.mul_assoc A B E]

omit [Fintype n] [DecidableEq n] in
private lemma min3_div4_bounds {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ε < a ∧ 2 * ε < b ∧ 2 * ε < c :=
  ⟨min (min a b) c / 4, div_pos (lt_min (lt_min ha hb) hc) (by norm_num),
    by linarith [min_le_left (min a b) c, min_le_left a b],
    by linarith [min_le_left (min a b) c, min_le_right a b],
    by linarith [min_le_right (min a b) c]⟩

omit [Fintype n] [DecidableEq n] in
private lemma summable_nat_add_one_rpow {p : ℝ} (hp : p < -1) :
    Summable fun m : ℕ ↦ (m + 1 : ℝ) ^ p := by
  simpa [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)

omit [Fintype n] [DecidableEq n] in
private lemma integrableOn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (u : Set ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) u) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrableOn_zero
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end HypergeometricHelpers

section EulerBetaSeriesSwap

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma continuousOn_matrixPow_Ioo_beta (A B : Matrix n n ℂ) :
    ContinuousOn
      (fun u : ℝ ↦ matrixPow (u : ℂ) (A - 1) * matrixPow ((1 - u : ℝ) : ℂ) (B - 1))
      (Set.Ioo (0 : ℝ) 1) :=
  ((continuousOn_matrixPow_Ioi (A - 1)).mono Set.Ioo_subset_Ioi_self).mul
    ((continuousOn_matrixPow_Ioi (B - 1)).comp
      (continuous_const.sub continuous_id).continuousOn fun _ hu ↦ sub_pos.mpr hu.2)

private lemma hasSum_pochhammer_mul_matrixBeta {P Q B : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPB : Commute P B) (hQ : IsPositiveStable Q) (hB : IsPositiveStable B)
    (q : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum
      (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹ * z ^ m) •
        (matrixPochhammer P m * matrixBeta (Q + ((q * m : ℕ) : ℂ) • (1 : Matrix n n ℂ)) B))
      (∫ u in Set.Ioo (0 : ℝ) 1,
        matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (B - 1) *
          matrixPow (1 - z * (u : ℂ) ^ q) (-P)) := by
  let betaKer : ℝ → Matrix n n ℂ := fun u ↦
    matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (B - 1)
  let G : ℕ → ℝ → Matrix n n ℂ := fun m u ↦
    betaKer u * (((m.factorial : ℂ)⁻¹ * (z * (u : ℂ) ^ q) ^ m) • matrixPochhammer P m)
  have hterm_eq : ∀ m : ℕ, ((m.factorial : ℂ)⁻¹ * z ^ m) •
      (matrixPochhammer P m * matrixBeta (Q + ((q * m : ℕ) : ℂ) • 1) B) =
      ∫ u in Set.Ioo (0 : ℝ) 1, G m u := fun m ↦ by
    have hQm : IsPositiveStable (Q + ((q * m : ℕ) : ℂ) • (1 : Matrix n n ℂ)) :=
      isPositiveStable_add_smul_one hQ (by rw [Complex.natCast_re]; exact Nat.cast_nonneg _)
    have hmul_int := ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)
      (matrixPochhammer P m)).integral_comp_comm (integrableOn_matrixBeta hQm hB)).symm
    dsimp only [ContinuousLinearMap.mul_apply'] at hmul_int
    rw [← matrixBeta_def] at hmul_int; rw [hmul_int, ← MeasureTheory.integral_smul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hcomm_ker : Commute (matrixPochhammer P m) (betaKer u) :=
      (matrixPow_comm (matrixPochhammer_comm
        (hPQ.sub_right (Commute.one_right P)).symm m).symm).mul_right
        (matrixPow_comm (matrixPochhammer_comm (hPB.sub_right (Commute.one_right P)).symm m).symm)
    dsimp only [G]
    rw [matrixPow_add_nat_smul_one_sub_one Q (Complex.ofReal_ne_zero.mpr hu.1.ne') (q * m),
      smul_mul_assoc, mul_smul_comm, smul_smul, ← Matrix.mul_assoc,
      show matrixPochhammer P m * matrixPow (↑u) (Q - 1) * matrixPow (↑(1 - u)) (B - 1) =
        matrixPochhammer P m * betaKer u from Matrix.mul_assoc _ _ _,
      hcomm_ker.eq, mul_smul_comm]
    congr 1; rw [mul_pow, ← pow_mul, mul_comm q m]; ring
  have hbeta_int : IntegrableOn betaKer (Set.Ioo (0 : ℝ) 1) := integrableOn_matrixBeta hQ hB
  have hG_le : ∀ m : ℕ, ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ‖G m u‖ ≤ ‖((m.factorial : ℂ)⁻¹ * z ^ m) • matrixPochhammer P m‖ * ‖betaKer u‖ :=
    fun m u hu ↦ (norm_mul_le _ _).trans <| by
      have hu_norm : ‖(u : ℂ) ^ (q * m)‖ ≤ 1 := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
        exact pow_le_one₀ hu.1.le hu.2.le
      rw [show ((m.factorial : ℂ)⁻¹ * (z * (u : ℂ) ^ q) ^ m) • matrixPochhammer P m =
          (u : ℂ) ^ (q * m) • (((m.factorial : ℂ)⁻¹ * z ^ m) • matrixPochhammer P m) by
        rw [smul_smul]; congr 1; rw [mul_pow, ← pow_mul]; ring, norm_smul, mul_comm ‖betaKer u‖]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) hu_norm) (norm_nonneg _)
  have hG_int : ∀ m : ℕ, Integrable (G m) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun m ↦
    (hbeta_int.norm.const_mul _).mono' (ContinuousOn.aestronglyMeasurable
      ((continuousOn_matrixPow_Ioo_beta Q B).mul (((continuous_const.mul ((continuous_const.mul
        (Complex.continuous_ofReal.pow q)).pow m)).smul continuous_const).continuousOn))
      measurableSet_Ioo) ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall (hG_le m)))
  have hG_sum : Summable fun m : ℕ ↦ ∫ u in Set.Ioo (0 : ℝ) 1, ‖G m u‖ :=
    ((summable_norm_matrixPochhammer_div_factorial P hz).mul_left
      (∫ u in Set.Ioo (0 : ℝ) 1, ‖betaKer u‖)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦
      (MeasureTheory.integral_mono_ae (hG_int m).norm (hbeta_int.norm.const_mul _)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall (hG_le m)))).trans_eq
        (by rw [MeasureTheory.integral_const_mul, mul_comm])
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm hG_int hG_sum
  have hcongr_rhs : (∫ u in Set.Ioo (0 : ℝ) 1, ∑' m : ℕ, G m u) =
      ∫ u in Set.Ioo (0 : ℝ) 1, betaKer u * matrixPow (1 - z * (u : ℂ) ^ q) (-P) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hzu : ‖z * (u : ℂ) ^ q‖ < 1 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
      exact (mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ hu.1.le hu.2.le)).trans_lt hz
    let Lu := ContinuousLinearMap.mul ℝ (Matrix n n ℂ) (betaKer u)
    simpa [G, Lu] using ((hasSum_matrixPochhammer_div_factorial P hzu).map Lu Lu.continuous).tsum_eq
  rw [hcongr_rhs] at hswap; exact hswap.congr_fun hterm_eq

end EulerBetaSeriesSwap

section TheoremOne

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Euler-type integral representation for `${}_3F_2(P, Q/2, (Q+I)/2; R/2, (R+I)/2; z)` on
`(0, 1)` for commuting matrices `P, Q, R` with `Q, R, R - Q` positive stable and `‖z‖ < 1`
(`main.tex:146-169`). -/
theorem thm1 {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hR : IsPositiveStable R) (hRQ : IsPositiveStable (R - Q))
    {z : ℂ} (hz : ‖z‖ < 1) :
    hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
      ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) z =
      (matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹) *
        ∫ u in Set.Ioo (0 : ℝ) 1,
          matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) *
            matrixPow (1 - z * (u : ℂ) ^ 2) (-P) := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact Subsingleton.elim _ _
  let C_gamma : Matrix n n ℂ := matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹
  have hcomm_C : Commute P C_gamma := commute_gammaPrefactor_three hPQ hPR hQ hR hRQ
  have hswap := hasSum_pochhammer_mul_matrixBeta hPQ (hPR.sub_right hPQ) hQ hRQ 2 hz
  let LC : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := ContinuousLinearMap.mul ℝ (Matrix n n ℂ) C_gamma
  have hhas : HasSum
      (genHypergeomTerm [P, (2⁻¹ : ℂ) • Q, (2⁻¹ : ℂ) • (Q + 1)]
        [(2⁻¹ : ℂ) • R, (2⁻¹ : ℂ) • (R + 1)] z)
      (C_gamma * ∫ u in Set.Ioo (0 : ℝ) 1, matrixPow (u : ℂ) (Q - 1) *
        matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) * matrixPow (1 - z * (u : ℂ) ^ 2) (-P)) :=
    (hswap.map LC LC.continuous).congr_fun fun m ↦ Eq.symm (by
      dsimp only [LC, Function.comp_apply, ContinuousLinearMap.mul_apply']
      rw [mul_smul_comm, ← Matrix.mul_assoc, (matrixPochhammer_comm hcomm_C.symm m).eq,
        Matrix.mul_assoc, ← matrixPochhammer_div_eq_beta hQR hQ hRQ (2 * m),
        ← genHypergeomTerm_three_two_half_eq hR z m])
  rw [hypergeomMatrix3F2_def, genHypergeomMatrix_def, hhas.tsum_eq]

/-- Polynomial specialization of the `${}_3F_2` Euler integral for `P = -(k : ℂ) • 1` (`k : ℕ`)
(`main.tex:171-176`). -/
theorem corAfterThm1 {Q R : Matrix n n ℂ}
    (hQR : Commute Q R) (hQ : IsPositiveStable Q) (hR : IsPositiveStable R)
    (hRQ : IsPositiveStable (R - Q)) {z : ℂ} (hz : ‖z‖ < 1) (k : ℕ) :
    hypergeomMatrix3F2 (-(k : ℂ) • (1 : Matrix n n ℂ)) ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
      ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) z =
      (matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹) *
        ∫ u in Set.Ioo (0 : ℝ) 1,
          matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) *
            matrixPow (1 - z * (u : ℂ) ^ 2) ((k : ℂ) • (1 : Matrix n n ℂ)) := by
  simpa only [neg_smul, neg_neg] using
    thm1 ((Commute.one_left Q).smul_left (-(k : ℂ)))
      ((Commute.one_left R).smul_left (-(k : ℂ))) hQR hQ hR hRQ hz

end TheoremOne

section SpectralBlockConvergence

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma spec_re_pos {P Q R L : Matrix n n ℂ} {t : ℂ × ℂ × ℂ}
    (h : ∀ a b c k : ℂ, a * t.1 + b * t.2.1 + c * t.2.2 + k ∈
      spectrum ℂ (a • P + b • Q + c • R + k • (1 : Matrix n n ℂ)))
    (hL_pos : IsPositiveStable L) (w a b c k : ℂ)
    (hL : L = a • P + b • Q + c • R + k • (1 : Matrix n n ℂ))
    (hw : w = a * t.1 + b * t.2.1 + c * t.2.2 + k) : 0 < w.re :=
  (isPositiveStable_def L).mp hL_pos w (by rw [hL, hw]; exact h a b c k)

private lemma nil_lin {P Q R E : Matrix n n ℂ} {t : ℂ × ℂ × ℂ} {D : ℕ}
    (h : ∀ a b c k : ℂ, ((a • P + b • Q + c • R + k • (1 : Matrix n n ℂ)) -
      (a * t.1 + b * t.2.1 + c * t.2.2 + k) • (1 : Matrix n n ℂ)) ^ D * E = 0)
    (w a b c k : ℂ) {L : Matrix n n ℂ}
    (hL : L = a • P + b • Q + c • R + k • (1 : Matrix n n ℂ))
    (hw : w = a * t.1 + b * t.2.1 + c * t.2.2 + k) :
    (L - w • (1 : Matrix n n ℂ)) ^ D * E = 0 := by
  rw [hL, hw]; exact h a b c k

private lemma inv_add_nat_smul_spectralBlockShift_mul {A E : Matrix n n ℂ} {w : ℂ} {d : ℕ}
    (hE : E * E = E) (hAE : Commute A E) (hA : IsPositiveStable A)
    (hw : 0 < w.re) (hd : 1 ≤ d) (hNil : (A - w • (1 : Matrix n n ℂ)) ^ d * E = 0) (m : ℕ) :
    (spectralBlockShift A E w + (m : ℂ) • (1 : Matrix n n ℂ))⁻¹ * E =
      (A + (m : ℂ) • (1 : Matrix n n ℂ))⁻¹ * E := by
  have hS : spectralBlockShift (A + (m : ℂ) • 1) E (w + m) =
      spectralBlockShift A E w + (m : ℂ) • 1 := by
    simp only [spectralBlockShift_def, Matrix.mul_add, mul_smul_comm, Matrix.mul_one,
      add_smul, smul_sub]; abel
  have hS_pos := isPositiveStable_spectralBlockShift hE hAE hd hNil hw
  have h := inv_matrixPochhammer_spectralBlockShift_mul (m := 1) (w := w + m) hE
    (hAE.add_left ((Commute.one_left E).smul_left (m : ℂ)))
    (by simpa using isUnit_add_nat_smul_one_of_isPositiveStable hA m)
    (by simpa [hS] using isUnit_add_nat_smul_one_of_isPositiveStable hS_pos m)
  simpa [hS] using h

private lemma norm_matrixBeta_add_mul_smul_one_mul_le
    {Q B E : Matrix n n ℂ} {μ β : ℂ} {d : ℕ}
    (hE : E * E = E) (hQE : Commute Q E) (hBE : Commute B E) (hd : 1 ≤ d)
    (hNilQ : ((Q - 1) - (μ - 1) • (1 : Matrix n n ℂ)) ^ d * E = 0)
    (hNilB : ((B - 1) - (β - 1) • (1 : Matrix n n ℂ)) ^ d * E = 0)
    (hQ : IsPositiveStable Q) (hB : IsPositiveStable B)
    {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) (hεμ : ε < μ.re) (hεβ : ε < β.re) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      ‖matrixBeta (Q + ((q * m : ℕ) : ℂ) • (1 : Matrix n n ℂ)) B * E‖ ≤
        C * (m + 1 : ℝ) ^ (-(β.re - ε)) := by
  have hQ1E := hQE.sub_left (Commute.one_left E)
  have hB1E := hBE.sub_left (Commute.one_left E)
  obtain ⟨C₁, _, hB₁⟩ :=
    norm_matrixPow_Ioo_le (spectrum_spectralBlockShift_subset hE hQ1E hd hNilQ) hε
  obtain ⟨C₂, _, hB₂⟩ :=
    norm_matrixPow_Ioo_le (spectrum_spectralBlockShift_subset hE hB1E hd hNilB) hε
  obtain ⟨C₃, _, hB₃⟩ := beta_shift_le (a := μ.re - ε) (b := β.re - ε)
    (sub_pos.mpr hεμ) (sub_pos.mpr hεβ) hq
  refine ⟨C₁ * C₂ * ‖E‖ ^ 2 * C₃ + 1, by positivity, fun m ↦ ?_⟩
  have hQm : IsPositiveStable (Q + ((q * m : ℕ) : ℂ) • (1 : Matrix n n ℂ)) :=
    isPositiveStable_add_smul_one hQ (by rw [Complex.natCast_re]; exact Nat.cast_nonneg _)
  let LE : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := (ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip E
  have hmul_int := (LE.integral_comp_comm (integrableOn_matrixBeta hQm hB)).symm
  dsimp only [LE, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at hmul_int
  rw [← matrixBeta_def] at hmul_int; rw [hmul_int]
  have hint_rhs : Integrable (fun u : ℝ ↦ (C₁ * C₂ * ‖E‖ ^ 2) *
        (u ^ ((μ.re - ε) + (q * m : ℕ) - 1) * (1 - u) ^ ((β.re - ε) - 1)))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
      ⟨by have : 0 < μ.re - ε := sub_pos.mpr hεμ; positivity, sub_pos.mpr hεβ⟩).const_mul _
  have hnorm_le : ‖∫ u in Set.Ioo (0 : ℝ) 1,
        (matrixPow (u : ℂ) (Q + ((q * m : ℕ) : ℂ) • 1 - 1) *
          matrixPow ((1 - u : ℝ) : ℂ) (B - 1)) * E‖ ≤
      (C₁ * C₂ * ‖E‖ ^ 2) * ∫ u in Set.Ioo (0 : ℝ) 1,
        u ^ ((μ.re - ε) + (q * m : ℕ) - 1) * (1 - u) ^ ((β.re - ε) - 1) := by
    rw [← MeasureTheory.integral_const_mul]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans (MeasureTheory.integral_mono_ae
      (LE.integrable_comp (integrableOn_matrixBeta hQm hB)).norm hint_rhs ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [matrixPow_add_nat_smul_one_sub_one Q (Complex.ofReal_ne_zero.mpr hu.1.ne') (q * m),
      smul_mul_assoc, smul_mul_assoc, mul_idem_split hE (matrixPow_comm hB1E.symm).symm,
      ← matrixPow_spectralBlockShift_mul (w := μ - 1) _ hE hQ1E,
      ← matrixPow_spectralBlockShift_mul (w := β - 1) _ hE hB1E,
      norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
    have hm1 := (norm_mul_le _ E).trans (mul_le_mul_of_nonneg_right (hB₁ u hu) (norm_nonneg E))
    have hm2 := (norm_mul_le _ E).trans (mul_le_mul_of_nonneg_right
      (hB₂ (1 - u) ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩) (norm_nonneg E))
    refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul hm1 hm2 (norm_nonneg _) ((norm_nonneg _).trans hm1)))
      (pow_nonneg hu.1.le _)).trans_eq ?_
    rw [← Real.rpow_natCast u (q * m), show u ^ ((q * m : ℕ) : ℝ) *
        (C₁ * u ^ ((μ - 1).re - ε) * ‖E‖ * (C₂ * (1 - u) ^ ((β - 1).re - ε) * ‖E‖)) =
        C₁ * C₂ * ‖E‖ ^ 2 * ((u ^ ((μ - 1).re - ε) * u ^ ((q * m : ℕ) : ℝ)) *
          (1 - u) ^ ((β - 1).re - ε)) by ring, ← Real.rpow_add hu.1,
      show (μ - 1).re - ε + (q * m : ℕ) = μ.re - ε + (q * m : ℕ) - 1 by simp; ring,
      show (β - 1).re - ε = β.re - ε - 1 by simp; ring]
  refine (hnorm_le.trans (mul_le_mul_of_nonneg_left (hB₃ m) (by positivity))).trans ?_
  rw [← mul_assoc]; gcongr; linarith

private lemma norm_pochhammer_ratio_idem_le
    {P Q B E : Matrix n n ℂ} {α μ β : ℂ} {d q : ℕ}
    (hq : 1 ≤ q) (hPQ : Commute P Q) (hPB : Commute P B) (hQB : Commute Q B)
    (hE : E * E = E) (hPE : Commute P E) (hQE : Commute Q E) (hBE : Commute B E)
    (hd : 1 ≤ d) (hQ : IsPositiveStable Q) (hB : IsPositiveStable B)
    (hBQ : IsPositiveStable (B - Q))
    (hNilP : (P - α • (1 : Matrix n n ℂ)) ^ d * E = 0)
    (hNilQ1 : ((Q - 1) - (μ - 1) • (1 : Matrix n n ℂ)) ^ d * E = 0)
    (hNilBQ1 : ((B - Q - 1) - (β - 1) • (1 : Matrix n n ℂ)) ^ d * E = 0)
    {ε : ℝ} (hε : 0 < ε) (hεμ : ε < μ.re) (hεβ : ε < β.re) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      ‖(((m.factorial : ℂ)⁻¹) • (matrixPochhammer P m *
          (matrixPochhammer Q (q * m) * (matrixPochhammer B (q * m))⁻¹))) * E‖ ≤
        C * (m + 1 : ℝ) ^ (-(β.re - α.re) - 1 + 2 * ε) := by
  let S_P := spectralBlockShift P E α
  obtain ⟨C₁, hC₁, hB₁⟩ := norm_matrixPochhammer_div_factorial_le_of_spectrum_singleton
    (spectrum_spectralBlockShift_subset hE hPE hd hNilP) hε
  obtain ⟨C₂, _, hB₂⟩ := norm_matrixBeta_add_mul_smul_one_mul_le hE hQE (hBE.sub_left hQE) hd
    hNilQ1 hNilBQ1 hQ hBQ hq hε hεμ hεβ
  let C_g := matrixGamma B * (matrixGamma Q)⁻¹ * (matrixGamma (B - Q))⁻¹
  refine ⟨‖C_g‖ * C₁ * C₂ + 1, by positivity, fun m ↦ ?_⟩
  have hcomm_C := commute_gammaPrefactor_three hPQ hPB hQ hB hBQ
  have hQm : IsPositiveStable (Q + ((q * m : ℕ) : ℂ) • (1 : Matrix n n ℂ)) :=
    isPositiveStable_add_smul_one hQ (by rw [Complex.natCast_re]; exact Nat.cast_nonneg _)
  have hBetaE := matrixBeta_comm (hQE.add_left ((Commute.one_left _).smul_left _))
    (hBE.sub_left hQE) hQm hBQ
  have hid : (((m.factorial : ℂ)⁻¹) • (matrixPochhammer P m *
        (matrixPochhammer Q (q * m) * (matrixPochhammer B (q * m))⁻¹))) * E =
      C_g * ((((m.factorial : ℂ)⁻¹) • matrixPochhammer S_P m) *
        (matrixBeta (Q + ((q * m : ℕ) : ℂ) • 1) (B - Q) * E)) := by
    rw [matrixPochhammer_div_eq_beta hQB hQ hBQ (q * m), ← Matrix.mul_assoc (matrixPochhammer P m),
      (matrixPochhammer_comm hcomm_C.symm m).symm.eq, smul_mul_assoc, Matrix.mul_assoc C_g,
      Matrix.mul_assoc C_g, ← mul_smul_comm]
    congr 1
    rw [mul_idem_split hE hBetaE, (matrixPochhammer_spectralBlockShift_mul hE hPE m).symm,
      ← mul_idem_split hE hBetaE, Matrix.mul_assoc, ← smul_mul_assoc]
  rw [hid]
  refine ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul (hB₁ m) (hB₂ m) (norm_nonneg _) (by positivity))) (norm_nonneg C_g))).trans ?_
  rw [show ‖C_g‖ * ((C₁ * (m + 1 : ℝ) ^ (α.re - 1 + ε)) * (C₂ * (m + 1 : ℝ) ^ (-(β.re - ε)))) =
      (‖C_g‖ * C₁ * C₂) * ((m + 1 : ℝ) ^ (α.re - 1 + ε) * (m + 1 : ℝ) ^ (-(β.re - ε))) by ring,
    ← Real.rpow_add (by positivity : (0 : ℝ) < m + 1),
    show α.re - 1 + ε + -(β.re - ε) = -(β.re - α.re) - 1 + 2 * ε by ring]
  gcongr; linarith

private lemma summable_three_two_half_one {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hR : IsPositiveStable R)
    (hRQ : IsPositiveStable (R - Q)) (hRQP : IsPositiveStable (R - Q - P)) :
    Summable (genHypergeomTerm [P, (2⁻¹ : ℂ) • Q, (2⁻¹ : ℂ) • (Q + 1)]
      [(2⁻¹ : ℂ) • R, (2⁻¹ : ℂ) • (R + 1)] 1) := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact summable_zero.congr fun m ↦ Subsingleton.elim _ _
  obtain ⟨T, E, D, hD, _, hE_sum, hE_idem, _, hE_comm, hE_nil, hE_spec⟩ :=
    exists_joint_spectral_idempotents hPQ hPR hQR
  let f := genHypergeomTerm [P, (2⁻¹ : ℂ) • Q, (2⁻¹ : ℂ) • (Q + 1)]
    [(2⁻¹ : ℂ) • R, (2⁻¹ : ℂ) • (R + 1)] 1
  suffices hblock : ∀ t ∈ T, Summable fun m : ℕ ↦ f m * E t from
    (summable_sum hblock).congr fun m ↦ by rw [← Finset.mul_sum, hE_sum, Matrix.mul_one]
  intro t ht
  by_cases hEt : E t = 0
  · simp [hEt]
  obtain ⟨ε, hε_pos, hεμ, hεβ, h2ε_lt⟩ := min3_div4_bounds
    (spec_re_pos (hE_spec t ht hEt) hQ t.2.1 0 1 0 0 (by module) (by ring))
    (spec_re_pos (hE_spec t ht hEt) hRQ (t.2.2 - t.2.1) 0 (-1) 1 0 (by module) (by ring))
    (spec_re_pos (hE_spec t ht hEt) hRQP (t.2.2 - t.2.1 - t.1)
      (-1) (-1) 1 0 (by module) (by ring))
  obtain ⟨C, _, hB⟩ := norm_pochhammer_ratio_idem_le (α := t.1) (μ := t.2.1) (β := t.2.2 - t.2.1)
    (by omega : 1 ≤ 2) hPQ hPR hQR (hE_idem t ht) (hE_comm t ht).1 (hE_comm t ht).2.1
    (hE_comm t ht).2.2 hD hQ hR hRQ
    (nil_lin (hE_nil t ht) t.1 1 0 0 0 (by module) (by ring))
    (nil_lin (hE_nil t ht) (t.2.1 - 1) 0 1 0 (-1) (by module) (by ring))
    (nil_lin (hE_nil t ht) (t.2.2 - t.2.1 - 1) 0 (-1) 1 (-1) (by module) (by ring))
    hε_pos hεμ (by linarith : ε < (t.2.2 - t.2.1).re)
  refine ((summable_nat_add_one_rpow
    (by linarith : -(t.2.2 - t.2.1 - t.1).re - 1 + 2 * ε < -1)).mul_left C).of_norm_bounded
    fun m ↦ ?_
  simpa only [f, genHypergeomTerm_three_two_half_eq hR 1 m, one_pow, mul_one,
    show -((t.2.2 - t.2.1).re - t.1.re) - 1 + 2 * ε =
      -(t.2.2 - t.2.1 - t.1).re - 1 + 2 * ε by simp only [Complex.sub_re]] using hB m

private lemma dominated_integrand_three_two {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hRQ : IsPositiveStable (R - Q))
    (hRQP : IsPositiveStable (R - Q - P)) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioo (0 : ℝ) 1) ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        ‖matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) *
          matrixPow (1 - (r : ℂ) * (u : ℂ) ^ 2) (-P)‖ ≤ bound u := by
  rcases isEmpty_or_nonempty n with _ | _
  · refine ⟨fun _ ↦ 0, integrableOn_zero, fun _ _ _ _ ↦ ?_⟩
    exact le_of_eq (by rw [Subsingleton.elim (matrixPow _ (Q - 1) * _ * _) 0, norm_zero])
  obtain ⟨T, E, D, hD, _, hE_sum, hE_idem, _, hE_comm, hE_nil, hE_spec⟩ :=
    exists_joint_spectral_idempotents hPQ hPR hQR
  have hblock : ∀ t : ℂ × ℂ × ℂ, ∃ g : ℝ → ℝ, t ∈ T → IntegrableOn g (Set.Ioo (0 : ℝ) 1) ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        ‖(matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) *
          matrixPow (1 - (r : ℂ) * (u : ℂ) ^ 2) (-P)) * E t‖ ≤ g u := by
    intro t
    by_cases ht : t ∈ T
    · by_cases hEt : E t = 0
      · exact ⟨fun _ ↦ 0, fun _ ↦ ⟨integrableOn_zero, fun _ _ _ _ ↦ by simp [hEt]⟩⟩
      obtain ⟨ε, hε_pos, hεμ, hεβ, hεδ⟩ := min3_div4_bounds
        (spec_re_pos (hE_spec t ht hEt) hQ t.2.1 0 1 0 0 (by module) (by ring))
        (spec_re_pos (hE_spec t ht hEt) hRQ (t.2.2 - t.2.1) 0 (-1) 1 0 (by module) (by ring))
        (spec_re_pos (hE_spec t ht hEt) hRQP (t.2.2 - t.2.1 - t.1)
          (-1) (-1) 1 0 (by module) (by ring))
      have hQ1E : Commute (Q - 1) (E t) := (hE_comm t ht).2.1.sub_left (Commute.one_left _)
      have hRQ1E : Commute (R - Q - 1) (E t) :=
        ((hE_comm t ht).2.2.sub_left (hE_comm t ht).2.1).sub_left (Commute.one_left _)
      have hPE_neg : Commute (-P) (E t) := (hE_comm t ht).1.neg_left
      obtain ⟨C₁, _, hB₁⟩ := norm_matrixPow_Ioo_le
        (spectrum_spectralBlockShift_subset (hE_idem t ht) hQ1E hD
          (nil_lin (hE_nil t ht) (t.2.1 - 1) 0 1 0 (-1) (by module) (by ring))) hε_pos
      obtain ⟨C₂, _, hB₂⟩ := norm_matrixPow_Ioo_le
        (spectrum_spectralBlockShift_subset (hE_idem t ht) hRQ1E hD
          (nil_lin (hE_nil t ht) (t.2.2 - t.2.1 - 1) 0 (-1) 1 (-1) (by module) (by ring))) hε_pos
      obtain ⟨C₃, hC₃pos, hB₃⟩ := norm_matrixPow_Ioo_le
        (spectrum_spectralBlockShift_subset (hE_idem t ht) hPE_neg hD
          (nil_lin (hE_nil t ht) (-t.1) (-1) 0 0 0 (by module) (by ring)))
        (by positivity : 0 < ε + max 0 (-t.1.re))
      let r_exp : ℝ := (-t.1).re - (ε + max 0 (-t.1.re))
      let β_t : ℝ := (t.2.2 - t.2.1).re - ε + r_exp
      have hβ_pos : 0 < β_t := by
        have := Complex.sub_re (t.2.2 - t.2.1) t.1
        rcases max_cases (0 : ℝ) (-t.1.re) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
          dsimp only [β_t, r_exp] <;> rw [hm, Complex.neg_re] <;> linarith
      let C_t : ℝ := C₁ * C₂ * C₃ * ‖E t‖ ^ 3
      refine ⟨fun u ↦ C_t * (u ^ (t.2.1.re - ε - 1) * (1 - u) ^ (β_t - 1)), fun _ ↦
        ⟨(TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
          ⟨sub_pos.mpr hεμ, hβ_pos⟩).const_mul C_t, fun r hr u hu ↦ ?_⟩⟩
      have h1u0 : 0 < 1 - u := sub_pos.mpr hu.2
      have hrpow_le : (1 - r * u ^ 2) ^ r_exp ≤ (1 - u) ^ r_exp :=
        Real.rpow_le_rpow_of_nonpos h1u0 (by nlinarith [hr.1, hr.2, hu.1, hu.2])
          (by dsimp only [r_exp]; linarith [le_max_right (0 : ℝ) (-t.1.re), Complex.neg_re t.1])
      rw [show 1 - (r : ℂ) * (u : ℂ) ^ 2 = ((1 - r * u ^ 2 : ℝ) : ℂ) by push_cast; ring,
        mul_idem_split (hE_idem t ht) (matrixPow_comm hPE_neg.symm).symm,
        mul_idem_split (hE_idem t ht) (matrixPow_comm hRQ1E.symm).symm,
        ← matrixPow_spectralBlockShift_mul (w := t.2.1 - 1) _ (hE_idem t ht) hQ1E,
        ← matrixPow_spectralBlockShift_mul (w := t.2.2 - t.2.1 - 1) _ (hE_idem t ht) hRQ1E,
        ← matrixPow_spectralBlockShift_mul (w := -t.1) _ (hE_idem t ht) hPE_neg]
      have hm1 := (norm_mul_le _ (E t)).trans
        (mul_le_mul_of_nonneg_right (hB₁ u hu) (norm_nonneg (E t)))
      have hm2 := (norm_mul_le _ (E t)).trans (mul_le_mul_of_nonneg_right
        (hB₂ (1 - u) ⟨h1u0, sub_lt_self 1 hu.1⟩) (norm_nonneg (E t)))
      have hm3 := (norm_mul_le _ (E t)).trans (mul_le_mul_of_nonneg_right ((hB₃ (1 - r * u ^ 2)
        ⟨by nlinarith [hr.1, hr.2, hu.1, hu.2],
          by nlinarith [mul_pos hr.1 (sq_pos_of_pos hu.1)]⟩).trans
          (mul_le_mul_of_nonneg_left hrpow_le hC₃pos.le)) (norm_nonneg (E t)))
      have hm12 := (norm_mul_le _ _).trans (mul_le_mul hm1 hm2 (norm_nonneg _)
        ((norm_nonneg _).trans hm1))
      refine ((norm_mul_le _ _).trans (mul_le_mul hm12 hm3 (norm_nonneg _)
        ((norm_nonneg _).trans hm12))).trans_eq ?_
      dsimp only [C_t]
      rw [show (t.2.1 - 1).re - ε = t.2.1.re - ε - 1 by simp; ring,
        show β_t - 1 = ((t.2.2 - t.2.1 - 1).re - ε) + r_exp by simp [β_t]; ring,
        Real.rpow_add h1u0]; ring
    · exact ⟨fun _ ↦ 0, fun h ↦ (ht h).elim⟩
  choose g hg using hblock
  refine ⟨fun u ↦ ∑ t ∈ T, g t u,
    integrableOn_finset_sum T g (Set.Ioo (0 : ℝ) 1) fun t ht ↦ (hg t ht).1, fun r hr u hu ↦ ?_⟩
  let M : Matrix n n ℂ := matrixPow (u : ℂ) (Q - 1) *
    matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) * matrixPow (1 - (r : ℂ) * (u : ℂ) ^ 2) (-P)
  change ‖M‖ ≤ _
  rw [show M = ∑ t ∈ T, M * E t by rw [← Finset.mul_sum, hE_sum, Matrix.mul_one]]
  exact (norm_sum_le T fun t ↦ M * E t).trans (Finset.sum_le_sum fun t ht ↦ (hg t ht).2 r hr u hu)

private lemma two_one_neg_one_block_est {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hRP : IsPositiveStable (R - P))
    (hRQP : IsPositiveStable (R - Q - P)) :
    ∃ (T : Finset (ℂ × ℂ × ℂ)) (E : ℂ × ℂ × ℂ → Matrix n n ℂ),
      (∑ t ∈ T, E t = 1) ∧
      (∀ t ∈ T, E t ≠ 0 → ∀ a b c k : ℂ,
        a * t.1 + b * t.2.1 + c * t.2.2 + k ∈
          spectrum ℂ (a • P + b • Q + c • R + k • (1 : Matrix n n ℂ))) ∧
      ∀ t ∈ T, E t ≠ 0 →
        ∀ {ε : ℝ}, 0 < ε → ε < t.2.1.re → ε < (t.2.2 - t.2.1 - t.1).re →
          ∃ C > 0, ∃ C' > 0, ∀ m : ℕ,
            let a := fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) •
              (matrixPochhammer P k * (matrixPochhammer Q k * (matrixPochhammer (R - P) k)⁻¹))
            ‖a m * E t‖ ≤ C * (m + 1 : ℝ) ^ (-(t.2.2 - t.2.1 - 2 * t.1).re - 1 + 2 * ε) ∧
            ‖(a (m + 1) - a m) * E t‖ ≤
              C' * (m + 1 : ℝ) ^ (-(t.2.2 - t.2.1 - 2 * t.1).re - 2 + 2 * ε) := by
  obtain ⟨T, E, D, hD, _, hE_sum, hE_idem, _, hE_comm, hE_nil, hE_spec⟩ :=
    exists_joint_spectral_idempotents hPQ hPR hQR
  refine ⟨T, E, hE_sum, hE_spec, fun t ht hEt ε hε hεμ hεβ ↦ ?_⟩
  have hRPE : Commute (R - P) (E t) := (hE_comm t ht).2.2.sub_left (hE_comm t ht).1
  have hQRP : Commute Q (R - P) := hQR.sub_right hPQ.symm
  have hRQP_eq : (R - P) - Q = R - Q - P := by abel
  obtain ⟨C, hC_pos, hB⟩ := norm_pochhammer_ratio_idem_le
    (α := t.1) (μ := t.2.1) (β := t.2.2 - t.2.1 - t.1) (by omega : 1 ≤ 1) hPQ
    (hPR.sub_right (Commute.refl P)) hQRP (hE_idem t ht) (hE_comm t ht).1 (hE_comm t ht).2.1
    hRPE hD hQ hRP (hRQP_eq ▸ hRQP)
    (nil_lin (hE_nil t ht) t.1 1 0 0 0 (by module) (by ring))
    (nil_lin (hE_nil t ht) (t.2.1 - 1) 0 1 0 (-1) (by module) (by ring))
    (by rw [hRQP_eq]
        exact nil_lin (hE_nil t ht) (t.2.2 - t.2.1 - t.1 - 1) (-1) (-1) 1 (-1)
          (by module) (by ring))
    hε hεμ hεβ
  have hnu := spec_re_pos (hE_spec t ht hEt) hRP (t.2.2 - t.1) (-1) 0 1 0 (by module) (by ring)
  let S_RP := spectralBlockShift (R - P) (E t) (t.2.2 - t.1)
  obtain ⟨C_inv, _, hB_inv⟩ := norm_add_ofReal_smul_one_inv_le_of_spectrum_singleton
    (spectrum_spectralBlockShift_subset (hE_idem t ht) hRPE hD
      (nil_lin (hE_nil t ht) (t.2.2 - t.1) (-1) 0 1 0 (by module) (by ring))) hnu
  let A₁ : Matrix n n ℂ := (2 : ℂ) • P + Q - R - 1
  let A₀ : Matrix n n ℂ := P * Q - R + P
  let C' : ℝ := C * (‖A₁‖ + ‖A₀‖) * C_inv * ‖E t‖ + 1
  refine ⟨C, hC_pos, C', by positivity, fun m ↦ ?_⟩
  let a := fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) •
    (matrixPochhammer P k * (matrixPochhammer Q k * (matrixPochhammer (R - P) k)⁻¹))
  have h_am : ‖a m * E t‖ ≤ C * (m + 1 : ℝ) ^ (-(t.2.2 - t.2.1 - 2 * t.1).re - 1 + 2 * ε) := by
    simpa only [a, one_mul, show -((t.2.2 - t.2.1 - t.1).re - t.1.re) - 1 + 2 * ε =
      -(t.2.2 - t.2.1 - 2 * t.1).re - 1 + 2 * ε by
      simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, sub_zero]; ring] using hB m
  refine ⟨h_am, ?_⟩
  change ‖(a (m + 1) - a m) * E t‖ ≤ _
  have hRP_m_u := isUnit_add_nat_smul_one_of_isPositiveStable hRP m
  have hRP_poch_u := isUnit_matrixPochhammer_of_isPositiveStable hRP m
  have hinv_succ : (matrixPochhammer (R - P) (m + 1))⁻¹ =
      (matrixPochhammer (R - P) m)⁻¹ * (R - P + (m : ℂ) • (1 : Matrix n n ℂ))⁻¹ := by
    rw [matrixPochhammer_succ]
    exact inv_mul_of_commute hRP_poch_u hRP_m_u ((matrixPochhammer_comm
      ((Commute.refl (R - P)).add_left ((Commute.one_left _).smul_left (m : ℂ))) m).symm)
  have ha_succ : a (m + 1) = a m * (((m + 1 : ℂ)⁻¹) • ((P + (m : ℂ) • (1 : Matrix n n ℂ)) *
      (Q + (m : ℂ) • (1 : Matrix n n ℂ)) * (R - P + (m : ℂ) • (1 : Matrix n n ℂ))⁻¹)) := by
    have hPQc := matrixPochhammer_comm (hPQ.add_left ((Commute.one_left Q).smul_left (m : ℂ))) m
    have hPRc := inv_matrixPochhammer_comm ((hPR.sub_right (Commute.refl P)).add_left
      ((Commute.one_left (R - P)).smul_left (m : ℂ))) m hRP_poch_u
    have hQRc := inv_matrixPochhammer_comm
      (hQRP.add_left ((Commute.one_left (R - P)).smul_left (m : ℂ))) m hRP_poch_u
    dsimp only [a]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv, mul_comm ((m : ℂ) + 1)⁻¹,
      matrixPochhammer_succ P m, matrixPochhammer_succ Q m, hinv_succ, ← smul_smul,
      smul_mul_assoc, mul_smul_comm]
    congr 1; congr 1; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P + (m : ℂ) • 1) (matrixPochhammer Q m), hPQc.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Q + (m : ℂ) • 1), hQRc.eq,
      Matrix.mul_assoc (matrixPochhammer (R - P) m)⁻¹, ← Matrix.mul_assoc (P + (m : ℂ) • 1),
      hPRc.eq, Matrix.mul_assoc]
  have ha_m_eq : a m = a m * (((m + 1 : ℂ)⁻¹) • (((m + 1 : ℂ) •
      (R - P + (m : ℂ) • (1 : Matrix n n ℂ))) * (R - P + (m : ℂ) • (1 : Matrix n n ℂ))⁻¹)) := by
    rw [smul_mul_assoc (m + 1 : ℂ), smul_smul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero m),
      one_smul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hRP_m_u),
      Matrix.mul_one]
  have hpoly_diff : (P + (m : ℂ) • (1 : Matrix n n ℂ)) * (Q + (m : ℂ) • (1 : Matrix n n ℂ)) -
      (m + 1 : ℂ) • (R - P + (m : ℂ) • (1 : Matrix n n ℂ)) = (m : ℂ) • A₁ + A₀ := by
    dsimp only [A₁, A₀]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, smul_mul_assoc, mul_smul_comm,
      Matrix.one_mul, Matrix.mul_one, smul_mul_smul_comm, Matrix.mul_one]
    ext i j; by_cases hij : i = j <;> simp [hij] <;> ring
  have hA₁E : Commute A₁ (E t) := ((((hE_comm t ht).1.smul_left _).add_left
    (hE_comm t ht).2.1).sub_left (hE_comm t ht).2.2).sub_left (Commute.one_left _)
  have hA₀E : Commute A₀ (E t) := (((hE_comm t ht).1.mul_left
    (hE_comm t ht).2.1).sub_left (hE_comm t ht).2.2).add_left (hE_comm t ht).1
  have hRPinvE : Commute (R - P + (m : ℂ) • (1 : Matrix n n ℂ))⁻¹ (E t) := by
    simpa only [matrixPochhammer_one] using (inv_matrixPochhammer_comm
      ((hRPE.add_left ((Commute.one_left _).smul_left (m : ℂ))).symm) 1
      (by simpa using hRP_m_u)).symm
  have hcomm_diff := (((hA₁E.smul_left (m : ℂ)).add_left hA₀E).mul_left hRPinvE).smul_left
    ((m + 1 : ℂ)⁻¹)
  have hdiff_id : (a (m + 1) - a m) * E t = (a m * E t) * (((m + 1 : ℂ)⁻¹) •
      (((m : ℂ) • A₁ + A₀) * ((S_RP + ((m : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹ * E t))) := by
    rw [show a (m + 1) - a m = a m * (((m + 1 : ℂ)⁻¹) • (((m : ℂ) • A₁ + A₀) *
        (R - P + (m : ℂ) • (1 : Matrix n n ℂ))⁻¹)) by
      rw [ha_succ]; nth_rw 2 [ha_m_eq]; rw [← Matrix.mul_sub, ← smul_sub, ← Matrix.sub_mul,
        hpoly_diff],
      mul_idem_split (hE_idem t ht) hcomm_diff, Complex.ofReal_natCast]
    congr 1; rw [smul_mul_assoc, Matrix.mul_assoc ((m : ℂ) • A₁ + A₀),
      inv_add_nat_smul_spectralBlockShift_mul (hE_idem t ht) hRPE hRP hnu hD
        (nil_lin (hE_nil t ht) (t.2.2 - t.1) (-1) 0 1 0 (by module) (by ring)) m]
  have hm_poly : ‖((m + 1 : ℂ)⁻¹) • ((m : ℂ) • A₁ + A₀)‖ ≤ ‖A₁‖ + ‖A₀‖ := by
    rw [norm_smul, norm_inv, show (m + 1 : ℂ) = ((m + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.norm_natCast, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (m + 1 : ℕ))]
    have h1 := (norm_add_le ((m : ℂ) • A₁) A₀).trans_eq (by rw [norm_smul, Complex.norm_natCast])
    have hm1 : (m : ℝ) ≤ (m + 1 : ℕ) := by push_cast; linarith
    have h1' : (1 : ℝ) ≤ (m + 1 : ℕ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith [norm_nonneg A₁, norm_nonneg A₀]
  have hinv_le : ‖(S_RP + ((m : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹ * E t‖ ≤
      (C_inv / (m + 1 : ℝ)) * ‖E t‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (hB_inv (m : ℝ) (Nat.cast_nonneg m)) (norm_nonneg _))
  rw [hdiff_id, ← smul_mul_assoc]
  refine ((norm_mul_le _ _).trans (mul_le_mul h_am ((norm_mul_le _ _).trans
    (mul_le_mul hm_poly hinv_le (norm_nonneg _) (by positivity))) (norm_nonneg _)
      ((norm_nonneg _).trans h_am))).trans ?_
  rw [show (C * (m + 1 : ℝ) ^ (-(t.2.2 - t.2.1 - 2 * t.1).re - 1 + 2 * ε)) *
        ((‖A₁‖ + ‖A₀‖) * ((C_inv / (m + 1 : ℝ)) * ‖E t‖)) = (C * (‖A₁‖ + ‖A₀‖) * C_inv * ‖E t‖) *
        ((m + 1 : ℝ) ^ (-(t.2.2 - t.2.1 - 2 * t.1).re - 1 + 2 * ε) / (m + 1 : ℝ)) by ring]
  nth_rw 2 [← Real.rpow_one (m + 1 : ℝ)]
  rw [← Real.rpow_sub (by positivity : (0 : ℝ) < m + 1),
    show -(t.2.2 - t.2.1 - 2 * t.1).re - 1 + 2 * ε - 1 =
      -(t.2.2 - t.2.1 - 2 * t.1).re - 2 + 2 * ε by ring]
  gcongr; dsimp only [C']; linarith

end SpectralBlockConvergence

section TheoremTwo

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma ascPochhammer_eval_nat (k m : ℕ) :
    (ascPochhammer ℂ m).eval ((k + 1 : ℕ) : ℂ) = ((m + k).factorial : ℂ) / (k.factorial : ℂ) := by
  have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  induction m with
  | zero => simp [hk]
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ih, show m + 1 + k = (m + k) + 1 by omega,
      Nat.factorial_succ, Nat.cast_mul]
    push_cast; field_simp [hk]; ring

private lemma smul_one_inv {a : ℂ} (ha : a ≠ 0) :
    (a • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ = a⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
  Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ ha, one_smul, Matrix.one_mul])

/-- Concrete `Fin 1` counterexample (`P = !![3]`, `Q = !![1]`, `R = !![5]`) satisfying all
hypotheses of Theorem 2 (`main.tex:178-195`) as well as `IsPositiveStable Q`, yet refuting both
the literal `tsum` identity and ordered partial-sum convergence of `${}_2F_1(P, Q; R - P; -1)`. -/
theorem thm2_counterexample :
    let P : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(3 : ℂ)]]
    let Q : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)]]
    let R : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(5 : ℂ)]]
    Commute P Q ∧ Commute P R ∧ Commute Q R ∧
    IsPositiveStable Q ∧ IsPositiveStable R ∧ IsPositiveStable (R - P) ∧
    IsPositiveStable (R - Q) ∧ IsPositiveStable (R - Q - P) ∧
    hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
      ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1 ≠
      (matrixGamma R * matrixGamma (R - Q - P) * (matrixGamma (R - P))⁻¹ *
        (matrixGamma (R - Q))⁻¹) *
        hypergeomMatrix2F1 P Q (R - P) (-1) ∧
    ¬ ∃ S : Matrix (Fin 1) (Fin 1) ℂ,
      Filter.Tendsto
        (fun N : ℕ ↦ ∑ m ∈ Finset.range N, genHypergeomTerm [P, Q] [R - P] (-1) m)
        Filter.atTop (𝓝 S) := by
  let P : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(3 : ℂ)]]
  let Q : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)]]
  let R : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(5 : ℂ)]]
  have hdiag : ∀ c : ℂ, Matrix.of ![![c]] = c • (1 : Matrix (Fin 1) (Fin 1) ℂ) := fun c ↦ by
    ext i j; fin_cases i; fin_cases j; simp
  have hP_s : P = (3 : ℂ) • 1 := hdiag 3; have hQ_s : Q = (1 : ℂ) • 1 := hdiag 1
  have hR_s : R = (5 : ℂ) • 1 := hdiag 5
  have hRP_s : R - P = (2 : ℂ) • 1 := by rw [hR_s, hP_s, ← sub_smul]; norm_num
  have hRQ_s : R - Q = (4 : ℂ) • 1 := by rw [hR_s, hQ_s, ← sub_smul]; norm_num
  have hRQP_s : R - Q - P = (1 : ℂ) • 1 := by rw [hRQ_s, hP_s, ← sub_smul]; norm_num
  have hc1 : ∀ a b : ℂ, Commute (a • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (b • 1) :=
    fun _ _ ↦ ((Commute.one_left _).smul_left _).smul_right _
  have hpos (M : Matrix (Fin 1) (Fin 1) ℂ) (r : ℝ) (hr : 0 < r) (hM : M = (r : ℂ) • 1) :
      IsPositiveStable M := hM ▸ isPositiveStable_ofReal_smul_one hr
  have hPQ := hP_s ▸ hQ_s ▸ hc1 3 1; have hPR := hP_s ▸ hR_s ▸ hc1 3 5
  have hQR := hQ_s ▸ hR_s ▸ hc1 1 5
  have hQ := hpos Q 1 one_pos (by rw [hQ_s]; norm_cast)
  have hR := hpos R 5 (by norm_num) (by rw [hR_s]; norm_cast)
  have hRP := hpos (R - P) 2 (by norm_num) (by rw [hRP_s]; norm_cast)
  have hRQ := hpos (R - Q) 4 (by norm_num) (by rw [hRQ_s]; norm_cast)
  have hRQP := hpos (R - Q - P) 1 one_pos (by rw [hRQP_s]; norm_cast)
  have hpoch : ∀ k m : ℕ,
      matrixPochhammer (((k + 1 : ℕ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) m =
        (((m + k).factorial : ℂ) / (k.factorial : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
    fun k m ↦ by rw [matrixPochhammer_smul_one, ascPochhammer_eval_nat]
  have h21_term : ∀ m : ℕ, genHypergeomTerm [P, Q] [R - P] (-1) m =
      ((-1 : ℂ) ^ m * ((m : ℂ) + 2) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := fun m ↦ by
    rw [genHypergeomTerm_two_one_eq, hRP_s, hP_s, hQ_s,
      show (3 : ℂ) = ((2 + 1 : ℕ) : ℂ) by norm_num,
      show (1 : ℂ) = ((0 + 1 : ℕ) : ℂ) by norm_num,
      show (2 : ℂ) = ((1 + 1 : ℕ) : ℂ) by norm_num, hpoch, hpoch, hpoch,
      smul_one_inv (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (by norm_num)),
      smul_mul_smul_comm, smul_mul_smul_comm, Matrix.mul_one, Matrix.mul_one, smul_smul]
    congr 1; have hf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]; push_cast; field_simp [hf]; ring_nf
  have h21_norm : ∀ m : ℕ, 1 ≤ ‖genHypergeomTerm [P, Q] [R - P] (-1) m 0 0‖ := fun m ↦ by
    rw [h21_term m, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, norm_div,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_ofNat]
    have hre : (2 : ℝ) ≤ ((m : ℂ) + 2).re := by simp [Nat.cast_nonneg m]
    linarith [hre.trans (Complex.re_le_norm _)]
  have hnot_tend : ¬ ∃ S : Matrix (Fin 1) (Fin 1) ℂ, Filter.Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N, genHypergeomTerm [P, Q] [R - P] (-1) m)
      Filter.atTop (𝓝 S) := by
    rintro ⟨S, hS⟩
    have hS00 := (Continuous.matrix_elem continuous_id 0 0).continuousAt.tendsto.comp hS
    have hdiff : Filter.Tendsto
        (fun N : ℕ ↦ genHypergeomTerm [P, Q] [R - P] (-1) N 0 0) Filter.atTop (𝓝 0) := by
      simpa [Matrix.sum_apply, Finset.sum_range_succ, sub_self] using
        (hS00.comp (Filter.tendsto_add_atTop_nat 1)).sub hS00
    obtain ⟨N, _⟩ := (hdiff.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1))).exists
    linarith [h21_norm N]
  have h21_zero : hypergeomMatrix2F1 P Q (R - P) (-1) = 0 := by
    rw [hypergeomMatrix2F1_def, genHypergeomMatrix_def]
    exact tsum_eq_zero_of_not_summable fun hs ↦ hnot_tend ⟨_, hs.hasSum.tendsto_sum_nat⟩
  let ps3 := [P, (2⁻¹ : ℂ) • Q, (2⁻¹ : ℂ) • (Q + 1)]
  let qs3 := [(2⁻¹ : ℂ) • R, (2⁻¹ : ℂ) • (R + 1)]
  have h32_sum := summable_three_two_half_one hPQ hPR hQR hQ hR hRQ hRQP
  have h32_nonneg : ∀ m : ℕ, 0 ≤ (genHypergeomTerm ps3 qs3 1 m 0 0).re := fun m ↦ by
    rw [genHypergeomTerm_three_two_half_eq hR 1 m, one_pow, mul_one, hP_s, hQ_s, hR_s,
      show (3 : ℂ) = ((2 + 1 : ℕ) : ℂ) by norm_num,
      show (1 : ℂ) = ((0 + 1 : ℕ) : ℂ) by norm_num,
      show (5 : ℂ) = ((4 + 1 : ℕ) : ℂ) by norm_num, hpoch, hpoch, hpoch,
      smul_one_inv (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (by norm_num)),
      smul_mul_smul_comm, smul_mul_smul_comm, Matrix.mul_one, Matrix.mul_one, smul_smul,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_div,
      ← Complex.ofReal_mul, Complex.ofReal_re]; positivity
  let L : Matrix (Fin 1) (Fin 1) ℂ →L[ℝ] ℝ :=
    { toFun := fun A ↦ (A 0 0).re, map_add' := fun _ _ ↦ Complex.add_re _ _,
      map_smul' := fun _ _ ↦ by simp,
      cont := Complex.continuous_re.comp (Continuous.matrix_elem continuous_id 0 0) }
  have h32_ge_one : 1 ≤ L (hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
      ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1) := by
    rw [hypergeomMatrix3F2_def, genHypergeomMatrix_def,
      ← (h32_sum.hasSum.map L L.continuous).tsum_eq, ← show L (genHypergeomTerm ps3 qs3 1 0) = 1
        by change ((genHypergeomTerm ps3 qs3 1 0) 0 0).re = 1; simp [genHypergeomTerm_zero]]
    exact (L.summable h32_sum).le_tsum 0 fun m _ ↦ h32_nonneg m
  refine ⟨hPQ, hPR, hQR, hQ, hR, hRP, hRQ, hRQP, fun heq ↦ ?_, hnot_tend⟩
  have h0 := congrArg L heq
  rw [h21_zero, Matrix.mul_zero, map_zero] at h0
  dsimp only [P, Q, R] at h32_ge_one; linarith

private lemma two_one_neg_one_rpow_decay {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hRP : IsPositiveStable (R - P))
    (hRQP : IsPositiveStable (R - Q - P)) {c : ℝ}
    (hcond : IsPositiveStable (R - Q - (2 : ℂ) • P + (c : ℂ) • (1 : Matrix n n ℂ))) :
    ∃ (T : Finset (ℂ × ℂ × ℂ)) (E : ℂ × ℂ × ℂ → Matrix n n ℂ),
      (∑ t ∈ T, E t = 1) ∧ ∀ t ∈ T, ∃ C > 0, ∃ C' > 0, ∃ δ > 0, ∀ m : ℕ,
        let a := fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) •
          (matrixPochhammer P k * (matrixPochhammer Q k * (matrixPochhammer (R - P) k)⁻¹))
        ‖a m * E t‖ ≤ C * (m + 1 : ℝ) ^ (c - 1 - δ) ∧
        ‖(a (m + 1) - a m) * E t‖ ≤ C' * (m + 1 : ℝ) ^ (c - 2 - δ) := by
  obtain ⟨T, E, hE_sum, hE_spec, hEst⟩ := two_one_neg_one_block_est hPQ hPR hQR hQ hRP hRQP
  refine ⟨T, E, hE_sum, fun t ht ↦ ?_⟩
  by_cases hEt : E t = 0
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, fun _ ↦ ?_⟩
    simp only [hEt, Matrix.mul_zero, norm_zero, one_mul]
    exact ⟨Real.rpow_nonneg (by positivity) _, Real.rpow_nonneg (by positivity) _⟩
  obtain ⟨ε, hε_pos, hεμ, hεβ, h2εγ⟩ := min3_div4_bounds
    (spec_re_pos (hE_spec t ht hEt) hQ t.2.1 0 1 0 0 (by module) (by ring))
    (spec_re_pos (hE_spec t ht hEt) hRQP (t.2.2 - t.2.1 - t.1) (-1) (-1) 1 0 (by module) (by ring))
    (spec_re_pos (hE_spec t ht hEt) hcond (t.2.2 - t.2.1 - 2 * t.1 + (c : ℂ))
      (-2) (-1) 1 (c : ℂ) (by module) (by ring))
  let δ : ℝ := (t.2.2 - t.2.1 - 2 * t.1 + (c : ℂ)).re - 2 * ε
  obtain ⟨C, hC_pos, C', hC'_pos, hbound⟩ := hEst t ht hEt hε_pos hεμ (by linarith)
  refine ⟨C, hC_pos, C', hC'_pos, δ, sub_pos.mpr h2εγ, fun m ↦ ?_⟩
  simpa only [show -(t.2.2 - t.2.1 - 2 * t.1).re - 1 + 2 * ε = c - 1 - δ by
      dsimp only [δ]; simp only [Complex.add_re, Complex.ofReal_re]; ring,
    show -(t.2.2 - t.2.1 - 2 * t.1).re - 2 + 2 * ε = c - 2 - δ by
      dsimp only [δ]; simp only [Complex.add_re, Complex.ofReal_re]; ring] using hbound m

private lemma gamma_prefactor_prod {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hRP : IsPositiveStable (R - P))
    (hRQ : IsPositiveStable (R - Q)) (hRQP : IsPositiveStable (R - Q - P)) :
    (matrixGamma R * matrixGamma (R - Q - P) * (matrixGamma (R - P))⁻¹ *
        (matrixGamma (R - Q))⁻¹) *
      (matrixGamma (R - P) * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q - P))⁻¹) =
      matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹ := by
  have hc1 := inv_matrixGamma_comm_matrixGamma
    (((Commute.refl R).sub_right hPR.symm).sub_left (hQR.sub_right hPQ.symm)) hRQ hRP
  have hc2 := (inv_matrixGamma_comm_inv
    ((Commute.refl (R - Q)).sub_right (hPR.symm.sub_left hPQ.symm)) hRQ hRQP).symm
  have hc3 := inv_matrixGamma_comm_inv
    ((hQR.symm.sub_left (Commute.refl Q)).sub_left hPQ) hRQP hQ
  have hc4 := inv_matrixGamma_comm_inv (hQR.symm.sub_left (Commute.refl Q)) hRQ hQ
  have u : ∀ {M : Matrix n n ℂ}, IsPositiveStable M → IsUnit (matrixGamma M).det := fun hM ↦
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_matrixGamma (isUnit_add_nat_smul_one_of_isPositiveStable hM))
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (matrixGamma (R - Q))⁻¹, hc1.eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (matrixGamma (R - P))⁻¹, Matrix.nonsing_inv_mul _ (u hRP), Matrix.one_mul,
    ← Matrix.mul_assoc (matrixGamma (R - Q))⁻¹, (hc2.mul_right hc3).symm.eq,
    ← Matrix.mul_assoc (matrixGamma (R - Q - P)), Matrix.mul_nonsing_inv _ (u hRQP),
    Matrix.one_mul, hc4.eq]

private lemma tendsto_integral_three_two_nhdsLT_one {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hRQ : IsPositiveStable (R - Q))
    (hRQP : IsPositiveStable (R - Q - P)) :
    Filter.Tendsto (fun r : ℝ ↦ ∫ u in Set.Ioo (0 : ℝ) 1,
        matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) *
          matrixPow (1 - (r : ℂ) * (u : ℂ) ^ 2) (-P))
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ u in Set.Ioo (0 : ℝ) 1,
        matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - P - 1) *
          matrixPow (1 + (u : ℂ)) (-P))) := by
  obtain ⟨bound, hbound_int, hbound_le⟩ := dominated_integrand_three_two hPQ hPR hQR hQ hRQ hRQP
  have hcongr_ru : ∀ r u : ℝ,
      matrixPow (1 - (r : ℂ) * (u : ℂ) ^ 2) (-P) = matrixPow ((1 - r * u ^ 2 : ℝ) : ℂ) (-P) :=
    fun r u ↦ by congr 1; push_cast; rfl
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r (hr : r ∈ Set.Ioo 0 1)
    refine ContinuousOn.aestronglyMeasurable
      ((continuousOn_matrixPow_Ioo_beta Q (R - Q)).mul (ContinuousOn.congr
        ((continuousOn_matrixPow_Ioi (-P)).comp
          (continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousOn
          fun u hu ↦ Set.mem_Ioi.mpr (by
            change 0 < 1 - r * u ^ 2; nlinarith [hr.1, hr.2, hu.1, hu.2]))
        fun u _ ↦ hcongr_ru r u)) measurableSet_Ioo
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    exact (ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun u hu ↦ hbound_le r hr u hu)
  · rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards with u hu
    have hcont_at : ContinuousAt (fun r : ℝ ↦ matrixPow ((1 - r * u ^ 2 : ℝ) : ℂ) (-P)) 1 :=
      ContinuousAt.comp (g := fun x : ℝ ↦ matrixPow (x : ℂ) (-P))
        (f := fun r : ℝ ↦ 1 - r * u ^ 2) (x := (1 : ℝ))
        ((continuousOn_matrixPow_Ioi (-P)).continuousAt
          (Ioi_mem_nhds (by nlinarith [hu.1, hu.2] : (0 : ℝ) < 1 - 1 * u ^ 2)))
        (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))
    have htend := (Filter.Tendsto.const_mul
      (matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1))
      (hcont_at.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ))))).congr fun r ↦
        congrArg (matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) * ·)
          (hcongr_ru r u).symm
    rwa [show matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) *
          matrixPow ((1 - 1 * u ^ 2 : ℝ) : ℂ) (-P) =
        matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - P - 1) *
          matrixPow (1 + (u : ℂ)) (-P) by
      rw [show 1 - (1 : ℝ) * u ^ 2 = (1 - u) * (1 + u) by ring,
        matrixPow_ofReal_mul (sub_pos.mpr hu.2) (by linarith [hu.1]), ← Matrix.mul_assoc,
        Matrix.mul_assoc (matrixPow (u : ℂ) (Q - 1)), ← matrixPow_add_of_commute ((1 - u : ℝ) : ℂ)
          ((hPR.symm.sub_left hPQ.symm).sub_left (Commute.one_left P)).neg_right]
      congr 1; · congr 2; abel
      · push_cast; rfl] at htend

private lemma tendsto_integral_two_one_nhdsLT_one (P Q R : Matrix n n ℂ)
    (hQ : IsPositiveStable Q) (hRQP : IsPositiveStable (R - Q - P)) :
    Filter.Tendsto (fun r : ℝ ↦ ∫ u in Set.Ioo (0 : ℝ) 1,
        matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - P - 1) *
          matrixPow (1 + (r : ℂ) * (u : ℂ)) (-P))
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ u in Set.Ioo (0 : ℝ) 1,
        matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - P - 1) *
          matrixPow (1 + (u : ℂ)) (-P))) := by
  obtain ⟨M_P, hM_P⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    ((continuousOn_matrixPow_Ioi (-P)).mono fun x hx ↦
      Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp hx).1]))
  let M : ℝ := max M_P 0
  have hcongr_ru : ∀ r u : ℝ,
      matrixPow (1 + (r : ℂ) * (u : ℂ)) (-P) = matrixPow ((1 + r * u : ℝ) : ℂ) (-P) :=
    fun r u ↦ by congr 1; push_cast; rfl
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ M * ‖matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - P - 1)‖)
    ?_ ?_ ((integrableOn_matrixBeta hQ hRQP).norm.const_mul M) ?_
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r (hr : r ∈ Set.Ioo 0 1)
    refine ContinuousOn.aestronglyMeasurable
      ((continuousOn_matrixPow_Ioo_beta Q (R - Q - P)).mul (ContinuousOn.congr
        ((continuousOn_matrixPow_Ioi (-P)).comp
          (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
          fun u hu ↦ Set.mem_Ioi.mpr (by change 0 < 1 + r * u; nlinarith [hr.1, hu.1]))
        fun u _ ↦ hcongr_ru r u)) measurableSet_Ioo
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r ⟨hr0, hr1⟩
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u ⟨hu0, hu1⟩ ↦ ?_)
    have hnorm : ‖matrixPow (1 + (r : ℂ) * (u : ℂ)) (-P)‖ ≤ M := by
      rw [hcongr_ru]; exact (hM_P (1 + r * u) ⟨by nlinarith, by nlinarith⟩).trans (le_max_left _ _)
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans_eq
      (mul_comm _ M))
  · rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards with u hu
    have hcont_at : ContinuousAt (fun r : ℝ ↦ matrixPow ((1 + r * u : ℝ) : ℂ) (-P)) 1 :=
      ContinuousAt.comp (g := fun x : ℝ ↦ matrixPow (x : ℂ) (-P))
        (f := fun r : ℝ ↦ 1 + r * u) (x := (1 : ℝ))
        ((continuousOn_matrixPow_Ioi (-P)).continuousAt
          (Ioi_mem_nhds (by linarith [hu.1] : (0 : ℝ) < 1 + 1 * u)))
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
    simpa [one_mul] using (Filter.Tendsto.const_mul
      (matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - P - 1))
      (hcont_at.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ))))).congr fun r ↦
        congrArg (matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - P - 1) * ·)
          (hcongr_ru r u).symm

private lemma thm2_lhs_abel_limit {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hR : IsPositiveStable R)
    (hRQ : IsPositiveStable (R - Q)) (hRQP : IsPositiveStable (R - Q - P)) :
    hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
        ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1 =
      (matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹) *
        ∫ u in Set.Ioo (0 : ℝ) 1,
          matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - P - 1) *
            matrixPow (1 + (u : ℂ)) (-P) := by
  have h32_abel : Filter.Tendsto (fun r : ℝ ↦ hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q)
      ((2⁻¹ : ℂ) • (Q + 1)) ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (r : ℂ)) (𝓝[<] (1 : ℝ))
      (𝓝 (hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
        ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1)) := by
    simp only [hypergeomMatrix3F2_def, genHypergeomMatrix_def]
    exact (tendsto_tsum_pow_nhdsLT_one
      (summable_three_two_half_one hPQ hPR hQR hQ hR hRQ hRQP).hasSum.tendsto_sum_nat).congr
      fun r ↦ (tsum_congr fun m ↦ genHypergeomTerm_smul_pow _ _ (r : ℂ) m).symm
  exact tendsto_nhds_unique (h32_abel.congr' (by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    exact thm1 hPQ hPR hQR hQ hR hRQ
      (by rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2)))
    ((tendsto_integral_three_two_nhdsLT_one hPQ hPR hQR hQ hRQ hRQP).const_mul _)

private lemma summable_alternating_of_block_decay
    {T : Finset (ℂ × ℂ × ℂ)} {E : ℂ × ℂ × ℂ → Matrix n n ℂ}
    (hE_sum : ∑ t ∈ T, E t = 1) (a : ℕ → Matrix n n ℂ)
    (hDecay : ∀ t ∈ T, ∃ C : ℝ, 0 < C ∧ ∃ C' : ℝ, 0 < C' ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ,
      ‖a m * E t‖ ≤ C * (m + 1 : ℝ) ^ (-δ) ∧
      ‖(a (m + 1) - a m) * E t‖ ≤ C' * (m + 1 : ℝ) ^ (-1 - δ)) :
    ∃ S : Matrix n n ℂ, Filter.Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N, ((-1 : ℂ) ^ m) • a m) Filter.atTop (𝓝 S) := by
  have hblock_conv : ∀ t ∈ T, Filter.Tendsto (fun m : ℕ ↦ a m * E t) Filter.atTop (𝓝 0) ∧
      Summable fun m : ℕ ↦ ‖(a (m + 1) - a m) * E t‖ := fun t ht ↦ by
    obtain ⟨C, _, C', _, δ, hδ_pos, hbound⟩ := hDecay t ht
    refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ (hbound m).1) ?_), ((summable_nat_add_one_rpow (by linarith : -1 - δ < -1)).mul_left
        C').of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ (hbound m).2⟩
    simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one, mul_zero] using
      ((tendsto_rpow_neg_atTop hδ_pos).comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))).const_mul C
  have hsum_tend : ∀ S : Finset (ℂ × ℂ × ℂ), (∀ t ∈ S, Filter.Tendsto (fun m : ℕ ↦ a m * E t)
      Filter.atTop (𝓝 0)) → Filter.Tendsto (fun m ↦ ∑ t ∈ S, a m * E t) Filter.atTop (𝓝 0) :=
    fun S ↦ Finset.induction_on S (fun _ ↦ by simp) fun t S ht ih hS ↦ by
      simp_rw [Finset.sum_insert ht]
      simpa only [add_zero] using (hS t (Finset.mem_insert_self t S)).add
        (ih fun u hu ↦ hS u (Finset.mem_insert_of_mem hu))
  have ha_tend : Filter.Tendsto a Filter.atTop (𝓝 0) :=
    (hsum_tend T fun t ht ↦ (hblock_conv t ht).1).congr fun m ↦ by
      rw [← Finset.mul_sum, hE_sum, Matrix.mul_one]
  exact @tendsto_sum_range_alternating_of_diff (Matrix n n ℂ) _ _
    (FiniteDimensional.completeSpace ℂ (Matrix n n ℂ)) a ha_tend
    ((summable_sum fun t ht ↦ (hblock_conv t ht).2).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun m ↦ (congrArg norm (by rw [← Finset.mul_sum, hE_sum, Matrix.mul_one])).trans_le
        (norm_sum_le T fun t ↦ (a (m + 1) - a m) * E t))

private lemma thm2_alternating_partial_sums {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hRP : IsPositiveStable (R - P))
    (hRQP : IsPositiveStable (R - Q - P)) (hcond : IsPositiveStable (R - Q - (2 : ℂ) • P + 1)) :
    ∃ S : Matrix n n ℂ, Filter.Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N, genHypergeomTerm [P, Q] [R - P] (-1) m)
      Filter.atTop (𝓝 S) := by
  obtain ⟨T, E, hE_sum, hDecay⟩ := two_one_neg_one_rpow_decay hPQ hPR hQR hQ hRP hRQP
    (c := 1) (by simpa using hcond)
  obtain ⟨S, hS⟩ := summable_alternating_of_block_decay hE_sum _ fun t ht ↦ by
    obtain ⟨C, hC, C', hC', δ, hδ, hb⟩ := hDecay t ht
    refine ⟨C, hC, C', hC', δ, hδ, fun m ↦ ?_⟩
    simpa only [sub_self, zero_sub, show (1 : ℝ) - 2 - δ = -1 - δ by ring] using hb m
  refine ⟨S, hS.congr fun N ↦ Finset.sum_congr rfl fun m _ ↦ ?_⟩
  rw [genHypergeomTerm_two_one_eq, smul_smul, mul_comm ((-1 : ℂ) ^ m)]

private lemma thm2_rhs_integral_eq {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hRP : IsPositiveStable (R - P))
    (hRQ : IsPositiveStable (R - Q)) (hRQP : IsPositiveStable (R - Q - P))
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (matrixGamma R * matrixGamma (R - Q - P) * (matrixGamma (R - P))⁻¹ *
        (matrixGamma (R - Q))⁻¹) * hypergeomMatrix2F1 P Q (R - P) (-(r : ℂ)) =
      (matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹) *
        ∫ u in Set.Ioo (0 : ℝ) 1,
          matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - P - 1) *
            matrixPow (1 + (r : ℂ) * (u : ℂ)) (-P) := by
  let C_g21 := matrixGamma (R - P) * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q - P))⁻¹
  have hRQP_eq : (R - P) - Q = R - Q - P := by abel
  have hcomm_C : Commute P C_g21 := by
    simpa only [C_g21, hRQP_eq] using
      commute_gammaPrefactor_three hPQ (hPR.sub_right (Commute.refl P)) hQ hRP (hRQP_eq ▸ hRQP)
  have hswap := hasSum_pochhammer_mul_matrixBeta hPQ
    ((hPR.sub_right hPQ).sub_right (Commute.refl P)) hQ hRQP 1
    (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2)
  let LC21 : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := ContinuousLinearMap.mul ℝ (Matrix n n ℂ) C_g21
  have hhas : HasSum (genHypergeomTerm [P, Q] [R - P] (-(r : ℂ)))
      (C_g21 * ∫ u in Set.Ioo (0 : ℝ) 1, matrixPow (u : ℂ) (Q - 1) *
        matrixPow ((1 - u : ℝ) : ℂ) (R - Q - P - 1) * matrixPow (1 + (r : ℂ) * (u : ℂ)) (-P)) := by
    simpa only [LC21, ContinuousLinearMap.mul_apply', pow_one, neg_mul, sub_neg_eq_add] using
      (hswap.map LC21 LC21.continuous).congr_fun fun m ↦ Eq.symm (by
        dsimp only [LC21, Function.comp_apply, ContinuousLinearMap.mul_apply']
        have hdiv := matrixPochhammer_div_eq_beta (hQR.sub_right hPQ.symm) hQ (hRQP_eq ▸ hRQP) m
        rw [hRQP_eq] at hdiv; rw [one_mul, mul_smul_comm, ← Matrix.mul_assoc,
          (matrixPochhammer_comm hcomm_C.symm m).eq, Matrix.mul_assoc, ← hdiv,
          ← genHypergeomTerm_two_one_eq])
  rw [hypergeomMatrix2F1_def, genHypergeomMatrix_def, hhas.tsum_eq, ← Matrix.mul_assoc,
    gamma_prefactor_prod hPQ hPR hQR hQ hRP hRQ hRQP]

/-- Sharp conditionally convergent Gauss–Clausen reduction at `z = 1` (`main.tex:178-195`,
repaired): adds `IsPositiveStable Q` and `IsPositiveStable (R - Q - (2 : ℂ) • P + 1)` so that
ordered partial sums of `${}_2F_1(P, Q; R - P; -1)` converge to `${}_3F_2(\dots; 1)`. -/
theorem thm2_repaired_tendsto {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hR : IsPositiveStable R) (hRP : IsPositiveStable (R - P))
    (hRQ : IsPositiveStable (R - Q)) (hRQP : IsPositiveStable (R - Q - P))
    (hcond : IsPositiveStable (R - Q - (2 : ℂ) • P + 1)) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (matrixGamma R * matrixGamma (R - Q - P) * (matrixGamma (R - P))⁻¹ *
          (matrixGamma (R - Q))⁻¹) *
          ∑ m ∈ Finset.range N, genHypergeomTerm [P, Q] [R - P] (-1) m)
      Filter.atTop
      (𝓝 (hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
        ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1)) := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _
  obtain ⟨S, hS_term⟩ := thm2_alternating_partial_sums hPQ hPR hQR hQ hRP hRQP hcond
  have h21_abel : Filter.Tendsto (fun r : ℝ ↦ hypergeomMatrix2F1 P Q (R - P) (-(r : ℂ)))
      (𝓝[<] (1 : ℝ)) (𝓝 S) := by
    refine (tendsto_tsum_pow_nhdsLT_one hS_term).congr fun r ↦ ?_
    simp only [hypergeomMatrix2F1_def, genHypergeomMatrix_def]
    exact tsum_congr fun m ↦ by
      rw [genHypergeomTerm_smul_pow _ _ (-1) m, genHypergeomTerm_smul_pow _ _ (-(r : ℂ)) m,
        smul_smul, show -(r : ℂ) = (r : ℂ) * (-1 : ℂ) by ring, mul_pow]
  have hlim := tendsto_nhds_unique ((h21_abel.const_mul _).congr' (by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    exact thm2_rhs_integral_eq hPQ hPR hQR hQ hRP hRQ hRQP hr))
    ((tendsto_integral_two_one_nhdsLT_one P Q R hQ hRQP).const_mul _)
  rw [← thm2_lhs_abel_limit hPQ hPR hQR hQ hR hRQ hRQP] at hlim
  rw [← hlim]; exact hS_term.const_mul _

/-- Unconditional Gauss–Clausen `tsum` reduction at `z = 1` (`main.tex:178-195`, repaired):
adds `IsPositiveStable Q` and `IsPositiveStable (R - Q - (2 : ℂ) • P)` so the right-hand
`${}_2F_1(P, Q; R - P; -1)` series is unconditionally summable. -/
theorem thm2_repaired {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hR : IsPositiveStable R) (hRP : IsPositiveStable (R - P))
    (hRQ : IsPositiveStable (R - Q)) (hRQP : IsPositiveStable (R - Q - P))
    (hcond : IsPositiveStable (R - Q - (2 : ℂ) • P)) :
    hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
      ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1 =
      (matrixGamma R * matrixGamma (R - Q - P) * (matrixGamma (R - P))⁻¹ *
        (matrixGamma (R - Q))⁻¹) *
        hypergeomMatrix2F1 P Q (R - P) (-1) := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact Subsingleton.elim _ _
  have htend := thm2_repaired_tendsto hPQ hPR hQR hQ hR hRP hRQ hRQP
    (by simpa using isPositiveStable_add_smul_one hcond (c := (1 : ℂ)) (by simp))
  obtain ⟨T, E, hE_sum, hDecay⟩ := two_one_neg_one_rpow_decay hPQ hPR hQR hQ hRP hRQP
    (c := 0) (by simpa using hcond)
  have h21_sum : Summable (genHypergeomTerm [P, Q] [R - P] (-1)) := by
    refine (summable_sum fun t ht ↦ ?_).congr fun m ↦ by
      rw [← Finset.mul_sum, hE_sum, Matrix.mul_one]
    obtain ⟨C, _, _, _, δ, _, hbound⟩ := hDecay t ht
    refine ((summable_nat_add_one_rpow (by linarith : 0 - 1 - δ < -1)).mul_left C).of_norm_bounded
      fun m ↦ ?_
    rw [genHypergeomTerm_two_one_eq, smul_mul_assoc, mul_comm _ ((-1 : ℂ) ^ m), mul_smul,
      norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← smul_mul_assoc]
    exact (hbound m).1
  rw [hypergeomMatrix2F1_def, genHypergeomMatrix_def]
  exact tendsto_nhds_unique htend (h21_sum.hasSum.tendsto_sum_nat.const_mul _)

end TheoremTwo

section PolyMatrix

variable {n : Type*}

private def IsPolyMatrix (M : ℂ → Matrix n n ℂ) : Prop :=
  ∀ i j : n, ∃ p : ℂ[X], ∀ t : ℂ, p.eval t = M t i j

private lemma isPolyMatrix_const (A : Matrix n n ℂ) : IsPolyMatrix (fun _ ↦ A) :=
  fun i j ↦ ⟨Polynomial.C (A i j), fun _ ↦ by simp⟩

private lemma isPolyMatrix_smul (c : ℂ) {A : ℂ → Matrix n n ℂ} (hA : IsPolyMatrix A) :
    IsPolyMatrix (fun t ↦ c • A t) := fun i j ↦
  let ⟨p, hp⟩ := hA i j; ⟨Polynomial.C c * p, fun t ↦ by simp [hp t]⟩

private lemma isPolyMatrix_mul [Fintype n] {A B : ℂ → Matrix n n ℂ}
    (hA : IsPolyMatrix A) (hB : IsPolyMatrix B) : IsPolyMatrix (fun t ↦ A t * B t) := fun i j ↦ by
  choose p hp using fun k ↦ hA i k; choose q hq using fun k ↦ hB k j
  refine ⟨∑ k : n, p k * q k, fun t ↦ ?_⟩
  simp only [Matrix.mul_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hp k t, hq k t]

private lemma isPolyMatrix_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → Matrix n n ℂ)
    (hF : ∀ m ∈ s, IsPolyMatrix (F m)) : IsPolyMatrix (fun t ↦ ∑ m ∈ s, F m t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyMatrix_const (0 : Matrix n n ℂ)
  | insert m s hm ih =>
    intro i j
    obtain ⟨p, hp⟩ := hF m (Finset.mem_insert_self m s) i j
    obtain ⟨q, hq⟩ := ih (fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)) i j
    exact ⟨p + q, fun t ↦ by simp [Finset.sum_insert hm, hp t, hq t]⟩

private lemma isPolyMatrix_matrixPochhammer_add [Fintype n] [DecidableEq n]
    (A C : Matrix n n ℂ) (m : ℕ) :
    IsPolyMatrix (fun t : ℂ ↦ matrixPochhammer (A + t • (1 : Matrix n n ℂ) + C) m) := by
  induction m with
  | zero => simpa using isPolyMatrix_const (1 : Matrix n n ℂ)
  | succ m ih =>
    simpa only [matrixPochhammer_succ] using isPolyMatrix_mul ih fun i j ↦ by
      by_cases hij : i = j
      · refine ⟨Polynomial.C (A i j + C i j + (m : ℂ)) + Polynomial.X, fun t ↦ ?_⟩
        simp [hij]; ring
      · exact ⟨Polynomial.C (A i j + C i j), fun t ↦ by simp [hij]⟩

private lemma eq_zero_of_isPolyMatrix_eventually_ge {M : ℂ → Matrix n n ℂ}
    (hM : IsPolyMatrix M) (T : ℝ) (hzero : ∀ t : ℝ, T ≤ t → M (t : ℂ) = 0) : M 0 = 0 := by
  ext i j; obtain ⟨p, hp⟩ := hM i j
  have hp_zero : p = 0 := by
    by_contra hp0
    let f : ℕ → ℂ := fun k ↦ ((T + (k : ℝ) : ℝ) : ℂ)
    have hinj : Function.Injective f := fun k₁ k₂ h ↦
      Nat.cast_injective (by linarith [Complex.ofReal_injective h] : (k₁ : ℝ) = k₂)
    have hle := (Finset.card_le_card (s := (Finset.range (p.natDegree + 1)).image f)
      (t := p.roots.toFinset) fun z hz ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def, hp]
        simpa [f] using congrFun (congrFun
          (hzero (T + k) (by linarith [Nat.cast_nonneg (α := ℝ) k])) i) j).trans
      (Multiset.toFinset_card_le p.roots)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hle
    have := Polynomial.card_roots' p; omega
  rw [← hp 0, hp_zero, Polynomial.eval_zero, Matrix.zero_apply]

end PolyMatrix

section CorollaryOne

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma matrixPochhammer_add_mul_inv (A : Matrix n n ℂ)
    (hAu : ∀ m : ℕ, IsUnit (matrixPochhammer A m)) (a b : ℕ) :
    matrixPochhammer A (a + b) * (matrixPochhammer A a)⁻¹ =
      matrixPochhammer (A + (a : ℂ) • (1 : Matrix n n ℂ)) b := by
  have hc := commute_matrixPochhammer
    ((Commute.refl A).add_right ((Commute.one_right _).smul_right (a : ℂ))) a b
  rw [matrixPochhammer_add, hc.eq, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hAu a)), Matrix.mul_one]

private lemma pochhammer_clear_right {A P Q : Matrix n n ℂ}
    (hAP : Commute A P) (hAQ : Commute A Q)
    (hAu : ∀ m : ℕ, IsUnit (matrixPochhammer A m)) {a b c d : ℕ} (hab : b + c = a) :
    matrixPochhammer A a * (matrixPochhammer P d * (matrixPochhammer Q b *
        (matrixPochhammer A b)⁻¹)) =
      matrixPochhammer P d * matrixPochhammer Q b * matrixPochhammer (A + (b : ℂ) • 1) c := by
  rw [← Matrix.mul_assoc, (commute_matrixPochhammer hAP a d).eq, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (matrixPochhammer A a), (commute_matrixPochhammer hAQ a b).eq]
  simp only [Matrix.mul_assoc]; rw [← hab, matrixPochhammer_add_mul_inv A hAu b c]

private lemma cor1_gamma_ratio {Q R : Matrix n n ℂ}
    (hQR : Commute Q R) (hR : IsPositiveStable R) (hRQ : IsPositiveStable (R - Q)) (k : ℕ) :
    matrixGamma R * matrixGamma (R - Q + (k : ℂ) • 1) *
        (matrixGamma (R + (k : ℂ) • 1))⁻¹ * (matrixGamma (R - Q))⁻¹ =
      matrixPochhammer (R - Q) k * (matrixPochhammer R k)⁻¹ := by
  have hRk := isPositiveStable_add_smul_one hR (by simp : (0 : ℝ) ≤ (k : ℂ).re)
  have hRQk := isPositiveStable_add_smul_one hRQ (by simp : (0 : ℝ) ≤ (k : ℂ).re)
  let u : ∀ {M : Matrix n n ℂ}, IsPositiveStable M → IsUnit (matrixGamma M).det := fun hM ↦
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_matrixGamma (isUnit_add_nat_smul_one_of_isPositiveStable hM))
  have hpoch_R_inv : (matrixPochhammer R k)⁻¹ =
      matrixGamma R * (matrixGamma (R + (k : ℂ) • 1))⁻¹ := by
    rw [matrixPochhammer_eq_inv_matrixGamma_mul
      (isUnit_add_nat_smul_one_of_isPositiveStable hR) k]
    refine Matrix.inv_eq_right_inv ?_
    have hc := (inv_matrixGamma_comm_matrixGamma
      ((Commute.refl R).add_left ((Commute.one_left _).smul_left _)) hRk hR).symm
    rw [Matrix.mul_assoc (matrixGamma R)⁻¹, hc.eq,
      ← Matrix.mul_assoc (matrixGamma (R + (k : ℂ) • 1)), Matrix.mul_nonsing_inv _ (u hRk),
      Matrix.one_mul, Matrix.nonsing_inv_mul _ (u hR)]
  have hc1 := inv_matrixGamma_comm_matrixGamma
    ((Commute.refl _).add_right ((Commute.one_right _).smul_right _)) hRQ hRQk
  have hc2 := inv_matrixGamma_comm_matrixGamma ((Commute.refl R).sub_left hQR) hRQ hR
  have hc3 := inv_matrixGamma_comm_inv
    (((Commute.refl R).sub_left hQR).add_right ((Commute.one_right _).smul_right _)) hRQ hRk
  have hc4 := matrixGamma_comm_matrixGamma
    (((Commute.refl R).sub_right hQR.symm).add_right ((Commute.one_right _).smul_right _))
    (isUnit_add_nat_smul_one_of_isPositiveStable hR)
    (isUnit_add_nat_smul_one_of_isPositiveStable hRQk)
  rw [matrixPochhammer_eq_inv_matrixGamma_mul (isUnit_add_nat_smul_one_of_isPositiveStable hRQ) k,
    hpoch_R_inv, ((hc2.mul_right hc1).mul_right hc3).symm.eq, hc4.eq]
  simp only [Matrix.mul_assoc]

private lemma genHypergeomMatrix_neg_nat_eq_sum (k : ℕ) (ps qs : List (Matrix n n ℂ)) (z : ℂ) :
    genHypergeomMatrix (-(k : ℂ) • (1 : Matrix n n ℂ) :: ps) qs z =
      ∑ m ∈ Finset.range (k + 1),
        genHypergeomTerm (-(k : ℂ) • (1 : Matrix n n ℂ) :: ps) qs z m := by
  rw [genHypergeomMatrix_def]
  exact tsum_eq_sum fun m hm ↦ by
    rw [genHypergeomTerm_def, List.map_cons, List.prod_cons,
      matrixPochhammer_neg_nat_eq_zero (by have := Finset.mem_range.not.mp hm; omega),
      Matrix.zero_mul, Matrix.zero_mul, smul_zero]

/-- Terminating polynomial Gauss–Clausen reduction at `z = 1` (`main.tex:197-202`):
for commuting `Q, R` with `R` and `R - Q` positive stable and `k : ℕ`,
`${}_3F_2(-kI, Q/2, (Q+I)/2; R/2, (R+I)/2; 1) = (R - Q)_k (R)_k⁻¹ {}_2F_1(-kI, Q; R + kI; -1)`. -/
theorem cor1 {Q R : Matrix n n ℂ}
    (hQR : Commute Q R) (hR : IsPositiveStable R) (hRQ : IsPositiveStable (R - Q)) (k : ℕ) :
    hypergeomMatrix3F2 (-(k : ℂ) • (1 : Matrix n n ℂ)) ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
      ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1 =
      (matrixPochhammer (R - Q) k * (matrixPochhammer R k)⁻¹) *
        hypergeomMatrix2F1 (-(k : ℂ) • (1 : Matrix n n ℂ)) Q
          (R + (k : ℂ) • (1 : Matrix n n ℂ)) (-1) := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact Subsingleton.elim _ _
  let D_den : ℂ → Matrix n n ℂ := fun t ↦
    matrixPochhammer (R + t • 1) (2 * k) * matrixPochhammer (R + t • 1 + (k : ℂ) • 1) k
  let PolyLHS : ℂ → Matrix n n ℂ := fun t ↦ matrixPochhammer (R + t • 1 + (k : ℂ) • 1) k *
    ∑ m ∈ Finset.range (k + 1), ((m.factorial : ℂ)⁻¹) • (matrixPochhammer (-(k : ℂ) • 1) m *
      matrixPochhammer (Q + t • 1) (2 * m) *
      matrixPochhammer (R + t • 1 + ((2 * m : ℕ) : ℂ) • 1) (2 * k - 2 * m))
  let PolyRHS : ℂ → Matrix n n ℂ := fun t ↦
    (matrixPochhammer (R - Q) k * matrixPochhammer (R + t • 1 + (k : ℂ) • 1) k) *
      ∑ m ∈ Finset.range (k + 1), ((-1 : ℂ) ^ m * (m.factorial : ℂ)⁻¹) •
        (matrixPochhammer (-(k : ℂ) • 1) m * matrixPochhammer (Q + t • 1) m *
          matrixPochhammer (R + t • 1 + ((k + m : ℕ) : ℂ) • 1) (k - m))
  have hLHS_clear : ∀ t : ℂ, IsPositiveStable (R + t • 1) →
      D_den t * hypergeomMatrix3F2 (-(k : ℂ) • 1) ((2⁻¹ : ℂ) • (Q + t • 1))
        ((2⁻¹ : ℂ) • (Q + t • 1 + 1)) ((2⁻¹ : ℂ) • (R + t • 1))
        ((2⁻¹ : ℂ) • (R + t • 1 + 1)) 1 = PolyLHS t := fun t hRt ↦ by
    let Q_t := Q + t • (1 : Matrix n n ℂ); let R_t := R + t • (1 : Matrix n n ℂ)
    have hcomm_D := commute_matrixPochhammer
      ((Commute.refl R_t).add_right ((Commute.one_right _).smul_right (k : ℂ))) (2 * k) k
    dsimp only [D_den, PolyLHS]
    rw [hypergeomMatrix3F2_def, genHypergeomMatrix_neg_nat_eq_sum, hcomm_D.eq, Matrix.mul_assoc,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [genHypergeomTerm_three_two_half_eq hRt 1 m, one_pow, mul_one, mul_smul_comm]; congr 1
    exact pochhammer_clear_right ((Commute.one_right R_t).smul_right _)
      ((hQR.symm.add_left ((Commute.one_left _).smul_left _)).add_right
        ((Commute.one_right _).smul_right _))
      (isUnit_matrixPochhammer_of_isPositiveStable hRt)
      (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega)
  have hRHS_clear : ∀ t : ℂ, IsPositiveStable (R + t • 1) →
      D_den t * ((matrixPochhammer (R - Q) k * (matrixPochhammer (R + t • 1) k)⁻¹) *
        hypergeomMatrix2F1 (-(k : ℂ) • 1) (Q + t • 1) (R + t • 1 + (k : ℂ) • 1) (-1)) =
        PolyRHS t := fun t hRt ↦ by
    let Q_t := Q + t • (1 : Matrix n n ℂ); let R_t := R + t • (1 : Matrix n n ℂ)
    have hcomm_Rt_RQ : Commute R_t (R - Q) :=
      ((Commute.refl R).sub_right hQR.symm).add_left ((Commute.one_left (R - Q)).smul_left t)
    have hcomm_Rtk_RQ := commute_matrixPochhammer
      (hcomm_Rt_RQ.add_left ((Commute.one_left (R - Q)).smul_left (k : ℂ))) k k
    have hcomm_Rtk_Rti := inv_matrixPochhammer_comm (matrixPochhammer_comm
      ((Commute.refl R_t).add_left ((Commute.one_left R_t).smul_left (k : ℂ))).symm k).symm k
      (isUnit_matrixPochhammer_of_isPositiveStable hRt k)
    have hdiv_kk := matrixPochhammer_add_mul_inv R_t
      (isUnit_matrixPochhammer_of_isPositiveStable hRt) k k
    rw [← two_mul k] at hdiv_kk
    have hpre : D_den t * (matrixPochhammer (R - Q) k * (matrixPochhammer R_t k)⁻¹) =
        (matrixPochhammer (R - Q) k * matrixPochhammer (R_t + (k : ℂ) • 1) k) *
          matrixPochhammer (R_t + (k : ℂ) • 1) k := by
      change (matrixPochhammer R_t (2 * k) * matrixPochhammer (R_t + (k : ℂ) • 1) k) *
          (matrixPochhammer (R - Q) k * (matrixPochhammer R_t k)⁻¹) = _
      rw [Matrix.mul_assoc (matrixPochhammer R_t (2 * k)),
        (hcomm_Rtk_RQ.mul_right hcomm_Rtk_Rti).eq]
      simp only [← Matrix.mul_assoc]
      rw [(commute_matrixPochhammer hcomm_Rt_RQ (2 * k) k).eq,
        Matrix.mul_assoc (matrixPochhammer (R - Q) k), hdiv_kk]
    rw [hypergeomMatrix2F1_def, genHypergeomMatrix_neg_nat_eq_sum, ← Matrix.mul_assoc, hpre,
      Matrix.mul_assoc]
    dsimp only [PolyRHS]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [genHypergeomTerm_two_one_eq, mul_smul_comm]; congr 1; · ring
    simpa only [Q_t, R_t, Nat.cast_add, add_smul, add_assoc] using pochhammer_clear_right (d := m)
      ((Commute.one_right (R_t + (k : ℂ) • 1)).smul_right (-(k : ℂ)))
      (((hQR.symm.add_left ((Commute.one_left Q).smul_left t)).add_right
        ((Commute.one_right (R + t • 1)).smul_right t)).add_left
        ((Commute.one_left Q_t).smul_left (k : ℂ)))
      (isUnit_matrixPochhammer_of_isPositiveStable (isPositiveStable_add_smul_one hRt (by simp)))
      (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega)
  let T : ℝ := max 0 (1 - spectralMinRe Q)
  have hlarge : ∀ t : ℝ, T ≤ t → PolyLHS (t : ℂ) - PolyRHS (t : ℂ) = 0 := fun t ht ↦ by
    have hQt : IsPositiveStable (Q + (t : ℂ) • 1) := by
      rw [isPositiveStable_iff_spectralMinRe_pos, spectralMinRe_add_ofReal_smul_one]
      linarith [(le_max_right 0 _).trans ht]
    have hRt := isPositiveStable_add_smul_one hR (c := (t : ℂ))
      (by simpa using (le_max_left 0 _).trans ht)
    have hQR_t : Commute (Q + (t : ℂ) • 1) (R + (t : ℂ) • 1) :=
      (hQR.add_right ((Commute.one_right _).smul_right _)).add_left
        ((Commute.one_left _).smul_left _)
    have heq_sub (A : Matrix n n ℂ) : A - (-(k : ℂ) • 1) = A + (k : ℂ) • 1 := by simp
    have heq_RQ : (R + (t : ℂ) • 1) - (Q + (t : ℂ) • 1) = R - Q := by abel
    have hthm2 := thm2_repaired ((Commute.one_left _).smul_left _)
      ((Commute.one_left _).smul_left _) hQR_t hQt hRt
      (by rw [heq_sub]; exact isPositiveStable_add_smul_one hRt (by simp))
      (by rwa [heq_RQ]) (by rw [heq_RQ, heq_sub]; exact isPositiveStable_add_smul_one hRQ (by simp))
      (by rw [heq_RQ, neg_smul, smul_neg, sub_neg_eq_add, smul_smul]
          exact isPositiveStable_add_smul_one hRQ (by simp))
    have hgr := cor1_gamma_ratio hQR_t hRt (by rwa [heq_RQ]) k
    rw [heq_RQ] at hgr; rw [heq_RQ, heq_sub, heq_sub, hgr] at hthm2
    have hmul := congrArg (D_den (t : ℂ) * ·) hthm2
    rw [hLHS_clear (t : ℂ) hRt, hRHS_clear (t : ℂ) hRt] at hmul; exact sub_eq_zero.mpr hmul
  have hpoly_LHS : IsPolyMatrix PolyLHS :=
    isPolyMatrix_mul (isPolyMatrix_matrixPochhammer_add R ((k : ℂ) • 1) k)
      (isPolyMatrix_sum (Finset.range (k + 1)) _ fun m _ ↦ isPolyMatrix_smul _ (isPolyMatrix_mul
        (isPolyMatrix_mul (isPolyMatrix_const _)
          (by simpa only [add_zero] using isPolyMatrix_matrixPochhammer_add Q 0 (2 * m)))
        (isPolyMatrix_matrixPochhammer_add R (((2 * m : ℕ) : ℂ) • 1) (2 * k - 2 * m))))
  have hpoly_RHS : IsPolyMatrix PolyRHS :=
    isPolyMatrix_mul (isPolyMatrix_mul (isPolyMatrix_const _)
        (isPolyMatrix_matrixPochhammer_add R ((k : ℂ) • 1) k))
      (isPolyMatrix_sum (Finset.range (k + 1)) _ fun m _ ↦ isPolyMatrix_smul _ (isPolyMatrix_mul
        (isPolyMatrix_mul (isPolyMatrix_const _)
          (by simpa only [add_zero] using isPolyMatrix_matrixPochhammer_add Q 0 m))
        (isPolyMatrix_matrixPochhammer_add R (((k + m : ℕ) : ℂ) • 1) (k - m))))
  have hpoly_zero : PolyLHS 0 = PolyRHS 0 := sub_eq_zero.mp
    (eq_zero_of_isPolyMatrix_eventually_ge (M := fun t ↦ PolyLHS t - PolyRHS t) (fun i j ↦
      let ⟨p, hp⟩ := hpoly_LHS i j; let ⟨q, hq⟩ := hpoly_RHS i j
      ⟨p - q, fun t ↦ by simp [hp t, hq t]⟩) T hlarge)
  have hD_det : IsUnit (D_den 0).det := by
    simp only [D_den, zero_smul, add_zero]
    exact (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_matrixPochhammer_of_isPositiveStable hR
      (2 * k)).mul (isUnit_matrixPochhammer_of_isPositiveStable
        (isPositiveStable_add_smul_one hR (by simp)) k))
  have hL0 := hLHS_clear 0 (by simpa using hR); have hR0_clear := hRHS_clear 0 (by simpa using hR)
  simp only [zero_smul, add_zero] at hL0 hR0_clear
  have hcancel := congrArg ((D_den 0)⁻¹ * ·) (hL0.trans (hpoly_zero.trans hR0_clear.symm))
  rwa [← Matrix.mul_assoc (D_den 0)⁻¹ (D_den 0), ← Matrix.mul_assoc (D_den 0)⁻¹ (D_den 0),
    Matrix.nonsing_inv_mul _ hD_det, Matrix.one_mul, Matrix.one_mul] at hcancel

end CorollaryOne

end Papers.arxiv_2302_14322
