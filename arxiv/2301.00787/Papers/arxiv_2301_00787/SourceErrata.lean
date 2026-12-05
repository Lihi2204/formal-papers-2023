module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Escalante, J. Aldair
   Pantoja-Gonzalez, "The Hamilton-Jacobi analysis for higher-order modified gravity",
   arXiv:2301.00787 (v1), https://arxiv.org/abs/2301.00787. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00787/README.md.
-/

public import Papers.arxiv_2301_00787.DynamicsAndGauge

/-!
# Source Discrepancy Counterexamples for `arXiv:2301.00787v1`

Formalizes compiling counterexamples on genuine Schwartz-space carriers (`realGaussian3`,
`realGaussian4`) for all eight formula discrepancies cataloged in
`README.md#formalization-notes`.

## Main declarations

- `erratum1Metric`, `erratum1_action3Plus1_ne_action4D`: `1/2` factor omitted in eq. `(4)` /
  `\eqref{Lag4}`.
- `erratum2_pb_K_pi_ne_printed`: `{K_{ij}, π^{kl}}` vs `{K_{ij}, P^{kl}}` in line 144.
- `printedPB48Op`, `erratum3_printedPB48Op_not_symm_and_ne`: index asymmetry and `+1/(2μ)` sign
  in eq. `(39)` / `\eqref{(H4,H8)}`.
- `erratum4_printed_ce5_false`: factor `1/2` vs `1` in `\eqref{CE5}`.
- `printedCe6PiEomRhs`, `erratum5_printed_ce6_false`: `-η^{ij} R_{kl}{}^{kl}` vs
  `+η^{ij} R_{kl}{}^{kl}` in `\eqref{CE6}`.
- `printedVariationL`, `erratum6_printedVariationL_asymm_and_ne`: missing `-(1/2)` and `(μ ↔ ν)`
  symmetrization in eq. `(65)` / `\eqref{VariationL}`.
- `printedDeltaSIntegrand`, `erratum7_printedDeltaSIntegrand_false`: missing `∂_0` and `1/(2μ)`
  vs `1/μ` at line 375.
- `erratum8_printed_gb3_false`: `+μ/4` vs `-μ/4` on Levi-Civita `∂_m` terms in eq. `(42)` /
  `\eqref{GB3}`.

## Source correspondence

`arXiv:2301.00787v1`, eqs. `\eqref{Lag4}`, `\eqref{FPB}`, `\eqref{(H4,H8)}`, `\eqref{GB3}`,
`\eqref{CE5}`, `\eqref{CE6}`, `\eqref{VariationL}`, and line 375.
-/

public section

namespace Papers.arxiv_2301_00787

noncomputable section

open scoped BigOperators ContDiff FourierTransform Laplacian LineDeriv Matrix
open scoped RealInnerProductSpace SchwartzMap Topology

section SourceErrataCounterexamples

/-- Symmetric 4D Schwartz test metric used in `erratum1_action3Plus1_ne_action4D`. -/
def erratum1Metric (α β : Fin 4) : 𝓢(Spacetime4, ℝ) :=
  Fin.cases (Fin.cases 0 (fun j ↦ if j = 0 then realGaussian4 else 0))
    (fun i ↦ Fin.cases (if i = 0 then realGaussian4 else 0) 0) α β

/-- Symmetry of `erratum1Metric`. -/
theorem erratum1Metric_symm (α β : Fin 4) :
    erratum1Metric α β = erratum1Metric β α := by
  refine Fin.cases ?_ (fun i ↦ ?_) α <;> refine Fin.cases ?_ (fun j ↦ ?_) β <;> rfl

/-- Erratum 1 (`arXiv:2301.00787v1`, eqs. `(3)` and `(4)`, lines 60 and 68-75): `L_{(4)}` omits the
overall `1/2` factor from `S[h]`, giving `∫ L_{(4)} d⁴x = 2 S[h] ≠ S[h]` for every `Ω ≠ 0`. -/
theorem erratum1_action3Plus1_ne_action4D {Ω : ℝ} (hΩ : Ω ≠ 0) :
    (∀ α β, erratum1Metric α β = erratum1Metric β α) ∧
      action3Plus1 (muOf Ω) erratum1Metric = 2 * action4D Ω erratum1Metric ∧
      action3Plus1 (muOf Ω) erratum1Metric ≠ action4D Ω erratum1Metric := by
  refine ⟨erratum1Metric_symm, (two_mul_action4D_eq_action3Plus1 Ω hΩ _ erratum1Metric_symm).symm,
    ?_⟩
  have hcs : ∫ x : Spacetime4, csLagDensity4 erratum1Metric x = 0 := by
    rw [(csLagDensity4_eq_ip4_and_integrable erratum1Metric).2]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun k _ ↦ ?_
    have hkill : ∀ (m l : Fin 3), erratum1Metric m.succ l.succ = 0 := fun _ _ ↦ rfl
    have he0 (m : Fin 3) : erratum1Metric 0 m.succ = if m = 0 then realGaussian4 else 0 := rfl
    have he_row (m : Fin 3) : erratum1Metric m.succ 0 = if m = 0 then realGaussian4 else 0 := rfl
    simp only [hkill, map_zero, ip4_zero_left, ip4_zero_right, Finset.sum_const_zero,
      add_zero, neg_zero]
    by_cases hi : i = 0 <;> by_cases hk : k = 0
    · subst hi hk; simp
    · subst hi; simp [he0, hk, ip4_zero_right]
    · subst hk; simp [he0, hi, ip4_zero_left]
    · simp [he0, hi, hk, ip4_zero_left]
  have heh : ∫ x : Spacetime4, ehLagDensity4 erratum1Metric x =
      ip4 (sd4 2 realGaussian4) (sd4 2 realGaussian4) +
        ip4 (sd4 3 realGaussian4) (sd4 3 realGaussian4) := by
    rw [(ehLagDensity4_eq_ip4_and_integrable erratum1Metric erratum1Metric_symm).2]
    have hsp : ∀ i j : Fin 3, erratum1Metric i.succ j.succ = 0 := fun _ _ ↦ rfl
    have hst : spatialTrace4 erratum1Metric = 0 := by simp [spatialTrace4_def, hsp]
    have h00 : erratum1Metric 0 0 = 0 := rfl
    have h0 (i : Fin 3) : erratum1Metric 0 i.succ = if i = 0 then realGaussian4 else 0 := rfl
    simp only [hsp, hst, h00, map_zero, ip4_zero_right, mul_zero,
      Finset.sum_const_zero, sub_zero, add_zero]
    simp only [h0, Fin.sum_univ_three, ↓reduceIte, Fin.reduceEq, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, show (Fin.succ 2 : Fin 4) = 3 from rfl, map_zero, ip4_zero_left,
      ip4_zero_right]
    ring
  have ha3 : action3Plus1 (muOf Ω) erratum1Metric =
      ip4 (sd4 2 realGaussian4) (sd4 2 realGaussian4) +
        ip4 (sd4 3 realGaussian4) (sd4 3 realGaussian4) := by
    rw [action3Plus1_def]
    have hadd : (fun x : Spacetime4 ↦ lagDensity4 (muOf Ω) erratum1Metric x) =
        fun x ↦ ehLagDensity4 erratum1Metric x + (1 / muOf Ω) * csLagDensity4 erratum1Metric x :=
      funext fun x ↦ lagDensity4_def (muOf Ω) erratum1Metric x
    rw [hadd, MeasureTheory.integral_add
      (ehLagDensity4_eq_ip4_and_integrable erratum1Metric erratum1Metric_symm).1
      ((csLagDensity4_eq_ip4_and_integrable erratum1Metric).1.const_mul _),
      MeasureTheory.integral_const_mul, hcs, mul_zero, add_zero, heh]
  have hpos : action3Plus1 (muOf Ω) erratum1Metric ≠ 0 := by
    rw [ha3]
    intro hz
    have h2 : ip4 (sd4 2 realGaussian4) (sd4 2 realGaussian4) = 0 := by
      have ha := ip4_self_nonneg (sd4 2 realGaussian4)
      have hb := ip4_self_nonneg (sd4 3 realGaussian4)
      linarith
    exact realGaussian4_ne_zero (eq_zero_of_sd4_eq_zero 2 (eq_zero_of_ip4_self_eq_zero h2))
  intro heq
  rw [← two_mul_action4D_eq_action3Plus1 Ω hΩ erratum1Metric erratum1Metric_symm] at heq hpos
  exact hpos (by linarith)

/-- Erratum 2 (`arXiv:2301.00787v1`, line 144, `\eqref{FPB}`): the printed bracket
`{K_{ij}, π^{kl}}` vanishes identically (`0`) while the nonzero canonical bracket
`(1/2)(δ_i^k δ_j^l + δ_j^k δ_i^l) δ³(x - y)` belongs to `{K_{ij}, P^{kl}}`. -/
theorem erratum2_pb_K_pi_ne_printed :
    poissonBracketGrad (gradSmearK 0 0 realGaussian3) (gradSmearPi 0 0 realGaussian3) = 0 ∧
      (1 / 2 : ℝ) * (eta3 0 0 * eta3 0 0 + eta3 0 0 * eta3 0 0) *
        ip3 realGaussian3 realGaussian3 ≠ 0 ∧
      poissonBracketGrad (gradSmearK 0 0 realGaussian3) (gradSmearP 0 0 realGaussian3) =
        (1 / 2 : ℝ) * (eta3 0 0 * eta3 0 0 + eta3 0 0 * eta3 0 0) *
          ip3 realGaussian3 realGaussian3 := by
  refine ⟨pb_K_pi_eq_zero 0 0 0 0 realGaussian3 realGaussian3, fun h ↦ ?_,
    pb_K_P 0 0 0 0 realGaussian3 realGaussian3⟩
  simp only [eta3_self, mul_one, one_add_one_eq_two] at h
  have hip : ip3 realGaussian3 realGaussian3 = 0 := by linarith
  exact realGaussian3_ne_zero (eq_zero_of_ip3_self_eq_zero hip)

/-- Literal 4-term differential operator printed in `\eqref{(H4,H8)}` (`arXiv:2301.00787v1`,
lines 243-246), carrying `ε^{ilm} η^{ik}` instead of `ε^{jlm} η^{ik}` and sign `+1/(2μ)`. -/
def printedPB48Op (μ : ℝ) (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) : 𝓢(Space3, ℝ) :=
  ∑ k : Fin 3, ∑ l : Fin 3,
    ((2 : ℝ) • ((1 / (2 * μ)) • ∑ m : Fin 3,
        (eps3 i k m * eta3 j l + eps3 j k m * eta3 i l +
          eps3 i l m * eta3 j k + eps3 i l m * eta3 i k) • sd3 m (f k l)) +
      (2 : ℝ) • (((1 / 2 : ℝ) * (eta3 i k * eta3 j l + eta3 j k * eta3 i l) -
        eta3 i j * eta3 k l) • f k l))

/-- Erratum 3 (`arXiv:2301.00787v1`, eq. `(39)`/`\eqref{(H4,H8)}`, lines 241-247): on symmetric
test tensors `symKron3`, `printedPB48Op` breaks `(i, j)` symmetry (`printedPB48Op μ (symKron3 0 0
realGaussian3) 1 0 ≠ printedPB48Op μ (symKron3 0 0 realGaussian3) 0 1`), and even with corrected
indices `stage2BracketOp (+μ)` carries the opposite sign on `1/μ` relative to the Stage-I
bracket `{H₄, H₈}^*` (`stage2BracketOp (-μ)`). -/
theorem erratum3_printedPB48Op_not_symm_and_ne {μ : ℝ} (hμ : μ ≠ 0) :
    let S := symKron3 0 0 realGaussian3
    let N := symKron3 1 2 realGaussian3
    let M := symKron3 0 1 (sd3 1 realGaussian3)
    (∀ i j, S i j = S j i) ∧
      (∀ i j, N i j = N j i) ∧
      (∀ i j, M i j = M j i) ∧
      printedPB48Op μ S 1 0 ≠ printedPB48Op μ S 0 1 ∧
      stage1BracketGrad (gradHam4 M) (gradHam8 μ N) ≠
        ∑ i : Fin 3, ∑ j : Fin 3, ip3 (M i j) (stage2BracketOp μ N i j) := by
  intro S N M
  refine ⟨symKron3_symm 0 0 realGaussian3, symKron3_symm 1 2 realGaussian3,
    symKron3_symm 0 1 (sd3 1 realGaussian3), fun hsym ↦ ?_, fun hsign ↦ ?_⟩
  · have hS00 : S 0 0 = realGaussian3 := by
      rw [show S 0 0 = symKron3 0 0 realGaussian3 0 0 from rfl, symKron3_def, eta3_self]
      rw [show (1 / 2 : ℝ) * (1 * 1 + 1 * 1) = 1 by norm_num, one_smul]
    have hS_val : ∀ k l : Fin 3, S k l = if k = 0 ∧ l = 0 then realGaussian3 else 0 := by
      intro k l
      fin_cases k <;> fin_cases l
      · simpa using hS00
      all_goals simp [S, symKron3_def]
    have h10 : printedPB48Op μ S 1 0 = -(2 / μ) • sd3 2 realGaussian3 := by
      rw [printedPB48Op]
      simp only [hS_val, Fin.sum_univ_three, eta3_def]
      norm_num
      simp only [smul_smul]
      ext x
      simp only [smul_apply, smul_eq_mul]
      field_simp [hμ]
    have h01 : printedPB48Op μ S 0 1 = -(1 / μ) • sd3 2 realGaussian3 := by
      rw [printedPB48Op]
      simp only [hS_val, Fin.sum_univ_three, eta3_def]
      norm_num
      simp only [smul_smul]
      ext x
      simp only [smul_apply, smul_eq_mul]
      field_simp [hμ]
    rw [h10, h01] at hsym
    have hsd2 : sd3 2 realGaussian3 = 0 := by
      ext x
      have hx := congr_arg (fun g : 𝓢(Space3, ℝ) ↦ g x) hsym
      simp only [neg_smul, neg_apply, smul_apply, smul_eq_mul, zero_apply] at hx ⊢
      have hdiff : (1 / μ) * sd3 2 realGaussian3 x = 0 := by
        linarith [show 2 / μ * sd3 2 realGaussian3 x = 2 * ((1 / μ) * sd3 2 realGaussian3 x) by
          ring]
      exact (mul_eq_zero.mp hdiff).resolve_left (one_div_ne_zero hμ)
    exact realGaussian3_ne_zero (eq_zero_of_sd3_eq_zero 2 hsd2)
  · have hM_sym : sym3 M = M := funext fun i ↦ funext fun j ↦ sym3_eq_self
      (symKron3_symm 0 1 (sd3 1 realGaussian3)) i j
    have hN_sym : sym3 N = N := funext fun i ↦ funext fun j ↦ sym3_eq_self
      (symKron3_symm 1 2 realGaussian3) i j
    rw [stage1_pb_ham4_ham8, hM_sym, hN_sym] at hsign
    have hdiff : ∑ i : Fin 3, ∑ j : Fin 3,
        ip3 (M i j) (stage2BracketOp (-μ) N i j - stage2BracketOp μ N i j) = 0 := by
      simp_rw [ip3_sub_right, Finset.sum_sub_distrib, hsign, sub_self]
    have hdiff' :
        ip3 (sd3 1 realGaussian3) (stage2BracketOp (-μ) N 0 1 - stage2BracketOp μ N 0 1) = 0 := by
      rw [← hdiff]
      dsimp only [M]
      refine (sum_ip3_symKron3_symm 0 1 (sd3 1 realGaussian3)
        (M := fun i j ↦ stage2BracketOp (-μ) N i j - stage2BracketOp μ N i j) fun i j ↦ ?_).symm
      rw [stage2BracketOp_symm (-μ) (symKron3_symm 1 2 realGaussian3) i j,
        stage2BracketOp_symm μ (symKron3_symm 1 2 realGaussian3) i j]
    have h01 (ν : ℝ) : stage2BracketOp ν N 0 1 = -(1 / ν) • sd3 1 realGaussian3 := by
      simp only [stage2BracketOp_def, tensorTracePart_def, symTensorTrace3_def, tensorCurlSym_def,
        N, symKron3_def, Fin.sum_univ_three, eta3_def]
      norm_num
      simp only [smul_smul]
      ext x; simp only [smul_apply, smul_eq_mul]; ring
    rw [h01 (-μ), h01 μ, div_neg, neg_neg, sub_eq_add_neg, neg_smul, neg_neg,
      ← two_smul ℝ, ip3_smul_right, ip3_smul_right] at hdiff'
    have hip0 : ip3 (sd3 1 realGaussian3) (sd3 1 realGaussian3) = 0 := by
      have hc : (2 : ℝ) * (1 / μ) ≠ 0 := mul_ne_zero two_ne_zero (one_div_ne_zero hμ)
      exact (mul_eq_zero.mp (by simpa [mul_assoc] using hdiff')).resolve_left hc
    exact realGaussian3_ne_zero (eq_zero_of_sd3_eq_zero 1 (eq_zero_of_ip3_self_eq_zero hip0))

/-- Erratum 4 (`arXiv:2301.00787v1`, eq. `\eqref{CE5}`, line 310): `\eqref{CE5}` prints
`dπ^{0i} = (1/2) ∂_j π^{ij} dt`; the exact coefficient from `stage2FundDiff` is `1`, so `(1/2)`
is false for every `μ ≠ 0`. -/
theorem erratum4_printed_ce5_false {μ : ℝ} (hμ : μ ≠ 0) :
    let z : PhasePoint := { (0 : PhasePoint) with pi := symKron3 0 0 realGaussian3 }
    let φ : 𝓢(Space3, ℝ) := sd3 0 realGaussian3
    IsSymmPhase z ∧
      stage2FundDiff (gradSmearPi0 0 φ) μ z 1 0 0 0 0 (ip3 φ (∑ j : Fin 3, sd3 j (z.pi 0 j))) ∧
      ¬ stage2FundDiff (gradSmearPi0 0 φ) μ z 1 0 0 0 0
          ((1 / 2 : ℝ) * ip3 φ (∑ j : Fin 3, sd3 j (z.pi 0 j))) := by
  intro z φ
  have hz : IsSymmPhase z := by
    rw [isSymmPhase_iff]
    exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, symKron3_symm 0 0 realGaussian3,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hce := stage2_ce5 μ 0 φ hz 1 0 0 0 0
  refine ⟨hz, by simpa using hce, fun hpr ↦ ?_⟩
  have heq := stage2FundDiff_unique hμ (by simpa using hce) hpr
  have hsum : (∑ j : Fin 3, sd3 j (z.pi 0 j)) = φ := by
    simp [z, symKron3_def, Fin.sum_univ_three, φ]; norm_num
  rw [hsum] at heq
  have hip0 : ip3 φ φ = 0 := by linarith
  exact realGaussian3_ne_zero (eq_zero_of_sd3_eq_zero 0 (eq_zero_of_ip3_self_eq_zero hip0))

/-- Literal right-hand side printed in `\eqref{CE6}` (`arXiv:2301.00787v1`, lines 313-316),
printing `-η^{ij} R_{kl}{}^{kl}` off-shell instead of `+η^{ij} R_{kl}{}^{kl}`. -/
def printedCe6PiEomRhs (z : PhasePoint) (μ : ℝ) (i j : Fin 3) : 𝓢(Space3, ℝ) :=
  (eta3 i j • slap3 z.h00 - sd3 i (sd3 j z.h00)) +
    (-eta3 i j • ricciScalar3 z.h - (2 : ℝ) • ricci3 z.h i j) -
    (1 / μ) • ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
      (eps3 i k l • sd3 j (sd3 k (sd3 m (z.h l m))) +
        eps3 j k l • sd3 i (sd3 k (sd3 m (z.h l m)))) +
    (1 / μ) • ∑ k : Fin 3, ∑ l : Fin 3,
      (eps3 i k l • sd3 k (slap3 (z.h l j)) + eps3 j k l • sd3 k (slap3 (z.h l i)))

/-- Erratum 5 (`arXiv:2301.00787v1`, eq. `\eqref{CE6}`, lines 313-316): `\eqref{CE6}` prints
`-η^{ij} R_{kl}{}^{kl}`, which fails off-shell against `stage2FundDiff` for every `μ ≠ 0`. -/
theorem erratum5_printed_ce6_false {μ : ℝ} (hμ : μ ≠ 0) :
    let hmat : Fin 3 → Fin 3 → 𝓢(Space3, ℝ) :=
      fun i j ↦ if i = 1 ∧ j = 1 then realGaussian3 else 0
    let z : PhasePoint := { (0 : PhasePoint) with h := hmat }
    IsSymmPhase z ∧
      stage2FundDiff (gradSmearPi 0 0 realGaussian3) μ z 1 0 0 0 0
        (ip3 realGaussian3 (piEomRhs μ z 0 0)) ∧
      ¬ stage2FundDiff (gradSmearPi 0 0 realGaussian3) μ z 1 0 0 0 0
          (ip3 realGaussian3 (printedCe6PiEomRhs z μ 0 0)) := by
  intro hmat z
  have hz : IsSymmPhase z := by
    rw [isSymmPhase_iff]
    refine ⟨fun i j ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun _ _ ↦ rfl⟩
    simp only [z, hmat]; split_ifs <;> simp_all
  have hce := stage2_ce6 μ 0 0 realGaussian3 hz 1 0 0 0 0
  refine ⟨hz, by simpa using hce, fun hpr ↦ ?_⟩
  have heq := stage2FundDiff_unique hμ (by simpa using hce) hpr
  have hdiff : piEomRhs μ z 0 0 - printedCe6PiEomRhs z μ 0 0 =
      (2 : ℝ) • ricciScalar3 z.h := by
    rw [piEomRhs_def, printedCe6PiEomRhs]
    ext x; simp only [eta3_self, one_smul, sub_apply, add_apply, smul_apply, smul_eq_mul]; ring
  have hsub : ip3 realGaussian3 ((2 : ℝ) • ricciScalar3 z.h) = 0 := by
    rw [← hdiff, ip3_sub_right]; linarith
  have hric : ricciScalar3 z.h = -slap3 realGaussian3 + sd3 1 (sd3 1 realGaussian3) := by
    rw [ricciScalar3_def]
    simp [z, hmat, Fin.sum_univ_three]
    abel
  rw [hric, ip3_smul_right, ip3_add_right, ip3_neg_right, ip3_slap3_eq_neg_sum, neg_neg,
    Fin.sum_univ_three, ip3_sd3_right 1 realGaussian3] at hsub
  have h0 : ip3 (sd3 0 realGaussian3) (sd3 0 realGaussian3) = 0 := by
    have ha := ip3_self_nonneg (sd3 0 realGaussian3)
    have hb := ip3_self_nonneg (sd3 2 realGaussian3)
    linarith
  exact realGaussian3_ne_zero (eq_zero_of_sd3_eq_zero 0 (eq_zero_of_ip3_self_eq_zero h0))

/-- Literal integrand printed in `\eqref{VariationL}` (`arXiv:2301.00787v1`, lines 357-360),
omitting the `-(1/2)` factor from `S[h]` and omitting `(μ ↔ ν)` symmetrization on `2 ∂^μ ∂_λ h^{νλ}`
and on the `1/μ` Cotton term. -/
def printedVariationL (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (α β : Fin 4) :
    𝓢(Spacetime4, ℝ) :=
  -sbox4 (h α β) + etaMat α β • sbox4 (trace4S h) -
    etaMat α β • (∑ ρ : Fin 4, ∑ σ : Fin 4, (etaSign ρ * etaSign σ) • sd4 ρ (sd4 σ (h ρ σ))) -
    sd4 α (sd4 β (trace4S h)) + (2 : ℝ) • sd4 α (div4S h β) +
    (1 / μ) • eomCottonHalf h α β

private lemma hodd_gaussian4 :
    ip4 (sd4 1 (sd4 3 realGaussian4)) (sd4 2 (slap4Spatial realGaussian4)) = 0 := by
  have hid : ip4 (sd4 1 (sd4 3 realGaussian4)) (sd4 2 (slap4Spatial realGaussian4)) =
      -ip4 (sd4 1 (sd4 3 realGaussian4)) (sd4 2 (slap4Spatial realGaussian4)) := by
    calc
      ip4 (sd4 1 (sd4 3 realGaussian4)) (sd4 2 (slap4Spatial realGaussian4))
          = -ip4 (sd4 2 (sd4 1 (sd4 3 realGaussian4))) (slap4Spatial realGaussian4) :=
              ip4_sd4_right 2 _ _
      _ = -ip4 (slap4Spatial (sd4 2 (sd4 1 (sd4 3 realGaussian4)))) realGaussian4 := by
            rw [ip4_slap4Spatial_right]
      _ = ip4 (slap4Spatial (sd4 2 (sd4 1 realGaussian4))) (sd4 3 realGaussian4) := by
            rw [sd4_comm 1 3, sd4_comm 2 3, ← sd4_slap4Spatial, ip4_sd4_left, neg_neg]
      _ = -ip4 (slap4Spatial (sd4 2 realGaussian4)) (sd4 1 (sd4 3 realGaussian4)) := by
            rw [sd4_comm 2 1, ← sd4_slap4Spatial, ip4_sd4_left]
      _ = -ip4 (sd4 1 (sd4 3 realGaussian4)) (sd4 2 (slap4Spatial realGaussian4)) := by
            rw [← sd4_slap4Spatial, ip4_comm]
  linarith

/-- Erratum 6 (`arXiv:2301.00787v1`, eq. `(65)`/`\eqref{VariationL}`, lines 357-360):
`printedVariationL` fails `(α ↔ β)` symmetry on symmetric metric perturbations `h` and disagrees
with the exact Gateaux derivatives of both `action4D (μ / 2)` and `action3Plus1 μ` for all
`μ ≠ 0`. -/
theorem erratum6_printedVariationL_asymm_and_ne {μ : ℝ} (hμ : μ ≠ 0) :
    let h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ) :=
      Fin.cases (Fin.cases 0 (fun j ↦ if j = 2 then realGaussian4 else 0))
        (fun i ↦ Fin.cases (if i = 2 then realGaussian4 else 0) 0)
    let δh : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ) :=
      Fin.cases (Fin.cases 0 (fun j ↦ if j = 0 then sd4 2 (slap4Spatial realGaussian4) else 0))
        (fun i ↦ Fin.cases (if i = 0 then sd4 2 (slap4Spatial realGaussian4) else 0) 0)
    (∀ α β, h α β = h β α) ∧
      (∀ α β, δh α β = δh β α) ∧
      printedVariationL μ h 0 1 ≠ printedVariationL μ h 1 0 ∧
      ¬ HasDerivAt (fun ε : ℝ ↦ action4D (μ / 2) (fun α β ↦ h α β + ε • δh α β))
          (∫ x : Spacetime4, ∑ α : Fin 4, ∑ β : Fin 4,
            etaSign α * etaSign β * printedVariationL μ h α β x * δh α β x) 0 ∧
      ¬ HasDerivAt (fun ε : ℝ ↦ action3Plus1 μ (fun α β ↦ h α β + ε • δh α β))
          (-∫ x : Spacetime4, ∑ α : Fin 4, ∑ β : Fin 4,
            etaSign α * etaSign β * printedVariationL μ h α β x * δh α β x) 0 := by
  intro h δh
  have hs : ∀ α β, h α β = h β α := fun α β ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) α <;> refine Fin.cases ?_ (fun j ↦ ?_) β <;> rfl
  have hδs : ∀ α β, δh α β = δh β α := fun α β ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) α <;> refine Fin.cases ?_ (fun j ↦ ?_) β <;> rfl
  have h_val (a b : Fin 4) :
      h a b = if (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) then realGaussian4 else 0 := by
    fin_cases a <;> fin_cases b <;> rfl
  have htr : trace4S h = 0 := by simp [trace4S_def, Fin.sum_univ_succ (n := 3), h]
  have hdiv0 : div4S h 0 = sd4 3 realGaussian4 := by
    rw [div4S_zero hs]; simp [h, Fin.sum_univ_three]
  have hdivk (k : Fin 3) : div4S h k.succ = if k = 2 then -sd4 0 realGaussian4 else 0 := by
    rw [div4S_succ hs k]
    fin_cases k
    · simp [h_val]
    · simp [h_val]
    · simp [h_val, show (Fin.succ 2 : Fin 4) = 3 from rfl]
  have hc10 : eomCottonHalf h 1 0 = -sd4 2 (slap4Spatial realGaussian4) := by
    rw [eomCottonHalf_eq_neg_cottonHalf]
    change -cottonHalf h (0 : Fin 3).succ 0 = _
    rw [cottonHalf_succ_left]
    simp only [Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (Fin.succ 2 : Fin 4) = 3 from rfl, hdivk, ↓reduceIte, Fin.reduceEq, h_val,
      sbox4_eq_neg_sd4_add_slap4Spatial, map_zero, sub_zero, map_neg, sub_neg_eq_add,
      eps3_012, one_smul]
    simp [sd4_slap4Spatial]
  have h01_val : printedVariationL μ h 0 1 = 0 := by
    have h01 : h 0 1 = 0 := rfl
    rw [printedVariationL, h01, htr, ← Fin.succ_zero_eq_one, hdivk 0]
    simp [eomCottonHalf_eq_neg_cottonHalf]
  have h10_val : printedVariationL μ h 1 0 =
      (2 : ℝ) • sd4 1 (sd4 3 realGaussian4) - (1 / μ) • sd4 2 (slap4Spatial realGaussian4) := by
    have h10 : h 1 0 = 0 := rfl
    rw [printedVariationL, h10, htr, hdiv0, hc10]
    have heta : etaMat 1 0 = 0 := by simp [etaMat_apply]
    simp only [heta, zero_smul, add_zero, sub_zero, map_zero, neg_zero]
    ext x
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, neg_apply, zero_apply]
    ring
  have hodd := hodd_gaussian4
  have hu_ne : sd4 2 (slap4Spatial realGaussian4) ≠ 0 := by
    intro hu
    exact realGaussian4_ne_zero (eq_zero_of_slap4Spatial_eq_zero (eq_zero_of_sd4_eq_zero 2 hu))
  have hnorm_ne :
      ip4 (sd4 2 (slap4Spatial realGaussian4)) (sd4 2 (slap4Spatial realGaussian4)) ≠ 0 :=
    fun hz ↦ hu_ne (eq_zero_of_ip4_self_eq_zero hz)
  have hpair_eom : ip4 (eomTensor4D μ h 0 1) (sd4 2 (slap4Spatial realGaussian4)) =
      -(1 / μ) * ip4 (sd4 2 (slap4Spatial realGaussian4)) (sd4 2 (slap4Spatial realGaussian4)) := by
    have heom01 : eomTensor4D μ h 0 1 =
        sd4 1 (sd4 3 realGaussian4) - (1 / μ) • sd4 2 (slap4Spatial realGaussian4) := by
      have h01 : h 0 1 = 0 := rfl
      rw [eomTensor4D_def, h01, htr, hc10, eomCottonHalf_eq_neg_cottonHalf,
        ← Fin.succ_zero_eq_one, cottonHalf_zero_left]
      simp only [etaMat_apply, Fin.succ_zero_eq_one, Fin.reduceEq, ↓reduceIte, zero_smul,
        map_zero, etaSign_zero, etaSign_one, etaSign_two, etaSign_three, one_smul,
        Fin.sum_univ_four, h_val, and_true, true_and, and_false, false_and,
        or_self, or_false, false_or, smul_zero, add_zero, zero_add, neg_zero]
      ext x; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, neg_apply, zero_apply]; ring
    rw [heom01, ip4_sub_left, ip4_smul_left, hodd, zero_sub]
    ring
  have hδ_val (a b : Fin 4) : δh a b =
      if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then sd4 2 (slap4Spatial realGaussian4) else 0 := by
    fin_cases a <;> fin_cases b <;> rfl
  have hint_pr : (∫ x : Spacetime4, ∑ α : Fin 4, ∑ β : Fin 4,
      etaSign α * etaSign β * printedVariationL μ h α β x * δh α β x) =
      (1 / μ) * ip4 (sd4 2 (slap4Spatial realGaussian4)) (sd4 2 (slap4Spatial realGaussian4)) := by
    have hf : (fun x : Spacetime4 ↦ ∑ α : Fin 4, ∑ β : Fin 4,
        etaSign α * etaSign β * printedVariationL μ h α β x * δh α β x) =
        fun x ↦ ∑ α : Fin 4, ∑ β : Fin 4,
          ((etaSign α * etaSign β) • printedVariationL μ h α β) x * δh α β x := by
      ext x; simp only [smul_apply, smul_eq_mul, mul_assoc]
    rw [hf, integral_ip4_sum₂]
    simp_rw [ip4_smul_left]
    simp only [Fin.sum_univ_four, hδ_val, Fin.reduceEq, and_true, and_false,
      or_self, or_false, false_or, ↓reduceIte, ip4_zero_right, mul_zero, add_zero,
      zero_add, etaSign_zero, etaSign_one, etaSign_two, etaSign_three, neg_one_mul, mul_one]
    rw [h01_val, h10_val, ip4_zero_left, neg_zero, zero_add, ip4_sub_left, ip4_smul_left,
      ip4_smul_left, hodd, mul_zero, zero_sub]
    ring
  have hint_eom : (∫ x : Spacetime4, ∑ α : Fin 4, ∑ β : Fin 4,
      etaSign α * etaSign β * eomTensor4D μ h α β x * δh α β x) =
      (2 / μ) * ip4 (sd4 2 (slap4Spatial realGaussian4)) (sd4 2 (slap4Spatial realGaussian4)) := by
    have hf : (fun x : Spacetime4 ↦ ∑ α : Fin 4, ∑ β : Fin 4,
        etaSign α * etaSign β * eomTensor4D μ h α β x * δh α β x) =
        fun x ↦ ∑ α : Fin 4, ∑ β : Fin 4,
          ((etaSign α * etaSign β) • eomTensor4D μ h α β) x * δh α β x := by
      ext x; simp only [smul_apply, smul_eq_mul, mul_assoc]
    rw [hf, integral_ip4_sum₂]
    simp_rw [ip4_smul_left]
    simp only [Fin.sum_univ_four, hδ_val, Fin.reduceEq, and_true, and_false,
      or_self, or_false, false_or, ↓reduceIte, ip4_zero_right, mul_zero, add_zero,
      zero_add, etaSign_zero, etaSign_one, etaSign_two, etaSign_three, neg_one_mul, mul_one]
    rw [eomTensor4D_symm μ hs 1 0, hpair_eom]
    ring
  refine ⟨hs, hδs, fun hsym ↦ ?_, fun hd4 ↦ ?_, fun hd3 ↦ ?_⟩
  · rw [h01_val, h10_val] at hsym
    have hip : ip4 ((2 : ℝ) • sd4 1 (sd4 3 realGaussian4) -
        (1 / μ) • sd4 2 (slap4Spatial realGaussian4)) (sd4 2 (slap4Spatial realGaussian4)) = 0 := by
      rw [← hsym, ip4_zero_left]
    rw [ip4_sub_left, ip4_smul_left, ip4_smul_left, hodd, mul_zero, zero_sub, neg_eq_zero] at hip
    exact hnorm_ne ((mul_eq_zero.mp hip).resolve_left (one_div_ne_zero hμ))
  · have hhalf : μ / 2 ≠ 0 := div_ne_zero hμ two_ne_zero
    have heq := (hasDerivAt_action4D_eom (μ / 2) hhalf h δh hs hδs).unique hd4
    rw [show muOf (μ / 2) = μ by rw [muOf_apply]; ring, hint_eom, hint_pr] at heq
    have hcoeff : (-(1 / 2 : ℝ) * (2 / μ) - 1 / μ) *
        ip4 (sd4 2 (slap4Spatial realGaussian4)) (sd4 2 (slap4Spatial realGaussian4)) = 0 := by
      linarith
    have hnz : -(1 / 2 : ℝ) * (2 / μ) - 1 / μ ≠ 0 := by
      have : -(1 / 2 : ℝ) * (2 / μ) - 1 / μ = -(2 / μ) := by ring
      rw [this]
      exact neg_ne_zero.mpr (div_ne_zero two_ne_zero hμ)
    exact hnorm_ne ((mul_eq_zero.mp hcoeff).resolve_left hnz)
  · have heq := (hasDerivAt_action3Plus1 μ hμ h δh hs hδs).unique hd3
    rw [hint_eom, hint_pr] at heq
    have hcoeff : (-(2 / μ) + 1 / μ) *
        ip4 (sd4 2 (slap4Spatial realGaussian4)) (sd4 2 (slap4Spatial realGaussian4)) = 0 := by
      linarith
    have hnz : -(2 / μ) + 1 / μ ≠ 0 := by
      have : -(2 / μ) + 1 / μ = -(1 / μ) := by ring
      rw [this]
      exact neg_ne_zero.mpr (one_div_ne_zero hμ)
    exact hnorm_ne ((mul_eq_zero.mp hcoeff).resolve_left hnz)

/-- Literal integrand printed in the expanded `δS` formula (`arXiv:2301.00787v1`, line 375),
omitting the time derivative `∂_0` on `∂^i h^j{}_j` and printing `1/(2μ)` instead of `1/μ`. -/
def printedDeltaSIntegrand (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (i : Fin 3) :
    𝓢(Spacetime4, ℝ) :=
  -(∑ j : Fin 3, sd4 j.succ (sd4 0 (h i.succ j.succ))) +
    sd4 i.succ (∑ j : Fin 3, h j.succ j.succ) +
    slap4Spatial (h 0 i.succ) - sd4 i.succ (∑ j : Fin 3, sd4 j.succ (h 0 j.succ)) +
    (1 / (2 * μ)) • ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k •
      (sd4 j.succ (slap4Spatial (h 0 k.succ)) -
        ∑ l : Fin 3, sd4 j.succ (sd4 l.succ (sd4 0 (h k.succ l.succ))))

/-- Erratum 7 (`arXiv:2301.00787v1`, line 375): `printedDeltaSIntegrand` fails to reproduce the
exact Gateaux variation of `action3Plus1 μ` both because `∂^i h^j{}_j` lacks `∂_0` and because the
Cotton bracket carries `1/(2μ)` instead of `1/μ` (for every `μ ≠ 0`). -/
theorem erratum7_printedDeltaSIntegrand_false {μ : ℝ} (hμ : μ ≠ 0) :
    let hA : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ) :=
      Fin.cases 0 (fun i ↦ Fin.cases 0 (fun j ↦ if i = 0 ∧ j = 0 then realGaussian4 else 0))
    let ω2A : Fin 3 → 𝓢(Spacetime4, ℝ) := fun i ↦ if i = 0 then sd4 1 realGaussian4 else 0
    let hB : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ) :=
      Fin.cases (Fin.cases 0 (fun j ↦ if j = 2 then realGaussian4 else 0))
        (fun i ↦ Fin.cases (if i = 2 then realGaussian4 else 0) 0)
    let ω2B : Fin 3 → 𝓢(Spacetime4, ℝ) :=
      fun i ↦ if i = 0 then sd4 2 (slap4Spatial realGaussian4) else 0
    (∀ α β, hA α β = hA β α) ∧
      HasDerivAt
        (fun ε : ℝ ↦ action3Plus1 μ (fun α β ↦ hA α β + ε • hjGaugeVar 0 ω2A 0 α β)) 0 0 ∧
      (∑ i : Fin 3, ip4 (printedDeltaSIntegrand μ hA i) (ω2A i)) ≠ 0 ∧
      (∀ α β, hB α β = hB β α) ∧
      (¬ HasDerivAt
          (fun ε : ℝ ↦ action3Plus1 μ (fun α β ↦ hB α β + ε • hjGaugeVar 0 ω2B 0 α β))
          (∑ i : Fin 3, ip4 (printedDeltaSIntegrand μ hB i) (ω2B i)) 0 ∧
        ¬ HasDerivAt
          (fun ε : ℝ ↦ action3Plus1 μ (fun α β ↦ hB α β + ε • hjGaugeVar 0 ω2B 0 α β))
          (-∑ i : Fin 3, ip4 (printedDeltaSIntegrand μ hB i) (ω2B i)) 0) := by
  intro hA ω2A hB ω2B
  have hA_val (a b : Fin 4) :
      hA a b = if a = 1 ∧ b = 1 then realGaussian4 else 0 := by
    fin_cases a <;> fin_cases b <;> rfl
  have hB_val (a b : Fin 4) :
      hB a b = if (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) then realGaussian4 else 0 := by
    fin_cases a <;> fin_cases b <;> rfl
  have hsA : ∀ α β, hA α β = hA β α := fun α β ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) α <;> refine Fin.cases ?_ (fun j ↦ ?_) β
    · rfl
    · rfl
    · rfl
    · fin_cases i <;> fin_cases j <;> rfl
  have hsB : ∀ α β, hB α β = hB β α := fun α β ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) α <;> refine Fin.cases ?_ (fun j ↦ ?_) β <;> rfl
  have hdA : HasDerivAt
      (fun ε : ℝ ↦ action3Plus1 μ (fun α β ↦ hA α β + ε • hjGaugeVar 0 ω2A 0 α β)) 0 0 := by
    have h0 := variation_action3Plus1_hjGaugeVar μ hμ hsA 0 ω2A 0
    have hz : (∑ i : Fin 3, ip4 (eomTensor4D μ hA 0 i.succ) (ω2A i)) = 0 := by
      have heom : eomTensor4D μ hA 0 1 = 0 := by
        have h01 : hA 0 1 = 0 := rfl
        have htr : trace4S hA = realGaussian4 := by
          simp [trace4S_def, Fin.sum_univ_succ (n := 3), hA]
        have hc : eomCottonHalf hA 1 0 = 0 := by
          rw [eomCottonHalf_eq_neg_cottonHalf]
          change -cottonHalf hA (0 : Fin 3).succ 0 = 0
          rw [cottonHalf_succ_left]
          have hdiv0 : div4S hA 1 = sd4 1 realGaussian4 := by
            rw [← Fin.succ_zero_eq_one, div4S_succ hsA 0]
            simp [Fin.sum_univ_three, Fin.succ_one_eq_two,
              show (Fin.succ 2 : Fin 4) = 3 from rfl, hA_val]
          have hdiv1 : div4S hA 2 = 0 := by
            rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl, div4S_succ hsA 1]
            simp [Fin.succ_one_eq_two, hA_val]
          have hdiv2 : div4S hA 3 = 0 := by
            rw [show (3 : Fin 4) = (2 : Fin 3).succ from rfl, div4S_succ hsA 2]
            simp [show (Fin.succ 2 : Fin 4) = 3 from rfl, hA_val]
          simp [Fin.sum_univ_three, Fin.succ_one_eq_two,
            show (Fin.succ 2 : Fin 4) = 3 from rfl, hA_val, hdiv0, hdiv1, hdiv2]
        rw [eomTensor4D_def, h01, htr, hc, eomCottonHalf_eq_neg_cottonHalf,
          ← Fin.succ_zero_eq_one, cottonHalf_zero_left]
        simp only [etaMat_apply, Fin.succ_zero_eq_one, Fin.reduceEq, ↓reduceIte, zero_smul,
          map_zero, etaSign_zero, etaSign_one, etaSign_two, etaSign_three, one_smul,
          Fin.sum_univ_four, hA_val, and_true, and_false, false_and,
          smul_zero, add_zero, zero_add, neg_zero]
        abel
      rw [Fin.sum_univ_three]
      simp only [ω2A, ↓reduceIte, Fin.reduceEq, ip4_zero_right, add_zero]
      rw [show (0 : Fin 3).succ = 1 from rfl, heom, ip4_zero_left]
    simpa only [Pi.zero_apply, map_zero, add_zero, sub_zero, hz] using h0
  have hprA_ne : (∑ i : Fin 3, ip4 (printedDeltaSIntegrand μ hA i) (ω2A i)) ≠ 0 := by
    rw [Fin.sum_univ_three]
    simp only [ω2A, ↓reduceIte, Fin.reduceEq, ip4_zero_right, add_zero]
    have hpi : printedDeltaSIntegrand μ hA 0 =
        sd4 1 realGaussian4 - sd4 1 (sd4 0 realGaussian4) := by
      simp only [printedDeltaSIntegrand, Fin.sum_univ_three, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, show (Fin.succ 2 : Fin 4) = 3 from rfl, hA_val, Fin.reduceEq,
        and_self, and_false, false_and, ↓reduceIte, map_zero, add_zero, sub_zero,
        eps3_self_fst_trd, zero_smul, smul_zero]
      rw [sd4_comm 1 0]
      ext x; simp only [add_apply, neg_apply, sub_apply]; ring
    rw [hpi, ip4_sub_left]
    have h := ip4_sd4_right 0 (sd4 1 realGaussian4) (sd4 1 realGaussian4)
    rw [ip4_comm] at h
    have hip : ip4 (sd4 0 (sd4 1 realGaussian4)) (sd4 1 realGaussian4) = 0 := by linarith
    rw [sd4_comm 1 0, hip, sub_zero]
    intro hz
    exact realGaussian4_ne_zero (eq_zero_of_sd4_eq_zero 1 (eq_zero_of_ip4_self_eq_zero hz))
  have hdB : HasDerivAt
      (fun ε : ℝ ↦ action3Plus1 μ (fun α β ↦ hB α β + ε • hjGaugeVar 0 ω2B 0 α β))
      (-(1 / μ) * ip4 (sd4 2 (slap4Spatial realGaussian4))
        (sd4 2 (slap4Spatial realGaussian4))) 0 := by
    have h0 := variation_action3Plus1_hjGaugeVar μ hμ hsB 0 ω2B 0
    have htr : trace4S hB = 0 := by simp [trace4S_def, Fin.sum_univ_succ (n := 3), hB]
    have hdivk (k : Fin 3) : div4S hB k.succ = if k = 2 then -sd4 0 realGaussian4 else 0 := by
      rw [div4S_succ hsB k]
      fin_cases k
      · simp [hB_val]
      · simp [hB_val]
      · simp [hB_val, show (Fin.succ 2 : Fin 4) = 3 from rfl]
    have hc10 : eomCottonHalf hB 1 0 = -sd4 2 (slap4Spatial realGaussian4) := by
      rw [eomCottonHalf_eq_neg_cottonHalf]
      change -cottonHalf hB (0 : Fin 3).succ 0 = _
      rw [cottonHalf_succ_left]
      simp only [Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (Fin.succ 2 : Fin 4) = 3 from rfl, hdivk, ↓reduceIte, Fin.reduceEq, hB_val,
        sbox4_eq_neg_sd4_add_slap4Spatial, map_zero, sub_zero, map_neg, sub_neg_eq_add,
        eps3_012, one_smul]
      simp [sd4_slap4Spatial]
    have heom01 : eomTensor4D μ hB 0 1 =
        sd4 1 (sd4 3 realGaussian4) - (1 / μ) • sd4 2 (slap4Spatial realGaussian4) := by
      have h01 : hB 0 1 = 0 := rfl
      rw [eomTensor4D_def, h01, htr, hc10, eomCottonHalf_eq_neg_cottonHalf,
        ← Fin.succ_zero_eq_one, cottonHalf_zero_left]
      simp only [etaMat_apply, Fin.succ_zero_eq_one, Fin.reduceEq, ↓reduceIte, zero_smul,
        map_zero, etaSign_zero, etaSign_one, etaSign_two, etaSign_three, one_smul,
        Fin.sum_univ_four, hB_val, and_true, true_and, and_false, false_and,
        or_self, or_false, false_or, smul_zero, add_zero, zero_add, neg_zero]
      ext x; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, neg_apply, zero_apply]; ring
    have hodd := hodd_gaussian4
    have hval : (∑ i : Fin 3, ip4 (eomTensor4D μ hB 0 i.succ) (ω2B i)) =
        -(1 / μ) * ip4 (sd4 2 (slap4Spatial realGaussian4))
          (sd4 2 (slap4Spatial realGaussian4)) := by
      rw [Fin.sum_univ_three]
      simp only [ω2B, ↓reduceIte, Fin.reduceEq, ip4_zero_right, add_zero]
      rw [show (0 : Fin 3).succ = 1 from rfl, heom01, ip4_sub_left, ip4_smul_left, hodd,
        zero_sub]
      ring
    simpa only [Pi.zero_apply, map_zero, add_zero, sub_zero, hval] using h0
  have hprB : (∑ i : Fin 3, ip4 (printedDeltaSIntegrand μ hB i) (ω2B i)) =
      (1 / (2 * μ)) * ip4 (sd4 2 (slap4Spatial realGaussian4))
        (sd4 2 (slap4Spatial realGaussian4)) := by
    rw [Fin.sum_univ_three]
    simp only [ω2B, ↓reduceIte, Fin.reduceEq, ip4_zero_right, add_zero]
    have hpi : printedDeltaSIntegrand μ hB 0 =
        -sd4 1 (sd4 3 realGaussian4) +
          (1 / (2 * μ)) • sd4 2 (slap4Spatial realGaussian4) := by
      simp only [printedDeltaSIntegrand, Fin.sum_univ_three, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, show (Fin.succ 2 : Fin 4) = 3 from rfl, hB_val, Fin.reduceEq,
        and_true, true_and, and_false, false_and, or_self, or_false, ↓reduceIte, map_zero,
        neg_zero, add_zero, zero_add, sub_zero, eps3_012, eps3_self_fst_snd,
        eps3_self_snd_trd, one_smul, smul_zero, sd4_slap4Spatial, zero_sub]
      ext x
      simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]
      ring
    have hodd := hodd_gaussian4
    rw [hpi, ip4_add_left, ip4_neg_left, ip4_smul_left, hodd, neg_zero, zero_add]
  have hnorm_ne :
      ip4 (sd4 2 (slap4Spatial realGaussian4)) (sd4 2 (slap4Spatial realGaussian4)) ≠ 0 :=
    fun hz ↦ realGaussian4_ne_zero
      (eq_zero_of_slap4Spatial_eq_zero (eq_zero_of_sd4_eq_zero 2 (eq_zero_of_ip4_self_eq_zero hz)))
  refine ⟨hsA, hdA, hprA_ne, hsB, fun hp ↦ ?_, fun hm ↦ ?_⟩
  · have heq := hdB.unique hp
    rw [hprB] at heq
    have hc : (-(1 / μ) - 1 / (2 * μ)) *
        ip4 (sd4 2 (slap4Spatial realGaussian4)) (sd4 2 (slap4Spatial realGaussian4)) = 0 := by
      linarith
    have hnz : -(1 / μ) - 1 / (2 * μ) ≠ 0 := by
      have : -(1 / μ) - 1 / (2 * μ) = -(3 / (2 * μ)) := by ring
      rw [this]
      exact neg_ne_zero.mpr (div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero hμ))
    exact hnorm_ne ((mul_eq_zero.mp hc).resolve_left hnz)
  · have heq := hdB.unique hm
    rw [hprB] at heq
    have hc : (-(1 / μ) + 1 / (2 * μ)) *
        ip4 (sd4 2 (slap4Spatial realGaussian4)) (sd4 2 (slap4Spatial realGaussian4)) = 0 := by
      linarith
    have hnz : -(1 / μ) + 1 / (2 * μ) ≠ 0 := by
      have : -(1 / μ) + 1 / (2 * μ) = -(1 / (2 * μ)) := by ring
      rw [this]
      exact neg_ne_zero.mpr (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hμ))
    exact hnorm_ne ((mul_eq_zero.mp hc).resolve_left hnz)

private lemma sd3_postcomp_ofReal (i : Fin 3) (f : 𝓢(Space3, ℝ)) :
    (sd3 i f).postcompCLM Complex.ofRealCLM = sd3 i (f.postcompCLM Complex.ofRealCLM) := by
  ext x
  simp only [SchwartzMap.postcompCLM_apply, coe_sd3_apply, PaperLib.Analysis.PDE.partialDeriv_apply]
  have hfd : fderiv ℝ (fun y : Space3 ↦ (f.postcompCLM Complex.ofRealCLM) y) x =
      Complex.ofRealCLM ∘L fderiv ℝ (f : Space3 → ℝ) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x f.differentiableAt.hasFDerivAt).fderiv
  rw [hfd, ContinuousLinearMap.comp_apply]

private lemma fourier_sd3_apply (i : Fin 3) (g : 𝓢(Space3, ℂ)) (ξ : Space3) :
    (𝓕 (sd3 i g)) ξ = (2 * Real.pi * Complex.I * (ξ i : ℂ)) * (𝓕 g) ξ := by
  have hsd : sd3 i g = ∂_{EuclideanSpace.single i (1 : ℝ)} g := by
    ext x
    rw [coe_sd3_apply]
    change PaperLib.Analysis.PDE.partialDeriv i (g : Space3 → ℂ) x = _
    rw [PaperLib.Analysis.PDE.partialDeriv_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have htg : Function.HasTemperateGrowth
      (fun x : Space3 ↦ inner ℝ x (EuclideanSpace.single i (1 : ℝ))) :=
    ((innerSL ℝ).flip (EuclideanSpace.single i (1 : ℝ))).hasTemperateGrowth
  rw [hsd, SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply htg, EuclideanSpace.inner_single_right, one_mul,
    RCLike.conj_to_real, smul_eq_mul, Complex.real_smul]
  ring

private lemma eq_zero_of_waveMix_eq_zero {μ : ℝ} (hμ : μ ≠ 0) (g : 𝓢(Space3, ℝ))
    (hw : μ ^ 2 • g + (4 : ℝ) • sd3 1 (sd3 1 g) -
      (2 : ℝ) • sd3 0 (sd3 0 g) - (2 : ℝ) • sd3 2 (sd3 2 g) = 0) : g = 0 := by
  let gc : 𝓢(Space3, ℂ) := g.postcompCLM Complex.ofRealCLM
  let q : Space3 → ℝ := fun ξ ↦ 4 * (ξ 1) ^ 2 - 2 * (ξ 0) ^ 2 - 2 * (ξ 2) ^ 2
  have hzero : ∀ ξ : Space3,
      ((μ ^ 2 - (2 * Real.pi) ^ 2 * q ξ : ℝ) : ℂ) * (𝓕 gc) ξ = 0 := fun ξ ↦ by
    have h0 : (𝓕 ((μ ^ 2 • g + (4 : ℝ) • sd3 1 (sd3 1 g) -
        (2 : ℝ) • sd3 0 (sd3 0 g) - (2 : ℝ) • sd3 2 (sd3 2 g)).postcompCLM
          Complex.ofRealCLM)) ξ = 0 := by
      rw [hw, map_zero, ← SchwartzMap.fourierTransformCLM_apply ℝ, map_zero, zero_apply]
    have h1 : (μ ^ 2 • g + (4 : ℝ) • sd3 1 (sd3 1 g) -
        (2 : ℝ) • sd3 0 (sd3 0 g) - (2 : ℝ) • sd3 2 (sd3 2 g)).postcompCLM
          Complex.ofRealCLM =
        (μ ^ 2 : ℝ) • gc + (4 : ℝ) • sd3 1 (sd3 1 gc) -
          (2 : ℝ) • sd3 0 (sd3 0 gc) - (2 : ℝ) • sd3 2 (sd3 2 gc) := by
      simp only [map_sub, map_add, map_smul, sd3_postcomp_ofReal, gc]
    rw [h1, ← SchwartzMap.fourierTransformCLM_apply ℝ, map_sub, map_sub, map_add, map_smul,
      map_smul, map_smul, map_smul] at h0
    simp only [SchwartzMap.fourierTransformCLM_apply, sub_apply, add_apply, smul_apply,
      fourier_sd3_apply, Complex.real_smul] at h0
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    rw [← h0]; dsimp only [q]; push_cast
    linear_combination -(4 * (Real.pi : ℂ) ^ 2 *
      (4 * (ξ 1 : ℂ) ^ 2 - 2 * (ξ 0 : ℂ) ^ 2 - 2 * (ξ 2 : ℂ) ^ 2) * (𝓕 gc) ξ) * hI
  have hF0 : 𝓕 gc = 0 := by
    ext ξ; change (𝓕 gc) ξ = 0
    by_cases hq : q ξ ≤ 0
    · have hnz : μ ^ 2 - (2 * Real.pi) ^ 2 * q ξ ≠ 0 := by
        have hμ2 : 0 < μ ^ 2 := sq_pos_of_ne_zero hμ
        have hnq : 0 ≤ -((2 * Real.pi) ^ 2 * q ξ) :=
          neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hq)
        linarith
      exact (mul_eq_zero.mp (hzero ξ)).resolve_left (by exact_mod_cast hnz)
    · have hq_pos : 0 < q ξ := lt_of_not_ge hq
      let t0 : ℝ := |μ| / (2 * Real.pi * Real.sqrt (q ξ))
      have hev : ∀ᶠ t : ℝ in 𝓝[>] (1 : ℝ), (𝓕 gc) (t • ξ) = 0 := by
        have ht0 : ∀ᶠ t : ℝ in 𝓝[>] (1 : ℝ), t ≠ t0 := by
          by_cases h1 : (1 : ℝ) = t0
          · filter_upwards [self_mem_nhdsWithin] with t ht; exact ne_of_gt (h1 ▸ ht)
          · exact eventually_ne_nhdsWithin h1
        filter_upwards [self_mem_nhdsWithin, ht0] with t ht hne
        have ht_pos : 0 < t := lt_trans zero_lt_one ht
        have hqt : q (t • ξ) = t ^ 2 * q ξ := by
          dsimp only [q, PiLp.smul_apply, smul_eq_mul]; ring
        have hnz : μ ^ 2 - (2 * Real.pi) ^ 2 * q (t • ξ) ≠ 0 := by
          rw [hqt]
          intro h
          apply hne
          have hsq : (2 * Real.pi * t * Real.sqrt (q ξ)) ^ 2 = |μ| ^ 2 := by
            calc
              (2 * Real.pi * t * Real.sqrt (q ξ)) ^ 2 =
                  (2 * Real.pi) ^ 2 * t ^ 2 * (Real.sqrt (q ξ)) ^ 2 := by ring
              _ = (2 * Real.pi) ^ 2 * t ^ 2 * q ξ := by rw [Real.sq_sqrt hq_pos.le]
              _ = μ ^ 2 := by linarith
              _ = |μ| ^ 2 := (sq_abs μ).symm
          rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with hl | hl
          · exact eq_div_of_mul_eq (by positivity) (by linarith)
          · have : 0 < 2 * Real.pi * t * Real.sqrt (q ξ) := by positivity
            have : 0 ≤ |μ| := abs_nonneg μ
            linarith
        exact (mul_eq_zero.mp (hzero (t • ξ))).resolve_left (by exact_mod_cast hnz)
      have htend : Filter.Tendsto (fun t : ℝ ↦ (𝓕 gc) (t • ξ)) (𝓝[>] (1 : ℝ))
          (𝓝 ((𝓕 gc) ((1 : ℝ) • ξ))) :=
        ((𝓕 gc).continuous.comp
          (continuous_id.smul continuous_const)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      rw [one_smul] at htend
      exact tendsto_nhds_unique htend
        (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hfc0 : gc = 0 := by
    have hF0' : 𝓕 gc = 𝓕 (0 : 𝓢(Space3, ℂ)) := by
      rw [hF0, ← SchwartzMap.fourierTransformCLM_apply ℝ, map_zero]
    exact (FourierPair.fourierInv_fourier_eq gc).symm.trans
      ((congr_arg 𝓕⁻ hF0').trans (FourierPair.fourierInv_fourier_eq 0))
  ext x
  exact Complex.ofReal_eq_zero.mp
    (by simpa [gc] using congr_arg (fun u : 𝓢(Space3, ℂ) ↦ u x) hfc0)

private lemma greenNumerator_sub_neg (μ : ℝ) (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    greenNumerator μ f i j - greenNumerator (-μ) f i j =
      let sMu : 𝓢(Space3, ℝ) →L[ℝ] 𝓢(Space3, ℝ) :=
        slap3 + (μ ^ 2) • ContinuousLinearMap.id ℝ 𝓢(Space3, ℝ)
      (μ ^ 3 / 8) • ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
        ((eps3 i k m * eta3 j l + eps3 j k m * eta3 i l +
          eps3 i l m * eta3 j k + eps3 j l m * eta3 i k) • sMu (sd3 m (f k l)) +
         (3 : ℝ) •
           (eps3 i k m • sd3 j (sd3 l (sd3 m (f k l))) +
            eps3 j k m • sd3 i (sd3 l (sd3 m (f k l))) +
            eps3 i l m • sd3 j (sd3 k (sd3 m (f k l))) +
            eps3 j l m • sd3 i (sd3 k (sd3 m (f k l))))) := by
  let sMu : 𝓢(Space3, ℝ) →L[ℝ] 𝓢(Space3, ℝ) :=
    slap3 + (μ ^ 2) • ContinuousLinearMap.id ℝ 𝓢(Space3, ℝ)
  let oddTerm (k l : Fin 3) : 𝓢(Space3, ℝ) := ∑ m : Fin 3,
    ((eps3 i k m * eta3 j l + eps3 j k m * eta3 i l +
      eps3 i l m * eta3 j k + eps3 j l m * eta3 i k) • sMu (sd3 m (f k l)) +
     (3 : ℝ) •
       (eps3 i k m • sd3 j (sd3 l (sd3 m (f k l))) +
        eps3 j k m • sd3 i (sd3 l (sd3 m (f k l))) +
        eps3 i l m • sd3 j (sd3 k (sd3 m (f k l))) +
        eps3 j l m • sd3 i (sd3 k (sd3 m (f k l)))))
  have h4 : (-μ) ^ 4 = μ ^ 4 := by ring
  have hxi : xiOp (-μ) ((1 / 4 : ℝ) • (f i j + f j i - tensorTracePart f i j)) =
      xiOp μ ((1 / 4 : ℝ) • (f i j + f j i - tensorTracePart f i j)) := by
    simp only [xiOp_apply, neg_sq, h4]
  have hsub : greenNumerator μ f i j - greenNumerator (-μ) f i j =
      (μ ^ 2 / 4) • ∑ k : Fin 3, ∑ l : Fin 3,
        ((μ / 4) • oddTerm k l - (-μ / 4) • oddTerm k l) := by
    simp only [greenNumerator_def, hxi, neg_sq]
    change _ + (μ ^ 2 / 4) • ∑ k : Fin 3, ∑ l : Fin 3, (_ + (μ / 4) • oddTerm k l) -
        (_ + (μ ^ 2 / 4) • ∑ k : Fin 3, ∑ l : Fin 3, (_ + (-μ / 4) • oddTerm k l)) = _
    rw [add_sub_add_left_eq_sub, ← smul_sub]
    congr 1
    simp_rw [← Finset.sum_sub_distrib, add_sub_add_left_eq_sub]
  rw [hsub]
  have hterm (k l : Fin 3) :
      (μ / 4) • oddTerm k l - (-μ / 4) • oddTerm k l = (μ / 2) • oddTerm k l := by
    rw [← sub_smul]; congr 1; ring
  simp_rw [hterm, ← Finset.smul_sum]
  rw [smul_smul, show μ ^ 2 / 4 * (μ / 2) = μ ^ 3 / 8 by ring]

/-- Erratum 8 (`arXiv:2301.00787v1`, eq. `(42)`/`\eqref{GB3}`, lines 256-267): the printed formula
for `{h_{ij}, K_{kl}}^{**}` carries `+μ/4` on its Levi-Civita `∂_m` terms (`greenNumerator μ`),
inverting the `+1/(2μ)` expression printed in `\eqref{(H4,H8)}` rather than the true Stage-I
bracket `stage2BracketOp (-μ)` (`greenNumerator (-μ)`). For every `μ ≠ 0`, `greenNumerator μ`
disagrees with `greenNumerator (-μ)` and fails `Stage2BracketHolds μ`. -/
theorem erratum8_printed_gb3_false {μ : ℝ} (hμ : μ ≠ 0) :
    let f := symKron3 1 2 realGaussian3
    let φ := greenNumerator μ f 0 1 - greenNumerator (-μ) f 0 1
    greenNumerator μ f 0 1 ≠ greenNumerator (-μ) f 0 1 ∧
      Stage2BracketHolds μ (gradSmearH 0 1 (xiOp μ φ)) (gradSmearK 1 2 realGaussian3)
        (∑ i, ∑ j, ip3 (symKron3 0 1 φ i j) (greenNumerator (-μ) f i j)) ∧
      ¬ Stage2BracketHolds μ (gradSmearH 0 1 (xiOp μ φ)) (gradSmearK 1 2 realGaussian3)
        (∑ i, ∑ j, ip3 (symKron3 0 1 φ i j) (greenNumerator μ f i j)) := by
  intro f φ
  let w : 𝓢(Space3, ℝ) :=
    μ ^ 2 • realGaussian3 + (4 : ℝ) • sd3 1 (sd3 1 realGaussian3) -
      (2 : ℝ) • sd3 0 (sd3 0 realGaussian3) - (2 : ℝ) • sd3 2 (sd3 2 realGaussian3)
  have hf_val (k l : Fin 3) :
      f k l = if (k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 1) then (1 / 2 : ℝ) • realGaussian3 else 0 := by
    fin_cases k <;> fin_cases l <;> simp [f, symKron3_def]
  have h221 : sd3 2 (sd3 2 (sd3 1 realGaussian3)) = sd3 1 (sd3 2 (sd3 2 realGaussian3)) := by
    rw [sd3_comm 2 1 realGaussian3, sd3_comm 2 1 (sd3 2 realGaussian3)]
  have hdiff : φ = -(μ ^ 3 / 8) • sd3 1 w := by
    rw [show φ = greenNumerator μ f 0 1 - greenNumerator (-μ) f 0 1 from rfl,
      greenNumerator_sub_neg]
    simp only [Fin.sum_univ_three, hf_val, Fin.reduceEq, and_true, and_false, or_self, or_false,
      false_or, ↓reduceIte, map_zero, smul_zero, add_zero, zero_add, eta3_def, eps3_self_fst_snd,
      eps3_self_fst_trd, eps3_self_snd_trd, eps3_012, eps3_021, eps3_120, eps3_102]
    simp only [map_smul, add_apply, smul_apply, ContinuousLinearMap.id_apply, slap3_eq_sum_sd3,
      Fin.sum_univ_three, sd3_comm 0 1, h221]
    ext x
    simp only [w, map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  have hw_ne : w ≠ 0 :=
    fun hw0 ↦ realGaussian3_ne_zero (eq_zero_of_waveMix_eq_zero hμ realGaussian3 hw0)
  have hφ_ne : φ ≠ 0 := by
    intro hφ0
    rw [hφ0] at hdiff
    have hc : -(μ ^ 3 / 8) ≠ 0 := neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 3 hμ) (by norm_num))
    have hsd : sd3 1 w = 0 := (smul_eq_zero_iff_right hc).mp hdiff.symm
    exact hw_ne (eq_zero_of_sd3_eq_zero 1 hsd)
  have hrep := stage2_pb_h_K_xi μ 0 1 1 2 φ realGaussian3
  refine ⟨sub_ne_zero.mp hφ_ne, hrep, fun hpr ↦ ?_⟩
  have heq := stage2BracketHolds_unique hμ hrep hpr
  rw [sum_ip3_symKron3_symm 0 1 φ (greenNumerator_symm (-μ) f),
    sum_ip3_symKron3_symm 0 1 φ (greenNumerator_symm μ f)] at heq
  have hip0 : ip3 φ φ = 0 := by
    change ip3 φ (greenNumerator μ f 0 1 - greenNumerator (-μ) f 0 1) = 0
    rw [ip3_sub_right, ← heq, sub_self]
  exact hφ_ne (eq_zero_of_ip3_self_eq_zero hip0)

end SourceErrataCounterexamples

end

end Papers.arxiv_2301_00787

end
