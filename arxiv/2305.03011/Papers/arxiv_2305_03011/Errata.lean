module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cansu Özdemir, Ilmar Gahramanov, "Algebraic
   Structures Behind the Yang-Baxterization Process", arXiv:2305.03011 (v1),
   https://arxiv.org/abs/2305.03011v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03011.VertexModel
public import Papers.arxiv_2305_03011.NCBAlgebras
public import Papers.arxiv_2305_03011.YangBaxterizationThree
public import Papers.arxiv_2305_03011.RationalExample

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Literal Source Discrepancies (`arXiv:2305.03011v1`)

Explicit standard-Lean-axioms counterexamples falsifying the literal typographical and
algebraic discrepancies catalogued in `Papers/arxiv_2305_03011/README.md`
(`## Formalization Notes`).

## Main declarations

* `Papers.arxiv_2305_03011.errataSixVertexS`,
  `Papers.arxiv_2305_03011.errataSixVertexS_joint_properties`,
  `Papers.arxiv_2305_03011.crossing_r_collapse_counterexample`: refutes the literal claim at
  `main.tex:510-521` (omitted `F(λ+u)F(λ-u) = 1` normalization hypothesis and invalid `r`-ratio
  collapse at `main.tex:519`).
* `Papers.arxiv_2305_03011.temperleyLieb_adj_typo_counterexample`,
  `Papers.arxiv_2305_03011.fourByFourT_adj_typo_counterexample`: refutes the index typo
  $E_i E_{i\pm 1} E_i = E_{i\pm 1}$ at `main.tex:1183`.
* `Papers.arxiv_2305_03011.bmwPlus_rescaling_m_counterexample`,
  `Papers.arxiv_2305_03011.bmwPrime_ansatz_counterexample`: refutes `m = (λ₁ + λ₂) k` at
  `main.tex:1858-1860` and the repeated-`B` ansatz $\check{R}(u) = I + G(u)B + H(u)E + F(u)B$
  at `main.tex:1868`.
* `Papers.arxiv_2305_03011.cayley_even_sign_counterexample`,
  `Papers.arxiv_2305_03011.cayley_dropped_delta_counterexample`,
  `Papers.arxiv_2305_03011.tl_y_eq_missing_one_counterexample`,
  `Papers.arxiv_2305_03011.delta_inv_sq_swap_counterexample`,
  `Papers.arxiv_2305_03011.fourByFourT_sqrt_q_counterexample`: refutes the five literal
  slips in Section 4.5 (`main.tex:1898, 1900, 1921, 1923, 1959`).
* `Papers.arxiv_2305_03011.fourCB_pic2_braid_absorb_label_counterexample`,
  `Papers.arxiv_2305_03011.fourCB_pic2_pic3_curl_sign_counterexamples`: refutes all seven
  literal diagram-label errors in Appendix 6.1 Pictures 2 and 3 (`main.tex:3038, 3068, 3519,
  3525, 3543, 3549, 3559`).
-/

public section

namespace Papers.arxiv_2305_03011

open EllipticDynamicalRMatrix TauCeti
open scoped BigOperators Matrix

/-! ### 1. Vertex crossing symmetry, second inversion, and `r`-factor collapse (`L510-521`) -/

section VertexErrata

/-- Gauge-rescaled six-vertex Boltzmann weight $S^{ik}_{jl}(u) = e^u S_{\mathrm{6v},jl}^{ik}(u)$
on $\mathrm{Fin}\,2$, satisfying crossing symmetry with $F(u) = e^{2u - 1}$ (`F(u)F(1-u) = 1`),
first inversion with $\rho(u) = 1 - u$, YBE, initial condition, CPT, and charge conservation,
while violating second inversion with the same $\rho$ because $F(1+u)F(1-u) = e^2 \neq 1$. -/
noncomputable def errataSixVertexS (i k j l : Fin 2) (u : ℝ) : ℝ :=
  Real.exp u * sixVertexS i k j l u

theorem errataSixVertexS_def (i k j l : Fin 2) (u : ℝ) :
    errataSixVertexS i k j l u = Real.exp u * sixVertexS i k j l u := (rfl)

@[simp]
theorem errataSixVertexS_apply (i k j l : Fin 2) (u : ℝ) :
    errataSixVertexS i k j l u = Real.exp u * sixVertexS i k j l u := (rfl)

private theorem vertexCheckR_errataSixVertexS (u : ℝ) :
    vertexCheckR errataSixVertexS u = Real.exp u • vertexCheckR sixVertexS u := by
  ext ⟨p, m⟩ ⟨k, l⟩
  simp [vertexCheckR_apply, errataSixVertexS_apply]

/-- Counterexample to the literal claim at `main.tex:510-521`: `errataSixVertexS` satisfies
the vertex Yang-Baxter equation, initial condition, first inversion (unitarity), crossing
symmetry with $F(u) F(\lambda - u) = 1$, C/P/T invariance, and charge conservation, yet fails
the second inversion relation with the same normalization $\rho(u) = 1 - u$ because
$F(\lambda + u) F(\lambda - u) = e^2 \neq 1$ was omitted from the derivation. -/
theorem errataSixVertexS_joint_properties :
    let r : Fin 2 → ℝ := fun _ ↦ 1
    let sr : Fin 2 → ℝ := fun _ ↦ 1
    let F : ℝ → ℝ := fun u ↦ Real.exp (2 * u - 1)
    let bar : Fin 2 → Fin 2 := fun x ↦ 1 - x
    let lam : ℝ := 1
    let ρ : ℝ → ℝ := fun u ↦ 1 - u
    SatisfiesVertexYBE errataSixVertexS ∧
      HasVertexInitialCondition errataSixVertexS (1 : ℝ) ∧
      SatisfiesVertexFirstInversion errataSixVertexS ρ ∧
      HasCrossingSymmetry errataSixVertexS r sr F bar lam ∧
      (∀ u : ℝ, F u * F (lam - u) = 1) ∧
      HasCInvariance errataSixVertexS bar ∧
      HasPInvariance errataSixVertexS ∧
      HasTInvariance errataSixVertexS ∧
      HasChargeConservation errataSixVertexS ∧
      ¬ SatisfiesVertexSecondInversion errataSixVertexS r lam ρ := by
  intro r sr F bar lam ρ
  have hybe : SatisfiesVertexYBE errataSixVertexS := by
    rw [satisfiesVertexYBE_iff_braidYBE]
    have h1 := (satisfiesVertexYBE_iff_braidYBE (sixVertexS (K := ℝ))).mp sixVertexS_vertexYBE
    simpa only [← vertexCheckR_errataSixVertexS] using braidYBE_smul_norm Real.exp h1
  have hinit : HasVertexInitialCondition errataSixVertexS (1 : ℝ) := by
    rw [hasVertexInitialCondition_iff]
    intro i k j l
    have h0 := (hasVertexInitialCondition_iff (sixVertexS (K := ℝ)) 1).mp
      sixVertexS_initialCondition i k j l
    simp only [errataSixVertexS_apply, Real.exp_zero, one_mul, h0]
  have hfirst : SatisfiesVertexFirstInversion errataSixVertexS ρ := by
    rw [satisfiesVertexFirstInversion_iff]
    intro u i j k l
    have h1 := (satisfiesVertexFirstInversion_iff (sixVertexS (K := ℝ)) ρ).mp
      sixVertexS_firstInversion u i j k l
    calc
      ∑ p : Fin 2, ∑ q : Fin 2,
          errataSixVertexS q l p k (-u) * errataSixVertexS i p j q u
        = ∑ p : Fin 2, ∑ q : Fin 2,
            (Real.exp (-u) * Real.exp u) *
              (sixVertexS q l p k (-u) * sixVertexS i p j q u) := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [errataSixVertexS_apply]; ring
      _ = ∑ p : Fin 2, ∑ q : Fin 2, sixVertexS q l p k (-u) * sixVertexS i p j q u := by
          simp only [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = if i = k ∧ j = l then ρ u * ρ (-u) else 0 := h1
  have hcross : HasCrossingSymmetry errataSixVertexS r sr F bar lam := by
    rw [hasCrossingSymmetry_iff]
    refine ⟨fun _ ↦ one_ne_zero, fun _ ↦ one_pow 2, fun u i k j l ↦ ?_⟩
    have hcs := ((hasCrossingSymmetry_iff (sixVertexS (K := ℝ))
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) bar 1).mp
      (sixVertexS_crossingSymmetry (K := ℝ))).2.2 u i k j l
    have hexp : Real.exp u = F u * Real.exp (lam - u) := by
      dsimp only [F, lam]
      rw [← Real.exp_add]
      congr 1; ring
    calc
      errataSixVertexS i k j l u
        = Real.exp u * sixVertexS i k j l u := (rfl)
      _ = (F u * Real.exp (lam - u)) *
            (1 * 1 / (1 * 1) * 1 * sixVertexS j l (bar k) (bar i) (1 - u)) := by
          rw [hexp, hcs]
      _ = (sr i * sr l / (sr j * sr k)) * F u *
            errataSixVertexS j l (bar k) (bar i) (lam - u) := by
          simp only [sr, lam, errataSixVertexS_apply, mul_one, div_one, one_mul]
          ring
  have hF : ∀ u : ℝ, F u * F (lam - u) = 1 := fun u ↦ by
    dsimp only [F, lam]
    rw [← Real.exp_add, show (2 * u - 1) + (2 * (1 - u) - 1) = 0 by ring, Real.exp_zero]
  have hc : HasCInvariance errataSixVertexS bar := by
    rw [hasCInvariance_iff]; intro u i k j l
    simp only [errataSixVertexS_apply]
    rw [(hasCInvariance_iff (sixVertexS (K := ℝ)) bar).mp sixVertexS_cInvariance u i k j l]
  have hp : HasPInvariance errataSixVertexS := by
    rw [hasPInvariance_iff]; intro u i k j l
    simp only [errataSixVertexS_apply]
    rw [(hasPInvariance_iff (sixVertexS (K := ℝ))).mp sixVertexS_pInvariance u i k j l]
  have ht : HasTInvariance errataSixVertexS := by
    rw [hasTInvariance_iff]; intro u i k j l
    simp only [errataSixVertexS_apply]
    rw [(hasTInvariance_iff (sixVertexS (K := ℝ))).mp sixVertexS_tInvariance u i k j l]
  have hq : HasChargeConservation errataSixVertexS := by
    rw [hasChargeConservation_iff]; intro u i k j l hne
    simp only [errataSixVertexS_apply,
      (hasChargeConservation_iff (sixVertexS (K := ℝ))).mp sixVertexS_chargeConservation u i k j l
        hne,
      mul_zero]
  refine ⟨hybe, hinit, hfirst, hcross, hF, hc, hp, ht, hq, ?_⟩
  intro hsec
  have h0 := ((satisfiesVertexSecondInversion_iff errataSixVertexS r lam ρ).mp
    hsec).2 0 0 0 0 0
  have hsix := ((satisfiesVertexSecondInversion_iff (sixVertexS (K := ℝ))
    (fun _ ↦ 1) 1 ρ).mp (sixVertexS_secondInversion (K := ℝ))).2 0 0 0 0 0
  have hlhs :
      (∑ p : Fin 2, ∑ q : Fin 2,
          errataSixVertexS 0 p q 0 (lam + 0) * errataSixVertexS 0 q p 0 (lam - 0) *
            (r q * r p / (r 0 * r 0))) = Real.exp 2 := by
    calc
      (∑ p : Fin 2, ∑ q : Fin 2,
          errataSixVertexS 0 p q 0 (lam + 0) * errataSixVertexS 0 q p 0 (lam - 0) *
            (r q * r p / (r 0 * r 0)))
        = Real.exp 2 * (∑ p : Fin 2, ∑ q : Fin 2,
            sixVertexS (K := ℝ) 0 p q 0 (1 + 0) *
              sixVertexS (K := ℝ) 0 q p 0 (1 - 0) * 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [errataSixVertexS_apply, r, lam, add_zero, sub_zero, mul_one, div_one]
          rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by
            rw [← Real.exp_add]; congr 1; norm_num]
          ring
      _ = Real.exp 2 := by
          have hsix1 :
              (∑ p : Fin 2, ∑ q : Fin 2,
                sixVertexS (K := ℝ) 0 p q 0 (1 + 0) *
                  sixVertexS (K := ℝ) 0 q p 0 (1 - 0) * 1) = 1 := by
            simp only [mul_one, div_one, true_and, ↓reduceIte, ρ, sub_zero, neg_zero] at hsix
            simpa only [sub_zero, mul_one] using hsix
          rw [hsix1, mul_one]
  rw [hlhs] at h0
  simp only [ρ, sub_zero, neg_zero, mul_one, true_and, ↓reduceIte] at h0
  have hgt : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  linarith

/-- Explicit counterexample to the algebraic `r`-ratio collapse at `main.tex:516-519`, which
replaces $[r(k) r(l) / (r(p) r(q))]^{1/2} [r(j) r(i) / (r(p) r(q))]^{1/2}$ with
$r(k) r(j) / (r(p) r(q))$ on general $(i, k, j, l)$ indices. -/
theorem crossing_r_collapse_counterexample :
    let r : Fin 2 → ℝ := ![1, 2]
    (∀ x, 0 < r x) ∧
      Real.sqrt (r 0 * r 0 / (r 0 * r 0)) * Real.sqrt (r 1 * r 0 / (r 0 * r 0)) ≠
        r 0 * r 1 / (r 0 * r 0) ∧
      Real.sqrt (r 0 * r 0 / (r 0 * r 0)) * Real.sqrt (r 1 * r 0 / (r 0 * r 0)) *
          (r 0 * r 0 / (r 1 * r 0)) ≠ 1 := by
  intro r
  refine ⟨fun x ↦ by fin_cases x <;> norm_num [r], ?_, ?_⟩
  · simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    intro h
    have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  · simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    intro h
    have h1 : Real.sqrt 2 = 2 := by linarith
    have hsq := congrArg (· ^ 2) h1
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

end VertexErrata

/-! ### 2. Temperley--Lieb index typo (`main.tex:1183`) -/

section TemperleyLiebErrata

/-- Refutation of the `main.tex:1183` typographical error $E_i E_{i \pm 1} E_i = E_{i \pm 1}$ on
the canonical Temperley--Lieb algebra `TauCeti.TemperleyLieb ℚ (-2) 3` (verified via pushforward
along `fourByFourT_tl`), alongside direct `fourByFourT` verification. -/
theorem temperleyLieb_adj_typo_counterexample :
    TemperleyLieb.e (R := ℚ) (n := 3) (-2 : ℚ) 0 *
        TemperleyLieb.e (R := ℚ) (n := 3) (-2 : ℚ) 1 *
        TemperleyLieb.e (R := ℚ) (n := 3) (-2 : ℚ) 0 ≠
      TemperleyLieb.e (R := ℚ) (n := 3) (-2 : ℚ) 1 := by
  intro h
  have h0 :
      algebraHomOfTLRelations (fourByFourT_tl (K := ℚ)) (TemperleyLieb.e (-2 : ℚ) 0) =
        embed12 (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ) := by
    simp
  have h1 :
      algebraHomOfTLRelations (fourByFourT_tl (K := ℚ)) (TemperleyLieb.e (-2 : ℚ) 1) =
        embed23 (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ) := by
    simp
  have hφ := congrArg (algebraHomOfTLRelations (fourByFourT_tl (K := ℚ))) h
  simp only [map_mul, h0, h1, fourByFourT_tl_12_23_12] at hφ
  exact fourByFourT_embed12_ne_embed23 (K := ℚ) hφ

theorem fourByFourT_adj_typo_counterexample :
    embed12 (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ) *
        embed23 (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ) *
        embed12 (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ) ≠
      embed23 (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ) := by
  rw [fourByFourT_tl_12_23_12]
  exact fourByFourT_embed12_ne_embed23 (K := ℚ)

end TemperleyLiebErrata

/-! ### 3. `n = 3` Yang-Baxterization rescaling and ansatz errata (`main.tex:1858-1868`) -/

section ThreeEigenvalueErrata

/-- Explicit counterexample to `m = (λ₁ + λ₂) k` at `main.tex:1858-1860`: for `k = 2`,
`λ₁ = 1, λ₂ = 4, λ₃ = 1` (`k^2 = λ₁ λ₂`), `l = k / λ₃ = 2`, and `B = 4 : ℚˣ` satisfying the
cubic relation (`L1856`), the paper's `mPaper = (λ₁ + λ₂) k = 10` falsifies `L1860` (`G = k⁻¹ B`),
whereas the repaired `m = (λ₁ + λ₂) / k = 5 / 2` satisfies `L1860` by
`cubic_rescaled_to_bmwPlus`. -/
theorem bmwPlus_rescaling_m_counterexample :
    let lam₁ : ℚ := 1
    let lam₂ : ℚ := 4
    let lam₃ : ℚ := 1
    let k : ℚ := 2
    let l : ℚ := k / lam₃
    let mPaper : ℚ := (lam₁ + lam₂) * k
    let mRepaired : ℚ := (lam₁ + lam₂) / k
    let B : ℚˣ := Units.mk0 4 (by norm_num)
    let G : ℚ := k⁻¹ • (B : ℚ)
    let GInv : ℚ := k • (((B⁻¹ : ℚˣ) : ℚ))
    k ^ 2 = lam₁ * lam₂ ∧
      ((B : ℚ) - lam₁) * ((B : ℚ) - lam₂) * ((B : ℚ) - lam₃) = 0 ∧
      G ^ 2 = (mRepaired + l⁻¹) • G - (mRepaired * l⁻¹ + 1) • (1 : ℚ) + l⁻¹ • GInv ∧
      G ^ 2 ≠ (mPaper + l⁻¹) • G - (mPaper * l⁻¹ + 1) • (1 : ℚ) + l⁻¹ • GInv := by
  intro lam₁ lam₂ lam₃ k l mPaper mRepaired B G GInv
  have hk2 : k ^ 2 = lam₁ * lam₂ := by norm_num [k, lam₁, lam₂]
  have hcub : ((B : ℚ) - lam₁) * ((B : ℚ) - lam₂) * ((B : ℚ) - lam₃) = 0 := by
    norm_num [B, lam₁, lam₂, lam₃]
  have hrep := (cubic_rescaled_to_bmwPlus (k := k) (lam₁ := lam₁) (lam₂ := lam₂)
    (lam₃ := lam₃) (by norm_num [k]) hk2 (by norm_num [lam₃]) (by norm_num [lam₁, lam₂]) B).2.1
  have hBinv : ((B : ℚ) ^ 2 =
      (lam₁ + lam₂ + lam₃) • (B : ℚ) - (lam₁ * lam₂ + lam₁ * lam₃ + lam₂ * lam₃) • (1 : ℚ) +
        (lam₁ * lam₂ * lam₃) • (((B⁻¹ : ℚˣ) : ℚ))) := by
    norm_num [B, lam₁, lam₂, lam₃]
  refine ⟨hk2, hcub, hrep.mp hBinv, ?_⟩
  norm_num [B, G, GInv, k, l, mPaper, lam₁, lam₂, lam₃]

/-- Explicit counterexample to the repeated-$B$ ansatz $\check{R}(u) = I + G(u) B + H(u) E +
F(u) B$ at `main.tex:1868`: on the `3×3` $\mathrm{BMW}'$ witness (`bmwPrime3x3_isBMWPrime`), where
`1, bmwPrimeG1, bmwPrimeE1` are linearly independent (`bmwPrime3x3_linearIndependent`), Li's
operator `baxterizedThree ![2, -1/2, 1/3] y bmwPrimeG1 bmwPrimeG1⁻¹` for the multiplicative
spectral function `y = 0` (`y = fun _ ↦ 0`) equals `bmwPrimeG1`, which cannot equal
`c • (1 + g • B + h • bmwPrimeE1 + f • B)` for any `B = k • bmwPrimeG1` and any scalars
`c, g, h, f : ℚ` (nor can `baxterizedThree` at `y = 3/2`, which equals `(3/4) • bmwPrimeE1`). -/
theorem bmwPrime_ansatz_counterexample (k : ℚ) :
    let B : Matrix (Fin 3) (Fin 3) ℚ := k • bmwPrimeG1
    let G1Inv : Matrix (Fin 3) (Fin 3) ℚ := ((bmwPrimeG1Unit⁻¹ : _) : Matrix (Fin 3) (Fin 3) ℚ)
    (∀ c g h f : ℚ,
      baxterizedThree ![2, -1 / 2, 1 / 3] (fun _ ↦ (0 : ℚ)) bmwPrimeG1 G1Inv 0 ≠
        c • (1 + g • B + h • bmwPrimeE1 + f • B)) ∧
    (∀ c g h f : ℚ,
      baxterizedThree ![2, -1 / 2, 1 / 3] (fun _ ↦ (3 / 2 : ℚ)) bmwPrimeG1 G1Inv 0 ≠
        c • (1 + g • B + h • bmwPrimeE1 + f • B)) := by
  intro B G1Inv
  have hli := Fintype.linearIndependent_iff.mp bmwPrime3x3_linearIndependent
  have hb0 :
      baxterizedThree ![2, -1 / 2, 1 / 3] (fun _ ↦ (0 : ℚ)) bmwPrimeG1 G1Inv 0 = bmwPrimeG1 := by
    simp [baxterizedThree_apply]
  have hb32 :
      baxterizedThree ![2, -1 / 2, 1 / 3] (fun _ ↦ (3 / 2 : ℚ)) bmwPrimeG1 G1Inv 0 =
        (3 / 4 : ℚ) • bmwPrimeE1 := by
    have hsk0 := (isBMWPrimeGenerators_iff.mp bmwPrime3x3_isBMWPrime).skein 0
    simp only [bmwPrimeGUnit_def, bmwPrimeE_def, Matrix.cons_val_zero] at hsk0
    have hsk := baxterizedThree_eq_of_skein (ε := (1 : ℚ)) (mParam := (3 / 2 : ℚ))
      (l := bmwPrimeL) (G := bmwPrimeG1Unit) (E := bmwPrimeE1) (by norm_num) hsk0
      (k1 := (2 : ℚ)) (k2 := (-1 / 2 : ℚ)) (by norm_num) (by norm_num) (fun _ ↦ (3 / 2 : ℚ)) 0
    have hl : ((bmwPrimeL⁻¹ : ℚˣ) : ℚ) = 1 / 3 := coe_bmwPrimeL_inv
    rw [coe_bmwPrimeG1Unit] at hsk
    change baxterizedThree ![2, -1 / 2, ((bmwPrimeL⁻¹ : ℚˣ) : ℚ)] (fun _ ↦ (3 / 2 : ℚ))
        bmwPrimeG1 G1Inv 0 = _ at hsk
    rw [hl] at hsk
    rw [hsk]
    norm_num [smul_smul]
  constructor
  · intro c g h f heq
    rw [hb0] at heq
    have hcomb :
        (c : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) +
          (c * (g + f) * k - 1) • bmwPrimeG1 + (c * h) • bmwPrimeE1 = 0 := by
      have h1 :
          c • (1 + g • (k • bmwPrimeG1) + h • bmwPrimeE1 + f • (k • bmwPrimeG1)) -
            bmwPrimeG1 = 0 := by
        rw [← heq, sub_self]
      rw [← h1]
      simp only [smul_add, smul_smul]
      module
    have hsum :
        ∑ i : Fin 3, ![c, c * (g + f) * k - 1, c * h] i • ![1, bmwPrimeG1, bmwPrimeE1] i = 0 := by
      simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        add_assoc] using hcomb
    have hc0 := hli ![c, c * (g + f) * k - 1, c * h] hsum 0
    have hc1 := hli ![c, c * (g + f) * k - 1, c * h] hsum 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
    rw [hc0] at hc1
    norm_num at hc1
  · intro c g h f heq
    rw [hb32] at heq
    have hcomb :
        (c : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) +
          (c * (g + f) * k) • bmwPrimeG1 + (c * h - 3 / 4) • bmwPrimeE1 = 0 := by
      have h1 :
          c • (1 + g • (k • bmwPrimeG1) + h • bmwPrimeE1 + f • (k • bmwPrimeG1)) -
            (3 / 4 : ℚ) • bmwPrimeE1 = 0 := by
        rw [← heq, sub_self]
      rw [← h1]
      simp only [smul_add, smul_smul]
      module
    have hsum :
        ∑ i : Fin 3, ![c, c * (g + f) * k, c * h - 3 / 4] i •
          ![1, bmwPrimeG1, bmwPrimeE1] i = 0 := by
      simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        add_assoc] using hcomb
    have hc0 := hli ![c, c * (g + f) * k, c * h - 3 / 4] hsum 0
    have hc2 := hli ![c, c * (g + f) * k, c * h - 3 / 4] hsum 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val] at hc0 hc2
    rw [hc0] at hc2
    norm_num at hc2

end ThreeEigenvalueErrata

/-! ### 4. Section 4.5 Temperley--Lieb rational ansatz and `4×4` typos (`L1898-1959`) -/

section RationalSectionErrata

/-- Counterexample to the sign error $z(-u) = z(u)$ at `main.tex:1898`: for $\delta = -2$,
$f(x) = -x / (5 - x)$, and $u = 2$, $f$ satisfies the unitarity equation `L1896`, yet
$z(u) = -2/5 \neq 2/5 = z(-u)$ (`cayleyOdd_of_unitarity` repairs this to $z(-u) = -z(u)$). -/
theorem cayley_even_sign_counterexample :
    let δ : ℚ := -2
    let f : ℚ → ℚ := fun x ↦ -(x / (5 - x))
    let u : ℚ := 2
    f u + f (-u) + δ * f u * f (-u) = 0 ∧
      1 + (δ / 2) * f u ≠ 0 ∧ 1 + (δ / 2) * f (-u) ≠ 0 ∧
      f (-u) / (1 + (δ / 2) * f (-u)) ≠ f u / (1 + (δ / 2) * f u) := by
  intro δ f u
  refine ⟨by norm_num [δ, f, u], by norm_num [δ, f, u], by norm_num [δ, f, u],
    by norm_num [δ, f, u]⟩

/-- Counterexample to the dropped $\delta/2$ factor in $\frac{f(u)}{1 + f(u)} = \frac{2}{\delta}
y(u)$ at `main.tex:1900`: for $\delta = 4$ and $y = 1/2$, `L1902` gives $f = 1/2$, which satisfies
repaired `L1900` ($\frac{f}{1 + (\delta/2)f} = \frac{1}{4} = \frac{2}{\delta} y$) but fails
literal `L1900` ($\frac{1/2}{1 + 1/2} = \frac{1}{3} \neq \frac{1}{4}$). -/
theorem cayley_dropped_delta_counterexample :
    let δ : ℚ := 4
    let y : ℚ → ℚ := fun _ ↦ 1 / 2
    let f : ℚ → ℚ := fun x ↦ (2 / δ) * (y x / (1 - y x))
    let u : ℚ := 0
    1 - y u ≠ 0 ∧ 1 + f u ≠ 0 ∧
      f u / (1 + (δ / 2) * f u) = (2 / δ) * y u ∧
      f u / (1 + f u) ≠ (2 / δ) * y u := by
  intro δ y f u
  refine ⟨by norm_num [y, u], by norm_num [f, δ, y, u], by norm_num [f, δ, y, u],
    by norm_num [f, δ, y, u]⟩

/-- Counterexample to the missing `1 +` inside brackets in `main.tex:1921`: for $\delta = 2$,
$y(x) = x$, $f(x) = x / (1 - x)$, $u = 1/5$, and $v = 2/5$, both the $f$-equation `L1917` and
repaired `L1921` (`tlAddAnsatz_ybe_in_y`) hold, whereas literal `L1921` evaluates to $3/5 \neq 0$.
-/
theorem tl_y_eq_missing_one_counterexample :
    let δ : ℚ := 2
    let y : ℚ → ℚ := fun x ↦ x
    let f : ℚ → ℚ := fun x ↦ (2 / δ) * (y x / (1 - y x))
    let u : ℚ := 1 / 5
    let v : ℚ := 2 / 5
    1 - y u ≠ 0 ∧ 1 - y v ≠ 0 ∧ 1 - y (u + v) ≠ 0 ∧
      f u + f v + δ * f u * f v + f u * f (u + v) * f v - f (u + v) = 0 ∧
      y u + y v - y (u + v) * (1 + (1 - 4 / δ ^ 2) * y u * y v) = 0 ∧
      y u + y v - y (u + v) * ((1 - 4 / δ ^ 2) * y u * y v) ≠ 0 := by
  intro δ y f u v
  refine ⟨by norm_num [y, u], by norm_num [y, v], by norm_num [y, u, v],
    by norm_num [f, δ, y, u, v], by norm_num [δ, y, u, v], by norm_num [δ, y, u, v]⟩

/-- Algebraic inequality between `1 - 4 / δ ^ 2` (`main.tex:1921`) and `1 - δ ^ 2 / 4`
(`main.tex:1923`) whenever `δ ≠ 0` and `δ ^ 2 ≠ 4` (witnessed at `δ = 1`). -/
theorem delta_inv_sq_swap_counterexample :
    (∀ δ : ℚ, δ ≠ 0 → δ ^ 2 ≠ 4 → 1 - 4 / δ ^ 2 ≠ 1 - δ ^ 2 / 4) ∧
      (1 - 4 / (1 : ℚ) ^ 2 ≠ 1 - (1 : ℚ) ^ 2 / 4) := by
  refine ⟨fun δ h0 h4 heq ↦ ?_, by norm_num⟩
  have h1 : (4 / δ ^ 2 - δ ^ 2 / 4 : ℚ) = 0 := by linarith
  have h2 : (16 - (δ ^ 2) ^ 2 : ℚ) = 0 := by
    have h0' : δ ^ 2 ≠ 0 := pow_ne_zero 2 h0
    field_simp [h0'] at h1
    linarith
  have hfac : (4 - δ ^ 2) * (4 + δ ^ 2) = (0 : ℚ) := by linarith
  rcases mul_eq_zero.mp hfac with hm | hp
  · exact h4 (by linarith)
  · nlinarith [sq_nonneg δ]

/-- Refutation of $E_i^2 = \sqrt{q} E_i$ at `main.tex:1959` for the $4 \times 4$ matrix `T`
(`main.tex:1952`): since `fourByFourTReal ≠ 0` and `T^2 = -2 T` (`main.tex:1972`), whereas
$0 \le \sqrt{q}$ for every $q : \mathbb{R}$, no $q : \mathbb{R}$ satisfies $T^2 = \sqrt{q} T$. -/
theorem fourByFourT_sqrt_q_counterexample (q : ℝ) :
    fourByFourTReal * fourByFourTReal ≠ Real.sqrt q • fourByFourTReal := by
  intro h
  rw [fourByFourTReal_sq] at h
  have h01 := congrArg (fun M ↦ M (0, 1) (1, 0)) h
  simp only [Matrix.smul_apply, fourByFourTReal_apply, smul_eq_mul] at h01
  norm_num at h01
  linarith [Real.sqrt_nonneg q]

end RationalSectionErrata

/-! ### 5. Appendix 6.1 `4-CB` diagram text-label errata (`main.tex:3038-3559`) -/

section AppendixFourCBErrata

/-- Refutation of the Picture 2 label typo $G_{i+1} G_i E_i = E_i G_{i+1} G_i$ at
`main.tex:3038` (vs. `main.tex:3036`; the true identity has $E_{i+1}$ on the left) on the
`3×3` $\mathrm{BMW}'$ witness (`bmwPrime3x3_isBMWPrime`). -/
theorem fourCB_pic2_braid_absorb_label_counterexample :
    (bmwPrimeGUnit 1 : Matrix (Fin 3) (Fin 3) ℚ) *
        (bmwPrimeGUnit 0 : Matrix (Fin 3) (Fin 3) ℚ) * bmwPrimeE 0 ≠
      bmwPrimeE 0 * (bmwPrimeGUnit 1 : Matrix (Fin 3) (Fin 3) ℚ) *
        (bmwPrimeGUnit 0 : Matrix (Fin 3) (Fin 3) ℚ) := by
  intro h
  have h10 := congrArg (fun M ↦ M 1 0) h
  have hbraid :
      bmwPrimeE 0 * (bmwPrimeGUnit 1 : Matrix (Fin 3) (Fin 3) ℚ) *
          (bmwPrimeGUnit 0 : Matrix (Fin 3) (Fin 3) ℚ) =
        bmwPrimeE 0 * bmwPrimeE 1 :=
    (isBMWPrimeGenerators_iff.mp bmwPrime3x3_isBMWPrime).braid_absorb_right (i := 0) (by decide)
  rw [hbraid] at h10
  simp only [bmwPrimeGUnit_def, bmwPrimeE_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    coe_bmwPrimeG1Unit, coe_bmwPrimeG2Unit, bmwPrimeG1_def, bmwPrimeG2_def, bmwPrimeE1_def,
    bmwPrimeE2_def, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_three,
    Fin.isValue, Matrix.cons_val] at h10
  norm_num at h10

/-- Simultaneous refutation of all six negative-curl text-label errata in Appendix 6.1 Pictures 2
and 3 (`main.tex:3068, 3519, 3525, 3543, 3549, 3559`), which print $= l E$ instead of $= l^{-1} E$,
on the `3×3` $\mathrm{BMW}'$ witness (`l = 3`, `l⁻¹ = 1/3`, `E₁ ≠ 0`, `E₂ ≠ 0`). -/
theorem fourCB_pic2_pic3_curl_sign_counterexamples :
    let G0 : Matrix (Fin 3) (Fin 3) ℚ := (bmwPrimeGUnit 0 : Matrix (Fin 3) (Fin 3) ℚ)
    let G1 : Matrix (Fin 3) (Fin 3) ℚ := (bmwPrimeGUnit 1 : Matrix (Fin 3) (Fin 3) ℚ)
    let G0Inv : Matrix (Fin 3) (Fin 3) ℚ := ((bmwPrimeGUnit 0)⁻¹ : _)
    let G1Inv : Matrix (Fin 3) (Fin 3) ℚ := ((bmwPrimeGUnit 1)⁻¹ : _)
    let E0 : Matrix (Fin 3) (Fin 3) ℚ := bmwPrimeE 0
    let E1 : Matrix (Fin 3) (Fin 3) ℚ := bmwPrimeE 1
    let l : ℚ := (bmwPrimeL : ℚ)
    E1 * G0Inv * E1 ≠ l • E1 ∧
      E0 * G1Inv * E0 ≠ l • E0 ∧
      E0 * (1 : Matrix (Fin 3) (Fin 3) ℚ) * G0 ≠ l • E0 ∧
      E1 * (1 : Matrix (Fin 3) (Fin 3) ℚ) * G1 ≠ l • E1 ∧
      G0 * (1 : Matrix (Fin 3) (Fin 3) ℚ) * E0 ≠ l • E0 ∧
      G1 * (1 : Matrix (Fin 3) (Fin 3) ℚ) * E1 ≠ l • E1 := by
  intro G0 G1 G0Inv G1Inv E0 E1 l
  have hbmw := isBMWPrimeGenerators_iff.mp bmwPrime3x3_isBMWPrime
  have hne0 : E0 0 0 ≠ 0 := by
    simp [E0, bmwPrimeE_def, bmwPrimeE1_def]
  have hne1 : E1 0 0 ≠ 0 := by
    simp [E1, bmwPrimeE_def, bmwPrimeE2_def]
  have hlne : ((bmwPrimeL⁻¹ : ℚˣ) : ℚ) ≠ l := by
    rw [coe_bmwPrimeL_inv]; norm_num [l]
  have cancel_ne : ∀ (A : Matrix (Fin 3) (Fin 3) ℚ), A 0 0 ≠ 0 →
      ((bmwPrimeL⁻¹ : ℚˣ) : ℚ) • A ≠ l • A := fun A hA heq ↦ by
    have he0 := congrArg (fun M ↦ M 0 0) heq
    simp only [Matrix.smul_apply, smul_eq_mul] at he0
    exact hlne (mul_right_cancel₀ hA he0)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show E1 * G0Inv * E1 = ((bmwPrimeL⁻¹ : ℚˣ) : ℚ) • E1 from
      hbmw.inv_sandwich_right (i := 0) (by decide)]
    exact cancel_ne E1 hne1
  · rw [show E0 * G1Inv * E0 = ((bmwPrimeL⁻¹ : ℚˣ) : ℚ) • E0 from
      hbmw.inv_sandwich_left (i := 0) (by decide)]
    exact cancel_ne E0 hne0
  · rw [mul_one, hbmw.curl_right 0]
    exact cancel_ne E0 hne0
  · rw [mul_one, hbmw.curl_right 1]
    exact cancel_ne E1 hne1
  · rw [mul_one, hbmw.curl_left 0]
    exact cancel_ne E0 hne0
  · rw [mul_one, hbmw.curl_left 1]
    exact cancel_ne E1 hne1

end AppendixFourCBErrata

end Papers.arxiv_2305_03011
