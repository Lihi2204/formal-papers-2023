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

public import Papers.arxiv_2301_00787.StageOneHamiltonian

/-!
# Stage-II Generalized Brackets, Green's Inversion, and Involutive Closure

Formalizes the Stage-I fundamental differential `\eqref{FD1}`, Frobenius integrability deriving
secondary constraints `H₆, H₇, H₈`, the Stage-I null vector `v` and involutive Hamiltonian `H₉`,
Stage-II generalized brackets `{·, ·}^{**}` (`\eqref{GB1}`-`\eqref{GB3}`) via `stage2BracketOp`
and `greenNumerator`, and the Stage-II fundamental differential `\eqref{FD2}` with off-shell
involutive closure `dH₇ = 0` (`\eqref{dH7}`) and `dH₉ = -∂_i H₇^{0i} = 0` (`\eqref{dH8}`).

## Source correspondence & errata

`arXiv:2301.00787v1`, Section II, lines 215-295 (`\eqref{FD1}`-`\eqref{dH8}`):
- `\eqref{(H4,H8)}` prints `\epsilon^{ilm}\eta^{ik}` for `\epsilon^{jlm}\eta^{ik}` (repaired via
  `stage2BracketOp_eq_explicit`), and `\eqref{(H4,H8)}`/`\eqref{GB3}` carry the opposite sign on
  `1/μ` relative to `H₈` (`stage2BracketOp (-μ)` / `greenNumerator (-μ)`).
- `\eqref{dH8}` reads `dH₉ = -∂_i ∂_j π^{ij} = -∂_i H₇^{0i}` (`ham7 (fun i ↦ sd3 i ζ) z` after
  integration by parts).
-/

public section

namespace Papers.arxiv_2301_00787

noncomputable section

open scoped BigOperators ContDiff Laplacian LineDeriv Matrix RealInnerProductSpace SchwartzMap

section StageOneFrobenius

/-- Stage-I fundamental differential `dF = {F, H₀}^* dt + {F, H₁}^* + {F, H₂}^* + {F, H₄}^*`
evaluated on functional gradient `gf` against smearing parameters `(dt, ω₁, ω₂, ω₄)`. -/
def stage1FundDiff (gf : PhasePoint) (μ : ℝ) (z : PhasePoint) (dt : ℝ)
    (ω1 : 𝓢(Space3, ℝ)) (ω2 : Fin 3 → 𝓢(Space3, ℝ))
    (ω4 : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) : ℝ :=
  stage1BracketGrad gf (canonicalHamGrad μ z) * dt + stage1BracketGrad gf (gradHam1 ω1) +
    stage1BracketGrad gf (gradHam2 ω2) + stage1BracketGrad gf (gradHam4 ω4)

/-- Definitional expansion of `stage1FundDiff`. -/
theorem stage1FundDiff_def (gf : PhasePoint) (μ : ℝ) (z : PhasePoint) (dt : ℝ)
    (ω1 : 𝓢(Space3, ℝ)) (ω2 : Fin 3 → 𝓢(Space3, ℝ))
    (ω4 : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    stage1FundDiff gf μ z dt ω1 ω2 ω4 =
      stage1BracketGrad gf (canonicalHamGrad μ z) * dt + stage1BracketGrad gf (gradHam1 ω1) +
        stage1BracketGrad gf (gradHam2 ω2) + stage1BracketGrad gf (gradHam4 ω4) := by
  rw [stage1FundDiff]

/-- Stage-I bracket `{H₁[φ], H₀}^* = H₆[φ]`. -/
theorem stage1_pb_ham1_canonicalHam (μ : ℝ) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) :
    stage1BracketGrad (gradHam1 φ) (canonicalHamGrad μ z) = ham6 φ z := by
  simp [stage1BracketGrad_eq, gradHam1_def, canonicalHamGrad_def, ham6_def, ip3_neg_right]

/-- Stage-I bracket `{H₂[θ], H₀}^* = H₇[θ]` at symmetric phase points. -/
theorem stage1_pb_ham2_canonicalHam (μ : ℝ) (θ : Fin 3 → 𝓢(Space3, ℝ))
    {z : PhasePoint} (hz : IsSymmPhase z) :
    stage1BracketGrad (gradHam2 θ) (canonicalHamGrad μ z) = ham7 θ z := by
  rw [isSymmPhase_iff] at hz
  simp only [stage1BracketGrad_eq, gradHam2_def, canonicalHamGrad_def, ham7_def, Pi.zero_apply,
    ip3_zero_left, sub_self, ip3_zero_right, sym3_zero, Finset.sum_const_zero, add_zero, zero_add,
    ip3_smul_right, ip3_sum_right]
  have hswap : ∀ i : Fin 3, (∑ j : Fin 3, ip3 (θ i) (sd3 j (z.pi j i))) =
      ∑ j : Fin 3, ip3 (θ i) (sd3 j (z.pi i j)) := fun i ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [hz.2.2.2.1 j i]
  simp only [hswap, zero_sub, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring

/-- Stage-I bracket `{H₄[M], H₀}^* = -2 * H₈[sym3 M]`. -/
theorem stage1_pb_ham4_canonicalHam (μ : ℝ) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (z : PhasePoint) :
    stage1BracketGrad (gradHam4 M) (canonicalHamGrad μ z) = -2 * ham8 μ (sym3 M) z := by
  simp only [stage1BracketGrad_eq, gradHam4_def, canonicalHamGrad_def, ham8_def, Pi.zero_apply,
    ip3_zero_left, sub_self, sym3_zero, ip3_zero_right, Finset.sum_const_zero, add_zero, zero_add,
    sym3_sym3, zero_sub, Finset.sum_neg_distrib]
  rw [sum_ip3_sym3_right (sym3_symm M)]
  simp only [ip3_smul_right, ← Finset.mul_sum]; ring

/-- Vanishing primary Stage-I bracket `{H₁, H₁}^* = 0`. -/
theorem stage1_pb_ham1_ham1 (φ ψ : 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradHam1 φ) (gradHam1 ψ) = 0 := by simp [stage1BracketGrad_eq, gradHam1_def]

/-- Vanishing primary Stage-I bracket `{H₁, H₂}^* = 0`. -/
theorem stage1_pb_ham1_ham2 (φ : 𝓢(Space3, ℝ)) (θ : Fin 3 → 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradHam1 φ) (gradHam2 θ) = 0 := by
  simp [stage1BracketGrad_eq, gradHam1_def, gradHam2_def]

/-- Vanishing primary Stage-I bracket `{H₁, H₄}^* = 0`. -/
theorem stage1_pb_ham1_ham4 (φ : 𝓢(Space3, ℝ)) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradHam1 φ) (gradHam4 M) = 0 := by
  simp [stage1BracketGrad_eq, gradHam1_def, gradHam4_def]

/-- Vanishing primary Stage-I bracket `{H₂, H₂}^* = 0`. -/
theorem stage1_pb_ham2_ham2 (θ₁ θ₂ : Fin 3 → 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradHam2 θ₁) (gradHam2 θ₂) = 0 := by
  simp [stage1BracketGrad_eq, gradHam2_def]

/-- Vanishing primary Stage-I bracket `{H₂, H₄}^* = 0`. -/
theorem stage1_pb_ham2_ham4 (θ : Fin 3 → 𝓢(Space3, ℝ)) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradHam2 θ) (gradHam4 M) = 0 := by
  simp [stage1BracketGrad_eq, gradHam2_def, gradHam4_def]

/-- Vanishing primary Stage-I bracket `{H₄, H₄}^* = 0`. -/
theorem stage1_pb_ham4_ham4 (M N : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradHam4 M) (gradHam4 N) = 0 := by
  simp [stage1BracketGrad_eq, gradHam4_def]

/-- Frobenius integrability `dH₁ = H₆ dt` from the Stage-I fundamental differential. -/
theorem stage1_fundDiff_ham1 (μ : ℝ) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) (dt : ℝ)
    (ω1 : 𝓢(Space3, ℝ)) (ω2 : Fin 3 → 𝓢(Space3, ℝ)) (ω4 : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    stage1FundDiff (gradHam1 φ) μ z dt ω1 ω2 ω4 = ham6 φ z * dt := by
  rw [stage1FundDiff_def, stage1_pb_ham1_canonicalHam, stage1_pb_ham1_ham1, stage1_pb_ham1_ham2,
    stage1_pb_ham1_ham4]; ring

/-- Frobenius integrability `dH₂ = H₇ dt` from the Stage-I fundamental differential. -/
theorem stage1_fundDiff_ham2 (μ : ℝ) (θ : Fin 3 → 𝓢(Space3, ℝ))
    {z : PhasePoint} (hz : IsSymmPhase z) (dt : ℝ)
    (ω1 : 𝓢(Space3, ℝ)) (ω2 : Fin 3 → 𝓢(Space3, ℝ)) (ω4 : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    stage1FundDiff (gradHam2 θ) μ z dt ω1 ω2 ω4 = ham7 θ z * dt := by
  rw [stage1FundDiff_def, stage1_pb_ham2_canonicalHam μ θ hz, stage1BracketGrad_antisymm _
    (gradHam1 ω1), stage1_pb_ham1_ham2, stage1_pb_ham2_ham2, stage1_pb_ham2_ham4]; ring

/-- Frobenius integrability `dH₄ = -2 H₈[sym3 M] dt` from the Stage-I fundamental differential. -/
theorem stage1_fundDiff_ham4 (μ : ℝ) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (z : PhasePoint) (dt : ℝ)
    (ω1 : 𝓢(Space3, ℝ)) (ω2 : Fin 3 → 𝓢(Space3, ℝ)) (ω4 : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    stage1FundDiff (gradHam4 M) μ z dt ω1 ω2 ω4 = -2 * ham8 μ (sym3 M) z * dt := by
  rw [stage1FundDiff_def, stage1_pb_ham4_canonicalHam, stage1BracketGrad_antisymm _ (gradHam1 ω1),
    stage1_pb_ham1_ham4, stage1BracketGrad_antisymm _ (gradHam2 ω2), stage1_pb_ham2_ham4,
    stage1_pb_ham4_ham4]; ring

end StageOneFrobenius

section StageOneNullVectorAndH9

private lemma ricciScalar3_sym3 (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    ricciScalar3 (sym3 M) = ricciScalar3 M := by
  simp only [ricciScalar3_def, sym3_def, map_smul, map_add, Finset.sum_add_distrib,
    ← Finset.smul_sum]
  have h1 : (∑ i : Fin 3, ∑ j : Fin 3, sd3 i (sd3 j (M j i))) =
      ∑ i : Fin 3, ∑ j : Fin 3, sd3 i (sd3 j (M i j)) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      sd3_comm j i (M i j))
  rw [h1]; ext x; simp only [sub_apply, smul_apply, smul_eq_mul, add_apply]; ring

private lemma gradHam6_h_symm (φ : 𝓢(Space3, ℝ)) (i j : Fin 3) :
    (gradHam6 φ).h i j = (gradHam6 φ).h j i := by
  simp only [gradHam6_def, eta3_symm i j, sd3_comm i j]

private lemma sum_eps3_symm_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    {s : Fin 3 → Fin 3 → M} (hs : ∀ a b, s a b = s b a) (i : Fin 3) :
    ∑ a : Fin 3, ∑ b : Fin 3, eps3 i a b • s a b = 0 := by
  have hneg : (∑ a : Fin 3, ∑ b : Fin 3, eps3 i a b • s a b) =
      -(∑ a : Fin 3, ∑ b : Fin 3, eps3 i a b • s a b) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [eps3_swap_snd_trd i b a, hs b a, neg_smul]
  exact (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp
    (by rwa [two_smul, ← eq_neg_iff_add_eq_zero])

private lemma gradHam8_zero (μ : ℝ) : gradHam8 μ 0 = 0 := by
  rw [gradHam8_def]
  have h0 : (fun i j : Fin 3 ↦ -stage2BracketOp (-μ) (sym3 0) i j) = 0 := by
    ext i j x
    simp [stage2BracketOp_apply, tensorTracePart_apply, symTensorTrace3_apply, tensorCurlSym_apply]
  have hs0 : sym3 (0 : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) = 0 := by ext i j x; simp
  rw [h0, hs0]; rfl

/-- Action of `stage2BracketOp (-μ)` on the symmetric Hessian `(1/2) ∂_i ∂_j ζ`. -/
theorem stage2BracketOp_half_hess (μ : ℝ) (ζ : 𝓢(Space3, ℝ)) (i j : Fin 3) :
    stage2BracketOp (-μ) (fun a b ↦ (1 / 2 : ℝ) • sd3 a (sd3 b ζ)) i j =
      sd3 i (sd3 j ζ) - eta3 i j • slap3 ζ := by
  have hcurl : tensorCurlSym (fun a b ↦ (1 / 2 : ℝ) • sd3 a (sd3 b ζ)) i j = 0 := by
    simp only [tensorCurlSym_def, map_smul, Finset.sum_add_distrib]
    have hz : ∀ x y : Fin 3, (∑ k : Fin 3, ∑ m : Fin 3,
        eps3 x k m • ((1 / 2 : ℝ) • sd3 m (sd3 k (sd3 y ζ)))) = 0 := fun x y ↦
      sum_eps3_symm_zero (fun a b ↦ by rw [sd3_comm b a (sd3 y ζ)]) x
    rw [hz i j, hz j i, add_zero]
  have htr : tensorTracePart (fun a b ↦ (1 / 2 : ℝ) • sd3 a (sd3 b ζ)) i j =
      (1 / 2 : ℝ) • (eta3 i j • slap3 ζ) := by
    simp only [tensorTracePart_def, symTensorTrace3_def, ← Finset.smul_sum,
      ← slap3_eq_sum_sd3, smul_comm (eta3 i j) (1 / 2 : ℝ)]
  rw [stage2BracketOp_def, hcurl, htr, smul_zero, smul_zero, add_zero]
  ext x; simp only [sub_apply, smul_apply, smul_eq_mul]; ring

/-- Vanishing Stage-I bracket `{H₄, H₆}^* = 0`. -/
theorem stage1_pb_ham4_ham6 (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (φ : 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradHam4 M) (gradHam6 φ) = 0 := by
  simp [stage1BracketGrad_eq, gradHam4_def, gradHam6_def]

/-- Vanishing Stage-I bracket `{H₄, H₇}^* = 0`. -/
theorem stage1_pb_ham4_ham7 (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (θ : Fin 3 → 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradHam4 M) (gradHam7 θ) = 0 := by
  simp [stage1BracketGrad_eq, gradHam4_def, gradHam7_def]

/-- Non-involutive Stage-I bracket `{H₄[M], H₈[N]}^*` written via `stage2BracketOp (-μ)`. -/
theorem stage1_pb_ham4_ham8 (μ : ℝ) (M N : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradHam4 M) (gradHam8 μ N) =
      ∑ i : Fin 3, ∑ j : Fin 3, ip3 (sym3 M i j) (stage2BracketOp (-μ) (sym3 N) i j) := by
  have hneg : ∀ a b, sym3 (fun i j ↦ -stage2BracketOp (-μ) (sym3 N) i j) a b =
      -stage2BracketOp (-μ) (sym3 N) a b := fun a b ↦ by
    change sym3 (-stage2BracketOp (-μ) (sym3 N)) a b = _
    rw [sym3_neg, sym3_eq_self (stage2BracketOp_symm (-μ) (sym3_symm N))]
  simp only [stage1BracketGrad_eq, gradHam4_def, gradHam8_def, ip3_zero_left, ip3_zero_right,
    sub_self, sym3_zero, Finset.sum_const_zero, mul_zero, add_zero, zero_add, sym3_sym3,
    hneg, ip3_neg_right, sub_neg_eq_add]

/-- Explicit 4-term `ε-η` formula for `{H₄[M], H₈[N]}^*` matching repaired `\eqref{(H4,H8)}`. -/
theorem stage1_pb_ham4_ham8_repaired_explicit (μ : ℝ) (M N : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradHam4 M) (gradHam8 μ N) =
      ∑ i : Fin 3, ∑ j : Fin 3, ip3 (sym3 M i j)
        (∑ k : Fin 3, ∑ l : Fin 3,
          ((2 : ℝ) • ((1 / (2 * (-μ))) • ∑ m : Fin 3,
              (eps3 i k m * eta3 j l + eps3 j k m * eta3 i l +
                eps3 i l m * eta3 j k + eps3 j l m * eta3 i k) • sd3 m (sym3 N k l)) +
            (2 : ℝ) • (((1 / 2 : ℝ) * (eta3 i k * eta3 j l + eta3 j k * eta3 i l) -
              eta3 i j * eta3 k l) • sym3 N k l))) := by
  rw [stage1_pb_ham4_ham8]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [stage2BracketOp_eq_explicit (-μ) (sym3_symm N) i j]

/-- Vanishing Stage-I bracket `{H₆, H₆}^* = 0`. -/
theorem stage1_pb_ham6_ham6 (φ ψ : 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradHam6 φ) (gradHam6 ψ) = 0 := by simp [stage1BracketGrad_eq, gradHam6_def]

/-- Vanishing Stage-I bracket `{H₆, H₇}^* = 0`. -/
theorem stage1_pb_ham6_ham7 (φ : 𝓢(Space3, ℝ)) (θ : Fin 3 → 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradHam6 φ) (gradHam7 θ) = 0 := by
  have hneg : ∀ a b, sym3 (fun i j ↦ -sym3 (fun u v ↦ sd3 v (θ u)) i j) a b =
      -sym3 (fun u v ↦ sd3 v (θ u)) a b := fun a b ↦ by
    change sym3 (-sym3 (fun u v ↦ sd3 v (θ u))) a b = _; rw [sym3_neg, sym3_sym3]
  have hstart : stage1BracketGrad (gradHam6 φ) (gradHam7 θ) =
      -∑ i : Fin 3, ∑ j : Fin 3,
        ip3 ((gradHam6 φ).h i j) (sym3 (fun a b ↦ sd3 b (θ a)) i j) := by
    simp only [stage1BracketGrad_eq, sym3_eq_self (gradHam6_h_symm φ)]
    simp only [gradHam6_def, gradHam7_def, ip3_zero_right, sub_self, sym3_zero,
      Finset.sum_const_zero, mul_zero, add_zero, zero_add, sub_zero, hneg, ip3_neg_right,
      Finset.sum_neg_distrib]
  rw [hstart, sum_ip3_sym3_right (gradHam6_h_symm φ)]
  simp only [gradHam6_def, ip3_sub_left, ip3_smul_left, Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun i _ ↦ sum_eta3_mul_left i _,
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      by rw [ip3_sd3_left, sd3_comm i j, ip3_sd3_right, neg_neg]]
  simp_rw [← ip3_sum_left, ← slap3_eq_sum_sd3, sub_self, neg_zero]

/-- Stage-I bracket `{H₆[φ], H₈[M]}^* = ip3 φ (-ricciScalar3 M)`. -/
theorem stage1_pb_ham6_ham8 (μ : ℝ) (φ : 𝓢(Space3, ℝ)) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradHam6 φ) (gradHam8 μ M) = ip3 φ (-ricciScalar3 M) := by
  rw [show stage1BracketGrad (gradHam6 φ) (gradHam8 μ M) =
      ∑ i : Fin 3, ∑ j : Fin 3, ip3 ((gradHam6 φ).h i j) (sym3 M i j) by
    simp only [stage1BracketGrad_eq, sym3_eq_self (gradHam6_h_symm φ)]
    simp only [gradHam6_def, gradHam8_def, Pi.zero_apply, ip3_zero_left, ip3_zero_right,
      sub_self, sym3_zero, Finset.sum_const_zero, mul_zero, add_zero, zero_add, sub_zero,
      sym3_sym3]]
  rw [← ricciScalar3_sym3 M, ip3_neg_right, ip3_ricciScalar3_eq]
  simp [gradHam6_def, ip3_sub_left, Finset.sum_sub_distrib, neg_sub]

/-- Vanishing Stage-I bracket `{H₇, H₇}^* = 0`. -/
theorem stage1_pb_ham7_ham7 (θ₁ θ₂ : Fin 3 → 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradHam7 θ₁) (gradHam7 θ₂) = 0 := by
  simp [stage1BracketGrad_eq, gradHam7_def]

/-- Vanishing Stage-I bracket `{H₇, H₈}^* = 0`. -/
theorem stage1_pb_ham7_ham8 (μ : ℝ) (θ : Fin 3 → 𝓢(Space3, ℝ))
    (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradHam7 θ) (gradHam8 μ M) = 0 := by
  simp [stage1BracketGrad_eq, gradHam7_def, gradHam8_def]

/-- Vanishing Stage-I bracket `{H₈, H₈}^* = 0`. -/
theorem stage1_pb_ham8_ham8 (μ : ℝ) (M N : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradHam8 μ M) (gradHam8 μ N) = 0 := by
  simp [stage1BracketGrad_eq, gradHam8_def]

/-- Stage-I left null vector `v(ζ) = ((1/2) ∂_i ∂_j ζ, ζ, 0)` annihilating the `(H₄, H₆, H₈)`
Stage-I generalized bracket matrix. -/
def nullVecStage1 (ζ : 𝓢(Space3, ℝ)) :
    (Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) × 𝓢(Space3, ℝ) × (Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :=
  (fun i j ↦ (1 / 2 : ℝ) • sd3 i (sd3 j ζ), ζ, (0 : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)))

/-- Definitional expansion of `nullVecStage1`. -/
theorem nullVecStage1_def (ζ : 𝓢(Space3, ℝ)) :
    nullVecStage1 ζ =
      (fun i j ↦ (1 / 2 : ℝ) • sd3 i (sd3 j ζ), ζ, (0 : Fin 3 → Fin 3 → 𝓢(Space3, ℝ))) := by
  rw [nullVecStage1]

private lemma stage2BracketOp_ip3_symm (μ : ℝ) {A B : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i) :
    (∑ i : Fin 3, ∑ j : Fin 3, ip3 (A i j) (stage2BracketOp μ B i j)) =
      ∑ i : Fin 3, ∑ j : Fin 3, ip3 (stage2BracketOp μ A i j) (B i j) := by
  have hint (X Y : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
      (∑ i, ∑ j, ip3 (X i j) (Y i j)) = ∫ x : Space3, ∑ i, ∑ j, X i j x * Y i j x := by
    simp_rw [ip3_def]; rw [MeasureTheory.integral_finsetSum _ fun _ _ ↦
      MeasureTheory.integrable_finsetSum _ fun _ _ ↦ integrable_schwartz3_mul _ _]
    exact Finset.sum_congr rfl fun _ _ ↦ (MeasureTheory.integral_finsetSum _ fun _ _ ↦
      integrable_schwartz3_mul _ _).symm
  rw [hint, hint, stage2BracketOp_selfAdjoint μ hA hB]

/-- Kernel property of `nullVecStage1 ζ` on `{·, H₄}^*`, `{·, H₆}^*`, and `{·, H₈}^*`. -/
theorem nullVecStage1_kernel (μ : ℝ) (ζ : 𝓢(Space3, ℝ)) :
    (∀ M, stage1BracketGrad
      (gradHam4 (nullVecStage1 ζ).1 + gradHam6 (nullVecStage1 ζ).2.1 +
        gradHam8 μ (nullVecStage1 ζ).2.2) (gradHam4 M) = 0) ∧
    (∀ φ, stage1BracketGrad
      (gradHam4 (nullVecStage1 ζ).1 + gradHam6 (nullVecStage1 ζ).2.1 +
        gradHam8 μ (nullVecStage1 ζ).2.2) (gradHam6 φ) = 0) ∧
    (∀ M, stage1BracketGrad
      (gradHam4 (nullVecStage1 ζ).1 + gradHam6 (nullVecStage1 ζ).2.1 +
        gradHam8 μ (nullVecStage1 ζ).2.2) (gradHam8 μ M) = 0) := by
  rw [nullVecStage1_def]; dsimp only; rw [gradHam8_zero, add_zero]
  refine ⟨fun M ↦ ?_, fun φ ↦ ?_, fun M ↦ ?_⟩
  · rw [stage1BracketGrad_add_left, stage1_pb_ham4_ham4, stage1BracketGrad_antisymm _ (gradHam4 M),
      stage1_pb_ham4_ham6]; ring
  · rw [stage1BracketGrad_add_left, stage1_pb_ham4_ham6, stage1_pb_ham6_ham6, add_zero]
  · rw [stage1BracketGrad_add_left, stage1_pb_ham4_ham8, stage1_pb_ham6_ham8]
    rw [sum_ip3_sym3_left (stage2BracketOp_symm (-μ) (sym3_symm M)),
      stage2BracketOp_ip3_symm (-μ) (fun i j ↦ by rw [sd3_comm i j]) (sym3_symm M)]
    simp_rw [stage2BracketOp_half_hess, ← ricciScalar3_sym3 M, ip3_neg_right, ip3_ricciScalar3_eq,
      ip3_sub_left, Finset.sum_sub_distrib]; ring

/-- Full involutive Stage-I Hamiltonian `H₉^{full}[ζ] = H₆[ζ] + H₄[(1/2) ∂_i ∂_j ζ]`. -/
def ham9Full (ζ : 𝓢(Space3, ℝ)) (z : PhasePoint) : ℝ :=
  ham6 ζ z + ham4 (fun i j ↦ (1 / 2 : ℝ) • sd3 i (sd3 j ζ)) z

/-- Definitional expansion of `ham9Full`. -/
theorem ham9Full_def (ζ : 𝓢(Space3, ℝ)) (z : PhasePoint) :
    ham9Full ζ z = ham6 ζ z + ham4 (fun i j ↦ (1 / 2 : ℝ) • sd3 i (sd3 j ζ)) z := by rw [ham9Full]

/-- Equivalence of `ham9Full` with
`∫ ζ (∇² h^i_i - ∂^i ∂^j h_{ij} + (1/2) ∂_i ∂_j P^{ij})`. -/
theorem ham9Full_eq_paper (ζ : 𝓢(Space3, ℝ)) (z : PhasePoint) :
    ham9Full ζ z =
      ip3 ζ (∑ i : Fin 3, slap3 (z.h i i) - ∑ i : Fin 3, ∑ j : Fin 3, sd3 i (sd3 j (z.h i j)) +
        (1 / 2 : ℝ) • ∑ i : Fin 3, ∑ j : Fin 3, sd3 i (sd3 j (z.P i j))) := by
  rw [ham9Full_def, ham6_def, ham4_def, ricciScalar3_def, neg_sub]
  have ht : ∀ i j : Fin 3, ip3 ((1 / 2 : ℝ) • sd3 i (sd3 j ζ)) (z.P i j) =
      (1 / 2 : ℝ) * ip3 ζ (sd3 i (sd3 j (z.P i j))) := fun i j ↦ by
    rw [ip3_smul_left, ip3_sd3_left, ip3_sd3_left, neg_neg, sd3_comm j i]
  simp_rw [ht, ← Finset.mul_sum, ← ip3_sum_right, ← ip3_smul_right]; rw [← ip3_add_right]

/-- Variational gradient of `ham9Full ζ`. -/
def gradHam9Full (ζ : 𝓢(Space3, ℝ)) : PhasePoint :=
  gradHam6 ζ + gradHam4 (fun i j ↦ (1 / 2 : ℝ) • sd3 i (sd3 j ζ))

/-- Definitional expansion of `gradHam9Full`. -/
theorem gradHam9Full_def (ζ : 𝓢(Space3, ℝ)) :
    gradHam9Full ζ = gradHam6 ζ + gradHam4 (fun i j ↦ (1 / 2 : ℝ) • sd3 i (sd3 j ζ)) := by
  rw [gradHam9Full]

/-- Gateaux variational derivative of `ham9Full ζ`. -/
theorem hasVarDerivAt_ham9Full (ζ : 𝓢(Space3, ℝ)) (z : PhasePoint) :
    HasVarDerivAt (ham9Full ζ) (fun _ ↦ gradHam9Full ζ) z := by
  rw [hasVarDerivAt_iff]; intro δz hδz
  have hf : (fun ε : ℝ ↦ ham9Full ζ (z + ε • δz)) = fun ε : ℝ ↦ ham6 ζ (z + ε • δz) +
      ham4 (fun i j ↦ (1 / 2 : ℝ) • sd3 i (sd3 j ζ)) (z + ε • δz) := funext fun _ ↦ rfl
  rw [hf, gradHam9Full_def, phasePairing_add_left]
  exact ((hasVarDerivAt_iff ..).mp (hasVarDerivAt_ham6 ζ z) δz hδz).add
    ((hasVarDerivAt_iff ..).mp (hasVarDerivAt_ham4 _ z) δz hδz)

/-- Reduced Stage-II Hamiltonian `H₉[ζ] = ∫ ζ (∇² h^i_i - ∂^i ∂^j h_{ij})` after `P^{ij} = 0`. -/
def ham9 (ζ : 𝓢(Space3, ℝ)) (z : PhasePoint) : ℝ := ham6 ζ z

/-- Definitional expansion of `ham9`. -/
theorem ham9_def (ζ : 𝓢(Space3, ℝ)) (z : PhasePoint) : ham9 ζ z = ham6 ζ z := by rw [ham9]

/-- Variational gradient of `ham9 ζ`. -/
def gradHam9 (ζ : 𝓢(Space3, ℝ)) : PhasePoint := gradHam6 ζ

/-- Definitional expansion of `gradHam9`. -/
theorem gradHam9_def (ζ : 𝓢(Space3, ℝ)) : gradHam9 ζ = gradHam6 ζ := by rw [gradHam9]

/-- Gateaux variational derivative of `ham9 ζ`. -/
theorem hasVarDerivAt_ham9 (ζ : 𝓢(Space3, ℝ)) (z : PhasePoint) :
    HasVarDerivAt (ham9 ζ) (fun _ ↦ gradHam9 ζ) z := hasVarDerivAt_ham6 ζ z

/-- On the primary constraint surface `P^{ij} = 0`, `ham9Full` reduces to `ham9`. -/
theorem ham9Full_eq_ham9_of_P_eq_zero (ζ : 𝓢(Space3, ℝ)) {z : PhasePoint}
    (hP : ∀ i j : Fin 3, z.P i j = 0) : ham9Full ζ z = ham9 ζ z := by
  simp [ham9Full_def, ham9_def, ham4_def, hP]

/-- Stage-I involution `{H₉^{full}, H₁}^* = 0`. -/
theorem stage1_pb_ham9Full_ham1 (ζ φ : 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradHam9Full ζ) (gradHam1 φ) = 0 := by
  simp [stage1BracketGrad_eq, gradHam9Full_def, gradHam6_def, gradHam4_def, gradHam1_def]

/-- Stage-I involution `{H₉^{full}, H₂}^* = 0`. -/
theorem stage1_pb_ham9Full_ham2 (ζ : 𝓢(Space3, ℝ)) (θ : Fin 3 → 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradHam9Full ζ) (gradHam2 θ) = 0 := by
  simp [stage1BracketGrad_eq, gradHam9Full_def, gradHam6_def, gradHam4_def, gradHam2_def]

/-- Stage-I involution `{H₉^{full}, H₄}^* = 0`. -/
theorem stage1_pb_ham9Full_ham4 (ζ : 𝓢(Space3, ℝ)) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradHam9Full ζ) (gradHam4 M) = 0 := by
  rw [gradHam9Full_def, stage1BracketGrad_add_left, stage1BracketGrad_antisymm _ (gradHam4 M),
    stage1_pb_ham4_ham6, stage1_pb_ham4_ham4]; ring

/-- Stage-I involution `{H₉^{full}, H₆}^* = 0`. -/
theorem stage1_pb_ham9Full_ham6 (ζ φ : 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradHam9Full ζ) (gradHam6 φ) = 0 := by
  rw [gradHam9Full_def, stage1BracketGrad_add_left, stage1_pb_ham6_ham6, stage1_pb_ham4_ham6,
    add_zero]

/-- Stage-I involution `{H₉^{full}, H₇}^* = 0`. -/
theorem stage1_pb_ham9Full_ham7 (ζ : 𝓢(Space3, ℝ)) (θ : Fin 3 → 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradHam9Full ζ) (gradHam7 θ) = 0 := by
  rw [gradHam9Full_def, stage1BracketGrad_add_left, stage1_pb_ham6_ham7, stage1_pb_ham4_ham7,
    add_zero]

/-- Stage-I involution `{H₉^{full}, H₈}^* = 0`. -/
theorem stage1_pb_ham9Full_ham8 (μ : ℝ) (ζ : 𝓢(Space3, ℝ)) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradHam9Full ζ) (gradHam8 μ M) = 0 := by
  have hk := (nullVecStage1_kernel μ ζ).2.2 M
  rw [nullVecStage1_def] at hk; dsimp only at hk; rw [gradHam8_zero, add_zero] at hk
  rwa [gradHam9Full_def, add_comm]

/-- Stage-I self-involution `{H₉^{full}, H₉^{full}}^* = 0`. -/
theorem stage1_pb_ham9Full_ham9Full (ζ η : 𝓢(Space3, ℝ)) :
    stage1BracketGrad (gradHam9Full ζ) (gradHam9Full η) = 0 := by
  rw [gradHam9Full_def η, stage1BracketGrad_add_right, stage1_pb_ham9Full_ham6,
    stage1_pb_ham9Full_ham4, add_zero]

end StageOneNullVectorAndH9

section StageTwoGeneralizedBrackets

/-- Base Poisson bracket `{gf, gg}_{base}` on the `(h_{00}, π^{00}; h_{0i}, π^{0i}; h_{ij}, π^{ij})`
sector remaining after Stage-II reduction. -/
def stage2BaseBracketGrad (gf gg : PhasePoint) : ℝ :=
  ip3 gf.h00 gg.pi00 - ip3 gf.pi00 gg.h00 +
    (1 / 2 : ℝ) * ∑ i, (ip3 (gf.h0 i) (gg.pi0 i) - ip3 (gf.pi0 i) (gg.h0 i)) +
    ∑ i, ∑ j, (ip3 (sym3 gf.h i j) (sym3 gg.pi i j) - ip3 (sym3 gf.pi i j) (sym3 gg.h i j))

/-- Definitional expansion of `stage2BaseBracketGrad`. -/
theorem stage2BaseBracketGrad_def (gf gg : PhasePoint) :
    stage2BaseBracketGrad gf gg =
      ip3 gf.h00 gg.pi00 - ip3 gf.pi00 gg.h00 +
        (1 / 2 : ℝ) * ∑ i, (ip3 (gf.h0 i) (gg.pi0 i) - ip3 (gf.pi0 i) (gg.h0 i)) +
        ∑ i, ∑ j,
          (ip3 (sym3 gf.h i j) (sym3 gg.pi i j) - ip3 (sym3 gf.pi i j) (sym3 gg.h i j)) := by
  rw [stage2BaseBracketGrad]

/-- Antisymmetry of `stage2BaseBracketGrad`. -/
theorem stage2BaseBracketGrad_antisymm (gf gg : PhasePoint) :
    stage2BaseBracketGrad gf gg = -stage2BaseBracketGrad gg gf := by
  simp only [stage2BaseBracketGrad_def, ip3_comm gf.h00, ip3_comm gf.pi00, ip3_comm (gf.h0 _),
    ip3_comm (gf.pi0 _), ip3_comm (sym3 gf.h _ _), ip3_comm (sym3 gf.pi _ _),
    Finset.sum_sub_distrib]; ring

/-- Left zero annihilation for `stage2BaseBracketGrad`. -/
@[simp] theorem stage2BaseBracketGrad_zero_left (gg : PhasePoint) :
    stage2BaseBracketGrad 0 gg = 0 := by simp [stage2BaseBracketGrad_def]

/-- Right zero annihilation for `stage2BaseBracketGrad`. -/
@[simp] theorem stage2BaseBracketGrad_zero_right (gf : PhasePoint) :
    stage2BaseBracketGrad gf 0 = 0 := by
  rw [stage2BaseBracketGrad_antisymm, stage2BaseBracketGrad_zero_left, neg_zero]

/-- Left additivity of `stage2BaseBracketGrad`. -/
theorem stage2BaseBracketGrad_add_left (gf₁ gf₂ gg : PhasePoint) :
    stage2BaseBracketGrad (gf₁ + gf₂) gg =
      stage2BaseBracketGrad gf₁ gg + stage2BaseBracketGrad gf₂ gg := by
  simp [stage2BaseBracketGrad_def, sym3_add, ip3_add_left, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]; ring

/-- Right additivity of `stage2BaseBracketGrad`. -/
theorem stage2BaseBracketGrad_add_right (gf gg₁ gg₂ : PhasePoint) :
    stage2BaseBracketGrad gf (gg₁ + gg₂) =
      stage2BaseBracketGrad gf gg₁ + stage2BaseBracketGrad gf gg₂ := by
  rw [stage2BaseBracketGrad_antisymm, stage2BaseBracketGrad_add_left,
    stage2BaseBracketGrad_antisymm gg₁, stage2BaseBracketGrad_antisymm gg₂]; ring

/-- Left scalar homogeneity of `stage2BaseBracketGrad`. -/
theorem stage2BaseBracketGrad_smul_left (c : ℝ) (gf gg : PhasePoint) :
    stage2BaseBracketGrad (c • gf) gg = c * stage2BaseBracketGrad gf gg := by
  simp [stage2BaseBracketGrad_def, sym3_smul, ip3_smul_left, Finset.sum_sub_distrib,
    ← Finset.mul_sum]; ring

/-- Right scalar homogeneity of `stage2BaseBracketGrad`. -/
theorem stage2BaseBracketGrad_smul_right (c : ℝ) (gf gg : PhasePoint) :
    stage2BaseBracketGrad gf (c • gg) = c * stage2BaseBracketGrad gf gg := by
  rw [stage2BaseBracketGrad_antisymm, stage2BaseBracketGrad_smul_left,
    stage2BaseBracketGrad_antisymm gg]; ring

/-- Left negation of `stage2BaseBracketGrad`. -/
theorem stage2BaseBracketGrad_neg_left (gf gg : PhasePoint) :
    stage2BaseBracketGrad (-gf) gg = -stage2BaseBracketGrad gf gg := by
  rw [← neg_one_smul ℝ gf, stage2BaseBracketGrad_smul_left]; ring

/-- Right negation of `stage2BaseBracketGrad`. -/
theorem stage2BaseBracketGrad_neg_right (gf gg : PhasePoint) :
    stage2BaseBracketGrad gf (-gg) = -stage2BaseBracketGrad gf gg := by
  rw [← neg_one_smul ℝ gg, stage2BaseBracketGrad_smul_right]; ring

/-- Left subtraction of `stage2BaseBracketGrad`. -/
theorem stage2BaseBracketGrad_sub_left (gf₁ gf₂ gg : PhasePoint) :
    stage2BaseBracketGrad (gf₁ - gf₂) gg =
      stage2BaseBracketGrad gf₁ gg - stage2BaseBracketGrad gf₂ gg := by
  rw [sub_eq_add_neg, stage2BaseBracketGrad_add_left, stage2BaseBracketGrad_neg_left]; ring

/-- Right subtraction of `stage2BaseBracketGrad`. -/
theorem stage2BaseBracketGrad_sub_right (gf gg₁ gg₂ : PhasePoint) :
    stage2BaseBracketGrad gf (gg₁ - gg₂) =
      stage2BaseBracketGrad gf gg₁ - stage2BaseBracketGrad gf gg₂ := by
  rw [sub_eq_add_neg, stage2BaseBracketGrad_add_right, stage2BaseBracketGrad_neg_right]; ring

/-- Green-inverted `{h, K}^{**}` pairing contribution: either `sym3 k = 0` (yielding `0`) or
`sym3 h = stage2BracketOp (-μ) u` for a symmetric tensor `u` with `t = ∑ i j, ip3 (sym3 k) u`. -/
def HalfStage2Term (μ : ℝ) (k h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (t : ℝ) : Prop :=
  ((∀ i j, sym3 k i j = 0) ∧ t = 0) ∨
    ∃ u : Fin 3 → Fin 3 → 𝓢(Space3, ℝ), (∀ i j, u i j = u j i) ∧
      (∀ i j, stage2BracketOp (-μ) u i j = sym3 h i j) ∧
      t = ∑ i, ∑ j, ip3 (sym3 k i j) (u i j)

/-- Equivalence unfolding `HalfStage2Term`. -/
theorem halfStage2Term_iff (μ : ℝ) (k h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (t : ℝ) :
    HalfStage2Term μ k h t ↔
      ((∀ i j, sym3 k i j = 0) ∧ t = 0) ∨
        ∃ u : Fin 3 → Fin 3 → 𝓢(Space3, ℝ), (∀ i j, u i j = u j i) ∧
          (∀ i j, stage2BracketOp (-μ) u i j = sym3 h i j) ∧
          t = ∑ i, ∑ j, ip3 (sym3 k i j) (u i j) := Iff.rfl

private lemma stage2BracketOp_all_injective (μ : ℝ) {f g : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hf : ∀ i j, f i j = f j i) (hg : ∀ i j, g i j = g j i)
    (h : stage2BracketOp μ f = stage2BracketOp μ g) : f = g := by
  by_cases hμ : μ = 0
  · subst hμ
    have h0 : ∀ i j x, (f i j x - g i j x) - eta3 i j * ∑ k, (f k k x - g k k x) = 0 := by
      intro i j x
      have hx := congr_arg (fun s : 𝓢(Space3, ℝ) ↦ s x) (congr_fun (congr_fun h i) j)
      simp only [stage2BracketOp_apply, tensorTracePart_apply, symTensorTrace3_apply,
        tensorCurlSym_apply, div_zero, zero_mul, add_zero, Finset.sum_sub_distrib] at hx ⊢
      linarith
    have htr : ∀ x, ∑ k : Fin 3, (f k k x - g k k x) = 0 := fun x ↦ by
      have hs := Finset.sum_eq_zero fun k (_ : k ∈ Finset.univ) ↦ h0 k k x
      simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, eta3_self, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul] at hs ⊢; norm_num at hs; linarith
    ext i j x; have hi := h0 i j x; rw [htr x, mul_zero, sub_zero] at hi; linarith
  · exact stage2BracketOp_injective hμ hf hg h

private lemma stage2BracketOp_neg (μ : ℝ) (u : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    stage2BracketOp μ (-u) i j = -stage2BracketOp μ u i j := by
  ext x; simp only [stage2BracketOp_apply, tensorTracePart_apply, symTensorTrace3_apply,
    tensorCurlSym_apply, Pi.neg_apply, neg_apply, map_neg, mul_neg, Finset.sum_neg_distrib,
    sub_eq_add_neg, ← neg_add]

private lemma stage2BracketOp_add (μ : ℝ) (u₁ u₂ : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    stage2BracketOp μ (u₁ + u₂) i j = stage2BracketOp μ u₁ i j + stage2BracketOp μ u₂ i j := by
  ext x; simp only [stage2BracketOp_apply, tensorTracePart_apply, symTensorTrace3_apply,
    tensorCurlSym_apply, Pi.add_apply, add_apply, map_add, mul_add, Finset.sum_add_distrib]; ring

private lemma stage2BracketOp_smul (μ c : ℝ) (u : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    stage2BracketOp μ (c • u) i j = c • stage2BracketOp μ u i j := by
  ext x; simp [stage2BracketOp_apply, tensorTracePart_apply, symTensorTrace3_apply,
    tensorCurlSym_apply, Finset.mul_sum, mul_add, mul_sub, mul_left_comm]

private lemma stage2BracketOp_zero (μ : ℝ) (i j : Fin 3) : stage2BracketOp μ 0 i j = 0 := by
  ext x; simp [stage2BracketOp_apply, tensorTracePart_apply, symTensorTrace3_apply,
    tensorCurlSym_apply]

/-- Uniqueness of `HalfStage2Term` for `μ ≠ 0` via `stage2BracketOp_injective`. -/
theorem halfStage2Term_unique {μ : ℝ} (hμ : μ ≠ 0) (k h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ))
    {t₁ t₂ : ℝ} (h₁ : HalfStage2Term μ k h t₁) (h₂ : HalfStage2Term μ k h t₂) : t₁ = t₂ := by
  rcases h₁ with ⟨hk, rfl⟩ | ⟨u₁, hu₁, heq₁, rfl⟩ <;>
    rcases h₂ with ⟨hk₂, rfl⟩ | ⟨u₂, hu₂, heq₂, rfl⟩
  · rfl
  · simp [hk]
  · simp [hk₂]
  · rw [stage2BracketOp_injective (neg_ne_zero.mpr hμ) hu₁ hu₂
      (funext fun i ↦ funext fun j ↦ (heq₁ i j).trans (heq₂ i j).symm)]

private lemma halfStage2Term_neg_left {μ : ℝ} {k h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)} {t : ℝ}
    (ht : HalfStage2Term μ k h t) : HalfStage2Term μ (-k) h (-t) := by
  rcases ht with ⟨hk, rfl⟩ | ⟨u, hu, heq, rfl⟩
  · exact Or.inl ⟨fun i j ↦ by simp [sym3_neg, hk], neg_zero⟩
  · exact Or.inr ⟨u, hu, heq, by simp [sym3_neg, ip3_neg_left, Finset.sum_neg_distrib]⟩

private lemma halfStage2Term_neg_right {μ : ℝ} {k h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)} {t : ℝ}
    (ht : HalfStage2Term μ k h t) : HalfStage2Term μ k (-h) (-t) := by
  rcases ht with ⟨hk, rfl⟩ | ⟨u, hu, heq, rfl⟩
  · exact Or.inl ⟨hk, neg_zero⟩
  · exact Or.inr ⟨-u, fun i j ↦ by simp [hu i j], fun i j ↦ by
      rw [stage2BracketOp_neg, heq i j, sym3_neg], by simp [ip3_neg_right, Finset.sum_neg_distrib]⟩

private lemma halfStage2Term_add_left {μ : ℝ} {k₁ k₂ h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    {t₁ t₂ : ℝ} (h₁ : HalfStage2Term μ k₁ h t₁) (h₂ : HalfStage2Term μ k₂ h t₂) :
    HalfStage2Term μ (k₁ + k₂) h (t₁ + t₂) := by
  rcases h₁ with ⟨hk₁, rfl⟩ | ⟨u₁, hu₁, heq₁, rfl⟩ <;>
    rcases h₂ with ⟨hk₂, rfl⟩ | ⟨u₂, hu₂, heq₂, rfl⟩
  · exact Or.inl ⟨fun i j ↦ by simp [sym3_add, hk₁, hk₂], add_zero 0⟩
  · exact Or.inr ⟨u₂, hu₂, heq₂, by simp [sym3_add, hk₁]⟩
  · exact Or.inr ⟨u₁, hu₁, heq₁, by simp [sym3_add, hk₂]⟩
  · rw [stage2BracketOp_all_injective (-μ) hu₁ hu₂
      (funext fun i ↦ funext fun j ↦ (heq₁ i j).trans (heq₂ i j).symm)]
    exact Or.inr ⟨u₂, hu₂, heq₂, by simp [sym3_add, ip3_add_left, Finset.sum_add_distrib]⟩

private lemma halfStage2Term_add_right {μ : ℝ} {k h₁ h₂ : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    {t₁ t₂ : ℝ} (ht₁ : HalfStage2Term μ k h₁ t₁) (ht₂ : HalfStage2Term μ k h₂ t₂) :
    HalfStage2Term μ k (h₁ + h₂) (t₁ + t₂) := by
  rcases ht₁ with ⟨hk, rfl⟩ | ⟨u₁, hu₁, heq₁, rfl⟩ <;>
    rcases ht₂ with ⟨hk₂, rfl⟩ | ⟨u₂, hu₂, heq₂, rfl⟩
  · exact Or.inl ⟨hk, add_zero 0⟩
  · exact Or.inl ⟨hk, by simp [hk]⟩
  · exact Or.inl ⟨hk₂, by simp [hk₂]⟩
  · exact Or.inr ⟨u₁ + u₂, fun i j ↦ by simp [hu₁ i j, hu₂ i j], fun i j ↦ by
      rw [stage2BracketOp_add, heq₁ i j, heq₂ i j, sym3_add],
      by simp [ip3_add_right, Finset.sum_add_distrib]⟩

private lemma halfStage2Term_smul_left (c : ℝ) {μ : ℝ} {k h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    {t : ℝ} (ht : HalfStage2Term μ k h t) : HalfStage2Term μ (c • k) h (c * t) := by
  rcases ht with ⟨hk, rfl⟩ | ⟨u, hu, heq, rfl⟩
  · exact Or.inl ⟨fun i j ↦ by simp [sym3_smul, hk], mul_zero c⟩
  · exact Or.inr ⟨u, hu, heq, by simp [sym3_smul, ip3_smul_left, Finset.mul_sum]⟩

private lemma halfStage2Term_smul_right (c : ℝ) {μ : ℝ} {k h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    {t : ℝ} (ht : HalfStage2Term μ k h t) : HalfStage2Term μ k (c • h) (c * t) := by
  rcases ht with ⟨hk, rfl⟩ | ⟨u, hu, heq, rfl⟩
  · exact Or.inl ⟨hk, mul_zero c⟩
  · exact Or.inr ⟨c • u, fun i j ↦ by simp [hu i j], fun i j ↦ by
      rw [stage2BracketOp_smul, heq i j, sym3_smul], by simp [ip3_smul_right, Finset.mul_sum]⟩

/-- Stage-II generalized bracket relation `{gf, gg}^{**} = val` eliminating `(H₄, H₈)`. -/
def Stage2BracketHolds (μ : ℝ) (gf gg : PhasePoint) (val : ℝ) : Prop :=
  ∃ t1 t2 : ℝ, HalfStage2Term μ gg.K gf.h t1 ∧ HalfStage2Term μ gf.K gg.h t2 ∧
    val = stage2BaseBracketGrad gf gg + t1 - t2

/-- Equivalence unfolding `Stage2BracketHolds`. -/
theorem stage2BracketHolds_iff (μ : ℝ) (gf gg : PhasePoint) (val : ℝ) :
    Stage2BracketHolds μ gf gg val ↔
      ∃ t1 t2 : ℝ, HalfStage2Term μ gg.K gf.h t1 ∧ HalfStage2Term μ gf.K gg.h t2 ∧
        val = stage2BaseBracketGrad gf gg + t1 - t2 := Iff.rfl

/-- Uniqueness of the Stage-II bracket value for `μ ≠ 0`. -/
theorem stage2BracketHolds_unique {μ : ℝ} (hμ : μ ≠ 0) {gf gg : PhasePoint} {v₁ v₂ : ℝ}
    (h₁ : Stage2BracketHolds μ gf gg v₁) (h₂ : Stage2BracketHolds μ gf gg v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨t11, t12, ht11, ht12, rfl⟩
  rcases h₂ with ⟨t21, t22, ht21, ht22, rfl⟩
  rw [halfStage2Term_unique hμ _ _ ht11 ht21, halfStage2Term_unique hμ _ _ ht12 ht22]

/-- Antisymmetry of `Stage2BracketHolds`: `{gf, gg}^{**} = val` implies `{gg, gf}^{**} = -val`. -/
theorem stage2BracketHolds_antisymm {μ : ℝ} {gf gg : PhasePoint} {val : ℝ}
    (h : Stage2BracketHolds μ gf gg val) : Stage2BracketHolds μ gg gf (-val) := by
  rcases h with ⟨t1, t2, ht1, ht2, rfl⟩
  exact ⟨t2, t1, ht2, ht1, by rw [stage2BaseBracketGrad_antisymm gf gg]; ring⟩

/-- Left additivity of `Stage2BracketHolds`. -/
theorem stage2BracketHolds_add_left {μ : ℝ} {gf₁ gf₂ gg : PhasePoint} {v₁ v₂ : ℝ}
    (h₁ : Stage2BracketHolds μ gf₁ gg v₁) (h₂ : Stage2BracketHolds μ gf₂ gg v₂) :
    Stage2BracketHolds μ (gf₁ + gf₂) gg (v₁ + v₂) := by
  rcases h₁ with ⟨t11, t12, ht11, ht12, rfl⟩
  rcases h₂ with ⟨t21, t22, ht21, ht22, rfl⟩
  exact ⟨t11 + t21, t12 + t22, halfStage2Term_add_right ht11 ht21,
    halfStage2Term_add_left ht12 ht22, by rw [stage2BaseBracketGrad_add_left]; ring⟩

/-- Right additivity of `Stage2BracketHolds`. -/
theorem stage2BracketHolds_add_right {μ : ℝ} {gf gg₁ gg₂ : PhasePoint} {v₁ v₂ : ℝ}
    (h₁ : Stage2BracketHolds μ gf gg₁ v₁) (h₂ : Stage2BracketHolds μ gf gg₂ v₂) :
    Stage2BracketHolds μ gf (gg₁ + gg₂) (v₁ + v₂) := by
  have h := stage2BracketHolds_antisymm (stage2BracketHolds_add_left
    (stage2BracketHolds_antisymm h₁) (stage2BracketHolds_antisymm h₂))
  rwa [← neg_add, neg_neg] at h

/-- Left scalar homogeneity of `Stage2BracketHolds`. -/
theorem stage2BracketHolds_smul_left (c : ℝ) {μ : ℝ} {gf gg : PhasePoint} {val : ℝ}
    (h : Stage2BracketHolds μ gf gg val) : Stage2BracketHolds μ (c • gf) gg (c * val) := by
  rcases h with ⟨t1, t2, ht1, ht2, rfl⟩
  exact ⟨c * t1, c * t2, halfStage2Term_smul_right c ht1, halfStage2Term_smul_left c ht2,
    by rw [stage2BaseBracketGrad_smul_left]; ring⟩

/-- Right scalar homogeneity of `Stage2BracketHolds`. -/
theorem stage2BracketHolds_smul_right (c : ℝ) {μ : ℝ} {gf gg : PhasePoint} {val : ℝ}
    (h : Stage2BracketHolds μ gf gg val) : Stage2BracketHolds μ gf (c • gg) (c * val) := by
  have h' := stage2BracketHolds_antisymm
    (stage2BracketHolds_smul_left c (stage2BracketHolds_antisymm h))
  rwa [← mul_neg, neg_neg] at h'

/-- Left negation of `Stage2BracketHolds`. -/
theorem stage2BracketHolds_neg_left {μ : ℝ} {gf gg : PhasePoint} {val : ℝ}
    (h : Stage2BracketHolds μ gf gg val) : Stage2BracketHolds μ (-gf) gg (-val) := by
  simpa using stage2BracketHolds_smul_left (-1) h

/-- Right negation of `Stage2BracketHolds`. -/
theorem stage2BracketHolds_neg_right {μ : ℝ} {gf gg : PhasePoint} {val : ℝ}
    (h : Stage2BracketHolds μ gf gg val) : Stage2BracketHolds μ gf (-gg) (-val) := by
  simpa using stage2BracketHolds_smul_right (-1) h

/-- Componentwise action of the fourth-order denominator `xiOp μ` on a `PhasePoint`. -/
def xiPhase (μ : ℝ) (gf : PhasePoint) : PhasePoint :=
  ⟨xiOp μ gf.h00, fun i ↦ xiOp μ (gf.h0 i), fun i j ↦ xiOp μ (gf.h i j),
    fun i j ↦ xiOp μ (gf.K i j), fun i j ↦ xiOp μ (gf.psi i j), xiOp μ gf.pi00,
    fun i ↦ xiOp μ (gf.pi0 i), fun i j ↦ xiOp μ (gf.pi i j), fun i j ↦ xiOp μ (gf.P i j),
    fun i j ↦ xiOp μ (gf.Lambda i j)⟩

/-- Definitional expansion of `xiPhase`. -/
theorem xiPhase_def (μ : ℝ) (gf : PhasePoint) :
    xiPhase μ gf =
      ⟨xiOp μ gf.h00, fun i ↦ xiOp μ (gf.h0 i), fun i j ↦ xiOp μ (gf.h i j),
        fun i j ↦ xiOp μ (gf.K i j), fun i j ↦ xiOp μ (gf.psi i j), xiOp μ gf.pi00,
        fun i ↦ xiOp μ (gf.pi0 i), fun i j ↦ xiOp μ (gf.pi i j), fun i j ↦ xiOp μ (gf.P i j),
        fun i j ↦ xiOp μ (gf.Lambda i j)⟩ := by rw [xiPhase]

/-- Explicit numerator formula for `Ξ * {gf, gg}^{**}` using `greenNumerator (-μ)`. -/
def xiStage2Bracket (μ : ℝ) (gf gg : PhasePoint) : ℝ :=
  stage2BaseBracketGrad (xiPhase μ gf) gg +
    ∑ i, ∑ j, ip3 (greenNumerator (-μ) (sym3 gf.h) i j) (sym3 gg.K i j) -
    ∑ i, ∑ j, ip3 (sym3 gf.K i j) (greenNumerator (-μ) (sym3 gg.h) i j)

/-- Definitional expansion of `xiStage2Bracket`. -/
theorem xiStage2Bracket_def (μ : ℝ) (gf gg : PhasePoint) :
    xiStage2Bracket μ gf gg =
      stage2BaseBracketGrad (xiPhase μ gf) gg +
        ∑ i, ∑ j, ip3 (greenNumerator (-μ) (sym3 gf.h) i j) (sym3 gg.K i j) -
        ∑ i, ∑ j, ip3 (sym3 gf.K i j) (greenNumerator (-μ) (sym3 gg.h) i j) := by
  rw [xiStage2Bracket]

private lemma xiOp_neg (μ : ℝ) (f : 𝓢(Space3, ℝ)) : xiOp (-μ) f = xiOp μ f := by
  have h4 : (-μ) ^ 4 = μ ^ 4 := by ring
  simp only [xiOp_apply, even_two, Even.neg_pow, h4]

private def sMu (μ : ℝ) : 𝓢(Space3, ℝ) →L[ℝ] 𝓢(Space3, ℝ) :=
  slap3 + (μ ^ 2) • ContinuousLinearMap.id ℝ 𝓢(Space3, ℝ)

private lemma sMu_apply (μ : ℝ) (f : 𝓢(Space3, ℝ)) : sMu μ f = slap3 f + (μ ^ 2) • f := by
  simp only [sMu, add_apply, smul_apply, ContinuousLinearMap.id_apply]

private lemma ip3_sMu_symm (μ : ℝ) (f g : 𝓢(Space3, ℝ)) : ip3 f (sMu μ g) = ip3 (sMu μ f) g := by
  simp only [sMu_apply, ip3_add_right, ip3_add_left, ip3_smul_right, ip3_smul_left,
    ip3_slap3_right]

private lemma ip3_xiOp_symm (μ : ℝ) (f g : 𝓢(Space3, ℝ)) :
    ip3 f (xiOp μ g) = ip3 (xiOp μ f) g := by
  simp only [xiOp_apply, ip3_smul_right, ip3_smul_left, ip3_add_right, ip3_add_left,
    ip3_slap3_right]

private lemma sd3_sMu (μ : ℝ) (i : Fin 3) (f : 𝓢(Space3, ℝ)) :
    sd3 i (sMu μ f) = sMu μ (sd3 i f) := by simp only [sMu_apply, map_add, map_smul, sd3_slap3]

private lemma slap3_sMu (μ : ℝ) (f : 𝓢(Space3, ℝ)) : slap3 (sMu μ f) = sMu μ (slap3 f) := by
  simp only [sMu_apply, map_add, map_smul]

private lemma sum4_swap_eq (F : (Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) →
    (Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    {A B : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)} (h : ∀ i j k l, F A B k l i j = F B A i j k l) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, F A B i j k l) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, F B A i j k l := by
  rw [show (∑ i, ∑ j, ∑ k, ∑ l, F A B i j k l) =
      ∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3, F A B p.1 p.2 q.1 q.2 by
    simp only [Fintype.sum_prod_type], Finset.sum_comm]
  simp only [Fintype.sum_prod_type, h]

private lemma ip3_sd3_sd3_comm (a b : Fin 3) (f g : 𝓢(Space3, ℝ)) :
    ip3 f (sd3 a (sd3 b g)) = ip3 (sd3 a (sd3 b f)) g := by
  rw [ip3_sd3_right, ip3_sd3_right, neg_neg, sd3_comm b a]

private lemma ip3_sd3_sd3_sMu (μ : ℝ) (a b : Fin 3) (f g : 𝓢(Space3, ℝ)) :
    ip3 f (sd3 a (sd3 b (sMu μ g))) = ip3 (sd3 a (sd3 b (sMu μ f))) g := by
  rw [ip3_sd3_sd3_comm, sd3_sMu, sd3_sMu, ip3_sMu_symm]

private lemma ip3_slap3_sMu (μ : ℝ) (f g : 𝓢(Space3, ℝ)) :
    ip3 f (slap3 (sMu μ g)) = ip3 (slap3 (sMu μ f)) g := by
  rw [ip3_slap3_right, ip3_sMu_symm, ← slap3_sMu]

private lemma ip3_sMu_sd3 (μ : ℝ) (m : Fin 3) (f g : 𝓢(Space3, ℝ)) :
    ip3 f (sMu μ (sd3 m g)) = -ip3 (sMu μ (sd3 m f)) g := by
  rw [ip3_sMu_symm, ip3_sd3_right, sd3_sMu]

private lemma ip3_sd3_sd3_sd3 (a b m : Fin 3) (f g : 𝓢(Space3, ℝ)) :
    ip3 f (sd3 a (sd3 b (sd3 m g))) = -ip3 (sd3 b (sd3 a (sd3 m f))) g := by
  rw [ip3_sd3_right, ip3_sd3_right, ip3_sd3_right, neg_neg, sd3_comm m b, sd3_comm m a]

private lemma greenNumerator_eq_sMu (μ : ℝ) (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    greenNumerator μ f i j =
      xiOp μ ((1 / 4 : ℝ) • (f i j + f j i - tensorTracePart f i j)) +
        (μ ^ 2 / 4) • ∑ k : Fin 3, ∑ l : Fin 3,
          ((eta3 i k * eta3 j l + eta3 i l * eta3 j k - eta3 i j * eta3 k l) •
              slap3 (sMu μ (f k l)) +
            eta3 i j • sd3 k (sd3 l (sMu μ (f k l))) +
            eta3 k l • sd3 i (sd3 j (sMu μ (f k l))) -
            (3 : ℝ) • sd3 i (sd3 j (sd3 k (sd3 l (f k l)))) -
            (3 * μ ^ 2 / 4) •
              (eta3 i k • sd3 j (sd3 l (f k l)) + eta3 i l • sd3 j (sd3 k (f k l)) +
                eta3 j k • sd3 i (sd3 l (f k l)) + eta3 j l • sd3 i (sd3 k (f k l))) +
            (μ / 4) • ∑ m : Fin 3,
              ((eps3 i k m * eta3 j l + eps3 j k m * eta3 i l +
                eps3 i l m * eta3 j k + eps3 j l m * eta3 i k) • sMu μ (sd3 m (f k l)) +
               (3 : ℝ) •
                 (eps3 i k m • sd3 j (sd3 l (sd3 m (f k l))) +
                  eps3 j k m • sd3 i (sd3 l (sd3 m (f k l))) +
                  eps3 i l m • sd3 j (sd3 k (sd3 m (f k l))) +
                  eps3 j l m • sd3 i (sd3 k (sd3 m (f k l)))))) := by
  rw [greenNumerator_def]; rfl

private lemma greenNumerator_pairing (μ : ℝ) {A B : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hB : ∀ i j, B i j = B j i) :
    (∑ i : Fin 3, ∑ j : Fin 3, ip3 (A i j) (greenNumerator μ B i j)) =
      (1 / 2 : ℝ) * (∑ i, ∑ j, ip3 (A i j) (xiOp μ (B i j))) -
        (1 / 4 : ℝ) * ip3 (symTensorTrace3 A) (xiOp μ (symTensorTrace3 B)) +
        (μ ^ 2 / 4) *
          ((∑ i, ∑ j, ∑ k, ∑ l,
              (eta3 i k * eta3 j l + eta3 i l * eta3 j k - eta3 i j * eta3 k l) *
                ip3 (A i j) (slap3 (sMu μ (B k l)))) +
            (∑ i, ∑ j, ∑ k, ∑ l,
              (eta3 i j * ip3 (A i j) (sd3 k (sd3 l (sMu μ (B k l)))) +
               eta3 k l * ip3 (A i j) (sd3 i (sd3 j (sMu μ (B k l)))))) -
            3 * (∑ i, ∑ j, ∑ k, ∑ l, ip3 (A i j) (sd3 i (sd3 j (sd3 k (sd3 l (B k l)))))) -
            (3 * μ ^ 2 / 4) * (∑ i, ∑ j, ∑ k, ∑ l,
              (eta3 i k * ip3 (A i j) (sd3 j (sd3 l (B k l))) +
               eta3 i l * ip3 (A i j) (sd3 j (sd3 k (B k l))) +
               eta3 j k * ip3 (A i j) (sd3 i (sd3 l (B k l))) +
               eta3 j l * ip3 (A i j) (sd3 i (sd3 k (B k l))))) +
            (μ / 4) * (∑ i, ∑ j, ∑ k, ∑ l, ∑ m,
              ((eps3 i k m * eta3 j l + eps3 j k m * eta3 i l +
                eps3 i l m * eta3 j k + eps3 j l m * eta3 i k) *
                  ip3 (A i j) (sMu μ (sd3 m (B k l))) +
               3 * (eps3 i k m * ip3 (A i j) (sd3 j (sd3 l (sd3 m (B k l)))) +
                 eps3 j k m * ip3 (A i j) (sd3 i (sd3 l (sd3 m (B k l)))) +
                 eps3 i l m * ip3 (A i j) (sd3 j (sd3 k (sd3 m (B k l)))) +
                 eps3 j l m * ip3 (A i j) (sd3 i (sd3 k (sd3 m (B k l)))))))) := by
  have h0 : (∑ i : Fin 3, ∑ j : Fin 3,
      ip3 (A i j) (xiOp μ ((1 / 4 : ℝ) • (B i j + B j i - tensorTracePart B i j)))) =
      (1 / 2 : ℝ) * (∑ i, ∑ j, ip3 (A i j) (xiOp μ (B i j))) -
        (1 / 4 : ℝ) * ip3 (symTensorTrace3 A) (xiOp μ (symTensorTrace3 B)) := by
    have ht : ∀ i j, (1 / 4 : ℝ) • (B i j + B j i - tensorTracePart B i j) =
        (1 / 2 : ℝ) • B i j - (1 / 4 : ℝ) • (eta3 i j • symTensorTrace3 B) := fun i j ↦ by
      rw [hB j i, tensorTracePart_def]; ext x; simp; ring
    simp_rw [ht, map_sub, map_smul, ip3_sub_right, ip3_smul_right, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_eta3_mul_left, ← ip3_sum_left, ← symTensorTrace3_def]
  simp_rw [greenNumerator_eq_sMu, ip3_add_right, Finset.sum_add_distrib]; rw [h0]
  simp only [ip3_smul_right, ip3_sum_right, ip3_add_right, ip3_sub_right,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, mul_add, mul_sub]
  ring

/-- Formal `L²` self-adjointness of `greenNumerator μ` on symmetric 3D spatial Schwartz
tensors. -/
theorem greenNumerator_selfAdjoint (μ : ℝ) {A B : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i) :
    (∑ i : Fin 3, ∑ j : Fin 3, ip3 (A i j) (greenNumerator μ B i j)) =
      ∑ i : Fin 3, ∑ j : Fin 3, ip3 (greenNumerator μ A i j) (B i j) := by
  simp_rw [ip3_comm (greenNumerator μ A _ _) (B _ _)]
  rw [greenNumerator_pairing μ hB, greenNumerator_pairing μ hA]
  have s0 : (∑ i, ∑ j, ip3 (A i j) (xiOp μ (B i j))) =
      ∑ i, ∑ j, ip3 (B i j) (xiOp μ (A i j)) := Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [ip3_xiOp_symm, ip3_comm]
  have s0b : ip3 (symTensorTrace3 A) (xiOp μ (symTensorTrace3 B)) =
      ip3 (symTensorTrace3 B) (xiOp μ (symTensorTrace3 A)) := by rw [ip3_xiOp_symm, ip3_comm]
  have s1 := sum4_swap_eq (A := A) (B := B)
    (fun X Y i j k l ↦ (eta3 i k * eta3 j l + eta3 i l * eta3 j k - eta3 i j * eta3 k l) *
      ip3 (X i j) (slap3 (sMu μ (Y k l)))) fun i j k l ↦ by
    rw [ip3_slap3_sMu, ip3_comm, eta3_symm k i, eta3_symm l j, eta3_symm k j, eta3_symm l i]; ring
  have s2 := sum4_swap_eq (A := A) (B := B)
    (fun X Y i j k l ↦ eta3 i j * ip3 (X i j) (sd3 k (sd3 l (sMu μ (Y k l)))) +
      eta3 k l * ip3 (X i j) (sd3 i (sd3 j (sMu μ (Y k l))))) fun i j k l ↦ by
    rw [ip3_sd3_sd3_sMu, ip3_sd3_sd3_sMu, ip3_comm _ (B _ _), ip3_comm _ (B _ _)]; ring
  have s3 := sum4_swap_eq (A := A) (B := B)
    (fun X Y i j k l ↦ ip3 (X i j) (sd3 i (sd3 j (sd3 k (sd3 l (Y k l)))))) fun i j k l ↦ by
    rw [ip3_sd3_sd3_comm, ip3_sd3_sd3_comm, ip3_comm]
  have s4 := sum4_swap_eq (A := A) (B := B)
    (fun X Y i j k l ↦ eta3 i k * ip3 (X i j) (sd3 j (sd3 l (Y k l))) +
      eta3 i l * ip3 (X i j) (sd3 j (sd3 k (Y k l))) +
      eta3 j k * ip3 (X i j) (sd3 i (sd3 l (Y k l))) +
      eta3 j l * ip3 (X i j) (sd3 i (sd3 k (Y k l)))) fun i j k l ↦ by
    rw [ip3_sd3_sd3_comm, ip3_sd3_sd3_comm, ip3_sd3_sd3_comm, ip3_sd3_sd3_comm,
      sd3_comm j l, sd3_comm j k, sd3_comm i l, sd3_comm i k, ip3_comm _ (B _ _),
      ip3_comm _ (B _ _), ip3_comm _ (B _ _), ip3_comm _ (B _ _), eta3_symm k i, eta3_symm l i,
      eta3_symm k j, eta3_symm l j]; ring
  have s5 := sum4_swap_eq (A := A) (B := B)
    (fun X Y i j k l ↦ ∑ m, ((eps3 i k m * eta3 j l + eps3 j k m * eta3 i l +
        eps3 i l m * eta3 j k + eps3 j l m * eta3 i k) * ip3 (X i j) (sMu μ (sd3 m (Y k l))) +
      3 * (eps3 i k m * ip3 (X i j) (sd3 j (sd3 l (sd3 m (Y k l)))) +
        eps3 j k m * ip3 (X i j) (sd3 i (sd3 l (sd3 m (Y k l)))) +
        eps3 i l m * ip3 (X i j) (sd3 j (sd3 k (sd3 m (Y k l)))) +
        eps3 j l m * ip3 (X i j) (sd3 i (sd3 k (sd3 m (Y k l)))))))
    fun i j k l ↦ Finset.sum_congr rfl fun m _ ↦ by
      rw [ip3_sMu_sd3, ip3_sd3_sd3_sd3, ip3_sd3_sd3_sd3, ip3_sd3_sd3_sd3, ip3_sd3_sd3_sd3,
        ip3_comm _ (B _ _), ip3_comm _ (B _ _), ip3_comm _ (B _ _), ip3_comm _ (B _ _),
        ip3_comm _ (B _ _), eps3_swap_fst_snd k i m, eps3_swap_fst_snd l i m,
        eps3_swap_fst_snd k j m, eps3_swap_fst_snd l j m, eta3_symm l j, eta3_symm k j,
        eta3_symm l i, eta3_symm k i]; ring
  rw [s0, s0b, s1, s2, s3, s4, s5]

private lemma stage2BracketOp_greenNumerator_all (μ : ℝ) {f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hf : ∀ i j, f i j = f j i) (i j : Fin 3) :
    stage2BracketOp (-μ) (greenNumerator (-μ) f) i j = xiOp μ (f i j) := by
  by_cases hμ : μ = 0
  · subst hμ
    have hz : greenNumerator (-0) f = 0 := by ext a b x; simp [greenNumerator_def, xiOp_apply]
    rw [hz, stage2BracketOp_zero, xiOp_apply]; simp
  · rw [stage2BracketOp_greenNumerator (neg_ne_zero.mpr hμ) hf i j, xiOp_neg]

/-- `Stage2BracketHolds` for `xiPhase μ gf` against any `gg` with `sym3 gg.h = 0`. -/
theorem stage2BracketHolds_of_xiLeft (μ : ℝ) (gf gg : PhasePoint)
    (hh : ∀ i j, sym3 gg.h i j = 0) :
    Stage2BracketHolds μ (xiPhase μ gf) gg (xiStage2Bracket μ gf gg) := by
  have hgn0 : ∀ i j, greenNumerator (-μ) (sym3 gg.h) i j = 0 := fun i j ↦ by
    rw [show sym3 gg.h = 0 from funext fun a ↦ funext fun b ↦ hh a b]
    ext x; simp [greenNumerator_def, tensorTracePart_def, symTensorTrace3_def, xiOp_apply]
  have hsymh : ∀ i j, sym3 (xiPhase μ gf).h i j = xiOp μ (sym3 gf.h i j) := fun i j ↦ by
    simp [xiPhase_def, sym3_def, map_smul, map_add]
  refine ⟨∑ i, ∑ j, ip3 (sym3 gg.K i j) (greenNumerator (-μ) (sym3 gf.h) i j), 0,
    Or.inr ⟨greenNumerator (-μ) (sym3 gf.h), greenNumerator_symm (-μ) (sym3 gf.h),
      fun i j ↦ by rw [hsymh i j, stage2BracketOp_greenNumerator_all μ (sym3_symm gf.h) i j], rfl⟩,
    Or.inr ⟨0, fun _ _ ↦ rfl, fun i j ↦ by rw [stage2BracketOp_zero, hh i j], by simp⟩, ?_⟩
  simp only [xiStage2Bracket_def, hgn0, ip3_zero_right, Finset.sum_const_zero, sub_zero]
  simp_rw [ip3_comm (sym3 gg.K _ _)]

private lemma halfStage2Term_k_zero (μ : ℝ) {k h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hk : ∀ i j, k i j = 0) : HalfStage2Term μ k h 0 :=
  Or.inl ⟨fun i j ↦ by simp [sym3_def, hk], rfl⟩

private lemma halfStage2Term_h_zero (μ : ℝ) {k h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hh : ∀ i j, h i j = 0) : HalfStage2Term μ k h 0 :=
  Or.inr ⟨0, fun _ _ ↦ rfl, fun i j ↦ by simp [stage2BracketOp_zero, sym3_def, hh], by simp⟩

private lemma stage2BracketHolds_of_zero {μ : ℝ} {gf gg : PhasePoint}
    (hkf : ∀ i j, gf.K i j = 0) (hkg : ∀ i j, gg.K i j = 0)
    (hb : stage2BaseBracketGrad gf gg = 0) : Stage2BracketHolds μ gf gg 0 :=
  ⟨0, 0, halfStage2Term_k_zero μ hkg, halfStage2Term_k_zero μ hkf, by simp [hb]⟩

/-- Stage-II bracket `{h_{00}, π^{00}}^{**} = δ³(x - y)`. -/
theorem stage2_pb_h00_pi00 (μ : ℝ) (φ ψ : 𝓢(Space3, ℝ)) :
    Stage2BracketHolds μ (gradSmearH00 φ) (gradSmearPi00 ψ) (ip3 φ ψ) :=
  ⟨0, 0, halfStage2Term_k_zero μ (fun i j ↦ by simp [gradSmearPi00_def]),
    halfStage2Term_k_zero μ (fun i j ↦ by simp [gradSmearH00_def]),
    by simp [stage2BaseBracketGrad_def, gradSmearH00_def, gradSmearPi00_def]⟩

/-- Stage-II bracket `{h_{0a}, π^{0b}}^{**} = (1/2) δ_a^b δ³(x - y)`. -/
theorem stage2_pb_h0_pi0 (μ : ℝ) (a b : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    Stage2BracketHolds μ (gradSmearH0 a φ) (gradSmearPi0 b ψ)
      ((1 / 2 : ℝ) * eta3 a b * ip3 φ ψ) := by
  refine ⟨0, 0, halfStage2Term_k_zero μ (fun i j ↦ by simp [gradSmearPi0_def]),
    halfStage2Term_k_zero μ (fun i j ↦ by simp [gradSmearH0_def]), ?_⟩
  rw [sub_zero, add_zero, show stage2BaseBracketGrad (gradSmearH0 a φ) (gradSmearPi0 b ψ) =
      (1 / 2 : ℝ) * ∑ i : Fin 3, eta3 i b * (eta3 i a * ip3 φ ψ) by
    simp [stage2BaseBracketGrad_def, gradSmearH0_def, gradSmearPi0_def, ip3_smul_left,
      ip3_smul_right]]
  rw [sum_eta3_mul_right b fun i ↦ eta3 i a * ip3 φ ψ, eta3_symm b a, mul_assoc]

/-- Stage-II bracket `{h_{ab}, π^{cd}}^{**} = (1/2)(δ_a^c δ_b^d + δ_b^c δ_a^d) δ³(x - y)`. -/
theorem stage2_pb_h_pi (μ : ℝ) (a b c d : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    Stage2BracketHolds μ (gradSmearH a b φ) (gradSmearPi c d ψ)
      ((1 / 2 : ℝ) * (eta3 a c * eta3 b d + eta3 a d * eta3 b c) * ip3 φ ψ) :=
  ⟨0, 0, halfStage2Term_k_zero μ (fun i j ↦ by simp [gradSmearPi_def]),
    halfStage2Term_h_zero μ (fun i j ↦ by simp [gradSmearPi_def]),
    by simp [stage2BaseBracketGrad_def, gradSmearH_def, gradSmearPi_def,
      sum_ip3_symKron3_symKron3]⟩

/-- Vanishing Stage-II bracket `{K_{ab}, P^{cd}}^{**} = 0`. -/
theorem stage2_pb_K_P (μ : ℝ) (a b c d : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    Stage2BracketHolds μ (gradSmearK a b φ) (gradSmearP c d ψ) 0 :=
  ⟨0, 0, halfStage2Term_h_zero μ (fun i j ↦ by simp [gradSmearK_def]),
    halfStage2Term_h_zero μ (fun i j ↦ by simp [gradSmearP_def]),
    by simp [stage2BaseBracketGrad_def, gradSmearK_def, gradSmearP_def]⟩

/-- Green-inverted Stage-II bracket `Ξ {h_{ab}, K_{cd}}^{**}` matching `\eqref{GB3}`. -/
theorem stage2_pb_h_K_xi (μ : ℝ) (a b c d : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    Stage2BracketHolds μ (gradSmearH a b (xiOp μ φ)) (gradSmearK c d ψ)
      (∑ i, ∑ j, ip3 (symKron3 a b φ i j) (greenNumerator (-μ) (symKron3 c d ψ) i j)) := by
  have hxi : xiPhase μ (gradSmearH a b φ) = gradSmearH a b (xiOp μ φ) := by
    apply PhasePoint.ext <;> first
      | (simp [xiPhase_def, gradSmearH_def]; done)
      | (funext i; simp [xiPhase_def, gradSmearH_def]; done)
      | (funext i j; simp [xiPhase_def, gradSmearH_def, symKron3_def, map_smul])
  have hholds := stage2BracketHolds_of_xiLeft μ (gradSmearH a b φ) (gradSmearK c d ψ)
    fun i j ↦ by simp [gradSmearK_def]
  rw [hxi] at hholds
  have hsh : sym3 (gradSmearH a b φ).h = symKron3 a b φ := by ext i j x; simp [gradSmearH_def]
  have hsk : sym3 (gradSmearK c d ψ).K = symKron3 c d ψ := by ext i j x; simp [gradSmearK_def]
  have hval : xiStage2Bracket μ (gradSmearH a b φ) (gradSmearK c d ψ) =
      ∑ i, ∑ j, ip3 (symKron3 a b φ i j) (greenNumerator (-μ) (symKron3 c d ψ) i j) := by
    rw [xiStage2Bracket_def, hxi, show stage2BaseBracketGrad (gradSmearH a b (xiOp μ φ))
      (gradSmearK c d ψ) = 0 by simp [stage2BaseBracketGrad_def, gradSmearH_def, gradSmearK_def],
      hsh, hsk, (greenNumerator_selfAdjoint (-μ) (symKron3_symm a b φ)
        (symKron3_symm c d ψ)).symm]
    simp [gradSmearH_def]
  rwa [hval] at hholds

/-- Casimir property `{gf, H₄}^{**} = 0` under Stage-II generalized brackets. -/
theorem stage2_pb_H4_eq_zero (μ : ℝ) (gf : PhasePoint) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    Stage2BracketHolds μ gf (gradHam4 M) 0 :=
  ⟨0, 0, halfStage2Term_k_zero μ (fun i j ↦ by simp [gradHam4_def]),
    halfStage2Term_h_zero μ (fun i j ↦ by simp [gradHam4_def]),
    by simp [stage2BaseBracketGrad_def, gradHam4_def]⟩

/-- Casimir property `{gf, H₈}^{**} = 0` whenever `sym3 gf.h` lies in the range of
`stage2BracketOp (-μ)` on symmetric tensors. -/
theorem stage2_pb_H8_of_sol (μ : ℝ) {gf : PhasePoint} (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ))
    (hsol : ∃ u : Fin 3 → Fin 3 → 𝓢(Space3, ℝ), (∀ i j, u i j = u j i) ∧
      ∀ i j, stage2BracketOp (-μ) u i j = sym3 gf.h i j) :
    Stage2BracketHolds μ gf (gradHam8 μ M) 0 := by
  rcases hsol with ⟨u, hu, heq⟩
  have hneg : ∀ i j, sym3 (gradHam8 μ M).K i j = -stage2BracketOp (-μ) (sym3 M) i j := fun i j ↦ by
    rw [gradHam8_def]; dsimp only; change sym3 (-stage2BracketOp (-μ) (sym3 M)) i j = _
    rw [sym3_neg, sym3_eq_self (stage2BracketOp_symm (-μ) (sym3_symm M))]
  refine ⟨∑ i, ∑ j, ip3 (sym3 (gradHam8 μ M).K i j) (u i j), 0,
    Or.inr ⟨u, hu, heq, rfl⟩, halfStage2Term_h_zero μ (fun i j ↦ by simp [gradHam8_def]), ?_⟩
  have hsa : (∑ i, ∑ j, ip3 (sym3 (gradHam8 μ M).K i j) (u i j)) =
      -∑ i, ∑ j, ip3 (sym3 gf.h i j) (sym3 M i j) := by
    simp_rw [hneg, ip3_neg_left, Finset.sum_neg_distrib]
    rw [← stage2BracketOp_ip3_symm (-μ) (sym3_symm M) hu]; simp_rw [heq, ip3_comm (sym3 M _ _)]
  rw [show stage2BaseBracketGrad gf (gradHam8 μ M) =
    ∑ i, ∑ j, ip3 (sym3 gf.h i j) (sym3 M i j) by simp [stage2BaseBracketGrad_def, gradHam8_def],
    hsa]; ring

/-- Casimir property `{gf, H₈}^{**} = 0` whenever `sym3 gf.h = 0`. -/
theorem stage2_pb_H8_of_h_zero (μ : ℝ) {gf : PhasePoint} (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ))
    (hh : ∀ i j, sym3 gf.h i j = 0) : Stage2BracketHolds μ gf (gradHam8 μ M) 0 :=
  stage2_pb_H8_of_sol μ M ⟨0, fun _ _ ↦ rfl, fun i j ↦ by rw [stage2BracketOp_zero, hh i j]⟩

/-- Casimir property `{·, H₈}^{**} = 0` on elementary smeared field gradients. -/
theorem stage2_pb_H8_smear (μ : ℝ) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (a b : Fin 3)
    (φ : 𝓢(Space3, ℝ)) :
    Stage2BracketHolds μ (gradSmearH a b (xiOp μ φ)) (gradHam8 μ M) 0 ∧
      Stage2BracketHolds μ (gradSmearK a b φ) (gradHam8 μ M) 0 ∧
      Stage2BracketHolds μ (gradSmearP a b φ) (gradHam8 μ M) 0 ∧
      Stage2BracketHolds μ (gradSmearPi a b φ) (gradHam8 μ M) 0 ∧
      Stage2BracketHolds μ (gradSmearH00 φ) (gradHam8 μ M) 0 ∧
      Stage2BracketHolds μ (gradSmearPi00 φ) (gradHam8 μ M) 0 ∧
      Stage2BracketHolds μ (gradSmearH0 a φ) (gradHam8 μ M) 0 ∧
      Stage2BracketHolds μ (gradSmearPi0 a φ) (gradHam8 μ M) 0 :=
  ⟨stage2_pb_H8_of_sol μ M ⟨greenNumerator (-μ) (symKron3 a b φ), greenNumerator_symm (-μ) _,
      fun i j ↦ by
        rw [stage2BracketOp_greenNumerator_all μ (symKron3_symm a b φ) i j, gradSmearH_def,
          sym3_symKron3, symKron3_def, map_smul, ← symKron3_def]⟩,
    stage2_pb_H8_of_h_zero μ M fun i j ↦ by simp [gradSmearK_def],
    stage2_pb_H8_of_h_zero μ M fun i j ↦ by simp [gradSmearP_def],
    stage2_pb_H8_of_h_zero μ M fun i j ↦ by simp [gradSmearPi_def],
    stage2_pb_H8_of_h_zero μ M fun i j ↦ by simp [gradSmearH00_def],
    stage2_pb_H8_of_h_zero μ M fun i j ↦ by simp [gradSmearPi00_def],
    stage2_pb_H8_of_h_zero μ M fun i j ↦ by simp [gradSmearH0_def],
    stage2_pb_H8_of_h_zero μ M fun i j ↦ by simp [gradSmearPi0_def]⟩

/-- Vanishing Stage-II brackets among `{H₇, H₁, H₂, H₇, H₉^{full}}`. -/
theorem stage2_pb_ham7_eq_zero_of_prim (μ : ℝ) (θ θ' : Fin 3 → 𝓢(Space3, ℝ))
    (φ ζ : 𝓢(Space3, ℝ)) :
    Stage2BracketHolds μ (gradHam7 θ) (gradHam1 φ) 0 ∧
      Stage2BracketHolds μ (gradHam7 θ) (gradHam2 θ') 0 ∧
      Stage2BracketHolds μ (gradHam7 θ) (gradHam7 θ') 0 ∧
      Stage2BracketHolds μ (gradHam7 θ) (gradHam9Full ζ) 0 := by
  have hK7 : ∀ i j, (gradHam7 θ).K i j = 0 := fun i j ↦ by simp [gradHam7_def]
  have hK9 : ∀ i j, (gradHam9Full ζ).K i j = 0 := fun i j ↦ by
    simp [gradHam9Full_def, gradHam6_def, gradHam4_def]
  refine ⟨stage2BracketHolds_of_zero hK7 (fun i j ↦ by simp [gradHam1_def]) ?_,
    stage2BracketHolds_of_zero hK7 (fun i j ↦ by simp [gradHam2_def]) ?_,
    stage2BracketHolds_of_zero hK7 (fun i j ↦ by simp [gradHam7_def]) ?_,
    stage2BracketHolds_of_zero hK7 hK9 ?_⟩
  · simp [stage2BaseBracketGrad_def, gradHam7_def, gradHam1_def]
  · simp [stage2BaseBracketGrad_def, gradHam7_def, gradHam2_def]
  · simp [stage2BaseBracketGrad_def, gradHam7_def]
  · have hsym : ∀ a b, sym3 (fun i j ↦ eta3 i j • slap3 ζ - sd3 i (sd3 j ζ)) a b =
        eta3 a b • slap3 ζ - sd3 a (sd3 b ζ) :=
      sym3_eq_self fun u v ↦ by simp [eta3_symm u v, sd3_comm u v]
    rw [stage2BaseBracketGrad_antisymm, show stage2BaseBracketGrad (gradHam9Full ζ) (gradHam7 θ) =
        stage1BracketGrad (gradHam6 ζ) (gradHam7 θ) by
      simp only [stage2BaseBracketGrad_def, stage1BracketGrad_eq, gradHam9Full_def, gradHam7_def,
        gradHam6_def, gradHam4_def, Pi.zero_apply, PhasePoint.add_h00, PhasePoint.add_pi00,
        PhasePoint.add_h0, PhasePoint.add_pi0, PhasePoint.add_h, PhasePoint.add_pi, zero_add,
        add_zero, ip3_zero_right, sub_self, sym3_zero, Finset.sum_const_zero, mul_zero, hsym],
      stage1_pb_ham6_ham7, neg_zero]

/-- Vanishing Stage-II brackets among `{H₉^{full}, H₁, H₂, H₇, H₉^{full}}`. -/
theorem stage2_pb_ham9Full_eq_zero_of_prim (μ : ℝ) (ζ η φ : 𝓢(Space3, ℝ))
    (θ : Fin 3 → 𝓢(Space3, ℝ)) :
    Stage2BracketHolds μ (gradHam9Full ζ) (gradHam1 φ) 0 ∧
      Stage2BracketHolds μ (gradHam9Full ζ) (gradHam2 θ) 0 ∧
      Stage2BracketHolds μ (gradHam9Full ζ) (gradHam7 θ) 0 ∧
      Stage2BracketHolds μ (gradHam9Full ζ) (gradHam9Full η) 0 := by
  have hK9 : ∀ ζ' i j, (gradHam9Full ζ').K i j = 0 := fun ζ' i j ↦ by
    simp [gradHam9Full_def, gradHam6_def, gradHam4_def]
  refine ⟨stage2BracketHolds_of_zero (hK9 ζ) (fun i j ↦ by simp [gradHam1_def]) ?_,
    stage2BracketHolds_of_zero (hK9 ζ) (fun i j ↦ by simp [gradHam2_def]) ?_,
    by simpa using stage2BracketHolds_antisymm (stage2_pb_ham7_eq_zero_of_prim μ θ θ φ ζ).2.2.2,
    stage2BracketHolds_of_zero (hK9 ζ) (hK9 η) ?_⟩ <;>
    simp [stage2BaseBracketGrad_def, gradHam9Full_def, gradHam6_def, gradHam4_def,
      gradHam1_def, gradHam2_def]

end StageTwoGeneralizedBrackets

section StageTwoClosure

private lemma sum_eta3_smul_left' {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (i : Fin 3) (g : Fin 3 → M) : (∑ k : Fin 3, eta3 i k • g k) = g i := by
  simp [eta3_def]

private lemma sum3_eps3_symm_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    (s : Fin 3 → Fin 3 → Fin 3 → M) (hs : ∀ l a b, s a b l = s b a l) :
    ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, eps3 j k l • s j k l = 0 := by
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have hc : ∀ j k : Fin 3, eps3 j k l • s j k l = eps3 l j k • s j k l := fun j k ↦ by
    rw [eps3_cyclic j k l, eps3_cyclic k l j]
  simp_rw [hc]; exact sum_eps3_symm_zero (fun a b ↦ hs l a b) l

private lemma div_canonicalHamGrad_h_eq_zero (μ : ℝ) (z : PhasePoint) (i : Fin 3) :
    ∑ j : Fin 3, sd3 j ((canonicalHamGrad μ z).h i j) = 0 := by
  rw [canonicalHamGrad_def]; dsimp only
  simp only [map_sub, map_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin 3, sd3 j (sd3 i (sd3 j z.h00))) -
      ∑ j : Fin 3, sd3 j (eta3 i j • slap3 z.h00) = 0 := by
    rw [show (∑ j, sd3 j (sd3 i (sd3 j z.h00))) = sd3 i (slap3 z.h00) by
        simp_rw [sd3_comm _ i, ← map_sum, ← slap3_eq_sum_sd3],
      show (∑ j, sd3 j (eta3 i j • slap3 z.h00)) = sd3 i (slap3 z.h00) by
        simp_rw [map_smul]; exact sum_eta3_smul_left' i _, sub_self]
  have h2 : (∑ j : Fin 3, sd3 j ((2 : ℝ) • ricci3 z.h i j)) -
      ∑ j : Fin 3, sd3 j (eta3 i j • ricciScalar3 z.h) = 0 := by
    rw [show (∑ j, sd3 j (eta3 i j • ricciScalar3 z.h)) = sd3 i (ricciScalar3 z.h) by
      simp_rw [map_smul]; exact sum_eta3_smul_left' i _]
    exact div_ricci3_eq_half_grad_ricciScalar3 z.h i
  have h34 : (∑ j : Fin 3, sd3 j ((1 / μ) • ∑ k, ∑ l, ∑ m,
        (eps3 i k l • sd3 j (sd3 k (sd3 m (z.h l m))) +
          eps3 j k l • sd3 i (sd3 k (sd3 m (z.h l m)))))) -
      (∑ j : Fin 3, sd3 j ((1 / μ) • ∑ k, ∑ l,
        (eps3 i k l • sd3 k (slap3 (z.h l j)) + eps3 j k l • sd3 k (slap3 (z.h l i))))) = 0 := by
    simp_rw [map_smul, ← Finset.smul_sum, ← smul_sub]
    rw [← smul_zero (1 / μ)]; congr 1
    simp_rw [map_sum, map_add, map_smul, Finset.sum_add_distrib]
    have h3a : (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
        eps3 i k l • sd3 j (sd3 j (sd3 k (sd3 m (z.h l m))))) =
        ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
          eps3 i k l • sd3 k (slap3 (sd3 m (z.h l m))) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp_rw [← Finset.smul_sum, ← slap3_eq_sum_sd3, sd3_slap3]
    have h3b : (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
        eps3 j k l • sd3 j (sd3 i (sd3 k (sd3 m (z.h l m))))) = 0 := by
      simp_rw [← Finset.smul_sum]
      exact sum3_eps3_symm_zero (fun a b l ↦ ∑ m : Fin 3, sd3 a (sd3 i (sd3 b (sd3 m (z.h l m)))))
        fun l a b ↦ Finset.sum_congr rfl fun m _ ↦ by
          rw [sd3_comm a i, sd3_comm b i, sd3_comm a b]
    have h4a : (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        eps3 i k l • sd3 j (sd3 k (slap3 (z.h l j)))) =
        ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
          eps3 i k l • sd3 k (slap3 (sd3 m (z.h l m))) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [sd3_comm m k, sd3_slap3]
    have h4b : (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        eps3 j k l • sd3 j (sd3 k (slap3 (z.h l i)))) = 0 :=
      sum3_eps3_symm_zero (fun a b l ↦ sd3 a (sd3 b (slap3 (z.h l i))))
        fun l a b ↦ sd3_comm a b (slap3 (z.h l i))
    rw [h3a, h3b, h4a, h4b, add_zero, sub_self]
  rw [h1, h2, zero_add, zero_add]; simpa only [Finset.sum_add_distrib] using h34

/-- Off-shell Stage-II bracket `{H₇[θ], H₀}^{**} = 0` at symmetric phase points using the
3D contracted Bianchi identity `div_ricci3_eq_half_grad_ricciScalar3`. -/
theorem stage2_pb_ham7_canonicalHam (μ : ℝ) (θ : Fin 3 → 𝓢(Space3, ℝ))
    {z : PhasePoint} (hz : IsSymmPhase z) :
    Stage2BracketHolds μ (gradHam7 θ) (canonicalHamGrad μ z) 0 := by
  refine ⟨0, 0, halfStage2Term_h_zero μ (fun i j ↦ by simp [gradHam7_def]),
    halfStage2Term_k_zero μ (fun i j ↦ by simp [gradHam7_def]), ?_⟩
  have hcSymm := (isSymmPhase_iff _).mp (isSymmPhase_canonicalHamGrad μ hz)
  have hneg : ∀ a b, sym3 (fun i j ↦ -sym3 (fun u v ↦ sd3 v (θ u)) i j) a b =
      -sym3 (fun u v ↦ sd3 v (θ u)) a b := fun a b ↦ by
    change sym3 (-sym3 (fun u v ↦ sd3 v (θ u))) a b = _; rw [sym3_neg, sym3_sym3]
  have h1 : stage2BaseBracketGrad (gradHam7 θ) (canonicalHamGrad μ z) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ip3 (sym3 (fun a b ↦ sd3 b (θ a)) i j) ((canonicalHamGrad μ z).h i j) := by
    simp only [stage2BaseBracketGrad_def, gradHam7_def, Pi.zero_apply, ip3_zero_left, sub_self,
      sym3_zero, Finset.sum_const_zero, mul_zero, add_zero, zero_add, sym3_eq_self hcSymm.1, hneg,
      ip3_neg_left, zero_sub, neg_neg]
  rw [sub_zero, add_zero, h1, sum_ip3_sym3_left hcSymm.1]
  simp_rw [ip3_sd3_left, Finset.sum_neg_distrib, ← ip3_sum_right,
    div_canonicalHamGrad_h_eq_zero μ z, ip3_zero_right, Finset.sum_const_zero, neg_zero]

/-- Integration-by-parts equivalence
`H₇[∂ζ] = -∫ ζ ∂_i ∂_j π^{ij}` matching `-∂_i H₇^{0i}` in `\eqref{dH8}`. -/
theorem ham7_sd3_eq_neg_div_div (ζ : 𝓢(Space3, ℝ)) (z : PhasePoint) :
    ham7 (fun i ↦ sd3 i ζ) z = ip3 ζ (-∑ i : Fin 3, ∑ j : Fin 3, sd3 i (sd3 j (z.pi i j))) := by
  simp only [ham7_def, ip3_sum_right, ip3_sd3_left, Finset.sum_neg_distrib, ip3_neg_right]

/-- Off-shell Stage-II bracket `{H₉^{full}[ζ], H₀}^{**} = H₇[∂ζ]` at symmetric phase points. -/
theorem stage2_pb_ham9Full_canonicalHam (μ : ℝ) (ζ : 𝓢(Space3, ℝ))
    {z : PhasePoint} (hz : IsSymmPhase z) :
    Stage2BracketHolds μ (gradHam9Full ζ) (canonicalHamGrad μ z) (ham7 (fun i ↦ sd3 i ζ) z) := by
  have hz_sym := (isSymmPhase_iff z).mp hz
  have hcSymm := (isSymmPhase_iff _).mp (isSymmPhase_canonicalHamGrad μ hz)
  let u : Fin 3 → Fin 3 → 𝓢(Space3, ℝ) := fun i j ↦ -((1 / 2 : ℝ) • sd3 i (sd3 j ζ))
  have hu : ∀ i j, u i j = u j i := fun i j ↦ by simp [u, sd3_comm i j]
  have heq : ∀ i j, stage2BracketOp (-μ) u i j = sym3 (gradHam9Full ζ).h i j := fun i j ↦ by
    change stage2BracketOp (-μ) (-(fun a b ↦ (1 / 2 : ℝ) • sd3 a (sd3 b ζ))) i j = _
    rw [stage2BracketOp_neg, stage2BracketOp_half_hess, sym3_eq_self (fun a b ↦ by
      simp [gradHam9Full_def, gradHam6_def, gradHam4_def, eta3_symm a b, sd3_comm a b])]
    ext x; simp [gradHam9Full_def, gradHam6_def, gradHam4_def]
  refine ⟨∑ i, ∑ j, ip3 (sym3 (canonicalHamGrad μ z).K i j) (u i j), 0,
    Or.inr ⟨u, hu, heq, rfl⟩,
    halfStage2Term_k_zero μ (fun i j ↦ by simp [gradHam9Full_def, gradHam6_def, gradHam4_def]), ?_⟩
  have hsc : ricciScalar3 (fun i j ↦ sd3 i (z.h0 j) + sd3 j (z.h0 i)) = 0 := by
    simp only [ricciScalar3_def, map_add, Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin 3, ∑ j : Fin 3, sd3 i (sd3 j (sd3 i (z.h0 j)))) =
        ∑ i : Fin 3, slap3 (sd3 i (z.h0 i)) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [sd3_comm _ j]; rw [← map_sum, ← slap3_eq_sum_sd3, sd3_slap3]
    rw [hs1, show (∑ i, ∑ j, sd3 i (sd3 j (sd3 j (z.h0 i)))) = ∑ i, slap3 (sd3 i (z.h0 i))
      from Finset.sum_congr rfl fun i _ ↦ by rw [← map_sum, ← slap3_eq_sum_sd3, sd3_slap3],
      sub_self]
  have hbase : stage2BaseBracketGrad (gradHam9Full ζ) (canonicalHamGrad μ z) =
      2 * ∑ i : Fin 3, ∑ j : Fin 3, ip3 (eta3 i j • slap3 ζ - sd3 i (sd3 j ζ)) (z.K i j) := by
    rw [gradHam9Full_def, stage2BaseBracketGrad_add_left]
    rw [show stage2BaseBracketGrad (gradHam4 (fun i j ↦ (1 / 2 : ℝ) • sd3 i (sd3 j ζ)))
      (canonicalHamGrad μ z) = 0 by simp [stage2BaseBracketGrad_def, gradHam4_def], add_zero]
    have hp : sym3 (canonicalHamGrad μ z).pi = fun i j ↦
        (2 : ℝ) • z.K i j + (sd3 i (z.h0 j) + sd3 j (z.h0 i)) := by
      ext i j x; rw [sym3_eq_self hcSymm.2.2.2.1]; simp [canonicalHamGrad_def]; ring
    have h6s : sym3 (gradHam6 ζ).h = fun i j ↦ eta3 i j • slap3 ζ - sd3 i (sd3 j ζ) :=
      funext fun i ↦ funext fun j ↦ by rw [sym3_eq_self (gradHam6_h_symm ζ)]; simp [gradHam6_def]
    simp only [stage2BaseBracketGrad_def, h6s, hp]
    simp only [gradHam6_def, Pi.zero_apply, ip3_zero_left, sub_self, sym3_zero,
      Finset.sum_const_zero, mul_zero, zero_add, add_zero, sub_zero, ip3_add_right,
      ip3_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hg0 : (∑ i : Fin 3, ∑ j : Fin 3, ip3 (eta3 i j • slap3 ζ - sd3 i (sd3 j ζ))
        (sd3 i (z.h0 j) + sd3 j (z.h0 i))) = 0 := by
      have hric := ip3_ricciScalar3_eq ζ (fun i j ↦ sd3 i (z.h0 j) + sd3 j (z.h0 i))
      rw [hsc, ip3_zero_right] at hric
      simp only [ip3_sub_left, Finset.sum_sub_distrib] at hric ⊢; linarith
    simp only [ip3_add_right, Finset.sum_add_distrib] at hg0; rw [hg0, add_zero]
  have ht1 : (∑ i : Fin 3, ∑ j : Fin 3, ip3 (sym3 (canonicalHamGrad μ z).K i j) (u i j)) =
      -2 * ∑ i : Fin 3, ∑ j : Fin 3, ip3 (eta3 i j • slap3 ζ - sd3 i (sd3 j ζ)) (z.K i j) +
        ham7 (fun i ↦ sd3 i ζ) z := by
    have hKc : sym3 (canonicalHamGrad μ z).K =
        fun i j ↦ (2 : ℝ) • (z.pi i j - stage2BracketOp (-μ) z.K i j) := by
      ext i j x; rw [sym3_eq_self hcSymm.2.1]; simp [canonicalHamGrad_def]
    have hsplit : (∑ i : Fin 3, ∑ j : Fin 3, ip3 (sym3 (canonicalHamGrad μ z).K i j) (u i j)) =
        -(∑ i : Fin 3, ∑ j : Fin 3, ip3 (z.pi i j) (sd3 i (sd3 j ζ))) +
          ∑ i : Fin 3, ∑ j : Fin 3, ip3 (stage2BracketOp (-μ) z.K i j) (sd3 i (sd3 j ζ)) := by
      have hterm : ∀ i j, ip3 (sym3 (canonicalHamGrad μ z).K i j) (u i j) =
          -ip3 (z.pi i j) (sd3 i (sd3 j ζ)) +
            ip3 (stage2BracketOp (-μ) z.K i j) (sd3 i (sd3 j ζ)) := fun i j ↦ by
        rw [hKc]; dsimp only [u]
        rw [ip3_smul_left, ip3_neg_right, ip3_smul_right, ip3_sub_left]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hM : (∑ i : Fin 3, ∑ j : Fin 3,
        ip3 (stage2BracketOp (-μ) z.K i j) (sd3 i (sd3 j ζ))) =
        -2 * ∑ i : Fin 3, ∑ j : Fin 3,
          ip3 (eta3 i j • slap3 ζ - sd3 i (sd3 j ζ)) (z.K i j) := by
      simp_rw [show ∀ i j, ip3 (stage2BracketOp (-μ) z.K i j) (sd3 i (sd3 j ζ)) =
          2 * ip3 (stage2BracketOp (-μ) z.K i j) ((1 / 2 : ℝ) • sd3 i (sd3 j ζ))
        from fun _ _ ↦ by rw [ip3_smul_right]; ring, ← Finset.mul_sum]
      rw [← stage2BracketOp_ip3_symm (-μ) hz_sym.2.1
        (fun i j ↦ show (1 / 2 : ℝ) • sd3 i (sd3 j ζ) = (1 / 2 : ℝ) • sd3 j (sd3 i ζ)
          by rw [sd3_comm i j])]
      simp_rw [stage2BracketOp_half_hess, ip3_comm (z.K _ _), ip3_sub_left, ip3_smul_left,
        Finset.sum_sub_distrib]; ring
    have hpi : -(∑ i : Fin 3, ∑ j : Fin 3, ip3 (z.pi i j) (sd3 i (sd3 j ζ))) =
        ham7 (fun i ↦ sd3 i ζ) z := by
      rw [ham7_def, Finset.sum_comm]
      have ht : ∀ j i, ip3 (z.pi i j) (sd3 i (sd3 j ζ)) = -ip3 (sd3 j ζ) (sd3 i (z.pi i j)) :=
        fun j i ↦ by rw [ip3_comm, ip3_sd3_left]
      simp_rw [ht, Finset.sum_neg_distrib, neg_neg]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← ip3_sum_right]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hz_sym.2.2.2.1 i j]
    rw [hsplit, hM, hpi]; ring
  rw [sub_zero, hbase, ht1]; ring

/-- Off-shell Stage-II bracket `{H₉^{full}[ζ], H₀}^{**} = -∫ ζ ∂_i H₇^{0i}` matching
`\eqref{dH8}`. -/
theorem stage2_pb_ham9Full_canonicalHam_eq_div (μ : ℝ) (ζ : 𝓢(Space3, ℝ))
    {z : PhasePoint} (hz : IsSymmPhase z) :
    Stage2BracketHolds μ (gradHam9Full ζ) (canonicalHamGrad μ z)
      (ip3 ζ (-∑ i : Fin 3, ∑ j : Fin 3, sd3 i (sd3 j (z.pi i j)))) := by
  rw [← ham7_sd3_eq_neg_div_div]; exact stage2_pb_ham9Full_canonicalHam μ ζ hz

/-- Off-shell Stage-II bracket `{H₉[ζ], H₀}^{**} = H₇[∂ζ]` for reduced `ham9`. -/
theorem stage2_pb_ham9_canonicalHam (μ : ℝ) (ζ : 𝓢(Space3, ℝ))
    {z : PhasePoint} (hz : IsSymmPhase z) :
    Stage2BracketHolds μ (gradHam9 ζ) (canonicalHamGrad μ z) (ham7 (fun i ↦ sd3 i ζ) z) := by
  rcases stage2_pb_ham9Full_canonicalHam μ ζ hz with ⟨t1, t2, ht1, ht2, hv⟩
  have h1 : (gradHam9 ζ).h = (gradHam9Full ζ).h := by
    ext i j x; simp [gradHam9_def, gradHam9Full_def, gradHam4_def]
  have h2 : (gradHam9 ζ).K = (gradHam9Full ζ).K := by
    ext i j x; simp [gradHam9_def, gradHam9Full_def, gradHam4_def]
  exact ⟨t1, t2, h1 ▸ ht1, h2 ▸ ht2, by
    simpa [stage2BaseBracketGrad_def, gradHam9_def, gradHam9Full_def, gradHam4_def] using hv⟩

/-- Stage-II fundamental differential `dF` evaluated as a `Prop` relation across
`(H₀, H₁, H₂, H₇, H₉^{full})` matching `\eqref{FD2}`. -/
def stage2FundDiff (gf : PhasePoint) (μ : ℝ) (z : PhasePoint) (dt : ℝ)
    (ω1 : 𝓢(Space3, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Space3, ℝ)) (ω9 : 𝓢(Space3, ℝ)) (val : ℝ) : Prop :=
  ∃ v0 v1 v2 v7 v9 : ℝ,
    Stage2BracketHolds μ gf (canonicalHamGrad μ z) v0 ∧
    Stage2BracketHolds μ gf (gradHam1 ω1) v1 ∧ Stage2BracketHolds μ gf (gradHam2 ω2) v2 ∧
    Stage2BracketHolds μ gf (gradHam7 ω7) v7 ∧ Stage2BracketHolds μ gf (gradHam9Full ω9) v9 ∧
    val = v0 * dt + v1 + v2 + v7 + v9

/-- Equivalence unfolding `stage2FundDiff`. -/
theorem stage2FundDiff_iff (gf : PhasePoint) (μ : ℝ) (z : PhasePoint) (dt : ℝ)
    (ω1 : 𝓢(Space3, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Space3, ℝ)) (ω9 : 𝓢(Space3, ℝ)) (val : ℝ) :
    stage2FundDiff gf μ z dt ω1 ω2 ω7 ω9 val ↔
      ∃ v0 v1 v2 v7 v9 : ℝ,
        Stage2BracketHolds μ gf (canonicalHamGrad μ z) v0 ∧
        Stage2BracketHolds μ gf (gradHam1 ω1) v1 ∧ Stage2BracketHolds μ gf (gradHam2 ω2) v2 ∧
        Stage2BracketHolds μ gf (gradHam7 ω7) v7 ∧ Stage2BracketHolds μ gf (gradHam9Full ω9) v9 ∧
        val = v0 * dt + v1 + v2 + v7 + v9 := Iff.rfl

/-- Uniqueness of the Stage-II fundamental differential `stage2FundDiff` for `μ ≠ 0`. -/
theorem stage2FundDiff_unique {μ : ℝ} (hμ : μ ≠ 0) {gf z : PhasePoint} {dt : ℝ}
    {ω1 : 𝓢(Space3, ℝ)} {ω2 ω7 : Fin 3 → 𝓢(Space3, ℝ)} {ω9 : 𝓢(Space3, ℝ)} {val₁ val₂ : ℝ}
    (h₁ : stage2FundDiff gf μ z dt ω1 ω2 ω7 ω9 val₁)
    (h₂ : stage2FundDiff gf μ z dt ω1 ω2 ω7 ω9 val₂) : val₁ = val₂ := by
  rcases h₁ with ⟨a0, a1, a2, a7, a9, ha0, ha1, ha2, ha7, ha9, rfl⟩
  rcases h₂ with ⟨b0, b1, b2, b7, b9, hb0, hb1, hb2, hb7, hb9, rfl⟩
  rw [stage2BracketHolds_unique hμ ha0 hb0, stage2BracketHolds_unique hμ ha1 hb1,
    stage2BracketHolds_unique hμ ha2 hb2, stage2BracketHolds_unique hμ ha7 hb7,
    stage2BracketHolds_unique hμ ha9 hb9]

/-- Stage-II involutive closure `dH₇ = 0` (`\eqref{dH7}`) at any symmetric phase point. -/
theorem stage2_fundDiff_ham7 (μ : ℝ) (θ : Fin 3 → 𝓢(Space3, ℝ))
    {z : PhasePoint} (hz : IsSymmPhase z) (dt : ℝ)
    (ω1 : 𝓢(Space3, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Space3, ℝ)) (ω9 : 𝓢(Space3, ℝ)) :
    stage2FundDiff (gradHam7 θ) μ z dt ω1 ω2 ω7 ω9 0 :=
  let hp := stage2_pb_ham7_eq_zero_of_prim μ θ ω7 ω1 ω9
  ⟨0, 0, 0, 0, 0, stage2_pb_ham7_canonicalHam μ θ hz, hp.1,
    (stage2_pb_ham7_eq_zero_of_prim μ θ ω2 ω1 ω9).2.1, hp.2.2.1, hp.2.2.2, by ring⟩

/-- Stage-II fundamental differential `dH₉ = H₇[∂ζ] dt` matching `-∂_i H₇^{0i} dt` in
`\eqref{dH8}`. -/
theorem stage2_fundDiff_ham9Full (μ : ℝ) (ζ : 𝓢(Space3, ℝ))
    {z : PhasePoint} (hz : IsSymmPhase z) (dt : ℝ)
    (ω1 : 𝓢(Space3, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Space3, ℝ)) (ω9 : 𝓢(Space3, ℝ)) :
    stage2FundDiff (gradHam9Full ζ) μ z dt ω1 ω2 ω7 ω9 (ham7 (fun i ↦ sd3 i ζ) z * dt) :=
  let hp := stage2_pb_ham9Full_eq_zero_of_prim μ ζ ω9 ω1 ω2
  ⟨ham7 (fun i ↦ sd3 i ζ) z, 0, 0, 0, 0, stage2_pb_ham9Full_canonicalHam μ ζ hz,
    hp.1, hp.2.1, (stage2_pb_ham9Full_eq_zero_of_prim μ ζ ω9 ω1 ω7).2.2.1, hp.2.2.2, by ring⟩

/-- Stage-II involutive closure `dH₉ = 0` on the constraint surface `H₇ = 0`. -/
theorem stage2_fundDiff_ham9Full_eq_zero (μ : ℝ) (ζ : 𝓢(Space3, ℝ))
    {z : PhasePoint} (hz : IsSymmPhase z) (h7 : ∀ i : Fin 3, ∑ j : Fin 3, sd3 j (z.pi i j) = 0)
    (dt : ℝ) (ω1 : 𝓢(Space3, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Space3, ℝ)) (ω9 : 𝓢(Space3, ℝ)) :
    stage2FundDiff (gradHam9Full ζ) μ z dt ω1 ω2 ω7 ω9 0 := by
  have h0 : ham7 (fun i ↦ sd3 i ζ) z * dt = 0 := by simp [ham7_def, h7]
  simpa only [h0] using stage2_fundDiff_ham9Full μ ζ hz dt ω1 ω2 ω7 ω9

end StageTwoClosure

end

end Papers.arxiv_2301_00787
