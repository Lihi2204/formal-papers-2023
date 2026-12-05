module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "The Joint Bidiagonalization of a
   Matrix Pair with Inaccurate Inner Iterations", arXiv:2303.06943,
   https://arxiv.org/abs/2303.06943, DOI: https://doi.org/10.1137/22m1541083. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06943.Defs

/-!
# Inaccurate Inner Iterations, Loss of Orthogonality, and the rJBD Step

Formalization of Section 3 of Haibo Li, *The Joint Bidiagonalization of a Matrix Pair with
Inaccurate Inner Iterations* (`arXiv:2303.06943`), lines 244–412:

1. **Theorem 3.1**: outer recurrence with
   `\tilde{g}_i ∈ R(Q)`, Paige backward perturbation `\widetilde{E}_i`, Higham
   bounds, and unconditional inner error bounds for JBD and rJBD.
2. **Theorem 3.2**: first-step orthogonality loss, reduced recurrences, and coupled recurrences
   for `\mu_{j,i} = u_jᵀ u_i` and `\nu_{j,i} = \tilde{v}_jᵀ \tilde{v}_i`.
3. **Algorithm 3.1**: starting-vector normalization (`alg2_init_vtilde`),
   `0`-step initialization (`ReorthJBD.init`), and inductive CGS extension (`ReorthJBD.extendCGS`,
   `ReorthJBD.extend_cgs_step`).

## Main declarations

* `Papers.arxiv_2303_06943.InaccurateJBD.utilde`, `InaccurateJBD.rbar`, `InaccurateJBD.rtilde`,
  `InaccurateJBD.Etilde`, `InaccurateJBD.eq_g_i`, `InaccurateJBD.spectralNorm_Etilde`,
  `InaccurateJBD.eq_3_3`, `InaccurateJBD.eq_3_4`, `InaccurateJBD.norm_gtilde_le_div`,
  `InaccurateJBD.norm_gtilde_le_bound_g`, `InaccurateJBD.thm_3_1`
* `Papers.arxiv_2303_06943.ReorthJBD.norm_gtilde_le_div`, `ReorthJBD.norm_g_le_div`,
  `ReorthJBD.norm_gtilde_le_bound_g`, `ReorthJBD.norm_g_le_bound_g`,
  `ReorthJBD.norm_g_le_two_mul`, `ReorthJBD.norm_g_le_four_mul`
* `Papers.arxiv_2303_06943.InaccurateJBD.first_step_orth_loss`, `InaccurateJBD.μ`,
  `InaccurateJBD.ν`, `InaccurateJBD.recur1`, `InaccurateJBD.recur2`, `InaccurateJBD.loss1`,
  `InaccurateJBD.loss2`, `InaccurateJBD.thm_3_2`
* `Papers.arxiv_2303_06943.alg2_init_vtilde`, `ReorthJBD.init`, `ReorthJBD.nextURaw`,
  `ReorthJBD.nextUhatRaw`, `ReorthJBD.vtilde_isOrthonormalCols`, `ReorthJBD.extendCGS`,
  `ReorthJBD.extend_cgs_step`

## Source correspondence

Corresponds to `manuscript.tex`, Section 3, lines 244–412
(`\label{stop}`, `\label{3.2}`–`\label{3.4}`).

## Formalization Notes

* In Theorem 3.2 (`\label{thm3.2}`, equation `\label{loss2}`, `manuscript.tex:330`), the first
  right-hand term is printed as `\alpha_i \mu_{ji}` instead of `\alpha_j \mu_{ji}`. Premultiplying
  `\beta_i v_{i+1} = Q_Aᵀ u_i - \alpha_i v_i - Qᵀ \tilde{g}_i` by `v_jᵀ` yields `v_jᵀ Q_Aᵀ u_i =
  (Q_A v_j)ᵀ u_i = \alpha_j \mu_{ji} + \beta_{j-1} \mu_{j-1,i}`, refuted in
  `Papers.arxiv_2303_06943.erratum_thm3_2_loss2` and repaired in `InaccurateJBD.loss2`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2303_06943

/-! ### 1. Inner Iteration Perturbation Analysis and Theorem 3.1 -/

section Theorem31

private lemma toEuclideanLin_toLp {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ) (x : Fin d₂ → ℝ) :
    M.toEuclideanLin (WithLp.toLp 2 x) = WithLp.toLp 2 (M *ᵥ x) := rfl

private lemma toLp_sub {d : ℕ} (x y : Fin d → ℝ) :
    WithLp.toLp 2 x - WithLp.toLp 2 y = WithLp.toLp 2 (x - y) := rfl

private lemma norm_proj_sub_le_div_aux {m p n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) {u_i : Fin m → ℝ} (hu : ‖WithLp.toLp 2 u_i‖ = 1)
    (zbar_i : Fin n → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1)
    (hstop :
      let rbar := Fin.append u_i (0 : Fin p → ℝ) - Matrix.stackRows A L *ᵥ zbar_i
      ‖(Matrix.stackRows A L)ᵀ.toEuclideanLin (WithLp.toLp 2 rbar)‖ ≤
        τ * Matrix.spectralNorm (Matrix.stackRows A L) * ‖WithLp.toLp 2 rbar‖) :
    let C := Matrix.stackRows A L
    let utilde := Fin.append u_i (0 : Fin p → ℝ)
    ‖WithLp.toLp 2 (C *ᵥ (C.pinv *ᵥ utilde) - C *ᵥ zbar_i)‖ ≤
      C.pinvL2CondNumber * τ / (1 - C.pinvL2CondNumber * τ) ∧
    ‖WithLp.toLp 2 (C *ᵥ (C.pinv *ᵥ utilde) - C *ᵥ zbar_i)‖ ≤ 3 * C.pinvL2CondNumber * τ +
      2 * (C.pinvL2CondNumber * τ) ^ 2 / (1 - C.pinvL2CondNumber * τ) := by
  intro C utilde
  let b : EuclideanSpace ℝ (Fin (m + p)) := WithLp.toLp 2 utilde
  let x_bar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 zbar_i
  have hb_norm : ‖b‖ = 1 := by rw [norm_append_zero_bot, hu]
  have hvec : (C * C.pinv).toEuclideanLin b - C.toEuclideanLin x_bar =
      WithLp.toLp 2 (C *ᵥ (C.pinv *ᵥ utilde) - C *ᵥ zbar_i) := by
    change WithLp.toLp 2 ((C * C.pinv) *ᵥ utilde - C *ᵥ zbar_i) = _; rw [Matrix.mulVec_mulVec]
  have h1 := (Matrix.norm_rangeProj_sub_le_of_lsqr_stop C b x_bar hτ hκτ hstop).2
  have h2 := Matrix.norm_rangeProj_sub_le_three_mul C b x_bar hτ hκτ hstop
  rw [hvec, hb_norm, mul_one] at h1 h2; exact ⟨h1, h2⟩

namespace InaccurateJBD

variable {m p n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
  {qr : CompactQR A L} {τ : ℝ}

/-- Zero-padded outer vector `\tilde{u}_i = [u_i; 0_p] ∈ ℝ^{m+p}` in `\label{ls}`. -/
def utilde (jbd : InaccurateJBD A L qr τ k) (i : Fin k) : Fin (m + p) → ℝ :=
  Fin.append (jbd.u i) (0 : Fin p → ℝ)

/-- Approximate inner least-squares residual `\bar{r}_i = \tilde{u}_i - C \bar{z}_i`. -/
def rbar (jbd : InaccurateJBD A L qr τ k) (i : Fin k) : Fin (m + p) → ℝ :=
  jbd.utilde i - Matrix.stackRows A L *ᵥ jbd.zbar i

/-- Exact inner least-squares residual `\tilde{r}_i = \tilde{u}_i - C \tilde{z}_i`. -/
noncomputable def rtilde (jbd : InaccurateJBD A L qr τ k) (i : Fin k) : Fin (m + p) → ℝ :=
  jbd.utilde i - Matrix.stackRows A L *ᵥ jbd.ztilde i

/-- Paige–Saunders rank-at-most-one backward perturbation `\widetilde{E}_i` for `\label{3.2}`. -/
noncomputable def Etilde (jbd : InaccurateJBD A L qr τ k) (i : Fin k) :
    Matrix (Fin (m + p)) (Fin n) ℝ :=
  Matrix.lsqrBackwardPerturb (Matrix.stackRows A L) (WithLp.toLp 2 (jbd.utilde i))
    (WithLp.toLp 2 (jbd.zbar i))

/-- Definitional expansion of `InaccurateJBD.utilde`. -/
theorem utilde_def (jbd : InaccurateJBD A L qr τ k) (i : Fin k) :
    jbd.utilde i = Fin.append (jbd.u i) (0 : Fin p → ℝ) := by rfl

/-- Definitional expansion of `InaccurateJBD.rbar`. -/
theorem rbar_def (jbd : InaccurateJBD A L qr τ k) (i : Fin k) :
    jbd.rbar i = jbd.utilde i - Matrix.stackRows A L *ᵥ jbd.zbar i := by rfl

/-- Definitional expansion of `InaccurateJBD.rtilde`. -/
theorem rtilde_def (jbd : InaccurateJBD A L qr τ k) (i : Fin k) :
    jbd.rtilde i = jbd.utilde i - Matrix.stackRows A L *ᵥ jbd.ztilde i := by rfl

/-- Definitional expansion of `InaccurateJBD.Etilde`. -/
theorem Etilde_def (jbd : InaccurateJBD A L qr τ k) (i : Fin k) :
    jbd.Etilde i = Matrix.lsqrBackwardPerturb (Matrix.stackRows A L)
      (WithLp.toLp 2 (jbd.utilde i)) (WithLp.toLp 2 (jbd.zbar i)) := by rfl

/-- Unit Euclidean 2-norm `\|\tilde{u}_i\| = 1`. -/
theorem norm_utilde (jbd : InaccurateJBD A L qr τ k) (i : Fin k) :
    ‖WithLp.toLp 2 (jbd.utilde i)‖ = 1 := by
  rw [jbd.utilde_def, norm_append_zero_bot, jbd.u_norm i]

/-- Norm bound `\|\tilde{z}_i\| ≤ \|C⁺\|` (`manuscript.tex:298`). -/
theorem norm_ztilde_le_spectralNorm_pinv (jbd : InaccurateJBD A L qr τ k) (i : Fin k) :
    ‖WithLp.toLp 2 (jbd.ztilde i)‖ ≤ Matrix.spectralNorm (Matrix.stackRows A L).pinv := by
  rw [jbd.ztilde_def, ← jbd.utilde_def, ← toEuclideanLin_toLp]
  exact (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans_eq
    (by rw [jbd.norm_utilde i, mul_one])

/-- Norm bound `\|\tilde{r}_i\| ≤ 1` (`manuscript.tex:298`). -/
theorem norm_rtilde_le_one (jbd : InaccurateJBD A L qr τ k) (i : Fin k) :
    ‖WithLp.toLp 2 (jbd.rtilde i)‖ ≤ 1 := by
  refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  let C := Matrix.stackRows A L
  let b := WithLp.toLp 2 (jbd.utilde i)
  have hpyth := Matrix.norm_sq_residual_eq_add C b 0
  have hrt : b - (C * C.pinv).toEuclideanLin b = WithLp.toLp 2 (jbd.rtilde i) := by
    change WithLp.toLp 2 (jbd.utilde i - (C * C.pinv) *ᵥ jbd.utilde i) = _
    rw [jbd.rtilde_def, jbd.ztilde_def, ← jbd.utilde_def, Matrix.mulVec_mulVec]
  simp only [map_zero, sub_zero] at hpyth
  rw [hrt, show b = WithLp.toLp 2 (jbd.utilde i) from rfl, jbd.norm_utilde i] at hpyth
  linarith [sq_nonneg ‖(C * C.pinv).toEuclideanLin b‖]

/-- Outer vector recurrence `\label{g_i}` together with range membership `\tilde{g}_i ∈ R(Q)`. -/
theorem eq_g_i (jbd : InaccurateJBD A L qr τ k) (i : Fin k) :
    jbd.β i • jbd.vtilde i.succ =
      (qr.Q * qr.Qᵀ) *ᵥ Fin.append (jbd.u i) (0 : Fin p → ℝ) -
        jbd.α i • jbd.vtilde i.castSucc - jbd.gtilde i ∧
      ∃ g_i : Fin n → ℝ, jbd.gtilde i = qr.Q *ᵥ g_i :=
  ⟨by rw [jbd.step_vtilde i, jbd.gtilde_eq_proj_sub i]; abel, jbd.g i, jbd.gtilde_eq_Q_mulVec_g i⟩

/-- Paige backward optimality: `\bar{z}_i` solves the perturbed LS problem. -/
theorem isLeastSquaresSol_zbar (jbd : InaccurateJBD A L qr τ k) (i : Fin k) :
    (Matrix.stackRows A L + jbd.Etilde i).IsLeastSquaresSol
      (WithLp.toLp 2 (jbd.utilde i)) (WithLp.toLp 2 (jbd.zbar i)) := by
  rw [jbd.Etilde_def]; exact Matrix.isLeastSquaresSol_add_lsqrBackwardPerturb _ _ _

/-- Exact spectral norm `\|\widetilde{E}_i\| = \|Cᵀ \bar{r}_i\| / \|\bar{r}_i\|` when `\bar{r}_i`
is nonzero (`manuscript.tex:282–283`). -/
theorem spectralNorm_Etilde (jbd : InaccurateJBD A L qr τ k) (i : Fin k) :
    Matrix.spectralNorm (jbd.Etilde i) = if WithLp.toLp 2 (jbd.rbar i) = 0 then 0
      else ‖(Matrix.stackRows A L)ᵀ.toEuclideanLin (WithLp.toLp 2 (jbd.rbar i))‖ /
        ‖WithLp.toLp 2 (jbd.rbar i)‖ := by
  rw [jbd.Etilde_def, Matrix.spectralNorm_lsqrBackwardPerturb, toEuclideanLin_toLp, toLp_sub,
    ← jbd.rbar_def]

/-- Relative spectral-norm bound `\|\widetilde{E}_i\| ≤ τ \|C\|` (`manuscript.tex:282–283`). -/
theorem spectralNorm_Etilde_le (jbd : InaccurateJBD A L qr τ k) (i : Fin k) :
    Matrix.spectralNorm (jbd.Etilde i) ≤ τ * Matrix.spectralNorm (Matrix.stackRows A L) := by
  rw [jbd.spectralNorm_Etilde]; split_ifs with hr
  · exact mul_nonneg jbd.τ_nonneg (Matrix.spectralNorm_nonneg _)
  · exact (div_le_iff₀ (norm_pos_iff.mpr hr)).mpr (jbd.stop_criterion i)

/-- When `κ(C) τ < 1`, `(C + \widetilde{E}_i)⁺ \tilde{u}_i = \bar{z}_i`. -/
theorem pinv_add_Etilde_mulVec_utilde (jbd : InaccurateJBD A L qr τ k) (i : Fin k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1) :
    (Matrix.stackRows A L + jbd.Etilde i).pinv *ᵥ jbd.utilde i = jbd.zbar i :=
  Matrix.mulVec_injective_add_of_pinvL2CondNumber_mul_lt_one qr.mulVec_injective_C
    (jbd.spectralNorm_Etilde_le i) hκτ <| by
    rw [Matrix.mulVec_mulVec]; exact (congrArg WithLp.ofLp
      (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp (jbd.isLeastSquaresSol_zbar i))).symm

/-- Under Galerkin orthogonality `⟪\bar{r}_i, C \bar{z}_i⟫ = 0`, `\widetilde{E}_i \bar{z}_i = 0`
and `\tilde{u}_i - (C + \widetilde{E}_i) \bar{z}_i = \bar{r}_i` (`manuscript.tex:284`). -/
theorem Etilde_residual_eq_of_inner_eq_zero (jbd : InaccurateJBD A L qr τ k) (i : Fin k)
    (horth : ⟪WithLp.toLp 2 (jbd.rbar i),
      (Matrix.stackRows A L).toEuclideanLin (WithLp.toLp 2 (jbd.zbar i))⟫_ℝ = 0) :
    jbd.Etilde i *ᵥ jbd.zbar i = 0 ∧
      jbd.utilde i - (Matrix.stackRows A L + jbd.Etilde i) *ᵥ jbd.zbar i = jbd.rbar i := by
  have h := Matrix.add_lsqrBackwardPerturb_residual_eq_of_inner_eq_zero (Matrix.stackRows A L)
    (WithLp.toLp 2 (jbd.utilde i)) (WithLp.toLp 2 (jbd.zbar i)) horth
  rw [← jbd.Etilde_def] at h; exact ⟨congrArg WithLp.ofLp h.1, congrArg WithLp.ofLp h.2⟩

/-- Forward perturbation bound on `\|\tilde{z}_i - \bar{z}_i\|` (non-divided `\label{3.3}`). -/
theorem norm_ztilde_sub_zbar_le (jbd : InaccurateJBD A L qr τ k) (i : Fin k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1) :
    ‖WithLp.toLp 2 (jbd.ztilde i - jbd.zbar i)‖ ≤
      ((Matrix.stackRows A L).pinvL2CondNumber * τ /
        (1 - (Matrix.stackRows A L).pinvL2CondNumber * τ)) *
        (‖WithLp.toLp 2 (jbd.ztilde i)‖ +
          Matrix.spectralNorm (Matrix.stackRows A L).pinv * ‖WithLp.toLp 2 (jbd.rtilde i)‖) := by
  have h := Matrix.norm_pinv_add_apply_sub_le qr.mulVec_injective_C jbd.τ_nonneg
    (jbd.spectralNorm_Etilde_le i) hκτ (WithLp.toLp 2 (jbd.utilde i))
  rwa [toEuclideanLin_toLp, toEuclideanLin_toLp, jbd.pinv_add_Etilde_mulVec_utilde i hκτ,
    jbd.utilde_def, ← jbd.ztilde_def, ← jbd.utilde_def, toEuclideanLin_toLp, toLp_sub,
    toLp_sub, ← jbd.rtilde_def] at h

/-- Higham relative forward perturbation bound `\label{3.3}` (`manuscript.tex:286–287`). -/
theorem eq_3_3 (jbd : InaccurateJBD A L qr τ k) (i : Fin k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1) (hzt : jbd.ztilde i ≠ 0) :
    ‖WithLp.toLp 2 (jbd.ztilde i - jbd.zbar i)‖ / ‖WithLp.toLp 2 (jbd.ztilde i)‖ ≤
      ((Matrix.stackRows A L).pinvL2CondNumber * τ /
        (1 - (Matrix.stackRows A L).pinvL2CondNumber * τ)) *
        (1 + (Matrix.stackRows A L).pinvL2CondNumber * ‖WithLp.toLp 2 (jbd.rtilde i)‖ /
          (Matrix.spectralNorm (Matrix.stackRows A L) * ‖WithLp.toLp 2 (jbd.ztilde i)‖)) := by
  set C := Matrix.stackRows A L
  have hne_fin : Nonempty (Fin n) := by
    by_contra hempty; rw [not_nonempty_iff] at hempty; exact hzt (Subsingleton.elim _ _)
  have hC_ne : C ≠ 0 := fun h0 ↦ by
    obtain ⟨j₀⟩ := hne_fin
    have heq : (Pi.single j₀ (1 : ℝ) : Fin n → ℝ) = 0 := qr.mulVec_injective_C <| by
      change C *ᵥ Pi.single j₀ 1 = C *ᵥ 0; rw [h0, Matrix.zero_mulVec, Matrix.zero_mulVec]
    simpa using congrFun heq j₀
  have hSN_ne : Matrix.spectralNorm C ≠ 0 := mt (Matrix.spectralNorm_eq_zero_iff C).mp hC_ne
  have hzt_pos : 0 < ‖WithLp.toLp 2 (jbd.ztilde i)‖ :=
    norm_pos_iff.mpr fun h0 ↦ hzt (congrArg WithLp.ofLp h0)
  have hzt_ne : ‖WithLp.toLp 2 (jbd.ztilde i)‖ ≠ 0 := hzt_pos.ne'
  have h := jbd.norm_ztilde_sub_zbar_le i hκτ
  rw [← Matrix.pinvL2CondNumber_div_spectralNorm_of_ne_zero hC_ne] at h
  exact (div_le_iff₀ hzt_pos).mpr (h.trans_eq (by dsimp only [C]; field_simp))

/-- Higham residual perturbation bound `\label{3.4}` (`manuscript.tex:288–289`) under Galerkin
orthogonality `⟪\bar{r}_i, C \bar{z}_i⟫ = 0`. -/
theorem eq_3_4 (jbd : InaccurateJBD A L qr τ k) (i : Fin k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1)
    (horth : ⟪WithLp.toLp 2 (jbd.rbar i),
      (Matrix.stackRows A L).toEuclideanLin (WithLp.toLp 2 (jbd.zbar i))⟫_ℝ = 0) :
    ‖WithLp.toLp 2 (jbd.rtilde i - jbd.rbar i)‖ ≤
      2 * (Matrix.stackRows A L).pinvL2CondNumber * τ := by
  let C := Matrix.stackRows A L
  let b := WithLp.toLp 2 (jbd.utilde i)
  have h := (Matrix.norm_residual_add_sub_le qr.mulVec_injective_C jbd.τ_nonneg
    (jbd.spectralNorm_Etilde_le i) hκτ b).2
  have h1 : b - C.toEuclideanLin (C.pinv.toEuclideanLin b) = WithLp.toLp 2 (jbd.rtilde i) := by
    rw [show b = WithLp.toLp 2 (jbd.utilde i) from rfl, toEuclideanLin_toLp C.pinv, jbd.utilde_def,
      ← jbd.ztilde_def, toEuclideanLin_toLp, toLp_sub, ← jbd.utilde_def, ← jbd.rtilde_def]
  have h2 : b - (C + jbd.Etilde i).toEuclideanLin ((C + jbd.Etilde i).pinv.toEuclideanLin b) =
      WithLp.toLp 2 (jbd.rbar i) := by
    rw [show b = WithLp.toLp 2 (jbd.utilde i) from rfl,
      toEuclideanLin_toLp (C + jbd.Etilde i).pinv, jbd.pinv_add_Etilde_mulVec_utilde i hκτ,
      toEuclideanLin_toLp, toLp_sub, (jbd.Etilde_residual_eq_of_inner_eq_zero i horth).2]
  rwa [h1, h2, toLp_sub, show b = WithLp.toLp 2 (jbd.utilde i) from rfl,
    jbd.norm_utilde i, mul_one] at h

/-- Sharp unconditional inner error bound `\|\tilde{g}_i\| ≤ κ(C) τ / (1 - κ(C) τ)`. -/
theorem norm_gtilde_le_div (jbd : InaccurateJBD A L qr τ k) (i : Fin k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1) :
    ‖WithLp.toLp 2 (jbd.gtilde i)‖ ≤ (Matrix.stackRows A L).pinvL2CondNumber * τ /
      (1 - (Matrix.stackRows A L).pinvL2CondNumber * τ) := by
  rw [jbd.gtilde_def, jbd.ztilde_def]
  exact (norm_proj_sub_le_div_aux A L (jbd.u_norm i) _ jbd.τ_nonneg hκτ (jbd.stop_criterion i)).1

/-- Sharp unconditional reduced inner error bound `\|g_i\| ≤ κ(C) τ / (1 - κ(C) τ)`. -/
theorem norm_g_le_div (jbd : InaccurateJBD A L qr τ k) (i : Fin k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1) :
    ‖WithLp.toLp 2 (jbd.g i)‖ ≤ (Matrix.stackRows A L).pinvL2CondNumber * τ /
      (1 - (Matrix.stackRows A L).pinvL2CondNumber * τ) :=
  (jbd.norm_g_eq_norm_gtilde i).trans_le (jbd.norm_gtilde_le_div i hκτ)

/-- Explicit `3 κ(C) τ + 2 (κ(C) τ)^2 / (1 - κ(C) τ)` inner error bound `\label{bound_g}`. -/
theorem norm_gtilde_le_bound_g (jbd : InaccurateJBD A L qr τ k) (i : Fin k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1) :
    ‖WithLp.toLp 2 (jbd.gtilde i)‖ ≤ 3 * (Matrix.stackRows A L).pinvL2CondNumber * τ +
      2 * ((Matrix.stackRows A L).pinvL2CondNumber * τ) ^ 2 /
        (1 - (Matrix.stackRows A L).pinvL2CondNumber * τ) := by
  rw [jbd.gtilde_def, jbd.ztilde_def]
  exact (norm_proj_sub_le_div_aux A L (jbd.u_norm i) _ jbd.τ_nonneg hκτ (jbd.stop_criterion i)).2

/-- Explicit `\label{bound_g}` bound for the reduced inner error `g_i = Qᵀ \tilde{g}_i`. -/
theorem norm_g_le_bound_g (jbd : InaccurateJBD A L qr τ k) (i : Fin k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1) :
    ‖WithLp.toLp 2 (jbd.g i)‖ ≤ 3 * (Matrix.stackRows A L).pinvL2CondNumber * τ +
      2 * ((Matrix.stackRows A L).pinvL2CondNumber * τ) ^ 2 /
        (1 - (Matrix.stackRows A L).pinvL2CondNumber * τ) :=
  (jbd.norm_g_eq_norm_gtilde i).trans_le (jbd.norm_gtilde_le_bound_g i hκτ)

/-- **Theorem 3.1** (`\label{thm3.1}`, `manuscript.tex:253–265`). -/
theorem thm_3_1 (jbd : InaccurateJBD A L qr τ k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1) (i : Fin k) :
    (∃ g_i : Fin n → ℝ, jbd.gtilde i = qr.Q *ᵥ g_i) ∧
      jbd.β i • jbd.vtilde i.succ =
        (qr.Q * qr.Qᵀ) *ᵥ Fin.append (jbd.u i) (0 : Fin p → ℝ) -
          jbd.α i • jbd.vtilde i.castSucc - jbd.gtilde i ∧
      ‖WithLp.toLp 2 (jbd.gtilde i)‖ ≤ 3 * (Matrix.stackRows A L).pinvL2CondNumber * τ +
        2 * ((Matrix.stackRows A L).pinvL2CondNumber * τ) ^ 2 /
          (1 - (Matrix.stackRows A L).pinvL2CondNumber * τ) :=
  ⟨(jbd.eq_g_i i).2, (jbd.eq_g_i i).1, jbd.norm_gtilde_le_bound_g i hκτ⟩

end InaccurateJBD

namespace ReorthJBD

variable {m p n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
  {qr : CompactQR A L} {τ : ℝ}

/-- Sharp inner error bound `\|\tilde{g}_i\| ≤ κ(C) τ / (1 - κ(C) τ)` for rJBD. -/
theorem norm_gtilde_le_div (rjbd : ReorthJBD A L qr τ k) (i : Fin k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1) :
    ‖WithLp.toLp 2 (rjbd.gtilde i)‖ ≤ (Matrix.stackRows A L).pinvL2CondNumber * τ /
      (1 - (Matrix.stackRows A L).pinvL2CondNumber * τ) := by
  rw [rjbd.gtilde_def, rjbd.ztilde_def]
  exact (norm_proj_sub_le_div_aux A L (rjbd.u_norm i) _ rjbd.τ_nonneg hκτ (rjbd.stop_criterion i)).1

/-- Sharp reduced inner error bound `\|g_i\| ≤ κ(C) τ / (1 - κ(C) τ)` for rJBD. -/
theorem norm_g_le_div (rjbd : ReorthJBD A L qr τ k) (i : Fin k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1) :
    ‖WithLp.toLp 2 (rjbd.g i)‖ ≤ (Matrix.stackRows A L).pinvL2CondNumber * τ /
      (1 - (Matrix.stackRows A L).pinvL2CondNumber * τ) :=
  (rjbd.norm_g_eq_norm_gtilde i).trans_le (rjbd.norm_gtilde_le_div i hκτ)

/-- Explicit `\label{bound_g}` bound on `\|\tilde{g}_i\|` for rJBD (`manuscript.tex:391`). -/
theorem norm_gtilde_le_bound_g (rjbd : ReorthJBD A L qr τ k) (i : Fin k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1) :
    ‖WithLp.toLp 2 (rjbd.gtilde i)‖ ≤ 3 * (Matrix.stackRows A L).pinvL2CondNumber * τ +
      2 * ((Matrix.stackRows A L).pinvL2CondNumber * τ) ^ 2 /
        (1 - (Matrix.stackRows A L).pinvL2CondNumber * τ) := by
  rw [rjbd.gtilde_def, rjbd.ztilde_def]
  exact (norm_proj_sub_le_div_aux A L (rjbd.u_norm i) _ rjbd.τ_nonneg hκτ (rjbd.stop_criterion i)).2

/-- Explicit `\label{bound_g}` bound on `\|g_i\|` for rJBD (`manuscript.tex:391, 424`). -/
theorem norm_g_le_bound_g (rjbd : ReorthJBD A L qr τ k) (i : Fin k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1) :
    ‖WithLp.toLp 2 (rjbd.g i)‖ ≤ 3 * (Matrix.stackRows A L).pinvL2CondNumber * τ +
      2 * ((Matrix.stackRows A L).pinvL2CondNumber * τ) ^ 2 /
        (1 - (Matrix.stackRows A L).pinvL2CondNumber * τ) :=
  (rjbd.norm_g_eq_norm_gtilde i).trans_le (rjbd.norm_gtilde_le_bound_g i hκτ)

/-- Linearized `2 κ(C) τ` bound on `\|\tilde{g}_i\|` when `κ(C) τ ≤ 1 / 2`. -/
theorem norm_gtilde_le_two_mul (rjbd : ReorthJBD A L qr τ k) (i : Fin k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ ≤ 1 / 2) :
    ‖WithLp.toLp 2 (rjbd.gtilde i)‖ ≤ 2 * (Matrix.stackRows A L).pinvL2CondNumber * τ := by
  set α := (Matrix.stackRows A L).pinvL2CondNumber * τ
  have hα0 : 0 ≤ α := mul_nonneg (Matrix.pinvL2CondNumber_nonneg _) rjbd.τ_nonneg
  have hdiv : α / (1 - α) ≤ 2 * α := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  exact (rjbd.norm_gtilde_le_div i (by linarith)).trans (hdiv.trans_eq (by simp only [α]; ring))

/-- Linearized `2 κ(C) τ` bound on `\|g_i\|` when `κ(C) τ ≤ 1 / 2`. -/
theorem norm_g_le_two_mul (rjbd : ReorthJBD A L qr τ k) (i : Fin k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ ≤ 1 / 2) :
    ‖WithLp.toLp 2 (rjbd.g i)‖ ≤ 2 * (Matrix.stackRows A L).pinvL2CondNumber * τ :=
  (rjbd.norm_g_eq_norm_gtilde i).trans_le (rjbd.norm_gtilde_le_two_mul i hκτ)

/-- Linearized `4 κ(C) τ` bound on `\|\tilde{g}_i\|` when `κ(C) τ ≤ 1 / 2`. -/
theorem norm_gtilde_le_four_mul (rjbd : ReorthJBD A L qr τ k) (i : Fin k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ ≤ 1 / 2) :
    ‖WithLp.toLp 2 (rjbd.gtilde i)‖ ≤ 4 * (Matrix.stackRows A L).pinvL2CondNumber * τ := by
  linarith [rjbd.norm_gtilde_le_two_mul i hκτ,
    mul_nonneg (Matrix.pinvL2CondNumber_nonneg (Matrix.stackRows A L)) rjbd.τ_nonneg]

/-- Linearized `4 κ(C) τ` bound on `\|g_i\|` when `κ(C) τ ≤ 1 / 2`. -/
theorem norm_g_le_four_mul (rjbd : ReorthJBD A L qr τ k) (i : Fin k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ ≤ 1 / 2) :
    ‖WithLp.toLp 2 (rjbd.g i)‖ ≤ 4 * (Matrix.stackRows A L).pinvL2CondNumber * τ :=
  (rjbd.norm_g_eq_norm_gtilde i).trans_le (rjbd.norm_gtilde_le_four_mul i hκτ)

end ReorthJBD

end Theorem31

/-! ### 2. Loss of Orthogonality and Repaired Theorem 3.2 -/

section Theorem32

private lemma dotProduct_mulVec_transpose {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ)
    (u : Fin d₁ → ℝ) (v : Fin d₂ → ℝ) : dotProduct u (M *ᵥ v) = dotProduct v (Mᵀ *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

namespace InaccurateJBD

variable {m p n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
  {qr : CompactQR A L} {τ : ℝ}

/-- Gram inner products `\mu_{j,i} = u_jᵀ u_i` of the outer `u`-vectors. -/
def μ (jbd : InaccurateJBD A L qr τ k) (j i : Fin k) : ℝ := dotProduct (jbd.u j) (jbd.u i)

/-- Gram inner products `\nu_{j,i} = \tilde{v}_jᵀ \tilde{v}_i`. -/
def ν (jbd : InaccurateJBD A L qr τ k) (j i : Fin (k + 1)) : ℝ :=
  dotProduct (jbd.vtilde j) (jbd.vtilde i)

/-- Definitional expansion of `InaccurateJBD.μ`. -/
theorem μ_def (jbd : InaccurateJBD A L qr τ k) (j i : Fin k) :
    jbd.μ j i = dotProduct (jbd.u j) (jbd.u i) := by rfl

/-- Definitional expansion of `InaccurateJBD.ν`. -/
theorem ν_def (jbd : InaccurateJBD A L qr τ k) (j i : Fin (k + 1)) :
    jbd.ν j i = dotProduct (jbd.vtilde j) (jbd.vtilde i) := by rfl

/-- Reduced recurrence `\label{recur1}` (`manuscript.tex:337`). -/
theorem recur1 (jbd : InaccurateJBD A L qr τ k) (i : Fin k) :
    jbd.α i • jbd.u i = qr.Q_A *ᵥ jbd.v i.castSucc -
      if h : 0 < i.1 then jbd.β ⟨i.1 - 1, by omega⟩ • jbd.u ⟨i.1 - 1, by omega⟩ else 0 := by
  rw [jbd.step_u i, jbd.vtilde_eq_Q_mulVec i.castSucc, qr.Q_def, topBlock_stackRows_mulVec]

/-- Reduced recurrence `\label{recur2}` (`manuscript.tex:338`). -/
theorem recur2 (jbd : InaccurateJBD A L qr τ k) (i : Fin k) :
    jbd.β i • jbd.v i.succ =
      qr.Q_Aᵀ *ᵥ jbd.u i - jbd.α i • jbd.v i.castSucc - qr.Qᵀ *ᵥ jbd.gtilde i := by
  have h := congrArg (qr.Qᵀ *ᵥ ·) (jbd.eq_g_i i).1
  have hproj : qr.Qᵀ *ᵥ ((qr.Q * qr.Qᵀ) *ᵥ Fin.append (jbd.u i) (0 : Fin p → ℝ)) =
      qr.Q_Aᵀ *ᵥ jbd.u i := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.isOrthonormalCols_iff.mp qr.Q_isOrthonormalCols, Matrix.one_mul, qr.Q_def,
      transpose_stackRows_mulVec_zero_bot]
  rw [Matrix.mulVec_smul, ← jbd.v_def, Matrix.mulVec_sub, Matrix.mulVec_sub, hproj,
    Matrix.mulVec_smul, ← jbd.v_def] at h
  exact h

/-- First-step loss of orthogonality (`manuscript.tex:316–323`). -/
theorem first_step_orth_loss (jbd : InaccurateJBD A L qr τ k) (hk : 0 < k) :
    jbd.β ⟨0, hk⟩ * dotProduct (jbd.vtilde 0) (jbd.vtilde ⟨1, by omega⟩) =
      -dotProduct (jbd.vtilde 0) (jbd.gtilde ⟨0, hk⟩) := by
  let i₀ : Fin k := ⟨0, hk⟩
  have hcast : i₀.castSucc = (0 : Fin (k + 1)) := Fin.ext rfl
  have hsucc : i₀.succ = (⟨1, by omega⟩ : Fin (k + 1)) := Fin.ext rfl
  have hvt0 : dotProduct (jbd.vtilde 0) (jbd.vtilde 0) = 1 := by
    rw [← norm_toLp_sq_eq_dotProduct, jbd.vtilde_zero_norm, one_pow]
  have hu0 : jbd.α i₀ • jbd.u i₀ = qr.Q_A *ᵥ jbd.v 0 := by
    have hr1 := jbd.recur1 i₀
    simp only [i₀, lt_self_iff_false, ↓reduceDIte, sub_zero] at hr1; rwa [hcast] at hr1
  have hQA : dotProduct (jbd.v 0) (qr.Q_Aᵀ *ᵥ jbd.u i₀) = jbd.α i₀ := by
    rw [← dotProduct_mulVec_transpose, ← hu0, dotProduct_smul, smul_eq_mul, jbd.u_dot_self i₀,
      mul_one]
  rw [← hsucc, ← jbd.dotProduct_v_eq_vtilde, ← hcast, ← smul_eq_mul, ← dotProduct_smul,
    jbd.recur2 i₀, hcast, dotProduct_sub, dotProduct_sub, hQA, dotProduct_smul, smul_eq_mul,
    jbd.dotProduct_v_eq_vtilde, hvt0, mul_one, ← jbd.g_def i₀, jbd.dotProduct_v_g_eq_vtilde_gtilde]
  ring

/-- Coupled orthogonality-loss recurrence `\label{loss1}` (`manuscript.tex:328`). -/
theorem loss1 (jbd : InaccurateJBD A L qr τ k) (j i : Fin k) (hij : j < i) :
    jbd.α i * jbd.μ j i =
      jbd.β j * jbd.ν j.succ i.castSucc + jbd.α j * jbd.ν j.castSucc i.castSucc -
        jbd.β ⟨i.1 - 1, by omega⟩ * jbd.μ j ⟨i.1 - 1, by omega⟩ +
        dotProduct (jbd.vtilde i.castSucc) (jbd.gtilde j) := by
  have hi_pos : 0 < i.1 := Nat.zero_lt_of_lt hij
  have hr1 : jbd.α i • jbd.u i =
      qr.Q_A *ᵥ jbd.v i.castSucc - jbd.β ⟨i.1 - 1, by omega⟩ • jbd.u ⟨i.1 - 1, by omega⟩ := by
    simpa only [hi_pos, ↓reduceDIte] using jbd.recur1 i
  have hr2 : qr.Q_Aᵀ *ᵥ jbd.u j =
      jbd.β j • jbd.v j.succ + jbd.α j • jbd.v j.castSucc + jbd.g j := by
    have h := jbd.recur2 j; rw [← jbd.g_def j] at h
    ext r; have hr := congrFun h r; simp only [Pi.add_apply, Pi.sub_apply] at hr ⊢; linarith
  rw [jbd.μ_def, ← smul_eq_mul, ← dotProduct_smul, hr1, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, ← jbd.μ_def, dotProduct_mulVec_transpose, hr2, dotProduct_add, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm (jbd.v i.castSucc) (jbd.v j.succ),
    dotProduct_comm (jbd.v i.castSucc) (jbd.v j.castSucc), jbd.dotProduct_v_eq_vtilde,
    jbd.dotProduct_v_eq_vtilde, ← jbd.ν_def, ← jbd.ν_def, jbd.dotProduct_v_g_eq_vtilde_gtilde]
  ring

/-- Repaired coupled orthogonality-loss recurrence `\label{loss2}` (`manuscript.tex:330`, with
`α_j μ_{j,i}` correcting the printed typo `α_i μ_{j,i}`). -/
theorem loss2 (jbd : InaccurateJBD A L qr τ k) (j i : Fin k) :
    jbd.β i * jbd.ν j.castSucc i.succ =
      jbd.α j * jbd.μ j i +
        (if h : 0 < j.1 then jbd.β ⟨j.1 - 1, by omega⟩ * jbd.μ ⟨j.1 - 1, by omega⟩ i else 0) -
        jbd.α i * jbd.ν j.castSucc i.castSucc -
        dotProduct (jbd.vtilde j.castSucc) (jbd.gtilde i) := by
  have hr1 : qr.Q_A *ᵥ jbd.v j.castSucc = jbd.α j • jbd.u j +
      if h : 0 < j.1 then jbd.β ⟨j.1 - 1, by omega⟩ • jbd.u ⟨j.1 - 1, by omega⟩ else 0 := by
    have h := jbd.recur1 j
    ext r; have hr := congrFun h r; simp only [Pi.add_apply, Pi.sub_apply] at hr ⊢; linarith
  have hQA : dotProduct (qr.Q_A *ᵥ jbd.v j.castSucc) (jbd.u i) = jbd.α j * jbd.μ j i +
      if h : 0 < j.1 then jbd.β ⟨j.1 - 1, by omega⟩ * jbd.μ ⟨j.1 - 1, by omega⟩ i else 0 := by
    rw [hr1, add_dotProduct, smul_dotProduct, smul_eq_mul, ← jbd.μ_def]; congr 1
    by_cases hj : 0 < j.1
    · simp only [hj, ↓reduceDIte, smul_dotProduct, smul_eq_mul, ← jbd.μ_def]
    · simp only [hj, ↓reduceDIte, zero_dotProduct]
  rw [jbd.ν_def, ← jbd.dotProduct_v_eq_vtilde, ← smul_eq_mul, ← dotProduct_smul, jbd.recur2 i,
    dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul, jbd.dotProduct_v_eq_vtilde,
    ← jbd.ν_def, ← jbd.g_def i, jbd.dotProduct_v_g_eq_vtilde_gtilde, ← dotProduct_mulVec_transpose,
    dotProduct_comm, hQA]

/-- **Repaired Theorem 3.2** (`\label{thm3.2}`, `manuscript.tex:325–333`). -/
theorem thm_3_2 (jbd : InaccurateJBD A L qr τ k) :
    (∀ j i : Fin k, (hij : j < i) → jbd.α i * jbd.μ j i =
      jbd.β j * jbd.ν j.succ i.castSucc + jbd.α j * jbd.ν j.castSucc i.castSucc -
        jbd.β ⟨i.1 - 1, by omega⟩ * jbd.μ j ⟨i.1 - 1, by omega⟩ +
        dotProduct (jbd.vtilde i.castSucc) (jbd.gtilde j)) ∧
    (∀ j i : Fin k, j ≤ i → jbd.β i * jbd.ν j.castSucc i.succ =
      jbd.α j * jbd.μ j i +
        (if h : 0 < j.1 then jbd.β ⟨j.1 - 1, by omega⟩ * jbd.μ ⟨j.1 - 1, by omega⟩ i else 0) -
        jbd.α i * jbd.ν j.castSucc i.castSucc -
        dotProduct (jbd.vtilde j.castSucc) (jbd.gtilde i)) :=
  ⟨fun j i hij ↦ jbd.loss1 j i hij, fun j i _ ↦ jbd.loss2 j i⟩

end InaccurateJBD

end Theorem32

/-! ### 3. Algorithm 3.1 Initialization and Classical Gram–Schmidt Step -/

section Algorithm31

/-- Step 1 of Algorithm 3.1 (`\label{alg2}`, `manuscript.tex:358`): for nonzero `s ∈ ℝ^n`,
`C s ≠ 0` and `\tilde{v}_1 = C s / \|C s\|` has unit norm and lies in `R(Q)`. -/
theorem alg2_init_vtilde {m p n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (qr : CompactQR A L) {s : Fin n → ℝ} (hs : s ≠ 0) :
    let Cs := Matrix.stackRows A L *ᵥ s
    let vtilde₀ := (‖WithLp.toLp 2 Cs‖)⁻¹ • Cs
    Cs ≠ 0 ∧ ‖WithLp.toLp 2 vtilde₀‖ = 1 ∧ ∃ v₀ : Fin n → ℝ, vtilde₀ = qr.Q *ᵥ v₀ := by
  intro Cs vtilde₀
  have hCs : Cs ≠ 0 := fun h0 ↦ hs (qr.mulVec_injective_C (h0.trans (Matrix.mulVec_zero _).symm))
  have hpos : 0 < ‖WithLp.toLp 2 Cs‖ := norm_pos_iff.mpr fun h0 ↦ hCs (congrArg WithLp.ofLp h0)
  have hnorm : ‖WithLp.toLp 2 vtilde₀‖ = 1 := by
    change ‖(‖WithLp.toLp 2 Cs‖)⁻¹ • WithLp.toLp 2 Cs‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  refine ⟨hCs, hnorm, (‖WithLp.toLp 2 Cs‖)⁻¹ • (qr.R *ᵥ s), ?_⟩
  rw [Matrix.mulVec_smul]; dsimp [vtilde₀, Cs]; rw [qr.eq_mul, ← qr.Q_def, Matrix.mulVec_mulVec]

namespace ReorthJBD

variable {m p n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
  {qr : CompactQR A L} {τ : ℝ}

/-- `0`-step initialization of `ReorthJBD` from a nonzero starting vector `s ∈ ℝ^n`. -/
noncomputable def init (qr : CompactQR A L) {τ : ℝ} (hτ : 0 ≤ τ) {s : Fin n → ℝ} (hs : s ≠ 0) :
    ReorthJBD A L qr τ 0 where
  τ_nonneg := hτ
  u := Fin.elim0; uhat := Fin.elim0; zbar := Fin.elim0
  vtilde := fun _ ↦ (‖WithLp.toLp 2 (Matrix.stackRows A L *ᵥ s)‖)⁻¹ • (Matrix.stackRows A L *ᵥ s)
  α := Fin.elim0; β := Fin.elim0; αhat := Fin.elim0; βhat := Fin.elim0
  D := 0; D_upperTriangular := fun i ↦ Fin.elim0 i
  u_norm := fun i ↦ Fin.elim0 i; uhat_norm := fun i ↦ Fin.elim0 i
  vtilde_zero_norm := (alg2_init_vtilde qr hs).2.1
  vtilde_prefix_ortho := (colsMatrix_isOrthonormalCols_iff _).mpr fun i ↦ Fin.elim0 i
  vtilde_last_orth := fun j ↦ Fin.elim0 j
  vtilde_last_norm := Or.inr ⟨(alg2_init_vtilde qr hs).2.1, fun hk ↦ absurd hk (Nat.not_lt_zero 0)⟩
  α_nonneg := fun i ↦ Fin.elim0 i; β_nonneg := fun i ↦ Fin.elim0 i
  αhat_pos := fun i ↦ Fin.elim0 i; βhat_nonneg := fun i ↦ Fin.elim0 i
  β_interior_ne_zero := fun i ↦ Fin.elim0 i
  vtilde_zero_in_range := (alg2_init_vtilde qr hs).2.2
  step_u := fun i ↦ Fin.elim0 i; step_vtilde := fun i ↦ Fin.elim0 i
  step_uhat := fun i ↦ Fin.elim0 i; couple_ab := fun i ↦ Fin.elim0 i
  stop_criterion := fun i ↦ Fin.elim0 i

/-- Unnormalized Step 3 vector `\tilde{v}_{k+1}(1:m) - \beta_k u_k`. -/
def nextURaw (rjbd : ReorthJBD A L qr τ k) : Fin m → ℝ :=
  topBlock (rjbd.vtilde (Fin.last k)) - if hk : 0 < k then
    rjbd.β ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ • rjbd.u ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ else 0

/-- Unnormalized Step 7 vector `(-1)^k \tilde{v}_{k+1}(m+1:m+p) - \hat{\beta}_k \hat{u}_k`. -/
def nextUhatRaw (rjbd : ReorthJBD A L qr τ k) : Fin p → ℝ :=
  ((-1 : ℝ) ^ k) • botBlock (rjbd.vtilde (Fin.last k)) - if hk : 0 < k then
    rjbd.βhat ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ • rjbd.uhat ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ else 0

/-- Definitional expansion of `ReorthJBD.nextURaw`. -/
theorem nextURaw_def (rjbd : ReorthJBD A L qr τ k) :
    rjbd.nextURaw = topBlock (rjbd.vtilde (Fin.last k)) - if hk : 0 < k then
      rjbd.β ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ • rjbd.u ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
    else 0 := by rfl

/-- Definitional expansion of `ReorthJBD.nextUhatRaw`. -/
theorem nextUhatRaw_def (rjbd : ReorthJBD A L qr τ k) :
    rjbd.nextUhatRaw = ((-1 : ℝ) ^ k) • botBlock (rjbd.vtilde (Fin.last k)) - if hk : 0 < k then
      rjbd.βhat ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ • rjbd.uhat ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
    else 0 := by rfl

private def extFin {r : ℕ} {α : Type*} (f : Fin r → α) (x : α) (i : Fin (r + 1)) : α :=
  if hi : i.1 < r then f ⟨i.1, hi⟩ else x

private lemma extFin_castSucc {r : ℕ} {α : Type*} (f : Fin r → α) (x : α) (j : Fin r) :
    extFin f x j.castSucc = f j := by simp [extFin, j.2]

private lemma extFin_last {r : ℕ} {α : Type*} (f : Fin r → α) (x : α) :
    extFin f x (Fin.last r) = x := by simp [extFin]

private lemma forall_extFin {r : ℕ} {α : Type*} (P : α → Prop) (f : Fin r → α) (x : α)
    (hf : ∀ i : Fin r, P (f i)) (hx : P x) (i : Fin (r + 1)) : P (extFin f x i) := by
  by_cases hi : i.1 < r
  · rw [show extFin f x i = f ⟨i.1, hi⟩ by simp [extFin, hi]]; exact hf _
  · rw [show extFin f x i = x by simp [extFin, hi]]; exact hx

private lemma norm_inv_smul_eq_one {d : ℕ} {w : Fin d → ℝ} (hw : w ≠ 0) :
    ‖WithLp.toLp 2 ((‖WithLp.toLp 2 w‖)⁻¹ • w)‖ = 1 := by
  have hpos : 0 < ‖WithLp.toLp 2 w‖ := norm_pos_iff.mpr fun h0 ↦ hw (congrArg WithLp.ofLp h0)
  change ‖(‖WithLp.toLp 2 w‖)⁻¹ • WithLp.toLp 2 w‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

private lemma norm_smul_inv_smul {d : ℕ} (w : Fin d → ℝ) :
    ‖WithLp.toLp 2 w‖ • ((‖WithLp.toLp 2 w‖)⁻¹ • w) = w := by
  by_cases hw : w = 0
  · subst hw; simp
  · have hpos : 0 < ‖WithLp.toLp 2 w‖ := norm_pos_iff.mpr fun h0 ↦ hw (congrArg WithLp.ofLp h0)
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

private lemma step_extFin_recur {d r : ℕ} (a b : Fin r → ℝ) (b_last : ℝ)
    (u : Fin r → (Fin d → ℝ)) (rhs : Fin (r + 1) → (Fin d → ℝ))
    (hrec : ∀ i₀ : Fin r, a i₀ • u i₀ = rhs i₀.castSucc -
      if h : 0 < i₀.1 then b ⟨i₀.1 - 1, by omega⟩ • u ⟨i₀.1 - 1, by omega⟩ else 0)
    (raw : Fin d → ℝ) (hraw : raw = rhs (Fin.last r) -
      if hr : 0 < r then b ⟨r - 1, Nat.sub_one_lt_of_lt hr⟩ • u ⟨r - 1, Nat.sub_one_lt_of_lt hr⟩
      else 0) (i : Fin (r + 1)) :
    extFin a ‖WithLp.toLp 2 raw‖ i • extFin u ((‖WithLp.toLp 2 raw‖)⁻¹ • raw) i = rhs i -
      if h : 0 < i.1 then extFin b b_last ⟨i.1 - 1, by omega⟩ •
        extFin u ((‖WithLp.toLp 2 raw‖)⁻¹ • raw) ⟨i.1 - 1, by omega⟩ else 0 := by
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · rw [extFin_last, extFin_last, norm_smul_inv_smul, hraw]; congr 1; by_cases hr : 0 < r
    · simp only [hr, ↓reduceDIte, extFin, Fin.val_last, Nat.sub_one_lt_of_lt hr]
    · simp only [hr, Fin.val_last, ↓reduceDIte]
  · rw [extFin_castSucc, extFin_castSucc, hrec i₀]; congr 1; by_cases hi₀ : 0 < i₀.1
    · simp only [hi₀, ↓reduceDIte, extFin, Fin.val_castSucc, show i₀.1 - 1 < r by omega]
    · simp only [hi₀, Fin.val_castSucc, ↓reduceDIte]

/-- Column orthonormality of `\widetilde{V}_{k+1}` when step `k` has not terminated
(`manuscript.tex:411`). -/
theorem vtilde_isOrthonormalCols (rjbd : ReorthJBD A L qr τ k)
    (hv_last : ‖WithLp.toLp 2 (rjbd.vtilde (Fin.last k))‖ = 1) :
    (colsMatrix rjbd.vtilde).IsOrthonormalCols := by
  rw [colsMatrix_isOrthonormalCols_iff]; intro i j
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · refine Fin.lastCases (by simp [← norm_toLp_sq_eq_dotProduct, hv_last]) (fun j₀ ↦ ?_) j
    simp only [(Fin.castSucc_lt_last j₀).ne', ↓reduceIte]; rw [dotProduct_comm]
    exact rjbd.vtilde_last_orth j₀
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp only [(Fin.castSucc_lt_last i₀).ne, ↓reduceIte]; exact rjbd.vtilde_last_orth i₀
    · simpa only [Fin.castSucc_inj] using
        (colsMatrix_isOrthonormalCols_iff _).mp rjbd.vtilde_prefix_ortho i₀ j₀

private noncomputable def cgsS (rjbd : ReorthJBD A L qr τ k) (zbar_k : Fin n → ℝ) :
    Fin (m + p) → ℝ :=
  Matrix.stackRows A L *ᵥ zbar_k - ‖WithLp.toLp 2 rjbd.nextURaw‖ • rjbd.vtilde (Fin.last k)

private noncomputable def cgsW (rjbd : ReorthJBD A L qr τ k) (zbar_k : Fin n → ℝ) :
    Fin (m + p) → ℝ :=
  cgsS rjbd zbar_k -
    ∑ j : Fin (k + 1), dotProduct (cgsS rjbd zbar_k) (rjbd.vtilde j) • rjbd.vtilde j

private def extendD (rjbd : ReorthJBD A L qr τ k) (s_k : Fin (m + p) → ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun j i ↦ if hi : i.1 < k then if hj : j.1 < k then rjbd.D ⟨j.1, hj⟩ ⟨i.1, hi⟩ else 0
    else dotProduct s_k (rjbd.vtilde j)

private lemma extendD_upperTriangular (rjbd : ReorthJBD A L qr τ k) (s_k : Fin (m + p) → ℝ) :
    (extendD rjbd s_k).IsUpperTriangular := fun j i hij ↦ by
  have hi : i.1 < k := by have : i.1 < j.1 := hij; omega
  simp only [extendD, Matrix.of_apply, hi, ↓reduceDIte]
  by_cases hj : j.1 < k <;> simp only [hj, ↓reduceDIte]
  exact rjbd.D_upperTriangular hij

/-- Inductive `(k + 1)`-step rJBD extension via classical Gram–Schmidt reorthogonalization
(Steps 3–8 of Algorithm 3.1, `manuscript.tex:361–371`). -/
noncomputable def extendCGS (rjbd : ReorthJBD A L qr τ k)
    (hv_last : ‖WithLp.toLp 2 (rjbd.vtilde (Fin.last k))‖ = 1)
    (hβ_prev : ∀ hk : 0 < k, rjbd.β ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ ≠ 0)
    (hu_raw : rjbd.nextURaw ≠ 0) (huhat_raw : rjbd.nextUhatRaw ≠ 0) (zbar_k : Fin n → ℝ)
    (hzbar :
      let u_k := (‖WithLp.toLp 2 rjbd.nextURaw‖)⁻¹ • rjbd.nextURaw
      let rbar := Fin.append u_k (0 : Fin p → ℝ) - Matrix.stackRows A L *ᵥ zbar_k
      ‖(Matrix.stackRows A L)ᵀ.toEuclideanLin (WithLp.toLp 2 rbar)‖ ≤
        τ * Matrix.spectralNorm (Matrix.stackRows A L) * ‖WithLp.toLp 2 rbar‖) :
    ReorthJBD A L qr τ (k + 1) where
  τ_nonneg := rjbd.τ_nonneg
  u := extFin rjbd.u ((‖WithLp.toLp 2 rjbd.nextURaw‖)⁻¹ • rjbd.nextURaw)
  uhat := extFin rjbd.uhat ((‖WithLp.toLp 2 rjbd.nextUhatRaw‖)⁻¹ • rjbd.nextUhatRaw)
  vtilde := extFin rjbd.vtilde ((‖WithLp.toLp 2 (cgsW rjbd zbar_k)‖)⁻¹ • cgsW rjbd zbar_k)
  α := extFin rjbd.α ‖WithLp.toLp 2 rjbd.nextURaw‖
  β := extFin rjbd.β ‖WithLp.toLp 2 (cgsW rjbd zbar_k)‖
  αhat := extFin rjbd.αhat ‖WithLp.toLp 2 rjbd.nextUhatRaw‖
  βhat := extFin rjbd.βhat ((‖WithLp.toLp 2 rjbd.nextURaw‖ * ‖WithLp.toLp 2 (cgsW rjbd zbar_k)‖) /
    ‖WithLp.toLp 2 rjbd.nextUhatRaw‖)
  zbar := extFin rjbd.zbar zbar_k
  D := extendD rjbd (cgsS rjbd zbar_k)
  D_upperTriangular := extendD_upperTriangular rjbd (cgsS rjbd zbar_k)
  u_norm := forall_extFin (fun v ↦ ‖WithLp.toLp 2 v‖ = 1) _ _ rjbd.u_norm
    (norm_inv_smul_eq_one hu_raw)
  uhat_norm := forall_extFin (fun v ↦ ‖WithLp.toLp 2 v‖ = 1) _ _ rjbd.uhat_norm
    (norm_inv_smul_eq_one huhat_raw)
  vtilde_zero_norm := by
    simpa only [show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from rfl, extFin_castSucc] using
      rjbd.vtilde_zero_norm
  vtilde_prefix_ortho := by
    have hfn : (fun j : Fin (k + 1) ↦ extFin rjbd.vtilde
        ((‖WithLp.toLp 2 (cgsW rjbd zbar_k)‖)⁻¹ • cgsW rjbd zbar_k) j.castSucc) = rjbd.vtilde :=
      funext (extFin_castSucc _ _)
    rw [hfn]; exact rjbd.vtilde_isOrthonormalCols hv_last
  vtilde_last_orth := fun j ↦ by
    rw [extFin_castSucc, extFin_last, dotProduct_smul, smul_eq_mul, cgsW,
      cgs_reorth_orthogonal rjbd.vtilde (rjbd.vtilde_isOrthonormalCols hv_last) _ j, mul_zero]
  vtilde_last_norm := by
    have hidx : (⟨(k + 1) - 1, Nat.sub_one_lt_of_lt (Nat.succ_pos k)⟩ : Fin (k + 1)) =
        Fin.last k := Fin.ext (by simp)
    by_cases hw : cgsW rjbd zbar_k = 0
    · left; intro _; rw [hidx, extFin_last, extFin_last, hw]; exact ⟨by simp, smul_zero _⟩
    · right; rw [extFin_last]; refine ⟨norm_inv_smul_eq_one hw, fun _ ↦ ?_⟩
      rw [hidx, extFin_last]; exact (norm_pos_iff.mpr fun h0 ↦ hw (congrArg WithLp.ofLp h0)).ne'
  α_nonneg := forall_extFin (0 ≤ ·) _ _ rjbd.α_nonneg (norm_nonneg _)
  β_nonneg := forall_extFin (0 ≤ ·) _ _ rjbd.β_nonneg (norm_nonneg _)
  αhat_pos := forall_extFin (0 < ·) _ _ rjbd.αhat_pos
    (norm_pos_iff.mpr fun h0 ↦ huhat_raw (congrArg WithLp.ofLp h0))
  βhat_nonneg := forall_extFin (0 ≤ ·) _ _ rjbd.βhat_nonneg
    (div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
  β_interior_ne_zero := fun i hi ↦ by
    let i₀ : Fin k := ⟨i.1, by omega⟩
    rw [show i = i₀.castSucc from Fin.ext rfl, extFin_castSucc]
    by_cases hint : i₀.1 + 1 < k
    · exact rjbd.β_interior_ne_zero i₀ hint
    · have hk_pos : 0 < k := by dsimp [i₀] at *; omega
      rw [show i₀ = ⟨k - 1, Nat.sub_one_lt_of_lt hk_pos⟩ from Fin.ext (by dsimp [i₀] at *; omega)]
      exact hβ_prev hk_pos
  vtilde_zero_in_range := by
    simpa only [show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from rfl, extFin_castSucc] using
      rjbd.vtilde_zero_in_range
  step_u := fun i ↦ by
    simpa only [extFin_castSucc] using step_extFin_recur rjbd.α rjbd.β
      ‖WithLp.toLp 2 (cgsW rjbd zbar_k)‖ rjbd.u (fun t ↦ topBlock (rjbd.vtilde t))
      rjbd.step_u rjbd.nextURaw rjbd.nextURaw_def i
  step_vtilde := fun i ↦ by
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
    · rw [extFin_last, Fin.succ_last, extFin_last, extFin_last, extFin_last, extFin_castSucc,
        norm_smul_inv_smul, cgsW, cgsS]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [extendD, extFin_castSucc]
    · rw [extFin_castSucc, Fin.succ_castSucc, extFin_castSucc, extFin_castSucc,
        extFin_castSucc, extFin_castSucc, rjbd.step_vtilde i₀]
      congr 1; rw [Fin.sum_univ_castSucc]
      have hlast : extendD rjbd (cgsS rjbd zbar_k) (Fin.last k) i₀.castSucc •
          extFin rjbd.vtilde ((‖WithLp.toLp 2 (cgsW rjbd zbar_k)‖)⁻¹ • cgsW rjbd zbar_k)
            (Fin.last k).castSucc = 0 := by simp [extendD, i₀.2]
      rw [hlast, add_zero]
      exact Finset.sum_congr rfl fun j₀ _ ↦ by simp [extendD, i₀.2, j₀.2, extFin_castSucc]
  step_uhat := fun i ↦ by
    simpa only [extFin_castSucc] using step_extFin_recur rjbd.αhat rjbd.βhat _ rjbd.uhat
      (fun t ↦ ((-1 : ℝ) ^ (t : ℕ)) • botBlock (rjbd.vtilde t))
      rjbd.step_uhat rjbd.nextUhatRaw rjbd.nextUhatRaw_def i
  couple_ab := fun i ↦ Fin.lastCases (by
      rw [extFin_last, extFin_last, extFin_last, extFin_last]
      exact mul_div_cancel₀ _ (norm_pos_iff.mpr fun h0 ↦ huhat_raw (congrArg WithLp.ofLp h0)).ne')
    (fun i₀ ↦ by simpa only [extFin_castSucc] using rjbd.couple_ab i₀) i
  stop_criterion := fun i ↦ Fin.lastCases (by dsimp only; rwa [extFin_last, extFin_last])
    (fun i₀ ↦ by dsimp only; rw [extFin_castSucc, extFin_castSucc]; exact rjbd.stop_criterion i₀) i

/-- Verification of the classical Gram–Schmidt step (`\label{alg2}` Steps 3–8). -/
theorem extend_cgs_step (rjbd : ReorthJBD A L qr τ k)
    (hv_last : ‖WithLp.toLp 2 (rjbd.vtilde (Fin.last k))‖ = 1)
    (hβ_prev : ∀ hk : 0 < k, rjbd.β ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ ≠ 0)
    (hu_raw : rjbd.nextURaw ≠ 0) (huhat_raw : rjbd.nextUhatRaw ≠ 0) (zbar_k : Fin n → ℝ)
    (hzbar :
      let u_k := (‖WithLp.toLp 2 rjbd.nextURaw‖)⁻¹ • rjbd.nextURaw
      let rbar := Fin.append u_k (0 : Fin p → ℝ) - Matrix.stackRows A L *ᵥ zbar_k
      ‖(Matrix.stackRows A L)ᵀ.toEuclideanLin (WithLp.toLp 2 rbar)‖ ≤
        τ * Matrix.spectralNorm (Matrix.stackRows A L) * ‖WithLp.toLp 2 rbar‖) :
    let rjbd' := rjbd.extendCGS hv_last hβ_prev hu_raw huhat_raw zbar_k hzbar
    let s_k := Matrix.stackRows A L *ᵥ zbar_k - rjbd'.α (Fin.last k) • rjbd.vtilde (Fin.last k)
    let w_k := s_k - ∑ j : Fin (k + 1), dotProduct s_k (rjbd.vtilde j) • rjbd.vtilde j
    (∀ j : Fin (k + 1), rjbd'.vtilde j.castSucc = rjbd.vtilde j) ∧
      (∀ j : Fin (k + 1), rjbd'.D j (Fin.last k) = dotProduct s_k (rjbd.vtilde j)) ∧
      rjbd'.β (Fin.last k) = ‖WithLp.toLp 2 w_k‖ ∧
      rjbd'.β (Fin.last k) • rjbd'.vtilde (Fin.last (k + 1)) = w_k := by
  intro rjbd' s_k w_k
  have hs : s_k = cgsS rjbd zbar_k := by dsimp [s_k, rjbd', extendCGS, cgsS]; rw [extFin_last]
  have hw : w_k = cgsW rjbd zbar_k := by dsimp [w_k, cgsW]; rw [hs]
  refine ⟨fun j ↦ by dsimp [rjbd', extendCGS]; exact extFin_castSucc _ _ j, fun j ↦ ?_, ?_, ?_⟩
  · dsimp [rjbd', extendCGS, extendD]; simp only [lt_self_iff_false, ↓reduceDIte, hs]
  · dsimp [rjbd', extendCGS]; rw [extFin_last, hw]
  · dsimp [rjbd', extendCGS]; rw [extFin_last, extFin_last, hw]; exact norm_smul_inv_smul _

end ReorthJBD

end Algorithm31

end Papers.arxiv_2303_06943
