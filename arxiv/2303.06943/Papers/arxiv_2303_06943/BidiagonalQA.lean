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

/-! # Backward Error Analysis of the Bidiagonal Reduction of `Q_A`

Formalization of Subsection 4.1 of Haibo Li, *The Joint Bidiagonalization of a Matrix Pair with
Inaccurate Inner Iterations* (`arXiv:2303.06943`), proving Paige's Householder reduction and
backward error bound for the `k`-step reorthogonalized JBD process when `n ≤ m`.

## Main declarations
* `Papers.arxiv_2303_06943.ReorthJBD.paigeP`, `ReorthJBD.paigePhat`, `ReorthJBD.f_step`,
  `ReorthJBD.paigeReflectProd`, `ReorthJBD.paigeP_mem_orthogonalGroup`,
  `ReorthJBD.paigePhat_mem_orthogonalGroup`, `ReorthJBD.paigeReflectProd_mem_orthogonalGroup`
* `Papers.arxiv_2303_06943.ReorthJBD.lem4_1`, `ReorthJBD.lem4_2`, `ReorthJBD.lem4_3`, `thm4_1`

## Source correspondence
`manuscript.tex`, Subsection 4.1, lines 428–788.

## Formalization Notes
* Lemmas 4.3–4.4 print a shared `f_{k+1}` across
  columns `k + 1, ..., n` (refuted for `n - k ≥ 2` in `erratum_lem4_2_lem4_3_shared_col`); repaired
  via column-indexed `f : Fin n → (Fin (n + m) → ℝ)` (`f 0 = 0`, `‖f c‖ ≤ √2 * k * ε_g`). -/

public section
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2303_06943
namespace ReorthJBD

variable {m p n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
  {qr : CompactQR A L} {τ : ℝ}

/-! ### 1. Paige Reflections and Theorem 4.1 -/

/-- Augmented Paige Householder reflection `P_i = I_{n+m} - p_i p_iᵀ`. -/
noncomputable def paigeP (rjbd : ReorthJBD A L qr τ k) (i : Fin k) :
    Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  Matrix.paigeReflect (Fin.castLE rjbd.k_le_n i) (rjbd.u i)
theorem paigeP_def (rjbd : ReorthJBD A L qr τ k) (i : Fin k) :
    rjbd.paigeP i = Matrix.paigeReflect (Fin.castLE rjbd.k_le_n i) (rjbd.u i) := by rfl

/-- Cumulative Paige orthogonal product `\widehat{P}_r = P_1 ⋯ P_r` (`0 ≤ r ≤ k`). -/
noncomputable def paigePhat (rjbd : ReorthJBD A L qr τ k) :
    (r : ℕ) → r ≤ k → Matrix (Fin (n + m)) (Fin (n + m)) ℝ
  | 0, _ => 1
  | r + 1, hr => rjbd.paigePhat r (Nat.le_of_succ_le hr) * rjbd.paigeP ⟨r, hr⟩
@[simp] theorem paigePhat_zero (rjbd : ReorthJBD A L qr τ k) (h0 : 0 ≤ k) :
    rjbd.paigePhat 0 h0 = 1 := by rfl
theorem paigePhat_succ (rjbd : ReorthJBD A L qr τ k) (r : ℕ) (hr : r + 1 ≤ k) :
    rjbd.paigePhat (r + 1) hr = rjbd.paigePhat r (Nat.le_of_succ_le hr) * rjbd.paigeP ⟨r, hr⟩ := by
  rfl

/-- Each Paige reflection `P_i` lies in `O(n + m)`. -/
theorem paigeP_mem_orthogonalGroup (rjbd : ReorthJBD A L qr τ k) (i : Fin k) :
    rjbd.paigeP i ∈ Matrix.orthogonalGroup (Fin (n + m)) ℝ := by
  rw [paigeP_def]; exact Matrix.paigeReflect_mem_orthogonalGroup _ (rjbd.u_dot_self i)

/-- Each cumulative Paige product `\widehat{P}_r` lies in `O(n + m)`. -/
theorem paigePhat_mem_orthogonalGroup (rjbd : ReorthJBD A L qr τ k) (r : ℕ) (hr : r ≤ k) :
    rjbd.paigePhat r hr ∈ Matrix.orthogonalGroup (Fin (n + m)) ℝ := by
  induction r with
  | zero => rw [paigePhat_zero]; exact Submonoid.one_mem _
  | succ r ih =>
    rw [paigePhat_succ]
    exact Submonoid.mul_mem _ (ih (Nat.le_of_succ_le hr)) (rjbd.paigeP_mem_orthogonalGroup ⟨r, hr⟩)

/-- Accumulated Paige inner-perturbation vector. -/
noncomputable def f_step (rjbd : ReorthJBD A L qr τ k) (l : ℕ) (hlk : l ≤ k)
    (v_target : Fin n → ℝ) : Fin (n + m) → ℝ :=
  -∑ i : Fin l, rjbd.paigePhat i.1 (by omega) *ᵥ (dotProduct v_target (rjbd.g ⟨i.1, by omega⟩) •
    Matrix.paigeReflectVec (Fin.castLE rjbd.k_le_n ⟨i.1, by omega⟩) (rjbd.u ⟨i.1, by omega⟩))
theorem f_step_def (rjbd : ReorthJBD A L qr τ k) (l : ℕ) (hlk : l ≤ k) (v_target : Fin n → ℝ) :
    rjbd.f_step l hlk v_target = -∑ i : Fin l, rjbd.paigePhat i.1 (by omega) *ᵥ
      (dotProduct v_target (rjbd.g ⟨i.1, by omega⟩) • Matrix.paigeReflectVec
        (Fin.castLE rjbd.k_le_n ⟨i.1, by omega⟩) (rjbd.u ⟨i.1, by omega⟩)) := by rfl

private theorem f_step_zero (rjbd : ReorthJBD A L qr τ k) (h0 : 0 ≤ k) (v_target : Fin n → ℝ) :
    rjbd.f_step 0 h0 v_target = 0 := by
  rw [f_step_def, Finset.univ_eq_empty, Finset.sum_empty, neg_zero]
private theorem f_step_succ (rjbd : ReorthJBD A L qr τ k) (r : ℕ) (hr : r + 1 ≤ k)
    (v_target : Fin n → ℝ) : rjbd.f_step (r + 1) hr v_target =
      rjbd.f_step r (Nat.le_of_succ_le hr) v_target - rjbd.paigePhat r (Nat.le_of_succ_le hr) *ᵥ
        (dotProduct v_target (rjbd.g ⟨r, hr⟩) • Matrix.paigeReflectVec
          (Fin.castLE rjbd.k_le_n ⟨r, hr⟩) (rjbd.u ⟨r, hr⟩)) := by
  rw [f_step_def, f_step_def, Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
  abel
private theorem norm_toLp_eq_one_of_dot_self {d : ℕ} {x : Fin d → ℝ} (hx : dotProduct x x = 1) :
    ‖WithLp.toLp 2 x‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_toLp_sq_eq_dotProduct, hx, one_pow])
private theorem norm_f_step_le (rjbd : ReorthJBD A L qr τ k) (l : ℕ) (hlk : l ≤ k)
    {v_target : Fin n → ℝ} (hv : ‖WithLp.toLp 2 v_target‖ ≤ 1) {ε_g : ℝ}
    (hg : ∀ i : Fin k, ‖WithLp.toLp 2 (rjbd.g i)‖ ≤ ε_g) :
    ‖WithLp.toLp 2 (rjbd.f_step l hlk v_target)‖ ≤ Real.sqrt 2 * (l : ℝ) * ε_g := by
  let term (i : Fin l) : Fin (n + m) → ℝ := rjbd.paigePhat i.1 (by omega) *ᵥ
    (dotProduct v_target (rjbd.g ⟨i.1, by omega⟩) •
      Matrix.paigeReflectVec (Fin.castLE rjbd.k_le_n ⟨i.1, by omega⟩) (rjbd.u ⟨i.1, by omega⟩))
  rw [show WithLp.toLp 2 (rjbd.f_step l hlk v_target) = -∑ i : Fin l, WithLp.toLp 2 (term i) by
    ext r; simp [f_step_def, term], norm_neg]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin l ↦ Real.sqrt 2 * ε_g)
    fun i _ ↦ ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
  let ik : Fin k := ⟨i.1, by omega⟩
  have hPo : (rjbd.paigePhat i.1 (by omega)).IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr
    ((Matrix.mem_orthogonalGroup_iff' _ ℝ).mp (rjbd.paigePhat_mem_orthogonalGroup i.1 _))
  have h1 : ‖WithLp.toLp 2 (term i)‖ = |dotProduct v_target (rjbd.g ik)| * Real.sqrt 2 := by
    dsimp only [term]; rw [norm_mulVec_of_isOrthonormalCols hPo]
    change ‖dotProduct v_target (rjbd.g ik) •
      WithLp.toLp 2 (Matrix.paigeReflectVec (Fin.castLE rjbd.k_le_n ik) (rjbd.u ik))‖ = _
    rw [norm_smul, Real.norm_eq_abs, Matrix.norm_paigeReflectVec _ (rjbd.u_dot_self ik)]
  rw [h1, mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2)
  rw [← inner_toLp_eq_dotProduct]
  exact (abs_real_inner_le_norm (WithLp.toLp 2 v_target) (WithLp.toLp 2 (rjbd.g ik))).trans
    ((mul_le_mul hv (hg ik) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
private theorem norm_g_le_of_cond_mul_lt_one (rjbd : ReorthJBD A L qr τ k)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1) (i : Fin k) :
    ‖WithLp.toLp 2 (rjbd.g i)‖ ≤ (Matrix.stackRows A L).pinvL2CondNumber * τ /
        (1 - (Matrix.stackRows A L).pinvL2CondNumber * τ) ∧
      ‖WithLp.toLp 2 (rjbd.g i)‖ ≤ 3 * (Matrix.stackRows A L).pinvL2CondNumber * τ +
        2 * ((Matrix.stackRows A L).pinvL2CondNumber * τ) ^ 2 /
          (1 - (Matrix.stackRows A L).pinvL2CondNumber * τ) := by
  let C := Matrix.stackRows A L; let x_bar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (rjbd.zbar i)
  let b : EuclideanSpace ℝ (Fin (m + p)) := WithLp.toLp 2 (Fin.append (rjbd.u i) 0)
  have hb : ‖b‖ = 1 := by simpa [b, norm_append_zero_bot] using rjbd.u_norm i
  rw [rjbd.norm_g_eq_norm_gtilde i, show WithLp.toLp 2 (rjbd.gtilde i) =
      (C * C.pinv).toEuclideanLin b - C.toEuclideanLin x_bar by
    ext r; change rjbd.gtilde i r = ((C * C.pinv) *ᵥ b.ofLp) r - (C *ᵥ x_bar.ofLp) r
    rw [rjbd.gtilde_def, rjbd.ztilde_def, Matrix.mulVec_mulVec, Pi.sub_apply]]
  have hstop := rjbd.stop_criterion i
  have h1 := (Matrix.norm_rangeProj_sub_le_of_lsqr_stop C b x_bar rjbd.τ_nonneg hκτ hstop).2
  have h2 := Matrix.norm_rangeProj_sub_le_three_mul C b x_bar rjbd.τ_nonneg hκτ hstop
  rw [hb, mul_one] at h1 h2; exact ⟨h1, h2⟩
private theorem dotProduct_u_QA_mulVec (rjbd : ReorthJBD A L qr τ k) (i : Fin k) (w : Fin n → ℝ)
    (hw : ∀ j : Fin k, j.1 ≤ i.1 → dotProduct w (rjbd.v j.castSucc) = 0) :
    dotProduct (rjbd.u i) (qr.Q_A *ᵥ w) =
      dotProduct w (rjbd.β i • rjbd.v i.succ) + dotProduct w (rjbd.g i) := by
  have hsum : ∑ j : Fin k, dotProduct w (rjbd.D j i • rjbd.v j.castSucc) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ if hji : j.1 ≤ i.1 then by
      rw [dotProduct_smul, smul_eq_mul, hw j hji, mul_zero]
    else by rw [rjbd.D_upperTriangular (show i < j from Fin.lt_def.mpr (by omega)), zero_smul,
      dotProduct_zero]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm, rjbd.eq_3_15 i,
    dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul, hw i le_rfl,
    mul_zero, dotProduct_sum, hsum]; ring
private theorem paigePhat_mulVec_bot_of_orth (rjbd : ReorthJBD A L qr τ k) (r : ℕ) (hr : r ≤ k)
    (w : Fin n → ℝ) (hv_pre : ∀ j : Fin k, j.1 < r → dotProduct w (rjbd.v j.castSucc) = 0)
    (hv_succ : ∀ j : Fin k, j.1 < r → dotProduct w (rjbd.β j • rjbd.v j.succ) = 0) :
    rjbd.paigePhat r hr *ᵥ Fin.append (0 : Fin n → ℝ) (qr.Q_A *ᵥ w) =
      Fin.append (0 : Fin n → ℝ) (qr.Q_A *ᵥ w) + rjbd.f_step r hr w := by
  induction r with
  | zero => rw [paigePhat_zero, Matrix.one_mulVec, f_step_zero, add_zero]
  | succ r ih =>
    rw [paigePhat_succ, ← Matrix.mulVec_mulVec, paigeP_def, Matrix.paigeReflect_mulVec_bot,
      rjbd.dotProduct_u_QA_mulVec ⟨r, hr⟩ w (fun j hj ↦ hv_pre j (Nat.lt_succ_of_le hj)),
      hv_succ ⟨r, hr⟩ (Nat.lt_succ_self r), zero_add, Matrix.mulVec_sub,
      ih (Nat.le_of_succ_le hr) (fun j hj ↦ hv_pre j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hv_succ j (Nat.lt_succ_of_lt hj)), f_step_succ]; abel
private theorem paigePhat_mulVec_bot_of_lt (rjbd : ReorthJBD A L qr τ k) (r : ℕ) (hr : r < k)
    (w : Fin n → ℝ) (hw : ∀ j : Fin k, j.1 ≤ r → dotProduct w (rjbd.v j.castSucc) = 0) :
    rjbd.paigePhat r (Nat.le_of_lt hr) *ᵥ Fin.append (0 : Fin n → ℝ) (qr.Q_A *ᵥ w) =
      Fin.append (0 : Fin n → ℝ) (qr.Q_A *ᵥ w) + rjbd.f_step r (Nat.le_of_lt hr) w :=
  rjbd.paigePhat_mulVec_bot_of_orth r (Nat.le_of_lt hr) w (fun j hj ↦ hw j (Nat.le_of_lt hj))
    fun j hj ↦ by rw [dotProduct_smul, smul_eq_mul, show j.succ =
      (⟨j.1 + 1, by omega⟩ : Fin k).castSucc from Fin.ext rfl,
      hw ⟨j.1 + 1, by omega⟩ (by dsimp; omega), mul_zero]
private theorem paigeReflect_two_step {n m : ℕ} {i_prev i_cur : Fin n} (hne : i_prev ≠ i_cur)
    {u_prev u_cur : Fin m → ℝ} (hu_prev : dotProduct u_prev u_prev = 1) {α_cur β_prev : ℝ}
    {w : Fin m → ℝ} (hstep_u : α_cur • u_cur = w - β_prev • u_prev) :
    Matrix.paigeReflect i_prev u_prev *ᵥ (Matrix.paigeReflect i_cur u_cur *ᵥ
      Fin.append (β_prev • Pi.single i_prev (1 : ℝ) + α_cur • Pi.single i_cur (1 : ℝ))
        (0 : Fin m → ℝ)) = Fin.append (0 : Fin n → ℝ) w -
          (dotProduct u_prev w - β_prev) • Matrix.paigeReflectVec i_prev u_prev := by
  have h1 : Matrix.paigeReflect i_cur u_cur *ᵥ
      Fin.append (β_prev • Pi.single i_prev (1 : ℝ) + α_cur • Pi.single i_cur (1 : ℝ)) 0 =
      Fin.append (0 : Fin n → ℝ) w - β_prev • Matrix.paigeReflectVec i_prev u_prev := by
    rw [show Fin.append (β_prev • Pi.single i_prev (1 : ℝ) + α_cur • Pi.single i_cur 1)
          (0 : Fin m → ℝ) = β_prev • Fin.append (Pi.single i_prev 1) 0 +
            α_cur • Fin.append (Pi.single i_cur 1) 0 by
          rw [append_smul, append_smul, smul_zero, smul_zero, append_add, add_zero],
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.paigeReflect_mulVec_top_single_ne hne, Matrix.paigeReflect_mulVec_top_single_eq,
      append_smul, append_smul, smul_zero, smul_zero,
      append_add, add_zero, zero_add, hstep_u, Matrix.paigeReflectVec_def,
      append_smul, append_sub]; congr 1; ext r; simp
  rw [h1, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.paigeReflect_mulVec_bot,
    Matrix.paigeReflect_mulVec_self _ hu_prev, smul_neg, sub_neg_eq_add, sub_smul]; abel

/-- **Theorem 4.1** (parameterized and `κ(C) τ < 1` forms): `\widehat{P}_{l+1}`
maps column `l + 1` (`1 ≤ l < k`) to `[0_n; Q_A v_{l+1}] + f_{l+1}` with `O(l ε_g)` / `O(l κ τ)`. -/
theorem lem4_1 (rjbd : ReorthJBD A L qr τ k) {l : ℕ} (hl1 : 1 ≤ l) (hlk : l < k) :
    let hkn := rjbd.k_le_n; let f := rjbd.f_step l (Nat.le_of_lt hlk) (rjbd.v ⟨l, by omega⟩)
    rjbd.paigePhat (l + 1) hlk *ᵥ Fin.append (rjbd.β ⟨l - 1, by omega⟩ •
        Pi.single ⟨l - 1, by omega⟩ (1 : ℝ) + rjbd.α ⟨l, hlk⟩ • Pi.single ⟨l, by omega⟩ (1 : ℝ))
        (0 : Fin m → ℝ) = Fin.append (0 : Fin n → ℝ) (qr.Q_A *ᵥ rjbd.v ⟨l, by omega⟩) + f ∧
    (∀ {ε_g : ℝ}, (∀ i : Fin k, ‖WithLp.toLp 2 (rjbd.g i)‖ ≤ ε_g) →
      ‖WithLp.toLp 2 f‖ ≤ Real.sqrt 2 * (l : ℝ) * ε_g) ∧
    ((Matrix.stackRows A L).pinvL2CondNumber * τ < 1 →
      ‖WithLp.toLp 2 f‖ ≤ (l : ℝ) * Real.sqrt 2 * (3 * (Matrix.stackRows A L).pinvL2CondNumber * τ +
        2 * ((Matrix.stackRows A L).pinvL2CondNumber * τ) ^ 2 /
          (1 - (Matrix.stackRows A L).pinvL2CondNumber * τ))) := by
  rcases l with _ | l'; · omega
  intro hkn f; let il : Fin k := ⟨l' + 1, hlk⟩; let il_prev : Fin k := ⟨l', by omega⟩
  have hne : Fin.castLE hkn il_prev ≠ Fin.castLE hkn il := by simp [Fin.ext_iff, il_prev, il]
  have hQA_ul : rjbd.α il • rjbd.u il =
      qr.Q_A *ᵥ rjbd.v il.castSucc - rjbd.β il_prev • rjbd.u il_prev := by
    have hu := rjbd.step_u il; simp only [show 0 < il.1 from Nat.succ_pos l', ↓reduceDIte] at hu
    rwa [rjbd.vtilde_eq_Q_mulVec il.castSucc, qr.Q_def, topBlock_stackRows_mulVec] at hu
  have hv_orth (j : Fin k) (_ : j.1 ≤ l') : dotProduct (rjbd.v il.castSucc) (rjbd.v j.castSucc) =
      0 := rjbd.v_dot_of_ne fun h ↦ by have hv := congrArg Fin.val h; dsimp [il] at hv; omega
  have hdot_prev : dotProduct (rjbd.u il_prev) (qr.Q_A *ᵥ rjbd.v il.castSucc) - rjbd.β il_prev =
      dotProduct (rjbd.v il.castSucc) (rjbd.g il_prev) := by
    rw [rjbd.dotProduct_u_QA_mulVec il_prev _ hv_orth, dotProduct_smul, smul_eq_mul,
      show il_prev.succ = il.castSucc from Fin.ext rfl, rjbd.v_dot_self il, mul_one]; ring
  have hnorm_param : ∀ {ε_g : ℝ}, (∀ i : Fin k, ‖WithLp.toLp 2 (rjbd.g i)‖ ≤ ε_g) →
      ‖WithLp.toLp 2 f‖ ≤ Real.sqrt 2 * ((l' + 1 : ℕ) : ℝ) * ε_g := fun hg ↦
    rjbd.norm_f_step_le (l' + 1) (Nat.le_of_lt hlk)
      (norm_toLp_eq_one_of_dot_self (rjbd.v_dot_self il)).le hg
  refine ⟨?_, hnorm_param, fun hκτ ↦ ?_⟩
  · change rjbd.paigePhat (l' + 1 + 1) hlk *ᵥ Fin.append (rjbd.β il_prev •
        Pi.single (Fin.castLE hkn il_prev) 1 + rjbd.α il • Pi.single (Fin.castLE hkn il) 1) 0 =
      Fin.append (0 : Fin n → ℝ) (qr.Q_A *ᵥ rjbd.v il.castSucc) + f
    rw [paigePhat_succ, paigePhat_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      paigeP_def, paigeP_def, paigeReflect_two_step hne (rjbd.u_dot_self il_prev) hQA_ul,
      hdot_prev, Matrix.mulVec_sub, rjbd.paigePhat_mulVec_bot_of_lt l' (by omega) _ hv_orth,
      show f = _ from rjbd.f_step_succ l' (by omega) (rjbd.v il.castSucc)]; abel
  · have hle := hnorm_param (fun i ↦ (rjbd.norm_g_le_of_cond_mul_lt_one hκτ i).2); linarith

/-! ### 2. `n`-Step Completion, Lemma 4.3, and Lemma 4.4 -/

/-- Cumulative Paige reflection product `\widetilde{P}_r = P_1 ⋯ P_r`. -/
noncomputable def paigeReflectProd {n m : ℕ} (u : Fin n → (Fin m → ℝ)) :
    (r : ℕ) → r ≤ n → Matrix (Fin (n + m)) (Fin (n + m)) ℝ
  | 0, _ => 1
  | r + 1, hr =>
    paigeReflectProd u r (Nat.le_of_succ_le hr) * Matrix.paigeReflect ⟨r, hr⟩ (u ⟨r, hr⟩)
@[simp] theorem paigeReflectProd_zero {n m : ℕ} (u : Fin n → (Fin m → ℝ)) (h0 : 0 ≤ n) :
    paigeReflectProd u 0 h0 = 1 := by rfl
theorem paigeReflectProd_succ {n m : ℕ} (u : Fin n → (Fin m → ℝ)) (r : ℕ) (hr : r + 1 ≤ n) :
    paigeReflectProd u (r + 1) hr = paigeReflectProd u r (Nat.le_of_succ_le hr) *
      Matrix.paigeReflect ⟨r, hr⟩ (u ⟨r, hr⟩) := by rfl

/-- When every `u i` has unit Euclidean norm, `paigeReflectProd u r hr` lies in `O(n + m)`. -/
theorem paigeReflectProd_mem_orthogonalGroup {n m : ℕ} {u : Fin n → (Fin m → ℝ)}
    (hu : ∀ i : Fin n, ‖WithLp.toLp 2 (u i)‖ = 1) (r : ℕ) (hr : r ≤ n) :
    paigeReflectProd u r hr ∈ Matrix.orthogonalGroup (Fin (n + m)) ℝ := by
  induction r with
  | zero => rw [paigeReflectProd_zero]; exact Submonoid.one_mem _
  | succ r ih =>
    rw [paigeReflectProd_succ]; exact Submonoid.mul_mem _ (ih (Nat.le_of_succ_le hr))
      (Matrix.paigeReflect_mem_orthogonalGroup _
        (by rw [← norm_toLp_sq_eq_dotProduct, hu ⟨r, hr⟩, one_pow]))

private theorem paigeReflectProd_eq_paigePhat (rjbd : ReorthJBD A L qr τ k)
    {u : Fin n → (Fin m → ℝ)} (hu : ∀ i : Fin k, u (Fin.castLE rjbd.k_le_n i) = rjbd.u i)
    (r : ℕ) (hr : r ≤ k) : paigeReflectProd u r (hr.trans rjbd.k_le_n) = rjbd.paigePhat r hr := by
  induction r with
  | zero => rw [paigeReflectProd_zero, paigePhat_zero]
  | succ r ih =>
    rw [paigeReflectProd_succ, paigePhat_succ, ih (Nat.le_of_succ_le hr), paigeP_def, ← hu ⟨r, hr⟩]
    rfl
private theorem paigeReflectProd_mulVec_trim {n m : ℕ} (u : Fin n → (Fin m → ℝ)) {r s : ℕ}
    (hrs : r ≤ s) (hsn : s ≤ n) {x : Fin (n + m) → ℝ}
    (hx : ∀ j : Fin n, r ≤ j.1 → j.1 < s → dotProduct (Matrix.paigeReflectVec j (u j)) x = 0) :
    paigeReflectProd u s hsn *ᵥ x = paigeReflectProd u r (hrs.trans hsn) *ᵥ x := by
  induction s with
  | zero => obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hrs; rfl
  | succ s' ih =>
    by_cases hrs' : r ≤ s'
    · rw [paigeReflectProd_succ, ← Matrix.mulVec_mulVec, Matrix.paigeReflect_mulVec,
        hx ⟨s', hsn⟩ hrs' (Nat.lt_succ_self s'), zero_smul, sub_zero,
        ih hrs' (Nat.le_of_succ_le hsn) fun j hj1 hj2 ↦ hx j hj1 (Nat.lt_succ_of_lt hj2)]
    · have hrs_eq : r = s' + 1 := by omega
      subst hrs_eq; rfl
private theorem paigeReflectProd_col_zero {n m : ℕ} (u : Fin n → (Fin m → ℝ)) {α₀ : ℝ}
    {w : Fin m → ℝ} (hn0 : 0 < n) (h0 : α₀ • u ⟨0, hn0⟩ = w) : paigeReflectProd u 1 hn0 *ᵥ
      Fin.append (α₀ • Pi.single ⟨0, hn0⟩ (1 : ℝ)) (0 : Fin m → ℝ) =
        Fin.append (0 : Fin n → ℝ) w := by
  rw [paigeReflectProd_succ, paigeReflectProd_zero, Matrix.one_mul,
    show Fin.append (α₀ • Pi.single ⟨0, hn0⟩ (1 : ℝ)) (0 : Fin m → ℝ) =
      α₀ • Fin.append (Pi.single ⟨0, hn0⟩ 1) 0 by rw [append_smul, smul_zero],
    Matrix.mulVec_smul, Matrix.paigeReflect_mulVec_top_single_eq,
    show α₀ • Fin.append (0 : Fin n → ℝ) (u ⟨0, hn0⟩) =
      Fin.append 0 (α₀ • u ⟨0, hn0⟩) by rw [append_smul, smul_zero], h0]
private theorem exists_orth_unit_smul_eq {n r : ℕ} (hr : r < n) (v : Fin r → (Fin n → ℝ))
    (hv : (colsMatrix v).IsOrthonormalCols) (x : Fin n → ℝ) (hx : ∀ j, dotProduct (v j) x = 0) :
    ∃ (β : ℝ) (vn : Fin n → ℝ), 0 ≤ β ∧ dotProduct vn vn = 1 ∧
      (∀ j, dotProduct (v j) vn = 0) ∧ β • vn = x ∧ (‖WithLp.toLp 2 x‖ = 1 → vn = x) := by
  let β : ℝ := ‖WithLp.toLp 2 x‖; by_cases hβ : β = 0
  · have hx0 : x = 0 := funext fun i ↦
      congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i) (norm_eq_zero.mp hβ)
    obtain ⟨U_perp, hUp_orth, hUp_zero, _⟩ := Matrix.exists_isOrthonormalCols_compl hv
    let idx0 : Fin (n - r) := ⟨0, Nat.sub_pos_of_lt hr⟩
    refine ⟨0, U_perp.col idx0, le_rfl, ?_, fun j ↦ ?_, by rw [zero_smul, hx0],
      fun h1 ↦ absurd (hβ.symm.trans h1) zero_ne_one⟩
    · simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, dotProduct,
        Matrix.col_apply] using congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hUp_orth)
          idx0) idx0
    · simpa only [Matrix.mul_apply, Matrix.transpose_apply, colsMatrix_apply, Matrix.zero_apply,
        dotProduct, Matrix.col_apply] using congrFun (congrFun hUp_zero j) idx0
  · have hpos : 0 < β := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hβ)
    have hvn_norm : ‖WithLp.toLp 2 (β⁻¹ • x)‖ = 1 := by
      change ‖β⁻¹ • WithLp.toLp 2 x‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hβ]
    exact ⟨β, β⁻¹ • x, hpos.le, by rw [← norm_toLp_sq_eq_dotProduct, hvn_norm, one_pow],
      fun j ↦ by rw [dotProduct_smul, hx j, smul_zero],
      by rw [smul_smul, mul_inv_cancel₀ hβ, one_smul],
      fun h1 ↦ by dsimp only [β]; rw [h1, inv_one, one_smul]⟩
private theorem snoc_isOrthonormalCols {n r : ℕ} {v : Fin r → (Fin n → ℝ)}
    (hv : (colsMatrix v).IsOrthonormalCols) {v_next : Fin n → ℝ}
    (hself : dotProduct v_next v_next = 1) (horth : ∀ j : Fin r, dotProduct (v j) v_next = 0) :
    (colsMatrix fun i : Fin (r + 1) ↦ if h : i.1 < r then v ⟨i.1, h⟩ else v_next).IsOrthonormalCols
    := by
  rw [colsMatrix_isOrthonormalCols_iff]; intro i j; by_cases hi : i.1 < r
  · by_cases hj : j.1 < r
    · have hij := (colsMatrix_isOrthonormalCols_iff v).mp hv ⟨i.1, hi⟩ ⟨j.1, hj⟩
      simp only [hi, hj, ↓reduceDIte] at hij ⊢; by_cases heq : i = j; · subst heq; simpa using hij
      simpa [heq, Fin.mk.injEq, show i.1 ≠ j.1 from fun h ↦ heq (Fin.ext h)] using hij
    · simp only [hi, hj, ↓reduceDIte, show i ≠ j from fun h ↦ hj (h ▸ hi), ↓reduceIte]
      exact horth ⟨i.1, hi⟩
  · by_cases hj : j.1 < r
    · simp only [hi, hj, ↓reduceDIte, show i ≠ j from fun h ↦ hi (h.symm ▸ hj), ↓reduceIte]
      rw [dotProduct_comm]; exact horth ⟨j.1, hj⟩
    · simp only [hj, ↓reduceDIte, show i = j from Fin.ext (by omega), ↓reduceIte, hself]
private theorem exists_cgs_completion (qr : CompactQR A L) (hnm : n ≤ m) :
    ∀ (rem s : ℕ) (_ : s + rem = n) (u : Fin s → (Fin m → ℝ)) (_ : ∀ i, ‖WithLp.toLp 2 (u i)‖ = 1)
      (v : Fin s → (Fin n → ℝ)) (_ : (colsMatrix v).IsOrthonormalCols) (α β : Fin s → ℝ)
      (_ : ∀ i, 0 ≤ α i) (_ : ∀ i, 0 ≤ β i) (_ : ∀ i : Fin s, i.1 + 1 = n → β i = 0)
      (v_cur : s < n → (Fin n → ℝ)) (_ : ∀ hs, dotProduct (v_cur hs) (v_cur hs) = 1)
      (_ : ∀ hs (j : Fin s), dotProduct (v j) (v_cur hs) = 0),
      ∃ (ucheck : Fin n → (Fin m → ℝ)) (vcheck : Fin n → (Fin n → ℝ)) (αc βc : Fin n → ℝ),
        (∀ i, ‖WithLp.toLp 2 (ucheck i)‖ = 1) ∧ (colsMatrix vcheck).IsOrthonormalCols ∧
        (∀ i, 0 ≤ αc i) ∧ (∀ i, 0 ≤ βc i) ∧ (∀ i (hi : i.1 < s), ucheck i = u ⟨i.1, hi⟩) ∧
        (∀ i (hi : i.1 < s), vcheck i = v ⟨i.1, hi⟩) ∧ (∀ hs : s < n, vcheck ⟨s, hs⟩ = v_cur hs) ∧
        (∀ i (hi : i.1 < s), αc i = α ⟨i.1, hi⟩) ∧ (∀ i (hi : i.1 < s), βc i = β ⟨i.1, hi⟩) ∧
        (∀ hn0 : 0 < n, βc ⟨n - 1, Nat.sub_one_lt_of_lt hn0⟩ = 0) ∧
        (∀ i : Fin n, s ≤ i.1 → αc i • ucheck i = qr.Q_A *ᵥ vcheck i -
          if h0 : 0 < i.1 then βc ⟨i.1 - 1, by omega⟩ • ucheck ⟨i.1 - 1, by omega⟩ else 0) ∧
        (∀ i l : Fin n, s ≤ i.1 → i.1 < l.1 →
          dotProduct (ucheck i) (qr.Q_A *ᵥ vcheck l) = if l.1 = i.1 + 1 then βc i else 0) := by
  intro rem; induction rem with
  | zero =>
    intro s hrem u hu v hv α β hα hβ hβ_end _ _ _; obtain rfl : s = n := by omega
    exact ⟨u, v, α, β, hu, hv, hα, hβ, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ by omega,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun hn0 ↦ hβ_end ⟨s - 1, by omega⟩ (by dsimp; omega),
      fun _ _ ↦ by omega, fun _ _ _ _ ↦ by omega⟩
  | succ rem ih =>
    intro s hrem u hu v hv α β hα hβ hβ_end v_cur hvc_dot hvc_orth
    have hs : s < n := by omega
    let vs := v_cur hs; have hv' := snoc_isOrthonormalCols hv (hvc_dot hs) (hvc_orth hs)
    obtain ⟨α_s, u_s, hα_s, hu_s_dot, _, hstep_u, _⟩ := exists_orth_unit_smul_eq (r := 0) (by omega)
      Fin.elim0 ((colsMatrix_isOrthonormalCols_iff _).mpr fun i ↦ i.elim0)
      (qr.Q_A *ᵥ vs - if h0 : 0 < s then β ⟨s - 1, by omega⟩ • u ⟨s - 1, by omega⟩ else 0)
      fun i ↦ i.elim0
    have hu_s : ‖WithLp.toLp 2 u_s‖ = 1 := norm_toLp_eq_one_of_dot_self hu_s_dot
    let v' (i : Fin (s + 1)) : Fin n → ℝ := if hi : i.1 < s then v ⟨i.1, hi⟩ else vs
    let r_s := qr.Q_Aᵀ *ᵥ u_s - α_s • vs; let w_s := r_s - ∑ j : Fin (s + 1), (r_s ⬝ᵥ v' j) • v' j
    obtain ⟨β_s, v_next, hβ_s, hβ_s_end, hvn⟩ :
        ∃ (β_s : ℝ) (v_next : s + 1 < n → (Fin n → ℝ)), 0 ≤ β_s ∧ (s + 1 = n → β_s = 0) ∧
          ∀ hs1 : s + 1 < n, dotProduct (v_next hs1) (v_next hs1) = 1 ∧
            (∀ j : Fin (s + 1), dotProduct (v' j) (v_next hs1) = 0) ∧ β_s • v_next hs1 = w_s :=
      if hs1 : s + 1 < n then by
        obtain ⟨β_s, vn, hβ_s, hdot, horth, hsmul, _⟩ :=
          exists_orth_unit_smul_eq hs1 v' hv' w_s (cgs_reorth_orthogonal v' hv' r_s)
        exact ⟨β_s, fun _ ↦ vn, hβ_s, fun _ ↦ by omega, fun _ ↦ ⟨hdot, horth, hsmul⟩⟩
      else ⟨0, fun h ↦ absurd h hs1, le_rfl, fun _ ↦ rfl, fun h ↦ absurd h hs1⟩
    let u' (i : Fin (s + 1)) : Fin m → ℝ := if hi : i.1 < s then u ⟨i.1, hi⟩ else u_s
    let α' (i : Fin (s + 1)) : ℝ := if hi : i.1 < s then α ⟨i.1, hi⟩ else α_s
    let β' (i : Fin (s + 1)) : ℝ := if hi : i.1 < s then β ⟨i.1, hi⟩ else β_s
    obtain ⟨ucheck, vcheck, αcheck, βcheck, hu_n, hv_n, hα_n, hβ_n, hu_ext, hv_ext, hvc_eq,
      hα_ext, hβ_ext, hβ_last, htail_u, htail_v⟩ := ih (s + 1) (by omega) u'
      (fun i ↦ if h : i.1 < s then by simpa [u', h] using hu _ else by simpa [u', h] using hu_s)
      v' hv' α' β'
      (fun i ↦ if h : i.1 < s then by simpa [α', h] using hα _ else by simpa [α', h] using hα_s)
      (fun i ↦ if h : i.1 < s then by simpa [β', h] using hβ _ else by simpa [β', h] using hβ_s)
      (fun i he ↦ if h : i.1 < s then by simpa [β', h] using hβ_end _ he
        else by simpa [β', h] using hβ_s_end (by omega))
      v_next (fun hs1 ↦ (hvn hs1).1) (fun hs1 ↦ (hvn hs1).2.1)
    refine ⟨ucheck, vcheck, αcheck, βcheck, hu_n, hv_n, hα_n, hβ_n,
      fun i hi ↦ by rw [hu_ext i (by omega)]; simp [u', hi],
      fun i hi ↦ by rw [hv_ext i (by omega)]; dsimp [v']; simp only [hi, ↓reduceDIte],
      fun hs' ↦ by rw [hv_ext ⟨s, hs'⟩ (Nat.lt_succ_self s)]; simp [v', vs],
      fun i hi ↦ by rw [hα_ext i (by omega)]; simp [α', hi],
      fun i hi ↦ by rw [hβ_ext i (by omega)]; simp [β', hi], hβ_last,
      fun i hsi ↦ ?_, fun i l hsi hil ↦ ?_⟩
    · by_cases hi1 : s + 1 ≤ i.1; · exact htail_u i hi1
      rw [hα_ext i (by omega), hu_ext i (by omega), hv_ext i (by omega)]
      simp only [α', u', v', show ¬ i.1 < s by omega, ↓reduceDIte]; by_cases h0 : 0 < i.1
      · simp only [h0, ↓reduceDIte, hβ_ext ⟨i.1 - 1, by omega⟩ (by dsimp; omega),
          hu_ext ⟨i.1 - 1, by omega⟩ (by dsimp; omega), β', u', show i.1 - 1 < s by omega]
        simp only [show 0 < s by omega, ↓reduceDIte] at hstep_u
        convert hstep_u using 4 <;> exact Fin.ext (by dsimp; omega)
      · simpa only [h0, show ¬ 0 < s by omega, ↓reduceDIte] using hstep_u
    · by_cases hi1 : s + 1 ≤ i.1; · exact htail_v i l hi1 hil
      have hs1 : s + 1 < n := by omega
      have hlt1 : i.1 < s + 1 := by omega
      rw [hu_ext i hlt1, hβ_ext i hlt1]; simp only [u', β', show ¬ i.1 < s by omega, ↓reduceDIte]
      have hQA_u : qr.Q_Aᵀ *ᵥ u_s = α_s • vs + β_s • v_next hs1 +
          ∑ j : Fin (s + 1), dotProduct r_s (v' j) • v' j := by
        ext c; have hc := congrFun (hvn hs1).2.2 c
        simp only [w_s, r_s, Pi.sub_apply, Pi.add_apply] at hc ⊢; linarith
      have hdot_v (j : Fin (s + 1)) : dotProduct (v' j) (vcheck l) = 0 := by
        rw [show v' j = vcheck ⟨j.1, by omega⟩ from (hv_ext ⟨j.1, by omega⟩ j.2).symm]
        simpa [show (⟨j.1, by omega⟩ : Fin n) ≠ l from fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega] using
          (colsMatrix_isOrthonormalCols_iff vcheck).mp hv_n ⟨j.1, by omega⟩ l
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQA_u,
        show vs = v' (Fin.last s) by simp [v'], add_dotProduct, add_dotProduct, smul_dotProduct,
        smul_eq_mul, hdot_v (Fin.last s), mul_zero, zero_add, sum_dotProduct,
        Finset.sum_eq_zero (fun j _ ↦ by rw [smul_dotProduct, smul_eq_mul, hdot_v j, mul_zero]),
        add_zero, smul_dotProduct, smul_eq_mul, ← hvc_eq hs1]
      have horth_s1 := (colsMatrix_isOrthonormalCols_iff vcheck).mp hv_n ⟨s + 1, hs1⟩ l
      by_cases hls1 : l.1 = i.1 + 1
      · rw [show (⟨s + 1, hs1⟩ : Fin n) = l from Fin.ext (by dsimp; omega)] at horth_s1 ⊢
        simp [hls1, horth_s1]
      · simp [hls1, show (⟨s + 1, hs1⟩ : Fin n) ≠ l from fun h ↦ hls1
          (by have := congrArg Fin.val h; dsimp at this; omega), horth_s1]

/-- **Repaired Lemma 4.3** (column-indexed `f_trail`): when
`n ≤ m` and `k < n`, exact CGS Lanczos steps extend `k`-step rJBD to unit `\check{u}`, orthogonal
`colsMatrix \check{v}`, `\check{α}, \check{β} ≥ 0`, and `f_trail` with `‖f_trail c‖ ≤ √2 k ε_g`. -/
theorem lem4_2 (rjbd : ReorthJBD A L qr τ k) (hnm : n ≤ m) (hkn : k < n) :
    ∃ (ucheck : Fin n → (Fin m → ℝ)) (vcheck : Fin n → (Fin n → ℝ))
      (αcheck βcheck : Fin n → ℝ) (f_trail : Fin n → (Fin (n + m) → ℝ)),
      (∀ i, ‖WithLp.toLp 2 (ucheck i)‖ = 1) ∧ (colsMatrix vcheck).IsOrthonormalCols ∧
      colsMatrix vcheck ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ (∀ i, 0 ≤ αcheck i) ∧
      (∀ i, 0 ≤ βcheck i) ∧ (∀ i : Fin k, ucheck (Fin.castLE rjbd.k_le_n i) = rjbd.u i) ∧
      (∀ i : Fin k, vcheck (Fin.castLE rjbd.k_le_n i) = rjbd.v i.castSucc) ∧
      (‖WithLp.toLp 2 (rjbd.v (Fin.last k))‖ = 1 → vcheck ⟨k, hkn⟩ = rjbd.v (Fin.last k)) ∧
      (∀ hk0 : 0 < k, βcheck ⟨k - 1, by omega⟩ • vcheck ⟨k, hkn⟩ =
        rjbd.β ⟨k - 1, by omega⟩ • rjbd.v (Fin.last k)) ∧
      (∀ i : Fin k, αcheck (Fin.castLE rjbd.k_le_n i) = rjbd.α i) ∧
      (∀ i : Fin k, βcheck (Fin.castLE rjbd.k_le_n i) = rjbd.β i) ∧ βcheck ⟨n - 1, by omega⟩ = 0 ∧
      (∀ l, k ≤ l → (hln : l < n) → paigeReflectProd ucheck (l + 1) hln *ᵥ Fin.append
          ((if hl0 : 0 < l then βcheck ⟨l - 1, by omega⟩ • Pi.single ⟨l - 1, by omega⟩ (1 : ℝ)
            else 0) + αcheck ⟨l, hln⟩ • Pi.single ⟨l, hln⟩ (1 : ℝ)) (0 : Fin m → ℝ) =
        Fin.append (0 : Fin n → ℝ) (qr.Q_A *ᵥ vcheck ⟨l, hln⟩) + f_trail ⟨l, hln⟩) ∧
      (∀ {ε_g : ℝ}, (∀ i : Fin k, ‖WithLp.toLp 2 (rjbd.g i)‖ ≤ ε_g) →
        ∀ c : Fin n, ‖WithLp.toLp 2 (f_trail c)‖ ≤ Real.sqrt 2 * (k : ℝ) * ε_g) ∧
      ((Matrix.stackRows A L).pinvL2CondNumber * τ < 1 → ∀ c : Fin n,
        ‖WithLp.toLp 2 (f_trail c)‖ ≤ (k : ℝ) * Real.sqrt 2 *
          (3 * (Matrix.stackRows A L).pinvL2CondNumber * τ +
            2 * ((Matrix.stackRows A L).pinvL2CondNumber * τ) ^ 2 /
              (1 - (Matrix.stackRows A L).pinvL2CondNumber * τ))) := by
  obtain ⟨_, vk, _, hvk_dot, hvk_orth, _, hvk_unit⟩ := exists_orth_unit_smul_eq hkn
    (fun j : Fin k ↦ rjbd.v j.castSucc) rjbd.V_prefix_isOrthonormalCols (rjbd.v (Fin.last k))
    rjbd.v_last_dot
  obtain ⟨ucheck, vcheck, αcheck, βcheck, hu_n, hv_n, hα_n, hβ_n, hu_ext, hv_ext, hvc_eq,
    hα_ext, hβ_ext, hβ_last, htail_u, htail_v⟩ := exists_cgs_completion qr hnm (n - k) k
      (Nat.add_sub_of_le rjbd.k_le_n) rjbd.u rjbd.u_norm (fun j ↦ rjbd.v j.castSucc)
      rjbd.V_prefix_isOrthonormalCols rjbd.α rjbd.β rjbd.α_nonneg rjbd.β_nonneg
      (fun _ _ ↦ by omega) (fun _ ↦ vk) (fun _ ↦ hvk_dot) (fun _ ↦ hvk_orth)
  have hv_ij := (colsMatrix_isOrthonormalCols_iff vcheck).mp hv_n
  have hu_pre (i : Fin k) : ucheck (Fin.castLE rjbd.k_le_n i) = rjbd.u i := hu_ext _ i.2
  have hv_pre (i : Fin k) : vcheck (Fin.castLE rjbd.k_le_n i) = rjbd.v i.castSucc := hv_ext _ i.2
  have hv_k_unit (h1 : ‖WithLp.toLp 2 (rjbd.v (Fin.last k))‖ = 1) :
      vcheck ⟨k, hkn⟩ = rjbd.v (Fin.last k) := (hvc_eq hkn).trans (hvk_unit h1)
  have hv_k_beta (hk0 : 0 < k) : βcheck ⟨k - 1, by omega⟩ • vcheck ⟨k, hkn⟩ =
      rjbd.β ⟨k - 1, by omega⟩ • rjbd.v (Fin.last k) := by
    rw [hβ_ext _ (Nat.sub_one_lt_of_lt hk0)]; rcases rjbd.vtilde_last_norm with hzero | hunit
    · rw [(hzero hk0).1, zero_smul, zero_smul]
    · rw [hv_k_unit (by simpa [rjbd.vtilde_eq_Q_mulVec (Fin.last k),
        norm_mulVec_of_isOrthonormalCols qr.Q_isOrthonormalCols] using hunit.1)]
  let f_trail (c : Fin n) : Fin (n + m) → ℝ := rjbd.f_step k le_rfl (vcheck c)
  have hf_norm : ∀ {ε_g : ℝ}, (∀ i : Fin k, ‖WithLp.toLp 2 (rjbd.g i)‖ ≤ ε_g) →
      ∀ c : Fin n, ‖WithLp.toLp 2 (f_trail c)‖ ≤ Real.sqrt 2 * (k : ℝ) * ε_g := fun hg c ↦
    rjbd.norm_f_step_le k le_rfl (norm_toLp_eq_one_of_dot_self (by simpa using hv_ij c c)).le hg
  refine ⟨ucheck, vcheck, αcheck, βcheck, f_trail, hu_n, hv_n,
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr (Matrix.isOrthonormalCols_iff.mp hv_n), hα_n,
    hβ_n, hu_pre, hv_pre, hv_k_unit, hv_k_beta, fun i ↦ hα_ext _ i.2, fun i ↦ hβ_ext _ i.2,
    hβ_last (Nat.zero_lt_of_lt hkn), ?_, hf_norm, fun hκτ c ↦ ?_⟩
  · intro l hkl hln; rcases l with _ | l'
    · obtain rfl : k = 0 := by omega
      simp only [f_trail, Nat.lt_irrefl 0, ↓reduceDIte, zero_add, f_step_zero, add_zero]
      exact paigeReflectProd_col_zero ucheck hln (by simpa using htail_u ⟨0, hln⟩ (Nat.zero_le 0))
    · let cl : Fin n := ⟨l' + 1, hln⟩; let cl_prev : Fin n := ⟨l', by omega⟩
      have hne_prev : cl_prev ≠ cl := by simp [Fin.ext_iff, cl_prev, cl]
      have hstep_ul : αcheck cl • ucheck cl =
          qr.Q_A *ᵥ vcheck cl - βcheck cl_prev • ucheck cl_prev := by
        have h := htail_u cl hkl; dsimp only [cl, cl_prev] at h ⊢
        simpa only [Nat.succ_pos l', Nat.add_sub_cancel, ↓reduceDIte] using h
      have hv_orth_pre (j : Fin k) : dotProduct (vcheck cl) (rjbd.v j.castSucc) = 0 := by
        rw [← hv_pre j]; simpa [show cl ≠ Fin.castLE rjbd.k_le_n j from fun h ↦ by
          have := congrArg Fin.val h; dsimp [cl] at this; omega] using
          hv_ij cl (Fin.castLE rjbd.k_le_n j)
      simp only [Nat.succ_pos l', ↓reduceDIte]
      change paigeReflectProd ucheck (l' + 1 + 1) hln *ᵥ Fin.append
          (βcheck cl_prev • Pi.single cl_prev 1 + αcheck cl • Pi.single cl 1) 0 =
        Fin.append (0 : Fin n → ℝ) (qr.Q_A *ᵥ vcheck cl) + rjbd.f_step k le_rfl (vcheck cl)
      rw [show paigeReflectProd ucheck (l' + 1 + 1) hln = paigeReflectProd ucheck l' (by omega) *
          Matrix.paigeReflect cl_prev (ucheck cl_prev) * Matrix.paigeReflect cl (ucheck cl) by
        rw [paigeReflectProd_succ, paigeReflectProd_succ], ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, paigeReflect_two_step hne_prev
          (by rw [← norm_toLp_sq_eq_dotProduct, hu_n cl_prev, one_pow]) hstep_ul]
      rcases eq_or_lt_of_le hkl with rfl | hk_lt_l
      · let ik' : Fin (l' + 1) := ⟨l', Nat.lt_succ_self l'⟩
        have hcl_prev_eq : cl_prev = Fin.castLE rjbd.k_le_n ik' := Fin.ext rfl
        have hu_k' : ucheck cl_prev = rjbd.u ik' := hcl_prev_eq ▸ hu_pre ik'
        have hdot_k' : dotProduct (ucheck cl_prev) (qr.Q_A *ᵥ vcheck cl) - βcheck cl_prev =
            dotProduct (vcheck cl) (rjbd.g ik') := by
          rw [hu_k', rjbd.dotProduct_u_QA_mulVec ik' _ (fun j _ ↦ hv_orth_pre j),
            show ik'.succ = Fin.last (l' + 1) from Fin.ext rfl, show rjbd.β ik' •
              rjbd.v (Fin.last (l' + 1)) = βcheck cl_prev • vcheck cl from
              (hv_k_beta (Nat.succ_pos l')).symm,
            dotProduct_smul, smul_eq_mul, show dotProduct (vcheck cl) (vcheck cl) = 1 by
              simpa using hv_ij cl cl, mul_one]; ring
        rw [hdot_k', hu_k', hcl_prev_eq, paigeReflectProd_eq_paigePhat rjbd hu_pre l' (by omega),
          Matrix.mulVec_sub, rjbd.paigePhat_mulVec_bot_of_lt l' (Nat.lt_succ_self l') _
            (fun j _ ↦ hv_orth_pre j), rjbd.f_step_succ l' (Nat.le_refl (l' + 1)) (vcheck cl)]; abel
      · rw [show dotProduct (ucheck cl_prev) (qr.Q_A *ᵥ vcheck cl) - βcheck cl_prev = 0 by
            simpa [cl_prev, cl] using sub_eq_zero.mpr (htail_v cl_prev cl
              (by dsimp [cl_prev]; omega) (by dsimp [cl_prev, cl]; omega)),
          zero_smul, sub_zero, paigeReflectProd_mulVec_trim ucheck (show k ≤ l' by omega) (by omega)
            (fun j hj1 _ ↦ by
              rw [Matrix.paigeReflectVec_def, dotProduct_append, dotProduct_zero,
                zero_add]; simpa [show cl.1 ≠ j.1 + 1 by dsimp [cl]; omega] using
                htail_v j cl hj1 (by dsimp [cl]; omega)),
          paigeReflectProd_eq_paigePhat rjbd hu_pre k le_rfl,
          rjbd.paigePhat_mulVec_bot_of_orth k le_rfl (vcheck cl) (fun j _ ↦ hv_orth_pre j)
            fun j _ ↦ if hj1 : j.1 + 1 < k then by
              rw [dotProduct_smul, smul_eq_mul, show j.succ =
                (⟨j.1 + 1, hj1⟩ : Fin k).castSucc from Fin.ext rfl,
                hv_orth_pre ⟨j.1 + 1, hj1⟩, mul_zero]
            else by
              have hk_pos : 0 < k := Nat.zero_lt_of_lt j.2
              rw [show j.succ = Fin.last k from Fin.ext (by simp; omega),
                show j = ⟨k - 1, Nat.sub_one_lt_of_lt hk_pos⟩ from Fin.ext (by dsimp; omega),
                ← hv_k_beta hk_pos, dotProduct_smul, smul_eq_mul,
                show dotProduct (vcheck cl) (vcheck ⟨k, hkn⟩) = 0 by
                  simpa [show cl ≠ ⟨k, hkn⟩ from fun h ↦ by
                    have := congrArg Fin.val h; dsimp [cl] at this; omega] using
                    hv_ij cl ⟨k, hkn⟩, mul_zero]]
  · have hle := hf_norm (fun i ↦ (rjbd.norm_g_le_of_cond_mul_lt_one hκτ i).2) c; linarith

private theorem stackRows_col {d₁ d₂ c_dim : ℕ} (M₁ : Matrix (Fin d₁) (Fin c_dim) ℝ)
    (M₂ : Matrix (Fin d₂) (Fin c_dim) ℝ) (c : Fin c_dim) :
    (Matrix.stackRows M₁ M₂).col c = Fin.append (M₁.col c) (M₂.col c) := by
  ext r; rw [Matrix.col_apply, Matrix.stackRows_apply]
  exact if hr : r.1 < d₁ then by simp [hr, append_apply_lt]
    else by simp [hr, append_apply_ge _ _ (not_lt.mp hr)]
private theorem stackRows_eq_mul_of_col_eq {ucheck : Fin n → (Fin m → ℝ)}
    {vcheck : Fin n → (Fin n → ℝ)} {αcheck βcheck : Fin n → ℝ} {f : Fin n → (Fin (n + m) → ℝ)}
    (hcol : ∀ c : Fin n, paigeReflectProd ucheck (c.1 + 1) c.2 *ᵥ Fin.append
        ((if hc : 0 < c.1 then βcheck ⟨c.1 - 1, by omega⟩ • Pi.single ⟨c.1 - 1, by omega⟩ (1 : ℝ)
          else 0) + αcheck c • Pi.single c 1) (0 : Fin m → ℝ) =
      Fin.append (0 : Fin n → ℝ) (qr.Q_A *ᵥ vcheck c) + f c) :
    Matrix.stackRows (0 : Matrix (Fin n) (Fin n) ℝ) (qr.Q_A * colsMatrix vcheck) + colsMatrix f =
      paigeReflectProd ucheck n le_rfl *
        Matrix.stackRows (upperBidiagOf αcheck βcheck) (0 : Matrix (Fin m) (Fin n) ℝ) := by
  have hBcol (c : Fin n) : (upperBidiagOf αcheck βcheck).col c =
      (if hc : 0 < c.1 then βcheck ⟨c.1 - 1, by omega⟩ • Pi.single ⟨c.1 - 1, by omega⟩ (1 : ℝ)
        else 0) + αcheck c • Pi.single c 1 := by
    have hc := colsMatrix_mul_upperBidiagOf_col (fun j ↦ Pi.single j (1 : ℝ)) αcheck βcheck c
    rwa [show colsMatrix (fun j : Fin n ↦ Pi.single j (1 : ℝ)) = 1 by
      ext r j; simp [Matrix.one_apply, Pi.single_apply], Matrix.one_mul, add_comm] at hc
  ext r c; have hlhs := congrFun (stackRows_col (0 : Matrix (Fin n) (Fin n) ℝ)
    (qr.Q_A * colsMatrix vcheck) c) r; rw [Matrix.col_apply, mul_colsMatrix] at hlhs
  change _ = (paigeReflectProd ucheck n le_rfl *ᵥ
    (Matrix.stackRows (upperBidiagOf αcheck βcheck) (0 : Matrix (Fin m) (Fin n) ℝ)).col c) r
  rw [stackRows_col, show (0 : Matrix (Fin m) (Fin n) ℝ).col c = 0 from rfl,
    paigeReflectProd_mulVec_trim ucheck c.2 le_rfl (fun j hj _ ↦ by
      rw [Matrix.paigeReflectVec_def, dotProduct_append, dotProduct_zero, add_zero,
        neg_dotProduct, single_dotProduct, one_mul, Matrix.col_apply,
        upperBidiagOf_isUpperTriangular αcheck βcheck (show c < j from Fin.lt_def.mpr (by omega)),
        neg_zero]), hBcol, hcol c, Matrix.add_apply, colsMatrix_apply, Pi.add_apply,
    mul_colsMatrix, hlhs]; rfl

/-- **Repaired Lemma 4.4** (column-indexed `F_k = colsMatrix f`):
for `n ≤ m`, there exist `Ptilde_n ∈ O(n + m)`, `colsMatrix vcheck ∈ O(n)` extending `V_k`,
`αcheck, βcheck` extending `B_k`, and `f` (`f 0 = 0`, `‖f c‖ ≤ √2 k ε_g`) with `\label{Bn}`. -/
theorem lem4_3 (rjbd : ReorthJBD A L qr τ k) (hnm : n ≤ m) :
    ∃ (ucheck : Fin n → (Fin m → ℝ)) (vcheck : Fin n → (Fin n → ℝ))
      (αcheck βcheck : Fin n → ℝ) (f : Fin n → (Fin (n + m) → ℝ)),
      let Ptilde_n := paigeReflectProd ucheck n le_rfl
      Ptilde_n ∈ Matrix.orthogonalGroup (Fin (n + m)) ℝ ∧ (colsMatrix vcheck).IsOrthonormalCols ∧
      colsMatrix vcheck ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      (∀ i : Fin k, vcheck (Fin.castLE rjbd.k_le_n i) = rjbd.v i.castSucc) ∧
      (∀ i : Fin k, αcheck (Fin.castLE rjbd.k_le_n i) = rjbd.α i) ∧
      (∀ i : Fin k, βcheck (Fin.castLE rjbd.k_le_n i) = rjbd.β i) ∧
      (∀ (hk0 : 0 < k) (hkn : k < n), βcheck ⟨k - 1, by omega⟩ • vcheck ⟨k, hkn⟩ =
        rjbd.β ⟨k - 1, by omega⟩ • rjbd.v (Fin.last k)) ∧ (∀ hn0 : 0 < n, f ⟨0, hn0⟩ = 0) ∧
      (∀ c : Fin n, 0 < c.1 → (hck : c.1 < k) →
        f c = rjbd.f_step c.1 (Nat.le_of_lt hck) (rjbd.v ⟨c.1, by omega⟩)) ∧
      Matrix.stackRows (0 : Matrix (Fin n) (Fin n) ℝ) (qr.Q_A * colsMatrix vcheck) + colsMatrix f =
        Ptilde_n * Matrix.stackRows (upperBidiagOf αcheck βcheck) (0 : Matrix (Fin m) (Fin n) ℝ) ∧
      (∀ {ε_g : ℝ}, (∀ i : Fin k, ‖WithLp.toLp 2 (rjbd.g i)‖ ≤ ε_g) →
        ∀ c : Fin n, ‖WithLp.toLp 2 (f c)‖ ≤ Real.sqrt 2 * (k : ℝ) * ε_g) := by
  have hu0_eq (hk0 : 0 < k) : rjbd.α ⟨0, hk0⟩ • rjbd.u ⟨0, hk0⟩ =
      qr.Q_A *ᵥ rjbd.v (⟨0, hk0⟩ : Fin k).castSucc := by
    have h := rjbd.step_u ⟨0, hk0⟩; simp only [Nat.lt_irrefl 0, ↓reduceDIte, sub_zero] at h
    rwa [rjbd.vtilde_eq_Q_mulVec (⟨0, hk0⟩ : Fin k).castSucc, qr.Q_def,
      topBlock_stackRows_mulVec] at h
  have hnorm_lt {ε_g : ℝ} (hg : ∀ i, ‖WithLp.toLp 2 (rjbd.g i)‖ ≤ ε_g) {r : ℕ} (hr0 : 0 < r)
      (hrk : r < k) : ‖WithLp.toLp 2 (rjbd.f_step r (Nat.le_of_lt hrk) (rjbd.v ⟨r, by omega⟩))‖ ≤
        Real.sqrt 2 * (k : ℝ) * ε_g :=
    ((rjbd.lem4_1 hr0 hrk).2.1 hg).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_of_lt hrk)) (Real.sqrt_nonneg 2))
      ((norm_nonneg _).trans (hg ⟨r, hrk⟩)))
  rcases lt_or_eq_of_le rjbd.k_le_n with hkn | hkn_eq
  · obtain ⟨ucheck, vcheck, αcheck, βcheck, f_trail, hu_n, hv_n, hv_mem, _, _, hu_pre, hv_pre,
      _, hv_k_beta, hα_pre, hβ_pre, _, h314, hf_trail_norm, _⟩ := rjbd.lem4_2 hnm hkn
    let f (c : Fin n) : Fin (n + m) → ℝ := if c.1 = 0 then 0 else if hck : c.1 < k then
      rjbd.f_step c.1 (Nat.le_of_lt hck) (rjbd.v ⟨c.1, by omega⟩) else f_trail c
    refine ⟨ucheck, vcheck, αcheck, βcheck, f, paigeReflectProd_mem_orthogonalGroup hu_n n le_rfl,
      hv_n, hv_mem, hv_pre, hα_pre, hβ_pre, fun hk0 _ ↦ hv_k_beta hk0, fun _ ↦ by simp [f],
      fun c hc0 hck ↦ by simp [f, hc0.ne', hck], stackRows_eq_mul_of_col_eq fun c ↦ ?_,
      fun {ε_g} hg c ↦ ?_⟩
    · by_cases hc0 : c.1 = 0
      · have hn0 : 0 < n := Nat.zero_lt_of_lt c.2; have hc_eq : c = ⟨0, hn0⟩ := Fin.ext hc0
        subst hc_eq; simp only [f, ↓reduceIte, Nat.lt_irrefl 0, ↓reduceDIte, zero_add, add_zero]
        by_cases hk0 : 0 < k
        · exact paigeReflectProd_col_zero ucheck hn0 (by
            rw [show ucheck ⟨0, hn0⟩ = rjbd.u ⟨0, hk0⟩ from hu_pre ⟨0, hk0⟩,
              show αcheck ⟨0, hn0⟩ = rjbd.α ⟨0, hk0⟩ from hα_pre ⟨0, hk0⟩,
              show vcheck ⟨0, hn0⟩ = rjbd.v (⟨0, hk0⟩ : Fin k).castSucc from hv_pre ⟨0, hk0⟩]
            exact hu0_eq hk0)
        · obtain rfl : k = 0 := by omega
          simpa [show f_trail ⟨0, hn0⟩ = 0 by
            simpa using hf_trail_norm (ε_g := 0) (fun i ↦ i.elim0) ⟨0, hn0⟩] using h314 0 le_rfl hn0
      · have hc_pos : 0 < c.1 := by omega
        by_cases hck : c.1 < k
        · simp only [f, hc0, ↓reduceIte, hck, hc_pos, ↓reduceDIte]
          rw [paigeReflectProd_eq_paigePhat rjbd hu_pre (c.1 + 1) hck, show βcheck ⟨c.1 - 1,
              by omega⟩ = rjbd.β ⟨c.1 - 1, by omega⟩ from hβ_pre ⟨c.1 - 1, by omega⟩,
            show αcheck c = rjbd.α ⟨c.1, hck⟩ from hα_pre ⟨c.1, hck⟩,
            show vcheck c = rjbd.v ⟨c.1, by omega⟩ from hv_pre ⟨c.1, hck⟩]
          exact (rjbd.lem4_1 hc_pos hck).1
        · simpa only [f, hc0, ↓reduceIte, hck, hc_pos, ↓reduceDIte] using h314 c.1 (by omega) c.2
    · dsimp only [f]; split_ifs with hc0 hck
      · rw [show ‖WithLp.toLp 2 (0 : Fin (n + m) → ℝ)‖ = 0 by simp]
        rcases Nat.eq_zero_or_pos k with rfl | hk0; · simp
        have hε : 0 ≤ ε_g := (norm_nonneg _).trans (hg ⟨0, hk0⟩); positivity
      · exact hnorm_lt hg (by omega) hck
      · exact hf_trail_norm hg c
  · subst hkn_eq; let f (c : Fin k) : Fin (k + m) → ℝ :=
      if c.1 = 0 then 0 else rjbd.f_step c.1 (Nat.le_of_lt c.2) (rjbd.v c.castSucc)
    refine ⟨rjbd.u, fun j ↦ rjbd.v j.castSucc, rjbd.α, rjbd.β, f,
      paigeReflectProd_mem_orthogonalGroup rjbd.u_norm k le_rfl, rjbd.V_prefix_isOrthonormalCols,
      (Matrix.mem_orthogonalGroup_iff' _ ℝ).mpr
        (Matrix.isOrthonormalCols_iff.mp rjbd.V_prefix_isOrthonormalCols),
      fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ by omega, fun _ ↦ by simp [f],
      fun c hc0 _ ↦ by simp [f, hc0.ne']; rfl, stackRows_eq_mul_of_col_eq fun c ↦ ?_,
      fun {ε_g} hg c ↦ ?_⟩
    · by_cases hc0 : c.1 = 0
      · have hk0 : 0 < k := Nat.zero_lt_of_lt c.2; have hc_eq : c = ⟨0, hk0⟩ := Fin.ext hc0
        subst hc_eq; simp only [f, ↓reduceIte, Nat.lt_irrefl 0, ↓reduceDIte, zero_add, add_zero]
        exact paigeReflectProd_col_zero rjbd.u hk0 (hu0_eq hk0)
      · have hc_pos : 0 < c.1 := by omega
        simp only [f, hc0, ↓reduceIte, hc_pos, ↓reduceDIte]
        rw [paigeReflectProd_eq_paigePhat rjbd (fun _ ↦ rfl) (c.1 + 1) c.2]
        exact (rjbd.lem4_1 hc_pos c.2).1
    · have hε : 0 ≤ ε_g := (norm_nonneg _).trans (hg c); dsimp only [f]; split_ifs with hc0
      · rw [show ‖WithLp.toLp 2 (0 : Fin (k + m) → ℝ)‖ = 0 by simp]; positivity
      · exact hnorm_lt hg (by omega) c.2

/-! ### 3. Main Backward Error Theorem 4.2 -/

private theorem spectralNorm_colsMatrix_le {d n : ℕ} (f : Fin n → (Fin d → ℝ)) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ c : Fin n, ‖WithLp.toLp 2 (f c)‖ ≤ B) :
    Matrix.spectralNorm (colsMatrix f) ≤ Real.sqrt n * B := by
  refine (Matrix.spectralNorm_le_iff (mul_nonneg (Real.sqrt_nonneg n) hB)).mpr fun x ↦ ?_
  have hcs : ∑ c : Fin n, |x.ofLp c| ≤ Real.sqrt n * ‖x‖ := by
    refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg x))).mp ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ)) fun c ↦ |x.ofLp c|
  rw [show (colsMatrix f).toEuclideanLin x = ∑ c : Fin n, x.ofLp c • WithLp.toLp 2 (f c) by
    ext i; simpa [Finset.sum_apply] using congrFun (colsMatrix_mulVec f x.ofLp) i]
  calc ‖∑ c : Fin n, x.ofLp c • WithLp.toLp 2 (f c)‖
      ≤ ∑ c : Fin n, |x.ofLp c| * B := (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hf c) (abs_nonneg _))
    _ = (∑ c : Fin n, |x.ofLp c|) * B := (Finset.sum_mul _ _ B).symm
    _ ≤ (Real.sqrt n * ‖x‖) * B := mul_le_mul_of_nonneg_right hcs hB
    _ = Real.sqrt n * B * ‖x‖ := by ring

/-- **Theorem 4.2**: when
`n ≤ m`, column-orthonormal `\bar{U}_k` and `E_k` exist satisfying `\label{4.15}`–`\label{4.16}`,
`spectralNorm E_k ≤ 2 * √n * k * ε_g`, and explicit `O(√n k κ τ)` bounds under `κ(C) τ < 1`. -/
theorem thm4_1 (rjbd : ReorthJBD A L qr τ k) (hnm : n ≤ m) :
    ∃ (Ubar : Matrix (Fin m) (Fin k) ℝ) (E : Matrix (Fin m) (Fin n) ℝ), Ubar.IsOrthonormalCols ∧
      (qr.Q_A + E) * colsMatrix (fun j : Fin k ↦ rjbd.v j.castSucc) = Ubar * rjbd.B ∧
      (qr.Q_A + E)ᵀ * Ubar = colsMatrix (fun j : Fin k ↦ rjbd.v j.castSucc) * rjbd.Bᵀ +
        (if hk : 0 < k then rjbd.β ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ •
          Matrix.vecMulVec (rjbd.v (Fin.last k)) (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1)
        else 0) ∧ (∀ {ε_g : ℝ}, (∀ i : Fin k, ‖WithLp.toLp 2 (rjbd.g i)‖ ≤ ε_g) →
          Matrix.spectralNorm E ≤ 2 * Real.sqrt n * (k : ℝ) * ε_g) ∧
      ((Matrix.stackRows A L).pinvL2CondNumber * τ < 1 →
        Matrix.spectralNorm E ≤ 2 * Real.sqrt n * (k : ℝ) *
          ((Matrix.stackRows A L).pinvL2CondNumber * τ /
            (1 - (Matrix.stackRows A L).pinvL2CondNumber * τ)) ∧
        Matrix.spectralNorm E ≤ 2 * Real.sqrt n * (k : ℝ) *
          (3 * (Matrix.stackRows A L).pinvL2CondNumber * τ +
            2 * ((Matrix.stackRows A L).pinvL2CondNumber * τ) ^ 2 /
              (1 - (Matrix.stackRows A L).pinvL2CondNumber * τ))) := by
  obtain ⟨ucheck, vcheck, αcheck, βcheck, f, hP_orth, hv_orth, hv_mem, hv_pre, hα_pre, hβ_pre,
    hv_k_beta, _, _, hBn, hf_norm⟩ := rjbd.lem4_3 hnm
  let Ptilde_n := paigeReflectProd ucheck n le_rfl
  let Vcheck := colsMatrix vcheck; let Bcheck := upperBidiagOf αcheck βcheck; let F := colsMatrix f
  have hVtV : Vcheckᵀ * Vcheck = 1 := Matrix.isOrthonormalCols_iff.mp hv_orth
  have hVVt : Vcheck * Vcheckᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hv_mem
  obtain ⟨Ubar_n, M, hUbar_n, _, _, hfact_n, hEhat_le⟩ :=
    Matrix.exists_paige_backward_error_of_mem_orthogonalGroup hnm Ptilde_n hP_orth
      (qr.Q_A * Vcheck) Bcheck F hBn
  let Ehat := M * (Ptilde_n.submatrix (Fin.castAdd m) (Fin.castAdd m))ᵀ *
    F.submatrix (Fin.castAdd m) id + F.submatrix (Fin.natAdd n) id
  let E : Matrix (Fin m) (Fin n) ℝ := Ehat * Vcheckᵀ
  let Ubar := colsMatrix fun j : Fin k ↦ Ubar_n.col (Fin.castLE rjbd.k_le_n j)
  have hUbar_orth : Ubar.IsOrthonormalCols := by
    rw [colsMatrix_isOrthonormalCols_iff]; intro i j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply, Matrix.one_apply,
      (Fin.castLE_injective rjbd.k_le_n).eq_iff, dotProduct] using congrFun (congrFun
        (Matrix.isOrthonormalCols_iff.mp hUbar_n) (Fin.castLE rjbd.k_le_n i))
        (Fin.castLE rjbd.k_le_n j)
  have hfull1 : (qr.Q_A + E) * Vcheck = Ubar_n * Bcheck := by
    dsimp only [E]; rw [Matrix.add_mul, Matrix.mul_assoc, hVtV, Matrix.mul_one, hfact_n]
  have hfull2 : (qr.Q_A + E)ᵀ * Ubar_n = Vcheck * Bcheckᵀ := by
    rw [show qr.Q_A + E = Ubar_n * Bcheck * Vcheckᵀ by
      rw [← hfull1, Matrix.mul_assoc, hVVt, Matrix.mul_one], Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.isOrthonormalCols_iff.mp hUbar_n, Matrix.mul_one]
  have hUbar_n_cols : colsMatrix (fun t : Fin n ↦ Ubar_n.col t) = Ubar_n := by ext a b; rfl
  have hE_param : ∀ {ε_g : ℝ}, (∀ i : Fin k, ‖WithLp.toLp 2 (rjbd.g i)‖ ≤ ε_g) →
      Matrix.spectralNorm E ≤ 2 * Real.sqrt n * (k : ℝ) * ε_g := fun {ε_g} hg ↦ by
    rw [hv_orth.spectralNorm_mul_transpose_right Ehat]; by_cases hk0 : k = 0
    · subst hk0; simp [Ehat, show F = 0 by
        ext r c; exact congrFun (by simpa using hf_norm (ε_g := 0) (fun i ↦ i.elim0) c) r]
    · have hε : 0 ≤ ε_g := (norm_nonneg _).trans (hg ⟨0, Nat.pos_of_ne_zero hk0⟩)
      have hF_le := spectralNorm_colsMatrix_le f (by positivity) (hf_norm hg)
      calc Matrix.spectralNorm Ehat ≤ Real.sqrt 2 * Matrix.spectralNorm F := hEhat_le
        _ ≤ Real.sqrt 2 * (Real.sqrt n * (Real.sqrt 2 * (k : ℝ) * ε_g)) :=
            mul_le_mul_of_nonneg_left hF_le (Real.sqrt_nonneg 2)
        _ = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt n * (k : ℝ) * ε_g := by ring
        _ = 2 * Real.sqrt n * (k : ℝ) * ε_g := by rw [Real.mul_self_sqrt (by norm_num)]
  refine ⟨Ubar, E, hUbar_orth, ?_, ?_, hE_param, fun hκτ ↦
    ⟨hE_param (fun i ↦ (rjbd.norm_g_le_of_cond_mul_lt_one hκτ i).1),
     hE_param (fun i ↦ (rjbd.norm_g_le_of_cond_mul_lt_one hκτ i).2)⟩⟩
  · ext r j; let jn : Fin n := Fin.castLE rjbd.k_le_n j
    have hcol_n := congrFun (congrArg (fun X ↦ X.col jn) hfull1) r
    rw [show Vcheck = colsMatrix vcheck from rfl, mul_colsMatrix, colsMatrix_col, hv_pre j,
      ← hUbar_n_cols, colsMatrix_mul_upperBidiagOf_col _ αcheck βcheck jn] at hcol_n
    have hcol_k := congrFun (rjbd.B_def ▸ colsMatrix_mul_upperBidiagOf_col
      (fun t : Fin k ↦ Ubar_n.col (Fin.castLE rjbd.k_le_n t)) rjbd.α rjbd.β j) r
    rw [mul_colsMatrix, colsMatrix_apply]
    change ((qr.Q_A + E) *ᵥ rjbd.v j.castSucc) r = (Ubar * rjbd.B).col j r
    rw [hcol_n, hcol_k, hα_pre j]; by_cases hj0 : 0 < j.1
    · simp only [hj0, show 0 < jn.1 from hj0, ↓reduceDIte]
      rw [show (⟨jn.1 - 1, by omega⟩ : Fin n) = Fin.castLE rjbd.k_le_n ⟨j.1 - 1, by omega⟩ from
        Fin.ext rfl, hβ_pre ⟨j.1 - 1, by omega⟩]
    · simp [jn, hj0]
  · ext r j; have hk_pos : 0 < k := Nat.zero_lt_of_lt j.2; let jn := Fin.castLE rjbd.k_le_n j
    have hcol_n := congrFun (congrArg (fun X ↦ X.col jn) hfull2) r
    rw [← hUbar_n_cols, mul_colsMatrix, colsMatrix_col, show Vcheck = colsMatrix vcheck from rfl,
      colsMatrix_mul_upperBidiagOf_transpose_col vcheck αcheck βcheck jn] at hcol_n
    have hcol_k := congrFun (rjbd.B_def ▸ colsMatrix_mul_upperBidiagOf_transpose_col
      (fun t : Fin k ↦ rjbd.v t.castSucc) rjbd.α rjbd.β j) r
    rw [mul_colsMatrix, colsMatrix_apply, Matrix.add_apply]
    change ((qr.Q_A + E)ᵀ *ᵥ Ubar_n.col jn) r =
      (colsMatrix (fun t : Fin k ↦ rjbd.v t.castSucc) * rjbd.Bᵀ).col j r + _
    rw [hcol_n, hcol_k, hα_pre j, hv_pre j]; simp only [hk_pos, ↓reduceDIte]
    by_cases hj1 : j.1 + 1 < k
    · have hjn1 : jn.1 + 1 < n := Nat.lt_of_lt_of_le hj1 rjbd.k_le_n
      simp only [hj1, hjn1, ↓reduceDIte, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.single_eq_of_ne (show j ≠ ⟨k - 1, Nat.sub_one_lt_of_lt hk_pos⟩ from fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega), mul_zero, smul_zero, add_zero]
      rw [hβ_pre j, show (⟨jn.1 + 1, hjn1⟩ : Fin n) = Fin.castLE rjbd.k_le_n ⟨j.1 + 1, hj1⟩ from
        Fin.ext rfl, hv_pre ⟨j.1 + 1, hj1⟩]
    · have hj_eq : j = ⟨k - 1, Nat.sub_one_lt_of_lt hk_pos⟩ := Fin.ext (by dsimp; omega)
      subst hj_eq; simp only [hj1, ↓reduceDIte, add_zero, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.single_eq_same, mul_one]
      rcases lt_or_eq_of_le rjbd.k_le_n with hkn | hkn_eq
      · have hjn1 : jn.1 + 1 < n := by dsimp [jn]; omega
        simp only [hjn1, ↓reduceDIte]
        rw [show (⟨jn.1 + 1, hjn1⟩ : Fin n) = ⟨k, hkn⟩ from Fin.ext (by dsimp [jn]; omega)]
        simpa [jn, Pi.smul_apply, smul_eq_mul] using congrFun (hv_k_beta hk_pos hkn) r
      · subst hkn_eq; simp only [show ¬ jn.1 + 1 < k by dsimp [jn]; omega, ↓reduceDIte, add_zero]
        have hVt0 : Vcheckᵀ *ᵥ rjbd.v (Fin.last k) = 0 := funext fun t ↦ by
          rw [transpose_colsMatrix_mulVec, show vcheck t = rjbd.v t.castSucc from hv_pre t]
          exact rjbd.v_last_dot t
        simp [show rjbd.v (Fin.last k) = 0 by
          rw [← Matrix.one_mulVec (rjbd.v (Fin.last k)), ← hVVt, ← Matrix.mulVec_mulVec, hVt0,
            Matrix.mulVec_zero]]

end ReorthJBD
end Papers.arxiv_2303_06943
