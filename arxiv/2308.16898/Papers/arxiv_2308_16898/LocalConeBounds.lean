module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davoud Ataee Tarzanagh, Yingcong Li,
   Christos Thrampoulidis, Samet Oymak, "Transformers as Support Vector Machines",
   arXiv:2308.16898 (v3), https://arxiv.org/abs/2308.16898. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16898.Defs
public import Papers.arxiv_2308_16898.GradientSmoothness

/-!
# Local Cone Constants and Local Gradient Condition

Formalization under standard Lean axioms of the local cone geometric constants, softmax tail
domination bounds, and local gradient condition (Lemma 13) for single-layer attention from Davoud
Ataee Tarzanagh, Yingcong Li, Christos Thrampoulidis, and Samet Oymak, *"Transformers as Support
Vector Machines"* (`arXiv:2308.16898v3`).

## Main declarations

- **Local cone constants and structural bounds**: `tokenDiffQueryBound`, `tokenLogitBound`,
  `localMarginGap`, `localConeMu`, `half_le_tokenLogitBound`, `tokenDiffQueryBound_pos`,
  `localConeMu_mem_Ioo`, `exists_mem_neighborTokens`, `lipConstW_pos_of_isLocallyOptimalIndices`.
- **Local cone geometry and tail domination**: `scaled_mem_localCorrSphere`,
  `localCorrSphere_margin_bounds`, `attnProbs_le_exp_neg_gap`,
  `attnProbs_ge_inv_card_mul_exp_neg_gap`, `attnProbs_eq_exp_mul`, `exists_deriv_bounds`,
  `exists_score_gap_bounds`, `localCone_tail_domination`, `localCone_err_domination`,
  `neg_inner_grad_sub_main_le`.
- **Local gradient condition**: `lem_local_cond_of_le`, `lem_local_cond`.

## Source correspondence

- `supp/proof_convergence.tex`: Lemma 13 (`\label{local cond}`,
  `\eqref{mu choice}`–`\eqref{local3:g:bound}`: `tokenDiffQueryBound`, `tokenLogitBound`,
  `localMarginGap`, `localConeMu`, `lem_local_cond_of_le`, `lem_local_cond`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_16898

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Local Cone Constants and Basic Structural Lemmas -/

section LocalConstants

variable {n T d : ℕ}

/-- Maximum pairwise token-difference and query norm product
$\bar{A} = \max_{i, t, \tau} \|x_{it} - x_{i\tau}\|_2 \|z_i\|_2$. -/
noncomputable def tokenDiffQueryBound (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) : ℝ :=
  if h : (Finset.univ : Finset (Fin n × Fin T × Fin T)).Nonempty then
    Finset.univ.sup' h fun p ↦
      ‖WithLp.toLp 2 (X p.1 p.2.1 - X p.1 p.2.2)‖ * ‖WithLp.toLp 2 (z p.1)‖
  else 0

lemma tokenDiffQueryBound_def (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) :
    tokenDiffQueryBound X z =
      if h : (Finset.univ : Finset (Fin n × Fin T × Fin T)).Nonempty then
        Finset.univ.sup' h fun p ↦
          ‖WithLp.toLp 2 (X p.1 p.2.1 - X p.1 p.2.2)‖ * ‖WithLp.toLp 2 (z p.1)‖
      else 0 := rfl

/-- `tokenDiffQueryBound` is always nonnegative. -/
theorem tokenDiffQueryBound_nonneg (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) : 0 ≤ tokenDiffQueryBound X z := by
  rw [tokenDiffQueryBound_def]
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans
      (Finset.le_sup' (f := fun p : Fin n × Fin T × Fin T ↦
        ‖WithLp.toLp 2 (X p.1 p.2.1 - X p.1 p.2.2)‖ * ‖WithLp.toLp 2 (z p.1)‖) hp)
  · exact le_rfl

/-- Every pairwise token-difference and query norm product is bounded by `tokenDiffQueryBound`. -/
theorem le_tokenDiffQueryBound (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (i : Fin n) (t τ : Fin T) :
    ‖WithLp.toLp 2 (X i t - X i τ)‖ * ‖WithLp.toLp 2 (z i)‖ ≤ tokenDiffQueryBound X z := by
  rw [tokenDiffQueryBound_def]
  split_ifs with h
  · exact Finset.le_sup' (f := fun p : Fin n × Fin T × Fin T ↦
      ‖WithLp.toLp 2 (X p.1 p.2.1 - X p.1 p.2.2)‖ * ‖WithLp.toLp 2 (z p.1)‖)
      (Finset.mem_univ (i, t, τ))
  · exact absurd ⟨(i, t, τ), Finset.mem_univ _⟩ h

/-- Maximum token-query logit scale $A = \max_{i, t} \|x_{it}\|_2 \|z_i\|_2 \|W_{\mathrm{mm}}\|_F$.
-/
noncomputable def tokenLogitBound (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) (W_mm : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n × Fin T)).Nonempty then
    Finset.univ.sup' h fun p ↦ ‖WithLp.toLp 2 (X p.1 p.2)‖ * ‖WithLp.toLp 2 (z p.1)‖ * ‖W_mm‖
  else 0

lemma tokenLogitBound_def (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (W_mm : Matrix (Fin d) (Fin d) ℝ) :
    tokenLogitBound X z W_mm =
      if h : (Finset.univ : Finset (Fin n × Fin T)).Nonempty then
        Finset.univ.sup' h fun p ↦ ‖WithLp.toLp 2 (X p.1 p.2)‖ * ‖WithLp.toLp 2 (z p.1)‖ * ‖W_mm‖
      else 0 := rfl

/-- `tokenLogitBound` is always nonnegative. -/
theorem tokenLogitBound_nonneg (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (W_mm : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ tokenLogitBound X z W_mm := by
  rw [tokenLogitBound_def]
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact (by positivity :
        0 ≤ ‖WithLp.toLp 2 (X p.1 p.2)‖ * ‖WithLp.toLp 2 (z p.1)‖ * ‖W_mm‖).trans
      (Finset.le_sup' (f := fun p : Fin n × Fin T ↦
        ‖WithLp.toLp 2 (X p.1 p.2)‖ * ‖WithLp.toLp 2 (z p.1)‖ * ‖W_mm‖) hp)
  · exact le_rfl

/-- Every token-query logit scale is bounded by `tokenLogitBound`. -/
theorem le_tokenLogitBound (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (W_mm : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) (t : Fin T) :
    ‖WithLp.toLp 2 (X i t)‖ * ‖WithLp.toLp 2 (z i)‖ * ‖W_mm‖ ≤ tokenLogitBound X z W_mm := by
  rw [tokenLogitBound_def]
  split_ifs with h
  · exact Finset.le_sup' (f := fun p : Fin n × Fin T ↦
      ‖WithLp.toLp 2 (X p.1 p.2)‖ * ‖WithLp.toLp 2 (z p.1)‖ * ‖W_mm‖) (Finset.mem_univ (i, t))
  · exact absurd ⟨(i, t), Finset.mem_univ _⟩ h

/-- Half of the minimum excess margin above `1` over non-neighbor tokens, defaulting to `1 / 2`
when every non-selected token is a support neighbor. -/
noncomputable def localMarginGap (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (α : Fin n → Fin T) (W_mm : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  let nonNeighbors : Finset (Fin n × Fin T) :=
    Finset.univ.filter fun p ↦ p.2 ≠ α p.1 ∧ p.2 ∉ neighborTokens X z α W_mm p.1
  if h : nonNeighbors.Nonempty then
    (1 / 2 : ℝ) * nonNeighbors.inf' h fun p ↦
      (X p.1 (α p.1) - X p.1 p.2) ⬝ᵥ (W_mm *ᵥ z p.1) - 1
  else 1 / 2

lemma localMarginGap_def (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (α : Fin n → Fin T) (W_mm : Matrix (Fin d) (Fin d) ℝ) :
    localMarginGap X z α W_mm =
      let nonNeighbors : Finset (Fin n × Fin T) :=
        Finset.univ.filter fun p ↦ p.2 ≠ α p.1 ∧ p.2 ∉ neighborTokens X z α W_mm p.1
      if h : nonNeighbors.Nonempty then
        (1 / 2 : ℝ) * nonNeighbors.inf' h fun p ↦
          (X p.1 (α p.1) - X p.1 p.2) ⬝ᵥ (W_mm *ᵥ z p.1) - 1
      else 1 / 2 := rfl

/-- Under `SeparatesTokens`, `localMarginGap` is strictly positive. -/
theorem localMarginGap_pos {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hsep : SeparatesTokens X z α W_mm) : 0 < localMarginGap X z α W_mm := by
  classical
  rw [localMarginGap_def]; dsimp only
  split_ifs with h
  · refine mul_pos (by norm_num) ((Finset.lt_inf'_iff h).mpr fun p hp ↦ ?_)
    obtain ⟨_, hne, hnot⟩ := Finset.mem_filter.mp hp
    have hne1 : (X p.1 (α p.1) - X p.1 p.2) ⬝ᵥ (W_mm *ᵥ z p.1) ≠ 1 := fun heq ↦
      hnot ((mem_neighborTokens_iff X z α W_mm p.1 p.2).mpr ⟨hne, heq⟩)
    linarith [lt_of_le_of_ne (hsep p.1 p.2 hne) hne1.symm]
  · norm_num

/-- Canonical angular correlation tolerance $\mu_0 \in (0, 1)$ for the local correlation cone
around `W_mm`. -/
noncomputable def localConeMu (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (α : Fin n → Fin T) (W_mm : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  min (1 / 2 : ℝ)
    ((min (1 / 2 : ℝ) (localMarginGap X z α W_mm / 2)) ^ 2 / (8 * tokenLogitBound X z W_mm ^ 2))

lemma localConeMu_def (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (α : Fin n → Fin T) (W_mm : Matrix (Fin d) (Fin d) ℝ) :
    localConeMu X z α W_mm = min (1 / 2 : ℝ)
      ((min (1 / 2 : ℝ) (localMarginGap X z α W_mm / 2)) ^ 2 /
        (8 * tokenLogitBound X z W_mm ^ 2)) := rfl

private lemma frob_inner_smul_left (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]

private lemma frob_inner_smul_right (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frob_inner_smul_left, real_inner_comm]

private lemma norm_vecMulVec (u w : Fin d → ℝ) :
    ‖Matrix.vecMulVec u w‖ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 w‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul_sum]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.vecMulVec_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma abs_dotProduct_mulVec_le (u z : Fin d → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    |u ⬝ᵥ (W *ᵥ z)| ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 z‖ * ‖W‖ := by
  rw [dotProduct_mulVec_eq_frobenius_inner, ← norm_vecMulVec u z]
  exact abs_real_inner_le_norm (Matrix.vecMulVec u z) W

private lemma exists_ne_token (hT : 1 < T) (t₀ : Fin T) : ∃ t : Fin T, t ≠ t₀ := by
  by_cases h0 : (⟨0, Nat.zero_lt_of_lt hT⟩ : Fin T) = t₀
  · exact ⟨⟨1, hT⟩, fun h1 ↦ by
      have : (0 : ℕ) = 1 := congrArg Fin.val (h0.trans h1.symm); omega⟩
  · exact ⟨⟨0, Nat.zero_lt_of_lt hT⟩, h0⟩

/-- Any separating matrix has token-query logit scale `tokenLogitBound X z W_mm ≥ 1 / 2`. -/
theorem half_le_tokenLogitBound (hn : 0 < n) (hT : 1 < T)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hsep : SeparatesTokens X z α W_mm) : 1 / 2 ≤ tokenLogitBound X z W_mm := by
  let i : Fin n := ⟨0, hn⟩
  obtain ⟨t, ht⟩ := exists_ne_token hT (α i)
  have h1 := hsep i t ht; rw [sub_dotProduct] at h1
  linarith [le_abs_self (X i (α i) ⬝ᵥ (W_mm *ᵥ z i)), neg_le_abs (X i t ⬝ᵥ (W_mm *ᵥ z i)),
    (abs_dotProduct_mulVec_le (X i (α i)) (z i) W_mm).trans (le_tokenLogitBound X z W_mm i (α i)),
    (abs_dotProduct_mulVec_le (X i t) (z i) W_mm).trans (le_tokenLogitBound X z W_mm i t)]

/-- `tokenDiffQueryBound X z` is strictly positive under `SeparatesTokens`. -/
theorem tokenDiffQueryBound_pos (hn : 0 < n) (hT : 1 < T)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hsep : SeparatesTokens X z α W_mm) : 0 < tokenDiffQueryBound X z := by
  let i : Fin n := ⟨0, hn⟩
  obtain ⟨t, ht⟩ := exists_ne_token hT (α i)
  have h1 : (1 : ℝ) ≤ tokenDiffQueryBound X z * ‖W_mm‖ :=
    (hsep i t ht).trans ((le_abs_self _).trans ((abs_dotProduct_mulVec_le _ _ _).trans
      (mul_le_mul_of_nonneg_right (le_tokenDiffQueryBound X z i (α i) t) (norm_nonneg _))))
  nlinarith [hsep.norm_pos hn hT, tokenDiffQueryBound_nonneg X z]

/-- Under `0 < n`, `1 < T`, and `SeparatesTokens`, `localConeMu` lies strictly in `(0, 1)`. -/
theorem localConeMu_mem_Ioo (hn : 0 < n) (hT : 1 < T)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hsep : SeparatesTokens X z α W_mm) : localConeMu X z α W_mm ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [localConeMu_def]
  have hδ := localMarginGap_pos hsep
  have hA : 0 < tokenLogitBound X z W_mm :=
    lt_of_lt_of_le (by norm_num) (half_le_tokenLogitBound hn hT hsep)
  have hmin : 0 < min (1 / 2 : ℝ) (localMarginGap X z α W_mm / 2) :=
    lt_min (by norm_num) (by linarith)
  exact ⟨lt_min (by norm_num) (by positivity), lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩

/-- Every Frobenius-norm attention SVM solution with `0 < n` and `1 < T` has at least one active
support-neighbor token globally across all sequences. -/
theorem exists_mem_neighborTokens (hn : 0 < n) (hT : 1 < T)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hsvm : IsAttSVM X z α W_mm) :
    ∃ i : Fin n, (neighborTokens X z α W_mm i).Nonempty := by
  classical
  let P : Finset (Fin n × Fin T) := Finset.univ.filter fun p ↦ p.2 ≠ α p.1
  obtain ⟨t₀, ht₀⟩ := exists_ne_token hT (α ⟨0, hn⟩)
  have hP : P.Nonempty := ⟨(⟨0, hn⟩, t₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩⟩
  let f : Fin n × Fin T → ℝ := fun p ↦ (X p.1 (α p.1) - X p.1 p.2) ⬝ᵥ (W_mm *ᵥ z p.1)
  obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_mem_eq_inf' hP f
  set m : ℝ := P.inf' hP f
  have hm_ge : 1 ≤ m := (Finset.le_inf'_iff hP f).mpr fun p hp ↦
    hsvm.1 p.1 p.2 (Finset.mem_filter.mp hp).2
  have hm_eq : m = 1 := by
    by_contra hne
    have hm_gt : 1 < m := lt_of_le_of_ne hm_ge (Ne.symm hne)
    have hsep' : SeparatesTokens X z α (m⁻¹ • W_mm) := fun i t ht ↦ by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact (one_le_inv_mul₀ (by linarith)).mpr
        (Finset.inf'_le f (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, t), ht⟩))
    have hnorm := hsvm.2 (m⁻¹ • W_mm) hsep'
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))] at hnorm
    nlinarith [hsvm.1.norm_pos hn hT, inv_lt_one_of_one_lt₀ hm_gt]
  exact ⟨p₀.1, p₀.2, (mem_neighborTokens_iff X z α W_mm p₀.1 p₀.2).mpr
    ⟨(Finset.mem_filter.mp hp₀).2, hmin.symm.trans hm_eq⟩⟩

/-- Under `LossAssumption` and `IsLocallyOptimalIndices`, the gradient Lipschitz constant
`lipConstW` is strictly positive whenever `M₁` bounds `|deriv ℓ|` on
`[-tokenScoreBound, tokenScoreBound]`. -/
theorem lipConstW_pos_of_isLocallyOptimalIndices (hn : 0 < n) (hT : 1 < T)
    {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hloc : IsLocallyOptimalIndices v Y X z α W_mm)
    {M₁ M₀ : ℝ} (hM₀_nonneg : 0 ≤ M₀)
    (hM₁ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X), |deriv ℓ u| ≤ M₁) :
    0 < lipConstW v X z M₁ M₀ := by
  obtain ⟨i₀, t₀, ht₀⟩ := exists_mem_neighborTokens hn hT hloc.1
  have h1 := ((mem_neighborTokens_iff X z α W_mm i₀ t₀).mp ht₀).2
  have hz_ne : z i₀ ≠ 0 := fun hz ↦ by simp [hz] at h1
  have hX_ne : X i₀ ≠ 0 := fun hX ↦ by
    have ha : X i₀ (α i₀) = 0 := by rw [hX]; rfl
    have hb : X i₀ t₀ = 0 := by rw [hX]; rfl
    simp [ha, hb] at h1
  have hv_ne : v ≠ 0 := fun hv ↦ by
    have hscore := hloc.2 i₀ t₀ ht₀; simp [hv, tokenScore_apply] at hscore
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le (abs_pos.mpr (ne_of_lt (hℓ.2.2.1 0)))
    (hM₁ 0 ⟨neg_nonpos.mpr (tokenScoreBound_nonneg v Y X), tokenScoreBound_nonneg v Y X⟩)
  have hv_pos : 0 < ‖WithLp.toLp 2 v‖ :=
    norm_pos_iff.mpr fun h ↦ hv_ne (funext fun j ↦ congrFun (congrArg WithLp.ofLp h) j)
  have hz_pos : 0 < ‖WithLp.toLp 2 (z i₀)‖ :=
    norm_pos_iff.mpr fun h ↦ hz_ne (funext fun j ↦ congrFun (congrArg WithLp.ofLp h) j)
  have hX_pos : 0 < Matrix.l2OpNorm (X i₀) :=
    lt_of_le_of_ne (Matrix.l2OpNorm_nonneg (X i₀)) (Ne.symm fun h ↦ hX_ne
      ((Matrix.l2OpNorm_eq_zero_iff (X i₀)).mp h))
  rw [lipConstW_def]
  exact mul_pos (by positivity) (lt_of_lt_of_le (by positivity) (Finset.single_le_sum
    (f := fun i : Fin n ↦ (‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (z i)‖ ^ 2 *
        Matrix.l2OpNorm (X i) ^ 3) *
      (M₀ * ‖WithLp.toLp 2 v‖ * Matrix.l2OpNorm (X i) + 3 * M₁))
    (fun i _ ↦ by have := Matrix.l2OpNorm_nonneg (X i); positivity) (Finset.mem_univ i₀)))

end LocalConstants

/-! ### 2. Softmax Tail Bounds and Local Gradient Condition (Lemma 13) -/

section LocalGradientCondition

variable {n T d : ℕ}

private lemma exists_exp_mul_le {a b B : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, B * Real.exp (-R * a) ≤ b := by
  by_cases hB : 0 < B
  · refine ⟨Real.log (B / b) / a, fun R hR ↦ ?_⟩
    have hRa : Real.log (B / b) ≤ R * a := (div_le_iff₀ ha).mp hR
    have hexp : Real.exp (-R * a) ≤ b / B := by
      calc Real.exp (-R * a)
          ≤ Real.exp (-Real.log (B / b)) := Real.exp_le_exp.mpr (by linarith)
        _ = b / B := by rw [Real.exp_neg, Real.exp_log (div_pos hB hb), inv_div]
    exact (mul_le_mul_of_nonneg_left hexp hB.le).trans_eq (mul_div_cancel₀ b hB.ne')
  · exact ⟨0, fun _ _ ↦
      (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hB) (Real.exp_pos _).le).trans hb.le⟩

/-- Rescaling a matrix `W ∈ localCorrCone W_mm μ R` to norm `‖W_mm‖` lands on
`localCorrSphere W_mm μ` with radial factor `‖W‖ / ‖W_mm‖ ≥ R / ‖W_mm‖`. -/
theorem scaled_mem_localCorrSphere {W_mm W : Matrix (Fin d) (Fin d) ℝ} {μ R : ℝ}
    (hW_mm : 0 < ‖W_mm‖) (hR : 0 < R) (hW : W ∈ localCorrCone W_mm μ R) :
    let W_bar := ‖W_mm‖ • (‖W‖⁻¹ • W)
    let R_bar := ‖W‖ * (1 / ‖W_mm‖)
    0 < ‖W‖ ∧ R * (1 / ‖W_mm‖) ≤ R_bar ∧ ‖W_bar‖ = ‖W_mm‖ ∧
      W_bar ∈ localCorrSphere W_mm μ ∧ W = R_bar • W_bar := by
  have hW_ge : R ≤ ‖W‖ := ((mem_localCorrCone_iff W_mm W μ R).mp hW).2
  have hW_pos : 0 < ‖W‖ := hR.trans_le hW_ge
  have hnorm : ‖‖W_mm‖ • (‖W‖⁻¹ • W)‖ = ‖W_mm‖ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hW_mm.le,
      Real.norm_of_nonneg (inv_nonneg.mpr hW_pos.le), inv_mul_cancel₀ hW_pos.ne', mul_one]
  have hunit : ‖‖W_mm‖ • (‖W‖⁻¹ • W)‖⁻¹ • (‖W_mm‖ • (‖W‖⁻¹ • W)) = ‖W‖⁻¹ • W := by
    rw [hnorm, smul_smul, smul_smul,
      show ‖W_mm‖⁻¹ * ‖W_mm‖ * ‖W‖⁻¹ = ‖W‖⁻¹ by field_simp [hW_mm.ne']]
  have hmem : ‖W_mm‖ • (‖W‖⁻¹ • W) ∈ localCorrSphere W_mm μ := by
    rw [mem_localCorrSphere_iff, hunit]
    exact ⟨norm_pos_iff.mp (hnorm.symm ▸ hW_mm),
      ((mem_localCorrSphere_iff W_mm W μ).mp ((mem_localCorrCone_iff W_mm W μ R).mp hW).1).2⟩
  have hW_eq : W = (‖W‖ * (1 / ‖W_mm‖)) • (‖W_mm‖ • (‖W‖⁻¹ • W)) := by
    rw [smul_smul, smul_smul,
      show ‖W‖ * (1 / ‖W_mm‖) * ‖W_mm‖ * ‖W‖⁻¹ = 1 by field_simp [hW_pos.ne', hW_mm.ne'],
      one_smul]
  exact ⟨hW_pos, mul_le_mul_of_nonneg_right hW_ge (by positivity), hnorm, hmem, hW_eq⟩

/-- Margin perturbation bounds on `localCorrSphere W_mm μ` separating active support neighbors
from non-neighbor tokens by `localMarginGap`. -/
theorem localCorrSphere_margin_bounds (hn : 0 < n) (hT : 1 < T)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W_mm U : Matrix (Fin d) (Fin d) ℝ}
    (hsep : SeparatesTokens X z α W_mm)
    {μ : ℝ} (hμ : μ ∈ Set.Ioc (0 : ℝ) (localConeMu X z α W_mm))
    (hU : U ∈ localCorrSphere W_mm μ) (hnorm : ‖U‖ = ‖W_mm‖) :
    let δ := localMarginGap X z α W_mm
    (∀ i t, t ∈ neighborTokens X z α W_mm i →
      1 / 2 ≤ (X i (α i) - X i t) ⬝ᵥ (U *ᵥ z i) ∧
      (X i (α i) - X i t) ⬝ᵥ (U *ᵥ z i) ≤ 3 / 2 ∧
      (X i (α i) - X i t) ⬝ᵥ (U *ᵥ z i) ≤ 1 + δ / 2) ∧
    (∀ i τ, τ ≠ α i → τ ∉ neighborTokens X z α W_mm i →
      1 + (3 / 2) * δ ≤ (X i (α i) - X i τ) ⬝ᵥ (U *ᵥ z i)) ∧
    (∀ i t, t ≠ α i → 1 / 2 ≤ (X i (α i) - X i t) ⬝ᵥ (U *ᵥ z i)) := by
  classical
  dsimp only
  set δ := localMarginGap X z α W_mm; set A := tokenLogitBound X z W_mm
  have hδ : 0 < δ := localMarginGap_pos hsep
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) (half_le_tokenLogitBound hn hT hsep)
  have hW_pos : 0 < ‖W_mm‖ := hsep.norm_pos hn hT
  have hsq : ‖U - W_mm‖ ^ 2 ≤ 2 * μ * ‖W_mm‖ ^ 2 := by
    have hcorr := ((mem_localCorrSphere_iff W_mm U μ).mp hU).2
    rw [hnorm, frob_inner_smul_left, frob_inner_smul_right] at hcorr
    have hm := mul_le_mul_of_nonneg_left hcorr (sq_nonneg ‖W_mm‖)
    have hc : ‖W_mm‖ ^ 2 * (‖W_mm‖⁻¹ * (‖W_mm‖⁻¹ * ⟪U, W_mm⟫_ℝ)) = ⟪U, W_mm⟫_ℝ := by
      field_simp [hW_pos.ne']
    rw [norm_sub_sq_real, hnorm]; linarith
  have hμ_le : μ ≤ (min (1 / 2 : ℝ) (δ / 2)) ^ 2 / (8 * A ^ 2) :=
    hμ.2.trans (by rw [localConeMu_def]; exact min_le_right _ _)
  have hmin_pos : 0 < min (1 / 2 : ℝ) (δ / 2) := lt_min (by norm_num) (by linarith)
  have h2A_norm : 2 * A * (‖U - W_mm‖ / ‖W_mm‖) ≤ min (1 / 2 : ℝ) (δ / 2) := by
    refine le_of_sq_le_sq ?_ hmin_pos.le
    calc (2 * A * (‖U - W_mm‖ / ‖W_mm‖)) ^ 2
        = 4 * A ^ 2 * ‖U - W_mm‖ ^ 2 / ‖W_mm‖ ^ 2 := by ring
      _ ≤ 4 * A ^ 2 * (2 * μ * ‖W_mm‖ ^ 2) / ‖W_mm‖ ^ 2 := by gcongr
      _ = 8 * A ^ 2 * μ := by field_simp [hW_pos.ne']; ring
      _ ≤ 8 * A ^ 2 * ((min (1 / 2 : ℝ) (δ / 2)) ^ 2 / (8 * A ^ 2)) :=
          mul_le_mul_of_nonneg_left hμ_le (by positivity)
      _ = (min (1 / 2 : ℝ) (δ / 2)) ^ 2 := mul_div_cancel₀ _ (by positivity)
  have hpert (i : Fin n) (t : Fin T) :
      |(X i (α i) - X i t) ⬝ᵥ ((U - W_mm) *ᵥ z i)| ≤ min (1 / 2 : ℝ) (δ / 2) := by
    rw [sub_dotProduct]
    have h3 : ‖WithLp.toLp 2 (X i (α i))‖ * ‖WithLp.toLp 2 (z i)‖ ≤ A / ‖W_mm‖ :=
      (le_div_iff₀ hW_pos).mpr (le_tokenLogitBound X z W_mm i (α i))
    have h4 : ‖WithLp.toLp 2 (X i t)‖ * ‖WithLp.toLp 2 (z i)‖ ≤ A / ‖W_mm‖ :=
      (le_div_iff₀ hW_pos).mpr (le_tokenLogitBound X z W_mm i t)
    calc |X i (α i) ⬝ᵥ ((U - W_mm) *ᵥ z i) - X i t ⬝ᵥ ((U - W_mm) *ᵥ z i)|
        ≤ |X i (α i) ⬝ᵥ ((U - W_mm) *ᵥ z i)| + |X i t ⬝ᵥ ((U - W_mm) *ᵥ z i)| := abs_sub _ _
      _ ≤ (A / ‖W_mm‖) * ‖U - W_mm‖ + (A / ‖W_mm‖) * ‖U - W_mm‖ := add_le_add
          ((abs_dotProduct_mulVec_le _ _ _).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)))
          ((abs_dotProduct_mulVec_le _ _ _).trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)))
      _ = 2 * A * (‖U - W_mm‖ / ‖W_mm‖) := by ring
      _ ≤ min (1 / 2 : ℝ) (δ / 2) := h2A_norm
  have hsplit (i : Fin n) (t : Fin T) : (X i (α i) - X i t) ⬝ᵥ (U *ᵥ z i) =
      (X i (α i) - X i t) ⬝ᵥ (W_mm *ᵥ z i) + (X i (α i) - X i t) ⬝ᵥ ((U - W_mm) *ᵥ z i) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]; ring
  have hnei : ∀ i t, t ∈ neighborTokens X z α W_mm i →
      1 / 2 ≤ (X i (α i) - X i t) ⬝ᵥ (U *ᵥ z i) ∧
      (X i (α i) - X i t) ⬝ᵥ (U *ᵥ z i) ≤ 3 / 2 ∧
      (X i (α i) - X i t) ⬝ᵥ (U *ᵥ z i) ≤ 1 + δ / 2 := fun i t ht ↦ by
    have h1 := ((mem_neighborTokens_iff X z α W_mm i t).mp ht).2
    have hp := abs_le.mp (hpert i t)
    rw [hsplit i t, h1]
    exact ⟨by linarith [min_le_left (1 / 2 : ℝ) (δ / 2)],
      by linarith [min_le_left (1 / 2 : ℝ) (δ / 2)],
      by linarith [min_le_right (1 / 2 : ℝ) (δ / 2)]⟩
  have hnon : ∀ i τ, τ ≠ α i → τ ∉ neighborTokens X z α W_mm i →
      1 + (3 / 2) * δ ≤ (X i (α i) - X i τ) ⬝ᵥ (U *ᵥ z i) := fun i τ hne hnot ↦ by
    let nn : Finset (Fin n × Fin T) :=
      Finset.univ.filter fun p ↦ p.2 ≠ α p.1 ∧ p.2 ∉ neighborTokens X z α W_mm p.1
    have hmem : (i, τ) ∈ nn := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hnot⟩
    have hδ_le : 2 * δ ≤ (X i (α i) - X i τ) ⬝ᵥ (W_mm *ᵥ z i) - 1 := by
      have hdef : δ = (1 / 2 : ℝ) * nn.inf' ⟨(i, τ), hmem⟩
          (fun p ↦ (X p.1 (α p.1) - X p.1 p.2) ⬝ᵥ (W_mm *ᵥ z p.1) - 1) := by
        change localMarginGap X z α W_mm = _
        rw [localMarginGap_def]; dsimp only
        split_ifs with h
        · rfl
        · exact absurd ⟨(i, τ), hmem⟩ h
      have hinf := Finset.inf'_le (f := fun p : Fin n × Fin T ↦
        (X p.1 (α p.1) - X p.1 p.2) ⬝ᵥ (W_mm *ᵥ z p.1) - 1) hmem
      linarith
    have hp := (abs_le.mp (hpert i τ)).1
    rw [hsplit i τ]; linarith [min_le_right (1 / 2 : ℝ) (δ / 2)]
  exact ⟨hnei, hnon, fun i t ht ↦ by
    by_cases hmem : t ∈ neighborTokens X z α W_mm i
    · exact (hnei i t hmem).1
    · linarith [hnon i t ht hmem]⟩

/-- Upper bound on an attention weight by the exponential of the negative logit gap. -/
theorem attnProbs_le_exp_neg_gap (X : Matrix (Fin T) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (t₀ t : Fin T) :
    attnProbs X W z t ≤ Real.exp (-(X t₀ ⬝ᵥ (W *ᵥ z) - X t ⬝ᵥ (W *ᵥ z))) := by
  rw [attnProbs_apply]
  have hden : Real.exp (X t₀ ⬝ᵥ (W *ᵥ z)) ≤ ∑ j : Fin T, Real.exp (X j ⬝ᵥ (W *ᵥ z)) :=
    Finset.single_le_sum (f := fun j : Fin T ↦ Real.exp (X j ⬝ᵥ (W *ᵥ z)))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ t₀)
  calc Real.exp (X t ⬝ᵥ (W *ᵥ z)) / ∑ j : Fin T, Real.exp (X j ⬝ᵥ (W *ᵥ z))
      ≤ Real.exp (X t ⬝ᵥ (W *ᵥ z)) / Real.exp (X t₀ ⬝ᵥ (W *ᵥ z)) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hden
    _ = Real.exp (-(X t₀ ⬝ᵥ (W *ᵥ z) - X t ⬝ᵥ (W *ᵥ z))) := by rw [← Real.exp_sub]; ring_nf

/-- Lower bound on an attention weight when `t₀` maximizes the sequence logits. -/
theorem attnProbs_ge_inv_card_mul_exp_neg_gap (hT : 0 < T) (X : Matrix (Fin T) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (t₀ t : Fin T)
    (hmax : ∀ j : Fin T, X j ⬝ᵥ (W *ᵥ z) ≤ X t₀ ⬝ᵥ (W *ᵥ z)) :
    (1 / (T : ℝ)) * Real.exp (-(X t₀ ⬝ᵥ (W *ᵥ z) - X t ⬝ᵥ (W *ᵥ z))) ≤ attnProbs X W z t := by
  rw [attnProbs_apply]
  have hden_pos : 0 < ∑ j : Fin T, Real.exp (X j ⬝ᵥ (W *ᵥ z)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hT⟩⟩)
  have hden_le : ∑ j : Fin T, Real.exp (X j ⬝ᵥ (W *ᵥ z)) ≤
      (T : ℝ) * Real.exp (X t₀ ⬝ᵥ (W *ᵥ z)) :=
    (Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr (hmax j)).trans_eq (by simp)
  calc (1 / (T : ℝ)) * Real.exp (-(X t₀ ⬝ᵥ (W *ᵥ z) - X t ⬝ᵥ (W *ᵥ z)))
      = Real.exp (X t ⬝ᵥ (W *ᵥ z)) / ((T : ℝ) * Real.exp (X t₀ ⬝ᵥ (W *ᵥ z))) := by
        rw [show -(X t₀ ⬝ᵥ (W *ᵥ z) - X t ⬝ᵥ (W *ᵥ z)) =
            X t ⬝ᵥ (W *ᵥ z) - X t₀ ⬝ᵥ (W *ᵥ z) by ring, Real.exp_sub]; ring
    _ ≤ Real.exp (X t ⬝ᵥ (W *ᵥ z)) / ∑ j : Fin T, Real.exp (X j ⬝ᵥ (W *ᵥ z)) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hden_le

/-- Exact ratio identity between two attention weights in the same sequence. -/
theorem attnProbs_eq_exp_mul (X : Matrix (Fin T) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (t₁ t₂ : Fin T) :
    attnProbs X W z t₁ =
      Real.exp (X t₁ ⬝ᵥ (W *ᵥ z) - X t₂ ⬝ᵥ (W *ᵥ z)) * attnProbs X W z t₂ := by
  rw [attnProbs_apply, attnProbs_apply, Real.exp_sub]; field_simp [(Real.exp_pos _).ne']

/-- Uniform positive lower and upper bounds on `-deriv ℓ` over
`[-tokenScoreBound, tokenScoreBound]`. -/
theorem exists_deriv_bounds {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ)
    (v : Fin d → ℝ) (Y : Fin n → ℝ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ) :
    ∃ c_min c_max : ℝ, 0 < c_min ∧ c_min ≤ c_max ∧
      ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
        c_min ≤ -deriv ℓ u ∧ -deriv ℓ u ≤ c_max := by
  set B := tokenScoreBound v Y X
  obtain ⟨_, M₀, _, hM₀_nn, _, hM₀⟩ := hℓ.2.2.2 (-B) B
  have hcont : ContinuousOn (fun u : ℝ ↦ -deriv ℓ u) (Set.Icc (-B) B) := by
    refine ContinuousOn.neg (Metric.continuousOn_iff.mpr fun x hx ε hε ↦
      ⟨ε / (M₀ + 1), div_pos hε (by linarith), fun y hy hxy ↦ ?_⟩)
    rw [Real.dist_eq] at hxy ⊢
    calc |deriv ℓ y - deriv ℓ x|
        ≤ (M₀ + 1) * |y - x| := (hM₀ y hy x hx).trans
          (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
      _ < (M₀ + 1) * (ε / (M₀ + 1)) := mul_lt_mul_of_pos_left hxy (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hne : (Set.Icc (-B) B).Nonempty :=
    ⟨0, neg_nonpos.mpr (tokenScoreBound_nonneg v Y X), tokenScoreBound_nonneg v Y X⟩
  obtain ⟨u_min, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  obtain ⟨u_max, hu_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  exact ⟨-deriv ℓ u_min, -deriv ℓ u_max, neg_pos.mpr (hℓ.2.2.1 u_min), hmin hu_max,
    fun u hu ↦ ⟨hmin hu, hmax hu⟩⟩

/-- Uniform positive minimum neighbor score gap and global pairwise score-difference bound
under `IsLocallyOptimalIndices`. -/
theorem exists_score_gap_bounds (hn : 0 < n) (hT : 1 < T)
    {v : Fin d → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} {α : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hloc : IsLocallyOptimalIndices v Y X z α W_mm) :
    ∃ γ_min Γ : ℝ, 0 < γ_min ∧ γ_min ≤ Γ ∧
      (∀ i t, t ∈ neighborTokens X z α W_mm i →
        γ_min ≤ tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i t)) ∧
      (∀ i t τ, |tokenScore v (Y i) (X i t) - tokenScore v (Y i) (X i τ)| ≤ Γ) := by
  classical
  obtain ⟨i₀, t₀, ht₀⟩ := exists_mem_neighborTokens hn hT hloc.1
  let N_pairs : Finset (Fin n × Fin T) :=
    Finset.univ.filter fun p ↦ p.2 ∈ neighborTokens X z α W_mm p.1
  have hN : N_pairs.Nonempty := ⟨(i₀, t₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩⟩
  let fγ : Fin n × Fin T → ℝ := fun p ↦
    tokenScore v (Y p.1) (X p.1 (α p.1)) - tokenScore v (Y p.1) (X p.1 p.2)
  have htri : (Finset.univ : Finset (Fin n × Fin T × Fin T)).Nonempty :=
    ⟨(i₀, α i₀, t₀), Finset.mem_univ _⟩
  let fΓ : Fin n × Fin T × Fin T → ℝ := fun p ↦
    |tokenScore v (Y p.1) (X p.1 p.2.1) - tokenScore v (Y p.1) (X p.1 p.2.2)|
  have hmem (i : Fin n) (t : Fin T) (ht : t ∈ neighborTokens X z α W_mm i) : (i, t) ∈ N_pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ (i, t), ht⟩
  exact ⟨N_pairs.inf' hN fγ, Finset.univ.sup' htri fΓ,
    (Finset.lt_inf'_iff hN).mpr fun p hp ↦ sub_pos.mpr (hloc.2 p.1 p.2 (Finset.mem_filter.mp hp).2),
    (Finset.inf'_le fγ (hmem i₀ t₀ ht₀)).trans ((le_abs_self _).trans
      (Finset.le_sup' fΓ (Finset.mem_univ (i₀, α i₀, t₀)))),
    fun i t ht ↦ Finset.inf'_le fγ (hmem i t ht),
    fun i t τ ↦ Finset.le_sup' fΓ (Finset.mem_univ (i, t, τ))⟩

/-- Exponential tail domination bounds for non-neighbor attention probabilities and quadratic
attention errors inside `localCorrCone W_mm μ R`. -/
theorem localCone_tail_domination (hn : 0 < n) (hT : 1 < T)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ} (hsvm : IsAttSVM X z α W_mm)
    {μ R : ℝ} (hμ : μ ∈ Set.Ioc (0 : ℝ) (localConeMu X z α W_mm)) (hR : 0 < R)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W ∈ localCorrCone W_mm μ R) :
    let Θ := 1 / ‖W_mm‖; let δ := localMarginGap X z α W_mm
    let S_tot := ∑ i : Fin n, ∑ t ∈ neighborTokens X z α W_mm i, attnProbs (X i) W (z i) t
    let Q_tot := ∑ i : Fin n, ∑ τ ∈ (Finset.univ.erase (α i)) \ neighborTokens X z α W_mm i,
      attnProbs (X i) W (z i) τ
    0 < S_tot ∧ (∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i))) = S_tot + Q_tot ∧
    (∀ i : Fin n, 1 - attnProbs (X i) W (z i) (α i) ≤ (T : ℝ) * Real.exp (-R * Θ / 2)) ∧
    Q_tot ≤ (n : ℝ) * (T : ℝ) ^ 2 * Real.exp (-R * Θ * δ) * S_tot ∧
    ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i)) ^ 2 ≤
      (T : ℝ) * Real.exp (-R * Θ / 2) * (S_tot + Q_tot) := by
  classical
  dsimp only
  set Θ := 1 / ‖W_mm‖; set δ := localMarginGap X z α W_mm
  set S_tot := ∑ i : Fin n, ∑ t ∈ neighborTokens X z α W_mm i, attnProbs (X i) W (z i) t
  set Q_tot := ∑ i : Fin n, ∑ τ ∈ (Finset.univ.erase (α i)) \ neighborTokens X z α W_mm i,
    attnProbs (X i) W (z i) τ
  have hT_pos : 0 < T := Nat.zero_lt_of_lt hT
  have hW_mm_pos : 0 < ‖W_mm‖ := hsvm.1.norm_pos hn hT
  obtain ⟨hW_pos, hR_bar_ge, hW_bar_norm, hW_bar_mem, hW_eq⟩ :=
    scaled_mem_localCorrSphere hW_mm_pos hR hW
  set W_bar := ‖W_mm‖ • (‖W‖⁻¹ • W); set R_bar := ‖W‖ * Θ
  have hR_bar_pos : 0 < R_bar := by positivity
  have hgap_scale (i : Fin n) (t : Fin T) : X i (α i) ⬝ᵥ (W *ᵥ z i) - X i t ⬝ᵥ (W *ᵥ z i) =
      R_bar * ((X i (α i) - X i t) ⬝ᵥ (W_bar *ᵥ z i)) := by
    rw [hW_eq, ← sub_dotProduct, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  obtain ⟨hnei, hnon, hall⟩ := localCorrSphere_margin_bounds hn hT hsvm.1 hμ hW_bar_mem hW_bar_norm
  obtain ⟨i₀, t₀, ht₀⟩ := exists_mem_neighborTokens hn hT hsvm
  have hS_pos : 0 < S_tot :=
    lt_of_lt_of_le (lt_of_lt_of_le (attnProbs_pos (X i₀) W (z i₀) hT_pos t₀)
      (Finset.single_le_sum (f := attnProbs (X i₀) W (z i₀))
        (fun _ _ ↦ attnProbs_nonneg _ _ _ _) ht₀))
      (Finset.single_le_sum
        (f := fun i : Fin n ↦ ∑ t ∈ neighborTokens X z α W_mm i, attnProbs (X i) W (z i) t)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ attnProbs_nonneg _ _ _ _) (Finset.mem_univ i₀))
  have herase (i : Fin n) : 1 - attnProbs (X i) W (z i) (α i) =
      ∑ t ∈ Finset.univ.erase (α i), attnProbs (X i) W (z i) t := by
    have h := Finset.add_sum_erase Finset.univ (attnProbs (X i) W (z i)) (Finset.mem_univ (α i))
    rw [sum_attnProbs (X i) W (z i) hT_pos] at h; linarith
  have hsum_eq : (∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i))) = S_tot + Q_tot := by
    have h1 (i : Fin n) : 1 - attnProbs (X i) W (z i) (α i) =
        (∑ t ∈ neighborTokens X z α W_mm i, attnProbs (X i) W (z i) t) +
        (∑ τ ∈ (Finset.univ.erase (α i)) \ neighborTokens X z α W_mm i,
          attnProbs (X i) W (z i) τ) := by
      have hsub : neighborTokens X z α W_mm i ⊆ Finset.univ.erase (α i) := fun t ht ↦
        Finset.mem_erase.mpr ⟨((mem_neighborTokens_iff X z α W_mm i t).mp ht).1, Finset.mem_univ t⟩
      rw [herase i, ← Finset.sum_sdiff hsub, add_comm]
    simp_rw [h1]; exact Finset.sum_add_distrib
  have h1sub_le (i : Fin n) :
      1 - attnProbs (X i) W (z i) (α i) ≤ (T : ℝ) * Real.exp (-R * Θ / 2) := by
    rw [herase i]
    calc ∑ t ∈ Finset.univ.erase (α i), attnProbs (X i) W (z i) t
        ≤ ∑ _t ∈ Finset.univ.erase (α i), Real.exp (-R * Θ / 2) := Finset.sum_le_sum fun t ht ↦
          (attnProbs_le_exp_neg_gap (X i) W (z i) (α i) t).trans (Real.exp_le_exp.mpr (by
            rw [hgap_scale i t]; nlinarith [hall i t (Finset.mem_erase.mp ht).1]))
      _ ≤ (T : ℝ) * Real.exp (-R * Θ / 2) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          gcongr; exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)
  have hS_lower : (1 / (T : ℝ)) * Real.exp (-R_bar * (1 + δ / 2)) ≤ S_tot := by
    have hmax (j : Fin T) : X i₀ j ⬝ᵥ (W *ᵥ z i₀) ≤ X i₀ (α i₀) ⬝ᵥ (W *ᵥ z i₀) := by
      by_cases hj : j = α i₀
      · rw [hj]
      · have : 0 ≤ X i₀ (α i₀) ⬝ᵥ (W *ᵥ z i₀) - X i₀ j ⬝ᵥ (W *ᵥ z i₀) := by
          rw [hgap_scale i₀ j]; nlinarith [hall i₀ j hj]
        linarith
    have hexp : Real.exp (-R_bar * (1 + δ / 2)) ≤
        Real.exp (-(X i₀ (α i₀) ⬝ᵥ (W *ᵥ z i₀) - X i₀ t₀ ⬝ᵥ (W *ᵥ z i₀))) :=
      Real.exp_le_exp.mpr (by rw [hgap_scale i₀ t₀]; nlinarith [(hnei i₀ t₀ ht₀).2.2])
    exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans
      ((attnProbs_ge_inv_card_mul_exp_neg_gap hT_pos (X i₀) W (z i₀) (α i₀) t₀ hmax).trans
        ((Finset.single_le_sum (f := attnProbs (X i₀) W (z i₀))
            (fun _ _ ↦ attnProbs_nonneg _ _ _ _) ht₀).trans
          (Finset.single_le_sum
            (f := fun i : Fin n ↦ ∑ t ∈ neighborTokens X z α W_mm i, attnProbs (X i) W (z i) t)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ attnProbs_nonneg _ _ _ _) (Finset.mem_univ i₀))))
  have hQ_le : Q_tot ≤ (n : ℝ) * (T : ℝ) ^ 2 * Real.exp (-R * Θ * δ) * S_tot := by
    have hQi (i : Fin n) :
        ∑ τ ∈ (Finset.univ.erase (α i)) \ neighborTokens X z α W_mm i, attnProbs (X i) W (z i) τ ≤
          (T : ℝ) * Real.exp (-R_bar * (1 + (3 / 2) * δ)) := by
      calc _ ≤ ∑ _τ ∈ (Finset.univ.erase (α i)) \ neighborTokens X z α W_mm i,
            Real.exp (-R_bar * (1 + (3 / 2) * δ)) := Finset.sum_le_sum fun τ hτ ↦ by
            obtain ⟨hτ_er, hτ_not⟩ := Finset.mem_sdiff.mp hτ
            refine (attnProbs_le_exp_neg_gap (X i) W (z i) (α i) τ).trans (Real.exp_le_exp.mpr ?_)
            rw [hgap_scale i τ]; nlinarith [hnon i τ (Finset.mem_erase.mp hτ_er).1 hτ_not]
        _ ≤ (T : ℝ) * Real.exp (-R_bar * (1 + (3 / 2) * δ)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            gcongr; exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)
    have hδ_pos := localMarginGap_pos hsvm.1
    have hT_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
    have hfac : (n : ℝ) * (T : ℝ) * Real.exp (-R_bar * (1 + (3 / 2) * δ)) =
        (n : ℝ) * (T : ℝ) ^ 2 * Real.exp (-R_bar * δ) *
          ((1 / (T : ℝ)) * Real.exp (-R_bar * (1 + δ / 2))) := by
      rw [show Real.exp (-R_bar * (1 + (3 / 2) * δ)) =
          Real.exp (-R_bar * δ) * Real.exp (-R_bar * (1 + δ / 2)) by
        rw [← Real.exp_add]; congr 1; ring]
      field_simp [hT_r.ne']
    have hexp_δ : Real.exp (-R_bar * δ) ≤ Real.exp (-R * Θ * δ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc Q_tot ≤ ∑ _i : Fin n, (T : ℝ) * Real.exp (-R_bar * (1 + (3 / 2) * δ)) :=
          Finset.sum_le_sum fun i _ ↦ hQi i
      _ = (n : ℝ) * (T : ℝ) * Real.exp (-R_bar * (1 + (3 / 2) * δ)) := by simp [mul_assoc]
      _ = (n : ℝ) * (T : ℝ) ^ 2 * Real.exp (-R_bar * δ) *
            ((1 / (T : ℝ)) * Real.exp (-R_bar * (1 + δ / 2))) := hfac
      _ ≤ (n : ℝ) * (T : ℝ) ^ 2 * Real.exp (-R * Θ * δ) * S_tot :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_δ (by positivity)) hS_lower
            (by positivity) (by positivity)
  have hsq_le : ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i)) ^ 2 ≤
      (T : ℝ) * Real.exp (-R * Θ / 2) * (S_tot + Q_tot) := by
    rw [← hsum_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_right (h1sub_le i)
        (sub_nonneg.mpr (attnProbs_le_one (X i) W (z i) (α i)))
  exact ⟨hS_pos, hsum_eq, h1sub_le, hQ_le, hsq_le⟩

/-- Radius threshold ensuring quadratic and non-neighbor attention error terms are uniformly
dominated by any prescribed multiple of the total neighbor attention mass. -/
theorem localCone_err_domination (hn : 0 < n) (hT : 1 < T)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ} (hsvm : IsAttSVM X z α W_mm)
    {μ K_err target : ℝ} (hμ : μ ∈ Set.Ioc (0 : ℝ) (localConeMu X z α W_mm))
    (hK : 0 ≤ K_err) (htarget : 0 < target) :
    ∃ R₀ > 0, ∀ W ∈ localCorrCone W_mm μ R₀,
      let S_tot := ∑ i : Fin n, ∑ t ∈ neighborTokens X z α W_mm i, attnProbs (X i) W (z i) t
      let Q_tot := ∑ i : Fin n, ∑ τ ∈ (Finset.univ.erase (α i)) \ neighborTokens X z α W_mm i,
        attnProbs (X i) W (z i) τ
      0 < S_tot ∧ Q_tot ≤ S_tot ∧
      (∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i))) = S_tot + Q_tot ∧
      K_err * ((∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i)) ^ 2) + Q_tot) ≤
        target * S_tot := by
  classical
  set Θ := 1 / ‖W_mm‖; set δ := localMarginGap X z α W_mm
  have hΘ_pos : 0 < Θ := div_pos zero_lt_one (hsvm.1.norm_pos hn hT)
  have hδ_pos : 0 < δ := localMarginGap_pos hsvm.1
  obtain ⟨R₁, hR₁⟩ := exists_exp_mul_le (a := Θ * δ) (b := 1)
    (B := (n : ℝ) * (T : ℝ) ^ 2) (mul_pos hΘ_pos hδ_pos) zero_lt_one
  obtain ⟨R₂, hR₂⟩ := exists_exp_mul_le (a := Θ / 2) (b := target / 2)
    (B := K_err * (2 * (T : ℝ))) (by positivity) (by positivity)
  obtain ⟨R₃, hR₃⟩ := exists_exp_mul_le (a := Θ * δ) (b := target / 2)
    (B := K_err * ((n : ℝ) * (T : ℝ) ^ 2)) (mul_pos hΘ_pos hδ_pos) (by positivity)
  let R₀ : ℝ := max (max (max R₁ R₂) R₃) 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨R₀, hR₀_pos, fun W hW ↦ ?_⟩
  dsimp only
  obtain ⟨hS_pos, hsum_eq, _, hQ_le, hsq_le⟩ := localCone_tail_domination hn hT hsvm hμ hR₀_pos hW
  set S_tot := ∑ i : Fin n, ∑ t ∈ neighborTokens X z α W_mm i, attnProbs (X i) W (z i) t
  set Q_tot := ∑ i : Fin n, ∑ τ ∈ (Finset.univ.erase (α i)) \ neighborTokens X z α W_mm i,
    attnProbs (X i) W (z i) τ
  have hQ_le_S : Q_tot ≤ S_tot := by
    have h1 := hR₁ R₀ ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    rw [show -R₀ * (Θ * δ) = -R₀ * Θ * δ by ring] at h1; exact hQ_le.trans (by nlinarith)
  have he1 : K_err * (∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i)) ^ 2) ≤
      (target / 2) * S_tot := by
    have h2 := hR₂ R₀ ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    rw [show -R₀ * (Θ / 2) = -R₀ * Θ / 2 by ring] at h2
    have hsq2 : ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i)) ^ 2 ≤
        2 * (T : ℝ) * Real.exp (-R₀ * Θ / 2) * S_tot := by
      calc _ ≤ (T : ℝ) * Real.exp (-R₀ * Θ / 2) * (S_tot + Q_tot) := hsq_le
        _ ≤ (T : ℝ) * Real.exp (-R₀ * Θ / 2) * (2 * S_tot) := by gcongr; linarith
        _ = 2 * (T : ℝ) * Real.exp (-R₀ * Θ / 2) * S_tot := by ring
    exact (mul_le_mul_of_nonneg_left hsq2 hK).trans
      (by rw [show K_err * (2 * (T : ℝ) * Real.exp (-R₀ * Θ / 2) * S_tot) =
          (K_err * (2 * (T : ℝ)) * Real.exp (-R₀ * Θ / 2)) * S_tot by ring]
          exact mul_le_mul_of_nonneg_right h2 hS_pos.le)
  have he2 : K_err * Q_tot ≤ (target / 2) * S_tot := by
    have h3 := hR₃ R₀ ((le_max_right _ _).trans (le_max_left _ _))
    rw [show -R₀ * (Θ * δ) = -R₀ * Θ * δ by ring] at h3
    exact (mul_le_mul_of_nonneg_left hQ_le hK).trans
      (by rw [show K_err * ((n : ℝ) * (T : ℝ) ^ 2 * Real.exp (-R₀ * Θ * δ) * S_tot) =
          (K_err * ((n : ℝ) * (T : ℝ) ^ 2) * Real.exp (-R₀ * Θ * δ)) * S_tot by ring]
          exact mul_le_mul_of_nonneg_right h3 hS_pos.le)
  exact ⟨hS_pos, hQ_le_S, hsum_eq, by linarith⟩

private lemma abs_dotProduct_softmaxJacobian_le_shift (a γ s : Fin T → ℝ) (t₀ : Fin T)
    {B_a Γ : ℝ} (hs_nonneg : ∀ t, 0 ≤ s t) (hs_sum : ∑ t : Fin T, s t = 1)
    (ha : ∀ t, |a t - a t₀| ≤ B_a) (hγ : ∀ t, |γ t - γ t₀| ≤ Γ) :
    |a ⬝ᵥ (Matrix.diagonal s *ᵥ γ) - (a ⬝ᵥ s) * (s ⬝ᵥ γ)| ≤ 2 * B_a * Γ * (1 - s t₀) := by
  classical
  have hB : 0 ≤ B_a := (abs_nonneg _).trans (ha t₀)
  have hΓ : 0 ≤ Γ := (abs_nonneg _).trans (hγ t₀)
  have h1sub : ∑ t ∈ Finset.univ.erase t₀, s t = 1 - s t₀ := by
    linarith [Finset.add_sum_erase Finset.univ s (Finset.mem_univ t₀)]
  have h1sub_nn : 0 ≤ 1 - s t₀ := h1sub ▸ Finset.sum_nonneg fun _ _ ↦ hs_nonneg _
  have hshift : a ⬝ᵥ (Matrix.diagonal s *ᵥ γ) - (a ⬝ᵥ s) * (s ⬝ᵥ γ) =
      (∑ t ∈ Finset.univ.erase t₀, (a t - a t₀) * s t * (γ t - γ t₀)) -
        (∑ t ∈ Finset.univ.erase t₀, (a t - a t₀) * s t) *
          (∑ t ∈ Finset.univ.erase t₀, s t * (γ t - γ t₀)) := by
    have hdiag : a ⬝ᵥ (Matrix.diagonal s *ᵥ γ) = ∑ t : Fin T, a t * s t * γ t := by
      simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have ha_s : ∑ t ∈ Finset.univ.erase t₀, (a t - a t₀) * s t =
        (∑ t : Fin T, a t * s t) - a t₀ := by
      have h0 := Finset.add_sum_erase Finset.univ (fun t ↦ (a t - a t₀) * s t) (Finset.mem_univ t₀)
      simp only [sub_self, zero_mul, zero_add] at h0
      rw [h0]; simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hs_sum, mul_one]
    have hγ_s : ∑ t ∈ Finset.univ.erase t₀, s t * (γ t - γ t₀) =
        (∑ t : Fin T, s t * γ t) - γ t₀ := by
      have h0 := Finset.add_sum_erase Finset.univ (fun t ↦ s t * (γ t - γ t₀)) (Finset.mem_univ t₀)
      simp only [sub_self, mul_zero, zero_add] at h0
      rw [h0]; simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs_sum, one_mul]
    have hprod_s : ∑ t ∈ Finset.univ.erase t₀, (a t - a t₀) * s t * (γ t - γ t₀) =
        (∑ t : Fin T, a t * s t * γ t) - a t₀ * (∑ t : Fin T, s t * γ t) -
          γ t₀ * (∑ t : Fin T, a t * s t) + a t₀ * γ t₀ := by
      have h0 := Finset.add_sum_erase Finset.univ (fun t ↦ (a t - a t₀) * s t * (γ t - γ t₀))
        (Finset.mem_univ t₀)
      simp only [sub_self, zero_mul, zero_add] at h0
      rw [h0, Finset.sum_congr rfl fun t _ ↦ show (a t - a t₀) * s t * (γ t - γ t₀) =
          a t * s t * γ t - a t₀ * (s t * γ t) - γ t₀ * (a t * s t) + a t₀ * γ t₀ * s t by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hs_sum, mul_one]
    rw [hdiag, ha_s, hγ_s, hprod_s]
    change (∑ t : Fin T, a t * s t * γ t) - (∑ t : Fin T, a t * s t) * (∑ t : Fin T, s t * γ t) = _
    ring
  have ht1 : |∑ t ∈ Finset.univ.erase t₀, (a t - a t₀) * s t * (γ t - γ t₀)| ≤
      B_a * Γ * (1 - s t₀) := by
    calc _ ≤ ∑ t ∈ Finset.univ.erase t₀, |(a t - a t₀) * s t * (γ t - γ t₀)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.univ.erase t₀, (B_a * Γ) * s t := Finset.sum_le_sum fun t _ ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (hs_nonneg t), mul_right_comm]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (ha t) (hγ t) (abs_nonneg _) hB) (hs_nonneg t)
      _ = B_a * Γ * (1 - s t₀) := by rw [← Finset.mul_sum, h1sub]
  have ht2 : |∑ t ∈ Finset.univ.erase t₀, (a t - a t₀) * s t| ≤ B_a * (1 - s t₀) := by
    calc _ ≤ ∑ t ∈ Finset.univ.erase t₀, |(a t - a t₀) * s t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.univ.erase t₀, B_a * s t := Finset.sum_le_sum fun t _ ↦ by
          rw [abs_mul, abs_of_nonneg (hs_nonneg t)]
          exact mul_le_mul_of_nonneg_right (ha t) (hs_nonneg t)
      _ = B_a * (1 - s t₀) := by rw [← Finset.mul_sum, h1sub]
  have ht3 : |∑ t ∈ Finset.univ.erase t₀, s t * (γ t - γ t₀)| ≤ Γ := by
    calc _ ≤ ∑ t ∈ Finset.univ.erase t₀, |s t * (γ t - γ t₀)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.univ.erase t₀, Γ * s t := Finset.sum_le_sum fun t _ ↦ by
          rw [abs_mul, abs_of_nonneg (hs_nonneg t), mul_comm]
          exact mul_le_mul_of_nonneg_right (hγ t) (hs_nonneg t)
      _ = Γ * (1 - s t₀) := by rw [← Finset.mul_sum, h1sub]
      _ ≤ Γ := by nlinarith [hs_nonneg t₀]
  rw [hshift]
  calc _ ≤ |∑ t ∈ Finset.univ.erase t₀, (a t - a t₀) * s t * (γ t - γ t₀)| +
          |∑ t ∈ Finset.univ.erase t₀, (a t - a t₀) * s t| *
            |∑ t ∈ Finset.univ.erase t₀, s t * (γ t - γ t₀)| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ B_a * Γ * (1 - s t₀) + (B_a * (1 - s t₀)) * Γ :=
        add_le_add ht1 (mul_le_mul ht2 ht3 (abs_nonneg _) (mul_nonneg hB h1sub_nn))
    _ = 2 * B_a * Γ * (1 - s t₀) := by ring

private lemma norm_gradient_empRiskW_le_avg_err (hT : 0 < T)
    {ℓ : ℝ → ℝ} (hℓ : Differentiable ℝ ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)} (α : Fin n → Fin T)
    {c_max Γ : ℝ} (hc_max : 0 ≤ c_max) (hΓ : 0 ≤ Γ)
    (hderiv : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X), |deriv ℓ u| ≤ c_max)
    (hscore : ∀ i t τ, |tokenScore v (Y i) (X i t) - tokenScore v (Y i) (X i τ)| ≤ Γ)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    ‖gradient (empRiskW ℓ v Y X z) W‖ ≤
      tokenDiffQueryBound X z * (2 * c_max * Γ) *
        ((1 / (n : ℝ)) * ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i))) := by
  set G := gradient (empRiskW ℓ v Y X z) W; set A_bar := tokenDiffQueryBound X z
  set avg_err := (1 / (n : ℝ)) * ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i))
  have hinner_le : ⟪G, G⟫_ℝ ≤ (A_bar * (2 * c_max * Γ) * avg_err) * ‖G‖ := by
    rw [inner_gradient_empRiskW hℓ W G]
    calc _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n,
            |deriv ℓ (tokenScore v (Y i) (attnOutput (X i) W (z i))) *
              ((X i *ᵥ (G *ᵥ z i)) ⬝ᵥ
                (softmaxJacobian (attnLogits (X i) W (z i)) *ᵥ (Y i • (X i *ᵥ v))))| := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n,
            (c_max * (2 * (A_bar * ‖G‖) * Γ)) * (1 - attnProbs (X i) W (z i) (α i)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          rw [abs_mul, dotProduct_softmaxJacobian_mulVec, ← attnProbs_def]
          have hd := hderiv _ (abs_le.mp (abs_tokenScore_attnOutput_le_tokenScoreBound v Y X z i W))
          have hq := abs_dotProduct_softmaxJacobian_le_shift
            (X i *ᵥ (G *ᵥ z i)) (Y i • (X i *ᵥ v)) (attnProbs (X i) W (z i)) (α i)
            (attnProbs_nonneg _ _ _) (sum_attnProbs _ _ _ hT)
            (fun t ↦ by
              change |X i t ⬝ᵥ (G *ᵥ z i) - X i (α i) ⬝ᵥ (G *ᵥ z i)| ≤ A_bar * ‖G‖
              rw [← sub_dotProduct]
              exact (abs_dotProduct_mulVec_le _ _ _).trans
                (mul_le_mul_of_nonneg_right (le_tokenDiffQueryBound X z i t (α i)) (norm_nonneg _)))
            (fun t ↦ by
              have heq (r : Fin T) : (Y i • (X i *ᵥ v)) r = tokenScore v (Y i) (X i r) := by
                simp [tokenScore_apply, Matrix.mulVec, dotProduct_comm]
              rw [heq t, heq (α i)]; exact hscore i t (α i))
          exact (mul_le_mul hd hq (abs_nonneg _) hc_max).trans_eq (by ring)
      _ = (A_bar * (2 * c_max * Γ) * avg_err) * ‖G‖ := by
          rw [← Finset.mul_sum]; simp only [avg_err]; ring
  rw [real_inner_self_eq_norm_sq, sq] at hinner_le
  by_cases hG : ‖G‖ = 0
  · rw [hG]
    exact mul_nonneg (mul_nonneg (tokenDiffQueryBound_nonneg X z) (by positivity))
      (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (attnProbs_le_one (X i) W (z i) (α i))))
  · exact le_of_mul_le_mul_right hinner_le (lt_of_le_of_ne (norm_nonneg G) (Ne.symm hG))

/-- Approximation bound between `n * (-⟪∇L(W), V⟫)` and its leading active-neighbor sum for any
matrix `V` with `‖V‖ = ‖W_mm‖`. -/
theorem neg_inner_grad_sub_main_le (hn : 0 < n) {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ)
    {v : Fin d → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} {α : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    {Γ : ℝ} (hscore : ∀ i t τ, |tokenScore v (Y i) (X i t) - tokenScore v (Y i) (X i τ)| ≤ Γ)
    (W V : Matrix (Fin d) (Fin d) ℝ) (hV : ‖V‖ = ‖W_mm‖) :
    let w := fun i : Fin n ↦ -deriv ℓ (tokenScore v (Y i) (attnOutput (X i) W (z i)))
    |(n : ℝ) * (-⟪gradient (empRiskW ℓ v Y X z) W, V⟫_ℝ) -
      ∑ i : Fin n, w i * ∑ t ∈ neighborTokens X z α W_mm i, ((X i (α i) - X i t) ⬝ᵥ (V *ᵥ z i)) *
        attnProbs (X i) W (z i) t *
        (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i t))| ≤
      ∑ i : Fin n, w i * (2 * Γ * tokenLogitBound X z W_mm *
        ((1 - attnProbs (X i) W (z i) (α i)) ^ 2 +
          ∑ τ ∈ (Finset.univ.erase (α i)) \ neighborTokens X z α W_mm i,
            attnProbs (X i) W (z i) τ)) := by
  classical
  dsimp only
  set A := tokenLogitBound X z W_mm
  let w : Fin n → ℝ := fun i ↦ -deriv ℓ (tokenScore v (Y i) (attnOutput (X i) W (z i)))
  have hw_nn (i : Fin n) : 0 ≤ w i := (neg_pos.mpr (hℓ.2.2.1 _)).le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hneg : (n : ℝ) * (-⟪gradient (empRiskW ℓ v Y X z) W, V⟫_ℝ) =
      ∑ i : Fin n, w i * ((X i *ᵥ (V *ᵥ z i)) ⬝ᵥ
        (softmaxJacobian (attnLogits (X i) W (z i)) *ᵥ (Y i • (X i *ᵥ v)))) := by
    rw [inner_gradient_empRiskW hℓ.1 W V]
    have hc : (n : ℝ) * -((1 / (n : ℝ)) * ∑ i : Fin n,
        deriv ℓ (tokenScore v (Y i) (attnOutput (X i) W (z i))) * ((X i *ᵥ (V *ᵥ z i)) ⬝ᵥ
          (softmaxJacobian (attnLogits (X i) W (z i)) *ᵥ (Y i • (X i *ᵥ v))))) =
        -∑ i : Fin n, deriv ℓ (tokenScore v (Y i) (attnOutput (X i) W (z i))) *
          ((X i *ᵥ (V *ᵥ z i)) ⬝ᵥ
            (softmaxJacobian (attnLogits (X i) W (z i)) *ᵥ (Y i • (X i *ᵥ v)))) := by
      field_simp [hn_pos.ne']
    rw [hc, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [w]; ring
  rw [hneg, show (∑ i : Fin n, w i * ((X i *ᵥ (V *ᵥ z i)) ⬝ᵥ
        (softmaxJacobian (attnLogits (X i) W (z i)) *ᵥ (Y i • (X i *ᵥ v))))) -
      (∑ i : Fin n, w i * ∑ t ∈ neighborTokens X z α W_mm i, ((X i (α i) - X i t) ⬝ᵥ (V *ᵥ z i)) *
        attnProbs (X i) W (z i) t *
        (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i t))) =
      ∑ i : Fin n, w i * (((X i *ᵥ (V *ᵥ z i)) ⬝ᵥ
        (softmaxJacobian (attnLogits (X i) W (z i)) *ᵥ (Y i • (X i *ᵥ v)))) -
        ∑ t ∈ neighborTokens X z α W_mm i, ((X i (α i) - X i t) ⬝ᵥ (V *ᵥ z i)) *
          attnProbs (X i) W (z i) t *
          (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i t))) by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hw_nn i)]
  refine mul_le_mul_of_nonneg_left ?_ (hw_nn i)
  set T_i := neighborTokens X z α W_mm i; set Tbar_i := (Finset.univ.erase (α i)) \ T_i
  set s := attnProbs (X i) W (z i)
  have hγ_eq (r : Fin T) : (Y i • (X i *ᵥ v)) r = tokenScore v (Y i) (X i r) := by
    simp [tokenScore_apply, Matrix.mulVec, dotProduct_comm]
  have hA_b (t : Fin T) : |X i t ⬝ᵥ (V *ᵥ z i)| ≤ A :=
    (abs_dotProduct_mulVec_le (X i t) (z i) V).trans (hV ▸ le_tokenLogitBound X z W_mm i t)
  have hq := lem_q_reduce_signed (X i) W V (z i) v (Y i) (α i)
    (fun t τ ↦ by rw [hγ_eq t, hγ_eq τ]; exact hscore i t τ) (fun t ↦ hA_b t)
  dsimp only at hq
  rw [dotProduct_softmaxJacobian_mulVec, ← attnProbs_def]
  have hsub : T_i ⊆ Finset.univ.erase (α i) := fun t ht ↦
    Finset.mem_erase.mpr ⟨((mem_neighborTokens_iff X z α W_mm i t).mp ht).1, Finset.mem_univ t⟩
  have hterm (t : Fin T) :
      ((X i *ᵥ (V *ᵥ z i)) (α i) - (X i *ᵥ (V *ᵥ z i)) t) * s t *
          ((Y i • (X i *ᵥ v)) (α i) - (Y i • (X i *ᵥ v)) t) =
        ((X i (α i) - X i t) ⬝ᵥ (V *ᵥ z i)) * s t *
          (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i t)) := by
    rw [hγ_eq (α i), hγ_eq t, sub_dotProduct]; rfl
  have hsplit : ∑ t ∈ Finset.univ.erase (α i),
        ((X i *ᵥ (V *ᵥ z i)) (α i) - (X i *ᵥ (V *ᵥ z i)) t) * s t *
          ((Y i • (X i *ᵥ v)) (α i) - (Y i • (X i *ᵥ v)) t) =
      (∑ t ∈ T_i, ((X i (α i) - X i t) ⬝ᵥ (V *ᵥ z i)) * s t *
          (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i t))) +
      (∑ τ ∈ Tbar_i, ((X i (α i) - X i τ) ⬝ᵥ (V *ᵥ z i)) * s τ *
          (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i τ))) := by
    rw [Finset.sum_congr rfl fun t _ ↦ hterm t, ← Finset.sum_sdiff hsub, add_comm]
  have htail : |∑ τ ∈ Tbar_i, ((X i (α i) - X i τ) ⬝ᵥ (V *ᵥ z i)) * s τ *
        (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i τ))| ≤
      2 * Γ * A * ∑ τ ∈ Tbar_i, s τ := by
    have hA_nn := tokenLogitBound_nonneg X z W_mm
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun τ _ ↦ ?_).trans_eq
      (Finset.mul_sum _ _ _).symm)
    rw [abs_mul, abs_mul, abs_of_nonneg (attnProbs_nonneg _ _ _ _), mul_right_comm]
    have ha_d : |(X i (α i) - X i τ) ⬝ᵥ (V *ᵥ z i)| ≤ 2 * A := by
      rw [sub_dotProduct]; exact (abs_sub _ _).trans (by linarith [hA_b (α i), hA_b τ])
    exact (mul_le_mul_of_nonneg_right (mul_le_mul ha_d (hscore i (α i) τ) (abs_nonneg _)
      (by positivity)) (attnProbs_nonneg _ _ _ _)).trans_eq (by ring)
  have htri : ∀ x y z : ℝ, |x - y| ≤ |x - (y + z)| + |z| := fun x y z ↦ by
    rw [show x - y = (x - (y + z)) + z by ring]; exact abs_add_le _ _
  have hstep := htri
    ((X i *ᵥ (V *ᵥ z i)) ⬝ᵥ (Matrix.diagonal s *ᵥ (Y i • (X i *ᵥ v))) -
      ((X i *ᵥ (V *ᵥ z i)) ⬝ᵥ s) * (s ⬝ᵥ (Y i • (X i *ᵥ v))))
    (∑ t ∈ T_i, ((X i (α i) - X i t) ⬝ᵥ (V *ᵥ z i)) * s t *
      (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i t)))
    (∑ τ ∈ Tbar_i, ((X i (α i) - X i τ) ⬝ᵥ (V *ᵥ z i)) * s τ *
      (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i τ)))
  rw [← hsplit] at hstep
  exact (hstep.trans (add_le_add hq htail)).trans_eq (by ring)

/-- Local gradient condition (Lemma 13) for any angular tolerance
`μ ∈ Set.Ioc 0 (localConeMu X z α W_mm)`. -/
theorem lem_local_cond_of_le (hn : 0 < n) (hT : 1 < T)
    {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hloc : IsLocallyOptimalIndices v Y X z α W_mm)
    {μ : ℝ} (hμ : μ ∈ Set.Ioc (0 : ℝ) (localConeMu X z α W_mm)) :
    ∃ R_μ > 0, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ W ∈ localCorrCone W_mm μ R_μ,
        gradient (empRiskW ℓ v Y X z) W ≠ 0 ∧
        ‖gradient (empRiskW ℓ v Y X z) W‖ ≤
          tokenDiffQueryBound X z * C *
            ((1 / (n : ℝ)) * ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i))) ∧
        ∀ V ∈ localCorrSphere W_mm μ, ‖V‖ = ‖W_mm‖ →
          c * ((1 / (n : ℝ)) * ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i))) ≤
            -⟪gradient (empRiskW ℓ v Y X z) W, V⟫_ℝ ∧
          -⟪gradient (empRiskW ℓ v Y X z) W, V⟫_ℝ ≤
            C * ((1 / (n : ℝ)) * ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i))) ∧
          0 < c * ((1 / (n : ℝ)) * ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i))) ∧
          (c / C) * ((1 / ‖W_mm‖) / tokenDiffQueryBound X z) ≤
            -⟪‖V‖⁻¹ • V,
              ‖gradient (empRiskW ℓ v Y X z) W‖⁻¹ • gradient (empRiskW ℓ v Y X z) W⟫_ℝ := by
  classical
  set Θ := 1 / ‖W_mm‖; set A := tokenLogitBound X z W_mm; set A_bar := tokenDiffQueryBound X z
  have hT_pos : 0 < T := Nat.zero_lt_of_lt hT
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hW_ne : W_mm ≠ 0 := hloc.1.1.ne_zero hn hT
  have hW_pos : 0 < ‖W_mm‖ := norm_pos_iff.mpr hW_ne
  have hΘ_pos : 0 < Θ := by positivity
  have hA_nn : 0 ≤ A := tokenLogitBound_nonneg X z W_mm
  have hA_bar_pos : 0 < A_bar := tokenDiffQueryBound_pos hn hT hloc.1.1
  obtain ⟨c_min, c_max, hc_min, hc_le, hderiv⟩ := exists_deriv_bounds hℓ v Y X
  obtain ⟨γ_min, Γ, hγ_min, hγ_le, hγ_nei, hscore⟩ := exists_score_gap_bounds hn hT hloc
  have hc_max : 0 < c_max := hc_min.trans_le hc_le; have hΓ : 0 < Γ := hγ_min.trans_le hγ_le
  obtain ⟨R_μ, hR_pos, herr⟩ := localCone_err_domination hn hT hloc.1 hμ
    (K_err := c_max * 2 * Γ * A) (target := (1 / 4 : ℝ) * c_min * γ_min)
    (by positivity) (by positivity)
  let C : ℝ := 2 * c_max * Γ; let c : ℝ := (1 / 8 : ℝ) * c_min * γ_min
  refine ⟨R_μ, hR_pos, C, c, by positivity, by positivity, fun W hW ↦ ?_⟩
  set avg_err := (1 / (n : ℝ)) * ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i))
  have hgrad_norm : ‖gradient (empRiskW ℓ v Y X z) W‖ ≤ A_bar * C * avg_err :=
    norm_gradient_empRiskW_le_avg_err hT_pos hℓ.1 α hc_max.le hΓ.le
      (fun u hu ↦ by rw [abs_of_neg (hℓ.2.2.1 u)]; exact (hderiv u hu).2) hscore W
  obtain ⟨hS_pos, hQ_le_S, hsum_eq, herr_ctrl⟩ := herr W hW
  set S_tot := ∑ i : Fin n, ∑ t ∈ neighborTokens X z α W_mm i, attnProbs (X i) W (z i) t
  set Q_tot := ∑ i : Fin n, ∑ τ ∈ (Finset.univ.erase (α i)) \ neighborTokens X z α W_mm i,
    attnProbs (X i) W (z i) τ
  have hQ_nn : 0 ≤ Q_tot :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ attnProbs_nonneg _ _ _ _
  have havg_ge : (1 / (n : ℝ)) * S_tot ≤ avg_err := by
    simp only [avg_err, hsum_eq]; gcongr; linarith
  have havg_le : avg_err ≤ (2 / (n : ℝ)) * S_tot := by
    simp only [avg_err, hsum_eq]
    calc 1 / (n : ℝ) * (S_tot + Q_tot) ≤ 1 / (n : ℝ) * (2 * S_tot) := by gcongr; linarith
      _ = 2 / (n : ℝ) * S_tot := by ring
  have havg_pos : 0 < avg_err := lt_of_lt_of_le (by positivity) havg_ge
  have hV_bounds (V : Matrix (Fin d) (Fin d) ℝ) (hV : V ∈ localCorrSphere W_mm μ)
      (hV_norm : ‖V‖ = ‖W_mm‖) :
      c * avg_err ≤ -⟪gradient (empRiskW ℓ v Y X z) W, V⟫_ℝ ∧
      -⟪gradient (empRiskW ℓ v Y X z) W, V⟫_ℝ ≤ C * avg_err := by
    obtain ⟨hnei_V, _, _⟩ := localCorrSphere_margin_bounds hn hT hloc.1.1 hμ hV hV_norm
    let w : Fin n → ℝ := fun i ↦ -deriv ℓ (tokenScore v (Y i) (attnOutput (X i) W (z i)))
    let main_i : Fin n → ℝ := fun i ↦ ∑ t ∈ neighborTokens X z α W_mm i,
      ((X i (α i) - X i t) ⬝ᵥ (V *ᵥ z i)) * attnProbs (X i) W (z i) t *
        (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i t))
    have hw (i : Fin n) : c_min ≤ w i ∧ w i ≤ c_max :=
      hderiv _ (abs_le.mp (abs_tokenScore_attnOutput_le_tokenScoreBound v Y X z i W))
    have hmain_lo : (1 / 2 : ℝ) * c_min * γ_min * S_tot ≤ ∑ i : Fin n, w i * main_i i := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hSi_nn : 0 ≤ ∑ t ∈ neighborTokens X z α W_mm i, attnProbs (X i) W (z i) t :=
        Finset.sum_nonneg fun _ _ ↦ attnProbs_nonneg _ _ _ _
      have hm : (1 / 2 : ℝ) * γ_min * ∑ t ∈ neighborTokens X z α W_mm i,
          attnProbs (X i) W (z i) t ≤ main_i i := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
        have h3 := mul_le_mul (hnei_V i t ht).1 (hγ_nei i t ht) hγ_min.le
          (by linarith [(hnei_V i t ht).1])
        nlinarith [attnProbs_nonneg (X i) W (z i) t]
      exact (le_of_eq (by ring)).trans
        (mul_le_mul (hw i).1 hm (by positivity) (hc_min.le.trans (hw i).1))
    have hmain_hi : ∑ i : Fin n, w i * main_i i ≤ (3 / 2 : ℝ) * c_max * Γ * S_tot := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hm : main_i i ≤ (3 / 2 : ℝ) * Γ * ∑ t ∈ neighborTokens X z α W_mm i,
          attnProbs (X i) W (z i) t := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
        have h3 := mul_le_mul (hnei_V i t ht).2.1 ((le_abs_self _).trans (hscore i (α i) t))
          (hγ_min.trans_le (hγ_nei i t ht)).le (by norm_num)
        nlinarith [attnProbs_nonneg (X i) W (z i) t]
      have hm_nn : 0 ≤ main_i i := Finset.sum_nonneg fun t ht ↦
        mul_nonneg (mul_nonneg (by linarith [(hnei_V i t ht).1]) (attnProbs_nonneg _ _ _ _))
          (hγ_min.trans_le (hγ_nei i t ht)).le
      exact (mul_le_mul (hw i).2 hm hm_nn hc_max.le).trans_eq (by ring)
    have hE_le : |(n : ℝ) * (-⟪gradient (empRiskW ℓ v Y X z) W, V⟫_ℝ) -
        ∑ i : Fin n, w i * main_i i| ≤ (1 / 4 : ℝ) * c_min * γ_min * S_tot := by
      refine (neg_inner_grad_sub_main_le hn hℓ hscore W V hV_norm).trans ?_
      have hup : ∑ i : Fin n, w i * (2 * Γ * A * ((1 - attnProbs (X i) W (z i) (α i)) ^ 2 +
            ∑ τ ∈ (Finset.univ.erase (α i)) \ neighborTokens X z α W_mm i,
              attnProbs (X i) W (z i) τ)) ≤
          c_max * 2 * Γ * A * ((∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i)) ^ 2) + Q_tot) :=
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw i).2
          (mul_nonneg (by positivity) (add_nonneg (sq_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ attnProbs_nonneg _ _ _ _)))).trans_eq
        (by rw [← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      exact hup.trans herr_ctrl
    have hcγ : c_min * γ_min ≤ c_max * Γ := mul_le_mul hc_le hγ_le hγ_min.le hc_max.le
    have habs := abs_le.mp hE_le
    refine ⟨le_of_mul_le_mul_left ?_ hn_pos, le_of_mul_le_mul_left ?_ hn_pos⟩
    · have h1 : (n : ℝ) * (c * avg_err) ≤ (1 / 4 : ℝ) * c_min * γ_min * S_tot := by
        calc (n : ℝ) * (c * avg_err) ≤ (n : ℝ) * (c * ((2 / (n : ℝ)) * S_tot)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left havg_le (by positivity)) hn_pos.le
          _ = (1 / 4 : ℝ) * c_min * γ_min * S_tot := by simp only [c]; field_simp [hn_pos.ne']; ring
      linarith
    · have h1 : 2 * c_max * Γ * S_tot ≤ (n : ℝ) * (C * avg_err) := by
        calc 2 * c_max * Γ * S_tot = (n : ℝ) * (C * ((1 / (n : ℝ)) * S_tot)) := by
              simp only [C]; field_simp [hn_pos.ne']
          _ ≤ (n : ℝ) * (C * avg_err) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left havg_ge (by positivity)) hn_pos.le
      have hcγS := mul_le_mul_of_nonneg_right hcγ hS_pos.le
      linarith
  have hgrad_ne : gradient (empRiskW ℓ v Y X z) W ≠ 0 := fun hzero ↦ by
    have hself := hV_bounds W_mm (self_mem_localCorrSphere hW_ne hμ.1.le) rfl
    rw [hzero, inner_zero_left, neg_zero] at hself
    linarith [mul_pos (show 0 < c by positivity) havg_pos]
  refine ⟨hgrad_ne, hgrad_norm, fun V hV hV_norm ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hV_bounds V hV hV_norm
  have hgn_pos : 0 < ‖gradient (empRiskW ℓ v Y X z) W‖ := norm_pos_iff.mpr hgrad_ne
  refine ⟨hlo, hhi, mul_pos (by positivity) havg_pos, ?_⟩
  rw [frob_inner_smul_left, frob_inner_smul_right, hV_norm, real_inner_comm,
    show -(‖W_mm‖⁻¹ * (‖gradient (empRiskW ℓ v Y X z) W‖⁻¹ *
        ⟪gradient (empRiskW ℓ v Y X z) W, V⟫_ℝ)) =
      Θ * (-⟪gradient (empRiskW ℓ v Y X z) W, V⟫_ℝ) / ‖gradient (empRiskW ℓ v Y X z) W‖ by
    simp only [Θ]; ring]
  calc (c / C) * (Θ / A_bar)
      = (Θ * (c * avg_err)) / (A_bar * C * avg_err) := by
        field_simp [hA_bar_pos.ne', havg_pos.ne', show C ≠ 0 by positivity]
    _ ≤ (Θ * (-⟪gradient (empRiskW ℓ v Y X z) W, V⟫_ℝ)) / ‖gradient (empRiskW ℓ v Y X z) W‖ :=
        div_le_div₀ (mul_nonneg hΘ_pos.le ((mul_pos (by positivity) havg_pos).le.trans hlo))
          (mul_le_mul_of_nonneg_left hlo hΘ_pos.le) hgn_pos hgrad_norm

/-- Local gradient condition (Lemma 13): there exist `μ ∈ (0, 1)`, `R_μ > 0`, and positive
dataset-dependent constants `C, c` such that every `W ∈ localCorrCone W_mm μ R_μ` is non-stationary
and satisfies the gradient norm and directional correlation bounds. -/
theorem lem_local_cond (hn : 0 < n) (hT : 1 < T)
    {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hloc : IsLocallyOptimalIndices v Y X z α W_mm) :
    ∃ μ ∈ Set.Ioo (0 : ℝ) 1, ∃ R_μ > 0, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ W ∈ localCorrCone W_mm μ R_μ,
        gradient (empRiskW ℓ v Y X z) W ≠ 0 ∧
        ‖gradient (empRiskW ℓ v Y X z) W‖ ≤
          tokenDiffQueryBound X z * C *
            ((1 / (n : ℝ)) * ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i))) ∧
        ∀ V ∈ localCorrSphere W_mm μ, ‖V‖ = ‖W_mm‖ →
          c * ((1 / (n : ℝ)) * ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i))) ≤
            -⟪gradient (empRiskW ℓ v Y X z) W, V⟫_ℝ ∧
          -⟪gradient (empRiskW ℓ v Y X z) W, V⟫_ℝ ≤
            C * ((1 / (n : ℝ)) * ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i))) ∧
          0 < c * ((1 / (n : ℝ)) * ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i))) ∧
          (c / C) * ((1 / ‖W_mm‖) / tokenDiffQueryBound X z) ≤
            -⟪‖V‖⁻¹ • V,
              ‖gradient (empRiskW ℓ v Y X z) W‖⁻¹ • gradient (empRiskW ℓ v Y X z) W⟫_ℝ := by
  have hμ := localConeMu_mem_Ioo hn hT hloc.1.1
  exact ⟨localConeMu X z α W_mm, hμ, lem_local_cond_of_le hn hT hℓ hloc ⟨hμ.1, le_rfl⟩⟩

end LocalGradientCondition

end Papers.arxiv_2308_16898
