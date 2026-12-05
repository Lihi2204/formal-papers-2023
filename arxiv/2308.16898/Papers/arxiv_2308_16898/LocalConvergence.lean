module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davoud Ataee Tarzanagh, Yingcong Li,
   Christos Thrampoulidis, Samet Oymak, "Transformers as Support Vector Machines",
   arXiv:2308.16898 (v1), https://arxiv.org/abs/2308.16898. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16898.Defs
public import Papers.arxiv_2308_16898.GradientSmoothness
public import Papers.arxiv_2308_16898.LocalConeBounds

/-!
# Local Directional Correlation and Local Convergence of Gradient Descent

Formalization under standard Lean axioms of the local directional gradient correlation inequality
(Lemma 14) and local directional convergence of gradient descent to locally-optimal attention SVM
solutions (Theorem 5) from Davoud Ataee Tarzanagh, Yingcong Li, Christos Thrampoulidis, and Samet
Oymak, *"Transformers as Support Vector Machines"* (`arXiv:2308.16898v1`).

## Main declarations

- **Local directional correlation**: `lem_local_corr`, `lem_local_cond_and_corr`.
- **Local gradient descent convergence**: `thm_local_gd`.

## Source correspondence

- `sections/sa-local-gd.tex`: Theorem 5 (`\label{thm:local:gd}`:
  `thm_local_gd`).
- `supp/proof_convergence.tex`:
  - Lemma 14 (`\label{lem:local:corr}`: `lem_local_corr`, `lem_local_cond_and_corr`).
  - Proof of Theorem 5 (`supp/proof_convergence.tex:1462-1612`: `thm_local_gd`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_16898

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

section LocalHelpers

variable {d : ℕ}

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

private lemma exists_ne_token {T : ℕ} (hT : 1 < T) (t₀ : Fin T) : ∃ t : Fin T, t ≠ t₀ := by
  by_cases h0 : (⟨0, Nat.zero_lt_of_lt hT⟩ : Fin T) = t₀
  · exact ⟨⟨1, hT⟩, fun h1 ↦ by
      have : (0 : ℕ) = 1 := congrArg Fin.val (h0.trans h1.symm); omega⟩
  · exact ⟨⟨0, Nat.zero_lt_of_lt hT⟩, h0⟩

end LocalHelpers

/-! ### 3. Local Gradient Directional Correlation (Lemma 14) -/

section LocalGradientCorrelation

variable {n T d : ℕ}

private lemma continuous_finset_inf' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs fun i ↦ f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x ↦ (insert a t).inf' hs fun i ↦ f i x) =
          fun x ↦ min (f a x) (t.inf' ht fun i ↦ f i x) := funext fun _ ↦ Finset.inf'_insert ht _
      rw [heq]; exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst ht0; simpa using hf a (Finset.mem_singleton_self a)

private lemma exists_margin_deficit_of_norm_sub_ge (hn : 0 < n) (hT : 1 < T)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ} (hsvm : IsAttSVM X z α W_mm)
    {μ ε : ℝ} (hμ : μ ∈ Set.Ioc (0 : ℝ) (localConeMu X z α W_mm)) (hε : 0 < ε) :
    ∃ ν > 0, ∀ U ∈ localCorrSphere W_mm μ, ‖U‖ = ‖W_mm‖ → ε ≤ ‖U - W_mm‖ →
      ∃ i : Fin n, ∃ t ∈ neighborTokens X z α W_mm i,
        (X i (α i) - X i t) ⬝ᵥ (U *ᵥ z i) ≤ 1 - 2 * ν := by
  classical
  have hW_pos : 0 < ‖W_mm‖ := hsvm.1.norm_pos hn hT
  let K : Set (Matrix (Fin d) (Fin d) ℝ) :=
    {U | U ∈ localCorrSphere W_mm μ ∧ ‖U‖ = ‖W_mm‖ ∧ ε ≤ ‖U - W_mm‖}
  have hK_eq : K = {U | (1 - μ) * ‖W_mm‖ ^ 2 ≤ ⟪U, W_mm⟫_ℝ} ∩
      {U | ‖U‖ = ‖W_mm‖} ∩ {U | ε ≤ ‖U - W_mm‖} := by
    ext U; simp only [K, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_localCorrSphere_iff]
    refine ⟨fun ⟨⟨_, hc⟩, hnU, hd⟩ ↦ ⟨⟨?_, hnU⟩, hd⟩, fun ⟨⟨hi, hnU⟩, hd⟩ ↦
      ⟨⟨norm_pos_iff.mp (hnU.symm ▸ hW_pos), ?_⟩, hnU, hd⟩⟩
    · rw [hnU, frob_inner_smul_left, frob_inner_smul_right] at hc
      have hm := mul_le_mul_of_nonneg_left hc (sq_nonneg ‖W_mm‖)
      have h1 : ‖W_mm‖ ^ 2 * (‖W_mm‖⁻¹ * (‖W_mm‖⁻¹ * ⟪U, W_mm⟫_ℝ)) = ⟪U, W_mm⟫_ℝ := by
        field_simp [hW_pos.ne']
      linarith
    · rw [hnU, frob_inner_smul_left, frob_inner_smul_right]
      have hm := div_le_div_of_nonneg_right hi (sq_nonneg ‖W_mm‖)
      have h1 : (1 - μ) * ‖W_mm‖ ^ 2 / ‖W_mm‖ ^ 2 = 1 - μ := by field_simp [hW_pos.ne']
      have h2 : ⟪U, W_mm⟫_ℝ / ‖W_mm‖ ^ 2 = ‖W_mm‖⁻¹ * (‖W_mm‖⁻¹ * ⟪U, W_mm⟫_ℝ) := by
        field_simp [hW_pos.ne']
      linarith
  have hK_closed : IsClosed K := by
    rw [hK_eq]
    exact ((isClosed_le continuous_const (continuous_id.inner continuous_const)).inter
      (isClosed_eq continuous_norm continuous_const)).inter
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hK_compact : IsCompact K := IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : Matrix (Fin d) (Fin d) ℝ) ‖W_mm‖) hK_closed
    (fun U hU ↦ by simp only [Metric.mem_closedBall, dist_zero_right, hU.2.1, le_rfl])
  by_cases hKne : K.Nonempty
  · let P : Finset (Fin n × Fin T) := Finset.univ.filter fun p ↦ p.2 ≠ α p.1
    obtain ⟨t₀, ht₀⟩ := exists_ne_token hT (α ⟨0, hn⟩)
    have hP : P.Nonempty := ⟨(⟨0, hn⟩, t₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩⟩
    let φ : Matrix (Fin d) (Fin d) ℝ → ℝ := fun U ↦
      P.inf' hP fun p ↦ (X p.1 (α p.1) - X p.1 p.2) ⬝ᵥ (U *ᵥ z p.1)
    have hφ_cont : Continuous φ := continuous_finset_inf' P hP _ fun p _ ↦ by
      have heq : (fun U : Matrix (Fin d) (Fin d) ℝ ↦
          (X p.1 (α p.1) - X p.1 p.2) ⬝ᵥ (U *ᵥ z p.1)) =
          fun U ↦ ⟪Matrix.vecMulVec (X p.1 (α p.1) - X p.1 p.2) (z p.1), U⟫_ℝ :=
        funext fun U ↦ dotProduct_mulVec_eq_frobenius_inner _ U _
      rw [heq]; exact continuous_const.inner continuous_id
    obtain ⟨U_max, hUm, hU_max⟩ := hK_compact.exists_isMaxOn hKne hφ_cont.continuousOn
    have hlt : φ U_max < 1 := by
      by_contra hge; push Not at hge
      have hsep_m : SeparatesTokens X z α U_max := fun i t ht ↦ hge.trans
        (Finset.inf'_le (f := fun p : Fin n × Fin T ↦
          (X p.1 (α p.1) - X p.1 p.2) ⬝ᵥ (U_max *ᵥ z p.1))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, t), ht⟩))
      have heq := IsAttSVM.unique ⟨hsep_m, fun W' hW' ↦ hUm.2.1.trans_le (hsvm.2 W' hW')⟩ hsvm
      have hd := hUm.2.2; rw [heq, sub_self, norm_zero] at hd; linarith
    refine ⟨(1 - φ U_max) / 2, by linarith, fun U hU hnorm hdist ↦ ?_⟩
    obtain ⟨p, hp, hp_eq⟩ := Finset.exists_mem_eq_inf' hP
      fun p ↦ (X p.1 (α p.1) - X p.1 p.2) ⬝ᵥ (U *ᵥ z p.1)
    have hp_le : (X p.1 (α p.1) - X p.1 p.2) ⬝ᵥ (U *ᵥ z p.1) ≤ 1 - 2 * ((1 - φ U_max) / 2) := by
      have hm := hU_max ⟨hU, hnorm, hdist⟩; change P.inf' hP _ ≤ φ U_max at hm; linarith [hp_eq]
    have hp_nei : p.2 ∈ neighborTokens X z α W_mm p.1 := by
      by_contra hnot
      linarith [(localCorrSphere_margin_bounds hn hT hsvm.1 hμ hU hnorm).2.1
        p.1 p.2 (Finset.mem_filter.mp hp).2 hnot, localMarginGap_pos hsvm.1]
    exact ⟨p.1, p.2, hp_nei, hp_le⟩
  · exact ⟨1 / 2, by norm_num, fun U hU hnorm hdist ↦ absurd ⟨U, hU, hnorm, hdist⟩ hKne⟩

private lemma local_corr_scenario_two (hn : 0 < n) (hT : 1 < T)
    {v : Fin d → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} {α : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hloc : IsLocallyOptimalIndices v Y X z α W_mm)
    {μ c_min c_max γ_min Γ π' ν : ℝ} (hμ : μ ∈ Set.Ioc (0 : ℝ) (localConeMu X z α W_mm))
    (hc_min : 0 < c_min) (hc_le : c_min ≤ c_max) (hγ_min : 0 < γ_min) (hγ_le : γ_min ≤ Γ)
    (hγ_nei : ∀ i t, t ∈ neighborTokens X z α W_mm i →
      γ_min ≤ tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i t))
    (hscore : ∀ i t τ, |tokenScore v (Y i) (X i t) - tokenScore v (Y i) (X i τ)| ≤ Γ)
    (hπ' : 0 < π') (hν : 0 < ν) :
    ∃ R₂ > 0, ∀ W ∈ localCorrCone W_mm μ R₂,
      (∃ i : Fin n, ∃ t ∈ neighborTokens X z α W_mm i,
        (X i (α i) - X i t) ⬝ᵥ ((‖W_mm‖ • (‖W‖⁻¹ • W)) *ᵥ z i) ≤ 1 - 2 * ν) →
      ∀ w : Fin n → ℝ, (∀ i, c_min ≤ w i ∧ w i ≤ c_max) →
      ∑ i : Fin n, w i * (∑ t ∈ neighborTokens X z α W_mm i,
        ((X i (α i) - X i t) ⬝ᵥ ((‖W_mm‖ • (‖W‖⁻¹ • W)) *ᵥ z i) - (1 + π' / 2)) *
          attnProbs (X i) W (z i) t *
          (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i t))) ≤ 0 := by
  classical
  set Θ := 1 / ‖W_mm‖
  have hT_pos : 0 < T := Nat.zero_lt_of_lt hT
  have hW_mm_pos : 0 < ‖W_mm‖ := hloc.1.1.norm_pos hn hT
  have hΘ_pos : 0 < Θ := by positivity
  have hc_max : 0 < c_max := hc_min.trans_le hc_le; have hΓ : 0 < Γ := hγ_min.trans_le hγ_le
  obtain ⟨Ra, hRa⟩ := exists_exp_mul_le (a := Θ * ν) (b := π' * γ_min / 4)
    (B := (3 / 2 : ℝ) * Γ * (T : ℝ)) (mul_pos hΘ_pos hν) (by positivity)
  obtain ⟨Rb, hRb⟩ := exists_exp_mul_le (a := Θ * (2 * ν + π' / 2))
    (b := c_min * (π' * γ_min / (4 * (T : ℝ))))
    (B := (n : ℝ) * c_max * ((1 / 2 : ℝ) * Γ * (T : ℝ))) (by positivity) (by positivity)
  let R₂ : ℝ := max (max Ra Rb) 1
  have hR₂_pos : 0 < R₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨R₂, hR₂_pos, fun W hW hdef w hw ↦ ?_⟩
  obtain ⟨hW_pos, hR_bar_ge, hW_bar_norm, hW_bar_mem, hW_eq⟩ :=
    scaled_mem_localCorrSphere hW_mm_pos hR₂_pos hW
  set W_bar := ‖W_mm‖ • (‖W‖⁻¹ • W); set R_bar := ‖W‖ * Θ
  have hR_bar_pos : 0 < R_bar := by positivity
  have hgap_scale (i : Fin n) (t : Fin T) : X i (α i) ⬝ᵥ (W *ᵥ z i) - X i t ⬝ᵥ (W *ᵥ z i) =
      R_bar * ((X i (α i) - X i t) ⬝ᵥ (W_bar *ᵥ z i)) := by
    rw [hW_eq, ← sub_dotProduct, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  obtain ⟨hnei, _, hall⟩ := localCorrSphere_margin_bounds hn hT hloc.1.1 hμ hW_bar_mem hW_bar_norm
  let D : Fin n → ℝ := fun i ↦ ∑ t ∈ neighborTokens X z α W_mm i,
    ((X i (α i) - X i t) ⬝ᵥ (W_bar *ᵥ z i) - (1 + π' / 2)) * attnProbs (X i) W (z i) t *
      (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i t))
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦
    ∃ t ∈ neighborTokens X z α W_mm i, (X i (α i) - X i t) ⬝ᵥ (W_bar *ᵥ z i) ≤ 1 - 2 * ν
  obtain ⟨i_star, t_star, ht_star, hdef_star⟩ := hdef
  have hi_star_mem : i_star ∈ I :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t_star, ht_star, hdef_star⟩⟩
  have hD_upper (i : Fin n) :
      D i ≤ (1 / 2 : ℝ) * Γ * (T : ℝ) * Real.exp (-R_bar * (1 + π' / 2)) := by
    calc D i ≤ ∑ _t ∈ neighborTokens X z α W_mm i,
            (1 / 2 : ℝ) * Γ * Real.exp (-R_bar * (1 + π' / 2)) := Finset.sum_le_sum fun t ht ↦ by
          have hγ_nn := (hγ_min.trans_le (hγ_nei i t ht)).le
          have hs_nn := attnProbs_nonneg (X i) W (z i) t
          by_cases hgt : 1 + π' / 2 ≤ (X i (α i) - X i t) ⬝ᵥ (W_bar *ᵥ z i)
          · have hs_le : attnProbs (X i) W (z i) t ≤ Real.exp (-R_bar * (1 + π' / 2)) :=
              (attnProbs_le_exp_neg_gap (X i) W (z i) (α i) t).trans
                (Real.exp_le_exp.mpr (by rw [hgap_scale i t]; nlinarith))
            have h1 := mul_le_mul (show (X i (α i) - X i t) ⬝ᵥ (W_bar *ᵥ z i) - (1 + π' / 2) ≤
              1 / 2 by linarith [(hnei i t ht).2.1]) hs_le hs_nn (by norm_num)
            have h2 := mul_le_mul h1 ((le_abs_self _).trans (hscore i (α i) t)) hγ_nn
              (by positivity)
            linarith
          · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith)
              hs_nn) hγ_nn).trans (by positivity)
      _ ≤ (T : ℝ) * ((1 / 2 : ℝ) * Γ * Real.exp (-R_bar * (1 + π' / 2))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin T))
            (by positivity)
      _ = (1 / 2 : ℝ) * Γ * (T : ℝ) * Real.exp (-R_bar * (1 + π' / 2)) := by ring
  have hD_I (i : Fin n) (hi : i ∈ I) :
      D i ≤ -(π' * γ_min / 4) * ∑ t ∈ neighborTokens X z α W_mm i, attnProbs (X i) W (z i) t := by
    obtain ⟨t_i, ht_i, hgap_i⟩ := (Finset.mem_filter.mp hi).2
    set T_i := neighborTokens X z α W_mm i
    set N_i := T_i.filter fun t ↦ (X i (α i) - X i t) ⬝ᵥ (W_bar *ᵥ z i) ≤ 1 - ν
    set S_i := ∑ t ∈ T_i, attnProbs (X i) W (z i) t
    have hS_i_nn : 0 ≤ S_i := Finset.sum_nonneg fun _ _ ↦ attnProbs_nonneg _ _ _ _
    have hrest_s : ∑ t ∈ T_i \ N_i, attnProbs (X i) W (z i) t ≤
        (T : ℝ) * Real.exp (-R_bar * ν) * S_i := by
      calc _ ≤ ∑ _t ∈ T_i \ N_i, Real.exp (-R_bar * ν) * S_i := Finset.sum_le_sum fun t ht ↦ by
            obtain ⟨ht_T, ht_notN⟩ := Finset.mem_sdiff.mp ht
            have ht_gt : 1 - ν < (X i (α i) - X i t) ⬝ᵥ (W_bar *ᵥ z i) :=
              not_le.mp fun hle ↦ ht_notN (Finset.mem_filter.mpr ⟨ht_T, hle⟩)
            rw [attnProbs_eq_exp_mul (X i) W (z i) t t_i]
            exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hgap_scale i t, hgap_scale i t_i]))
              (Finset.single_le_sum (f := attnProbs (X i) W (z i))
                (fun _ _ ↦ attnProbs_nonneg _ _ _ _) ht_i)
              (attnProbs_nonneg _ _ _ _) (Real.exp_pos _).le
        _ ≤ (T : ℝ) * (Real.exp (-R_bar * ν) * S_i) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin T))
              (by positivity)
        _ = (T : ℝ) * Real.exp (-R_bar * ν) * S_i := by ring
    have hN_sub : N_i ⊆ T_i := Finset.filter_subset _ _
    have hpart1 : ∑ t ∈ N_i, ((X i (α i) - X i t) ⬝ᵥ (W_bar *ᵥ z i)) * attnProbs (X i) W (z i) t *
          (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i t)) ≤
        ∑ t ∈ T_i, attnProbs (X i) W (z i) t *
          (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i t)) :=
      (Finset.sum_le_sum fun t ht ↦ by
        have hle1 : (X i (α i) - X i t) ⬝ᵥ (W_bar *ᵥ z i) ≤ 1 := by
          linarith [(Finset.mem_filter.mp ht).2]
        have hm := mul_le_mul_of_nonneg_right hle1 (mul_nonneg (attnProbs_nonneg (X i) W (z i) t)
          (hγ_min.trans_le (hγ_nei i t (hN_sub ht))).le)
        linarith).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hN_sub fun t ht _ ↦
        mul_nonneg (attnProbs_nonneg _ _ _ _) (hγ_min.trans_le (hγ_nei i t ht)).le)
    have hpart2 : ∑ t ∈ T_i \ N_i, ((X i (α i) - X i t) ⬝ᵥ (W_bar *ᵥ z i)) *
          attnProbs (X i) W (z i) t *
          (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i t)) ≤
        ((3 / 2 : ℝ) * Γ * (T : ℝ) * Real.exp (-R_bar * ν)) * S_i := by
      calc _ ≤ ∑ t ∈ T_i \ N_i, ((3 / 2 : ℝ) * Γ) * attnProbs (X i) W (z i) t :=
            Finset.sum_le_sum fun t ht ↦ by
              have ht_T := (Finset.mem_sdiff.mp ht).1
              have h3 := mul_le_mul (hnei i t ht_T).2.1 ((le_abs_self _).trans (hscore i (α i) t))
                (hγ_min.trans_le (hγ_nei i t ht_T)).le (by norm_num)
              have h4 := mul_le_mul_of_nonneg_right h3 (attnProbs_nonneg (X i) W (z i) t)
              linarith
        _ = ((3 / 2 : ℝ) * Γ) * ∑ t ∈ T_i \ N_i, attnProbs (X i) W (z i) t :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((3 / 2 : ℝ) * Γ) * ((T : ℝ) * Real.exp (-R_bar * ν) * S_i) :=
            mul_le_mul_of_nonneg_left hrest_s (by positivity)
        _ = ((3 / 2 : ℝ) * Γ * (T : ℝ) * Real.exp (-R_bar * ν)) * S_i := by ring
    have hD_split : D i = (∑ t ∈ T_i, ((X i (α i) - X i t) ⬝ᵥ (W_bar *ᵥ z i)) *
          attnProbs (X i) W (z i) t *
            (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i t))) -
        (1 + π' / 2) * ∑ t ∈ T_i, attnProbs (X i) W (z i) t *
            (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i t)) := by
      simp only [D, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hscore_lo : γ_min * S_i ≤ ∑ t ∈ T_i, attnProbs (X i) W (z i) t *
        (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i t)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t ht ↦ by
        nlinarith [attnProbs_nonneg (X i) W (z i) t, hγ_nei i t ht]
    have hRa_b : (3 / 2 : ℝ) * Γ * (T : ℝ) * Real.exp (-R_bar * ν) ≤ π' * γ_min / 4 :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)).trans
        (hRa R₂ ((le_max_left _ _).trans (le_max_left _ _)))
    have hsum_split : ∑ t ∈ T_i, ((X i (α i) - X i t) ⬝ᵥ (W_bar *ᵥ z i)) *
          attnProbs (X i) W (z i) t *
            (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i t)) =
        (∑ t ∈ T_i \ N_i, _) + (∑ t ∈ N_i, _) := (Finset.sum_sdiff hN_sub).symm
    rw [hD_split, hsum_split]; nlinarith
  have hS_star : (1 / (T : ℝ)) * Real.exp (-R_bar * (1 - 2 * ν)) ≤
      ∑ t ∈ neighborTokens X z α W_mm i_star, attnProbs (X i_star) W (z i_star) t := by
    have hmax (j : Fin T) :
        X i_star j ⬝ᵥ (W *ᵥ z i_star) ≤ X i_star (α i_star) ⬝ᵥ (W *ᵥ z i_star) := by
      by_cases hj : j = α i_star
      · rw [hj]
      · have : 0 ≤ X i_star (α i_star) ⬝ᵥ (W *ᵥ z i_star) - X i_star j ⬝ᵥ (W *ᵥ z i_star) := by
          rw [hgap_scale i_star j]; nlinarith [hall i_star j hj]
        linarith
    have hexp := Real.exp_le_exp.mpr (by rw [hgap_scale i_star t_star]; nlinarith :
      -R_bar * (1 - 2 * ν) ≤ -(X i_star (α i_star) ⬝ᵥ (W *ᵥ z i_star) -
        X i_star t_star ⬝ᵥ (W *ᵥ z i_star)))
    exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans
      ((attnProbs_ge_inv_card_mul_exp_neg_gap hT_pos
        (X i_star) W (z i_star) (α i_star) t_star hmax).trans
      (Finset.single_le_sum (f := attnProbs (X i_star) W (z i_star))
        (fun _ _ ↦ attnProbs_nonneg _ _ _ _) ht_star))
  have hsum_I : ∑ i ∈ I, w i * D i ≤
      -c_min * (π' * γ_min / (4 * (T : ℝ))) * Real.exp (-R_bar * (1 - 2 * ν)) := by
    have hsingle : ∑ i ∈ I, w i * D i ≤ w i_star * D i_star := by
      rw [← Finset.add_sum_erase I (fun i ↦ w i * D i) hi_star_mem]
      have hrest : ∑ i ∈ I.erase i_star, w i * D i ≤ 0 := Finset.sum_nonpos fun i hi ↦
        mul_nonpos_of_nonneg_of_nonpos (hc_min.le.trans (hw i).1)
          ((hD_I i (Finset.mem_of_mem_erase hi)).trans (mul_nonpos_of_nonpos_of_nonneg
            (by linarith [mul_pos hπ' hγ_min])
            (Finset.sum_nonneg fun _ _ ↦ attnProbs_nonneg _ _ _ _)))
      linarith
    have hD_star : D i_star ≤ -(π' * γ_min / (4 * (T : ℝ))) * Real.exp (-R_bar * (1 - 2 * ν)) :=
      ((hD_I i_star hi_star_mem).trans (mul_le_mul_of_nonpos_left hS_star
        (by linarith [mul_pos hπ' hγ_min]))).trans_eq (by ring)
    have hD_neg : D i_star ≤ 0 := hD_star.trans (by
      have : 0 < (π' * γ_min / (4 * (T : ℝ))) * Real.exp (-R_bar * (1 - 2 * ν)) := by positivity
      linarith)
    exact hsingle.trans (((mul_le_mul_of_nonpos_right (hw i_star).1 hD_neg).trans
      (mul_le_mul_of_nonneg_left hD_star hc_min.le)).trans_eq (by ring))
  have hsum_compl : ∑ i ∈ Finset.univ \ I, w i * D i ≤
      (n : ℝ) * c_max * ((1 / 2 : ℝ) * Γ * (T : ℝ)) * Real.exp (-R_bar * (1 + π' / 2)) := by
    calc _ ≤ ∑ _i ∈ Finset.univ \ I,
            c_max * ((1 / 2 : ℝ) * Γ * (T : ℝ) * Real.exp (-R_bar * (1 + π' / 2))) :=
          Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_left (hD_upper i)
            (hc_min.le.trans (hw i).1)).trans (mul_le_mul_of_nonneg_right (hw i).2 (by positivity))
      _ ≤ (n : ℝ) * (c_max * ((1 / 2 : ℝ) * Γ * (T : ℝ) * Real.exp (-R_bar * (1 + π' / 2)))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
            (by positivity)
      _ = (n : ℝ) * c_max * ((1 / 2 : ℝ) * Γ * (T : ℝ)) *
            Real.exp (-R_bar * (1 + π' / 2)) := by ring
  have hRb_b : (n : ℝ) * c_max * ((1 / 2 : ℝ) * Γ * (T : ℝ)) *
      Real.exp (-R_bar * (2 * ν + π' / 2)) ≤ c_min * (π' * γ_min / (4 * (T : ℝ))) :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)).trans
      (hRb R₂ ((le_max_right _ _).trans (le_max_left _ _)))
  have hcomp : (n : ℝ) * c_max * ((1 / 2 : ℝ) * Γ * (T : ℝ)) * Real.exp (-R_bar * (1 + π' / 2)) ≤
      c_min * (π' * γ_min / (4 * (T : ℝ))) * Real.exp (-R_bar * (1 - 2 * ν)) := by
    rw [show Real.exp (-R_bar * (1 + π' / 2)) =
        Real.exp (-R_bar * (2 * ν + π' / 2)) * Real.exp (-R_bar * (1 - 2 * ν)) by
      rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hRb_b (Real.exp_pos _).le
  rw [← Finset.sum_sdiff (Finset.subset_univ I)]; linarith

/-- Local directional gradient correlation inequality (Lemma 14) for any
`μ ∈ Set.Ioc 0 (localConeMu X z α W_mm)`, threshold `R_μ`, and tolerance `π > 0`. -/
theorem lem_local_corr (hn : 0 < n) (hT : 1 < T)
    {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hloc : IsLocallyOptimalIndices v Y X z α W_mm)
    {μ : ℝ} (hμ : μ ∈ Set.Ioc (0 : ℝ) (localConeMu X z α W_mm))
    (R_μ : ℝ) {π : ℝ} (hπ : 0 < π) :
    ∃ R_π ≥ R_μ, 0 < R_π ∧ ∀ W ∈ localCorrCone W_mm μ R_π,
      (1 + π) * ⟪gradient (empRiskW ℓ v Y X z) W, ‖W_mm‖⁻¹ • W_mm⟫_ℝ ≤
        ⟪gradient (empRiskW ℓ v Y X z) W, ‖W‖⁻¹ • W⟫_ℝ := by
  classical
  set A := tokenLogitBound X z W_mm
  have hW_mm_ne : W_mm ≠ 0 := hloc.1.1.ne_zero hn hT
  have hW_mm_pos : 0 < ‖W_mm‖ := norm_pos_iff.mpr hW_mm_ne
  have hA_pos : 0 < A := lt_of_lt_of_le (by norm_num) (half_le_tokenLogitBound hn hT hloc.1.1)
  obtain ⟨c_min, c_max, hc_min, hc_le, hderiv⟩ := exists_deriv_bounds hℓ v Y X
  obtain ⟨γ_min, Γ, hγ_min, hγ_le, hγ_nei, hscore⟩ := exists_score_gap_bounds hn hT hloc
  have hc_max : 0 < c_max := hc_min.trans_le hc_le; have hΓ : 0 < Γ := hγ_min.trans_le hγ_le
  set π' : ℝ := min π 1
  have hπ'_pos : 0 < π' := lt_min hπ zero_lt_one
  have hπ'_le_one : π' ≤ 1 := min_le_right _ _; have hπ'_le_π : π' ≤ π := min_le_left _ _
  obtain ⟨R_cond, _, _, _, _, _, hcond⟩ := lem_local_cond_of_le hn hT hℓ hloc hμ
  obtain ⟨R_err, _, herr⟩ := localCone_err_domination hn hT hloc.1 hμ
    (K_err := c_max * 6 * Γ * A) (target := (π' / 2) * c_min * γ_min)
    (by positivity) (by positivity)
  let ε : ℝ := π' * ‖W_mm‖ / (4 * A)
  obtain ⟨ν, hν_pos, hdeficit⟩ :=
    exists_margin_deficit_of_norm_sub_ge hn hT hloc.1 hμ (by positivity : 0 < ε)
  obtain ⟨R₂, hR₂_pos, hsc2⟩ := local_corr_scenario_two hn hT hloc hμ
    hc_min hc_le hγ_min hγ_le hγ_nei hscore hπ'_pos hν_pos
  let R_π : ℝ := max (max (max R_μ R_cond) R_err) R₂
  have hR_pos : 0 < R_π := hR₂_pos.trans_le (le_max_right _ _)
  refine ⟨R_π, (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)), hR_pos,
    fun W hW ↦ ?_⟩
  have hW_sub {R' : ℝ} (hR' : R' ≤ R_π) : W ∈ localCorrCone W_mm μ R' :=
    ⟨((mem_localCorrCone_iff W_mm W μ R_π).mp hW).1,
      hR'.trans ((mem_localCorrCone_iff W_mm W μ R_π).mp hW).2⟩
  obtain ⟨_, _, hW_bar_norm, hW_bar_mem, _⟩ := scaled_mem_localCorrSphere hW_mm_pos hR_pos hW
  set W_bar := ‖W_mm‖ • (‖W‖⁻¹ • W)
  have hneg_Wmm_nn : 0 ≤ -⟪gradient (empRiskW ℓ v Y X z) W, W_mm⟫_ℝ := by
    have hs := (hcond W (hW_sub ((le_max_right _ _).trans ((le_max_left _ _).trans
      (le_max_left _ _))))).2.2 W_mm (self_mem_localCorrSphere hW_mm_ne hμ.1.le) rfl
    linarith [hs.1, hs.2.2.1]
  let w_i : Fin n → ℝ := fun i ↦ -deriv ℓ (tokenScore v (Y i) (attnOutput (X i) W (z i)))
  have hw (i : Fin n) : c_min ≤ w_i i ∧ w_i i ≤ c_max :=
    hderiv _ (abs_le.mp (abs_tokenScore_attnOutput_le_tokenScoreBound v Y X z i W))
  let M : Matrix (Fin d) (Fin d) ℝ → ℝ := fun V ↦ ∑ i : Fin n, w_i i *
    ∑ t ∈ neighborTokens X z α W_mm i, ((X i (α i) - X i t) ⬝ᵥ (V *ᵥ z i)) *
      attnProbs (X i) W (z i) t * (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i t))
  let E : ℝ := ∑ i : Fin n, w_i i * (2 * Γ * A * ((1 - attnProbs (X i) W (z i) (α i)) ^ 2 +
    ∑ τ ∈ (Finset.univ.erase (α i)) \ neighborTokens X z α W_mm i, attnProbs (X i) W (z i) τ))
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc_min.le.trans (hw i).1)
    (mul_nonneg (by positivity) (add_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ attnProbs_nonneg _ _ _ _)))
  have hM_Wmm : M W_mm = ∑ i : Fin n, w_i i * ∑ t ∈ neighborTokens X z α W_mm i,
      attnProbs (X i) W (z i) t * (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i t)) :=
    Finset.sum_congr rfl fun i _ ↦ congrArg (w_i i * ·) (Finset.sum_congr rfl fun t ht ↦ by
      rw [((mem_neighborTokens_iff X z α W_mm i t).mp ht).2, one_mul])
  obtain ⟨_, _, _, herr_ctrl⟩ := herr W (hW_sub ((le_max_right _ _).trans (le_max_left _ _)))
  have h3E_le : 3 * E ≤ (π' / 2) * M W_mm := by
    have hM_lo : c_min * γ_min * ∑ i : Fin n, ∑ t ∈ neighborTokens X z α W_mm i,
        attnProbs (X i) W (z i) t ≤ M W_mm := by
      rw [hM_Wmm, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hSi_nn : 0 ≤ ∑ t ∈ neighborTokens X z α W_mm i, attnProbs (X i) W (z i) t :=
        Finset.sum_nonneg fun _ _ ↦ attnProbs_nonneg _ _ _ _
      have hi : γ_min * ∑ t ∈ neighborTokens X z α W_mm i, attnProbs (X i) W (z i) t ≤
          ∑ t ∈ neighborTokens X z α W_mm i, attnProbs (X i) W (z i) t *
            (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i t)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t ht ↦ by
          nlinarith [attnProbs_nonneg (X i) W (z i) t, hγ_nei i t ht]
      exact (le_of_eq (by ring)).trans
        (mul_le_mul (hw i).1 hi (by positivity) (hc_min.le.trans (hw i).1))
    have hE_up : 3 * E ≤ c_max * 6 * Γ * A *
        ((∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i)) ^ 2) +
          ∑ i : Fin n, ∑ τ ∈ (Finset.univ.erase (α i)) \ neighborTokens X z α W_mm i,
            attnProbs (X i) W (z i) τ) := by
      have h1 : E ≤ c_max * 2 * Γ * A * ((∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i)) ^ 2) +
          ∑ i : Fin n, ∑ τ ∈ (Finset.univ.erase (α i)) \ neighborTokens X z α W_mm i,
            attnProbs (X i) W (z i) τ) :=
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw i).2
          (mul_nonneg (by positivity) (add_nonneg (sq_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ attnProbs_nonneg _ _ _ _)))).trans_eq
        (by rw [← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      linarith
    calc 3 * E ≤ (π' / 2) * c_min * γ_min * ∑ i : Fin n, ∑ t ∈ neighborTokens X z α W_mm i,
          attnProbs (X i) W (z i) t := hE_up.trans herr_ctrl
      _ = (π' / 2) * (c_min * γ_min * ∑ i : Fin n, ∑ t ∈ neighborTokens X z α W_mm i,
          attnProbs (X i) W (z i) t) := by ring
      _ ≤ (π' / 2) * M W_mm := mul_le_mul_of_nonneg_left hM_lo (by positivity)
  have hM_comp : M W_bar ≤ (1 + π' / 2) * M W_mm := by
    suffices hle0 : ∑ i : Fin n, w_i i * ∑ t ∈ neighborTokens X z α W_mm i,
        ((X i (α i) - X i t) ⬝ᵥ (W_bar *ᵥ z i) - (1 + π' / 2)) * attnProbs (X i) W (z i) t *
          (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i t)) ≤ 0 by
      have hdiff : M W_bar - (1 + π' / 2) * M W_mm = ∑ i : Fin n, w_i i *
          ∑ t ∈ neighborTokens X z α W_mm i,
            ((X i (α i) - X i t) ⬝ᵥ (W_bar *ᵥ z i) - (1 + π' / 2)) * attnProbs (X i) W (z i) t *
              (tokenScore v (Y i) (X i (α i)) - tokenScore v (Y i) (X i t)) := by
        rw [hM_Wmm]; simp only [M, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    by_cases hclose : ‖W_bar - W_mm‖ ≤ ε
    · refine Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hc_min.le.trans (hw i).1)
        (Finset.sum_nonpos fun t ht ↦ ?_)
      have h1 := ((mem_neighborTokens_iff X z α W_mm i t).mp ht).2
      have h2a : ‖WithLp.toLp 2 (X i (α i))‖ * ‖WithLp.toLp 2 (z i)‖ ≤ A / ‖W_mm‖ :=
        (le_div_iff₀ hW_mm_pos).mpr (le_tokenLogitBound X z W_mm i (α i))
      have h2b : ‖WithLp.toLp 2 (X i t)‖ * ‖WithLp.toLp 2 (z i)‖ ≤ A / ‖W_mm‖ :=
        (le_div_iff₀ hW_mm_pos).mpr (le_tokenLogitBound X z W_mm i t)
      have hba := ((abs_dotProduct_mulVec_le (X i (α i)) (z i) (W_bar - W_mm)).trans
        (mul_le_mul_of_nonneg_right h2a (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left hclose (by positivity))
      have hbt := ((abs_dotProduct_mulVec_le (X i t) (z i) (W_bar - W_mm)).trans
        (mul_le_mul_of_nonneg_right h2b (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left hclose (by positivity))
      have hdiff_le : |(X i (α i) - X i t) ⬝ᵥ ((W_bar - W_mm) *ᵥ z i)| ≤ π' / 2 := by
        rw [sub_dotProduct]
        calc _ ≤ (A / ‖W_mm‖) * ε + (A / ‖W_mm‖) * ε := (abs_sub _ _).trans (add_le_add hba hbt)
          _ = π' / 2 := by simp only [ε]; field_simp [hW_mm_pos.ne', hA_pos.ne']; ring
      have hsp : (X i (α i) - X i t) ⬝ᵥ (W_bar *ᵥ z i) =
          (X i (α i) - X i t) ⬝ᵥ (W_mm *ᵥ z i) +
            (X i (α i) - X i t) ⬝ᵥ ((W_bar - W_mm) *ᵥ z i) := by
        rw [Matrix.sub_mulVec, dotProduct_sub]; ring
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (by linarith [(abs_le.mp hdiff_le).2]) (attnProbs_nonneg _ _ _ _))
        (hγ_min.trans_le (hγ_nei i t ht)).le
    · exact hsc2 W (hW_sub (le_max_right _ _))
        (hdeficit W_bar hW_bar_mem hW_bar_norm (le_of_not_ge hclose)) w_i hw
  have hmain_π' : -⟪gradient (empRiskW ℓ v Y X z) W, W_bar⟫_ℝ ≤
      (1 + π') * (-⟪gradient (empRiskW ℓ v Y X z) W, W_mm⟫_ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have ha1 : (n : ℝ) * (-⟪gradient (empRiskW ℓ v Y X z) W, W_bar⟫_ℝ) - M W_bar ≤ E :=
      (abs_le.mp (neg_inner_grad_sub_main_le hn hℓ (z := z) (α := α) (W_mm := W_mm)
        hscore W W_bar hW_bar_norm)).2
    have ha2 : -E ≤ (n : ℝ) * (-⟪gradient (empRiskW ℓ v Y X z) W, W_mm⟫_ℝ) - M W_mm :=
      (abs_le.mp (neg_inner_grad_sub_main_le hn hℓ (z := z) (α := α) (W_mm := W_mm)
        hscore W W_mm rfl)).1
    have h2 : (1 + π') * (M W_mm - E) ≤
        (1 + π') * ((n : ℝ) * (-⟪gradient (empRiskW ℓ v Y X z) W, W_mm⟫_ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : (2 + π') * E ≤ 3 * E := mul_le_mul_of_nonneg_right (by linarith) hE_nn
    exact le_of_mul_le_mul_left (by linarith :
      (n : ℝ) * (-⟪gradient (empRiskW ℓ v Y X z) W, W_bar⟫_ℝ) ≤
        (n : ℝ) * ((1 + π') * (-⟪gradient (empRiskW ℓ v Y X z) W, W_mm⟫_ℝ))) hn_pos
  have hmain_π := hmain_π'.trans
    (mul_le_mul_of_nonneg_right (show 1 + π' ≤ 1 + π by linarith) hneg_Wmm_nn)
  rw [show W_bar = ‖W_mm‖ • (‖W‖⁻¹ • W) from rfl, frob_inner_smul_right] at hmain_π
  have hW_mm_sc : ⟪gradient (empRiskW ℓ v Y X z) W, W_mm⟫_ℝ =
      ‖W_mm‖ * ⟪gradient (empRiskW ℓ v Y X z) W, ‖W_mm‖⁻¹ • W_mm⟫_ℝ := by
    rw [frob_inner_smul_right]; field_simp [hW_mm_pos.ne']
  rw [hW_mm_sc] at hmain_π
  have hdiv : -⟪gradient (empRiskW ℓ v Y X z) W, ‖W‖⁻¹ • W⟫_ℝ ≤
      (1 + π) * (-⟪gradient (empRiskW ℓ v Y X z) W, ‖W_mm‖⁻¹ • W_mm⟫_ℝ) :=
    le_of_mul_le_mul_left (by linarith) hW_mm_pos
  linarith

/-- Combined local gradient condition and directional correlation inequality (Lemmas 13 and 14)
sharing the same cone angle `μ ∈ (0, 1)` and radius threshold `R_μ > 0`. -/
theorem lem_local_cond_and_corr (hn : 0 < n) (hT : 1 < T)
    {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hloc : IsLocallyOptimalIndices v Y X z α W_mm) :
    ∃ μ ∈ Set.Ioo (0 : ℝ) 1, ∃ R_μ > 0, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ W ∈ localCorrCone W_mm μ R_μ,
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
              ‖gradient (empRiskW ℓ v Y X z) W‖⁻¹ • gradient (empRiskW ℓ v Y X z) W⟫_ℝ) ∧
      ∀ π > 0, ∃ R_π ≥ R_μ, ∀ W ∈ localCorrCone W_mm μ R_π,
        (1 + π) * ⟪gradient (empRiskW ℓ v Y X z) W, ‖W_mm‖⁻¹ • W_mm⟫_ℝ ≤
          ⟪gradient (empRiskW ℓ v Y X z) W, ‖W‖⁻¹ • W⟫_ℝ := by
  have hμ := localConeMu_mem_Ioo hn hT hloc.1.1
  obtain ⟨R_μ, hR_μ, C, c, hC, hc, hcond⟩ := lem_local_cond_of_le hn hT hℓ hloc ⟨hμ.1, le_rfl⟩
  refine ⟨localConeMu X z α W_mm, hμ, R_μ, hR_μ, C, c, hC, hc, hcond, fun π hπ ↦ ?_⟩
  obtain ⟨R_π, hR_ge, _, hcorr⟩ := lem_local_corr hn hT hℓ hloc ⟨hμ.1, le_rfl⟩ R_μ hπ
  exact ⟨R_π, hR_ge, hcorr⟩

end LocalGradientCorrelation

/-! ### 4. Local Convergence of Gradient Descent (Theorem 5) -/

section LocalGDConvergence

variable {n T d : ℕ}

private lemma isClosed_localCorrCone {W_mm : Matrix (Fin d) (Fin d) ℝ} (hW : W_mm ≠ 0)
    (μ : ℝ) {R : ℝ} (hR : 0 < R) : IsClosed (localCorrCone W_mm μ R) := by
  have hW_pos : 0 < ‖W_mm‖ := norm_pos_iff.mpr hW
  have heq : localCorrCone W_mm μ R =
      {W | R ≤ ‖W‖} ∩ {W | (1 - μ) * ‖W‖ * ‖W_mm‖ ≤ ⟪W, W_mm⟫_ℝ} := by
    ext W
    simp only [mem_localCorrCone_iff, mem_localCorrSphere_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨⟨_, hc⟩, hWR⟩ ↦ ⟨hWR, ?_⟩, fun ⟨hWR, hi⟩ ↦
      ⟨⟨norm_pos_iff.mp (hR.trans_le hWR), ?_⟩, hWR⟩⟩
    · have hp : 0 < ‖W‖ := hR.trans_le hWR
      rw [frob_inner_smul_left, frob_inner_smul_right] at hc
      have hm := mul_le_mul_of_nonneg_left hc (mul_nonneg hp.le hW_pos.le)
      have h1 : ‖W‖ * ‖W_mm‖ * (‖W‖⁻¹ * (‖W_mm‖⁻¹ * ⟪W, W_mm⟫_ℝ)) = ⟪W, W_mm⟫_ℝ := by
        field_simp [hp.ne', hW_pos.ne']
      linarith
    · have hp : 0 < ‖W‖ := hR.trans_le hWR
      rw [frob_inner_smul_left, frob_inner_smul_right]
      have hd := div_le_div_of_nonneg_right hi (mul_nonneg hp.le hW_pos.le)
      have h1 : (1 - μ) * ‖W‖ * ‖W_mm‖ / (‖W‖ * ‖W_mm‖) = 1 - μ := by
        field_simp [hp.ne', hW_pos.ne']
      have h2 : ⟪W, W_mm⟫_ℝ / (‖W‖ * ‖W_mm‖) = ‖W‖⁻¹ * (‖W_mm‖⁻¹ * ⟪W, W_mm⟫_ℝ) := by
        field_simp [hp.ne', hW_pos.ne']
      linarith
  rw [heq]
  exact (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le ((continuous_const.mul continuous_norm).mul continuous_const)
      (continuous_id.inner continuous_const))

private lemma localCorrCone_gd_step {W_mm W g : Matrix (Fin d) (Fin d) ℝ}
    {μ ε₀ η R : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hε₀_lt : ε₀ < μ) (hη : 0 < η) (hR : 1 / 2 ≤ R)
    (hW : W ∈ localCorrCone W_mm μ R) (hneg_W : ⟪g, W⟫_ℝ < 0)
    (hcorr_g : (1 - ε₀) * (-⟪g, ‖W‖⁻¹ • W⟫_ℝ) ≤ -⟪g, ‖W_mm‖⁻¹ • W_mm⟫_ℝ)
    (hstep_ctrl : η * (1 - μ) * ‖g‖ ^ 2 ≤ (μ - ε₀) * (-(1 - ε₀)⁻¹ * ⟪g, ‖W_mm‖⁻¹ • W_mm⟫_ℝ)) :
    W - η • g ∈ localCorrCone W_mm μ R := by
  have h1mε : 0 < 1 - ε₀ := by linarith [hμ.2]
  have h1mμ : 0 < 1 - μ := by linarith [hμ.2]
  have hW_ge : R ≤ ‖W‖ := ((mem_localCorrCone_iff W_mm W μ R).mp hW).2
  have hW_half : 1 / 2 ≤ ‖W‖ := hR.trans hW_ge
  have hW_pos : 0 < ‖W‖ := by linarith
  have hW_corr :=
    ((mem_localCorrSphere_iff W_mm W μ).mp ((mem_localCorrCone_iff W_mm W μ R).mp hW).1).2
  set W' := W - η • g
  have hW'_sq : ‖W'‖ ^ 2 = ‖W‖ ^ 2 - 2 * η * ⟪g, W⟫_ℝ + η ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη.le, frob_inner_smul_right,
      real_inner_comm W g]; ring
  have hnorm_ge : ‖W‖ ≤ ‖W'‖ :=
    le_of_sq_le_sq (by rw [hW'_sq]; nlinarith [sq_nonneg ‖g‖]) (norm_nonneg _)
  have hW'_pos : 0 < ‖W'‖ := hW_pos.trans_le hnorm_ge
  set ρ := -(1 - ε₀)⁻¹ * ⟪g, ‖W_mm‖⁻¹ • W_mm⟫_ℝ
  have hρ_eq : (1 - ε₀) * ρ = -⟪g, ‖W_mm‖⁻¹ • W_mm⟫_ℝ := by simp only [ρ]; field_simp [h1mε.ne']
  have hρ_ge : -⟪g, ‖W‖⁻¹ • W⟫_ℝ ≤ ρ := le_of_mul_le_mul_left (by linarith) h1mε
  have hrhs_lo : 1 - μ + (η / ‖W‖) * (1 - ε₀) * ρ ≤ ⟪‖W‖⁻¹ • W', ‖W_mm‖⁻¹ • W_mm⟫_ℝ := by
    have hlin : ⟪‖W‖⁻¹ • W', ‖W_mm‖⁻¹ • W_mm⟫_ℝ =
        ⟪‖W‖⁻¹ • W, ‖W_mm‖⁻¹ • W_mm⟫_ℝ - (η / ‖W‖) * ⟪g, ‖W_mm‖⁻¹ • W_mm⟫_ℝ := by
      simp only [W', smul_sub, inner_sub_left, smul_smul, frob_inner_smul_left]; ring
    have hmul_ρ : (η / ‖W‖) * (1 - ε₀) * ρ = -(η / ‖W‖ * ⟪g, ‖W_mm‖⁻¹ • W_mm⟫_ℝ) := by
      rw [mul_assoc, hρ_eq]; ring
    linarith
  have hratio_hi : ‖W'‖ / ‖W‖ ≤ 1 + (η / ‖W‖) * ρ + η ^ 2 * ‖g‖ ^ 2 / ‖W‖ := by
    have hdiv : ‖W'‖ / ‖W‖ ≤ (‖W'‖ ^ 2 + ‖W‖ ^ 2) / (2 * ‖W‖ ^ 2) := by
      have h1 := div_le_div_of_nonneg_right
        (show 2 * ‖W‖ * ‖W'‖ ≤ ‖W'‖ ^ 2 + ‖W‖ ^ 2 by nlinarith [sq_nonneg (‖W'‖ - ‖W‖)])
        (by positivity : 0 ≤ 2 * ‖W‖ ^ 2)
      have h2 : (2 * ‖W‖ * ‖W'‖) / (2 * ‖W‖ ^ 2) = ‖W'‖ / ‖W‖ := by field_simp [hW_pos.ne']
      linarith
    have hrew : (‖W'‖ ^ 2 + ‖W‖ ^ 2) / (2 * ‖W‖ ^ 2) =
        1 + (η / ‖W‖) * (-⟪g, ‖W‖⁻¹ • W⟫_ℝ) + η ^ 2 * ‖g‖ ^ 2 / (2 * ‖W‖ ^ 2) := by
      rw [hW'_sq, frob_inner_smul_right]; field_simp [hW_pos.ne']; ring
    have ht1 : (η / ‖W‖) * (-⟪g, ‖W‖⁻¹ • W⟫_ℝ) ≤ (η / ‖W‖) * ρ :=
      mul_le_mul_of_nonneg_left hρ_ge (by positivity)
    have ht2 : η ^ 2 * ‖g‖ ^ 2 / (2 * ‖W‖ ^ 2) ≤ η ^ 2 * ‖g‖ ^ 2 / ‖W‖ :=
      div_le_div_of_nonneg_left (by positivity) hW_pos (by nlinarith)
    linarith
  have hprod : (1 - μ) * (‖W'‖ / ‖W‖) ≤ ⟪‖W‖⁻¹ • W', ‖W_mm‖⁻¹ • W_mm⟫_ℝ := by
    have h1 := mul_le_mul_of_nonneg_left hratio_hi h1mμ.le
    have h2 : (1 - μ) * (1 + (η / ‖W‖) * ρ + η ^ 2 * ‖g‖ ^ 2 / ‖W‖) =
        1 - μ + (η / ‖W‖) * ((1 - μ) * ρ + η * (1 - μ) * ‖g‖ ^ 2) := by ring
    have h3 : (η / ‖W‖) * ((1 - μ) * ρ + η * (1 - μ) * ‖g‖ ^ 2) ≤
        (η / ‖W‖) * ((1 - μ) * ρ + (μ - ε₀) * ρ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : (η / ‖W‖) * ((1 - μ) * ρ + (μ - ε₀) * ρ) = (η / ‖W‖) * (1 - ε₀) * ρ := by ring
    linarith
  refine ⟨⟨norm_pos_iff.mp hW'_pos, ?_⟩, hW_ge.trans hnorm_ge⟩
  rw [show ⟪‖W'‖⁻¹ • W', ‖W_mm‖⁻¹ • W_mm⟫_ℝ = (‖W‖ / ‖W'‖) * ⟪‖W‖⁻¹ • W', ‖W_mm‖⁻¹ • W_mm⟫_ℝ by
    simp only [frob_inner_smul_left]; field_simp [hW_pos.ne', hW'_pos.ne']]
  have hm := mul_le_mul_of_nonneg_left hprod (show 0 ≤ ‖W‖ / ‖W'‖ by positivity)
  have hc : ‖W‖ / ‖W'‖ * ((1 - μ) * (‖W'‖ / ‖W‖)) = 1 - μ := by field_simp [hW_pos.ne', hW'_pos.ne']
  linarith

private lemma tendsto_norm_atTop_of_mem_localCorrCone {W_mm : Matrix (Fin d) (Fin d) ℝ} {μ R : ℝ}
    {G : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {Wseq : ℕ → Matrix (Fin d) (Fin d) ℝ} (hW_mm : W_mm ≠ 0) (hR : 0 < R) (hG_cont : Continuous G)
    (hG_ne : ∀ W ∈ localCorrCone W_mm μ R, G W ≠ 0) (hmem : ∀ k, Wseq k ∈ localCorrCone W_mm μ R)
    (hG_zero : Filter.Tendsto (fun k ↦ G (Wseq k)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ ‖Wseq k‖) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B; let B' : ℝ := max B R
  let K : Set (Matrix (Fin d) (Fin d) ℝ) := localCorrCone W_mm μ R ∩ {W | ‖W‖ ≤ B'}
  have hK_compact : IsCompact K := IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : Matrix (Fin d) (Fin d) ℝ) B')
    ((isClosed_localCorrCone hW_mm μ hR).inter (isClosed_le continuous_norm continuous_const))
    (fun W hW ↦ by simp only [Metric.mem_closedBall, dist_zero_right]; exact hW.2)
  by_cases hKne : K.Nonempty
  · obtain ⟨W_min, hWm, hW_min⟩ :=
      hK_compact.exists_isMinOn hKne (continuous_norm.comp hG_cont).continuousOn
    have hev := (tendsto_zero_iff_norm_tendsto_zero.mp hG_zero).eventually
      (gt_mem_nhds (norm_pos_iff.mpr (hG_ne W_min hWm.1)))
    refine hev.mono fun k hk ↦ (le_max_left B R).trans (le_of_lt ?_)
    by_contra hle; exact not_lt_of_ge (hW_min ⟨hmem k, not_lt.mp hle⟩) hk
  · refine Filter.Eventually.of_forall fun k ↦ (le_max_left B R).trans (le_of_lt ?_)
    by_contra hle; exact hKne ⟨Wseq k, hmem k, not_lt.mp hle⟩

private lemma tendsto_unit_of_inner_eventually_ge {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hW_mm : W_mm ≠ 0)
    {Wseq : ℕ → Matrix (Fin d) (Fin d) ℝ} (hne : ∀ k, Wseq k ≠ 0)
    (hcorr : ∀ ε > 0, ∀ᶠ k in Filter.atTop,
      1 - ε ≤ ⟪‖Wseq k‖⁻¹ • Wseq k, ‖W_mm‖⁻¹ • W_mm⟫_ℝ) :
    Filter.Tendsto (fun k ↦ ‖Wseq k‖⁻¹ • Wseq k) Filter.atTop (nhds (‖W_mm‖⁻¹ • W_mm)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (Metric.tendsto_atTop.mpr fun r hr ↦ ?_)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hcorr (r ^ 2 / 4) (by positivity))
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hu1 : ‖‖Wseq k‖⁻¹ • Wseq k‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne k))]
  have hu2 : ‖‖W_mm‖⁻¹ • W_mm‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hW_mm)]
  have hsq : ‖‖Wseq k‖⁻¹ • Wseq k - ‖W_mm‖⁻¹ • W_mm‖ ^ 2 < r ^ 2 := by
    rw [norm_sub_sq_real, hu1, hu2]; nlinarith [hN k hk]
  by_contra hge
  linarith [pow_le_pow_left₀ hr.le (not_lt.mp hge) 2]

/-- Local convergence of gradient descent (Theorem 5): under `LossAssumption ℓ`, `IsBinaryLabel Y`,
and `IsLocallyOptimalIndices v Y X z α W_mm`, there exist `μ ∈ (0, 1)` and `R > 0` such that
`localCorrCone W_mm μ R` has no stationary points, and for every step size `0 < η ≤ 1 / L_W`
and initialization `W₀ ∈ localCorrCone W_mm μ R`, all gradient descent iterates remain in
`localCorrCone W_mm μ R`, diverge in Frobenius norm, and converge in direction to
`‖W_mm‖⁻¹ • W_mm`. -/
theorem thm_local_gd (hn : 0 < n) (hT : 1 < T)
    {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ} (hY : IsBinaryLabel Y)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hloc : IsLocallyOptimalIndices v Y X z α W_mm)
    {M₁ M₀ : ℝ} (hM₁_nonneg : 0 ≤ M₁) (hM₀_nonneg : 0 ≤ M₀)
    (hM₁ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X), |deriv ℓ u| ≤ M₁)
    (hM₀ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
      ∀ w ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
        |deriv ℓ u - deriv ℓ w| ≤ M₀ * |u - w|) :
    ∃ μ ∈ Set.Ioo (0 : ℝ) 1, ∃ R > 0,
      (∀ W ∈ localCorrCone W_mm μ R, gradient (empRiskW ℓ v Y X z) W ≠ 0) ∧
      ∀ η > 0, η * lipConstW v X z M₁ M₀ ≤ 1 →
        ∀ W₀ ∈ localCorrCone W_mm μ R,
          (∀ k, gdIterateW ℓ v Y X z η W₀ k ∈ localCorrCone W_mm μ R) ∧
          Filter.Tendsto (fun k ↦ ‖gdIterateW ℓ v Y X z η W₀ k‖) Filter.atTop Filter.atTop ∧
          Filter.Tendsto
            (fun k ↦ ‖gdIterateW ℓ v Y X z η W₀ k‖⁻¹ • gdIterateW ℓ v Y X z η W₀ k)
            Filter.atTop (nhds (‖W_mm‖⁻¹ • W_mm)) := by
  set μ := localConeMu X z α W_mm; set Θ := 1 / ‖W_mm‖
  set A_bar := tokenDiffQueryBound X z; set L_W := lipConstW v X z M₁ M₀
  have hμ := localConeMu_mem_Ioo hn hT hloc.1.1
  have hμ_Ioc : μ ∈ Set.Ioc (0 : ℝ) (localConeMu X z α W_mm) := ⟨hμ.1, le_rfl⟩
  have hW_mm_ne : W_mm ≠ 0 := hloc.1.1.ne_zero hn hT
  have hW_mm_pos : 0 < ‖W_mm‖ := norm_pos_iff.mpr hW_mm_ne
  have hΘ_pos : 0 < Θ := by positivity
  have hA_bar_pos : 0 < A_bar := tokenDiffQueryBound_pos hn hT hloc.1.1
  have hL_pos : 0 < L_W :=
    lipConstW_pos_of_isLocallyOptimalIndices hn hT hℓ hloc hM₀_nonneg hM₁
  obtain ⟨R_μ, _, C, c, hC_pos, hc_pos, hcond⟩ := lem_local_cond_of_le hn hT hℓ hloc hμ_Ioc
  set ε₀ : ℝ := μ / 2
  have hε₀_lt : ε₀ < μ := half_lt_self hμ.1
  have h1mε₀ : 0 < 1 - ε₀ := by linarith [hμ.2]
  have h1mμ : 0 < 1 - μ := by linarith [hμ.2]
  have hμε : 0 < μ - ε₀ := by linarith
  set π₀ : ℝ := ε₀ / (1 - ε₀)
  obtain ⟨R_π₀, hR_π₀_ge, _, hcorr₀⟩ :=
    lem_local_corr hn hT hℓ hloc hμ_Ioc R_μ (div_pos (half_pos hμ.1) h1mε₀)
  obtain ⟨R_eta, hR_eta⟩ := exists_exp_mul_le (a := Θ / 2)
    (b := L_W * ((μ - ε₀) / ((1 - μ) * (1 - ε₀))) * ((c / C) * (Θ / A_bar)))
    (B := A_bar * C * (T : ℝ)) (by positivity) (by positivity)
  let R : ℝ := max (max R_π₀ R_eta) (1 / 2)
  have hR_half : 1 / 2 ≤ R := le_max_right _ _
  have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) hR_half
  have hR_ge_Rπ₀ : R_π₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR_ge_Rμ : R_μ ≤ R := hR_π₀_ge.trans hR_ge_Rπ₀
  have hR_ge_Reta : R_eta ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hno_stat : ∀ W ∈ localCorrCone W_mm μ R, gradient (empRiskW ℓ v Y X z) W ≠ 0 := fun W hW ↦
    (hcond W ⟨((mem_localCorrCone_iff W_mm W μ R).mp hW).1,
      hR_ge_Rμ.trans ((mem_localCorrCone_iff W_mm W μ R).mp hW).2⟩).1
  refine ⟨μ, hμ, R, hR_pos, hno_stat, fun η hη_pos hηL W₀ hW₀ ↦ ?_⟩
  let Wseq : ℕ → Matrix (Fin d) (Fin d) ℝ := gdIterateW ℓ v Y X z η W₀
  have hcone : ∀ k, Wseq k ∈ localCorrCone W_mm μ R := fun k ↦ by
    induction k with
    | zero => simpa only [Wseq, gdIterateW_zero] using hW₀
    | succ k ih =>
      simp only [Wseq, gdIterateW_succ]; set W := Wseq k; set g := gradient (empRiskW ℓ v Y X z) W
      obtain ⟨hW_pos, _, hW_bar_norm, hW_bar_mem, _⟩ :=
        scaled_mem_localCorrSphere hW_mm_pos hR_pos ih
      obtain ⟨hg_ne, hg_norm_le, hV_cond⟩ := hcond W
        ⟨((mem_localCorrCone_iff W_mm W μ R).mp ih).1,
          hR_ge_Rμ.trans ((mem_localCorrCone_iff W_mm W μ R).mp ih).2⟩
      have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
      have hneg_W : ⟪g, W⟫_ℝ < 0 := by
        have hb := hV_cond (‖W_mm‖ • (‖W‖⁻¹ • W)) hW_bar_mem hW_bar_norm
        have hp : 0 < -⟪g, ‖W_mm‖ • (‖W‖⁻¹ • W)⟫_ℝ := lt_of_lt_of_le hb.2.2.1 hb.1
        rw [frob_inner_smul_right, frob_inner_smul_right] at hp
        nlinarith [show 0 < ‖W_mm‖ * ‖W‖⁻¹ by positivity]
      have hcorr_g : (1 - ε₀) * (-⟪g, ‖W‖⁻¹ • W⟫_ℝ) ≤ -⟪g, ‖W_mm‖⁻¹ • W_mm⟫_ℝ := by
        have hc0 := hcorr₀ W ⟨((mem_localCorrCone_iff W_mm W μ R).mp ih).1,
          hR_ge_Rπ₀.trans ((mem_localCorrCone_iff W_mm W μ R).mp ih).2⟩
        have hfac : (1 - ε₀) * (1 + π₀) = 1 := by simp only [π₀]; field_simp [h1mε₀.ne']; ring
        have hm := mul_le_mul_of_nonneg_left hc0 h1mε₀.le
        rw [← mul_assoc, hfac, one_mul] at hm; linarith
      have hstep_ctrl : η * (1 - μ) * ‖g‖ ^ 2 ≤
          (μ - ε₀) * (-(1 - ε₀)⁻¹ * ⟪g, ‖W_mm‖⁻¹ • W_mm⟫_ℝ) := by
        have h1sub : ∀ i : Fin n, 1 - attnProbs (X i) W (z i) (α i) ≤
            (T : ℝ) * Real.exp (-R * Θ / 2) :=
          (localCone_tail_domination hn hT hloc.1 hμ_Ioc hR_pos ih).2.2.1
        have havg_le : (1 / (n : ℝ)) * ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i)) ≤
            (T : ℝ) * Real.exp (-R * Θ / 2) := by
          have hs : ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (α i)) ≤
              (n : ℝ) * ((T : ℝ) * Real.exp (-R * Θ / 2)) :=
            (Finset.sum_le_sum fun i _ ↦ h1sub i).trans_eq (by simp)
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by field_simp [hn_pos.ne'])
        have hg_exp : ‖g‖ ≤ A_bar * C * (T : ℝ) * Real.exp (-R * Θ / 2) :=
          (hg_norm_le.trans (mul_le_mul_of_nonneg_left havg_le (by positivity))).trans_eq (by ring)
        have hReta_eval := hR_eta R hR_ge_Reta
        rw [show -R * (Θ / 2) = -R * Θ / 2 by ring] at hReta_eval
        have hcorr_lo : (c / C) * (Θ / A_bar) * ‖g‖ ≤ -⟪g, ‖W_mm‖⁻¹ • W_mm⟫_ℝ := by
          have h3 : (c / C) * (Θ / A_bar) ≤ -⟪‖W_mm‖⁻¹ • W_mm, ‖g‖⁻¹ • g⟫_ℝ :=
            (hV_cond W_mm (self_mem_localCorrSphere hW_mm_ne hμ.1.le) rfl).2.2.2
          rw [real_inner_comm, frob_inner_smul_left] at h3
          have hm := mul_le_mul_of_nonneg_right h3 hg_pos.le
          have hc : -(‖g‖⁻¹ * ⟪g, ‖W_mm‖⁻¹ • W_mm⟫_ℝ) * ‖g‖ = -⟪g, ‖W_mm‖⁻¹ • W_mm⟫_ℝ := by
            field_simp [hg_pos.ne']
          linarith
        have h1 : η * (1 - μ) * ‖g‖ ≤ ((μ - ε₀) / (1 - ε₀)) * ((c / C) * (Θ / A_bar)) := by
          have ha := mul_le_mul_of_nonneg_right ((le_div_iff₀ hL_pos).mpr hηL) h1mμ.le
          exact ((mul_le_mul ha hg_exp hg_pos.le (by positivity)).trans
            (mul_le_mul_of_nonneg_left hReta_eval (by positivity))).trans_eq
            (by field_simp [hL_pos.ne', h1mμ.ne', h1mε₀.ne'])
        calc η * (1 - μ) * ‖g‖ ^ 2 = (η * (1 - μ) * ‖g‖) * ‖g‖ := by ring
          _ ≤ ((μ - ε₀) / (1 - ε₀)) * ((c / C) * (Θ / A_bar) * ‖g‖) := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hg_pos.le
          _ ≤ (μ - ε₀) * (-(1 - ε₀)⁻¹ * ⟪g, ‖W_mm‖⁻¹ • W_mm⟫_ℝ) :=
              (mul_le_mul_of_nonneg_left hcorr_lo (by positivity)).trans_eq (by ring)
      exact localCorrCone_gd_step hμ hε₀_lt hη_pos hR_half ih hneg_W hcorr_g hstep_ctrl
  have hG_cont : Continuous (gradient (empRiskW ℓ v Y X z)) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L_W, hL_pos.le⟩) fun W₁ W₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_gradient_empRiskW_sub_le hℓ.raw hY hM₁_nonneg hM₀_nonneg hM₁ hM₀ W₁ W₂).continuous
  have hnorm_atTop : Filter.Tendsto (fun k ↦ ‖Wseq k‖) Filter.atTop Filter.atTop :=
    tendsto_norm_atTop_of_mem_localCorrCone hW_mm_ne hR_pos hG_cont hno_stat hcone
      (tendsto_gradient_gdIterateW_zero hℓ.raw hY hM₁_nonneg hM₀_nonneg hM₁ hM₀ hη_pos hηL W₀)
  refine ⟨hcone, hnorm_atTop, tendsto_unit_of_inner_eventually_ge hW_mm_ne
    (fun k ↦ ((mem_localCorrSphere_iff W_mm (Wseq k) μ).mp
      ((mem_localCorrCone_iff W_mm (Wseq k) μ R).mp (hcone k)).1).1) fun ε hε ↦ ?_⟩
  set δ_ε : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ_ε := lt_min (half_pos hε) (by norm_num)
  have h2δ_le : 2 * δ_ε ≤ ε := by linarith [min_le_left (ε / 2) (1 / 2 : ℝ)]
  have h1mδ : 0 < 1 - δ_ε := by linarith [min_le_right (ε / 2) (1 / 2 : ℝ)]
  obtain ⟨R_ε, hR_ε_ge, _, hcorr_ε⟩ :=
    lem_local_corr hn hT hℓ hloc hμ_Ioc R (div_pos hδ_pos h1mδ)
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (hnorm_atTop.eventually_ge_atTop R_ε)
  let L_min : ℝ := (1 / (n : ℝ)) * ∑ _i : Fin n, ℓ (tokenScoreBound v Y X)
  let f : ℕ → ℝ := fun k ↦
    ⟪Wseq k, ‖W_mm‖⁻¹ • W_mm⟫_ℝ - (1 - δ_ε) * (‖Wseq k‖ + 2 * η * empRiskW ℓ v Y X z (Wseq k))
  have hf_step (k : ℕ) (hk : k₀ ≤ k) : f k ≤ f (k + 1) := by
    have hWk_half : 1 / 2 ≤ ‖Wseq k‖ := hR_half.trans (hR_ε_ge.trans (hk₀ k hk))
    have hWk_pos : 0 < ‖Wseq k‖ := by linarith
    set g_k := gradient (empRiskW ℓ v Y X z) (Wseq k)
    have hdiff_W : Wseq (k + 1) - Wseq k = -η • g_k := by
      simp only [Wseq, gdIterateW_succ, g_k, neg_smul]; abel
    have hstep1 : (1 - δ_ε) * ⟪Wseq (k + 1) - Wseq k, ‖Wseq k‖⁻¹ • Wseq k⟫_ℝ ≤
        ⟪Wseq (k + 1) - Wseq k, ‖W_mm‖⁻¹ • W_mm⟫_ℝ := by
      have hc := hcorr_ε (Wseq k)
        ⟨((mem_localCorrCone_iff W_mm (Wseq k) μ R).mp (hcone k)).1, hk₀ k hk⟩
      have hfac : (1 - δ_ε) * (1 + δ_ε / (1 - δ_ε)) = 1 := by field_simp [h1mδ.ne']; ring
      have hm := mul_le_mul_of_nonneg_left hc h1mδ.le
      rw [← mul_assoc, hfac, one_mul] at hm
      rw [hdiff_W, frob_inner_smul_left, frob_inner_smul_left]; nlinarith
    have hpol : ⟪Wseq (k + 1) - Wseq k, ‖Wseq k‖⁻¹ • Wseq k⟫_ℝ =
        (‖Wseq (k + 1)‖ ^ 2 - ‖Wseq k‖ ^ 2) / (2 * ‖Wseq k‖) -
          ‖Wseq (k + 1) - Wseq k‖ ^ 2 / (2 * ‖Wseq k‖) := by
      have hsq : ‖Wseq (k + 1)‖ ^ 2 =
          ‖Wseq k‖ ^ 2 + 2 * ⟪Wseq (k + 1) - Wseq k, Wseq k⟫_ℝ + ‖Wseq (k + 1) - Wseq k‖ ^ 2 := by
        have hsum : Wseq (k + 1) = Wseq k + (Wseq (k + 1) - Wseq k) := by abel
        conv_lhs => rw [hsum]
        rw [norm_add_sq_real, real_inner_comm]
      rw [frob_inner_smul_right]; field_simp [hWk_pos.ne']; linarith
    have ht1 : ‖Wseq (k + 1)‖ - ‖Wseq k‖ ≤ (‖Wseq (k + 1)‖ ^ 2 - ‖Wseq k‖ ^ 2) / (2 * ‖Wseq k‖) :=
      (le_div_iff₀ (by linarith)).mpr (by nlinarith [sq_nonneg (‖Wseq (k + 1)‖ - ‖Wseq k‖)])
    have ht2 : ‖Wseq (k + 1) - Wseq k‖ ^ 2 / (2 * ‖Wseq k‖) ≤
        2 * η * (empRiskW ℓ v Y X z (Wseq k) - empRiskW ℓ v Y X z (Wseq (k + 1))) := by
      have hd1 : ‖Wseq (k + 1) - Wseq k‖ ^ 2 / (2 * ‖Wseq k‖) ≤ ‖Wseq (k + 1) - Wseq k‖ ^ 2 :=
        div_le_self (sq_nonneg _) (by linarith)
      have hnd : ‖Wseq (k + 1) - Wseq k‖ ^ 2 = η ^ 2 * ‖g_k‖ ^ 2 := by
        rw [hdiff_W, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη_pos]; ring
      nlinarith [empRiskW_gdIterateW_step hℓ.raw hY hM₁_nonneg hM₀_nonneg hM₁ hM₀ hη_pos hηL W₀ k]
    have hsi := (mul_le_mul_of_nonneg_left (by linarith :
        (‖Wseq (k + 1)‖ - ‖Wseq k‖) -
          2 * η * (empRiskW ℓ v Y X z (Wseq k) - empRiskW ℓ v Y X z (Wseq (k + 1))) ≤
          ⟪Wseq (k + 1) - Wseq k, ‖Wseq k‖⁻¹ • Wseq k⟫_ℝ) h1mδ.le).trans hstep1
    rw [inner_sub_left] at hsi; simp only [f]; linarith
  have hf_ge (k : ℕ) (hk : k₀ ≤ k) : f k₀ ≤ f k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction m with
    | zero => simp
    | succ m ih => exact ih.trans (hf_step (k₀ + m) (Nat.le_add_right k₀ m))
  set C_ε : ℝ := 2 * η * (1 - δ_ε) * L_min + f k₀
  refine ((hnorm_atTop.eventually_ge_atTop (max R_ε (|C_ε| / δ_ε))).and
    (Filter.eventually_ge_atTop k₀)).mono fun k ⟨hnorm_k, hk⟩ ↦ ?_
  have hWk_pos : 0 < ‖Wseq k‖ := hR_pos.trans_le (hR_ε_ge.trans ((le_max_left _ _).trans hnorm_k))
  have hinner_k : (1 - δ_ε) * ‖Wseq k‖ + C_ε ≤ ⟪Wseq k, ‖W_mm‖⁻¹ • W_mm⟫_ℝ := by
    have h1 : 2 * η * (1 - δ_ε) * L_min ≤ (1 - δ_ε) * (2 * η * empRiskW ℓ v Y X z (Wseq k)) := by
      nlinarith [empRiskW_ge_score_bound hℓ.2.1 v Y X z (Wseq k), mul_pos hη_pos h1mδ]
    have hfk := hf_ge k hk; simp only [f, C_ε] at hfk ⊢; linarith
  have hdiv_k : 1 - δ_ε + C_ε / ‖Wseq k‖ ≤ ⟪‖Wseq k‖⁻¹ • Wseq k, ‖W_mm‖⁻¹ • W_mm⟫_ℝ := by
    rw [frob_inner_smul_left]
    have hd := div_le_div_of_nonneg_right hinner_k hWk_pos.le
    have hl : ((1 - δ_ε) * ‖Wseq k‖ + C_ε) / ‖Wseq k‖ = 1 - δ_ε + C_ε / ‖Wseq k‖ := by
      field_simp [hWk_pos.ne']
    have hr : ⟪Wseq k, ‖W_mm‖⁻¹ • W_mm⟫_ℝ / ‖Wseq k‖ =
        ‖Wseq k‖⁻¹ * ⟪Wseq k, ‖W_mm‖⁻¹ • W_mm⟫_ℝ := by
      ring
    linarith
  have hC_b : -δ_ε ≤ C_ε / ‖Wseq k‖ := (le_div_iff₀ hWk_pos).mpr
    (by linarith [neg_abs_le C_ε, (div_le_iff₀ hδ_pos).mp ((le_max_right _ _).trans hnorm_k)])
  linarith

end LocalGDConvergence

end Papers.arxiv_2308_16898
