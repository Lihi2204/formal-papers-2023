module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tijana Levajkovic, Stevan Pilipovic, Dora
   Selesi, Milica Zigic, "Stochastic evolution equations with Wick-analytic nonlinearities",
   arXiv:2303.07348, https://arxiv.org/abs/2303.07348, DOI:
   https://doi.org/10.1080/17442508.2024.2347844. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07348.PropagatorSystem

/-!
# Existence and Uniqueness of Almost Classical Solutions (Theorem 2.1)

Formalizes Section 2.1 (`\label{1.1}`, `main.tex:610-858`) of Levajković, Pilipović, Seleši,
and Žigić, *Stochastic evolution equations with Wick-analytic nonlinearities* (`arXiv:2303.07348`):

1. **Step 1 & Step 2 factorial-weight inductive bounds**: `theorem_2_1_supNorm_bound` establishing
   the majorant estimate `supNormOn T_end (u α) ≤ α! * (2ℕ)^{p₀ α} * (r₀^{|α|³})!` for all
   `α ≠ 0` along the three-step inductive construction in `main.tex:636-834`.
2. **Step 3 Hilbert-Hida convergence**: `theorem_2_1_inGenProcessC0` showing that the recursive
   solution belongs to `C([0, T_end], X) ⊗ (FS)_{-s, -q}` (`\eqref{cilj sp}`).
3. **Theorem 2.1 (`\label{main}`, `main.tex:615-617`)**: `theorem_2_1_exists`, `theorem_2_1_unique`,
   and `theorem_2_1` (existence, uniqueness on `[0, T_end]`, and topological continuity in
   `BanachHidaDist X`).
4. **Solution cardinality without `(A4)` (Remark `main.tex:856-858`)**:
   `exists_almostClassicalSol_of_zeroModeSol`, `ZeroModeClassicalSolIcc`,
   `AlmostClassicalSolIcc`, and `equiv_almostClassicalSol_zeroModeSol`.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_07348

open Filter MeasureTheory Set TauCeti.Semigroups Topology
open scoped NNReal

section Theorem21Proof

variable {X : Type*} [NormedCommRing X] [NormOneClass X] [NormedAlgebra ℝ X] [CompleteSpace X]

omit [NormOneClass X] [NormedAlgebra ℝ X] [CompleteSpace X] in
private lemma exists_sup_bound_of_inBanachHidaDist {r p : ℝ} (hr : 2 ≤ r)
    {b : (ℕ →₀ ℕ) → X} (hb : InBanachHidaDist r p b) :
    ∃ (r₀ : ℕ) (K : ℝ), 2 ≤ r₀ ∧ r ≤ (r₀ : ℝ) ∧ 0 < K ∧
      ∀ α : ℕ →₀ ℕ,
        ‖b α‖ ≤ K * (miFact α : ℝ) * (((r₀ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) *
          (twoN α : ℝ) ^ max p 0 := by
  let r₀ : ℕ := max 2 ⌈r⌉₊
  have hr₀_ge2 : 2 ≤ r₀ := le_max_left 2 ⌈r⌉₊
  have hr_le : r ≤ (r₀ : ℝ) := (Nat.le_ceil r).trans (by exact_mod_cast le_max_right 2 ⌈r⌉₊)
  have h2r₀ : (2 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀_ge2
  let p' : ℝ := max p 0
  have hpp' : p ≤ p' := le_max_left p 0
  have hb' : InBanachHidaDist (r₀ : ℝ) p' b :=
    (hb.mono_r hr hr_le).mono_p h2r₀ hpp'
  let K : ℝ := banachHidaDistNorm (r₀ : ℝ) p' b + 1
  have hK : 0 < K := by dsimp [K]; linarith [banachHidaDistNorm_nonneg (r₀ : ℝ) p' b]
  refine ⟨r₀, K, hr₀_ge2, hr_le, hK, fun α ↦ ?_⟩
  have hnorm := norm_le_of_inBanachHidaDist h2r₀ hb' α
  have hw_eq : (hidaDualWeight (r₀ : ℝ) p' α)⁻¹ =
      (((r₀ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) * (twoN α : ℝ) ^ p' / (miFact α : ℝ) := by
    rw [hidaDualWeight_apply, gamma_nat_pow_add_one]
    have hf : (miFact α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (miFact_ne_zero α)
    have hfac : (((r₀ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hN : (twoN α : ℝ) ^ (-p') = ((twoN α : ℝ) ^ p')⁻¹ :=
      Real.rpow_neg (Nat.cast_nonneg (twoN α)) p'
    rw [hN]; field_simp [hf, hfac]
  have hinv_le : (Real.sqrt (hidaDualWeight (r₀ : ℝ) p' α))⁻¹ ≤
      (miFact α : ℝ) * (((r₀ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) * (twoN α : ℝ) ^ p' := by
    have hhw_pos : 0 < hidaDualWeight (r₀ : ℝ) p' α := hidaDualWeight_pos h2r₀ α
    have h1 : 1 ≤ (miFact α : ℝ) := by exact_mod_cast one_le_miFact α
    have h2 : (1 : ℝ) ≤ (((r₀ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos _
    have h3 : 1 ≤ (twoN α : ℝ) ^ p' := one_le_twoN_rpow (le_max_right p 0)
    have hprod_ge1 : 1 ≤ (miFact α : ℝ) * (((r₀ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) *
        (twoN α : ℝ) ^ p' :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    have hsq_le : ((Real.sqrt (hidaDualWeight (r₀ : ℝ) p' α))⁻¹) ^ 2 ≤
        ((miFact α : ℝ) * (((r₀ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) * (twoN α : ℝ) ^ p') ^ 2 := by
      rw [inv_pow, Real.sq_sqrt hhw_pos.le, hw_eq]
      have hnum_le : (((r₀ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) * (twoN α : ℝ) ^ p' /
          (miFact α : ℝ) ≤
          (miFact α : ℝ) * (((r₀ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) * (twoN α : ℝ) ^ p' := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (miFact_pos α))]
        have hsq1 : (1 : ℝ) ≤ (miFact α : ℝ) * (miFact α : ℝ) := by nlinarith
        calc (((r₀ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) * (twoN α : ℝ) ^ p'
            = (1 : ℝ) * ((((r₀ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) * (twoN α : ℝ) ^ p') :=
              (one_mul _).symm
          _ ≤ ((miFact α : ℝ) * (miFact α : ℝ)) *
                ((((r₀ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) * (twoN α : ℝ) ^ p') :=
              mul_le_mul_of_nonneg_right hsq1 (by positivity)
          _ = _ := by ring
      exact hnum_le.trans (le_self_pow₀ hprod_ge1 two_ne_zero)
    have hnn1 : 0 ≤ (Real.sqrt (hidaDualWeight (r₀ : ℝ) p' α))⁻¹ :=
      inv_nonneg.mpr (Real.sqrt_nonneg _)
    nlinarith
  calc ‖b α‖ ≤ banachHidaDistNorm (r₀ : ℝ) p' b / Real.sqrt (hidaDualWeight (r₀ : ℝ) p' α) :=
        hnorm
    _ = banachHidaDistNorm (r₀ : ℝ) p' b * (Real.sqrt (hidaDualWeight (r₀ : ℝ) p' α))⁻¹ :=
        div_eq_mul_inv _ _
    _ ≤ K * ((miFact α : ℝ) * (((r₀ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) * (twoN α : ℝ) ^ p') :=
        mul_le_mul (by dsimp [K]; linarith) hinv_le (inv_nonneg.mpr (Real.sqrt_nonneg _)) hK.le
    _ = K * (miFact α : ℝ) * (((r₀ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) *
          (twoN α : ℝ) ^ max p 0 := by ring

omit [NormOneClass X] [CompleteSpace X] in
private lemma exists_common_coeff_bound {T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X}
    {u_init : (ℕ →₀ ℕ) → X} {f : (ℕ →₀ ℕ) → ℝ → X} {T_end : ℝ}
    (hA2 : AssumptionA2 T u_init) (hA3 : AssumptionA3 T_end f) :
    ∃ (r₁ : ℕ) (p₁ K : ℝ), 2 ≤ r₁ ∧ 0 ≤ p₁ ∧ 0 < K ∧
      (∀ α : ℕ →₀ ℕ, ‖u_init α‖ ≤ K * (miFact α : ℝ) *
        (((r₁ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) * (twoN α : ℝ) ^ p₁) ∧
      (∀ α : ℕ →₀ ℕ, ∀ t ∈ Set.Icc 0 T_end, ‖f α t‖ ≤ K * (miFact α : ℝ) *
        (((r₁ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) * (twoN α : ℝ) ^ p₁) := by
  obtain ⟨_, r_init, hr_init, p_init, _, hu_hida, _⟩ := assumptionA2_iff.mp hA2
  obtain ⟨r_f, hr_f, p_f, _, hf_c1⟩ := inGenProcessC1Union_iff.mp (assumptionA3_iff.mp hA3)
  have hf_c0 : InGenProcessC0 T_end r_f p_f f := hf_c1.inGenProcessC0 hr_f
  obtain ⟨r₀, K₁, hr₀_2, _, hK₁, hbu⟩ := exists_sup_bound_of_inBanachHidaDist hr_init hu_hida
  have hf_sup_hida : InBanachHidaDist r_f p_f (fun α ↦ supNormOn T_end (f α)) := by
    rw [inBanachHidaDist_iff]
    simpa [Real.norm_of_nonneg (supNormOn_nonneg T_end _)] using (inGenProcessC0_iff.mp hf_c0).2
  obtain ⟨r₁, K₂, hr₁_2, _, hK₂, hbf⟩ := exists_sup_bound_of_inBanachHidaDist hr_f hf_sup_hida
  let r : ℕ := max r₀ r₁
  let p : ℝ := max (max p_init 0) (max p_f 0)
  let K : ℝ := max K₁ K₂
  have hr2 : 2 ≤ r := le_max_of_le_left hr₀_2
  have hp0 : 0 ≤ p := (le_max_right p_init 0).trans (le_max_left _ _)
  have hK0 : 0 < K := lt_of_lt_of_le hK₁ (le_max_left K₁ K₂)
  refine ⟨r, p, K, hr2, hp0, hK0, fun α ↦ ?_, fun α t ht ↦ ?_⟩
  · have h1 := hbu α
    have hKle : K₁ ≤ K := le_max_left _ _
    have hfle : (((r₀ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) ≤
        (((r ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.pow_le_pow_left (le_max_left _ _) _)
    have hNle : (twoN α : ℝ) ^ max p_init 0 ≤ (twoN α : ℝ) ^ p :=
      twoN_rpow_mono (le_max_left _ _)
    have hm : 0 ≤ (miFact α : ℝ) := Nat.cast_nonneg _
    have hr0nn : 0 ≤ (((r₀ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) := Nat.cast_nonneg _
    have hNnn : 0 ≤ (twoN α : ℝ) ^ max p_init 0 := (twoN_rpow_pos _ _).le
    exact h1.trans (by gcongr)
  · have h2 : ‖f α t‖ ≤ ‖supNormOn T_end (f α)‖ := by
      rw [Real.norm_of_nonneg (supNormOn_nonneg T_end _)]
      exact norm_le_supNormOn_of_continuousOn ((inGenProcessC0_iff.mp hf_c0).1 α) ht
    have h3 := hbf α
    have hKle : K₂ ≤ K := le_max_right _ _
    have hfle : (((r₁ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) ≤
        (((r ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.pow_le_pow_left (le_max_right _ _) _)
    have hNle : (twoN α : ℝ) ^ max p_f 0 ≤ (twoN α : ℝ) ^ p :=
      twoN_rpow_mono (le_max_right _ _)
    have hm : 0 ≤ (miFact α : ℝ) := Nat.cast_nonneg _
    have hr1nn : 0 ≤ (((r₁ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) := Nat.cast_nonneg _
    have hNnn : 0 ≤ (twoN α : ℝ) ^ max p_f 0 := (twoN_rpow_pos _ _).le
    exact (h2.trans h3).trans (by gcongr)

private lemma nat_sum_ge_two_le_pow_sq {m N : ℕ} (hN : 2 ≤ N) :
    ∑ k ∈ Finset.Icc 2 N, (m * 2 ^ N) ^ k ≤ (2 * m) ^ (N ^ 2 + N) := by
  by_cases hm : m = 0
  · subst hm
    have h0 : ∑ k ∈ Finset.Icc 2 N, (0 * 2 ^ N : ℕ) ^ k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        simp [Nat.ne_of_gt (by omega : 0 < k)]
    rw [h0]
    exact Nat.zero_le _
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    let b : ℕ := m * 2 ^ N
    have hb2 : 2 ≤ b := by
      have h2N : 4 ≤ 2 ^ N :=
        (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hN)
      dsimp [b]; nlinarith
    have hterm : ∀ k ∈ Finset.Icc 2 N, b ^ k ≤ b ^ N := fun k hk ↦
      Nat.pow_le_pow_right (by omega) (Finset.mem_Icc.mp hk).2
    have hsum : ∑ k ∈ Finset.Icc 2 N, b ^ k ≤ N * b ^ N := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    have hNb : N ≤ b := by
      have h2N : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
      dsimp [b]; exact h2N.trans (Nat.le_mul_of_pos_left _ hm1)
    have h2 : N * b ^ N ≤ b ^ (N + 1) := by
      rw [pow_succ']; exact Nat.mul_le_mul_right _ hNb
    have h2b : 2 ^ N ≤ (2 : ℕ) ^ N := le_rfl
    have hb_le : b ≤ (2 * m) ^ N := by
      dsimp [b]
      rw [mul_pow, mul_comm (2 ^ N)]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) m)
    have hpow : b ^ (N + 1) ≤ (2 * m) ^ (N * (N + 1)) := by
      calc b ^ (N + 1) ≤ ((2 * m) ^ N) ^ (N + 1) := Nat.pow_le_pow_left hb_le _
        _ = (2 * m) ^ (N * (N + 1)) := by rw [← pow_mul]
    have hexp : N * (N + 1) = N ^ 2 + N := by ring
    exact hsum.trans (h2.trans (hexp ▸ hpow))

private lemma continuousOn_pertEvolOp_apply_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T₀ : StronglyContinuousSemigroup E)
    {B : ℝ → E →L[ℝ] E} {T t : ℝ} (hB : ContinuousOn B (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T)
    {φ : ℝ → E} (hφ : ContinuousOn φ (Set.Icc 0 t)) :
    ContinuousOn (fun s ↦ pertEvolOp T₀ B T t s (φ s)) (Set.Icc 0 t) := by
  obtain ⟨w, m, hb⟩ := T₀.existsGrowthBound
  obtain ⟨M0, hM0_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  let M : ℝ := max M0 0
  have hM0 : 0 ≤ M := le_max_right M0 0
  have hM : ∀ r ∈ Set.Icc 0 T, ‖B r‖ ≤ M := fun r hr ↦ (hM0_bd r hr).trans (le_max_left M0 0)
  have hm0 : 0 ≤ m := zero_le_one.trans hb.one_le
  intro s₀ hs₀
  refine ContinuousLinearMap.tendsto_apply_of_eventually_norm_le
    (C := m * Real.exp (max (w + m * M) 0 * T)) ?_
    ((pertEvolOp_continuousOn_joint T₀ hB (φ s₀)).comp (continuousOn_const.prodMk continuousOn_id)
      (fun s (hs : s ∈ Set.Icc 0 t) ↦ ⟨hs.1, hs.2, ht.2⟩) s₀ hs₀) (hφ s₀ hs₀)
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine (norm_pertEvolOp_le T₀ hb hB hM hM0 hs.1 hs.2 ht.2).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hm0)
  exact (mul_le_mul_of_nonneg_right (le_max_left _ 0) (sub_nonneg.mpr hs.2)).trans
    (mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2]) (le_max_right _ 0))

/-- **Theorem 2.1 (Step 2 inductive bound, `\eqref{ih sp}`, `main.tex:731-834`)**:
for any solution `u₀` of the zero-mode problem and `u := propagatorCoeff T a u_init f T_end u₀`,
there exist `r₀ ≥ 2` and `p₀ > p₁` such that for all `α ≠ 0`,
`supNormOn T_end (u α) ≤ α! * (2ℕ)^{p₀ α} * (r₀^{|α|³})!`. -/
theorem theorem_2_1_supNorm_bound {T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X}
    {a : ℕ → X} {u_init : (ℕ →₀ ℕ) → X} {f : (ℕ →₀ ℕ) → ℝ → X}
    {T_end : ℝ} (hT : 0 ≤ T_end) (ha : IsEntireCoeffSeq a)
    (hA1 : AssumptionA1 T) (hA2 : AssumptionA2 T u_init) (hA3 : AssumptionA3 T_end f)
    {u₀ : ℝ → X} (hu₀ : IsZeroModeClassicalSol (T 0) a (f 0) T_end (u_init 0) u₀) :
    ∃ (r₀ : ℕ) (p₀ : ℝ), 2 ≤ r₀ ∧ 0 ≤ p₀ ∧
      ∀ α : ℕ →₀ ℕ, α ≠ 0 →
        supNormOn T_end (propagatorCoeff T a u_init f T_end u₀ α) ≤
          (miFact α : ℝ) * (twoN α : ℝ) ^ p₀ * (((r₀ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) := by
  let u := propagatorCoeff T a u_init f T_end u₀
  obtain ⟨m, w, hgrowth⟩ := hA1.existsGrowthBound
  have hm1 : 1 ≤ m := (hgrowth 0).one_le
  have hm0 : 0 ≤ m := zero_le_one.trans hm1
  have hu₀_cont : ContinuousOn u₀ (Set.Icc 0 T_end) := hu₀.continuousOn
  let wΦ : ℝ := w + m * majorantDeriv a 1 (supNormOn T_end u₀)
  let mTilde : ℝ := m * (1 + T_end) * Real.exp (max wΦ 0 * T_end)
  have hmT_pos : 0 < mTilde := by
    have : 0 < Real.exp (max wΦ 0 * T_end) := Real.exp_pos _
    dsimp [mTilde]; positivity
  obtain ⟨r₁, p₁, K, hr₁, hp₁, hK, hbu, hbf⟩ := exists_common_coeff_bound hA2 hA3
  obtain ⟨C, hC, hC_bd⟩ :=
    exists_bound_majorantDeriv_div_factorial_compact ha
      (isCompact_Icc (a := (0 : ℝ)) (b := supNormOn T_end u₀))
  let Cnat : ℕ := max ⌈C⌉₊ 1
  have hCnat1 : 1 ≤ Cnat := le_max_right _ _
  have hC_le_Cnat : C ≤ (Cnat : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast le_max_left ⌈C⌉₊ 1)
  let M_K : ℕ := max ⌈mTilde * K⌉₊ 1
  have hmK_le : mTilde * K ≤ (M_K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
  let r₀ : ℕ := max (2 * r₁) (max (4 * M_K) (4 * (max ⌈mTilde⌉₊ 1) * (2 * Cnat) ^ 2))
  have hr₀_2 : 2 ≤ r₀ := by
    have : 2 ≤ 2 * r₁ := by omega
    exact this.trans (le_max_left _ _)
  have hr₁_le_r₀ : r₁ ≤ r₀ := by
    have : r₁ ≤ 2 * r₁ := by omega
    exact this.trans (le_max_left _ _)
  have hmK_r₀ : 2 * (mTilde * K) ≤ (r₀ : ℝ) := by
    have h1 : 4 * M_K ≤ r₀ := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : 2 * (mTilde * K) ≤ 2 * (M_K : ℝ) := by linarith
    have h3 : (2 * M_K : ℕ) ≤ r₀ := by omega
    exact h2.trans (by exact_mod_cast h3)
  have hmT_le_nat : mTilde ≤ ((max ⌈mTilde⌉₊ 1 : ℕ) : ℝ) :=
    (Nat.le_ceil mTilde).trans (by exact_mod_cast le_max_left _ _)
  have hCtilde_r₀ : 2 * mTilde * ((2 * Cnat : ℝ) ^ 2) ≤ (r₀ : ℝ) := by
    have h1 : 4 * (max ⌈mTilde⌉₊ 1) * (2 * Cnat) ^ 2 ≤ r₀ :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h2 : (4 * (max ⌈mTilde⌉₊ 1) * (2 * Cnat) ^ 2 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast h1
    have h3 : 2 * mTilde * ((2 * Cnat : ℝ) ^ 2) ≤
        2 * ((max ⌈mTilde⌉₊ 1 : ℕ) : ℝ) * ((2 * Cnat : ℝ) ^ 2) := by
      gcongr
    have h4 : (0 : ℝ) ≤ ((max ⌈mTilde⌉₊ 1 : ℕ) : ℝ) * ((2 * Cnat : ℝ) ^ 2) := by positivity
    linarith
  have hS_bd : ∀ α : ℕ →₀ ℕ, ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T_end →
      ‖propagatorEvolOp T a u₀ T_end α t s‖ ≤ m * Real.exp (max wΦ 0 * T_end) := by
    intro α t s hs hst ht
    refine (norm_propagatorEvolOp_le hgrowth ha hu₀_cont α hs hst ht).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hm0
    have hts : t - s ≤ T_end := by linarith
    have hnonneg : 0 ≤ max wΦ 0 := le_max_right _ _
    calc wΦ * (t - s) ≤ max wΦ 0 * (t - s) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      _ ≤ max wΦ 0 * T_end := mul_le_mul_of_nonneg_left hts hnonneg
  have hL_step1 : ∀ α : ℕ →₀ ℕ, α ≠ 0 →
      supNormOn T_end (u α) ≤
        mTilde * (K * (miFact α : ℝ) * (((r₁ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) *
          (twoN α : ℝ) ^ p₁ + supNormOn T_end (fun t ↦ wickRemainder a (fun β ↦ u β t) α)) := by
    intro α hα
    refine supNormOn_le_of_forall hT fun t ht ↦ ?_
    have hu_eq : u α t = propagatorEvolOp T a u₀ T_end α t 0 (u_init α) +
        ∫ s in (0 : ℝ)..t, propagatorEvolOp T a u₀ T_end α t s
          (wickRemainder a (fun β ↦ u β s) α + f α s) := by
      change propagatorCoeff T a u_init f T_end u₀ α t = _
      rw [propagatorCoeff_ne_zero T a u_init f T_end u₀ hα, pertVariationOfConstants_apply]
    have hB_cont : ContinuousOn (pertMulOp a u₀) (Set.Icc 0 T_end) :=
      (c1On_pertMulOp ha hu₀).1
    have hrec_c1 : ∀ β : ℕ →₀ ℕ, miLen β < miLen α →
        ∃ u' : ℝ → X, ContinuousOn u' (Set.Icc 0 T_end) ∧
          ∀ τ ∈ Set.Icc 0 T_end, HasDerivWithinAt (u β) (u' τ) (Set.Icc 0 T_end) τ := by
      intro β hβ
      by_cases hβ0 : β = 0
      · subst hβ0; simpa [u, propagatorCoeff_zero] using hu₀.exists_c1Deriv
      · obtain ⟨_, u', hu'c, hu'd⟩ := isC1PerturbedClassicalSolution_iff.mp
          (lemma_2_1_c1ClassicalSol hT ha hA1 hA2 hA3 hu₀ β hβ0)
        exact ⟨u', hu'c, fun τ hτ ↦ (hu'd τ hτ).choose_spec.1⟩
    have hrem_cont : ContinuousOn
        (fun s ↦ wickRemainder a (fun β ↦ u β s) α) (Set.Icc 0 T_end) :=
      (c1On_wickRemainder ha hrec_c1).1
    have hforcing_cont : ContinuousOn
        (fun s ↦ wickRemainder a (fun β ↦ u β s) α + f α s) (Set.Icc 0 T_end) := by
      obtain ⟨r_f, hr_f, _, _, hf_c1⟩ := inGenProcessC1Union_iff.mp (assumptionA3_iff.mp hA3)
      have hf_cont : ContinuousOn (f α) (Set.Icc 0 T_end) :=
        (inGenProcessC0_iff.mp (hf_c1.inGenProcessC0 hr_f)).1 α
      exact hrem_cont.add hf_cont
    have hint_g : IntervalIntegrable
        (fun s ↦ propagatorEvolOp T a u₀ T_end α t s (wickRemainder a (fun β ↦ u β s) α + f α s))
        volume 0 t := by
      simp_rw [propagatorEvolOp_apply]
      exact (continuousOn_pertEvolOp_apply_right (T α) hB_cont ht
        (hforcing_cont.mono (Set.Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
    have h_init_le : ‖propagatorEvolOp T a u₀ T_end α t 0 (u_init α)‖ ≤
        m * Real.exp (max wΦ 0 * T_end) * ‖u_init α‖ :=
      ((propagatorEvolOp T a u₀ T_end α t 0).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hS_bd α t 0 le_rfl ht.1 ht.2) (norm_nonneg _))
    let Cg : ℝ := supNormOn T_end (fun s ↦ wickRemainder a (fun β ↦ u β s) α) +
        K * (miFact α : ℝ) * (((r₁ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) * (twoN α : ℝ) ^ p₁
    have hCg_nn : 0 ≤ Cg := add_nonneg (supNormOn_nonneg T_end _) (by positivity)
    have h_int_bd : ∀ s ∈ Set.Icc 0 t,
        ‖propagatorEvolOp T a u₀ T_end α t s (wickRemainder a (fun β ↦ u β s) α + f α s)‖ ≤
          m * Real.exp (max wΦ 0 * T_end) * Cg := by
      intro s hs
      have hs_icc : s ∈ Set.Icc 0 T_end := ⟨hs.1, hs.2.trans ht.2⟩
      have hs1 : ‖wickRemainder a (fun β ↦ u β s) α + f α s‖ ≤ Cg := by
        refine (norm_add_le _ _).trans (add_le_add ?_ (hbf α s hs_icc))
        exact norm_le_supNormOn_of_continuousOn hrem_cont hs_icc
      exact ((propagatorEvolOp T a u₀ T_end α t s).le_opNorm _).trans
        (mul_le_mul (hS_bd α t s hs.1 hs.2 ht.2) hs1 (norm_nonneg _) (by positivity))
    have h_int_le : ‖∫ s in (0 : ℝ)..t, propagatorEvolOp T a u₀ T_end α t s
        (wickRemainder a (fun β ↦ u β s) α + f α s)‖ ≤
        T_end * (m * Real.exp (max wΦ 0 * T_end) * Cg) := by
      have h1 := (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
        (intervalIntegral.integral_mono_on ht.1 hint_g.norm intervalIntegrable_const h_int_bd)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right ht.2 (by positivity))
    calc ‖u α t‖ ≤ ‖propagatorEvolOp T a u₀ T_end α t 0 (u_init α)‖ +
          ‖∫ s in (0 : ℝ)..t, propagatorEvolOp T a u₀ T_end α t s
            (wickRemainder a (fun β ↦ u β s) α + f α s)‖ := by
          rw [hu_eq]; exact norm_add_le _ _
      _ ≤ m * Real.exp (max wΦ 0 * T_end) * ‖u_init α‖ +
            T_end * (m * Real.exp (max wΦ 0 * T_end) * Cg) := add_le_add h_init_le h_int_le
      _ ≤ m * Real.exp (max wΦ 0 * T_end) *
            (K * (miFact α : ℝ) * (((r₁ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) *
              (twoN α : ℝ) ^ p₁) +
            T_end * (m * Real.exp (max wΦ 0 * T_end) * Cg) := by
          gcongr; exact hbu α
      _ = m * (1 + T_end) * Real.exp (max wΦ 0 * T_end) *
            (K * (miFact α : ℝ) * (((r₁ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) *
              (twoN α : ℝ) ^ p₁) +
            m * T_end * Real.exp (max wΦ 0 * T_end) *
              supNormOn T_end (fun s ↦ wickRemainder a (fun β ↦ u β s) α) := by
          dsimp [Cg]; ring
      _ ≤ mTilde * (K * (miFact α : ℝ) * (((r₁ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) *
            (twoN α : ℝ) ^ p₁ + supNormOn T_end (fun t ↦ wickRemainder a (fun β ↦ u β t) α)) := by
          have hnn : 0 ≤ supNormOn T_end (fun t ↦ wickRemainder a (fun β ↦ u β t) α) :=
            supNormOn_nonneg T_end _
          have hmle : m * T_end * Real.exp (max wΦ 0 * T_end) ≤ mTilde := by
            dsimp [mTilde]
            have hexp : 0 ≤ Real.exp (max wΦ 0 * T_end) := (Real.exp_pos _).le
            nlinarith
          dsimp [mTilde] at hmle ⊢
          nlinarith
  have hind : ∀ n : ℕ, 1 ≤ n → ∀ α : ℕ →₀ ℕ, miLen α = n →
      supNormOn T_end (u α) ≤
        (miFact α : ℝ) * (twoN α : ℝ) ^ p₁ * (((r₀ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn α hlen
      have hα : α ≠ 0 := miLen_pos_iff.mp (by omega)
      rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
      · have hrem0 : (fun t ↦ wickRemainder a (fun β ↦ u β t) α) = fun _ ↦ 0 := by
          ext t; exact wickRemainder_eq_zero_of_miLen_eq_one a _ hlen
        have hsup0 : supNormOn T_end (fun t ↦ wickRemainder a (fun β ↦ u β t) α) = 0 := by
          rw [hrem0]; simp [supNormOn_apply, nonempty_Icc.mpr hT]
        have h1 := (hL_step1 α hα).trans_eq (by rw [hsup0, add_zero])
        have hfac_div : mTilde * K * (((r₁ ^ (1 : ℕ)).factorial : ℕ) : ℝ) ≤
            (((r₀ ^ (1 : ℕ)).factorial : ℕ) : ℝ) := by
          have h2 : (((r₁ ^ 1).factorial : ℕ) : ℝ) ≤ (((r₀ ^ 1).factorial : ℕ) : ℝ) / (r₀ : ℝ) := by
            rw [pow_one, pow_one, le_div_iff₀ (by positivity)]
            have : (r₁.factorial * r₀ : ℕ) ≤ r₀.factorial := by
              have h2r : 2 * r₁ ≤ r₀ := le_max_left _ _
              have hr0_1 : r₁ ≤ r₀ - 1 := by omega
              have hle_pred : r₁.factorial ≤ (r₀ - 1).factorial := Nat.factorial_le hr0_1
              have hmul : (r₀ - 1).factorial * r₀ = r₀.factorial := by
                obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ r₀)
                rw [hk, Nat.add_sub_cancel, mul_comm, Nat.factorial_succ]
              exact (Nat.mul_le_mul_right r₀ hle_pred).trans_eq hmul
            exact_mod_cast this
          calc mTilde * K * (((r₁ ^ 1).factorial : ℕ) : ℝ)
              ≤ (r₀ : ℝ) * ((((r₀ ^ 1).factorial : ℕ) : ℝ) / (r₀ : ℝ)) := by
                refine mul_le_mul (by linarith) h2 (Nat.cast_nonneg _) (by positivity)
            _ = (((r₀ ^ 1).factorial : ℕ) : ℝ) := mul_div_cancel₀ _ (by positivity)
        have h1' : mTilde * (K * (miFact α : ℝ) * (((r₁ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) *
            (twoN α : ℝ) ^ p₁) =
            (miFact α : ℝ) * (twoN α : ℝ) ^ p₁ *
              (mTilde * K * (((r₁ ^ 1).factorial : ℕ) : ℝ)) := by
          rw [hlen, one_pow]; ring
        rw [h1'] at h1
        refine h1.trans ?_
        rw [hlen, one_pow]
        gcongr
      · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
        have hrem_bd : supNormOn T_end (fun t ↦ wickRemainder a (fun β ↦ u β t) α) ≤
            ∑ k ∈ Finset.Icc 2 (n' + 1),
              C ^ k * ∑ δ ∈ orderedDecomp α k,
                (miFact α : ℝ) * (twoN α : ℝ) ^ p₁ *
                  ((((r₀ ^ ((n' ^ 3 + 1 : ℕ) : ℕ)).factorial : ℕ) : ℝ)) := by
          refine supNormOn_le_of_forall hT fun t ht ↦ ?_
          refine (norm_wickRemainder_le ha (fun β ↦ u β t) α).trans ?_
          rw [hlen]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          have hu0_norm : ‖u 0 t‖ ∈ Set.Icc (0 : ℝ) (supNormOn T_end u₀) :=
            ⟨norm_nonneg _, by
              simpa [u, propagatorCoeff_zero] using norm_le_supNormOn_of_continuousOn hu₀_cont ht⟩
          have hCk : majorantDeriv a k ‖u 0 t‖ / (Nat.factorial k : ℝ) ≤ C ^ k := by
            have h := hC_bd k (by omega) ‖u 0 t‖ hu0_norm
            rwa [abs_of_nonneg (majorantDeriv_nonneg a k (norm_nonneg _))] at h
          have hsum_δ : ∑ δ ∈ orderedDecomp α k, ∏ i : Fin k, ‖u (δ i) t‖ ≤
              ∑ δ ∈ orderedDecomp α k,
                (miFact α : ℝ) * (twoN α : ℝ) ^ p₁ *
                  ((((r₀ ^ ((n' ^ 3 + 1 : ℕ) : ℕ)).factorial : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun δ hδ ↦ ?_
            have hδ' := mem_orderedDecomp.mp hδ
            have hlen_lt : ∀ i : Fin k, miLen (δ i) < n' + 1 := fun i ↦ by
              have := congrArg miLen hδ'.1
              rw [miLen_sum, hlen] at this
              have hi_pos : 1 ≤ miLen (δ i) := miLen_pos_iff.mpr (hδ'.2 i)
              have hk2 : 2 ≤ k := hk.1
              have hj_ne : ∃ j : Fin k, j ≠ i := by
                by_cases hi : i.1 = 0
                · exact ⟨⟨1, by omega⟩, fun h ↦ by
                    have hval : (1 : ℕ) = i.1 := congrArg Fin.val h
                    omega⟩
                · exact ⟨⟨0, by omega⟩, fun h ↦ hi (congrArg Fin.val h).symm⟩
              obtain ⟨j, hj⟩ := hj_ne
              have hj_pos : 1 ≤ miLen (δ j) := miLen_pos_iff.mpr (hδ'.2 j)
              have h2sum : miLen (δ i) + miLen (δ j) ≤ ∑ l : Fin k, miLen (δ l) := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
                exact Nat.add_le_add_left
                  (Finset.single_le_sum (f := fun l : Fin k ↦ miLen (δ l))
                    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)) _
              omega
            have h_each : ∀ i : Fin k, ‖u (δ i) t‖ ≤
                (miFact (δ i) : ℝ) * (twoN (δ i) : ℝ) ^ p₁ *
                  (((r₀ ^ (miLen (δ i) ^ 3)).factorial : ℕ) : ℝ) := fun i ↦ by
              have hcont_i : ContinuousOn (u (δ i)) (Set.Icc 0 T_end) :=
                (lemma_2_1_c1ClassicalSol hT ha hA1 hA2 hA3 hu₀ (δ i)
                  (hδ'.2 i)).isPerturbedClassicalSolution.continuousOn
              refine (norm_le_supNormOn_of_continuousOn hcont_i ht).trans ?_
              exact ih (miLen (δ i)) (hlen_lt i) (miLen_pos_iff.mpr (hδ'.2 i)) (δ i) rfl
            refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ h_each i).trans ?_
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
            have hfact_prod : (∏ i : Fin k, (miFact (δ i) : ℝ)) ≤ (miFact α : ℝ) := by
              exact_mod_cast (hδ'.1 ▸ miFact_prod_le_sum Finset.univ δ)
            have htwoN_prod : (∏ i : Fin k, (twoN (δ i) : ℝ) ^ p₁) = (twoN α : ℝ) ^ p₁ := by
              rw [← twoN_rpow_sum, hδ'.1]
            have hcube_prod :
                ∏ i : Fin k, (((r₀ ^ (miLen (δ i) ^ 3)).factorial : ℕ) : ℝ) ≤
                  (((r₀ ^ ((n' ^ 3 + 1 : ℕ) : ℕ)).factorial : ℕ) : ℝ) := by
              have hnat : ∏ i : Fin k, (r₀ ^ (miLen (δ i) ^ 3)).factorial ≤
                  (r₀ ^ ((∑ i : Fin k, miLen (δ i) - 1) ^ 3 + 1)).factorial :=
                nat_factorial_pow_cube_prod_le Finset.univ hr₀_2 (fun i ↦ miLen (δ i))
                  (by simpa using hk.1) (fun i _ ↦ miLen_pos_iff.mpr (hδ'.2 i))
              have hsum_eq : ∑ i : Fin k, miLen (δ i) = n' + 1 := by
                rw [← miLen_sum, hδ'.1, hlen]
              rw [hsum_eq, Nat.add_sub_cancel] at hnat
              exact_mod_cast hnat
            have hm_nn : 0 ≤ (miFact α : ℝ) := Nat.cast_nonneg _
            have hN_nn : 0 ≤ (twoN α : ℝ) ^ p₁ := (twoN_rpow_pos _ _).le
            have hf_nn : 0 ≤ (((r₀ ^ (n' ^ 3 + 1)).factorial : ℕ) : ℝ) := Nat.cast_nonneg _
            exact mul_le_mul (mul_le_mul hfact_prod htwoN_prod.le (Finset.prod_nonneg fun _ _ ↦
              (twoN_rpow_pos _ _).le) hm_nn) hcube_prod (Finset.prod_nonneg fun _ _ ↦
                Nat.cast_nonneg _) (mul_nonneg hm_nn hN_nn)
          exact mul_le_mul hCk hsum_δ
            (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            (pow_nonneg hC.le k)
        have hrem_bd' : supNormOn T_end (fun t ↦ wickRemainder a (fun β ↦ u β t) α) ≤
            (miFact α : ℝ) * (twoN α : ℝ) ^ p₁ *
              (((r₀ ^ (n' ^ 3 + 1)).factorial : ℕ) : ℝ) *
                ((2 * Cnat : ℝ) ^ ((n' + 1) ^ 2 + (n' + 1))) := by
          have hsum_bd : ∑ k ∈ Finset.Icc 2 (n' + 1),
              C ^ k * ∑ _δ ∈ orderedDecomp α k,
                (miFact α : ℝ) * (twoN α : ℝ) ^ p₁ *
                  (((r₀ ^ (n' ^ 3 + 1)).factorial : ℕ) : ℝ) ≤
              (miFact α : ℝ) * (twoN α : ℝ) ^ p₁ *
                (((r₀ ^ (n' ^ 3 + 1)).factorial : ℕ) : ℝ) *
                  ((2 * Cnat : ℝ) ^ ((n' + 1) ^ 2 + (n' + 1))) := by
            have hcard_le : ∀ k ∈ Finset.Icc 2 (n' + 1),
                ((orderedDecomp α k).card : ℝ) ≤ (2 : ℝ) ^ (k * (n' + 1)) := by
              intro k hk
              rw [Finset.mem_Icc] at hk
              exact_mod_cast (orderedDecomp_card_le hα (by omega) (by rw [hlen]; exact hk.2)).trans
                (by rw [hlen])
            have hterm_le : ∀ k ∈ Finset.Icc 2 (n' + 1),
                C ^ k * ∑ _δ ∈ orderedDecomp α k,
                  (miFact α : ℝ) * (twoN α : ℝ) ^ p₁ *
                    (((r₀ ^ (n' ^ 3 + 1)).factorial : ℕ) : ℝ) ≤
                ((miFact α : ℝ) * (twoN α : ℝ) ^ p₁ *
                  (((r₀ ^ (n' ^ 3 + 1)).factorial : ℕ) : ℝ)) *
                    ((Cnat * (2 ^ (n' + 1)) : ℕ) : ℝ) ^ k := by
              intro k hk
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcard := hcard_le k hk
              have hCk : C ^ k ≤ (Cnat : ℝ) ^ k := pow_le_pow_left₀ hC.le hC_le_Cnat k
              have hpow2 : (2 : ℝ) ^ (k * (n' + 1)) = ((2 : ℝ) ^ (n' + 1)) ^ k := by
                rw [← pow_mul, mul_comm]
              calc C ^ k * (((orderedDecomp α k).card : ℝ) *
                    ((miFact α : ℝ) * (twoN α : ℝ) ^ p₁ *
                      (((r₀ ^ (n' ^ 3 + 1)).factorial : ℕ) : ℝ)))
                  ≤ (Cnat : ℝ) ^ k * ((2 : ℝ) ^ (k * (n' + 1)) *
                      ((miFact α : ℝ) * (twoN α : ℝ) ^ p₁ *
                        (((r₀ ^ (n' ^ 3 + 1)).factorial : ℕ) : ℝ))) := by gcongr
                _ = ((miFact α : ℝ) * (twoN α : ℝ) ^ p₁ *
                      (((r₀ ^ (n' ^ 3 + 1)).factorial : ℕ) : ℝ)) *
                      (((Cnat : ℝ) * (2 : ℝ) ^ (n' + 1)) ^ k) := by
                    rw [hpow2, mul_pow]; ring
                _ = _ := by push_cast; rfl
            refine (Finset.sum_le_sum hterm_le).trans ?_
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact_mod_cast nat_sum_ge_two_le_pow_sq (m := Cnat) (N := n' + 1) (by omega)
          exact hrem_bd.trans hsum_bd
        have hstep1 := hL_step1 α hα
        have hn1_pos : 1 ≤ n' + 1 := by omega
        have hn1_ge2 : 2 ≤ n' + 1 := by omega
        have hterm1 : mTilde * K * (((r₁ ^ ((n' + 1) ^ 3)).factorial : ℕ) : ℝ) ≤
            (1 / 2 : ℝ) * (((r₀ ^ ((n' + 1) ^ 3)).factorial : ℕ) : ℝ) := by
          have h1 : (((r₁ ^ ((n' + 1) ^ 3)).factorial : ℕ) : ℝ) ≤
              (((r₀ ^ ((n' + 1) ^ 3)).factorial : ℕ) : ℝ) / (r₀ : ℝ) := by
            rw [le_div_iff₀ (by positivity)]
            have hfact_mono : (r₁ ^ ((n' + 1) ^ 3)).factorial * r₀ ≤
                (r₀ ^ ((n' + 1) ^ 3)).factorial := by
              have hexp : 1 ≤ (n' + 1) ^ 3 := Nat.pow_pos hn1_pos
              have hpow_le : r₁ ^ ((n' + 1) ^ 3) ≤ r₀ ^ ((n' + 1) ^ 3) - 1 := by
                have h2r : 2 * r₁ ≤ r₀ := le_max_left _ _
                have hr_pow : 2 * r₁ ^ ((n' + 1) ^ 3) ≤ r₀ ^ ((n' + 1) ^ 3) := by
                  calc 2 * r₁ ^ ((n' + 1) ^ 3) ≤ 2 ^ ((n' + 1) ^ 3) * r₁ ^ ((n' + 1) ^ 3) :=
                        Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.ne_of_gt hexp) 2)
                    _ = (2 * r₁) ^ ((n' + 1) ^ 3) := (mul_pow _ _ _).symm
                    _ ≤ r₀ ^ ((n' + 1) ^ 3) := Nat.pow_le_pow_left h2r _
                have hr₁_pos : 1 ≤ r₁ ^ ((n' + 1) ^ 3) := Nat.pow_pos (by omega)
                omega
              have hle_r₀ : r₀ ≤ r₀ ^ ((n' + 1) ^ 3) := Nat.le_self_pow (Nat.ne_of_gt hexp) r₀
              have hpred_mul : (r₀ ^ ((n' + 1) ^ 3) - 1).factorial * (r₀ ^ ((n' + 1) ^ 3)) =
                  (r₀ ^ ((n' + 1) ^ 3)).factorial := by
                have hne : r₀ ^ ((n' + 1) ^ 3) ≠ 0 := by positivity
                obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hne)
                rw [hk, Nat.add_sub_cancel, mul_comm, Nat.factorial_succ]
              exact (Nat.mul_le_mul (Nat.factorial_le hpow_le) hle_r₀).trans_eq hpred_mul
            exact_mod_cast hfact_mono
          calc mTilde * K * (((r₁ ^ ((n' + 1) ^ 3)).factorial : ℕ) : ℝ)
              ≤ ((r₀ : ℝ) / 2) * ((((r₀ ^ ((n' + 1) ^ 3)).factorial : ℕ) : ℝ) / (r₀ : ℝ)) :=
                mul_le_mul (by linarith) h1 (Nat.cast_nonneg _) (by positivity)
            _ = (1 / 2 : ℝ) * (((r₀ ^ ((n' + 1) ^ 3)).factorial : ℕ) : ℝ) := by
                field_simp [(by positivity : (r₀ : ℝ) ≠ 0)]
        have hterm2 : mTilde * (((r₀ ^ (n' ^ 3 + 1)).factorial : ℕ) : ℝ) *
            ((2 * Cnat : ℝ) ^ ((n' + 1) ^ 2 + (n' + 1))) ≤
            (1 / 2 : ℝ) * (((r₀ ^ ((n' + 1) ^ 3)).factorial : ℕ) : ℝ) := by
          have hexp_sq : (n' + 1) ^ 2 + (n' + 1) ≤ 2 * (n' + 1) ^ 2 := by
            have : n' + 1 ≤ (n' + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
            omega
          have h2C_ge1 : (1 : ℝ) ≤ (2 * Cnat : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * Cnat)
          have hpowC : ((2 * Cnat : ℝ) ^ ((n' + 1) ^ 2 + (n' + 1))) ≤
              ((2 * Cnat : ℝ) ^ 2) ^ ((n' + 1) ^ 2) := by
            rw [← pow_mul]
            exact pow_le_pow_right₀ h2C_ge1 hexp_sq
          have hmT_le_prod : mTilde * (((2 * Cnat : ℝ) ^ 2) ^ ((n' + 1) ^ 2)) ≤
              (r₀ / 2 : ℝ) ^ ((n' + 1) ^ 2) := by
            have hmT_ge : (1 : ℝ) ≤ (1 : ℝ) := le_rfl
            have hbase : 2 * mTilde * ((2 * Cnat : ℝ) ^ 2) ≤ (r₀ : ℝ) := hCtilde_r₀
            have h1_le_sq : 1 ≤ (n' + 1) ^ 2 := Nat.pow_pos hn1_pos
            have hprod_le : mTilde * (((2 * Cnat : ℝ) ^ 2) ^ ((n' + 1) ^ 2)) ≤
                (max mTilde 1 * ((2 * Cnat : ℝ) ^ 2)) ^ ((n' + 1) ^ 2) := by
              rw [mul_pow (max mTilde 1) ((2 * Cnat : ℝ) ^ 2) ((n' + 1) ^ 2)]
              exact mul_le_mul ((le_max_left mTilde 1).trans
                (le_self_pow₀ (le_max_right mTilde 1) (Nat.ne_of_gt h1_le_sq))) le_rfl
                (by positivity) (by positivity)
            have hbase' : max mTilde 1 * ((2 * Cnat : ℝ) ^ 2) ≤ r₀ / 2 := by
              have hC2_ge4 : (4 : ℝ) ≤ (2 * Cnat : ℝ) ^ 2 := by
                have : (2 : ℝ) ≤ (2 * Cnat : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * Cnat)
                nlinarith
              have hmax_le : 1 * ((2 * Cnat : ℝ) ^ 2) ≤ (r₀ : ℝ) / 2 := by
                have h24 : (4 * (max ⌈mTilde⌉₊ 1) * (2 * Cnat) ^ 2 : ℝ) ≤ (r₀ : ℝ) := by
                  exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _))
                have hmax1 : (1 : ℝ) ≤ ((max ⌈mTilde⌉₊ 1 : ℕ) : ℝ) := by
                  exact_mod_cast (le_max_right ⌈mTilde⌉₊ 1)
                nlinarith
              rcases le_total mTilde 1 with hmle | hmge
              · rwa [max_eq_right hmle]
              · rw [max_eq_left hmge]; linarith
            exact hprod_le.trans (pow_le_pow_left₀ (by positivity) hbase' _)
          have hfact_step : ((r₀ ^ ((n' + 1) ^ 2) : ℕ) : ℝ) *
              (((r₀ ^ (n' ^ 3 + 1)).factorial : ℕ) : ℝ) ≤
              (((r₀ ^ ((n' + 1) ^ 3)).factorial : ℕ) : ℝ) := by
            have hnat_step : r₀ ^ ((n' + 1) ^ 2) * (r₀ ^ (n' ^ 3 + 1)).factorial ≤
                (r₀ ^ ((n' + 1) ^ 3)).factorial := by
              have hn'_pos : 1 ≤ n' := by omega
              have h1 : r₀ ^ ((n' + 1) ^ 2) ≤ r₀ ^ ((n' + 1) ^ 3 - n' ^ 3 - 1) :=
                Nat.pow_le_pow_right (by omega) (nat_sq_succ_le_diff_cube hn'_pos)
              have h2 : r₀ ^ ((n' + 1) ^ 3 - n' ^ 3 - 1) ≤
                  (r₀ ^ ((n' + 1) ^ 3 - n' ^ 3 - 1)).factorial := Nat.self_le_factorial _
              exact (Nat.mul_le_mul_right _ (h1.trans h2)).trans
                (by rw [mul_comm]; exact nat_factorial_step2_mul_le hr₀_2 hn'_pos)
            exact_mod_cast hnat_step
          have hr0_pow : (r₀ / 2 : ℝ) ^ ((n' + 1) ^ 2) ≤
              (1 / 2 : ℝ) * ((r₀ ^ ((n' + 1) ^ 2) : ℕ) : ℝ) := by
            rw [div_pow, div_eq_mul_inv, mul_comm ((r₀ : ℝ) ^ ((n' + 1) ^ 2))]
            push_cast
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
            exact_mod_cast (by norm_num : 2 ≤ 2 ^ 1).trans
              (Nat.pow_le_pow_right (by norm_num) (Nat.pow_pos hn1_pos))
          calc mTilde * (((r₀ ^ (n' ^ 3 + 1)).factorial : ℕ) : ℝ) *
                ((2 * Cnat : ℝ) ^ ((n' + 1) ^ 2 + (n' + 1)))
              ≤ (mTilde * (((2 * Cnat : ℝ) ^ 2) ^ ((n' + 1) ^ 2))) *
                  (((r₀ ^ (n' ^ 3 + 1)).factorial : ℕ) : ℝ) := by
                calc mTilde * (((r₀ ^ (n' ^ 3 + 1)).factorial : ℕ) : ℝ) *
                      ((2 * Cnat : ℝ) ^ ((n' + 1) ^ 2 + (n' + 1)))
                    = (mTilde * ((2 * Cnat : ℝ) ^ ((n' + 1) ^ 2 + (n' + 1)))) *
                        (((r₀ ^ (n' ^ 3 + 1)).factorial : ℕ) : ℝ) := by ring
                  _ ≤ (mTilde * (((2 * Cnat : ℝ) ^ 2) ^ ((n' + 1) ^ 2))) *
                        (((r₀ ^ (n' ^ 3 + 1)).factorial : ℕ) : ℝ) := by gcongr
            _ ≤ (1 / 2 : ℝ) * ((r₀ ^ ((n' + 1) ^ 2) : ℕ) : ℝ) *
                  (((r₀ ^ (n' ^ 3 + 1)).factorial : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right (hmT_le_prod.trans hr0_pow) (by positivity)
            _ = (1 / 2 : ℝ) * (((r₀ ^ ((n' + 1) ^ 2) : ℕ) : ℝ) *
                  (((r₀ ^ (n' ^ 3 + 1)).factorial : ℕ) : ℝ)) := by ring
            _ ≤ (1 / 2 : ℝ) * (((r₀ ^ ((n' + 1) ^ 3)).factorial : ℕ) : ℝ) := by
                gcongr
        calc supNormOn T_end (u α)
            ≤ mTilde * (K * (miFact α : ℝ) * (((r₁ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) *
                (twoN α : ℝ) ^ p₁ +
                supNormOn T_end (fun t ↦ wickRemainder a (fun β ↦ u β t) α)) := hstep1
          _ ≤ mTilde * (K * (miFact α : ℝ) * (((r₁ ^ ((n' + 1) ^ 3)).factorial : ℕ) : ℝ) *
                (twoN α : ℝ) ^ p₁ +
                (miFact α : ℝ) * (twoN α : ℝ) ^ p₁ *
                  (((r₀ ^ (n' ^ 3 + 1)).factorial : ℕ) : ℝ) *
                    ((2 * Cnat : ℝ) ^ ((n' + 1) ^ 2 + (n' + 1)))) := by
              rw [hlen]; gcongr
          _ = (miFact α : ℝ) * (twoN α : ℝ) ^ p₁ *
                (mTilde * K * (((r₁ ^ ((n' + 1) ^ 3)).factorial : ℕ) : ℝ) +
                  mTilde * (((r₀ ^ (n' ^ 3 + 1)).factorial : ℕ) : ℝ) *
                    ((2 * Cnat : ℝ) ^ ((n' + 1) ^ 2 + (n' + 1)))) := by ring
          _ ≤ (miFact α : ℝ) * (twoN α : ℝ) ^ p₁ *
                ((1 / 2 : ℝ) * (((r₀ ^ ((n' + 1) ^ 3)).factorial : ℕ) : ℝ) +
                  (1 / 2 : ℝ) * (((r₀ ^ ((n' + 1) ^ 3)).factorial : ℕ) : ℝ)) := by
              gcongr
          _ = (miFact α : ℝ) * (twoN α : ℝ) ^ p₁ *
                (((r₀ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) := by
              rw [hlen]; ring
  exact ⟨r₀, p₁, hr₀_2, hp₁, fun α hα ↦ hind (miLen α) (miLen_pos_iff.mpr hα) α rfl⟩

/-- **Theorem 2.1 (Step 3 Hida-Hilbert convergence, `\eqref{cilj sp}`, `main.tex:835-854`)**:
under `(A1)–(A3)`, for every zero-mode classical solution `u₀` of `\eqref{nelinearna det}`, the
recursively constructed process `propagatorCoeff T a u_init f T_end u₀` belongs to
`C([0, T_end], X) ⊗ (FS)'` (`InGenProcessC0Union T_end`). -/
theorem theorem_2_1_inGenProcessC0 {T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X}
    {a : ℕ → X} {u_init : (ℕ →₀ ℕ) → X} {f : (ℕ →₀ ℕ) → ℝ → X}
    {T_end : ℝ} (hT : 0 ≤ T_end) (ha : IsEntireCoeffSeq a)
    (hA1 : AssumptionA1 T) (hA2 : AssumptionA2 T u_init) (hA3 : AssumptionA3 T_end f)
    {u₀ : ℝ → X} (hu₀ : IsZeroModeClassicalSol (T 0) a (f 0) T_end (u_init 0) u₀) :
    InGenProcessC0Union T_end (propagatorCoeff T a u_init f T_end u₀) := by
  let u := propagatorCoeff T a u_init f T_end u₀
  obtain ⟨r₀, p₀, hr₀, hp₀, hubd⟩ := theorem_2_1_supNorm_bound hT ha hA1 hA2 hA3 hu₀
  let s : ℕ := r₀ ^ 5
  let q : ℝ := 2 * p₀ + 2
  have hs2 : 2 ≤ s := hr₀.trans (Nat.le_self_pow (by norm_num) r₀)
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  rw [inGenProcessC0Union_iff]
  refine ⟨(s : ℝ), hs_real, q, hq0, inGenProcessC0_iff.mpr ⟨fun α ↦ ?_, ?_⟩⟩
  · by_cases hα : α = 0
    · subst hα; simpa [u, propagatorCoeff_zero] using hu₀.continuousOn
    · exact (lemma_2_1_c1ClassicalSol hT ha hA1 hA2 hA3 hu₀ α
        hα).isPerturbedClassicalSolution.continuousOn
  · change Summable fun α : ℕ →₀ ℕ ↦ supNormOn T_end (u α) ^ 2 * hidaDualWeight (s : ℝ) q α
    let c₀ : ℝ := supNormOn T_end u₀ ^ 2
    have h0_sum : Summable (fun α : ℕ →₀ ℕ ↦ if α = 0 then c₀ else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun α hα ↦ by simp [Finset.mem_singleton.not.mp hα]
    have hdom : Summable (fun α : ℕ →₀ ℕ ↦
        (if α = 0 then c₀ else 0) + (twoN α : ℝ) ^ (-2 : ℝ)) :=
      h0_sum.add (summable_twoN_rpow_neg (by norm_num : (1 : ℝ) < 2))
    refine hdom.of_nonneg_of_le (fun α ↦ mul_nonneg (sq_nonneg _)
      (hidaDualWeight_nonneg hs_real α)) fun α ↦ ?_
    by_cases hα : α = 0
    · subst hα
      simp only [u, propagatorCoeff_zero, hidaDualWeight_zero, mul_one, ↓reduceIte]
      have : 0 ≤ (twoN (0 : ℕ →₀ ℕ) : ℝ) ^ (-2 : ℝ) := (twoN_rpow_pos _ _).le
      dsimp [c₀]; linarith
    · have hbd := hubd α hα
      have hsq : supNormOn T_end (u α) ^ 2 ≤
          ((miFact α : ℝ) ^ 2 * (((r₀ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) ^ 2) *
            (twoN α : ℝ) ^ (2 * p₀) := by
        have h1 := pow_le_pow_left₀ (supNormOn_nonneg T_end _) hbd 2
        refine h1.trans_eq ?_
        rw [mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm p₀]
        push_cast; ring
      have hfac_nat : (miFact α) ^ 3 * (r₀ ^ (miLen α ^ 3)).factorial ^ 2 ≤
          ((r₀ ^ 5) ^ (miLen α ^ 3)).factorial := by
        have hm1 : miFact α ≤ (r₀ ^ (miLen α ^ 3)).factorial :=
          miFact_le_pow_cube_factorial hr₀ α
        have hpow_fac : (r₀ ^ (miLen α ^ 3)).factorial ^ 5 ≤
            ((r₀ ^ 5) ^ (miLen α ^ 3)).factorial := by
          have hs_eq : (r₀ ^ 5) ^ (miLen α ^ 3) = r₀ ^ (5 * miLen α ^ 3) := by
            rw [← pow_mul, mul_comm 5]
          rw [hs_eq]
          have hstep : ∀ k : ℕ, 1 ≤ k →
              (r₀ ^ (miLen α ^ 3)).factorial ^ k ≤ (r₀ ^ (k * miLen α ^ 3)).factorial := by
            intro k hk
            induction k with
            | zero => omega
            | succ k ih =>
              rcases eq_or_ne k 0 with rfl | hk0
              · simp
              · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
                rw [pow_succ, Nat.succ_mul]
                have hlen3 : 1 ≤ miLen α ^ 3 := Nat.pow_pos (miLen_pos_iff.mpr hα)
                have h1m : 1 ≤ k * miLen α ^ 3 := Nat.mul_pos (by omega) hlen3
                exact (Nat.mul_le_mul_right _ (ih hk1)).trans
                  (nat_factorial_pow_mul_le hr₀ h1m hlen3)
          exact hstep 5 (by norm_num)
        have hm3 : miFact α ^ 3 ≤ (r₀ ^ (miLen α ^ 3)).factorial ^ 3 :=
          Nat.pow_le_pow_left hm1 3
        calc miFact α ^ 3 * (r₀ ^ (miLen α ^ 3)).factorial ^ 2
            ≤ (r₀ ^ (miLen α ^ 3)).factorial ^ 3 * (r₀ ^ (miLen α ^ 3)).factorial ^ 2 :=
              Nat.mul_le_mul_right _ hm3
          _ = (r₀ ^ (miLen α ^ 3)).factorial ^ 5 := by rw [← pow_add]
          _ ≤ ((r₀ ^ 5) ^ (miLen α ^ 3)).factorial := hpow_fac
      have hfac_real : (miFact α : ℝ) ^ 3 * (((r₀ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) ^ 2 *
          (Real.Gamma ((s : ℝ) ^ (miLen α ^ 3) + 1))⁻¹ ≤ 1 := by
        rw [show (s : ℝ) ^ (miLen α ^ 3) + 1 = ((s ^ (miLen α ^ 3) : ℕ) : ℝ) + 1 by push_cast; rfl,
          Real.Gamma_nat_eq_factorial, ← div_eq_mul_inv, div_le_one (by positivity)]
        exact_mod_cast hfac_nat
      have hN_exp : (twoN α : ℝ) ^ (2 * p₀) * (twoN α : ℝ) ^ (-q) = (twoN α : ℝ) ^ (-2 : ℝ) := by
        rw [← twoN_rpow_add_exp]; congr 1; dsimp [q]; ring
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hα), zero_add]
      calc supNormOn T_end (u α) ^ 2 * hidaDualWeight (s : ℝ) q α
          ≤ (((miFact α : ℝ) ^ 2 * (((r₀ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) ^ 2) *
              (twoN α : ℝ) ^ (2 * p₀)) * hidaDualWeight (s : ℝ) q α :=
            mul_le_mul_of_nonneg_right hsq (hidaDualWeight_nonneg hs_real α)
        _ = ((miFact α : ℝ) ^ 3 * (((r₀ ^ (miLen α ^ 3)).factorial : ℕ) : ℝ) ^ 2 *
              (Real.Gamma ((s : ℝ) ^ (miLen α ^ 3) + 1))⁻¹) *
              ((twoN α : ℝ) ^ (2 * p₀) * (twoN α : ℝ) ^ (-q)) := by
            rw [hidaDualWeight_apply]; ring
        _ ≤ 1 * (twoN α : ℝ) ^ (-2 : ℝ) :=
            mul_le_mul hfac_real hN_exp.le
              (mul_nonneg (twoN_rpow_pos _ _).le (twoN_rpow_pos _ _).le) (by positivity)
        _ = (twoN α : ℝ) ^ (-2 : ℝ) := one_mul _

/-- **Theorem 2.1 (Existence, `main.tex:615-617`)**: under `(A1)–(A4)`, the
nonlinear stochastic evolution equation `\eqref{NLJ}` admits an almost classical solution
`u ∈ C([0, T_end], X) ⊗ (FS)'`. -/
theorem theorem_2_1_exists {T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X}
    {a : ℕ → X} {u_init : (ℕ →₀ ℕ) → X} {f : (ℕ →₀ ℕ) → ℝ → X}
    {T_end : ℝ} (hT : 0 ≤ T_end) (ha : IsEntireCoeffSeq a)
    (hA1 : AssumptionA1 T) (hA2 : AssumptionA2 T u_init) (hA3 : AssumptionA3 T_end f)
    (hA4 : AssumptionA4 T a f T_end u_init) :
    ∃ u : (ℕ →₀ ℕ) → ℝ → X, IsAlmostClassicalSol T a u_init f T_end u := by
  obtain ⟨u₀, hu₀, _⟩ := assumptionA4_iff.mp hA4
  refine ⟨propagatorCoeff T a u_init f T_end u₀, ?_⟩
  rw [isAlmostClassicalSol_iff, isCoordClassicalSol_iff]
  refine ⟨theorem_2_1_inGenProcessC0 hT ha hA1 hA2 hA3 hu₀, ?_, ?_⟩
  · simpa [propagatorCoeff_zero] using hu₀
  · intro α hα
    rw [propagatorCoeff_zero]
    exact lemma_2_1_classicalSol hT ha hA1 hA2 hA3 hu₀ α hα

omit [NormOneClass X] [CompleteSpace X] in
private lemma mem_orderedDecomp_miLen_lt_mt {α : ℕ →₀ ℕ} {k : ℕ} (hk : 2 ≤ k)
    {δ : Fin k → ℕ →₀ ℕ} (hδ : δ ∈ orderedDecomp α k) (i : Fin k) :
    miLen (δ i) < miLen α := by
  rw [mem_orderedDecomp] at hδ
  have hlen : miLen (δ i) + miLen (∑ j ∈ Finset.univ.erase i, δ j) = miLen α := by
    rw [← miLen_add, Finset.add_sum_erase _ _ (Finset.mem_univ i), hδ.1]
  have hcard : 1 ≤ (Finset.univ.erase i : Finset (Fin k)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard
  have hj_pos : 0 < miLen (δ j) := miLen_pos_iff.mpr (hδ.2 j)
  have hsum_pos : 0 < ∑ j' ∈ Finset.univ.erase i, miLen (δ j') :=
    lt_of_lt_of_le hj_pos
      (Finset.single_le_sum (f := fun j' : Fin k ↦ miLen (δ j')) (fun _ _ ↦ Nat.zero_le _) hj)
  rw [miLen_sum] at hlen
  omega

omit [NormOneClass X] [CompleteSpace X] in
private lemma wickRemainder_congr_lt_mt {a : ℕ → X} {u v : (ℕ →₀ ℕ) → X} {α : ℕ →₀ ℕ}
    (huv : ∀ β : ℕ →₀ ℕ, miLen β < miLen α → u β = v β) :
    wickRemainder a u α = wickRemainder a v α := by
  rw [wickRemainder_apply, wickRemainder_apply]
  by_cases hα : α = 0
  · subst hα; simp
  · have hu0 : u 0 = v 0 := huv 0 (by simpa using miLen_pos_iff.mpr hα)
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [hu0]
    congr 1
    exact Finset.sum_congr rfl fun δ hδ ↦ Finset.prod_congr rfl fun i _ ↦
      huv (δ i) (mem_orderedDecomp_miLen_lt_mt hk.1 hδ i)

/-- **Theorem 2.1 (Uniqueness, `main.tex:615-617`)**: under `(A1)–(A4)`, any two
almost classical solutions agree coefficientwise on `[0, T_end]`. -/
theorem theorem_2_1_unique {T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X}
    {a : ℕ → X} {u_init : (ℕ →₀ ℕ) → X} {f : (ℕ →₀ ℕ) → ℝ → X}
    {T_end : ℝ} (hT : 0 ≤ T_end) (ha : IsEntireCoeffSeq a)
    (hA1 : AssumptionA1 T) (hA2 : AssumptionA2 T u_init) (hA3 : AssumptionA3 T_end f)
    (hA4 : AssumptionA4 T a f T_end u_init)
    {u v : (ℕ →₀ ℕ) → ℝ → X}
    (hu : IsAlmostClassicalSol T a u_init f T_end u)
    (hv : IsAlmostClassicalSol T a u_init f T_end v) :
    ∀ α : ℕ →₀ ℕ, Set.EqOn (u α) (v α) (Set.Icc 0 T_end) := by
  obtain ⟨u₀, hu₀, huniq0⟩ := assumptionA4_iff.mp hA4
  have hu0_eq : Set.EqOn (u 0) u₀ (Set.Icc 0 T_end) :=
    huniq0 (u 0) (isCoordClassicalSol_iff.mp (isAlmostClassicalSol_iff.mp hu)).2.1
  have hv0_eq : Set.EqOn (v 0) u₀ (Set.Icc 0 T_end) :=
    huniq0 (v 0) (isCoordClassicalSol_iff.mp (isAlmostClassicalSol_iff.mp hv)).2.1
  have hB : ContinuousOn (pertMulOp a u₀) (Set.Icc 0 T_end) := (c1On_pertMulOp ha hu₀).1
  have h_eq_prop : ∀ w : (ℕ →₀ ℕ) → ℝ → X,
      IsAlmostClassicalSol T a u_init f T_end w →
      Set.EqOn (w 0) u₀ (Set.Icc 0 T_end) →
      ∀ α : ℕ →₀ ℕ, Set.EqOn (w α) (propagatorCoeff T a u_init f T_end u₀ α) (Set.Icc 0 T_end) := by
    intro w hw hw0 α
    induction α using (InvImage.wf miLen Nat.lt_wfRel.wf).induction with
    | h α ih =>
      by_cases hα : α = 0
      · subst hα; intro t ht; rw [propagatorCoeff_zero]; exact hw0 ht
      · have hsol_p := lemma_2_1_classicalSol hT ha hA1 hA2 hA3 hu₀ α hα
        obtain ⟨hwc, hw_start, w', hw'c, hwd⟩ := isPerturbedClassicalSolution_iff.mp
          ((isCoordClassicalSol_iff.mp (isAlmostClassicalSol_iff.mp hw)).2.2 α hα)
        have hrem_eq : ∀ t ∈ Set.Icc 0 T_end,
            wickRemainder a (fun β ↦ w β t) α + f α t =
              wickRemainder a (fun β ↦ propagatorCoeff T a u_init f T_end u₀ β t) α + f α t := by
          intro t ht
          congr 1
          exact wickRemainder_congr_lt_mt fun β hβ ↦ ih β hβ ht
        have hw_same : IsPerturbedClassicalSolution (T α).generator (pertMulOp a u₀)
            (fun t ↦ wickRemainder a (fun β ↦ propagatorCoeff T a u_init f T_end u₀ β t) α + f α t)
            0 T_end (u_init α) (w α) := by
          refine isPerturbedClassicalSolution_iff.mpr ⟨hwc, hw_start, w', hw'c, fun t ht ↦ ?_⟩
          obtain ⟨hwt, hdt, heq⟩ := hwd t ht
          refine ⟨hwt, hdt, heq.trans ?_⟩
          have ht_icc : t ∈ Set.Icc 0 T_end := Set.Ioc_subset_Icc_self ht
          rw [pertMulOp_apply, pertMulOp_apply, hw0 ht_icc, hrem_eq t ht_icc]
        exact isPerturbedClassicalSolution_unique (T α) le_rfl hT hB hw_same hsol_p
  intro α t ht
  exact (h_eq_prop u hu hu0_eq α ht).trans (h_eq_prop v hv hv0_eq α ht).symm

/-- **Theorem 2.1 (`\label{main}`, `main.tex:615-617`)**: under `(A1)–(A4)`, there exists an almost
classical solution `u` to `\eqref{NLJ}`, it is unique on `[0, T_end]`, and it realizes a
strongly continuous curve `[0, T_end] → BanachHidaDist X`. -/
theorem theorem_2_1 {T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X}
    {a : ℕ → X} {u_init : (ℕ →₀ ℕ) → X} {f : (ℕ →₀ ℕ) → ℝ → X}
    {T_end : ℝ} (hT : 0 ≤ T_end) (ha : IsEntireCoeffSeq a)
    (hA1 : AssumptionA1 T) (hA2 : AssumptionA2 T u_init) (hA3 : AssumptionA3 T_end f)
    (hA4 : AssumptionA4 T a f T_end u_init) :
    ∃ u : (ℕ →₀ ℕ) → ℝ → X,
      IsAlmostClassicalSol T a u_init f T_end u ∧
      (∀ v : (ℕ →₀ ℕ) → ℝ → X, IsAlmostClassicalSol T a u_init f T_end v →
        ∀ α : ℕ →₀ ℕ, Set.EqOn (v α) (u α) (Set.Icc 0 T_end)) ∧
      (∃ (r : ℝ) (hr : 2 ≤ r) (p : ℝ) (hp : 0 ≤ p) (hc : InGenProcessC0 T_end r p u),
        ContinuousOn
          (fun t : ℝ ↦ if ht : t ∈ Set.Icc 0 T_end then
            banachHidaDistOfCoeff (fun α ↦ u α t) hr hp (hc.inBanachHidaDist hr ht) else 0)
          (Set.Icc 0 T_end)) := by
  obtain ⟨u, hu⟩ := theorem_2_1_exists hT ha hA1 hA2 hA3 hA4
  exact ⟨u, hu, fun v hv α ↦ theorem_2_1_unique hT ha hA1 hA2 hA3 hA4 hv hu α,
    hu.continuousOn_banachHidaDist⟩

end Theorem21Proof

/-! ### Solution cardinality remark (`main.tex:856-858`) -/

section CardinalityRemark

variable {X : Type*} [NormedCommRing X] [NormOneClass X] [NormedAlgebra ℝ X] [CompleteSpace X]

/-- **Remark (`main.tex:856-858`, correspondence per zero-mode solution)**: without `(A4)`, every
zero-mode classical solution `u₀` of `\eqref{nelinearna det}` yields a full almost classical
solution `u = propagatorCoeff T a u_init f T_end u₀` to `\eqref{NLJ}` with `u 0 = u₀`. -/
theorem exists_almostClassicalSol_of_zeroModeSol
    {T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X} {a : ℕ → X}
    {u_init : (ℕ →₀ ℕ) → X} {f : (ℕ →₀ ℕ) → ℝ → X} {T_end : ℝ} (hT : 0 ≤ T_end)
    (ha : IsEntireCoeffSeq a) (hA1 : AssumptionA1 T) (hA2 : AssumptionA2 T u_init)
    (hA3 : AssumptionA3 T_end f) {u₀ : ℝ → X}
    (hu₀ : IsZeroModeClassicalSol (T 0) a (f 0) T_end (u_init 0) u₀) :
    let u := propagatorCoeff T a u_init f T_end u₀
    IsAlmostClassicalSol T a u_init f T_end u ∧ u 0 = u₀ := by
  refine ⟨?_, propagatorCoeff_zero ..⟩
  rw [isAlmostClassicalSol_iff, isCoordClassicalSol_iff]
  refine ⟨theorem_2_1_inGenProcessC0 hT ha hA1 hA2 hA3 hu₀, ?_, ?_⟩
  · simpa [propagatorCoeff_zero] using hu₀
  · intro α hα
    rw [propagatorCoeff_zero]
    exact lemma_2_1_classicalSol hT ha hA1 hA2 hA3 hu₀ α hα

/-- Zero-mode classical solutions truncated to `[0, T_end]` (zero outside `[0, T_end]`). -/
abbrev ZeroModeClassicalSolIcc (T₀ : StronglyContinuousSemigroup X) (a : ℕ → X)
    (f₀ : ℝ → X) (T_end : ℝ) (x₀ : X) : Type _ :=
  { u₀ : ℝ → X // IsZeroModeClassicalSol T₀ a f₀ T_end x₀ u₀ ∧ ∀ t, t ∉ Set.Icc 0 T_end → u₀ t = 0 }

/-- Almost classical solutions truncated to `[0, T_end]` (zero outside `[0, T_end]`). -/
abbrev AlmostClassicalSolIcc (T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X) (a : ℕ → X)
    (u_init : (ℕ →₀ ℕ) → X) (f : (ℕ →₀ ℕ) → ℝ → X) (T_end : ℝ) : Type _ :=
  { u : (ℕ →₀ ℕ) → ℝ → X //
    IsAlmostClassicalSol T a u_init f T_end u ∧ ∀ α t, t ∉ Set.Icc 0 T_end → u α t = 0 }

omit [NormOneClass X] [CompleteSpace X] in
private lemma isZeroModeClassicalSol_restrictIcc {T₀ : StronglyContinuousSemigroup X} {a : ℕ → X}
    {f₀ : ℝ → X} {T_end : ℝ} (hT : 0 ≤ T_end) {x₀ : X} {u₀ : ℝ → X}
    (hu₀ : IsZeroModeClassicalSol T₀ a f₀ T_end x₀ u₀) :
    IsZeroModeClassicalSol T₀ a f₀ T_end x₀ (fun t ↦ if t ∈ Set.Icc 0 T_end then u₀ t else 0) := by
  let v₀ : ℝ → X := fun t ↦ if t ∈ Set.Icc 0 T_end then u₀ t else 0
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T_end := ⟨le_rfl, hT⟩
  have hv₀_eq : Set.EqOn v₀ u₀ (Set.Icc 0 T_end) :=
    fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  rcases isZeroModeClassicalSol_iff.mp hu₀ with ⟨hu_start, ⟨u₀', hu'_cont, hu'_deriv⟩, hu_ode⟩
  refine isZeroModeClassicalSol_iff.mpr
    ⟨(hv₀_eq h0_mem).trans hu_start, ⟨u₀', hu'_cont, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · exact (hu'_deriv t ht).congr (fun τ hτ ↦ hv₀_eq hτ) (hv₀_eq ht)
  · obtain ⟨hut, hud⟩ := hu_ode t ht
    have ht_icc : t ∈ Set.Icc 0 T_end := Set.Ioc_subset_Icc_self ht
    have hveq : (if t ∈ Set.Icc 0 T_end then u₀ t else 0) = u₀ t := hv₀_eq ht_icc
    have hut' : (if t ∈ Set.Icc 0 T_end then u₀ t else 0) ∈ T₀.generator.domain := by
      rwa [hveq]
    refine ⟨hut', ?_⟩
    have hcongr := hud.congr (fun τ hτ ↦ hv₀_eq (Set.Ioc_subset_Icc_self hτ)) hveq
    have hsub : (⟨if t ∈ Set.Icc 0 T_end then u₀ t else 0, hut'⟩ : T₀.generator.domain) =
        ⟨u₀ t, hut⟩ := Subtype.ext hveq
    rwa [hsub, hveq]

/-- **Remark (`main.tex:856-858`, solution cardinality bijection)**: under `(A1)–(A3)`, the
almost classical solutions of `\eqref{NLJ}` on `[0, T_end]` are in canonical 1-to-1
correspondence with the zero-mode classical solutions of `\eqref{nelinearna det}` on `[0,
  T_end]`. -/
def equiv_almostClassicalSol_zeroModeSol
    {T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X} {a : ℕ → X}
    {u_init : (ℕ →₀ ℕ) → X} {f : (ℕ →₀ ℕ) → ℝ → X} {T_end : ℝ} (hT : 0 ≤ T_end)
    (ha : IsEntireCoeffSeq a) (hA1 : AssumptionA1 T) (hA2 : AssumptionA2 T u_init)
    (hA3 : AssumptionA3 T_end f) :
    AlmostClassicalSolIcc T a u_init f T_end ≃
      ZeroModeClassicalSolIcc (T 0) a (f 0) T_end (u_init 0) where
  toFun u := ⟨u.1 0, (isCoordClassicalSol_iff.mp (isAlmostClassicalSol_iff.mp u.2.1)).2.1,
    fun t ht ↦ u.2.2 0 t ht⟩
  invFun u₀ :=
    let w := propagatorCoeff T a u_init f T_end u₀.1
    ⟨fun α t ↦ if t ∈ Set.Icc 0 T_end then w α t else 0,
      by
        have hw := (exists_almostClassicalSol_of_zeroModeSol hT ha hA1 hA2 hA3 u₀.2.1).1
        have hIcc : ∀ α, Set.EqOn (fun t ↦ if t ∈ Set.Icc 0 T_end then w α t else 0) (w α)
            (Set.Icc 0 T_end) := fun α t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
        rw [isAlmostClassicalSol_iff, isCoordClassicalSol_iff]
        refine ⟨?_, ?_, ?_⟩
        · rw [inGenProcessC0Union_iff]
          obtain ⟨r, hr, p, hp, hw_c0⟩ := inGenProcessC0Union_iff.mp
            (isCoordClassicalSol_iff.mp (isAlmostClassicalSol_iff.mp hw)).1
          obtain ⟨hcont, hsum⟩ := inGenProcessC0_iff.mp hw_c0
          refine ⟨r, hr, p, hp, inGenProcessC0_iff.mpr
            ⟨fun α ↦ (hcont α).congr (fun t ht ↦ hIcc α ht), ?_⟩⟩
          have hsup_eq : ∀ α, supNormOn T_end (fun t ↦ if t ∈ Set.Icc 0 T_end then w α t else 0) =
              supNormOn T_end (w α) := fun α ↦ by
            simp only [supNormOn_apply]
            congr 1; ext y; simp only [Set.mem_image]
            constructor
            · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, (congrArg norm (hIcc α ht)).symm⟩
            · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, congrArg norm (hIcc α ht)⟩
          refine hsum.congr fun α ↦ ?_
          change supNormOn T_end (w α) ^ 2 * hidaDualWeight r p α =
            supNormOn T_end (fun t ↦ if t ∈ Set.Icc 0 T_end then w α t else 0) ^ 2 *
              hidaDualWeight r p α
          rw [hsup_eq α]
        · have hw0_eq : (fun t ↦ if t ∈ Set.Icc 0 T_end then w 0 t else 0) =
              fun t ↦ if t ∈ Set.Icc 0 T_end then u₀.1 t else 0 := by
            funext t; simp [w, propagatorCoeff_zero]
          rw [hw0_eq]
          exact isZeroModeClassicalSol_restrictIcc hT u₀.2.1
        · intro α hα
          obtain ⟨hwc, hw_start, w', hw'c, hwd⟩ := isPerturbedClassicalSolution_iff.mp
            ((isCoordClassicalSol_iff.mp (isAlmostClassicalSol_iff.mp hw)).2.2 α hα)
          have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T_end := ⟨le_rfl, hT⟩
          have hrem_eq : ∀ t ∈ Set.Ioc 0 T_end,
              wickRemainder a (fun β ↦ if t ∈ Set.Icc 0 T_end then w β t else 0) α + f α t =
                wickRemainder a (fun β ↦ w β t) α + f α t := fun t ht ↦ by
            congr 2; ext β; exact hIcc β (Set.Ioc_subset_Icc_self ht)
          refine isPerturbedClassicalSolution_iff.mpr
            ⟨hwc.congr (fun t ht ↦ hIcc α ht),
              (hIcc α h0_mem).trans hw_start, w', hw'c, fun t ht ↦ ?_⟩
          obtain ⟨hwt, hdt, heq⟩ := hwd t ht
          have ht_icc : t ∈ Set.Icc 0 T_end := Set.Ioc_subset_Icc_self ht
          have hteq : (if t ∈ Set.Icc 0 T_end then w α t else 0) = w α t := hIcc α ht_icc
          have hteq0 : (if t ∈ Set.Icc 0 T_end then w 0 t else 0) = w 0 t := hIcc 0 ht_icc
          have hwt' : (if t ∈ Set.Icc 0 T_end then w α t else 0) ∈ (T α).generator.domain := by
            rwa [hteq]
          refine ⟨hwt',
            hdt.congr (fun τ hτ ↦ hIcc α (Set.Ioc_subset_Icc_self hτ)) hteq, ?_⟩
          have hsub : (⟨if t ∈ Set.Icc 0 T_end then w α t else 0, hwt'⟩ :
              (T α).generator.domain) = ⟨w α t, hwt⟩ := Subtype.ext hteq
          rw [heq, hsub, pertMulOp_apply, pertMulOp_apply, hteq0, hteq, hrem_eq t ht],
      fun α t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ht⟩
  left_inv u := by
    refine Subtype.ext (funext fun α ↦ funext fun t ↦ ?_)
    change (if t ∈ Set.Icc 0 T_end then
      propagatorCoeff T a u_init f T_end (u.1 0) α t else 0) = u.1 α t
    by_cases ht : t ∈ Set.Icc 0 T_end
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
      exact (lemma_2_1_unique hT ha hA1 hA2 hA3
        (isCoordClassicalSol_iff.mp (isAlmostClassicalSol_iff.mp u.2.1)).2.1 rfl
        (isCoordClassicalSol_iff.mp (isAlmostClassicalSol_iff.mp u.2.1)).2.2 α ht).symm
    · exact (ite_eq_right_iff.mpr fun h ↦ absurd h ht).trans (u.2.2 α t ht).symm
  right_inv u₀ := by
    refine Subtype.ext (funext fun t ↦ ?_)
    change (if t ∈ Set.Icc 0 T_end then
      propagatorCoeff T a u_init f T_end u₀.1 0 t else 0) = u₀.1 t
    by_cases ht : t ∈ Set.Icc 0 T_end
    · simp [ht, propagatorCoeff_zero]
    · simp [ht, u₀.2.2 t ht]

end CardinalityRemark

end Papers.arxiv_2303_07348
