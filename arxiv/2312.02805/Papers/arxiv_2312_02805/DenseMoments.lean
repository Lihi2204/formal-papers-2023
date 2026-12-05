module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02805.WalkMomentBounds

/-!
# Dense-Regime Centered Spectral Moments and `L²` Concentration

Dense-regime (`ε N → 0`, `N * ε N → ∞`) convergence of centered zero-diagonal expected spectral
moments to `denseMomentSeq f μ_w`, variance decay `Var[tr] → 0`, and convergence in probability
of empirical spectral moments (`arXiv:2312.02805v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.02805».tendsto_expected_moment_zeroDiag_centered_denseScaledAdj`: dense
  expected moment limit to `denseMomentSeq f μ_w k`.
* `Papers.«arxiv-2312.02805».tendsto_variance_trace_zeroDiag_centered_denseScaledAdj`: dense trace
  variance convergence to `0`.
* `Papers.«arxiv-2312.02805».tendstoInProb_normalizedTrace_zeroDiag_centered_denseScaledAdj`:
  in-probability convergence of centered zero-diagonal empirical spectral moments in the dense
  regime.

## Source correspondence

`main.tex` (`arXiv:2312.02805v1`), Section 2.1
(`\label{theorem:dense}`, Proposition 2.2(a) `\label{moments:zhu}`) via combinatorial trace
expansion on centered adjacency matrices.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_02805

open Asymptotics Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Centered non-crossing walk expectations and ratio bounds -/

private lemma denseScaling_asymptotics {ε : ℕ → ℝ} (hε : IsDenseScaling ε) :
    (∀ N, 0 ≤ ε N) ∧
      Tendsto (fun N : ℕ ↦ ε (N + 1)) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * ε (N + 1)) atTop atTop ∧
      Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * ε (N + 1) * (1 - ε (N + 1))) atTop atTop := by
  have hε_def := isDenseScaling_def ε ▸ hε
  have hε_lim : Tendsto (fun N : ℕ ↦ ε (N + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hε_def.2.1
  have hmul_top : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * ε (N + 1)) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).mpr hε_def.2.2
  have hd_top : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * ε (N + 1) * (1 - ε (N + 1)))
      atTop atTop :=
    Tendsto.atTop_mul_pos (by norm_num : (0 : ℝ) < 1) hmul_top
      (by simpa using tendsto_const_nhds.sub hε_lim)
  exact ⟨hε_def.1, hε_lim, hmul_top, hd_top⟩

private lemma integral_walkProd_centered_nc_eq {Ω : Type*} [MeasurableSpace Ω] {N m : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {ε_N C_f : ℝ}
    {f : ℝ → ℝ → ℝ} {w_N : ℕ → ℝ} (hf : IsIERKernel f) (hε0 : 0 ≤ ε_N) (hεC : C_f * ε_N ≤ 1)
    (hC : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) (hw : ∀ i : Fin N, 0 ≤ w_N i)
    (hM : IsSymmetricBernoulliMatrix P M (fun i j ↦ ierEdgeProb ε_N f w_N i.val j.val))
    {π : Finpartition (univ : Finset (Fin (2 * m)))} (hπ : π ∈ noncrossingPairingFinset (2 * m))
    {idx : Fin (2 * m) → Fin N} (hidx : idx ∈ tupleFiber N (gammaPi π)) :
    (walkUpperEdges idx).card = m ∧
      ∫ ω, walkProd (fun ω' ↦ M ω' - Matrix.of fun i j ↦ ierEdgeProb ε_N f w_N i.val j.val)
          idx ω ∂P =
        ε_N ^ m * (∏ e ∈ walkUpperEdges idx, f (w_N e.1.1.val) (w_N e.1.2.val)) *
          ∏ e ∈ walkUpperEdges idx, (1 - ε_N * f (w_N e.1.1.val) (w_N e.1.2.val)) := by
  obtain ⟨hss, hm_card⟩ := mem_filter.mp
    (filter_card_parts_specialSymmetricFinset_eq_noncrossingPairingFinset m ▸ hπ)
  have hpair := (mem_noncrossingPairingFinset.mp hπ).2
  have hcard_e : (walkUpperEdges idx).card = m := by
    rw [card_walkUpperEdges_eq_card_walkSym2Finset hidx, walkSym2Finset_gammaPi_eq hss,
      card_edgeFinset_partitionGraph hss, hm_card]
  refine ⟨hcard_e, ?_⟩
  have hmult_e : ∀ e ∈ walkUpperEdges idx, walkEdgeMult idx e = 2 := by
    intro e he; rw [walkUpperEdges_eq_image_liftUpperOfEmb hidx] at he
    obtain ⟨s, hs, rfl⟩ := mem_image.mp he
    rw [walkEdgeMult_liftUpperOfEmb hidx s]
    rw [walkSym2Finset_def] at hs; obtain ⟨j₀, _, rfl⟩ := mem_image.mp hs
    let mkV (j : Fin (2 * m)) : (gammaPi π).parts :=
      ⟨(gammaPi π).part j, (gammaPi π).part_mem.mpr (mem_univ j)⟩
    have hpart_eq : (univ.filter fun j : Fin (2 * m) ↦
        (s(mkV j, mkV (cyclicShiftPerm (2 * m) j)) : Sym2 (gammaPi π).parts) =
          s(mkV j₀, mkV (cyclicShiftPerm (2 * m) j₀))) =
        (edgePartition (gammaPi π)).part j₀ := by
      ext j; rw [mem_filter, and_iff_right (mem_univ j), mem_part_edgePartition_iff, eq_comm]
      simp only [Sym2.eq_iff, Subtype.ext_iff, mkV]
    rw [partEdgeMult_def, hpart_eq, edgePartition_gammaPi_eq hss]
    exact Finpartition.isPairing_iff_part.mp hpair j₀ (mem_univ j₀)
  rw [integral_walkProd_centered_eq_prod hM]
  have hfac_eq : ∀ e ∈ walkUpperEdges idx,
      ∫ ω, (M ω e.1.1 e.1.2 - ierEdgeProb ε_N f w_N e.1.1.val e.1.2.val) ^
          walkEdgeMult idx e ∂P =
      ε_N * f (w_N e.1.1.val) (w_N e.1.2.val) *
        (1 - ε_N * f (w_N e.1.1.val) (w_N e.1.2.val)) := fun e he ↦ by
    have hmul_le : ε_N * f (w_N e.1.1.val) (w_N e.1.2.val) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hC (hw _) (hw _)) hε0).trans (by rw [mul_comm]; exact hεC)
    rw [hmult_e e he, integral_centered_entry_pow_two hM e,
      ierEdgeProb_eq_mul_of_le_one (mul_nonneg hε0 (hf.nonneg (hw _) (hw _))) hmul_le]
  rw [prod_congr rfl hfac_eq, prod_mul_distrib, prod_mul_distrib, prod_const, hcard_e]

private lemma dense_C_ratio_pow_le {ε' C_f : ℝ} (hεh : ε' < 1 / 2) (hC_pos : 0 < C_f)
    {e k : ℕ} (hek : e ≤ k) : (C_f / (1 - ε')) ^ e ≤ (max 1 (2 * C_f)) ^ k := by
  have h1ε : 0 < 1 - ε' := by linarith
  have hhalf : (1 - ε')⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ h1ε]; linarith
  have hle1 : C_f / (1 - ε') ≤ max 1 (2 * C_f) := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hhalf hC_pos.le).trans
      (by linarith [le_max_right (1 : ℝ) (2 * C_f)])
  exact (pow_le_pow_left₀ (by positivity) hle1 e).trans
    (pow_le_pow_right₀ (le_max_left 1 (2 * C_f)) hek)

private lemma dense_mean_rem_bound {N' ε' C_f : ℝ} (hN : 1 ≤ N') (hε_pos : 0 < ε')
    (hεh : ε' < 1 / 2) (hC_pos : 0 < C_f) {k v e r : ℕ}
    (hd1 : 1 ≤ N' * ε' * (1 - ε')) (hvr : v ≤ e + r) (hr1 : r ≤ 1) (h2erk : 2 * e + r ≤ k) :
    N'⁻¹ * (Real.sqrt (N' * ε' * (1 - ε')))⁻¹ ^ k * (N' ^ v * (C_f * ε') ^ e) ≤
      (max 1 (2 * C_f)) ^ k * (N'⁻¹ + (Real.sqrt (N' * ε' * (1 - ε')))⁻¹) := by
  set d := N' * ε' * (1 - ε')
  have hN0 : N' ≠ 0 := (zero_lt_one.trans_le hN).ne'
  have h1ε : 0 < 1 - ε' := by linarith
  have hpow_le : (Real.sqrt d)⁻¹ ^ k ≤ d⁻¹ ^ e * (Real.sqrt d)⁻¹ ^ r := calc
    (Real.sqrt d)⁻¹ ^ k ≤ (Real.sqrt d)⁻¹ ^ (2 * e + r) :=
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hd1)) h2erk
    _ = (Real.sqrt d)⁻¹ ^ (2 * e) * (Real.sqrt d)⁻¹ ^ r := pow_add _ _ _
    _ = d⁻¹ ^ e * (Real.sqrt d)⁻¹ ^ r := by
        rw [pow_mul, inv_pow, Real.sq_sqrt (zero_lt_one.trans_le hd1).le]
  have hN_le : N' ^ v ≤ N' ^ (e + r) := pow_le_pow_right₀ hN hvr
  have hCfe := dense_C_ratio_pow_le hεh hC_pos (by omega : e ≤ k)
  calc N'⁻¹ * (Real.sqrt d)⁻¹ ^ k * (N' ^ v * (C_f * ε') ^ e)
      ≤ N'⁻¹ * (d⁻¹ ^ e * (Real.sqrt d)⁻¹ ^ r) * (N' ^ (e + r) * (C_f * ε') ^ e) := by gcongr
    _ = (d⁻¹ * N' * (C_f * ε')) ^ e * (N' ^ r * N'⁻¹ * (Real.sqrt d)⁻¹ ^ r) := by
        rw [pow_add, mul_pow, mul_pow]; ring
    _ = (C_f / (1 - ε')) ^ e * (N' ^ r * N'⁻¹ * (Real.sqrt d)⁻¹ ^ r) := by
        congr 2; dsimp [d]; field_simp [hN0, hε_pos.ne', h1ε.ne']
    _ ≤ (max 1 (2 * C_f)) ^ k * (N'⁻¹ + (Real.sqrt d)⁻¹) := by
        refine mul_le_mul hCfe ?_ (by positivity) (by positivity)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr1 with rfl | rfl
        · simp only [pow_zero, one_mul, mul_one]; exact le_add_of_nonneg_right (by positivity)
        · rw [pow_one, pow_one, mul_inv_cancel₀ hN0, one_mul]
          exact le_add_of_nonneg_left (by positivity)

private lemma dense_var_bound {N' ε' C_f : ℝ} (hN : 1 ≤ N') (hε_pos : 0 < ε')
    (hεh : ε' < 1 / 2) (hC_pos : 0 < C_f) {k v e r : ℕ}
    (hd1 : 1 ≤ N' * ε' * (1 - ε')) (hvr : v ≤ e + r) (hr1 : r ≤ 1) (herk : e + r ≤ k) :
    N'⁻¹ ^ 2 * (N' * ε' * (1 - ε'))⁻¹ ^ k * (C_f * ε') ^ e * N' ^ v ≤
      (max 1 (2 * C_f)) ^ k * N'⁻¹ := by
  set d := N' * ε' * (1 - ε')
  have hN0 : N' ≠ 0 := (zero_lt_one.trans_le hN).ne'
  have h1ε : 0 < 1 - ε' := by linarith
  have hdk : d⁻¹ ^ k ≤ d⁻¹ ^ (e + r) :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hd1) herk
  have hNk : N' ^ v ≤ N' ^ (e + r) := pow_le_pow_right₀ hN hvr
  have hCfe := dense_C_ratio_pow_le hεh hC_pos (by omega : e ≤ k)
  calc N'⁻¹ ^ 2 * d⁻¹ ^ k * (C_f * ε') ^ e * N' ^ v
      ≤ N'⁻¹ ^ 2 * d⁻¹ ^ (e + r) * (C_f * ε') ^ e * N' ^ (e + r) := by gcongr
    _ = (d⁻¹ * (C_f * ε') * N') ^ e * (N'⁻¹ ^ 2 * N' ^ r * d⁻¹ ^ r) := by
        rw [pow_add, pow_add, mul_pow, mul_pow]; ring
    _ = (C_f / (1 - ε')) ^ e * (N'⁻¹ ^ 2 * N' ^ r * d⁻¹ ^ r) := by
        congr 2; dsimp [d]; field_simp [hN0, hε_pos.ne', h1ε.ne']
    _ ≤ (max 1 (2 * C_f)) ^ k * N'⁻¹ := by
        refine mul_le_mul hCfe ?_ (by positivity) (by positivity)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr1 with rfl | rfl
        · simp only [pow_zero, mul_one, sq]
          exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hN)
        · rw [pow_one, pow_one, show N'⁻¹ ^ 2 * N' * d⁻¹ = N'⁻¹ * d⁻¹ by
            rw [sq, mul_assoc N'⁻¹ N'⁻¹ N', inv_mul_cancel₀ hN0, mul_one]]
          exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hd1)

private lemma centered_cov_shared_bound {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ} (hk : 1 ≤ k)
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {ε_N C_f : ℝ} {f : ℝ → ℝ → ℝ}
    {w_N : ℕ → ℝ} (hN : 1 ≤ (N : ℝ)) (hε0 : 0 ≤ ε_N) (hε_pos : 0 < ε_N) (hεh : ε_N < 1 / 2)
    (hf : IsIERKernel f) (hC_pos : 0 < C_f) (hC : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f)
    (hw : ∀ i : Fin N, 0 ≤ w_N i)
    (hM : IsSymmetricBernoulliMatrix P M (fun i j ↦ ierEdgeProb ε_N f w_N i.val j.val))
    (hd1 : 1 ≤ (N : ℝ) * ε_N * (1 - ε_N))
    {σ : Finpartition (univ : Finset (Fin (k + k)))} {idx : Fin (k + k) → Fin N}
    (hidx : idx ∈ tupleFiber N σ)
    (hinter : (walkUpperEdges (splitLeft idx) ∩ walkUpperEdges (splitRight idx)).Nonempty) :
    let idx₁ := splitLeft idx
    let idx₂ := splitRight idx
    let X : Ω → Matrix (Fin N) (Fin N) ℝ :=
      fun ω ↦ M ω - Matrix.of fun i j ↦ ierEdgeProb ε_N f w_N i.val j.val
    let d := (N : ℝ) * ε_N * (1 - ε_N)
    ((N : ℝ))⁻¹ ^ 2 * d⁻¹ ^ k *
        (∫ ω, walkProd X idx₁ ω * walkProd X idx₂ ω ∂P -
          (∫ ω, walkProd X idx₁ ω ∂P) * (∫ ω, walkProd X idx₂ ω ∂P)) ≤
      2 * (max 1 (2 * C_f)) ^ k * ((N : ℝ))⁻¹ / (N : ℝ) ^ σ.parts.card := by
  intro idx₁ idx₂ X_M d
  have hpair := pair_walk_vertex_edge_bound hk idx₁ idx₂ hinter
  dsimp only at hpair
  have hv_eq := card_union_image_split_eq_card_parts hidx
  set E₁ := walkUpperEdges idx₁; set E₂ := walkUpperEdges idx₂; set E_u := E₁ ∪ E₂
  have hA_bd : ((N : ℝ))⁻¹ ^ 2 * d⁻¹ ^ k *
        |∫ ω, walkProd X_M idx₁ ω * walkProd X_M idx₂ ω ∂P| * (N : ℝ) ^ σ.parts.card ≤
      (max 1 (2 * C_f)) ^ k * ((N : ℝ))⁻¹ := by
    by_cases hm1 : ∃ e ∈ E_u, walkEdgeMult idx₁ e + walkEdgeMult idx₂ e = 1
    · obtain ⟨e₀, he₀, hm1e⟩ := hm1
      have hA0 : ∫ ω, walkProd X_M idx₁ ω * walkProd X_M idx₂ ω ∂P = 0 := by
        rw [integral_walkProd_centered_mul_eq hM]
        exact Finset.prod_eq_zero he₀ (by rw [hm1e]; exact integral_centered_entry_pow_one hM e₀)
      rw [hA0, abs_zero, mul_zero, zero_mul]; positivity
    · push Not at hm1
      have hm2 : ∀ e ∈ E_u, 2 ≤ walkEdgeMult idx₁ e + walkEdgeMult idx₂ e := fun e he ↦ by
        have h1 : 1 ≤ walkEdgeMult idx₁ e + walkEdgeMult idx₂ e := by
          rcases mem_union.mp he with h1 | h2
          · exact Nat.le_add_right_of_le (one_le_walkEdgeMult_of_mem h1)
          · exact Nat.le_add_left_of_le (one_le_walkEdgeMult_of_mem h2)
        have hne := hm1 e he; omega
      have h2ek : 2 * E_u.card ≤ 2 * k := calc
        2 * E_u.card = ∑ _e ∈ E_u, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ e ∈ E_u, (walkEdgeMult idx₁ e + walkEdgeMult idx₂ e) := sum_le_sum hm2
        _ = (∑ e ∈ E_u, walkEdgeMult idx₁ e) + (∑ e ∈ E_u, walkEdgeMult idx₂ e) := sum_add_distrib
        _ = k + k := by
            rw [← sum_subset (subset_union_left (s₂ := E₂))
                fun e _ he ↦ walkEdgeMult_eq_zero_of_notMem he,
              ← sum_subset (subset_union_right (s₁ := E₁))
                fun e _ he ↦ walkEdgeMult_eq_zero_of_notMem he,
              sum_walkEdgeMult, sum_walkEdgeMult]
        _ = 2 * k := by omega
      have he_k : E_u.card ≤ k := by omega
      have hA_le : |∫ ω, walkProd X_M idx₁ ω * walkProd X_M idx₂ ω ∂P| ≤
          (C_f * ε_N) ^ E_u.card := by
        rw [integral_walkProd_centered_mul_eq hM, abs_prod, ← Finset.prod_const (C_f * ε_N)]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun e he ↦
          (abs_integral_centered_entry_pow_le hM e (by linarith [hm2 e he])).trans
            (ierEdgeProb_le_C_mul hε0 hf hC (hw e.1.1) (hw e.1.2))
      have hA_step : ((N : ℝ))⁻¹ ^ 2 * d⁻¹ ^ k *
            |∫ ω, walkProd X_M idx₁ ω * walkProd X_M idx₂ ω ∂P| * (N : ℝ) ^ σ.parts.card ≤
          ((N : ℝ))⁻¹ ^ 2 * d⁻¹ ^ k * (C_f * ε_N) ^ E_u.card * (N : ℝ) ^ σ.parts.card := by
        gcongr
      refine hA_step.trans ?_
      rcases hpair with hve | ⟨hve, he_lt⟩
      · exact dense_var_bound hN hε_pos hεh hC_pos hd1 (r := 0) (hv_eq ▸ hve)
          (Nat.zero_le 1) (by omega)
      · have he_card_le : E_u.card ≤ k - 1 := he_lt
        have he1_k : E_u.card + 1 ≤ k := by omega
        exact dense_var_bound hN hε_pos hεh hC_pos hd1 (r := 1) (hv_eq ▸ hve.le) le_rfl he1_k
  have hB_bd : ((N : ℝ))⁻¹ ^ 2 * d⁻¹ ^ k *
        |(∫ ω, walkProd X_M idx₁ ω ∂P) * (∫ ω, walkProd X_M idx₂ ω ∂P)| *
        (N : ℝ) ^ σ.parts.card ≤
      (max 1 (2 * C_f)) ^ k * ((N : ℝ))⁻¹ := by
    by_cases hm1 : (∃ e ∈ E₁, walkEdgeMult idx₁ e = 1) ∨ (∃ e ∈ E₂, walkEdgeMult idx₂ e = 1)
    · have hB0 : (∫ ω, walkProd X_M idx₁ ω ∂P) * (∫ ω, walkProd X_M idx₂ ω ∂P) = 0 := by
        rcases hm1 with h1 | h2
        · rw [integral_walkProd_centered_eq_zero_of_exists_mult_one hM h1, zero_mul]
        · rw [integral_walkProd_centered_eq_zero_of_exists_mult_one hM h2, mul_zero]
      rw [hB0, abs_zero, mul_zero, zero_mul]; positivity
    · push Not at hm1
      have h2e₁ : 2 * E₁.card ≤ k := calc
        2 * E₁.card = ∑ _e ∈ E₁, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ e ∈ E₁, walkEdgeMult idx₁ e := sum_le_sum fun e he ↦ by
            have := one_le_walkEdgeMult_of_mem he; have := hm1.1 e he; omega
        _ = k := sum_walkEdgeMult idx₁
      have h2e₂ : 2 * E₂.card ≤ k := calc
        2 * E₂.card = ∑ _e ∈ E₂, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ e ∈ E₂, walkEdgeMult idx₂ e := sum_le_sum fun e he ↦ by
            have := one_le_walkEdgeMult_of_mem he; have := hm1.2 e he; omega
        _ = k := sum_walkEdgeMult idx₂
      have hinter_pos : 1 ≤ (E₁ ∩ E₂).card := Finset.card_pos.mpr hinter
      have hcu : E_u.card + (E₁ ∩ E₂).card = E₁.card + E₂.card :=
        Finset.card_union_add_card_inter E₁ E₂
      have hv_eu : #σ.parts ≤ E_u.card + 1 := by
        rw [← hv_eq]; rcases hpair with hle | ⟨heq, _⟩
        · exact hle.trans (Nat.le_succ _)
        · exact heq.le
      have hv_le_sum : #σ.parts ≤ E₁.card + E₂.card := by omega
      have he12_k : E₁.card + E₂.card ≤ k := by omega
      have hB_le : |(∫ ω, walkProd X_M idx₁ ω ∂P) * (∫ ω, walkProd X_M idx₂ ω ∂P)| ≤
          (C_f * ε_N) ^ (E₁.card + E₂.card) := by
        rw [abs_mul, pow_add]
        exact mul_le_mul ((abs_integral_walkProd_centered_le hM idx₁).trans
            (prod_ierEdgeProb_le hε0 hf hC hw E₁))
          ((abs_integral_walkProd_centered_le hM idx₂).trans
            (prod_ierEdgeProb_le hε0 hf hC hw E₂)) (abs_nonneg _) (pow_nonneg (by positivity) _)
      have hB_step : ((N : ℝ))⁻¹ ^ 2 * d⁻¹ ^ k *
            |(∫ ω, walkProd X_M idx₁ ω ∂P) * (∫ ω, walkProd X_M idx₂ ω ∂P)| *
            (N : ℝ) ^ σ.parts.card ≤
          ((N : ℝ))⁻¹ ^ 2 * d⁻¹ ^ k * (C_f * ε_N) ^ (E₁.card + E₂.card) *
            (N : ℝ) ^ σ.parts.card := by gcongr
      exact hB_step.trans (dense_var_bound hN hε_pos hεh hC_pos hd1 (r := 0) hv_le_sum
        (Nat.zero_le 1) (by omega))
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ σ.parts.card)]
  have hcov_ab : ∫ ω, walkProd X_M idx₁ ω * walkProd X_M idx₂ ω ∂P -
        (∫ ω, walkProd X_M idx₁ ω ∂P) * (∫ ω, walkProd X_M idx₂ ω ∂P) ≤
      |∫ ω, walkProd X_M idx₁ ω * walkProd X_M idx₂ ω ∂P| +
      |(∫ ω, walkProd X_M idx₁ ω ∂P) * (∫ ω, walkProd X_M idx₂ ω ∂P)| :=
    (le_abs_self _).trans (abs_sub _ _)
  calc ((N : ℝ))⁻¹ ^ 2 * d⁻¹ ^ k *
        (∫ ω, walkProd X_M idx₁ ω * walkProd X_M idx₂ ω ∂P -
          (∫ ω, walkProd X_M idx₁ ω ∂P) * (∫ ω, walkProd X_M idx₂ ω ∂P)) *
        (N : ℝ) ^ σ.parts.card
      ≤ ((N : ℝ))⁻¹ ^ 2 * d⁻¹ ^ k * |∫ ω, walkProd X_M idx₁ ω * walkProd X_M idx₂ ω ∂P| *
          (N : ℝ) ^ σ.parts.card +
        ((N : ℝ))⁻¹ ^ 2 * d⁻¹ ^ k *
          |(∫ ω, walkProd X_M idx₁ ω ∂P) * (∫ ω, walkProd X_M idx₂ ω ∂P)| *
          (N : ℝ) ^ σ.parts.card := by
        have h1 := mul_le_mul_of_nonneg_left hcov_ab
          (by positivity : 0 ≤ ((N : ℝ))⁻¹ ^ 2 * d⁻¹ ^ k)
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (N : ℝ) ^ σ.parts.card)
        linarith
    _ ≤ (max 1 (2 * C_f)) ^ k * ((N : ℝ))⁻¹ + (max 1 (2 * C_f)) ^ k * ((N : ℝ))⁻¹ :=
        add_le_add hA_bd hB_bd
    _ = 2 * (max 1 (2 * C_f)) ^ k * ((N : ℝ))⁻¹ := by ring

/-! ### 2. Dense-regime centered expected moments and `L²` concentration -/

private def denseSigmaTerm {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ)
    (ε : ℕ → ℝ) (f : ℝ → ℝ → ℝ) (w : ℕ → ℕ → ℝ) {k : ℕ}
    (N : ℕ) (σ : Finpartition (univ : Finset (Fin k))) : ℝ :=
  if IsLooplessWalk σ then
    ((N + 1 : ℕ) : ℝ)⁻¹ *
      (Real.sqrt (((N + 1 : ℕ) : ℝ) * ε (N + 1) * (1 - ε (N + 1))))⁻¹ ^ k *
      ∑ idx ∈ tupleFiber (N + 1) σ,
        ∫ ω, walkProd (fun ω' ↦ M (N + 1) ω' - Matrix.of fun i j ↦
          ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val j.val) idx ω ∂(P (N + 1))
  else 0

private lemma expected_moment_zeroDiag_centered_denseScaledAdj_eq
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ}
    (hM : IsIERAdjacencyEnsemble P M ε f w) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    ∫ ω, ∫ x, x ^ k ∂((zeroDiag (denseScaledAdj (N + 1) (ε (N + 1))
        (M (N + 1) ω - Matrix.of fun i j ↦
          ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val j.val))).spectralMeasure
        (isHermitian_zeroDiag (hM.isHermitian_centered_denseScaledAdj (N + 1) ω)) : Measure ℝ)
      ∂(P (N + 1)) =
      ∑ σ : Finpartition (univ : Finset (Fin k)), denseSigmaTerm P M ε f w N σ := by
  have hSM := hM.symmBernoulli (N + 1)
  have hprob := isProb_of_symmBernoulli hSM
  have hmE := (isSymmetricBernoulliMatrix_def (P (N + 1)) (M (N + 1)) _ ▸ hSM).2.2.2.1
  set d_N := ((N + 1 : ℕ) : ℝ) * ε (N + 1) * (1 - ε (N + 1))
  let X_N := fun ω : Ω (N + 1) ↦
    M (N + 1) ω - Matrix.of fun i j ↦ ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val j.val
  have hint_wp (idx : Fin k → Fin (N + 1)) : Integrable (walkProd X_N idx) (P (N + 1)) :=
    Integrable.of_bound
      (measurable_walkProd (fun i j ↦ (hmE i j).sub_const _) idx).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_walkProd_le_one (abs_centered_entry_le_one hSM) idx ω)
  have hint_σ (σ : Finpartition (univ : Finset (Fin k))) :
      Integrable (fun ω ↦ if IsLooplessWalk σ then
        ∑ idx ∈ tupleFiber (N + 1) σ, walkProd X_N idx ω else 0) (P (N + 1)) := by
    split_ifs
    · exact integrable_finsetSum _ fun idx _ ↦ hint_wp idx
    · exact integrable_zero _ _ _
  have hpt (ω : Ω (N + 1)) :
      ∫ x, x ^ k ∂((zeroDiag (denseScaledAdj (N + 1) (ε (N + 1)) (X_N ω))).spectralMeasure
          (isHermitian_zeroDiag (hM.isHermitian_centered_denseScaledAdj (N + 1) ω)) : Measure ℝ) =
        ((N + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt d_N)⁻¹ ^ k *
          ∑ σ : Finpartition (univ : Finset (Fin k)),
            if IsLooplessWalk σ then ∑ idx ∈ tupleFiber (N + 1) σ, walkProd X_N idx ω else 0 := by
    rw [integral_pow_spectralMeasure_eq_normalized_trace, denseScaledAdj_def]
    exact normalizedTrace_zeroDiag_smul_sigma_eq hk (Real.sqrt d_N)⁻¹ X_N ω
  rw [show (fun ω ↦ ∫ x, x ^ k ∂((zeroDiag (denseScaledAdj (N + 1) (ε (N + 1))
        (M (N + 1) ω - Matrix.of fun i j ↦
          ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val j.val))).spectralMeasure
        (isHermitian_zeroDiag (hM.isHermitian_centered_denseScaledAdj (N + 1) ω)) : Measure ℝ)) =
      fun ω ↦ ((N + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt d_N)⁻¹ ^ k *
        ∑ σ : Finpartition (univ : Finset (Fin k)),
          if IsLooplessWalk σ then ∑ idx ∈ tupleFiber (N + 1) σ, walkProd X_N idx ω else 0 from
      funext hpt,
    integral_const_mul, integral_finsetSum univ fun σ _ ↦ hint_σ σ, Finset.mul_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  dsimp only [denseSigmaTerm]
  split_ifs with hloop
  · rw [integral_finsetSum _ fun idx _ ↦ hint_wp idx]
  · rw [integral_zero, mul_zero]

private lemma tendsto_dense_sigmaTerm_zero
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} (hε : IsDenseScaling ε) {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {C_f : ℝ} (hC_pos : 0 < C_f) (hC : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f)
    {w : ℕ → ℕ → ℝ} (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i)
    (hM : IsIERAdjacencyEnsemble P M ε f w) {k : ℕ} (hk : 1 ≤ k)
    (σ : Finpartition (univ : Finset (Fin k)))
    (hnot : ¬ (IsLooplessWalk σ ∧ (walkGraph σ).IsTree ∧ 2 * (walkSym2Finset σ).card = k)) :
    Tendsto (fun N ↦ denseSigmaTerm P M ε f w N σ) atTop (𝓝 0) := by
  obtain ⟨hε_nn, hε_lim, hmul_top, hd_top⟩ := denseScaling_asymptotics hε
  have hsqrt_inv0 : Tendsto
      (fun N : ℕ ↦ (Real.sqrt (((N + 1 : ℕ) : ℝ) * ε (N + 1) * (1 - ε (N + 1))))⁻¹)
      atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hd_top)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hup0 : Tendsto (fun N : ℕ ↦ (max 1 (2 * C_f)) ^ k * ((((N + 1 : ℕ) : ℝ))⁻¹ +
      (Real.sqrt (((N + 1 : ℕ) : ℝ) * ε (N + 1) * (1 - ε (N + 1))))⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_natCast_succ.add hsqrt_inv0).const_mul ((max 1 (2 * C_f)) ^ k)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hup0
  filter_upwards [hmul_top.eventually (eventually_gt_atTop (0 : ℝ)),
    hε_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hd_top.eventually (eventually_ge_atTop (1 : ℝ))] with N hmul hεh hd1
  dsimp only [denseSigmaTerm]
  by_cases hloop : IsLooplessWalk σ
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hloop h, Real.norm_eq_abs]
    by_cases hmult1 : ∃ s ∈ walkSym2Finset σ, partEdgeMult σ s = 1
    · obtain ⟨s, hs, hs1⟩ := hmult1
      have hsz : ∀ idx ∈ tupleFiber (N + 1) σ,
          ∫ ω, walkProd (fun ω' ↦ M (N + 1) ω' - Matrix.of fun i j ↦
            ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val j.val) idx ω ∂(P (N + 1)) = 0 :=
        fun idx hidx ↦ integral_walkProd_centered_eq_zero_of_exists_mult_one
          (hM.symmBernoulli (N + 1)) ⟨liftUpperOfEmb (embOfTupleFiber idx hidx) s,
            by rw [walkUpperEdges_eq_image_liftUpperOfEmb hidx]; exact mem_image_of_mem _ hs,
            by rw [walkEdgeMult_liftUpperOfEmb hidx s, hs1]⟩
      rw [Finset.sum_eq_zero hsz, mul_zero, abs_zero]; positivity
    · push Not at hmult1
      have hmult2 : ∀ s ∈ walkSym2Finset σ, 2 ≤ partEdgeMult σ s := fun s hs ↦ by
        rw [walkSym2Finset_def] at hs; obtain ⟨j, _, rfl⟩ := mem_image.mp hs
        have h1 : 1 ≤ partEdgeMult σ
            s(⟨σ.part j, σ.part_mem.mpr (mem_univ j)⟩,
              ⟨σ.part (cyclicShiftPerm k j), σ.part_mem.mpr (mem_univ _)⟩) := by
          rw [partEdgeMult_def]
          exact Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, rfl⟩⟩
        have hne := hmult1 _ (by rw [walkSym2Finset_def]; exact mem_image_of_mem _ (mem_univ j))
        omega
      set e := (walkSym2Finset σ).card
      have h2ek : 2 * e ≤ k := calc
        2 * e = ∑ _s ∈ walkSym2Finset σ, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ s ∈ walkSym2Finset σ, partEdgeMult σ s := sum_le_sum hmult2
        _ = k := sum_partEdgeMult σ
      have hSM := hM.symmBernoulli (N + 1)
      have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 N
      have hε0 : 0 ≤ ε (N + 1) := hε_nn (N + 1)
      have hε_pos : 0 < ε (N + 1) := pos_of_mul_pos_right hmul (by positivity)
      let X_M := fun ω' : Ω (N + 1) ↦
        M (N + 1) ω' - Matrix.of fun i j ↦ ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val j.val
      have hsum_le : |∑ idx ∈ tupleFiber (N + 1) σ, ∫ ω, walkProd X_M idx ω ∂(P (N + 1))| ≤
          ((N + 1 : ℕ) : ℝ) ^ σ.parts.card * (C_f * ε (N + 1)) ^ e := by
        calc
          |∑ idx ∈ tupleFiber (N + 1) σ, ∫ ω, walkProd X_M idx ω ∂(P (N + 1))|
              ≤ ∑ idx ∈ tupleFiber (N + 1) σ, |∫ ω, walkProd X_M idx ω ∂(P (N + 1))| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _idx ∈ tupleFiber (N + 1) σ, (C_f * ε (N + 1)) ^ e :=
              sum_le_sum fun idx hidx ↦ (abs_integral_walkProd_centered_le hSM idx).trans <| by
                dsimp only [e]; rw [← card_walkUpperEdges_eq_card_walkSym2Finset hidx]
                exact prod_ierEdgeProb_le hε0 hf hC (hw (N + 1)) _
          _ = ((tupleFiber (N + 1) σ).card : ℝ) * (C_f * ε (N + 1)) ^ e := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ ((N + 1 : ℕ) : ℝ) ^ σ.parts.card * (C_f * ε (N + 1)) ^ e := by
              gcongr; rw [card_tupleFiber]
              exact_mod_cast Nat.descFactorial_le_pow (N + 1) σ.parts.card
      have hconn := card_vert_le_card_edgeFinset_add_one_of_connected (connected_walkGraph hk σ)
      rw [Fintype.card_coe, ← walkSym2Finset_eq_edgeFinset_of_isLooplessWalk hloop] at hconn
      have habs_main : |((N + 1 : ℕ) : ℝ)⁻¹ *
            (Real.sqrt (((N + 1 : ℕ) : ℝ) * ε (N + 1) * (1 - ε (N + 1))))⁻¹ ^ k *
            ∑ idx ∈ tupleFiber (N + 1) σ, ∫ ω, walkProd X_M idx ω ∂(P (N + 1))| ≤
          ((N + 1 : ℕ) : ℝ)⁻¹ *
            (Real.sqrt (((N + 1 : ℕ) : ℝ) * ε (N + 1) * (1 - ε (N + 1))))⁻¹ ^ k *
            (((N + 1 : ℕ) : ℝ) ^ σ.parts.card * (C_f * ε (N + 1)) ^ e) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      refine habs_main.trans ?_
      by_cases htree : (walkGraph σ).IsTree
      · have h2e_lt : 2 * e + 1 ≤ k := by
          have hne : 2 * e ≠ k := fun h ↦ hnot ⟨hloop, htree, h⟩; omega
        exact dense_mean_rem_bound hN1 hε_pos hεh hC_pos hd1 hconn.1 le_rfl h2e_lt
      · exact dense_mean_rem_bound hN1 hε_pos hεh hC_pos hd1 (r := 0) (hconn.2 htree)
          (Nat.zero_le 1) (by omega)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hloop, norm_zero]; positivity

private lemma sum_goodPred_eq_sum_nc {m : ℕ} (hm_pos : 0 < m)
    [DecidablePred fun σ : Finpartition (univ : Finset (Fin (2 * m))) ↦
      IsLooplessWalk σ ∧ (walkGraph σ).IsTree ∧ 2 * (walkSym2Finset σ).card = 2 * m]
    (g : Finpartition (univ : Finset (Fin (2 * m))) → ℝ) :
    ∑ σ ∈ univ.filter (fun σ : Finpartition (univ : Finset (Fin (2 * m))) ↦
        IsLooplessWalk σ ∧ (walkGraph σ).IsTree ∧ 2 * (walkSym2Finset σ).card = 2 * m), g σ =
      ∑ π ∈ noncrossingPairingFinset (2 * m), g (gammaPi π) := by
  have hk_pos : 0 < 2 * m := by omega
  refine (Finset.sum_bij (fun π _ ↦ gammaPi π)
    (fun π hπ ↦ by
      obtain ⟨hss, hm_card⟩ := mem_filter.mp
        (filter_card_parts_specialSymmetricFinset_eq_noncrossingPairingFinset m ▸ hπ)
      refine mem_filter.mpr ⟨mem_univ _, isLooplessWalk_gammaPi hss,
        partitionGraph_def π ▸ isTree_partitionGraph hk_pos hss, ?_⟩
      rw [walkSym2Finset_gammaPi_eq hss, card_edgeFinset_partitionGraph hss, hm_card])
    (fun _ h₁ _ h₂ h ↦ by
      have hss₁ := (mem_filter.mp
        (filter_card_parts_specialSymmetricFinset_eq_noncrossingPairingFinset m ▸ h₁)).1
      have hss₂ := (mem_filter.mp
        (filter_card_parts_specialSymmetricFinset_eq_noncrossingPairingFinset m ▸ h₂)).1
      rw [← edgePartition_gammaPi_eq hss₁, ← edgePartition_gammaPi_eq hss₂, h])
    (fun σ hσ ↦ by
      obtain ⟨hloop, htree, he2⟩ := (mem_filter.mp hσ).2
      have hss := edgePartition_mem_specialSymmetricFinset hloop htree
      have hcg := card_gammaPi_parts hk_pos hss
      have htree_edge := htree.card_edgeFinset
      have hgp_card : (gammaPi (edgePartition σ)).parts.card = σ.parts.card :=
        congrArg (fun τ : Finpartition (univ : Finset (Fin (2 * m))) ↦ τ.parts.card)
          (gammaPi_edgePartition_eq hloop htree)
      rw [Fintype.card_coe, ← walkSym2Finset_eq_edgeFinset_of_isLooplessWalk hloop] at htree_edge
      have hm_card : (edgePartition σ).parts.card = m := by omega
      refine ⟨edgePartition σ, ?_, gammaPi_edgePartition_eq hloop htree⟩
      rw [← filter_card_parts_specialSymmetricFinset_eq_noncrossingPairingFinset m]
      exact mem_filter.mpr ⟨hss, hm_card⟩)
    fun _ _ ↦ rfl).symm

private lemma tendsto_dense_nc_term
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} (hε : IsDenseScaling ε) {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {C_f : ℝ} (hC : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f)
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ} (hw : HasLimitingWeightLaw w μ_w)
    (hM : IsIERAdjacencyEnsemble P M ε f w) {m : ℕ} (hm_pos : 0 < m)
    {π : Finpartition (univ : Finset (Fin (2 * m)))}
    (hπ : π ∈ noncrossingPairingFinset (2 * m)) :
    Tendsto (fun N ↦ denseSigmaTerm P M ε f w N (gammaPi π)) atTop
      (𝓝 (ierHomDensity (partitionGraph π) f μ_w)) := by
  have hw_nn : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i := (hasLimitingWeightLaw_def w μ_w ▸ hw).1
  obtain ⟨hε_nn, hε_lim, hmul_top, _⟩ := denseScaling_asymptotics hε
  obtain ⟨hss, hm_card⟩ := mem_filter.mp
    (filter_card_parts_specialSymmetricFinset_eq_noncrossingPairingFinset m ▸ hπ)
  have hloop := isLooplessWalk_gammaPi hss
  have hcard_gp : (gammaPi π).parts.card = m + 1 := by
    rw [card_gammaPi_parts (by omega) hss, hm_card]
  have h2 : Tendsto (fun N : ℕ ↦ 1 - ε (N + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hε_lim
  have hemp_lim := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_empiricalPartitionSum hf hw π)
  have hlo_lim : Tendsto (fun N : ℕ ↦ ((1 - C_f * ε (N + 1)) / (1 - ε (N + 1))) ^ m *
      empiricalPartitionSum f w (N + 1) π) atTop (𝓝 (ierHomDensity (partitionGraph π) f μ_w)) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 - C_f * ε (N + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hε_lim.const_mul C_f)
    simpa using ((h1.div h2 one_ne_zero).pow m).mul hemp_lim
  have hhi_lim : Tendsto (fun N : ℕ ↦ (1 - ε (N + 1))⁻¹ ^ m *
      empiricalPartitionSum f w (N + 1) π) atTop
      (𝓝 (ierHomDensity (partitionGraph π) f μ_w)) := by
    simpa using ((h2.inv₀ one_ne_zero).pow m).mul hemp_lim
  have hev_sq : ∀ᶠ N in atTop,
      ((1 - C_f * ε (N + 1)) / (1 - ε (N + 1))) ^ m * empiricalPartitionSum f w (N + 1) π ≤
        denseSigmaTerm P M ε f w N (gammaPi π) ∧
      denseSigmaTerm P M ε f w N (gammaPi π) ≤
        (1 - ε (N + 1))⁻¹ ^ m * empiricalPartitionSum f w (N + 1) π := by
    filter_upwards [hmul_top.eventually (eventually_gt_atTop (0 : ℝ)),
      hε_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      (hε_lim.const_mul C_f).eventually (gt_mem_nhds (by rw [mul_zero]; exact zero_lt_one))] with
      N hmul hεh hεC
    have hSM := hM.symmBernoulli (N + 1)
    have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hε0 : 0 ≤ ε (N + 1) := hε_nn (N + 1)
    have hε_pos : 0 < ε (N + 1) := pos_of_mul_pos_right hmul hN_pos.le
    have h1ε_pos : 0 < 1 - ε (N + 1) := by linarith
    set d_N := ((N + 1 : ℕ) : ℝ) * ε (N + 1) * (1 - ε (N + 1))
    have hd_pos : 0 < d_N := mul_pos hmul h1ε_pos
    dsimp only [denseSigmaTerm]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hloop h]
    have hsq2m : (Real.sqrt d_N)⁻¹ ^ (2 * m) = d_N⁻¹ ^ m := by
      rw [pow_mul, inv_pow, Real.sq_sqrt hd_pos.le]
    have hscale : ((N + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt d_N)⁻¹ ^ (2 * m) * ε (N + 1) ^ m =
        (1 - ε (N + 1))⁻¹ ^ m * (((N + 1 : ℕ) : ℝ) ^ (gammaPi π).parts.card)⁻¹ := by
      have hd_step : d_N⁻¹ * ε (N + 1) = ((N + 1 : ℕ) : ℝ)⁻¹ * (1 - ε (N + 1))⁻¹ := by
        dsimp [d_N]; field_simp [hN_pos.ne', hε_pos.ne', h1ε_pos.ne']
      rw [hsq2m, hcard_gp, pow_succ, mul_assoc _ (d_N⁻¹ ^ m), ← mul_pow, hd_step,
        mul_pow, mul_inv, inv_pow]; ring
    have hemp_eq : (((N + 1 : ℕ) : ℝ) ^ (gammaPi π).parts.card)⁻¹ *
        ∑ idx ∈ tupleFiber (N + 1) (gammaPi π),
          ∏ e ∈ walkUpperEdges idx, f (w (N + 1) e.1.1.val) (w (N + 1) e.1.2.val) =
        empiricalPartitionSum f w (N + 1) π := by
      rw [empiricalPartitionSum_def]; congr 1
      exact sum_congr rfl fun idx hidx ↦
        prod_walkUpperEdges_eq_empirical_summand hf (hw_nn (N + 1)) hss hidx
    have hterm (idx : Fin (2 * m) → Fin (N + 1)) (hidx : idx ∈ tupleFiber (N + 1) (gammaPi π)) :=
      integral_walkProd_centered_nc_eq hf hε0 hεC.le hC (hw_nn (N + 1)) hSM hπ hidx
    have hsum_eq :
        ((N + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt d_N)⁻¹ ^ (2 * m) *
          ∑ idx ∈ tupleFiber (N + 1) (gammaPi π),
            ∫ ω, walkProd (fun ω' ↦ M (N + 1) ω' - Matrix.of fun i j ↦
              ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val j.val) idx ω ∂(P (N + 1)) =
        (1 - ε (N + 1))⁻¹ ^ m * ((((N + 1 : ℕ) : ℝ) ^ (gammaPi π).parts.card)⁻¹ *
          ∑ idx ∈ tupleFiber (N + 1) (gammaPi π),
            (∏ e ∈ walkUpperEdges idx, f (w (N + 1) e.1.1.val) (w (N + 1) e.1.2.val)) *
              ∏ e ∈ walkUpperEdges idx,
                (1 - ε (N + 1) * f (w (N + 1) e.1.1.val) (w (N + 1) e.1.2.val))) := by
      rw [sum_congr rfl fun idx hidx ↦ (hterm idx hidx).2]
      simp_rw [mul_assoc (ε (N + 1) ^ m)]; rw [← Finset.mul_sum, ← mul_assoc, hscale, mul_assoc]
    rw [hsum_eq]; refine ⟨?_, ?_⟩
    · have hlo_idx : ∀ idx ∈ tupleFiber (N + 1) (gammaPi π),
          (1 - C_f * ε (N + 1)) ^ m *
            (∏ e ∈ walkUpperEdges idx, f (w (N + 1) e.1.1.val) (w (N + 1) e.1.2.val)) ≤
          (∏ e ∈ walkUpperEdges idx, f (w (N + 1) e.1.1.val) (w (N + 1) e.1.2.val)) *
            ∏ e ∈ walkUpperEdges idx,
              (1 - ε (N + 1) * f (w (N + 1) e.1.1.val) (w (N + 1) e.1.2.val)) :=
        fun idx hidx ↦ by
          rw [mul_comm ((1 - C_f * ε (N + 1)) ^ m) _]
          refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ ↦
            hf.nonneg (hw_nn _ _) (hw_nn _ _))
          conv_lhs => rw [← (hterm idx hidx).1, ← Finset.prod_const (1 - C_f * ε (N + 1))]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun e _ ↦ by
            linarith [mul_le_mul_of_nonneg_left
              (hC (hw_nn (N + 1) e.1.1) (hw_nn (N + 1) e.1.2)) hε0]
      calc ((1 - C_f * ε (N + 1)) / (1 - ε (N + 1))) ^ m * empiricalPartitionSum f w (N + 1) π
          = (1 - ε (N + 1))⁻¹ ^ m * ((((N + 1 : ℕ) : ℝ) ^ (gammaPi π).parts.card)⁻¹ *
              ((1 - C_f * ε (N + 1)) ^ m * ∑ idx ∈ tupleFiber (N + 1) (gammaPi π),
                ∏ e ∈ walkUpperEdges idx, f (w (N + 1) e.1.1.val) (w (N + 1) e.1.2.val))) := by
              rw [← hemp_eq, div_eq_mul_inv, mul_pow]; ring
        _ ≤ _ := by gcongr; rw [Finset.mul_sum]; exact sum_le_sum hlo_idx
    · calc (1 - ε (N + 1))⁻¹ ^ m * ((((N + 1 : ℕ) : ℝ) ^ (gammaPi π).parts.card)⁻¹ *
              ∑ idx ∈ tupleFiber (N + 1) (gammaPi π), _)
          ≤ (1 - ε (N + 1))⁻¹ ^ m * ((((N + 1 : ℕ) : ℝ) ^ (gammaPi π).parts.card)⁻¹ *
              ∑ idx ∈ tupleFiber (N + 1) (gammaPi π),
                ∏ e ∈ walkUpperEdges idx, f (w (N + 1) e.1.1.val) (w (N + 1) e.1.2.val)) := by
              gcongr with idx _
              have hnn : 0 ≤ ∏ e ∈ walkUpperEdges idx,
                  f (w (N + 1) e.1.1.val) (w (N + 1) e.1.2.val) :=
                prod_nonneg fun _ _ ↦ hf.nonneg (hw_nn _ _) (hw_nn _ _)
              refine mul_le_of_le_one_right hnn
                (Finset.prod_le_one₀ (fun e _ ↦ by
                  linarith [mul_le_mul_of_nonneg_left
                    (hC (hw_nn (N + 1) e.1.1) (hw_nn (N + 1) e.1.2)) hε0])
                  (fun e _ ↦ by
                    linarith [mul_nonneg hε0 (hf.nonneg (hw_nn (N + 1) e.1.1)
                      (hw_nn (N + 1) e.1.2))]))
        _ = (1 - ε (N + 1))⁻¹ ^ m * empiricalPartitionSum f w (N + 1) π := by rw [hemp_eq]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
    (hev_sq.mono fun _ h ↦ h.1) (hev_sq.mono fun _ h ↦ h.2)

/-- Dense-regime convergence of expected `k`-th spectral moments of centered zero-diagonal scaled
adjacency matrices to `denseMomentSeq f μ_w k`. -/
theorem tendsto_expected_moment_zeroDiag_centered_denseScaledAdj
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} (hε : IsDenseScaling ε)
    {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ} (hw : HasLimitingWeightLaw w μ_w)
    (hM : IsIERAdjacencyEnsemble P M ε f w) (k : ℕ) :
    Tendsto
      (fun N : ℕ ↦ ∫ ω, ∫ x, x ^ k ∂((zeroDiag (denseScaledAdj (N + 1) (ε (N + 1))
          (M (N + 1) ω - Matrix.of fun i j ↦
            ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val j.val))).spectralMeasure
          (isHermitian_zeroDiag (hM.isHermitian_centered_denseScaledAdj (N + 1) ω)) : Measure ℝ)
        ∂(P (N + 1)))
      atTop (𝓝 (denseMomentSeq f μ_w k)) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine tendsto_const_nhds.congr fun N ↦ ?_
    have hprob := isProb_of_symmBernoulli (hM.symmBernoulli (N + 1)); simp
  · have hw_nn : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i := (hasLimitingWeightLaw_def w μ_w ▸ hw).1
    obtain ⟨C_f, hC_pos, hC⟩ := hf.exists_pos_bound
    simp_rw [expected_moment_zeroDiag_centered_denseScaledAdj_eq hM hk_pos]
    let goodPred : Finpartition (univ : Finset (Fin k)) → Prop :=
      fun σ ↦ IsLooplessWalk σ ∧ (walkGraph σ).IsTree ∧ 2 * (walkSym2Finset σ).card = k
    simp_rw [← Finset.sum_filter_add_sum_filter_not univ goodPred]
    have hrem_sum : Tendsto (fun N ↦ ∑ σ ∈ univ.filter (fun σ ↦ ¬ goodPred σ),
        denseSigmaTerm P M ε f w N σ) atTop (𝓝 0) := by
      rw [← Finset.sum_const_zero]
      exact tendsto_finsetSum _ fun σ hσ ↦
        tendsto_dense_sigmaTerm_zero hε hf hC_pos hC hw_nn hM hk_pos σ (mem_filter.mp hσ).2
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | hodd
    · have hk2m : k = 2 * m := by omega
      subst hk2m
      have hm_pos : 0 < m := by omega
      have hgood_sum (N : ℕ) :
          ∑ σ ∈ univ.filter goodPred, denseSigmaTerm P M ε f w N σ =
            ∑ π ∈ noncrossingPairingFinset (2 * m), denseSigmaTerm P M ε f w N (gammaPi π) := by
        simpa [goodPred] using sum_goodPred_eq_sum_nc hm_pos (fun σ ↦ denseSigmaTerm P M ε f w N σ)
      simp_rw [hgood_sum, denseMomentSeq_two_mul]
      have hgood_lim : Tendsto (fun N ↦ ∑ π ∈ noncrossingPairingFinset (2 * m),
          denseSigmaTerm P M ε f w N (gammaPi π))
          atTop (𝓝 (∑ π ∈ noncrossingPairingFinset (2 * m),
            ierHomDensity (partitionGraph π) f μ_w)) :=
        tendsto_finsetSum _ fun π hπ ↦ tendsto_dense_nc_term hε hf hC hw hM hm_pos hπ
      simpa using hgood_lim.add hrem_sum
    · have hemp_good : univ.filter goodPred = ∅ := by
        rw [filter_eq_empty_iff]; rintro σ _ ⟨_, _, he2⟩
        exact Nat.not_even_iff_odd.mpr hodd ⟨(walkSym2Finset σ).card, by omega⟩
      simp_rw [hemp_good, sum_empty, zero_add, denseMomentSeq_of_odd f μ_w hodd]
      exact hrem_sum

/-- Dense-regime variance concentration: the variance of the normalized `k`-th trace of the
centered zero-diagonal scaled adjacency matrix converges to `0`. -/
theorem tendsto_variance_trace_zeroDiag_centered_denseScaledAdj
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} (hε : IsDenseScaling ε)
    {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i)
    (hM : IsIERAdjacencyEnsemble P M ε f w) (k : ℕ) :
    Tendsto
      (fun N : ℕ ↦ ∫ ω, ((((N + 1 : ℕ) : ℝ))⁻¹ *
          ((zeroDiag (denseScaledAdj (N + 1) (ε (N + 1))
            (M (N + 1) ω - Matrix.of fun i j ↦
              ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val j.val))) ^ k).trace -
        ∫ ω', (((N + 1 : ℕ) : ℝ))⁻¹ *
          ((zeroDiag (denseScaledAdj (N + 1) (ε (N + 1))
            (M (N + 1) ω' - Matrix.of fun i j ↦
              ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val j.val))) ^ k).trace ∂(P (N + 1))) ^ 2
        ∂(P (N + 1)))
      atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine tendsto_const_nhds.congr fun N ↦ ?_
    have hprob := isProb_of_symmBernoulli (hM.symmBernoulli (N + 1)); simp
  · obtain ⟨C_f, hC_pos, hC⟩ := hf.exists_pos_bound
    obtain ⟨hε_nn, hε_lim, hmul_top, hd_top⟩ := denseScaling_asymptotics hε
    let C₁ : ℝ := (max 1 (2 * C_f)) ^ k
    let K₀ : ℝ := 2 * (Fintype.card (Finpartition (univ : Finset (Fin (k + k)))) : ℝ) * C₁
    have hup0 : Tendsto (fun N : ℕ ↦ K₀ * (((N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_natCast_succ.const_mul K₀
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hup0
    filter_upwards [hmul_top.eventually (eventually_gt_atTop (0 : ℝ)),
      hε_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hd_top.eventually (eventually_ge_atTop (1 : ℝ))] with N hmul hεh hd1
    have hSM := hM.symmBernoulli (N + 1)
    have hprob := isProb_of_symmBernoulli hSM
    have hmE := (isSymmetricBernoulliMatrix_def (P (N + 1)) (M (N + 1)) _ ▸ hSM).2.2.2.1
    have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 N
    have hε0 : 0 ≤ ε (N + 1) := hε_nn (N + 1)
    have hε_pos : 0 < ε (N + 1) := pos_of_mul_pos_right hmul (by positivity)
    have h1ε_pos : 0 < 1 - ε (N + 1) := by linarith
    set d_N := ((N + 1 : ℕ) : ℝ) * ε (N + 1) * (1 - ε (N + 1))
    have hd_pos : 0 < d_N := mul_pos hmul h1ε_pos
    let X_N := fun ω : Ω (N + 1) ↦
      M (N + 1) ω - Matrix.of fun i j ↦ ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val j.val
    let Y : (Fin k → Fin (N + 1)) → Ω (N + 1) → ℝ :=
      fun idx ω ↦ walkProd (fun ω' ↦ zeroDiag (X_N ω')) idx ω
    have htr (ω : Ω (N + 1)) : (((N + 1 : ℕ) : ℝ))⁻¹ *
          ((zeroDiag (denseScaledAdj (N + 1) (ε (N + 1)) (X_N ω))) ^ k).trace =
        (((N + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt d_N)⁻¹ ^ k) * ∑ idx : Fin k → Fin (N + 1), Y idx ω := by
      rw [denseScaledAdj_def, zeroDiag_smul]
      exact normalizedTrace_smul_walk_eq hk_pos (Real.sqrt d_N)⁻¹ (fun ω' ↦ zeroDiag (X_N ω')) ω
    have hmeas (idx : Fin k → Fin (N + 1)) : Measurable (Y idx) :=
      measurable_walkProd (measurable_zeroDiag_entries fun i j ↦ (hmE i j).sub_const _) idx
    have hbdd (idx : Fin k → Fin (N + 1)) (ω : Ω (N + 1)) : |Y idx ω| ≤ 1 :=
      abs_walkProd_le_one
        (fun ω' i j ↦ abs_zeroDiag_le_of_abs_le zero_le_one (abs_centered_entry_le_one hSM ω') i j)
        idx ω
    change ∫ ω, (((N + 1 : ℕ) : ℝ)⁻¹ *
          ((zeroDiag (denseScaledAdj (N + 1) (ε (N + 1)) (X_N ω))) ^ k).trace -
        ∫ ω', ((N + 1 : ℕ) : ℝ)⁻¹ *
          ((zeroDiag (denseScaledAdj (N + 1) (ε (N + 1)) (X_N ω'))) ^ k).trace ∂(P (N + 1))) ^ 2
        ∂(P (N + 1)) ≤ K₀ * (((N + 1 : ℕ) : ℝ))⁻¹
    simp_rw [htr]; rw [variance_const_mul_sum_eq _ hmeas hbdd]
    let cov : (Fin k → Fin (N + 1)) × (Fin k → Fin (N + 1)) → ℝ := fun p ↦
      ∫ ω, Y p.1 ω * Y p.2 ω ∂(P (N + 1)) -
        (∫ ω, Y p.1 ω ∂(P (N + 1))) * (∫ ω, Y p.2 ω ∂(P (N + 1)))
    have hsqd : (Real.sqrt d_N)⁻¹ ^ 2 = d_N⁻¹ := by rw [inv_pow, Real.sq_sqrt hd_pos.le]
    have hscale_sq : (((N + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt d_N)⁻¹ ^ k) ^ 2 =
        ((N + 1 : ℕ) : ℝ)⁻¹ ^ 2 * d_N⁻¹ ^ k := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, hsqd]
    rw [hscale_sq]
    refine (sum_pair_tupleFiber_le (by positivity) cov (((N + 1 : ℕ) : ℝ)⁻¹ ^ 2 * d_N⁻¹ ^ k)
        (2 * C₁ * ((N + 1 : ℕ) : ℝ)⁻¹) (by positivity) fun σ {idx} hidx ↦ ?_).trans_eq
      (by dsimp [K₀]; ring)
    set idx₁ := splitLeft idx; set idx₂ := splitRight idx
    by_cases hloop : (∃ j, idx₁ j = idx₁ (cyclicShiftPerm k j)) ∨
        (∃ j, idx₂ j = idx₂ (cyclicShiftPerm k j))
    · have hzero : Y idx₁ = 0 ∨ Y idx₂ = 0 := by
        rcases hloop with ⟨j, hj⟩ | ⟨j, hj⟩
        · left; ext ω; simp only [Y, walkProd_def, Pi.zero_apply]
          exact Finset.prod_eq_zero (mem_univ j) (by simp [hj])
        · right; ext ω; simp only [Y, walkProd_def, Pi.zero_apply]
          exact Finset.prod_eq_zero (mem_univ j) (by simp [hj])
      have hcov0 : cov (idx₁, idx₂) = 0 := by
        dsimp only [cov]
        rcases hzero with hz1 | hz2
        · simp only [hz1, Pi.zero_apply, zero_mul, integral_zero, sub_self]
        · simp only [hz2, Pi.zero_apply, mul_zero, integral_zero, sub_self]
      rw [hcov0, mul_zero]; positivity
    · push Not at hloop
      have hY1 : Y idx₁ = walkProd X_N idx₁ := by
        ext ω; simp only [Y, walkProd_def]
        exact prod_congr rfl fun j _ ↦ zeroDiag_apply_of_ne _ (hloop.1 j)
      have hY2 : Y idx₂ = walkProd X_N idx₂ := by
        ext ω; simp only [Y, walkProd_def]
        exact prod_congr rfl fun j _ ↦ zeroDiag_apply_of_ne _ (hloop.2 j)
      have hcov_eq : cov (idx₁, idx₂) =
          (∫ ω, walkProd X_N idx₁ ω * walkProd X_N idx₂ ω ∂(P (N + 1))) -
          (∫ ω, walkProd X_N idx₁ ω ∂(P (N + 1))) *
            (∫ ω, walkProd X_N idx₂ ω ∂(P (N + 1))) := by
        dsimp only [cov]; rw [hY1, hY2]
      by_cases hdisj : Disjoint (walkUpperEdges idx₁) (walkUpperEdges idx₂)
      · rw [hcov_eq, cov_centered_disjoint_eq_zero hSM hdisj, sub_self, mul_zero]; positivity
      · have hinter := Finset.not_disjoint_iff_nonempty_inter.mp hdisj
        rw [hcov_eq]
        exact centered_cov_shared_bound hk_pos hN1 hε0 hε_pos hεh hf hC_pos hC (hw (N + 1))
          hSM hd1 hidx hinter

/-- Dense-regime convergence in probability of the `k`-th empirical spectral moment of centered
zero-diagonal scaled adjacency matrices to `denseMomentSeq f μ_w k`. -/
theorem tendstoInProb_normalizedTrace_zeroDiag_centered_denseScaledAdj
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} (hε : IsDenseScaling ε)
    {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ} (hw : HasLimitingWeightLaw w μ_w)
    (hM : IsIERAdjacencyEnsemble P M ε f w) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (P (N + 1)).real {ω : Ω (N + 1) |
      δ ≤ |∫ x, x ^ k ∂((zeroDiag (denseScaledAdj (N + 1) (ε (N + 1))
          (M (N + 1) ω - Matrix.of fun i j ↦
            ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val j.val))).spectralMeasure
          (isHermitian_zeroDiag (hM.isHermitian_centered_denseScaledAdj (N + 1) ω)) : Measure ℝ) -
        denseMomentSeq f μ_w k|}) atTop (𝓝 0) := by
  have (N : ℕ) : IsProbabilityMeasure (P (N + 1)) :=
    isProb_of_symmBernoulli (hM.symmBernoulli (N + 1))
  have hw_nn : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i := (hasLimitingWeightLaw_def w μ_w ▸ hw).1
  let C_mat : ∀ N, Ω (N + 1) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun N ω ↦
    zeroDiag (denseScaledAdj (N + 1) (ε (N + 1))
      (M (N + 1) ω - Matrix.of fun i j ↦ ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val j.val))
  let T : ∀ N, Ω (N + 1) → ℝ := fun N ω ↦ ((N + 1 : ℕ) : ℝ)⁻¹ * ((C_mat N ω) ^ k).trace
  have hT_eq (N : ℕ) (ω : Ω (N + 1)) :
      ∫ x, x ^ k ∂((C_mat N ω).spectralMeasure
          (isHermitian_zeroDiag (hM.isHermitian_centered_denseScaledAdj (N + 1) ω)) :
          Measure ℝ) = T N ω :=
    integral_pow_spectralMeasure_eq_normalized_trace (C_mat N ω) _ k
  have hmean : Tendsto (fun N ↦ ∫ ω, T N ω ∂(P (N + 1))) atTop (𝓝 (denseMomentSeq f μ_w k)) := by
    simp_rw [← hT_eq]; exact tendsto_expected_moment_zeroDiag_centered_denseScaledAdj hε hf hw hM k
  have hvar : Tendsto (fun N ↦ ∫ ω, (T N ω - ∫ ω', T N ω' ∂(P (N + 1))) ^ 2 ∂(P (N + 1)))
      atTop (𝓝 0) :=
    tendsto_variance_trace_zeroDiag_centered_denseScaledAdj hε hf hw_nn hM k
  have hgoal : (fun N : ℕ ↦ (P (N + 1)).real {ω : Ω (N + 1) |
      δ ≤ |∫ x, x ^ k ∂((C_mat N ω).spectralMeasure
          (isHermitian_zeroDiag (hM.isHermitian_centered_denseScaledAdj (N + 1) ω)) :
          Measure ℝ) - denseMomentSeq f μ_w k|}) =
      fun N : ℕ ↦ (P (N + 1)).real {ω : Ω (N + 1) | δ ≤ |T N ω - denseMomentSeq f μ_w k|} := by
    ext N; congr 1; ext ω; simp only [Set.mem_ofPred_eq, hT_eq N ω]
  change Tendsto (fun N : ℕ ↦ (P (N + 1)).real {ω : Ω (N + 1) |
      δ ≤ |∫ x, x ^ k ∂((C_mat N ω).spectralMeasure
          (isHermitian_zeroDiag (hM.isHermitian_centered_denseScaledAdj (N + 1) ω)) :
          Measure ℝ) - denseMomentSeq f μ_w k|}) atTop (𝓝 0)
  rw [hgoal]
  refine tendstoInProb_of_tendsto_mean_of_tendsto_variance (fun N ↦ ?_) hmean hvar hδ
  have hSM := hM.symmBernoulli (N + 1)
  have hmE := (isSymmetricBernoulliMatrix_def (P (N + 1)) (M (N + 1)) _ ▸ hSM).2.2.2.1
  set s := (Real.sqrt (((N + 1 : ℕ) : ℝ) * ε (N + 1) * (1 - ε (N + 1))))⁻¹
  refine integrable_normalizedTrace_pow (P := P (N + 1)) (A := C_mat N)
    (measurable_zeroDiag_entries fun i j ↦ by
      simp only [denseScaledAdj_apply, Matrix.sub_apply, Matrix.of_apply]
      exact ((hmE i j).sub_const _).const_mul _)
    (B := |s|) (fun ω i j ↦ abs_zeroDiag_le_of_abs_le (abs_nonneg s) (fun i j ↦ by
      simp only [denseScaledAdj_apply, Matrix.sub_apply, Matrix.of_apply, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg s) (abs_centered_entry_le_one hSM ω i j)) i j) k

end Papers.arxiv_2312_02805

end
