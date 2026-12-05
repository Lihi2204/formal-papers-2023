module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro H. G. Lugão, Renato Portugal,
   "Quantum search by continuous-time quantum walk on t-designs", arXiv:2310.14141 (v1),
   https://arxiv.org/abs/2310.14141v1, DOI: https://doi.org/10.1007/s11128-024-04355-4. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14141.SamePartSearch
public import Papers.arxiv_2310_14141.HadamardDesignWitness

/-!
# Quantum Search on Symmetric `t`-Designs: Ground Eigenvector, `m = 1, 2`, and Witnesses

Formalizes the ground eigenvector coordinate/overlap estimates for `m` same-part marked vertices
(`10000 * m ≤ v`), the specializations to `m = 1` (Section 3.1), the `k = v` complete-bipartite
limit remark, `m = 2` (Section 3.2 Case 3), and concrete Hadamard design non-vacuity witnesses of
Lugão and Portugal (arXiv:2310.14141v1).

## Main declarations

- **Symmetric ground eigenvector**: `Papers.arxiv_2310_14141.exists_samePart_eigenvector_bounds`
- **Single-marked (`m = 1`) and `m = 2` specializations**:
  `samePartGamma_one_eq_secularSumOne`, `samePartSumTwo_one_eq_secularSumTwo`,
  `singleMarked_eps_sq_div_mu0_sub_le`, `abs_searchSuccessProb_singleMarked_sub_le`,
  `completeBipartite_limit_remark`, `samePartGamma_two_eq`,
  `abs_searchSuccessProb_twoSamePart_sub_le`
- **Concrete non-vacuity witnesses**: `fano_singleMarked_search_witness`,
  `hadamardFifteen_twoSamePart_search_witness`, `sylvesterTwelve_eigenvector_witness`

## Source correspondence

Corresponds to Section 3.1 (`sn-article.tex:291–305`), Section 3.2 Case 3
(`sn-article.tex:409–424`), and the eigenvector amplitude and overlap analysis in Section 3.2
(`sn-article.tex:463–471`) of `sn-article.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_14141

open scoped Finset Matrix ComplexConjugate

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by
  rcases i with ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

private lemma sqrt_two_le : Real.sqrt 2 ≤ 3 / 2 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private lemma designSpectralProj_samePart_apply {V : Type*} [DecidableEq V]
    (B : Finset (Finset V)) (t v k l : ℕ) {w w' : V ⊕ B} (hsame : w.isLeft = w'.isLeft) :
    designSpectralProj V B t v k l 0 w w' = (2 * (v : ℝ))⁻¹ ∧
      designSpectralProj V B t v k l 1 w w' =
        (2 : ℝ)⁻¹ * ((if w = w' then 1 else 0) - (v : ℝ)⁻¹) ∧
      designSpectralProj V B t v k l 2 w w' =
        (2 : ℝ)⁻¹ * ((if w = w' then 1 else 0) - (v : ℝ)⁻¹) ∧
      designSpectralProj V B t v k l 3 w w' = (2 * (v : ℝ))⁻¹ := by
  rcases w with p₁ | β₁ <;> rcases w' with p₂ | β₂ <;> simp_all [designSpectralProj_zero,
    designSpectralProj_one, designSpectralProj_two, designSpectralProj_three]

private lemma design_real_facts {V : Type*} [Fintype V] {t v k l : ℕ} {B : Finset (Finset V)}
    (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l) (hsym : #B = v) :
    3 ≤ v ∧ 2 ≤ k ∧ 0 < (k : ℝ) ∧ 0 < (v : ℝ) ∧
      0 ≤ (designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ) ∧
      0 < (k : ℝ) ^ 2 - (designReplication t v k l : ℝ) + (designPairCount t v k l : ℝ) ∧
      Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) < (k : ℝ) := by
  have ⟨hk2, hv3⟩ := symmetric_two_le_blockSize ht htv hB hsym
  have hsq := symmetric_sq_sub_eq ht htv hB hsym
  have hr := symmetric_replication_eq_blockSize ht htv hB hsym
  have hpair := symmetric_pairCount_pos_and_lt ht htv hB hsym
  refine ⟨hv3, hk2, Nat.cast_pos.mpr (by omega), Nat.cast_pos.mpr (by omega), ?_, ?_, hsq.2.2⟩
  · rw [hr]; exact sub_nonneg.mpr (Nat.cast_le.mpr hpair.2.le)
  · linarith [hsq.2.1]

/-! ### 4. Eigenvector Marked-Coordinate Magnitude and Uniform Overlap -/

section SamePartEigenvector

private lemma partial_frac_step {μ Δ δ : ℝ} (hΔ : Δ ≠ 0) (hg : Δ - δ ≠ 0) :
    μ / (-Δ + δ) = -(μ / Δ + δ * (μ / Δ ^ 2) + δ ^ 2 * (μ / (Δ ^ 2 * (Δ - δ)))) := by
  rw [show -Δ + δ = -(Δ - δ) by ring]; field_simp [hΔ, hg]; ring

private lemma secularRationalFn_eq_one_add_sum {φ μ : Fin 4 → ℝ} {γ eps δ : ℝ}
    (hγ_opt : ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) = 1)
    (heps_sq : eps ^ 2 = μ 0 / ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) ^ 2)
    (heps : 0 < eps) (hδ : δ ≠ 0) (hΔ_pos : ∀ j : Fin 3, 0 < γ * (φ 0 - φ j.succ))
    (hgap : ∀ j : Fin 3, γ * (φ 0 - φ j.succ) - δ ≠ 0) :
    1 + ∑ l : Fin 4, μ l / ((-γ * φ 0 + δ) + γ * φ l) =
      secularRationalFn (μ 0) eps (fun j ↦ μ j.succ) (fun j ↦ γ * (φ 0 - φ j.succ)) δ := by
  have hS₂_ne : (∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) ^ 2) ≠ 0 := fun h0 ↦ by
    rw [h0, div_zero] at heps_sq; linarith [sq_pos_of_pos heps]
  have hS₂_eq : ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) ^ 2 = μ 0 / eps ^ 2 :=
    eq_div_of_mul_eq (sq_pos_of_pos heps).ne' (by rw [mul_comm, heps_sq, div_mul_cancel₀ _ hS₂_ne])
  rw [Fin.sum_univ_succ, secularRationalFn_def, show (-γ * φ 0 + δ) + γ * φ 0 = δ by ring]
  have hj : ∀ j : Fin 3, μ j.succ / ((-γ * φ 0 + δ) + γ * φ j.succ) =
      -(μ j.succ / (γ * (φ 0 - φ j.succ)) + δ * (μ j.succ / (γ * (φ 0 - φ j.succ)) ^ 2) +
        δ ^ 2 * (μ j.succ / ((γ * (φ 0 - φ j.succ)) ^ 2 * (γ * (φ 0 - φ j.succ) - δ)))) :=
    fun j ↦ by
      rw [show (-γ * φ 0 + δ) + γ * φ j.succ = -(γ * (φ 0 - φ j.succ)) + δ by ring]
      exact partial_frac_step (hΔ_pos j).ne' (hgap j)
  rw [Finset.sum_congr rfl fun j _ ↦ hj j]
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hγ_opt, hS₂_eq]; field_simp [hδ, heps.ne']; ring

private lemma dot_extendByZero_ones_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    {E : Matrix V V ℝ} {W : Finset V} {μ : ℝ} (hrow : ∀ w : W, ∑ w' : W, E w.1 w'.1 = μ) :
    extendByZero W (fun _ ↦ (1 : ℝ)) ⬝ᵥ (E *ᵥ extendByZero W (fun _ ↦ (1 : ℝ))) =
      (W.card : ℝ) * μ := by
  rw [dotProduct]
  have h1 : ∀ u : V, extendByZero W (fun _ ↦ (1 : ℝ)) u *
      (E *ᵥ extendByZero W (fun _ ↦ (1 : ℝ))) u =
      if u ∈ W then ∑ w' : W, E u w'.1 else 0 := fun u ↦ by
    by_cases hu : u ∈ W
    · simp only [extendByZero_mem _ _ hu, one_mul, hu, ↓reduceIte, Matrix.mulVec, dotProduct]
      rw [← (Finset.sum_subset (Finset.subset_univ W) fun v _ hv ↦ by simp [hv]),
        ← Finset.sum_coe_sort W]
      exact Finset.sum_congr rfl fun w' _ ↦ by simp
    · simp [hu]
  simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_coe_sort W, hrow,
    Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

private lemma samePart_D_sec_diff_le {m v : ℕ} {μ₀ eps δ_pos : ℝ} {μ_ex Δ : Fin 3 → ℝ}
    (hμ₀ : 0 < μ₀) (heps : 0 < eps) (hΔ_le : ∀ j, (1 / 6 : ℝ) ≤ Δ j)
    (hμ_ex : ∀ j, 0 ≤ μ_ex j) (heps_sq : eps ^ 2 = μ₀ / ∑ j : Fin 3, μ_ex j / Δ j ^ 2)
    (hS₂_pos : 0 < ∑ j : Fin 3, μ_ex j / Δ j ^ 2)
    (hM₃_le : ∑ j : Fin 3, μ_ex j / Δ j ^ 3 ≤ (∑ j : Fin 3, μ_ex j / Δ j ^ 2) / (1 / 6))
    (heps_le50 : eps ≤ 1 / 50) (hmv_eps : eps ≤ 2 * Real.sqrt ((m : ℝ) / v))
    (hδ_mem : δ_pos ∈ Set.Icc (eps - 4 * eps ^ 4 * (∑ j : Fin 3, μ_ex j / Δ j ^ 3) / μ₀) eps)
    (hF : secularRationalFn μ₀ eps μ_ex Δ δ_pos = 0) :
    let D_sec := secularNormFactor μ₀ μ_ex Δ δ_pos
    |D_sec - 1| ≤ 768 * Real.sqrt ((m : ℝ) / v) ∧ |D_sec - 1| ≤ 1 := by
  intro D_sec
  have heps_le : eps ≤ (1 / 4) * (1 / 6 : ℝ) := heps_le50.trans (by norm_num)
  have hη_le : 4 * eps ^ 4 * (∑ j : Fin 3, μ_ex j / Δ j ^ 3) / μ₀ ≤
      4 * eps * (eps / (1 / 6 : ℝ)) := by
    calc 4 * eps ^ 4 * (∑ j : Fin 3, μ_ex j / Δ j ^ 3) / μ₀
        ≤ 4 * eps ^ 4 * ((∑ j : Fin 3, μ_ex j / Δ j ^ 2) / (1 / 6)) / μ₀ := by gcongr
      _ = 4 * eps * (eps / (1 / 6 : ℝ)) *
            (eps ^ 2 * (∑ j : Fin 3, μ_ex j / Δ j ^ 2) / μ₀) := by ring
      _ = 4 * eps * (eps / (1 / 6 : ℝ)) := by
          rw [heps_sq, div_mul_cancel₀ _ hS₂_pos.ne', div_self hμ₀.ne', mul_one]
  have hδ_pos : 0 < δ_pos := by
    have h24 : 4 * eps * (eps / (1 / 6 : ℝ)) ≤ (1 / 2) * eps := by
      calc 4 * eps * (eps / (1 / 6 : ℝ)) = 24 * eps * eps := by ring
        _ ≤ 24 * (1 / 50) * eps := by gcongr
        _ ≤ (1 / 2) * eps := by linarith
    linarith [hδ_mem.1]
  by_cases hx : eps / (1 / 6 : ℝ) < 1 / 64
  · have hδ_abs : |δ_pos| ≤ (3 / 2) * eps := by rw [abs_of_pos hδ_pos]; linarith [hδ_mem.2]
    have hδ_near : |δ_pos - 1 * eps| ≤ 4 * eps * (eps / (1 / 6 : ℝ)) := by
      rw [one_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hδ_mem.2)]
      linarith [hδ_mem.1]
    have hsec := abs_secularNormFactor_sub_le hμ₀ heps (by norm_num) hΔ_le hμ_ex heps_le hx
      heps_sq (σ := 1) (one_pow 2) hδ_abs hδ_near hF
    dsimp only at hsec
    set x := eps / (1 / 6 : ℝ); set S_ex := ∑ j : Fin 3, μ_ex j / Δ j ^ 2
    set M_ex := ∑ j : Fin 3, μ_ex j / Δ j ^ 3; set u := eps * M_ex / S_ex
    have hu_nn : 0 ≤ u := by
      have : 0 ≤ M_ex := Finset.sum_nonneg fun j _ ↦
        div_nonneg (hμ_ex j) (pow_nonneg (by linarith [hΔ_le j]) 3)
      positivity
    have hu_le : u ≤ x := by
      calc u = eps * M_ex / S_ex := rfl
        _ ≤ eps * (S_ex / (1 / 6 : ℝ)) / S_ex := by gcongr
        _ = x := by dsimp [x]; field_simp [hS₂_pos.ne']
    have h92 : 92 * x ^ 2 ≤ 2 * x := by
      calc 92 * x ^ 2 = 92 * x * x := by ring
        _ ≤ 92 * (1 / 64) * x := by gcongr
        _ ≤ 2 * x := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hD3 : |D_sec - 1| ≤ 3 * x := by
      rw [show D_sec - 1 = (D_sec - (1 + 1 * u)) + u by ring]
      exact ((abs_add_le _ _).trans_eq (by rw [abs_of_nonneg hu_nn])).trans (by linarith)
    have hx_le : x ≤ 12 * Real.sqrt ((m : ℝ) / v) := by dsimp [x]; linarith
    exact ⟨hD3.trans (by linarith), hD3.trans (by linarith)⟩
  · have hge : 1 / 64 ≤ eps / (1 / 6 : ℝ) := le_of_not_gt hx
    have hD_nn : 0 ≤ D_sec := by
      dsimp only [D_sec]; rw [secularNormFactor_def]
      exact mul_nonneg (div_nonneg (sq_nonneg _) hμ₀.le)
        (Finset.sum_nonneg fun j _ ↦ div_nonneg (hμ_ex j) (sq_nonneg _))
    have hD_le : D_sec ≤ 64 / 49 := by
      dsimp only [D_sec]; rw [secularNormFactor_def]
      have hsum_le : ∑ j : Fin 3, μ_ex j / (Δ j - δ_pos) ^ 2 ≤
          (64 / 49 : ℝ) * ∑ j : Fin 3, μ_ex j / Δ j ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
        have hΔj : (1 / 6 : ℝ) ≤ Δ j := hΔ_le j
        have hgap : (7 / 8 : ℝ) * Δ j ≤ Δ j - δ_pos := by linarith [hδ_mem.2]
        exact (div_le_div_of_nonneg_left (hμ_ex j) (by positivity)
          (pow_le_pow_left₀ (by positivity) hgap 2)).trans_eq (by ring)
      have hδ_sq : δ_pos ^ 2 ≤ eps ^ 2 := sq_le_sq' (by linarith) hδ_mem.2
      calc (δ_pos ^ 2 / μ₀) * ∑ j : Fin 3, μ_ex j / (Δ j - δ_pos) ^ 2
          ≤ (eps ^ 2 / μ₀) * ((64 / 49 : ℝ) * ∑ j : Fin 3, μ_ex j / Δ j ^ 2) := by
            gcongr
            exact Finset.sum_nonneg fun j _ ↦ div_nonneg (hμ_ex j) (sq_nonneg _)
        _ = 64 / 49 := by rw [heps_sq]; field_simp [hμ₀.ne', hS₂_pos.ne']
    have hD1 : |D_sec - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨hD1.trans (by linarith), hD1⟩

/-- Existence and quantitative coordinate/overlap estimates for the symmetric secular ground
eigenvector `ψ_hat` associated to `u = 1` and `δ_pos ∈ [ε / 2, ε]` when `10000 * m ≤ v`
(`sn-article.tex:465-471`). -/
theorem exists_samePart_eigenvector_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l m : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) {W : Finset (V ⊕ B)}
    (hW_part : InSamePart W) (hW_card : #W = m) (hm : 1 ≤ m) (hsmall : 10000 * m ≤ v) :
    let r := (designReplication t v k l : ℝ)
    let lam2 := (designPairCount t v k l : ℝ)
    let φ := designEigenvalue t v k l
    let E := designSpectralProj V B t v k l
    let μ := samePartWeights v m
    let γ := samePartGamma v k r lam2 m
    let eps := Real.sqrt (μ 0 / ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) ^ 2)
    ∃ δ_pos ∈ Set.Icc (eps / 2) eps,
      let lam := -γ * (k : ℝ) + δ_pos
      ∃ (hreg : ∀ i : Fin 4, lam + γ * φ i ≠ 0)
        (hu_ker : secularMatrix φ E γ lam W *ᵥ (fun _ : W ↦ (1 : ℝ)) = 0),
        let ψ := (ker_secularMatrix_equiv_eigenspace (isSpectralDecomp4_design ht htv hB hsym)
          hreg W ⟨fun _ ↦ 1, hu_ker⟩).1
        let ψ_hat := (Real.sqrt (ψ ⬝ᵥ ψ))⁻¹ • ψ
        searchHamiltonian (designLeviGraph V B) γ W *ᵥ ψ_hat = lam • ψ_hat ∧
        ψ_hat ⬝ᵥ ψ_hat = 1 ∧
        (∀ w : W, |ψ_hat w.1| = (Real.sqrt (ψ ⬝ᵥ ψ))⁻¹) ∧
        (∀ w : W, |(|ψ_hat w.1|) - (k : ℝ) / (Real.sqrt (2 * m) *
          Real.sqrt ((k : ℝ) ^ (2 : ℕ) + r - lam2))| ≤ 2500 / Real.sqrt v) ∧
        |uniformInitialState (V ⊕ B) ⬝ᵥ ψ_hat + Real.sqrt 2 / 2| ≤
          768 * Real.sqrt ((m : ℝ) / v) := by
  intro r lam2 φ E μ γ eps
  have h2m : 2 * m ≤ v := by omega
  have hmv : m ≤ v := by omega
  obtain ⟨hv3, hk2, hk_pos, hv_pos, _, _, _⟩ := design_real_facts ht htv hB hsym
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsmall_r : 10000 * (m : ℝ) ≤ v := by exact_mod_cast hsmall
  have hmv_small : Real.sqrt ((m : ℝ) / v) ≤ 1 / 100 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, (div_le_iff₀ hv_pos).mpr (by linarith)⟩
  have hμ_nonneg : ∀ i : Fin 4, 0 ≤ μ i := samePartWeights_nonneg hmv
  have hμ₀ : 0 < μ 0 := by dsimp [μ]; rw [samePartWeights_zero]; positivity
  have hγ_opt := sum_samePartWeights_div_samePartGamma_eq_one ht htv hB hsym hm hmv
  have hΔ_le : ∀ j : Fin 3, (1 / 6 : ℝ) ≤ γ * (φ 0 - φ j.succ) :=
    samePart_gap_ge ht htv hB hsym hm h2m
  have heps_b := samePart_eps_bounds ht htv hB hsym hm h2m; dsimp only at heps_b
  have heps_pos : 0 < eps := lt_of_lt_of_le (by positivity) heps_b.1
  have heps_le50 : eps ≤ 1 / 50 := heps_b.2.1.trans (by linarith)
  let Δ : Fin 3 → ℝ := fun j ↦ γ * (φ 0 - φ j.succ)
  let S₂_red : ℝ := ∑ j : Fin 3, μ j.succ / Δ j ^ 2
  let M₃ : ℝ := ∑ j : Fin 3, μ j.succ / Δ j ^ 3
  have hS₂_pos : 0 < S₂_red := by
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hγ_opt]; exact one_ne_zero)
    have hμj : 0 < μ j.succ :=
      lt_of_le_of_ne (hμ_nonneg j.succ) fun h ↦ hj (by dsimp [μ] at h; rw [← h, zero_div])
    exact Finset.sum_pos' (fun i _ ↦ div_nonneg (hμ_nonneg i.succ) (sq_nonneg _))
      ⟨j, Finset.mem_univ j, div_pos hμj (sq_pos_of_pos (by linarith only [hΔ_le j]))⟩
  have heps_sq : eps ^ 2 = μ 0 / S₂_red := Real.sq_sqrt (div_pos hμ₀ hS₂_pos).le
  have hM₃_le : M₃ ≤ S₂_red / (1 / 6 : ℝ) := by
    rw [Finset.sum_div]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hΔj : (1 / 6 : ℝ) ≤ Δ j := hΔ_le j
    exact (div_le_div_of_nonneg_left (hμ_nonneg j.succ) (by positivity)
      ((mul_le_mul_of_nonneg_right hΔj (sq_nonneg (Δ j))).trans_eq (by ring))).trans_eq
      (by rw [div_div, mul_comm])
  have hη_bound : 4 * eps ^ 4 * M₃ / μ 0 ≤ 24 * eps ^ 2 := by
    calc 4 * eps ^ 4 * M₃ / μ 0 ≤ 4 * eps ^ 4 * (S₂_red / (1 / 6 : ℝ)) / μ 0 := by gcongr
      _ = 24 * eps ^ 2 * (eps ^ 2 * S₂_red / μ 0) := by ring
      _ = 24 * eps ^ 2 := by rw [heps_sq, div_mul_cancel₀ _ hS₂_pos.ne', div_self hμ₀.ne', mul_one]
  have hη_half : 4 * eps ^ 4 * M₃ / μ 0 ≤ (1 / 2) * eps := by
    calc 4 * eps ^ 4 * M₃ / μ 0 ≤ 24 * eps ^ 2 := hη_bound
      _ = (24 * eps) * eps := by ring
      _ ≤ (24 * (1 / 50)) * eps := by gcongr
      _ ≤ (1 / 2) * eps := by nlinarith only [heps_pos]
  obtain ⟨δ_pos, hδ_mem, hF⟩ := (exists_secular_roots hμ₀ heps_pos (by norm_num) hΔ_le
    (fun j ↦ hμ_nonneg j.succ) (heps_le50.trans (by norm_num)) hη_half).1
  have hδ_pos : 0 < δ_pos := by linarith only [hδ_mem.1, hη_half, heps_pos]
  have hΔ_diff : ∀ j : Fin 3, 0 < Δ j - δ_pos := fun j ↦ by
    dsimp only [Δ]; linarith only [hΔ_le j, hδ_mem.2, heps_le50]
  refine ⟨δ_pos, ⟨by linarith only [hδ_mem.1, hη_half], hδ_mem.2⟩, ?_⟩
  intro lam
  have hreg : ∀ i : Fin 4, lam + γ * φ i ≠ 0 := fun i ↦ by
    induction i using fin4_cases
    · rw [show lam + γ * φ 0 = δ_pos by dsimp [lam, φ]; rw [designEigenvalue_zero]; ring]
      exact hδ_pos.ne'
    · rw [show lam + γ * φ 1 = -(Δ 0 - δ_pos) by dsimp [lam, Δ, φ]; simp; ring]
      exact neg_ne_zero.mpr (hΔ_diff 0).ne'
    · rw [show lam + γ * φ 2 = -(Δ 1 - δ_pos) by dsimp [lam, Δ, φ]; simp; ring]
      exact neg_ne_zero.mpr (hΔ_diff 1).ne'
    · rw [show lam + γ * φ 3 = -(Δ 2 - δ_pos) by dsimp [lam, Δ, φ]; simp; ring]
      exact neg_ne_zero.mpr (hΔ_diff 2).ne'
  have hu_ker : secularMatrix φ E γ lam W *ᵥ (fun _ : W ↦ (1 : ℝ)) = 0 := by
    have hlam_eq : lam = -γ * φ 0 + δ_pos := by dsimp [lam, φ]; rw [designEigenvalue_zero]
    rw [secularMatrix_samePart_eq hW_part γ lam,
      mulVec_allOnes_circulant ((Fintype.card_coe W).trans hW_card),
      samePartSecularDiag_add_mul_samePartSecularOff v m (by omega) γ lam]
    have hzero : 1 + ∑ i : Fin 4, μ i / (lam + γ * φ i) = 0 := by
      rw [hlam_eq, secularRationalFn_eq_one_add_sum hγ_opt heps_sq heps_pos hδ_pos.ne'
        (fun j ↦ by linarith only [hΔ_le j])
        (fun j ↦ by change Δ j - δ_pos ≠ 0; exact (hΔ_diff j).ne'), hF]
    change (1 + ∑ i : Fin 4, μ i / (lam + γ * φ i)) • (fun _ : W ↦ (1 : ℝ)) = 0
    rw [hzero, zero_smul]
  refine ⟨hreg, hu_ker, ?_⟩
  intro ψ ψ_hat
  have hdecomp := isSpectralDecomp4_design ht htv hB hsym
  have hbal := isSpectrallyRowBalanced_samePart ht htv hB hsym hW_part hW_card hmv
  have hov := overlap_eigenvector_uniform hdecomp (designSpectralProj_zero_eq hB hsym) γ lam W
    (fun _ : W ↦ (1 : ℝ))
  change uniformInitialState (V ⊕ B) ⬝ᵥ ψ = _ ∧ ψ ⬝ᵥ ψ = _ at hov
  set D_sec := secularNormFactor (μ 0) (fun j ↦ μ j.succ) Δ δ_pos
  have hD_nn : 0 ≤ D_sec := by
    dsimp only [D_sec]; rw [secularNormFactor_def]
    exact mul_nonneg (div_nonneg (sq_nonneg _) hμ₀.le)
      (Finset.sum_nonneg fun j _ ↦ div_nonneg (hμ_nonneg j.succ) (sq_nonneg _))
  have hψ_norm : ψ ⬝ᵥ ψ = ((m : ℝ) * μ 0 / δ_pos ^ 2) * (1 + D_sec) := by
    rw [hov.2, Fin.sum_univ_succ]
    have hrow : ∀ i : Fin 4, extendByZero W (fun _ ↦ (1 : ℝ)) ⬝ᵥ
        (E i *ᵥ extendByZero W (fun _ ↦ (1 : ℝ))) = (m : ℝ) * μ i := fun i ↦ by
      rw [← hW_card]; exact dot_extendByZero_ones_mulVec (((isSpectrallyRowBalanced_def _ _ _).mp
        hbal).2 i)
    dsimp only [E] at hrow
    simp_rw [hrow, show lam + γ * designEigenvalue t v k l 0 = δ_pos by
      dsimp [lam]; rw [designEigenvalue_zero]; ring]
    have hj : ∀ j : Fin 3, (lam + γ * φ j.succ)⁻¹ ^ 2 = ((Δ j - δ_pos) ^ 2)⁻¹ := fun j ↦ by
      rw [show lam + γ * φ j.succ = -(Δ j - δ_pos) by
        dsimp [lam, Δ, φ]; rw [designEigenvalue_zero]; ring, inv_neg, neg_sq, inv_pow]
    dsimp only [φ] at hj
    simp_rw [hj]
    dsimp only [D_sec]
    rw [secularNormFactor_def]
    calc δ_pos⁻¹ ^ 2 * ((m : ℝ) * μ 0) +
            ∑ x : Fin 3, ((Δ x - δ_pos) ^ 2)⁻¹ * ((m : ℝ) * μ x.succ)
        = ((m : ℝ) * μ 0 / δ_pos ^ 2) * 1 +
            ∑ x : Fin 3, ((m : ℝ) * μ 0 / δ_pos ^ 2) *
              (δ_pos ^ 2 / μ 0 * (μ x.succ / (Δ x - δ_pos) ^ 2)) := by
          congr 1
          · field_simp [hδ_pos.ne']
          · refine Finset.sum_congr rfl fun x _ ↦ ?_
            field_simp [hμ₀.ne', hδ_pos.ne', (hΔ_diff x).ne']
      _ = (m : ℝ) * μ 0 / δ_pos ^ 2 *
            (1 + δ_pos ^ 2 / μ 0 * ∑ x : Fin 3, μ x.succ / (Δ x - δ_pos) ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
  have hψ_norm_pos : 0 < ψ ⬝ᵥ ψ := by
    rw [hψ_norm]; exact mul_pos (by positivity) (by linarith only [hD_nn])
  have hψ_eig : searchHamiltonian (designLeviGraph V B) γ W *ᵥ ψ = lam • ψ :=
    Module.End.mem_eigenspace_iff.mp
      (ker_secularMatrix_equiv_eigenspace hdecomp hreg W ⟨fun _ ↦ 1, hu_ker⟩).2
  have hψhat_eig : searchHamiltonian (designLeviGraph V B) γ W *ᵥ ψ_hat = lam • ψ_hat := by
    dsimp [ψ_hat]; rw [Matrix.mulVec_smul, hψ_eig, smul_comm]
  have hψhat_unit : ψ_hat ⬝ᵥ ψ_hat = 1 := by
    dsimp [ψ_hat]
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hψ_norm_pos.le, inv_mul_cancel₀ hψ_norm_pos.ne']
  have hψhat_coord : ∀ w : W, |ψ_hat w.1| = (Real.sqrt (ψ ⬝ᵥ ψ))⁻¹ := fun w ↦ by
    have h1 : ψ w.1 = 1 :=
      congrArg (fun x ↦ x.1 w)
        ((ker_secularMatrix_equiv_eigenspace hdecomp hreg W).symm_apply_apply ⟨fun _ ↦ 1, hu_ker⟩)
    dsimp [ψ_hat]; rw [h1, mul_one,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hψ_norm_pos))]
  have hD_diff := samePart_D_sec_diff_le hμ₀ heps_pos hΔ_le (fun j ↦ hμ_nonneg j.succ) heps_sq
    hS₂_pos hM₃_le heps_le50 heps_b.2.1 hδ_mem hF
  dsimp only at hD_diff
  have hf_bound : |(Real.sqrt (1 + (D_sec - 1) / 2))⁻¹ - 1| ≤ 768 * Real.sqrt ((m : ℝ) / v) := by
    have hhalf : |(D_sec - 1) / 2| ≤ 1 / 2 := by
      rw [abs_div, abs_two]; linarith only [hD_diff.2]
    exact (abs_inv_sqrt_one_add_sub_one_le hhalf).trans
      (by rw [abs_div, abs_two]; linarith only [hD_diff.1])
  set q : ℝ := (m : ℝ) / (Real.sqrt (2 * (v : ℝ)) * δ_pos)
  have hq_pos : 0 < q := by positivity
  have hsqrt_ψ : Real.sqrt (ψ ⬝ᵥ ψ) = q * Real.sqrt 2 * Real.sqrt (1 + (D_sec - 1) / 2) := by
    have hid : (m : ℝ) * μ 0 / δ_pos ^ 2 = q ^ 2 := by
      dsimp [μ, q]; rw [samePartWeights_zero, div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hψ_norm, hid, show 1 + D_sec = 2 * (1 + (D_sec - 1) / 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq_pos.le, Real.sqrt_mul zero_le_two, mul_assoc]
  have hov_bound : |uniformInitialState (V ⊕ B) ⬝ᵥ ψ_hat + Real.sqrt 2 / 2| ≤
      768 * Real.sqrt ((m : ℝ) / v) := by
    have hov1 := hov.1
    have hcard_VB : Fintype.card (V ⊕ B) = 2 * v := by
      rw [Fintype.card_sum, hB.card_ground, Fintype.card_coe, hsym]; ring
    rw [hcard_VB, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hW_card, nsmul_eq_mul,
      mul_one, show lam + γ * φ 0 = δ_pos by dsimp [lam, φ]; rw [designEigenvalue_zero]; ring]
      at hov1
    have hov_eq : uniformInitialState (V ⊕ B) ⬝ᵥ ψ_hat =
        -(Real.sqrt 2)⁻¹ * (Real.sqrt (1 + (D_sec - 1) / 2))⁻¹ := by
      dsimp [ψ_hat]; rw [dotProduct_smul, smul_eq_mul, hov1, hsqrt_ψ]
      push_cast; dsimp [q]
      field_simp [hq_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * (v : ℝ))).ne',
        (Real.sqrt_pos.mpr zero_lt_two).ne',
        (Real.sqrt_pos.mpr (by linarith only [hD_nn] : 0 < 1 + (D_sec - 1) / 2)).ne',
        hm_r.ne', hδ_pos.ne']
    have h2id : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
      have h2 := Real.sq_sqrt zero_le_two
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; linarith only [h2]
    have hinv2 : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr one_le_two)
    rw [hov_eq, h2id, show -(Real.sqrt 2)⁻¹ * (Real.sqrt (1 + (D_sec - 1) / 2))⁻¹ +
        (Real.sqrt 2)⁻¹ = -(Real.sqrt 2)⁻¹ * ((Real.sqrt (1 + (D_sec - 1) / 2))⁻¹ - 1) by ring,
      abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    exact (mul_le_mul hinv2 hf_bound (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hcoord_bound : ∀ w : W, |(|ψ_hat w.1|) - (k : ℝ) / (Real.sqrt (2 * m) *
      Real.sqrt ((k : ℝ) ^ (2 : ℕ) + r - lam2))| ≤ 2500 / Real.sqrt v := fun w ↦ by
    rw [hψhat_coord w]
    set a_val : ℝ := Real.sqrt (2 * v / m) * δ_pos
    set b_val : ℝ := Real.sqrt (2 * v / m) * eps
    set c_val : ℝ := Real.sqrt ((k : ℝ) / (k + 1))
    set f : ℝ := (Real.sqrt (1 + (D_sec - 1) / 2))⁻¹
    have hvm_eps : Real.sqrt (2 * (v : ℝ) / m) * Real.sqrt ((m : ℝ) / v) = Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hv_pos.ne', hm_r.ne']
    have hvm_mul : Real.sqrt (2 * (v : ℝ) / m) * ((m : ℝ) / v) =
        Real.sqrt 2 * Real.sqrt ((m : ℝ) / v) := by
      calc Real.sqrt (2 * (v : ℝ) / m) * ((m : ℝ) / v)
          = Real.sqrt (2 * (v : ℝ) / m) *
              (Real.sqrt ((m : ℝ) / v) * Real.sqrt ((m : ℝ) / v)) := by
            rw [Real.mul_self_sqrt (by positivity)]
        _ = (Real.sqrt (2 * (v : ℝ) / m) * Real.sqrt ((m : ℝ) / v)) *
              Real.sqrt ((m : ℝ) / v) := by ring
        _ = Real.sqrt 2 * Real.sqrt ((m : ℝ) / v) := by rw [hvm_eps]
    have hψ_coord_eq : (Real.sqrt (ψ ⬝ᵥ ψ))⁻¹ = (Real.sqrt (2 * m))⁻¹ * (a_val * f) := by
      have ha_sqrt : Real.sqrt (2 * (v : ℝ) / m) = Real.sqrt (2 * (v : ℝ)) / Real.sqrt m :=
        Real.sqrt_div (by positivity) _
      have hm_sqrt : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt m :=
        Real.sqrt_mul zero_le_two _
      have hm_inv : (m : ℝ)⁻¹ = (Real.sqrt m)⁻¹ * (Real.sqrt m)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hm_r.le]
      rw [hsqrt_ψ]; dsimp only [q, a_val, f]; rw [ha_sqrt, hm_sqrt]
      simp only [div_eq_mul_inv, mul_inv, inv_inv, hm_inv]
      ring
    have ha_le : a_val ≤ 3 := by
      have h1 : a_val ≤ Real.sqrt (2 * (v : ℝ) / m) * (2 * Real.sqrt ((m : ℝ) / v)) := by
        dsimp [a_val]; gcongr; exact hδ_mem.2.trans heps_b.2.1
      have h2 : Real.sqrt (2 * (v : ℝ) / m) * (2 * Real.sqrt ((m : ℝ) / v)) = 2 * Real.sqrt 2 := by
        rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, hvm_eps]
      linarith only [h1, h2, sqrt_two_le]
    have hab_diff : |a_val - b_val| ≤ 144 * Real.sqrt ((m : ℝ) / v) := by
      dsimp only [a_val, b_val]; rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hδ_mem.2)]
      have hδ_err : eps - δ_pos ≤ 96 * ((m : ℝ) / v) := by
        have hsq : eps ^ 2 ≤ 4 * ((m : ℝ) / v) := by
          calc eps ^ 2 ≤ (2 * Real.sqrt ((m : ℝ) / v)) ^ 2 := by gcongr; exact heps_b.2.1
            _ = 4 * ((m : ℝ) / v) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        have hmem1 : eps - 4 * eps ^ 4 * M₃ / μ 0 ≤ δ_pos := hδ_mem.1
        linarith only [hmem1, hη_bound, hsq]
      calc Real.sqrt (2 * (v : ℝ) / m) * (eps - δ_pos)
          ≤ Real.sqrt (2 * (v : ℝ) / m) * (96 * ((m : ℝ) / v)) := by gcongr
        _ = 96 * (Real.sqrt (2 * (v : ℝ) / m) * ((m : ℝ) / v)) := by ring
        _ = 96 * (Real.sqrt 2 * Real.sqrt ((m : ℝ) / v)) := by rw [hvm_mul]
        _ ≤ 96 * ((3 / 2) * Real.sqrt ((m : ℝ) / v)) := by gcongr; exact sqrt_two_le
        _ = 144 * Real.sqrt ((m : ℝ) / v) := by ring
    have hbc_diff : |b_val - c_val| ≤ 30 * Real.sqrt ((m : ℝ) / v) := by
      have hc_eq : c_val = Real.sqrt (2 * (v : ℝ) / m) *
          Real.sqrt ((m : ℝ) * k / (2 * v * (k + 1))) := by
        dsimp only [c_val]; rw [← Real.sqrt_mul (by positivity)]
        congr 1; field_simp [hv_pos.ne', hm_r.ne']
      dsimp only [b_val]; rw [hc_eq, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hmv_le1 : Real.sqrt ((m : ℝ) / v) ≤ 1 := hmv_small.trans (by norm_num)
      calc Real.sqrt (2 * (v : ℝ) / m) * |eps - Real.sqrt ((m : ℝ) * k / (2 * v * (k + 1)))|
          ≤ Real.sqrt (2 * (v : ℝ) / m) * (20 * ((m : ℝ) / v) * Real.sqrt ((m : ℝ) / v)) := by
            gcongr; exact heps_b.2.2
        _ = 20 * (Real.sqrt (2 * (v : ℝ) / m) * ((m : ℝ) / v)) * Real.sqrt ((m : ℝ) / v) := by
            ring
        _ = 20 * (Real.sqrt 2 * Real.sqrt ((m : ℝ) / v)) * Real.sqrt ((m : ℝ) / v) := by
            rw [hvm_mul]
        _ ≤ 20 * ((3 / 2) * 1) * Real.sqrt ((m : ℝ) / v) := by
            gcongr; exact sqrt_two_le
        _ = 30 * Real.sqrt ((m : ℝ) / v) := by ring
    have haf_diff : |a_val * f - c_val| ≤ 2478 * Real.sqrt ((m : ℝ) / v) := by
      rw [show a_val * f - c_val = a_val * (f - 1) + (a_val - b_val) + (b_val - c_val) by ring]
      calc |a_val * (f - 1) + (a_val - b_val) + (b_val - c_val)|
            ≤ |a_val * (f - 1)| + |a_val - b_val| + |b_val - c_val| :=
              (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = a_val * |f - 1| + |a_val - b_val| + |b_val - c_val| := by
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a_val)]
        _ ≤ 3 * (768 * Real.sqrt ((m : ℝ) / v)) + 144 * Real.sqrt ((m : ℝ) / v) +
              30 * Real.sqrt ((m : ℝ) / v) := by gcongr
        _ = 2478 * Real.sqrt ((m : ℝ) / v) := by ring
    have hpart1 :
        |(Real.sqrt (ψ ⬝ᵥ ψ))⁻¹ - (Real.sqrt (2 * m))⁻¹ * c_val| ≤ 2478 / Real.sqrt v := by
      have hfac : (Real.sqrt (2 * (m : ℝ)))⁻¹ * Real.sqrt ((m : ℝ) / v) ≤ 1 / Real.sqrt v := by
        rw [Real.sqrt_mul zero_le_two, Real.sqrt_div (by positivity), mul_inv]
        have hinv2 : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr one_le_two)
        calc (Real.sqrt 2)⁻¹ * (Real.sqrt m)⁻¹ * (Real.sqrt m / Real.sqrt v)
            = (Real.sqrt 2)⁻¹ * (1 / Real.sqrt v) := by
              field_simp [(Real.sqrt_pos.mpr hm_r).ne']
          _ ≤ 1 * (1 / Real.sqrt v) := by gcongr
          _ = 1 / Real.sqrt v := one_mul _
      rw [hψ_coord_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      calc (Real.sqrt (2 * m))⁻¹ * |a_val * f - c_val|
          ≤ (Real.sqrt (2 * m))⁻¹ * (2478 * Real.sqrt ((m : ℝ) / v)) := by gcongr
        _ = 2478 * ((Real.sqrt (2 * (m : ℝ)))⁻¹ * Real.sqrt ((m : ℝ) / v)) := by ring
        _ ≤ 2478 * (1 / Real.sqrt v) := by gcongr
        _ = 2478 / Real.sqrt v := by ring
    have hpart2 : |(Real.sqrt (2 * m))⁻¹ * c_val -
        (k : ℝ) / (Real.sqrt (2 * m) * Real.sqrt ((k : ℝ) ^ (2 : ℕ) + r - lam2))| ≤
        3 / Real.sqrt v := by
      set α : ℝ := ((k : ℝ) ^ 2 + r - lam2) / ((k : ℝ) * ((k : ℝ) + 1))
      have hv3_r : (3 : ℝ) ≤ v := by exact_mod_cast hv3
      have hk2_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have hv1 : (2 : ℝ) ≤ (v : ℝ) - 1 := by linarith only [hv3_r]
      have hv_sub : (0 : ℝ) < (v : ℝ) - 1 := by linarith only [hv1]
      have hk_sub : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith only [hk2_r]
      have hα_eq : α - 1 = -(((k : ℝ) - 1) / (((v : ℝ) - 1) * ((k : ℝ) + 1))) := by
        dsimp only [α, r, lam2]; rw [symmetric_numer_eq ht htv hB hsym]
        field_simp [hk_pos.ne', hv_sub.ne']; ring
      have hα_abs : |α - 1| ≤ 1 / ((v : ℝ) - 1) := by
        rw [hα_eq, abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hv_sub]
        calc ((k : ℝ) - 1) * ((v : ℝ) - 1)
            ≤ ((k : ℝ) + 1) * ((v : ℝ) - 1) :=
              mul_le_mul_of_nonneg_right (by linarith only) hv_sub.le
          _ = 1 * (((v : ℝ) - 1) * ((k : ℝ) + 1)) := by ring
      have hα_half : |α - 1| ≤ 1 / 2 := hα_abs.trans (one_div_le_one_div_of_le (by norm_num) hv1)
      have hα_inv : |(Real.sqrt α)⁻¹ - 1| ≤ 3 / Real.sqrt v := by
        have hv_sqrt : Real.sqrt v ≤ v :=
          ((mul_le_mul_of_nonneg_right
              (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ v)))
              (Real.sqrt_nonneg v)).trans_eq' (one_mul _)).trans_eq
            (Real.mul_self_sqrt hv_pos.le)
        have hvv1 : 2 / ((v : ℝ) - 1) ≤ 3 / v := by
          rw [div_le_div_iff₀ hv_sub hv_pos]; linarith only [hv3_r]
        have hv3' : 3 / (v : ℝ) ≤ 3 / Real.sqrt v :=
          div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hv_pos) hv_sqrt
        have hinv := abs_inv_sqrt_one_add_sub_one_le hα_half
        rw [show 1 + (α - 1) = α by ring] at hinv
        calc |(Real.sqrt α)⁻¹ - 1| ≤ 2 * |α - 1| := hinv
          _ ≤ 2 * (1 / ((v : ℝ) - 1)) := by gcongr
          _ = 2 / ((v : ℝ) - 1) := by ring
          _ ≤ 3 / v := hvv1
          _ ≤ 3 / Real.sqrt v := hv3'
      have htarget_eq : (k : ℝ) / (Real.sqrt (2 * m) * Real.sqrt ((k : ℝ) ^ (2 : ℕ) + r - lam2)) =
          (Real.sqrt (2 * m))⁻¹ * c_val * (Real.sqrt α)⁻¹ := by
        have hden_eq : (k : ℝ) ^ (2 : ℕ) + r - lam2 = (k : ℝ) * ((k : ℝ) + 1) * α := by
          dsimp only [α]; field_simp [hk_pos.ne']
        have hα_pos : 0 < α := by linarith only [(abs_le.mp hα_half).1]
        have hden_sqrt : Real.sqrt ((k : ℝ) * ((k : ℝ) + 1) * α) =
            Real.sqrt k * Real.sqrt ((k : ℝ) + 1) * Real.sqrt α := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hk_pos.le]
        have hk_div : (k : ℝ) / Real.sqrt k = Real.sqrt k := by
          rw [div_eq_iff (Real.sqrt_pos.mpr hk_pos).ne', Real.mul_self_sqrt hk_pos.le]
        rw [hden_eq, hden_sqrt]; dsimp only [c_val]; rw [Real.sqrt_div hk_pos.le]
        calc (k : ℝ) / (Real.sqrt (2 * m) * (Real.sqrt k * Real.sqrt ((k : ℝ) + 1) * Real.sqrt α))
            = (Real.sqrt (2 * m))⁻¹ * ((k : ℝ) / Real.sqrt k / Real.sqrt ((k : ℝ) + 1)) *
                (Real.sqrt α)⁻¹ := by simp only [div_eq_mul_inv, mul_inv]; ring
          _ = (Real.sqrt (2 * m))⁻¹ * (Real.sqrt k / Real.sqrt ((k : ℝ) + 1)) *
                (Real.sqrt α)⁻¹ := by rw [hk_div]
      have hc_le1 : c_val ≤ 1 :=
        Real.sqrt_le_one.mpr (div_le_one_of_le₀ (by linarith only [hk_pos]) (by positivity))
      have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hm_le1 : (Real.sqrt (2 * (m : ℝ)))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith only [hm_ge1]))
      rw [htarget_eq, show (Real.sqrt (2 * m))⁻¹ * c_val - (Real.sqrt (2 * m))⁻¹ * c_val *
          (Real.sqrt α)⁻¹ = (Real.sqrt (2 * m))⁻¹ * c_val * (1 - (Real.sqrt α)⁻¹) by ring,
        abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
      calc (Real.sqrt (2 * m))⁻¹ * c_val * |(Real.sqrt α)⁻¹ - 1|
          ≤ 1 * 1 * (3 / Real.sqrt v) := by gcongr
        _ = 3 / Real.sqrt v := by ring
    exact (abs_sub_le _ ((Real.sqrt (2 * m))⁻¹ * c_val) _).trans ((add_le_add hpart1 hpart2).trans
      (by rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)))
  exact ⟨hψhat_eig, hψhat_unit, hψhat_coord, hcoord_bound, hov_bound⟩

end SamePartEigenvector

/-! ### 5. Specializations: Single Marked Vertex (`m = 1`), `k = v` Limit Remark, and `m = 2` -/

section Specializations

/-- For `m = 1`, `samePartGamma ... 1` coincides with `S_1` (`sn-article.tex:291`). -/
theorem samePartGamma_one_eq_secularSumOne {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) (w : V ⊕ B) :
    samePartGamma v k (designReplication t v k l) (designPairCount t v k l) 1 =
      secularSumOne (designEigenvalue t v k l) (designSpectralProj V B t v k l) w w := by
  obtain ⟨_, _, hk_pos, hv_pos, _, hden, _⟩ := design_real_facts ht htv hB hsym
  rw [samePartGamma_eq_split hv_pos.ne' hk_pos.ne' hden.ne',
    secularSumOne_diag_eq ht htv hB hsym w]

/-- For `m = 1`, `samePartSumTwo ... 1` coincides with `S_2`. -/
theorem samePartSumTwo_one_eq_secularSumTwo {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) (w : V ⊕ B) :
    samePartSumTwo v k (designReplication t v k l) (designPairCount t v k l) 1 =
      secularSumTwo (designEigenvalue t v k l) (designSpectralProj V B t v k l) w w := by
  rw [samePartSumTwo_def, secularSumTwo_diag_eq ht htv hB hsym w]

/-- Single-marked (`m = 1`) identities and `O(1 / v)` probability limit (`sn-article.tex:294, 300`).
-/
theorem singleMarked_eps_sq_div_mu0_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) (w : V ⊕ B) :
    let S₁ := secularSumOne (designEigenvalue t v k l) (designSpectralProj V B t v k l) w w
    let S₂ := secularSumTwo (designEigenvalue t v k l) (designSpectralProj V B t v k l) w w
    let eps := S₁ * Real.sqrt (designSpectralProj V B t v k l 0 w w) / Real.sqrt S₂
    eps = S₁ * Real.sqrt (1 / (2 * v * S₂)) ∧
      S₁ ^ 2 / (2 * v * S₂ * designSpectralProj V B t v k l 0 w w) =
        eps ^ 2 / (1 / (2 * v)) ∧
      |eps ^ 2 / (1 / (2 * v)) - (k : ℝ) / (k + 1)| ≤ 60 / (v : ℝ) := by
  intro S₁ S₂ eps
  have hv3 := (symmetric_two_le_blockSize ht htv hB hsym).2
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hS₂_eq : S₂ = samePartSumTwo v k (designReplication t v k l) (designPairCount t v k l)
      ((1 : ℕ) : ℝ) := by
    rw [Nat.cast_one]; exact (samePartSumTwo_one_eq_secularSumTwo ht htv hB hsym w).symm
  have hS₁_eq : S₁ = samePartGamma v k (designReplication t v k l) (designPairCount t v k l)
      ((1 : ℕ) : ℝ) := by
    rw [Nat.cast_one]; exact (samePartGamma_one_eq_secularSumOne ht htv hB hsym w).symm
  have hS₂_pos : 0 < S₂ := hS₂_eq ▸ samePartSumTwo_pos ht htv hB hsym le_rfl (by omega)
  have hE0_w : designSpectralProj V B t v k l 0 w w = (2 * (v : ℝ))⁻¹ :=
    (designSpectralProj_samePart_apply B t v k l (w' := w) rfl).1
  have heps_eq : eps = S₁ * Real.sqrt (1 / (2 * v * S₂)) := by
    dsimp [eps]; rw [hE0_w, mul_div_assoc, ← Real.sqrt_div (by positivity)]
    congr 2; field_simp [hv_pos.ne', hS₂_pos.ne']
  have hpsucc : S₁ ^ 2 / (2 * v * S₂ * designSpectralProj V B t v k l 0 w w) =
      eps ^ 2 / (1 / (2 * v)) := by
    rw [heps_eq, hE0_w, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hv_pos.ne', hS₂_pos.ne']
  have heps_core := samePart_eps_eq ht htv hB hsym le_rfl (by omega)
  have hmu0_b := abs_samePart_eps_sq_div_mu0_sub_le ht htv hB hsym le_rfl (by omega)
  dsimp only at heps_core hmu0_b
  rw [← hS₁_eq, ← hS₂_eq, Nat.cast_one, ← heps_eq] at heps_core
  rw [← hS₁_eq, heps_core, samePartWeights_zero, Nat.cast_one] at hmu0_b
  exact ⟨heps_eq, hpsucc, by simpa [one_div] using hmu0_b⟩

/-- Single-marked (`m = 1`, `W = {w}`) search runtime and success probability bounds
(`sn-article.tex:296, 300`). -/
theorem abs_searchSuccessProb_singleMarked_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) (w : V ⊕ B) :
    let γ := secularSumOne (designEigenvalue t v k l) (designSpectralProj V B t v k l) w w
    let S₂ := secularSumTwo (designEigenvalue t v k l) (designSpectralProj V B t v k l) w w
    let eps := γ * Real.sqrt (designSpectralProj V B t v k l 0 w w) / Real.sqrt S₂
    let t_lead := Real.pi * Real.sqrt ((k : ℝ) + 1) / Real.sqrt (2 * k) * Real.sqrt v
    |Real.pi / (2 * eps) - t_lead| ≤ 90 / Real.sqrt v ∧
      |searchSuccessProb (designLeviGraph V B) γ {w} (Real.pi / (2 * eps)) - (k : ℝ) / (k + 1)| ≤
        828 / Real.sqrt v ∧
      |searchSuccessProb (designLeviGraph V B) γ {w} t_lead - (k : ℝ) / (k + 1)| ≤
        1008 / Real.sqrt v := by
  intro γ S₂ eps t_lead
  have hv3 := (symmetric_two_le_blockSize ht htv hB hsym).2
  have hS₁_eq : γ = samePartGamma v k (designReplication t v k l) (designPairCount t v k l)
      ((1 : ℕ) : ℝ) := by
    rw [Nat.cast_one]; exact (samePartGamma_one_eq_secularSumOne ht htv hB hsym w).symm
  have hS₂_eq : S₂ = samePartSumTwo v k (designReplication t v k l) (designPairCount t v k l)
      ((1 : ℕ) : ℝ) := by
    rw [Nat.cast_one]; exact (samePartSumTwo_one_eq_secularSumTwo ht htv hB hsym w).symm
  have heps_core := samePart_eps_eq ht htv hB hsym le_rfl (by omega)
  dsimp only at heps_core
  have heps_match : Real.sqrt (samePartWeights v 1 0 / ∑ j : Fin 3, samePartWeights v 1 j.succ /
      (samePartGamma v k (designReplication t v k l) (designPairCount t v k l) ((1 : ℕ) : ℝ) *
        (designEigenvalue t v k l 0 - designEigenvalue t v k l j.succ)) ^ 2) = eps := by
    rw [heps_core, ← hS₁_eq, ← hS₂_eq, Nat.cast_one,
      ← (singleMarked_eps_sq_div_mu0_sub_le ht htv hB hsym w).1]
  have ht_b := abs_samePart_tOpt_sub_le ht htv hB hsym le_rfl (by omega)
  have hp_opt := abs_searchSuccessProb_samePart_tOpt_sub_le ht htv hB hsym
    (inSamePart_singleton w) (Finset.card_singleton w) le_rfl (by omega)
  have hp_lead := abs_searchSuccessProb_samePart_tLead_sub_le ht htv hB hsym
    (inSamePart_singleton w) (Finset.card_singleton w) le_rfl (by omega)
  dsimp only at ht_b hp_opt hp_lead
  rw [heps_match] at ht_b hp_opt
  rw [← hS₁_eq] at hp_opt hp_lead
  simp only [Nat.cast_one, one_div, Real.sqrt_inv] at ht_b hp_opt hp_lead
  exact ⟨by simpa [t_lead, div_eq_mul_inv] using ht_b,
    by simpa [div_eq_mul_inv] using hp_opt, by simpa [t_lead, div_eq_mul_inv] using hp_lead⟩

/-- Algebraic `k = v` complete-bipartite limit remark (`sn-article.tex:303–305`). -/
theorem completeBipartite_limit_remark {v : ℝ} (hv : 1 ≤ v) :
    v / (v + 1) = 1 - 1 / (v + 1) ∧ |v / (v + 1) - 1| ≤ 1 / v ∧
      |Real.pi * Real.sqrt (v + 1) / Real.sqrt (2 * v) * Real.sqrt v -
        Real.pi * Real.sqrt v / Real.sqrt 2| ≤ 2 / Real.sqrt v := by
  have hv_pos : 0 < v := by linarith
  have h1 : v / (v + 1) = 1 - 1 / (v + 1) := by field_simp [show v + 1 ≠ 0 by linarith]; ring
  have h2 : |v / (v + 1) - 1| ≤ 1 / v := by
    rw [h1, show 1 - 1 / (v + 1) - 1 = -(1 / (v + 1)) by ring, abs_neg, abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le hv_pos (by linarith)
  have h3 : |Real.pi * Real.sqrt (v + 1) / Real.sqrt (2 * v) * Real.sqrt v -
      Real.pi * Real.sqrt v / Real.sqrt 2| ≤ 2 / Real.sqrt v := by
    have hid1 : Real.pi * Real.sqrt (v + 1) / Real.sqrt (2 * v) * Real.sqrt v -
        Real.pi * Real.sqrt v / Real.sqrt 2 =
        (Real.pi / Real.sqrt 2) * (Real.sqrt (v + 1) - Real.sqrt v) := by
      rw [Real.sqrt_mul zero_le_two]
      field_simp [(Real.sqrt_pos.mpr hv_pos).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
    have hid2 : Real.sqrt (v + 1) - Real.sqrt v = 1 / (Real.sqrt (v + 1) + Real.sqrt v) :=
      eq_div_of_mul_eq (by positivity)
        (by linear_combination Real.sq_sqrt (by linarith : 0 ≤ v + 1) - Real.sq_sqrt hv_pos.le)
    have hden_ge : 2 * Real.sqrt v ≤ Real.sqrt (v + 1) + Real.sqrt v := by
      linarith [Real.sqrt_le_sqrt (by linarith : v ≤ v + 1)]
    rw [hid1, hid2, abs_mul, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    calc (Real.pi / Real.sqrt 2) * (1 / (Real.sqrt (v + 1) + Real.sqrt v))
        ≤ (Real.pi / Real.sqrt 2) * (1 / (2 * Real.sqrt v)) := by gcongr
      _ ≤ (4 / 1) * (1 / (2 * Real.sqrt v)) := by
          gcongr; exacts [Real.pi_le_four, Real.one_le_sqrt.mpr one_le_two]
      _ = 2 / Real.sqrt v := by ring
  exact ⟨h1, h2, h3⟩

/-- Specialization of `samePartGamma` at `m = 2` (`sn-article.tex:409`, Eq. 11). -/
theorem samePartGamma_two_eq (v k r lam2 : ℝ) :
    samePartGamma v k r lam2 2 =
      (2 * k ^ 2 * v - 3 * k ^ 2 + lam2 - r) / (2 * k * v * (k ^ 2 + lam2 - r)) := by
  rw [samePartGamma_def,
    show (4 * v - 3 * 2) * k ^ 2 + 2 * (lam2 - r) = 2 * (2 * k ^ 2 * v - 3 * k ^ 2 + lam2 - r) by
      ring,
    show 4 * k * v * (k ^ 2 - r + lam2) = 2 * (2 * k * v * (k ^ 2 + lam2 - r)) by ring,
    mul_div_mul_left _ _ two_ne_zero]

/-- Specialization of same-part quantum search to `m = 2` (`W = {w₁, w₂}`, `4 ≤ v`,
`sn-article.tex:409-423`). -/
theorem abs_searchSuccessProb_twoSamePart_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) (hv4 : 4 ≤ v)
    {w₁ w₂ : V ⊕ B} (hsame : w₁.isLeft = w₂.isLeft) (hne : w₁ ≠ w₂) :
    let γ := samePartGamma v k (designReplication t v k l) (designPairCount t v k l) 2
    let eps := Real.sqrt (samePartWeights v 2 0 / ∑ j : Fin 3, samePartWeights v 2 j.succ /
      (γ * (designEigenvalue t v k l 0 - designEigenvalue t v k l j.succ)) ^ 2)
    let t_lead := Real.pi * Real.sqrt ((k : ℝ) + 1) / (2 * Real.sqrt k) * Real.sqrt v
    |Real.pi / (2 * eps) - t_lead| ≤ 90 * Real.sqrt (2 / v) ∧
      |searchSuccessProb (designLeviGraph V B) γ {w₁, w₂} (Real.pi / (2 * eps)) -
          (k : ℝ) / (k + 1)| ≤ 828 * Real.sqrt (2 / v) ∧
      |searchSuccessProb (designLeviGraph V B) γ {w₁, w₂} t_lead - (k : ℝ) / (k + 1)| ≤
        1008 * Real.sqrt (2 / v) := by
  intro γ eps t_lead
  have hcard : ({w₁, w₂} : Finset (V ⊕ B)).card = 2 := Finset.card_pair hne
  have hpart : InSamePart ({w₁, w₂} : Finset (V ⊕ B)) := inSamePart_pair hsame
  have ht_b := abs_samePart_tOpt_sub_le ht htv hB hsym (m := 2) (by decide) (by omega)
  have hp_opt := abs_searchSuccessProb_samePart_tOpt_sub_le ht htv hB hsym hpart hcard
    (by decide) (by omega)
  have hp_lead := abs_searchSuccessProb_samePart_tLead_sub_le ht htv hB hsym hpart hcard
    (by decide) (by omega)
  dsimp only at ht_b hp_opt hp_lead
  simp only [Nat.cast_ofNat] at ht_b hp_opt hp_lead
  have htlead_eq : Real.pi * Real.sqrt ((k : ℝ) + 1) / Real.sqrt (2 * 2 * k) * Real.sqrt v =
      t_lead := by
    dsimp [t_lead]; rw [show (2 : ℝ) * 2 * k = 4 * k by ring, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [htlead_eq] at ht_b hp_lead
  exact ⟨ht_b, hp_opt, hp_lead⟩

end Specializations

/-! ### 6. Concrete Non-Vacuity Witnesses on Hadamard Symmetric `2`-Designs -/

section NonVacuityWitnesses

/-- Concrete Fano `2-(7, 3, 1)` single-marked (`m = 1`, `w = Sum.inl 0`) non-vacuity witness
instantiating `abs_searchSuccessProb_singleMarked_sub_le`. -/
theorem fano_singleMarked_search_witness :
    let w : Fin 7 ⊕ fanoSymmetricDesign := Sum.inl 0
    let γ := secularSumOne (designEigenvalue 2 7 3 1)
      (designSpectralProj (Fin 7) fanoSymmetricDesign 2 7 3 1) w w
    let S₂ := secularSumTwo (designEigenvalue 2 7 3 1)
      (designSpectralProj (Fin 7) fanoSymmetricDesign 2 7 3 1) w w
    let eps := γ * Real.sqrt (designSpectralProj (Fin 7) fanoSymmetricDesign 2 7 3 1 0 w w) /
      Real.sqrt S₂
    let t_lead := Real.pi * Real.sqrt ((3 : ℝ) + 1) / Real.sqrt (2 * 3) * Real.sqrt 7
    fanoSymmetricDesign.IsTDesign 2 7 3 1 ∧ #fanoSymmetricDesign = 7 ∧
      |Real.pi / (2 * eps) - t_lead| ≤ 90 / Real.sqrt 7 ∧
      |searchSuccessProb (designLeviGraph (Fin 7) fanoSymmetricDesign) γ {w}
          (Real.pi / (2 * eps)) - (3 : ℝ) / (3 + 1)| ≤ 828 / Real.sqrt 7 ∧
      |searchSuccessProb (designLeviGraph (Fin 7) fanoSymmetricDesign) γ {w} t_lead -
          (3 : ℝ) / (3 + 1)| ≤ 1008 / Real.sqrt 7 := by
  refine ⟨isTDesign_fanoSymmetricDesign, card_fanoSymmetricDesign, ?_⟩
  simpa only [Nat.cast_ofNat] using abs_searchSuccessProb_singleMarked_sub_le le_rfl (by decide)
    isTDesign_fanoSymmetricDesign card_fanoSymmetricDesign (Sum.inl 0)

/-- Concrete Hadamard `2-(15, 7, 3)` two-marked same-part (`m = 2`,
`W = {Sum.inl 0, Sum.inl 1}`) non-vacuity witness instantiating
`abs_searchSuccessProb_twoSamePart_sub_le`. -/
theorem hadamardFifteen_twoSamePart_search_witness :
    let w₁ : Fin 15 ⊕ hadamardFifteenDesign := Sum.inl 0
    let w₂ : Fin 15 ⊕ hadamardFifteenDesign := Sum.inl 1
    let γ := samePartGamma 15 7 (designReplication 2 15 7 3) (designPairCount 2 15 7 3) 2
    let eps := Real.sqrt (samePartWeights 15 2 0 / ∑ j : Fin 3, samePartWeights 15 2 j.succ /
      (γ * (designEigenvalue 2 15 7 3 0 - designEigenvalue 2 15 7 3 j.succ)) ^ 2)
    let t_lead := Real.pi * Real.sqrt ((7 : ℝ) + 1) / (2 * Real.sqrt 7) * Real.sqrt 15
    hadamardFifteenDesign.IsTDesign 2 15 7 3 ∧ #hadamardFifteenDesign = 15 ∧
      w₁.isLeft = w₂.isLeft ∧ w₁ ≠ w₂ ∧
      |Real.pi / (2 * eps) - t_lead| ≤ 90 * Real.sqrt (2 / 15) ∧
      |searchSuccessProb (designLeviGraph (Fin 15) hadamardFifteenDesign) γ {w₁, w₂}
          (Real.pi / (2 * eps)) - (7 : ℝ) / (7 + 1)| ≤ 828 * Real.sqrt (2 / 15) ∧
      |searchSuccessProb (designLeviGraph (Fin 15) hadamardFifteenDesign) γ {w₁, w₂} t_lead -
          (7 : ℝ) / (7 + 1)| ≤ 1008 * Real.sqrt (2 / 15) := by
  refine ⟨isTDesign_hadamardFifteenDesign, card_hadamardFifteenDesign, rfl, by simp, ?_⟩
  simpa only [Nat.cast_ofNat] using abs_searchSuccessProb_twoSamePart_sub_le le_rfl (by decide)
    isTDesign_hadamardFifteenDesign card_hadamardFifteenDesign (by decide)
    (w₁ := Sum.inl 0) (w₂ := Sum.inl 1) rfl (by simp)

/-- Concrete Sylvester Hadamard `2-(16383, 8191, 4095)` witness (`n = 12`, `m = 1`,
`W = {Sum.inl 0}`, `10000 * m ≤ v`) jointly instantiating every hypothesis and conclusion of
`exists_samePart_eigenvector_bounds`. -/
theorem sylvesterTwelve_eigenvector_witness :
    let v : ℕ := 4 * 2 ^ 12 - 1
    let k : ℕ := 2 * 2 ^ 12 - 1
    let l : ℕ := 2 ^ 12 - 1
    let B := sylvesterSymmetricDesign 12
    let W : Finset (Fin v ⊕ B) := {Sum.inl ⟨0, by decide⟩}
    let r := (designReplication 2 v k l : ℝ)
    let lam2 := (designPairCount 2 v k l : ℝ)
    let φ := designEigenvalue 2 v k l
    let E := designSpectralProj (Fin v) B 2 v k l
    let μ := samePartWeights v 1
    let γ := samePartGamma v k r lam2 1
    let eps := Real.sqrt (μ 0 / ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) ^ 2)
    v = 16383 ∧ 10000 * 1 ≤ v ∧ B.IsTDesign 2 v k l ∧ #B = v ∧ InSamePart W ∧ #W = 1 ∧
      ∃ δ_pos ∈ Set.Icc (eps / 2) eps,
        let lam := -γ * (k : ℝ) + δ_pos
        ∃ (hreg : ∀ i : Fin 4, lam + γ * φ i ≠ 0)
          (hu_ker : secularMatrix φ E γ lam W *ᵥ (fun _ : W ↦ (1 : ℝ)) = 0),
          let ψ := (ker_secularMatrix_equiv_eigenspace
            (isSpectralDecomp4_design le_rfl (by decide)
              (isTDesign_sylvesterSymmetricDesign (n := 12) (by decide))
              (card_sylvesterSymmetricDesign (n := 12) (by decide))) hreg W
            ⟨fun _ ↦ 1, hu_ker⟩).1
          let ψ_hat := (Real.sqrt (ψ ⬝ᵥ ψ))⁻¹ • ψ
          searchHamiltonian (designLeviGraph (Fin v) B) γ W *ᵥ ψ_hat = lam • ψ_hat ∧
          ψ_hat ⬝ᵥ ψ_hat = 1 ∧
          (∀ w : W, |ψ_hat w.1| = (Real.sqrt (ψ ⬝ᵥ ψ))⁻¹) ∧
          (∀ w : W, |(|ψ_hat w.1|) - (k : ℝ) / (Real.sqrt (2 * 1) *
            Real.sqrt ((k : ℝ) ^ 2 + r - lam2))| ≤ 2500 / Real.sqrt v) ∧
          |uniformInitialState (Fin v ⊕ B) ⬝ᵥ ψ_hat + Real.sqrt 2 / 2| ≤
            768 * Real.sqrt ((1 : ℝ) / v) := by
  intro v k l B W r lam2 φ E μ γ eps
  refine ⟨by exact (by decide : 4 * 2 ^ 12 - 1 = 16383),
    by exact (by decide : 10000 * 1 ≤ 4 * 2 ^ 12 - 1),
    isTDesign_sylvesterSymmetricDesign (n := 12) (by decide),
    card_sylvesterSymmetricDesign (n := 12) (by decide), inSamePart_singleton _,
    Finset.card_singleton _, ?_⟩
  obtain ⟨δ_pos, hδ_mem, hreg, hu_ker, h_eig, h_unit, h_coord, h_bound, h_ov⟩ :=
    exists_samePart_eigenvector_bounds (V := Fin v) (B := B) (W := W) le_rfl
      (by exact (by decide : 2 ≤ 4 * 2 ^ 12 - 1))
      (isTDesign_sylvesterSymmetricDesign (n := 12) (by decide))
      (card_sylvesterSymmetricDesign (n := 12) (by decide))
      (inSamePart_singleton _) (Finset.card_singleton _) le_rfl
      (by exact (by decide : 10000 * 1 ≤ 4 * 2 ^ 12 - 1))
  have hδ_mem' : δ_pos ∈ Set.Icc (eps / 2) eps := by simpa only [Nat.cast_one] using hδ_mem
  have hreg' : ∀ i : Fin 4, (-γ * ↑k + δ_pos) + γ * φ i ≠ 0 := by
    simpa only [Nat.cast_one] using hreg
  have hu_ker' : secularMatrix φ E γ (-γ * ↑k + δ_pos) W *ᵥ (fun _ : W ↦ (1 : ℝ)) = 0 := by
    simpa only [Nat.cast_one] using hu_ker
  refine ⟨δ_pos, hδ_mem', hreg', hu_ker', ?_⟩
  intro ψ ψ_hat
  have hψ_eq : (ker_secularMatrix_equiv_eigenspace
      (isSpectralDecomp4_design (V := Fin v) (B := B) le_rfl
        (by exact (by decide : 2 ≤ 4 * 2 ^ 12 - 1))
        (isTDesign_sylvesterSymmetricDesign (n := 12) (by decide))
        (card_sylvesterSymmetricDesign (n := 12) (by decide))) hreg W
      ⟨fun _ ↦ 1, hu_ker⟩).1 = ψ := by
    dsimp only [ψ]; simp only [ker_secularMatrix_equiv_eigenspace_apply, Nat.cast_one]
    dsimp only [v, k, l, B, r, lam2, γ]
  have hγ_eq : samePartGamma ((4 * 2 ^ 12 - 1 : ℕ) : ℝ) ((2 * 2 ^ 12 - 1 : ℕ) : ℝ)
      (designReplication 2 (4 * 2 ^ 12 - 1) (2 * 2 ^ 12 - 1) (2 ^ 12 - 1) : ℝ)
      (designPairCount 2 (4 * 2 ^ 12 - 1) (2 * 2 ^ 12 - 1) (2 ^ 12 - 1) : ℝ)
      ((1 : ℕ) : ℝ) = γ := by
    dsimp only [v, k, l, r, lam2, γ]; rw [Nat.cast_one]
  rw [hψ_eq] at h_eig h_unit h_coord h_bound h_ov
  rw [hγ_eq] at h_eig
  dsimp only [ψ_hat]
  exact ⟨by dsimp only [v, k, l, B, r, lam2, γ] at h_eig ⊢; exact h_eig, h_unit, h_coord,
    fun w ↦ by simpa only [Nat.cast_one] using h_bound w,
    by simpa only [Nat.cast_one] using h_ov⟩

end NonVacuityWitnesses

end Papers.arxiv_2310_14141
