module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ola Shorinwa and Mac Schwager, "Distributed Conjugate Gradient Method via Conjugate Direction
Tracking", arXiv:2309.12235 (v1), https://arxiv.org/abs/2309.12235. Original paper copyright
(c) 2023 Ola Shorinwa and Mac Schwager, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2309_12235.ErrataAgreementAndSteps

/-!
# Counterexample for Spectral Norm vs. Frobenius Norm in Lemma 1 Bound 3

Explicit quadratic instances on connected complete graphs satisfying every standing mixing,
convexity, smoothness, coercivity, and global-minimizer assumption of `arXiv:2309.12235v1` on which
the matrix spectral-norm version of the third one-step sequence bound
(`\label{lem:sequence_bounds}`, equation (33)) fails strictly (`README.md#formalization-notes` Item
1).

## Main declarations

* `spectralNorm_lemma1_bound3_counterexample_N8`: 8-agent, 9-dimensional quadratic instance on
  `⊤ : SimpleGraph (Fin 8)` where the spectral-norm third bound fails strictly at `k = 0`.
* `spectralNorm_lemma1_bound3_counterexample`: 16-agent, 9-dimensional quadratic instance on
  `⊤ : SimpleGraph (Fin 16)` where the spectral-norm third bound fails strictly at both `k = 0`
  and `k = 1`.

## Source correspondence

* `sections/convergence_analysis.tex`
  (`\label{lem:sequence_bounds}`, `arXiv:2309.12235v1`): equation (33).
* `sections/appendix.tex`: lines 36–45.

## Formalization Notes

Documents and witnesses discrepancy 1 repaired in `Algorithm.lean`: Lemma
`\label{lem:sequence_bounds}` states the stacked-gradient Lipschitz step in matrix spectral norm
rather than Frobenius norm, omitting a `√N` dimension factor.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2309_12235

/-! ### Spectral Norm vs. Frobenius Norm in Lemma 1 Bound 3 -/

section SpectralVsFrobeniusBound3

private lemma spectralNorm_col_lower_bound {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (j₀ : Fin n) (c : ℝ) (hc : 0 ≤ c) (hcol : c ^ 2 ≤ ∑ i : Fin N, (A i j₀) ^ 2) :
    c ≤ Matrix.spectralNorm A := by
  let e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ if j = j₀ then 1 else 0
  have he_norm : ‖e‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [EuclideanSpace.norm_sq_eq, one_pow, Finset.sum_eq_single j₀]
    · simp [e]
    · intro j _ hj; simp [e, hj]
    · intro hnot; exact absurd (Finset.mem_univ j₀) hnot)
  have hbd := Matrix.norm_toEuclideanLin_le_spectralNorm A e; rw [he_norm, mul_one] at hbd
  have hAe : c ≤ ‖A.toEuclideanLin e‖ := by
    refine (sq_le_sq₀ hc (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq]; refine hcol.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hcoord : ((A.toEuclideanLin e).ofLp i) = A i j₀ := by
      change (A *ᵥ e.ofLp) i = A i j₀; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j₀]
      · simp [e]
      · intro j _ hj; simp [e, hj]
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    rw [hcoord, Real.norm_eq_abs, sq_abs]
  exact hAe.trans hbd

private lemma pair_sum_sq_eq {m : ℕ} (j₁ j₂ : Fin (m + 1)) (hne : j₁ ≠ j₂)
    (g : Fin (m + 1) → ℝ) (hzero : ∀ j, j ≠ j₁ → j ≠ j₂ → g j = 0) :
    ∑ j : Fin (m + 1), g j = g j₁ + g j₂ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase j₁).erase j₂, g j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ hzero j
      (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1
  rw [hrest, add_zero]

private lemma coupled_unit_vec_norm {m : ℕ} (j₁ j₂ : Fin (m + 1)) (hne : j₁ ≠ j₂) (s : ℝ)
    (hs : s ^ 2 = 1) :
    ‖(WithLp.toLp 2 fun j : Fin (m + 1) ↦
      if j = j₁ then 1 / Real.sqrt 2 else if j = j₂ then s / Real.sqrt 2 else 0 :
      EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
  let w : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 fun j ↦
    if j = j₁ then 1 / Real.sqrt 2 else if j = j₂ then s / Real.sqrt 2 else 0
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, one_pow, pair_sum_sq_eq j₁ j₂ hne _ fun j hj1 hj2 ↦ by
    simp only [hj1, hj2, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]]
  have h1 : ‖w.ofLp j₁‖ ^ 2 = 1 / 2 := by
    simp only [w, ↓reduceIte, Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have h2 : ‖w.ofLp j₂‖ ^ 2 = 1 / 2 := by
    simp only [w, hne.symm, ↓reduceIte, Real.norm_eq_abs, sq_abs, div_pow, hs,
      Real.sq_sqrt zero_le_two]
  rw [h1, h2]; norm_num

private lemma fin_castSucc_ne_last {m : ℕ} (i : Fin m) : i.castSucc ≠ Fin.last m := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_last] at hv; omega

private lemma fin_castSucc_inj {m : ℕ} {a b : Fin m} : a.castSucc = b.castSucc ↔ a = b :=
  ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h), fun h ↦ by subst h; rfl⟩

/-- **Counterexample 1a (`N = 8, n = 9`, `k = 0`)**: On `⊤ : SimpleGraph (Fin 8)` with
compatible mixing matrix `W = (1 - 1 / 20) • avgMatrix 8 + (1 / 20) • 1` (`λ = 1 / 20 < 1`),
`(1 + 1 / 100)`-smooth convex coercive quadratic objectives
`f i x = (1 / 2) * ⟪v i, x⟫² + (ε / 2) * ‖x‖² + ⟪b i, x⟫`, global minimizer `xStar`, uniform
step sizes `α = 1 / 10` (`r_α = 1`), `β = 0`, and `X₀ = [I₈ | 0]`, every standing assumption of
`arXiv:2309.12235v1` holds and the `k = 0` spectral-norm version of Lemma 1 Bound 3 fails strictly.
-/
theorem spectralNorm_lemma1_bound3_counterexample_N8 :
    ∃ (G : SimpleGraph (Fin 8)) (W : Matrix (Fin 8) (Fin 8) ℝ)
      (f : Fin 8 → EuclideanSpace ℝ (Fin 9) → ℝ)
      (α β : ℕ → Fin 8 → ℝ) (X₀ : Matrix (Fin 8) (Fin 9) ℝ)
      (L α_max r_α : ℝ) (xStar : EuclideanSpace ℝ (Fin 9)),
      G.Connected ∧ IsCompatibleMixingMatrix G W ∧ IsMixingMatrix W ∧ 0 < L ∧
      (∀ i, ConvexOn ℝ Set.univ (f i) ∧ IsLSmooth L (f i) ∧ IsCoercive (f i)) ∧
      IsMinOn (globalObj f) Set.univ xStar ∧ (∀ k i, 0 < α k i ∧ α k i ≤ α_max) ∧
      (∀ k, 0 < diagMean (α k) ∧ α_max / diagMean (α k) ≤ r_α) ∧ (∀ k i, β k i = 0) ∧
      let lam := Matrix.spectralNorm (W - avgMatrix 8)
      let st₀ := dcGradIter f W α β X₀ 0; let st₁ := dcGradIter f W α β X₀ 1
      (lam + lam ^ 2 * L * α_max * (1 + r_α)) * Matrix.spectralNorm (consensusViolation st₀.z) +
        lam * L * (lam + 1) * Matrix.spectralNorm (consensusViolation st₀.x) +
        lam * L * (lam * r_α + 1) *
          Matrix.spectralNorm (rowMean (Matrix.diagonal (α 0) * st₀.z)) <
        Matrix.spectralNorm (consensusViolation st₁.z) := by
  let G : SimpleGraph (Fin 8) := ⊤; let lam₀ : ℝ := 1 / 20; let ε : ℝ := 1 / 100
  let L : ℝ := 1 + ε; let W : Matrix (Fin 8) (Fin 8) ℝ := (1 - lam₀) • avgMatrix 8 + lam₀ • 1
  let α : ℕ → Fin 8 → ℝ := fun _ _ ↦ 1 / 10; let β : ℕ → Fin 8 → ℝ := fun _ _ ↦ 0
  let sgn : Fin 8 → ℝ := fun i ↦ if i.val < 4 then 1 else -1
  let v : Fin 8 → EuclideanSpace ℝ (Fin 9) := fun i ↦ WithLp.toLp 2 fun j ↦
    if j = i.castSucc then 1 / Real.sqrt 2 else if j = Fin.last 8 then sgn i / Real.sqrt 2 else 0
  let X₀ : Matrix (Fin 8) (Fin 9) ℝ := Matrix.of fun i j ↦ if j = i.castSucc then 1 else 0
  let b : Fin 8 → EuclideanSpace ℝ (Fin 9) := fun i ↦
    -(⟪v i, rowVec X₀ i⟫_ℝ • v i + ε • rowVec X₀ i)
  let f : Fin 8 → EuclideanSpace ℝ (Fin 9) → ℝ := fun i x ↦
    (1 / 2) * ⟪v i, x⟫_ℝ ^ 2 + (ε / 2) * ‖x‖ ^ 2 + ⟪b i, x⟫_ℝ
  have hε : 0 < ε := by norm_num [ε]
  have hL : 0 < L := by norm_num [L, ε]
  have hsgn_sq : ∀ i : Fin 8, sgn i ^ 2 = 1 := fun i ↦ by dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_sum : ∑ i : Fin 8, sgn i = 0 := by rw [Fin.sum_univ_eight]; simp [sgn]
  have hv_norm : ∀ i : Fin 8, ‖v i‖ = 1 := fun i ↦
    coupled_unit_vec_norm i.castSucc (Fin.last 8) (fin_castSucc_ne_last i) (sgn i) (hsgn_sq i)
  have hf_stand : ∀ i, ConvexOn ℝ Set.univ (f i) ∧ IsLSmooth L (f i) ∧ IsCoercive (f i) :=
    fun i ↦ ⟨convexOn_coupled_quad (v i) (b i) hε.le,
      isLSmooth_coupled_quad (v i) (b i) (hv_norm i).le hε, isCoercive_coupled_quad (v i) (b i) hε⟩
  obtain ⟨xStar, hxStar⟩ := exists_min_of_isLSmooth_coercive
    (fun i ↦ (hf_stand i).2.1) (fun i ↦ (hf_stand i).2.2)
  have hmix_pack := isMixingMatrix_convex_avgMatrix 8 (lam := lam₀) (by norm_num) (by norm_num)
  have hspec_lam : Matrix.spectralNorm (W - avgMatrix 8) = lam₀ :=
    spectralNorm_convex_avgMatrix_eq (by decide) (by norm_num) (by norm_num)
  have hgrad_f : ∀ i x, gradient (f i) x = ⟪v i, x⟫_ℝ • v i + ε • x + b i := fun i x ↦
    (hasGradientAt_coupled_quad (v i) (b i) ε x).gradient
  have hg_X₀ : gradMatrix f X₀ = 0 := by
    ext i j; change (rowVec (gradMatrix f X₀) i) j = 0; rw [rowVec_gradMatrix, hgrad_f]; simp [b]
  have hst0_s : (dcGradIter f W α β X₀ 0).s = 0 := by
    change -gradMatrix f X₀ = 0; rw [hg_X₀, neg_zero]
  have hst0_z : (dcGradIter f W α β X₀ 0).z = 0 := hst0_s
  have hst1_x : (dcGradIter f W α β X₀ 1).x = W * X₀ := by
    change W * ((dcGradIter f W α β X₀ 0).x + Matrix.diagonal (α 0) * (dcGradIter f W α β X₀ 0).z) =
      W * X₀
    rw [hst0_z, Matrix.mul_zero, add_zero, dcGradIter_zero_x]
  have hst1_x_last : ∀ i : Fin 8, (dcGradIter f W α β X₀ 1).x i (Fin.last 8) = 0 := fun i ↦ by
    rw [hst1_x, Matrix.mul_apply]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp only [X₀, Matrix.of_apply, (fin_castSucc_ne_last r).symm, ↓reduceIte, mul_zero]
  have hst1_x_diag : ∀ i : Fin 8,
      (dcGradIter f W α β X₀ 1).x i i.castSucc = (1 - lam₀) * (1 / 8 : ℝ) + lam₀ := fun i ↦ by
    rw [hst1_x, Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [X₀, W, avgMatrix_apply, lam₀]
    · intro r _ hr; have hne : i.castSucc ≠ r.castSucc := fun h ↦ hr (fin_castSucc_inj.mp h).symm
      simp only [X₀, Matrix.of_apply, hne, ↓reduceIte, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hst1_s_last : ∀ i : Fin 8,
      (dcGradIter f W α β X₀ 1).s i (Fin.last 8) = (1 - lam₀) * (7 / 16 : ℝ) * sgn i := fun i ↦ by
    change (-gradMatrix f (dcGradIter f W α β X₀ 1).x +
      Matrix.diagonal (β 0) * (dcGradIter f W α β X₀ 0).s) i (Fin.last 8) = _
    rw [hst0_s, Matrix.mul_zero, add_zero, Matrix.neg_apply]
    change -(rowVec (gradMatrix f (dcGradIter f W α β X₀ 1).x) i) (Fin.last 8) = _
    rw [rowVec_gradMatrix, hgrad_f]
    have hdiff_inner : ⟪v i, rowVec (dcGradIter f W α β X₀ 1).x i - rowVec X₀ i⟫_ℝ =
        -(1 - lam₀) * (7 / 8 : ℝ) / Real.sqrt 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        pair_sum_sq_eq i.castSucc (Fin.last 8) (fin_castSucc_ne_last i) _ fun j hj1 hj2 ↦ by
          change (rowVec (dcGradIter f W α β X₀ 1).x i - rowVec X₀ i).ofLp j *
            star ((v i).ofLp j) = 0
          have hv0 : (v i).ofLp j = 0 := by dsimp only [v]; split_ifs <;> simp_all
          rw [hv0, star_zero, mul_zero]]
      have ht1 : (rowVec (dcGradIter f W α β X₀ 1).x i - rowVec X₀ i).ofLp i.castSucc *
          star ((v i).ofLp i.castSucc) =
          (((1 - lam₀) * (1 / 8 : ℝ) + lam₀) - 1) * (1 / Real.sqrt 2) := by
        simp only [PiLp.sub_apply, rowVec_apply, hst1_x_diag i, X₀, Matrix.of_apply, ↓reduceIte, v,
          star_trivial]
      have ht2 : (rowVec (dcGradIter f W α β X₀ 1).x i - rowVec X₀ i).ofLp (Fin.last 8) *
          star ((v i).ofLp (Fin.last 8)) = 0 := by
        simp only [PiLp.sub_apply, rowVec_apply, hst1_x_last i, X₀, Matrix.of_apply,
          (fin_castSucc_ne_last i).symm, ↓reduceIte, sub_self, zero_mul]
      calc (rowVec (dcGradIter f W α β X₀ 1).x i - rowVec X₀ i).ofLp i.castSucc *
            star ((v i).ofLp i.castSucc) +
            (rowVec (dcGradIter f W α β X₀ 1).x i - rowVec X₀ i).ofLp (Fin.last 8) *
              star ((v i).ofLp (Fin.last 8)) =
            (((1 - lam₀) * (1 / 8 : ℝ) + lam₀) - 1) * (1 / Real.sqrt 2) + 0 := by rw [ht1, ht2]
        _ = -(1 - lam₀) * (7 / 8 : ℝ) / Real.sqrt 2 := by ring
    have hx_last : (rowVec (dcGradIter f W α β X₀ 1).x i - rowVec X₀ i).ofLp (Fin.last 8) = 0 := by
      simp only [PiLp.sub_apply, rowVec_apply, hst1_x_last i, X₀, Matrix.of_apply,
        (fin_castSucc_ne_last i).symm, ↓reduceIte, sub_self]
    have hneg_b : (⟪v i, rowVec (dcGradIter f W α β X₀ 1).x i⟫_ℝ • v i +
        ε • rowVec (dcGradIter f W α β X₀ 1).x i + b i).ofLp (Fin.last 8) =
        ⟪v i, rowVec (dcGradIter f W α β X₀ 1).x i - rowVec X₀ i⟫_ℝ * (v i).ofLp (Fin.last 8) +
          ε * (rowVec (dcGradIter f W α β X₀ 1).x i - rowVec X₀ i).ofLp (Fin.last 8) := by
      dsimp only [b]
      rw [PiLp.add_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply,
        PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, inner_sub_right, PiLp.sub_apply]; ring
    rw [hneg_b, hx_last, mul_zero, add_zero, hdiff_inner,
      show (v i).ofLp (Fin.last 8) = sgn i / Real.sqrt 2 from by
        simp only [v, (fin_castSucc_ne_last i).symm, ↓reduceIte]]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    calc -(-(1 - lam₀) * (7 / 8 : ℝ) / Real.sqrt 2 * (sgn i / Real.sqrt 2)) =
          (1 - lam₀) * (7 / 8 : ℝ) * sgn i / (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = (1 - lam₀) * (7 / 16 : ℝ) * sgn i := by rw [hsq2]; ring
  have hst1_z_last : ∀ i : Fin 8,
      consensusViolation (dcGradIter f W α β X₀ 1).z i (Fin.last 8) =
        lam₀ * (1 - lam₀) * (7 / 16 : ℝ) * sgn i := fun i ↦ by
    have hz1 : (dcGradIter f W α β X₀ 1).z = W * (dcGradIter f W α β X₀ 1).s := by
      rw [dcGradIter_succ_z, hst0_z, hst0_s, zero_add, sub_zero]
    have hmean_s : rowMean (dcGradIter f W α β X₀ 1).s i (Fin.last 8) = 0 := by
      rw [rowMean_apply]; simp_rw [hst1_s_last, ← Finset.mul_sum, hsgn_sum, mul_zero]
    have hz_entry : (dcGradIter f W α β X₀ 1).z i (Fin.last 8) =
        lam₀ * (1 - lam₀) * (7 / 16 : ℝ) * sgn i := by
      rw [hz1, Matrix.mul_apply]
      have hW_entry : ∀ r : Fin 8, W i r = (1 - lam₀) * (1 / 8 : ℝ) + if i = r then lam₀ else 0 :=
        fun r ↦ by simp [W, avgMatrix_apply, Matrix.one_apply]
      simp_rw [hW_entry, hst1_s_last, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsgn_sum,
        mul_zero, zero_add]
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro r _ hr; simp [hr.symm]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    have hmean_z : rowMean (dcGradIter f W α β X₀ 1).z i (Fin.last 8) = 0 := by
      rw [hz1, hmix_pack.2.1.rowMean_mul, hmean_s]
    rw [consensusViolation_apply, hmean_z, sub_zero, hz_entry]
  have hspec_lhs : lam₀ * (1 - lam₀) * (7 / 16 : ℝ) * Real.sqrt 8 ≤
      Matrix.spectralNorm (consensusViolation (dcGradIter f W α β X₀ 1).z) := by
    refine spectralNorm_col_lower_bound (consensusViolation (dcGradIter f W α β X₀ 1).z)
      (Fin.last 8) (lam₀ * (1 - lam₀) * (7 / 16 : ℝ) * Real.sqrt 8) (by positivity) (le_of_eq ?_)
    simp_rw [hst1_z_last]
    calc (lam₀ * (1 - lam₀) * (7 / 16 : ℝ) * Real.sqrt 8) ^ 2 =
          8 * (lam₀ * (1 - lam₀) * (7 / 16 : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
      _ = ∑ i : Fin 8, (lam₀ * (1 - lam₀) * (7 / 16 : ℝ) * sgn i) ^ 2 := by
        simp_rw [mul_pow, hsgn_sq, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; norm_num
  have hcvX₀_le : Matrix.spectralNorm (consensusViolation X₀) ≤ 1 := by
    refine (Matrix.spectralNorm_le_iff zero_le_one).mpr fun u ↦ ?_
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hrow_cv : ∀ i : Fin 8, ((consensusViolation X₀).toEuclideanLin u).ofLp i =
        u.ofLp i.castSucc - (1 / 8 : ℝ) * ∑ r : Fin 8, u.ofLp r.castSucc := fun i ↦ by
      change (consensusViolation X₀ *ᵥ u.ofLp) i = _; rw [Matrix.mulVec, dotProduct]
      have hcoord : ∀ j : Fin 9, consensusViolation X₀ i j = if j = Fin.last 8 then 0
          else (if j = i.castSucc then 1 else 0) - (1 / 8 : ℝ) := fun j ↦ by
        rw [consensusViolation_apply, rowMean_apply]; refine Fin.lastCases ?_ ?_ j
        · simp only [↓reduceIte, X₀, Matrix.of_apply]
          have hzero : ∀ r : Fin 8, (if Fin.last 8 = r.castSucc then (1 : ℝ) else 0) = 0 :=
            fun r ↦ by simp only [(fin_castSucc_ne_last r).symm, ↓reduceIte]
          simp_rw [hzero]; norm_num
        · intro j'
          have hsum_X₀ : ∑ r : Fin 8, X₀ r j'.castSucc = 1 := by
            rw [Finset.sum_eq_single j']
            · simp only [X₀, Matrix.of_apply, ↓reduceIte]
            · intro r _ hr
              have hne : j'.castSucc ≠ r.castSucc := fun h ↦ hr (fin_castSucc_inj.mp h).symm
              simp only [X₀, Matrix.of_apply, hne, ↓reduceIte]
            · intro hnot; exact absurd (Finset.mem_univ j') hnot
          simp only [fin_castSucc_ne_last j', ↓reduceIte]; rw [hsum_X₀]
          simp only [X₀, Matrix.of_apply]; norm_num
      rw [Fin.sum_univ_castSucc (n := 8),
        show consensusViolation X₀ i (Fin.last 8) * u.ofLp (Fin.last 8) = 0 by
          rw [hcoord (Fin.last 8)]; simp, add_zero]
      have hsum_cast : ∑ j : Fin 8, consensusViolation X₀ i j.castSucc * u.ofLp j.castSucc =
          ∑ j : Fin 8, ((if j = i then (1 : ℝ) else 0) - (1 / 8 : ℝ)) * u.ofLp j.castSucc :=
        Finset.sum_congr rfl fun j _ ↦ by
          simp only [hcoord j.castSucc, fin_castSucc_ne_last j, ↓reduceIte, fin_castSucc_inj]
      rw [hsum_cast]
      simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, ← Finset.mul_sum]
      rw [Finset.sum_ite_eq' Finset.univ i fun x ↦ u.ofLp x.castSucc]; simp
    set ubar : ℝ := (1 / 8 : ℝ) * ∑ r : Fin 8, u.ofLp r.castSucc
    have hsum_u : ∑ i : Fin 8, (u.ofLp i.castSucc - ubar) ^ 2 =
        (∑ i : Fin 8, (u.ofLp i.castSucc) ^ 2) - 8 * ubar ^ 2 := by
      have hs : ∑ i : Fin 8, u.ofLp i.castSucc = 8 * ubar := by simp [ubar]
      calc ∑ i : Fin 8, (u.ofLp i.castSucc - ubar) ^ 2 =
            ∑ i : Fin 8, ((u.ofLp i.castSucc) ^ 2 - 2 * ubar * u.ofLp i.castSucc + ubar ^ 2) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ i : Fin 8, (u.ofLp i.castSucc) ^ 2) - 2 * ubar * (∑ i : Fin 8, u.ofLp i.castSucc) +
              8 * ubar ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
        _ = _ := by rw [hs]; ring
    have hlhs : ∑ i : Fin 8, ‖((consensusViolation X₀).toEuclideanLin u).ofLp i‖ ^ 2 =
        ∑ i : Fin 8, (u.ofLp i.castSucc - ubar) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hrow_cv i, Real.norm_eq_abs, sq_abs]
    have hrhs : ∑ j : Fin 9, ‖u.ofLp j‖ ^ 2 =
        (∑ i : Fin 8, (u.ofLp i.castSucc) ^ 2) + (u.ofLp (Fin.last 8)) ^ 2 := by
      rw [Fin.sum_univ_castSucc (n := 8)]; simp_rw [Real.norm_eq_abs, sq_abs]
    rw [hlhs, hrhs, hsum_u]; nlinarith [sq_nonneg ubar, sq_nonneg (u.ofLp (Fin.last 8))]
  refine ⟨G, W, f, α, β, X₀, L, 1 / 10, 1, xStar, connected_completeGraph, hmix_pack.1,
    hmix_pack.2.1, hL, hf_stand, hxStar, fun _ _ ↦ ⟨by norm_num [α], by norm_num [α]⟩,
    fun k ↦ ⟨by simp [diagMean_def, α], by simp [diagMean_def, α]⟩, fun _ _ ↦ rfl, ?_⟩
  dsimp only
  rw [hst0_z, consensusViolation_zero, Matrix.spectralNorm_zero, Matrix.mul_zero, rowMean_zero,
    Matrix.spectralNorm_zero, mul_zero, mul_zero, zero_add, add_zero, hspec_lam, dcGradIter_zero_x]
  have hrhs_le : lam₀ * L * (lam₀ + 1) * Matrix.spectralNorm (consensusViolation X₀) ≤
      lam₀ * L * (lam₀ + 1) := mul_le_of_le_one_right (by norm_num [lam₀, L, ε]) hcvX₀_le
  have hsqrt8_gt : (28 / 10 : ℝ) < Real.sqrt 8 :=
    (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg 8)).mp (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hgap : lam₀ * L * (lam₀ + 1) < lam₀ * (1 - lam₀) * (7 / 16 : ℝ) * Real.sqrt 8 := by
    have h1 : lam₀ * L * (lam₀ + 1) < lam₀ * (1 - lam₀) * (7 / 16 : ℝ) * (28 / 10 : ℝ) := by
      norm_num [lam₀, L, ε]
    have h2 : lam₀ * (1 - lam₀) * (7 / 16 : ℝ) * (28 / 10 : ℝ) <
        lam₀ * (1 - lam₀) * (7 / 16 : ℝ) * Real.sqrt 8 :=
      mul_lt_mul_of_pos_left hsqrt8_gt (by norm_num [lam₀])
    linarith
  exact lt_of_lt_of_le (lt_of_le_of_lt hrhs_le hgap) hspec_lhs

/-- **Counterexample 1b (`N = 16, n = 9`, both `k = 0` and `k = 1`)**: On `N = 16` agents with
connected complete graph `⊤ : SimpleGraph (Fin 16)`, mixing matrix
`W = (1 - 1 / 20) • avgMatrix 16 + (1 / 20) • 1` (`λ = 1 / 20 < 1`), strongly convex
`(1 + 1 / 100)`-smooth coercive quadratic local objectives `f i` grouped in antisymmetric pairs,
global minimizer `xStar`, uniform step sizes `α k i = 1 / 10` (`α_max = 1 / 10`, `r_α = 1`,
satisfying `λ_z < 1` and `ρ_xz * ρ_zx < 1`), and `β = 0`, all standing assumptions hold AND the
spectral-norm version of Lemma 1 Bound 3 fails strictly at BOTH `k = 0` and `k = 1`. -/
theorem spectralNorm_lemma1_bound3_counterexample :
    ∃ (G : SimpleGraph (Fin 16)) (W : Matrix (Fin 16) (Fin 16) ℝ)
      (f : Fin 16 → EuclideanSpace ℝ (Fin 9) → ℝ)
      (α β : ℕ → Fin 16 → ℝ) (X₀ : Matrix (Fin 16) (Fin 9) ℝ)
      (L α_max r_α : ℝ) (xStar : EuclideanSpace ℝ (Fin 9)),
      G.Connected ∧ IsCompatibleMixingMatrix G W ∧ IsMixingMatrix W ∧ 0 < L ∧
      (∀ i, ConvexOn ℝ Set.univ (f i) ∧ IsLSmooth L (f i) ∧ IsCoercive (f i)) ∧
      IsMinOn (globalObj f) Set.univ xStar ∧ (∀ k i, 0 < α k i ∧ α k i ≤ α_max) ∧
      (∀ k, 0 < diagMean (α k) ∧ α_max / diagMean (α k) ≤ r_α) ∧ (∀ k i, β k i = 0) ∧
      let lam := Matrix.spectralNorm (W - avgMatrix 16)
      let st₀ := dcGradIter f W α β X₀ 0; let st₁ := dcGradIter f W α β X₀ 1
      let st₂ := dcGradIter f W α β X₀ 2
      ((lam + lam ^ 2 * L * α_max * (1 + r_α)) * Matrix.spectralNorm (consensusViolation st₀.z) +
          lam * L * (lam + 1) * Matrix.spectralNorm (consensusViolation st₀.x) +
          lam * L * (lam * r_α + 1) *
            Matrix.spectralNorm (rowMean (Matrix.diagonal (α 0) * st₀.z)) <
          Matrix.spectralNorm (consensusViolation st₁.z)) ∧
      ((lam + lam ^ 2 * L * α_max * (1 + r_α)) * Matrix.spectralNorm (consensusViolation st₁.z) +
          lam * L * (lam + 1) * Matrix.spectralNorm (consensusViolation st₁.x) +
          lam * L * (lam * r_α + 1) *
            Matrix.spectralNorm (rowMean (Matrix.diagonal (α 1) * st₁.z)) <
          Matrix.spectralNorm (consensusViolation st₂.z)) := by
  let G : SimpleGraph (Fin 16) := ⊤; let lam₀ : ℝ := 1 / 20; let ε : ℝ := 1 / 100
  let L : ℝ := 1 + ε; let W : Matrix (Fin 16) (Fin 16) ℝ := (1 - lam₀) • avgMatrix 16 + lam₀ • 1
  let α : ℕ → Fin 16 → ℝ := fun _ _ ↦ 1 / 10; let β : ℕ → Fin 16 → ℝ := fun _ _ ↦ 0
  let grp : Fin 16 → Fin 8 := fun i ↦ ⟨i.val / 2, by omega⟩
  let sgn : Fin 16 → ℝ := fun i ↦ if i.val % 2 = 0 then 1 else -1
  let v : Fin 16 → EuclideanSpace ℝ (Fin 9) := fun i ↦ WithLp.toLp 2 fun j ↦
    if j = (grp i).castSucc then 1 / Real.sqrt 2 else if j = Fin.last 8 then 1 / Real.sqrt 2 else 0
  let X₀ : Matrix (Fin 16) (Fin 9) ℝ :=
    Matrix.of fun i j ↦ if j = (grp i).castSucc then sgn i else 0
  let b : Fin 16 → EuclideanSpace ℝ (Fin 9) := fun i ↦
    -(⟪v i, rowVec X₀ i⟫_ℝ • v i + ε • rowVec X₀ i)
  let f : Fin 16 → EuclideanSpace ℝ (Fin 9) → ℝ := fun i x ↦
    (1 / 2) * ⟪v i, x⟫_ℝ ^ 2 + (ε / 2) * ‖x‖ ^ 2 + ⟪b i, x⟫_ℝ
  have hε : 0 < ε := by norm_num [ε]
  have hL : 0 < L := by norm_num [L, ε]
  have hgrp_ne_last : ∀ i : Fin 16, (grp i).castSucc ≠ Fin.last 8 :=
    fun i ↦ fin_castSucc_ne_last (grp i)
  have hsgn_sq : ∀ i : Fin 16, sgn i ^ 2 = 1 := fun i ↦ by dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_even : ∀ r : Fin 8, sgn ⟨2 * r.val, by omega⟩ = 1 := fun r ↦ by simp [sgn]
  have hsgn_odd : ∀ r : Fin 8, sgn ⟨2 * r.val + 1, by omega⟩ = -1 := fun r ↦ by simp [sgn]
  have hgrp_even : ∀ r : Fin 8, grp ⟨2 * r.val, by omega⟩ = r := fun r ↦ Fin.ext (by simp [grp])
  have hgrp_odd : ∀ r : Fin 8, grp ⟨2 * r.val + 1, by omega⟩ = r := fun r ↦
    Fin.ext (by simp [grp]; omega)
  have hsum_pair_split : ∀ g : Fin 16 → ℝ, ∑ i : Fin 16, g i =
      ∑ r : Fin 8, (g ⟨2 * r.val, by omega⟩ + g ⟨2 * r.val + 1, by omega⟩) := fun g ↦ by
    let e : Fin 8 × Fin 2 ≃ Fin 16 :=
      { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
        invFun := fun i ↦ (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
        left_inv := fun ⟨r, t⟩ ↦ by ext <;> simp <;> omega
        right_inv := fun i ↦ Fin.ext (by simp; omega) }
    rw [← Equiv.sum_comp e g, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Fin.sum_univ_two]; rfl
  have hv_norm : ∀ i : Fin 16, ‖v i‖ = 1 := fun i ↦
    coupled_unit_vec_norm (grp i).castSucc (Fin.last 8) (hgrp_ne_last i) 1 (by norm_num)
  have hf_stand : ∀ i, ConvexOn ℝ Set.univ (f i) ∧ IsLSmooth L (f i) ∧ IsCoercive (f i) :=
    fun i ↦ ⟨convexOn_coupled_quad (v i) (b i) hε.le,
      isLSmooth_coupled_quad (v i) (b i) (hv_norm i).le hε, isCoercive_coupled_quad (v i) (b i) hε⟩
  obtain ⟨xStar, hxStar⟩ := exists_min_of_isLSmooth_coercive
    (fun i ↦ (hf_stand i).2.1) (fun i ↦ (hf_stand i).2.2)
  have hmix_pack := isMixingMatrix_convex_avgMatrix 16 (lam := lam₀) (by norm_num) (by norm_num)
  have hspec_lam : Matrix.spectralNorm (W - avgMatrix 16) = lam₀ :=
    spectralNorm_convex_avgMatrix_eq (by decide) (by norm_num) (by norm_num)
  have hgrad_f : ∀ i x, gradient (f i) x = ⟪v i, x⟫_ℝ • v i + ε • x + b i := fun i x ↦
    (hasGradientAt_coupled_quad (v i) (b i) ε x).gradient
  have hW_anti : ∀ (c₁ c₂ : ℝ) (M₁ M₂ : Matrix (Fin 16) (Fin 9) ℝ),
      (∀ r : Fin 8, ∀ j, M₁ ⟨2 * r.val, by omega⟩ j + M₁ ⟨2 * r.val + 1, by omega⟩ j = 0) →
      (∀ r : Fin 8, ∀ j, M₂ ⟨2 * r.val, by omega⟩ j + M₂ ⟨2 * r.val + 1, by omega⟩ j = 0) →
      rowMean (c₁ • M₁ + c₂ • M₂) = 0 ∧ W * (c₁ • M₁ + c₂ • M₂) = lam₀ • (c₁ • M₁ + c₂ • M₂) := by
    intro c₁ c₂ M₁ M₂ hM₁ hM₂; let A := c₁ • M₁ + c₂ • M₂
    have hrm0 : rowMean A = 0 := by
      ext i j; rw [rowMean_apply, Matrix.zero_apply, hsum_pair_split]
      have hzero : ∀ r : Fin 8, A ⟨2 * r.val, by omega⟩ j + A ⟨2 * r.val + 1, by omega⟩ j = 0 :=
        fun r ↦ by
        simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have h1 := hM₁ r j; have h2 := hM₂ r j
        calc c₁ * M₁ ⟨2 * r.val, by omega⟩ j + c₂ * M₂ ⟨2 * r.val, by omega⟩ j +
              (c₁ * M₁ ⟨2 * r.val + 1, by omega⟩ j + c₂ * M₂ ⟨2 * r.val + 1, by omega⟩ j) =
              c₁ * (M₁ ⟨2 * r.val, by omega⟩ j + M₁ ⟨2 * r.val + 1, by omega⟩ j) +
                c₂ * (M₂ ⟨2 * r.val, by omega⟩ j + M₂ ⟨2 * r.val + 1, by omega⟩ j) := by ring
          _ = 0 := by rw [h1, h2]; ring
      rw [Finset.sum_eq_zero fun r _ ↦ hzero r, mul_zero]
    have hWA : W * A = lam₀ • A := by
      have havgA : avgMatrix 16 * A = 0 := by rwa [← rowMean_def]
      calc W * A = ((1 - lam₀) • avgMatrix 16 + lam₀ • (1 : Matrix (Fin 16) (Fin 16) ℝ)) * A := rfl
        _ = (1 - lam₀) • (avgMatrix 16 * A) + lam₀ • ((1 : Matrix (Fin 16) (Fin 16) ℝ) * A) := by
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
        _ = lam₀ • A := by rw [havgA, smul_zero, zero_add, Matrix.one_mul]
    exact ⟨hrm0, hWA⟩
  let E_diag : Matrix (Fin 16) (Fin 9) ℝ := X₀
  let E_last : Matrix (Fin 16) (Fin 9) ℝ := Matrix.of fun i j ↦ if j = Fin.last 8 then sgn i else 0
  have hE_diag_anti : ∀ r : Fin 8, ∀ j,
      E_diag ⟨2 * r.val, by omega⟩ j + E_diag ⟨2 * r.val + 1, by omega⟩ j = 0 := fun r j ↦ by
    simp only [E_diag, X₀, Matrix.of_apply, hgrp_even r, hgrp_odd r, hsgn_even r, hsgn_odd r]
    split_ifs <;> ring
  have hE_last_anti : ∀ r : Fin 8, ∀ j,
      E_last ⟨2 * r.val, by omega⟩ j + E_last ⟨2 * r.val + 1, by omega⟩ j = 0 := fun r j ↦ by
    simp only [E_last, Matrix.of_apply, hsgn_even r, hsgn_odd r]; split_ifs <;> ring
  have hW_E_diag : rowMean E_diag = 0 ∧ W * E_diag = lam₀ • E_diag := by
    simpa using hW_anti 1 0 E_diag E_last hE_diag_anti hE_last_anti
  have hW_E_last : rowMean E_last = 0 ∧ W * E_last = lam₀ • E_last := by
    simpa using hW_anti 0 1 E_diag E_last hE_diag_anti hE_last_anti
  have hgrad_comb : ∀ a₁ a₂ : ℝ, gradMatrix f (a₁ • E_diag + a₂ • E_last) =
      ((a₁ - 1) * (1 / 2 + ε) + a₂ * (1 / 2)) • E_diag +
        ((a₁ - 1) * (1 / 2) + a₂ * (1 / 2 + ε)) • E_last := fun a₁ a₂ ↦ by
    ext i j; change (rowVec (gradMatrix f (a₁ • E_diag + a₂ • E_last)) i) j = _
    rw [rowVec_gradMatrix, hgrad_f]
    have hrow_diff_grp :
        (rowVec (a₁ • E_diag + a₂ • E_last) i - rowVec X₀ i).ofLp (grp i).castSucc =
          (a₁ - 1) * sgn i := by
      simp only [PiLp.sub_apply, rowVec_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        E_diag, E_last, X₀, Matrix.of_apply, ↓reduceIte, hgrp_ne_last i, mul_zero, add_zero]; ring
    have hrow_diff_last :
        (rowVec (a₁ • E_diag + a₂ • E_last) i - rowVec X₀ i).ofLp (Fin.last 8) = a₂ * sgn i := by
      simp only [PiLp.sub_apply, rowVec_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        E_diag, E_last, X₀, Matrix.of_apply, (hgrp_ne_last i).symm, ↓reduceIte, mul_zero,
        zero_add, sub_zero]
    have hv_inner : ⟪v i, rowVec (a₁ • E_diag + a₂ • E_last) i - rowVec X₀ i⟫_ℝ =
        ((a₁ - 1) + a₂) * sgn i / Real.sqrt 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        pair_sum_sq_eq (grp i).castSucc (Fin.last 8) (hgrp_ne_last i) _ fun l hl1 hl2 ↦ by
          have hv0 : (v i).ofLp l = 0 := by dsimp only [v]; split_ifs <;> simp_all
          change (rowVec (a₁ • E_diag + a₂ • E_last) i - rowVec X₀ i).ofLp l *
            star ((v i).ofLp l) = 0; rw [hv0, star_zero, mul_zero]]
      rw [hrow_diff_grp, hrow_diff_last]
      have hv1 : star ((v i).ofLp (grp i).castSucc) = 1 / Real.sqrt 2 := by
        simp only [v, ↓reduceIte, star_trivial]
      have hv2 : star ((v i).ofLp (Fin.last 8)) = 1 / Real.sqrt 2 := by
        simp only [v, (hgrp_ne_last i).symm, ↓reduceIte, star_trivial]
      calc (a₁ - 1) * sgn i * star ((v i).ofLp (grp i).castSucc) +
            a₂ * sgn i * star ((v i).ofLp (Fin.last 8)) =
            (a₁ - 1) * sgn i * (1 / Real.sqrt 2) + a₂ * sgn i * (1 / Real.sqrt 2) := by
            rw [hv1, hv2]
        _ = ((a₁ - 1) + a₂) * sgn i / Real.sqrt 2 := by ring
    have hlhs_eq : (⟪v i, rowVec (a₁ • E_diag + a₂ • E_last) i⟫_ℝ • v i +
          ε • rowVec (a₁ • E_diag + a₂ • E_last) i + b i).ofLp j =
        ⟪v i, rowVec (a₁ • E_diag + a₂ • E_last) i - rowVec X₀ i⟫_ℝ * (v i).ofLp j +
          ε * (rowVec (a₁ • E_diag + a₂ • E_last) i - rowVec X₀ i).ofLp j := by
      dsimp only [b]
      rw [PiLp.add_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply,
        PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, inner_sub_right, PiLp.sub_apply]; ring
    rw [hlhs_eq, hv_inner]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    by_cases hj1 : j = (grp i).castSucc
    · subst hj1; rw [hrow_diff_grp]
      simp only [v, ↓reduceIte, hgrp_ne_last i, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        E_diag, E_last, X₀, Matrix.of_apply, mul_zero, add_zero]
      calc ((a₁ - 1) + a₂) * sgn i / Real.sqrt 2 * (1 / Real.sqrt 2) + ε * ((a₁ - 1) * sgn i) =
            ((a₁ - 1) + a₂) * sgn i / (Real.sqrt 2 * Real.sqrt 2) + ε * (a₁ - 1) * sgn i := by ring
        _ = ((a₁ - 1) * (1 / 2 + ε) + a₂ * (1 / 2)) * sgn i := by rw [hsq2]; ring
    · by_cases hj2 : j = Fin.last 8
      · subst hj2; rw [hrow_diff_last]
        simp only [v, (hgrp_ne_last i).symm, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, E_diag, E_last, X₀, Matrix.of_apply, mul_zero, zero_add]
        calc ((a₁ - 1) + a₂) * sgn i / Real.sqrt 2 * (1 / Real.sqrt 2) + ε * (a₂ * sgn i) =
              ((a₁ - 1) + a₂) * sgn i / (Real.sqrt 2 * Real.sqrt 2) + ε * (a₂ * sgn i) := by ring
          _ = ((a₁ - 1) * (1 / 2) + a₂ * (1 / 2 + ε)) * sgn i := by rw [hsq2]; ring
      · simp only [PiLp.sub_apply, rowVec_apply, v, hj1, hj2, ↓reduceIte, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, E_diag, E_last, X₀, Matrix.of_apply, mul_zero, add_zero,
          sub_self]
  have hst0_s : (dcGradIter f W α β X₀ 0).s = 0 := by
    change -gradMatrix f X₀ = 0
    have hg0 := hgrad_comb 1 0; simp only [one_smul, zero_smul, add_zero, sub_self, zero_mul] at hg0
    rw [show X₀ = E_diag from rfl, hg0, neg_zero]
  have hst0_z : (dcGradIter f W α β X₀ 0).z = 0 := hst0_s
  have hst1_x : (dcGradIter f W α β X₀ 1).x = lam₀ • E_diag := by
    change W * ((dcGradIter f W α β X₀ 0).x + Matrix.diagonal (α 0) * (dcGradIter f W α β X₀ 0).z) =
      lam₀ • E_diag
    rw [hst0_z, Matrix.mul_zero, add_zero, dcGradIter_zero_x]; exact hW_E_diag.2
  let c1 : ℝ := (1 - lam₀) * (1 / 2 + ε); let c2 : ℝ := (1 - lam₀) * (1 / 2)
  have hst1_s : (dcGradIter f W α β X₀ 1).s = c1 • E_diag + c2 • E_last := by
    change -gradMatrix f (dcGradIter f W α β X₀ 1).x +
      Matrix.diagonal (β 0) * (dcGradIter f W α β X₀ 0).s = _
    rw [hst0_s, Matrix.mul_zero, add_zero, hst1_x,
      show lam₀ • E_diag = lam₀ • E_diag + (0 : ℝ) • E_last by simp, hgrad_comb lam₀ 0, neg_add,
      ← neg_smul, ← neg_smul]; congr 2 <;> dsimp only [c1, c2] <;> ring
  have hst1_z : (dcGradIter f W α β X₀ 1).z = (lam₀ * c1) • E_diag + (lam₀ * c2) • E_last := by
    rw [dcGradIter_succ_z, hst0_z, hst0_s, zero_add, sub_zero, hst1_s, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_smul, hW_E_diag.2, hW_E_last.2, smul_smul, smul_smul,
      mul_comm c1 lam₀, mul_comm c2 lam₀]
  let a2_1 : ℝ := lam₀ * (lam₀ + (1 / 10 : ℝ) * (lam₀ * c1))
  let a2_2 : ℝ := lam₀ * ((1 / 10 : ℝ) * (lam₀ * c2))
  have hst2_x : (dcGradIter f W α β X₀ 2).x = a2_1 • E_diag + a2_2 • E_last := by
    change W * ((dcGradIter f W α β X₀ 1).x + Matrix.diagonal (α 1) * (dcGradIter f W α β X₀ 1).z) =
      a2_1 • E_diag + a2_2 • E_last
    have hdiag : Matrix.diagonal (α 1) * (dcGradIter f W α β X₀ 1).z =
        (1 / 10 : ℝ) • (dcGradIter f W α β X₀ 1).z := by ext i j; simp [Matrix.diagonal_mul, α]
    rw [hst1_x, hdiag, hst1_z, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hW_E_diag.2, hW_E_last.2, smul_smul,
      smul_smul, mul_comm _ lam₀, mul_comm ((1 / 10 : ℝ) * (lam₀ * c2)) lam₀]
  let d1 : ℝ := -((a2_1 - 1) * (1 / 2 + ε) + a2_2 * (1 / 2))
  let d2 : ℝ := -((a2_1 - 1) * (1 / 2) + a2_2 * (1 / 2 + ε))
  have hst2_s : (dcGradIter f W α β X₀ 2).s = d1 • E_diag + d2 • E_last := by
    change (dcGradIter f W α β X₀ (1 + 1)).s = _; rw [dcGradIter_succ_s]
    have hβ1 : Matrix.diagonal (β 1) * (dcGradIter f W α β X₀ 1).s = 0 := by ext i j; simp [β]
    rw [hβ1, add_zero, hst2_x, hgrad_comb a2_1 a2_2, neg_add, ← neg_smul, ← neg_smul]
  let z2_1 : ℝ := lam₀ * (lam₀ * c1 + d1 - c1); let z2_2 : ℝ := lam₀ * (lam₀ * c2 + d2 - c2)
  have hst2_z : (dcGradIter f W α β X₀ 2).z = z2_1 • E_diag + z2_2 • E_last := by
    change (dcGradIter f W α β X₀ (1 + 1)).z = _; rw [dcGradIter_succ_z, hst1_z, hst1_s, hst2_s]
    have hcomb : ((lam₀ * c1) • E_diag + (lam₀ * c2) • E_last) + (d1 • E_diag + d2 • E_last) -
        (c1 • E_diag + c2 • E_last) =
        (lam₀ * c1 + d1 - c1) • E_diag + (lam₀ * c2 + d2 - c2) • E_last := by
      simp only [add_smul, sub_smul]; abel
    rw [hcomb, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hW_E_diag.2, hW_E_last.2,
      smul_smul, smul_smul, mul_comm _ lam₀, mul_comm (lam₀ * c2 + d2 - c2) lam₀]
  have hcv_E_diag : consensusViolation E_diag = E_diag := by
    rw [consensusViolation_def, hW_E_diag.1, sub_zero]
  have hcv_E_last : consensusViolation E_last = E_last := by
    rw [consensusViolation_def, hW_E_last.1, sub_zero]
  have hcv_st1_x : consensusViolation (dcGradIter f W α β X₀ 1).x = lam₀ • E_diag := by
    rw [hst1_x, consensusViolation_smul, hcv_E_diag]
  have hcv_st1_z : consensusViolation (dcGradIter f W α β X₀ 1).z =
      (lam₀ * c1) • E_diag + (lam₀ * c2) • E_last := by
    rw [hst1_z, consensusViolation_add, consensusViolation_smul, consensusViolation_smul,
      hcv_E_diag, hcv_E_last]
  have hcv_st2_z : consensusViolation (dcGradIter f W α β X₀ 2).z =
      z2_1 • E_diag + z2_2 • E_last := by
    rw [hst2_z, consensusViolation_add, consensusViolation_smul, consensusViolation_smul,
      hcv_E_diag, hcv_E_last]
  have hrm_st1_z : rowMean (Matrix.diagonal (α 1) * (dcGradIter f W α β X₀ 1).z) = 0 := by
    have hdiag : Matrix.diagonal (α 1) * (dcGradIter f W α β X₀ 1).z =
        (1 / 10 : ℝ) • (dcGradIter f W α β X₀ 1).z := by ext i j; simp [Matrix.diagonal_mul, α]
    rw [hdiag, hst1_z, rowMean_smul, rowMean_add, rowMean_smul, rowMean_smul, hW_E_diag.1,
      hW_E_last.1, smul_zero, smul_zero, add_zero, smul_zero]
  have hspec_E_diag : Matrix.spectralNorm E_diag ≤ 29 / 20 := by
    refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun u ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hrow : ∀ i : Fin 16, (E_diag.toEuclideanLin u).ofLp i =
        sgn i * u.ofLp (grp i).castSucc := fun i ↦ by
      change (E_diag *ᵥ u.ofLp) i = _
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (grp i).castSucc]
      · simp [E_diag, X₀]
      · intro j _ hj; simp [E_diag, X₀, hj]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hsum_lhs : ∑ i : Fin 16, ‖(E_diag.toEuclideanLin u).ofLp i‖ ^ 2 =
        2 * ∑ r : Fin 8, (u.ofLp r.castSucc) ^ 2 := by
      simp_rw [hrow, Real.norm_eq_abs, sq_abs, mul_pow, hsgn_sq, one_mul]
      rw [hsum_pair_split]; simp_rw [hgrp_even, hgrp_odd, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have hsum_rhs : (∑ r : Fin 8, (u.ofLp r.castSucc) ^ 2) ≤ ∑ j : Fin 9, ‖u.ofLp j‖ ^ 2 := by
      rw [Fin.sum_univ_castSucc (n := 8)]; simp_rw [Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg (u.ofLp (Fin.last 8))]
    rw [hsum_lhs]
    calc 2 * ∑ r : Fin 8, (u.ofLp r.castSucc) ^ 2 ≤
          ((29 / 20 : ℝ) ^ 2) * ∑ r : Fin 8, (u.ofLp r.castSucc) ^ 2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ ≤ ((29 / 20 : ℝ) ^ 2) * ∑ j : Fin 9, ‖u.ofLp j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_rhs (by norm_num)
  have hspec_st1_z : Matrix.spectralNorm (consensusViolation (dcGradIter f W α β X₀ 1).z) ≤
      lam₀ * (1 - lam₀) * (7 / 3 : ℝ) := by
    rw [hcv_st1_z]; refine (Matrix.spectralNorm_le_iff (by norm_num [lam₀])).mpr fun u ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hrow : ∀ i : Fin 16,
        (((lam₀ * c1) • E_diag + (lam₀ * c2) • E_last).toEuclideanLin u).ofLp i =
          lam₀ * (1 - lam₀) * sgn i *
            ((1 / 2 + ε) * u.ofLp (grp i).castSucc + (1 / 2) * u.ofLp (Fin.last 8)) := fun i ↦ by
      change (((lam₀ * c1) • E_diag + (lam₀ * c2) • E_last) *ᵥ u.ofLp) i = _
      rw [Matrix.mulVec, dotProduct,
        pair_sum_sq_eq (grp i).castSucc (Fin.last 8) (hgrp_ne_last i) _ fun j hj1 hj2 ↦ by
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, E_diag, E_last, X₀,
            Matrix.of_apply, hj1, hj2, ↓reduceIte, mul_zero, add_zero, zero_mul]]
      have ht1 : ((lam₀ * c1) • E_diag + (lam₀ * c2) • E_last) i (grp i).castSucc *
          u.ofLp (grp i).castSucc =
          lam₀ * (1 - lam₀) * sgn i * ((1 / 2 + ε) * u.ofLp (grp i).castSucc) := by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, E_diag, E_last, X₀,
          Matrix.of_apply, ↓reduceIte, hgrp_ne_last i, mul_zero, add_zero, c1]; ring
      have ht2 : ((lam₀ * c1) • E_diag + (lam₀ * c2) • E_last) i (Fin.last 8) *
          u.ofLp (Fin.last 8) = lam₀ * (1 - lam₀) * sgn i * ((1 / 2) * u.ofLp (Fin.last 8)) := by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, E_diag, E_last, X₀,
          Matrix.of_apply, (hgrp_ne_last i).symm, ↓reduceIte, mul_zero, zero_add, c2]; ring
      rw [ht1, ht2]; ring
    have hsum_lhs : ∑ i : Fin 16,
          ‖(((lam₀ * c1) • E_diag + (lam₀ * c2) • E_last).toEuclideanLin u).ofLp i‖ ^ 2 =
          (lam₀ * (1 - lam₀)) ^ 2 * 2 *
            ∑ r : Fin 8, ((1 / 2 + ε) * u.ofLp r.castSucc + (1 / 2) * u.ofLp (Fin.last 8)) ^ 2 := by
      simp_rw [hrow, Real.norm_eq_abs, sq_abs]; rw [hsum_pair_split]
      have hterm : ∀ r : Fin 8,
          (lam₀ * (1 - lam₀) * sgn ⟨2 * r.val, by omega⟩ *
              ((1 / 2 + ε) * u.ofLp (grp ⟨2 * r.val, by omega⟩).castSucc +
                (1 / 2) * u.ofLp (Fin.last 8))) ^ 2 +
            (lam₀ * (1 - lam₀) * sgn ⟨2 * r.val + 1, by omega⟩ *
              ((1 / 2 + ε) * u.ofLp (grp ⟨2 * r.val + 1, by omega⟩).castSucc +
                (1 / 2) * u.ofLp (Fin.last 8))) ^ 2 =
            (lam₀ * (1 - lam₀)) ^ 2 * 2 *
              ((1 / 2 + ε) * u.ofLp r.castSucc + (1 / 2) * u.ofLp (Fin.last 8)) ^ 2 := fun r ↦ by
        rw [hsgn_even r, hsgn_odd r, hgrp_even r, hgrp_odd r]; ring
      simp_rw [hterm, ← Finset.mul_sum]
    have hyoung : ∑ r : Fin 8, ((1 / 2 + ε) * u.ofLp r.castSucc + (1 / 2) * u.ofLp (Fin.last 8)) ^
        2 ≤ 4 * (1 / 2 + ε) ^ 2 * ∑ r : Fin 8, (u.ofLp r.castSucc) ^ 2 +
          (8 / 3 : ℝ) * (u.ofLp (Fin.last 8)) ^ 2 := by
      have hpt : ∀ r : Fin 8,
          ((1 / 2 + ε) * u.ofLp r.castSucc + (1 / 2) * u.ofLp (Fin.last 8)) ^ 2 ≤
            4 * ((1 / 2 + ε) * u.ofLp r.castSucc) ^ 2 +
              (4 / 3 : ℝ) * ((1 / 2) * u.ofLp (Fin.last 8)) ^ 2 := fun r ↦ by
        nlinarith [sq_nonneg
          (3 * ((1 / 2 + ε) * u.ofLp r.castSucc) - ((1 / 2) * u.ofLp (Fin.last 8)))]
      have hsum_pt := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hpt r
      rw [Finset.sum_add_distrib] at hsum_pt
      simp_rw [mul_pow, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum_pt; linarith
    have hrhs_eq : ∑ j : Fin 9, ‖u.ofLp j‖ ^ 2 =
        (∑ r : Fin 8, (u.ofLp r.castSucc) ^ 2) + (u.ofLp (Fin.last 8)) ^ 2 := by
      rw [Fin.sum_univ_castSucc (n := 8)]; simp_rw [Real.norm_eq_abs, sq_abs]
    rw [hsum_lhs, hrhs_eq]
    have hcoeff1 : 2 * (4 * (1 / 2 + ε) ^ 2) ≤ (7 / 3 : ℝ) ^ 2 := by norm_num [ε]
    have hcoeff2 : 2 * (8 / 3 : ℝ) ≤ (7 / 3 : ℝ) ^ 2 := by norm_num
    have hcomb_sum :
        2 * (4 * (1 / 2 + ε) ^ 2 * ∑ r : Fin 8, (u.ofLp r.castSucc) ^ 2 +
            (8 / 3 : ℝ) * (u.ofLp (Fin.last 8)) ^ 2) ≤ (7 / 3 : ℝ) ^ 2 *
            ((∑ r : Fin 8, (u.ofLp r.castSucc) ^ 2) + (u.ofLp (Fin.last 8)) ^ 2) := by
      have hs1 : 0 ≤ ∑ r : Fin 8, (u.ofLp r.castSucc) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hs2 : 0 ≤ (u.ofLp (Fin.last 8)) ^ 2 := sq_nonneg _; nlinarith
    calc (lam₀ * (1 - lam₀)) ^ 2 * 2 *
          ∑ r : Fin 8, ((1 / 2 + ε) * u.ofLp r.castSucc + (1 / 2) * u.ofLp (Fin.last 8)) ^ 2 ≤
          (lam₀ * (1 - lam₀)) ^ 2 * (2 * (4 * (1 / 2 + ε) ^ 2 *
            ∑ r : Fin 8, (u.ofLp r.castSucc) ^ 2 + (8 / 3 : ℝ) * (u.ofLp (Fin.last 8)) ^ 2)) := by
          nlinarith [hyoung, sq_nonneg (lam₀ * (1 - lam₀))]
      _ ≤ (lam₀ * (1 - lam₀)) ^ 2 * ((7 / 3 : ℝ) ^ 2 *
            ((∑ r : Fin 8, (u.ofLp r.castSucc) ^ 2) + (u.ofLp (Fin.last 8)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcomb_sum (sq_nonneg _)
      _ = (lam₀ * (1 - lam₀) * (7 / 3 : ℝ)) ^ 2 *
            ((∑ r : Fin 8, (u.ofLp r.castSucc) ^ 2) + (u.ofLp (Fin.last 8)) ^ 2) := by ring
  have hcol_st1_z : (4 : ℝ) * (lam₀ * c2) ≤
      Matrix.spectralNorm (consensusViolation (dcGradIter f W α β X₀ 1).z) := by
    refine spectralNorm_col_lower_bound _ (Fin.last 8) (4 * (lam₀ * c2)) (by norm_num [lam₀, c2]) ?_
    have hcol_entry : ∀ i : Fin 16,
        consensusViolation (dcGradIter f W α β X₀ 1).z i (Fin.last 8) = (lam₀ * c2) * sgn i :=
      fun i ↦ by
      rw [hcv_st1_z]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, E_diag, E_last, X₀,
        Matrix.of_apply, (hgrp_ne_last i).symm, ↓reduceIte, mul_zero, zero_add]
    simp_rw [hcol_entry, mul_pow, hsgn_sq, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring_nf; exact le_rfl
  have hcol_st2_z :
      (4 : ℝ) * z2_2 ≤ Matrix.spectralNorm (consensusViolation (dcGradIter f W α β X₀ 2).z) := by
    refine spectralNorm_col_lower_bound _ (Fin.last 8) (4 * z2_2)
      (by norm_num [z2_2, z2_1, d2, d1, a2_2, a2_1, c2, c1, lam₀, ε]) ?_
    have hcol_entry : ∀ i : Fin 16,
        consensusViolation (dcGradIter f W α β X₀ 2).z i (Fin.last 8) = z2_2 * sgn i := fun i ↦ by
      rw [hcv_st2_z]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, E_diag, E_last, X₀,
        Matrix.of_apply, (hgrp_ne_last i).symm, ↓reduceIte, mul_zero, zero_add]
    simp_rw [hcol_entry, mul_pow, hsgn_sq, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring_nf; exact le_rfl
  refine ⟨G, W, f, α, β, X₀, L, 1 / 10, 1, xStar, connected_completeGraph, hmix_pack.1,
    hmix_pack.2.1, hL, hf_stand, hxStar, fun _ _ ↦ ⟨by norm_num [α], by norm_num [α]⟩,
    fun k ↦ ⟨by simp [diagMean_def, α], by simp [diagMean_def, α]⟩, fun _ _ ↦ rfl, ?_, ?_⟩
  · rw [hst0_z, consensusViolation_zero, Matrix.spectralNorm_zero, Matrix.mul_zero, rowMean_zero,
      Matrix.spectralNorm_zero, mul_zero, mul_zero, zero_add, add_zero, hspec_lam,
      dcGradIter_zero_x, hcv_E_diag]
    have h1 : lam₀ * L * (lam₀ + 1) * Matrix.spectralNorm E_diag ≤
        lam₀ * L * (lam₀ + 1) * (29 / 20 : ℝ) :=
      mul_le_mul_of_nonneg_left hspec_E_diag (by norm_num [lam₀, L, ε])
    have h2 : lam₀ * L * (lam₀ + 1) * (29 / 20 : ℝ) < 4 * (lam₀ * c2) := by
      norm_num [lam₀, L, ε, c2]
    exact lt_of_lt_of_le (lt_of_le_of_lt h1 h2) hcol_st1_z
  · rw [hspec_lam, hcv_st1_x, Matrix.spectralNorm_smul, abs_of_nonneg (by norm_num [lam₀]),
      hrm_st1_z, Matrix.spectralNorm_zero, mul_zero, add_zero]
    have hcoeff_z : 0 ≤ lam₀ + lam₀ ^ 2 * L * (1 / 10 : ℝ) * (1 + 1) := by norm_num [lam₀, L, ε]
    have hcoeff_x : 0 ≤ lam₀ * L * (lam₀ + 1) := by norm_num [lam₀, L, ε]
    have h1 : (lam₀ + lam₀ ^ 2 * L * (1 / 10 : ℝ) * (1 + 1)) *
            Matrix.spectralNorm (consensusViolation (dcGradIter f W α β X₀ 1).z) +
          lam₀ * L * (lam₀ + 1) * (lam₀ * Matrix.spectralNorm E_diag) ≤
        (lam₀ + lam₀ ^ 2 * L * (1 / 10 : ℝ) * (1 + 1)) * (lam₀ * (1 - lam₀) * (7 / 3 : ℝ)) +
          lam₀ * L * (lam₀ + 1) * (lam₀ * (29 / 20 : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hspec_st1_z hcoeff_z)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hspec_E_diag (by norm_num [lam₀]))
          hcoeff_x)
    have h2 : (lam₀ + lam₀ ^ 2 * L * (1 / 10 : ℝ) * (1 + 1)) * (lam₀ * (1 - lam₀) * (7 / 3 : ℝ)) +
          lam₀ * L * (lam₀ + 1) * (lam₀ * (29 / 20 : ℝ)) < 4 * z2_2 := by
      norm_num [lam₀, L, ε, z2_2, d2, a2_2, a2_1, c2, c1]
    exact lt_of_lt_of_le (lt_of_le_of_lt h1 h2) hcol_st2_z

end SpectralVsFrobeniusBound3

end Papers.arxiv_2309_12235
