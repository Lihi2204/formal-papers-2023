module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, Changxin Liu, Sindri Magnusson,
   Mikael Johansson, "Asynchronous Distributed Optimization with Delay-free Parameters",
   arXiv:2312.06508 (v2), https://arxiv.org/abs/2312.06508. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06508.Defs

import Papers.arxiv_2312_06508.OptimalityGap

/-!
# Convergence of Asynchronous Prox-DGD with Delay-Free Parameters

Formalizes Section III and Appendices D, E, and G of `arXiv:2312.06508v2`
(`arxiv.tex`): Lemmas 4–6 (`lemma:total`, `lemma:equav`,
`lemma:partial`), Proposition 1 (`proposition:copyBertsekas`), continuity, nonexpansiveness, and
pseudo-contractivity of `proxDgdOp`, Theorems 1, 2, and 4 (`thm:total`, `thm:partial`,
`thm:adapt`), the repaired epoch-interval shrinkage bound for `\eqref{eq:shrink_error_adapt}`
(`arxiv.tex:879, 930–936`), and realized epoch bounds `(eq:mkmupperbound)` and `(eq:mkbest)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Formalization notes: In `\eqref{eq:shrink_error_adapt}` and Theorem 4 (`\label{thm:adapt}`,
`arxiv.tex:879, 930–936`, `arXiv:2312.06508v2`), the source states
$\|\mathbf{x}^k - \mathbf{x}^\star\|_\infty^b \le \rho
\|\mathbf{x}^{k^m} - \mathbf{x}^\star\|_\infty^b$ for all $k \ge k^{m+1}$. That bound holds at
$m = 0$ (`norm_asyncProxDgdIter_sub_le_zero_of_delayEpoch_one`), whereas for $m \ge 1$ updates in
$(k^m, k^{m+1})$ may read iterates prior to $k^m$; the sharp valid bound uses the window
maximum over $t \in [k^m, k]$ (`norm_asyncProxDgdIter_sub_le_sup_delayEpoch`).
-/

public section

namespace Papers.arxiv_2312_06508

open scoped InnerProductSpace RealInnerProductSpace NNReal

/-! ### Convex-Combination Norm Equality and Abstract Block-Iteration Lemmas -/

private lemma sum_mul_norm_sub_weighted_sum_sq {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : ι → E) {a : ι → ℝ}
    (haSum : ∑ i, a i = 1) :
    ∑ i, a i * ‖v i - ∑ j, a j • v j‖ ^ 2 = (∑ i, a i * ‖v i‖ ^ 2) - ‖∑ i, a i • v i‖ ^ 2 := by
  let w : E := ∑ j, a j • v j
  have hinner : ∑ i, a i * ⟪v i, w⟫_ℝ = ‖w‖ ^ 2 := by
    simp_rw [← real_inner_smul_left]; rw [← sum_inner, real_inner_self_eq_norm_sq]
  calc ∑ i, a i * ‖v i - w‖ ^ 2
      = ∑ i, (a i * ‖v i‖ ^ 2 - 2 * (a i * ⟪v i, w⟫_ℝ) + a i * ‖w‖ ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_sq_real]; ring
    _ = (∑ i, a i * ‖v i‖ ^ 2) - 2 * (∑ i, a i * ⟪v i, w⟫_ℝ) + (∑ i, a i) * ‖w‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul]
    _ = (∑ i, a i * ‖v i‖ ^ 2) - ‖w‖ ^ 2 := by rw [hinner, haSum, one_mul]; ring

private lemma norm_sum_smul_sq_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : ι → E) {a : ι → ℝ} (haNN : ∀ i, 0 ≤ a i)
    (haSum : ∑ i, a i = 1) : ‖∑ i, a i • v i‖ ^ 2 ≤ ∑ i, a i * ‖v i‖ ^ 2 := by
  have hnn : 0 ≤ ∑ i, a i * ‖v i - ∑ j, a j • v j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (haNN i) (sq_nonneg _)
  rw [sum_mul_norm_sub_weighted_sum_sq v haSum] at hnn; linarith

private lemma eq_of_nonneg_comb_norm {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {β : ℝ} (hβ : 0 < β) {v : ι → E} (hv : ∀ i, ‖v i‖ ≤ β)
    {a : ι → ℝ} (haNN : ∀ i, 0 ≤ a i) (haSum : ∑ i, a i = 1)
    (hNorm : ‖∑ i, a i • v i‖ = β) {i j : ι} (hi : 0 < a i) (hj : 0 < a j) : v i = v j := by
  let w : E := ∑ k, a k • v k
  have hsum : ∑ k, a k * ‖v k‖ ^ 2 ≤ β ^ 2 := (Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hβ.le).mpr (hv k)) (haNN k)).trans_eq
      (by rw [← Finset.sum_mul, haSum, one_mul])
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    mul_nonneg (haNN k) (sq_nonneg ‖v k - w‖)).mp (le_antisymm (by
      rw [sum_mul_norm_sub_weighted_sum_sq v haSum]; change _ - ‖w‖ ^ 2 ≤ 0
      rw [hNorm]; linarith)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (haNN k) (sq_nonneg _)))
  have hEq : ∀ k, 0 < a k → v k = w := fun k hk ↦ sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hterm k (Finset.mem_univ k))).resolve_left hk.ne')))
  exact (hEq i hi).trans (hEq j hj).symm

/-- Lemma 5 (`lemma:equav`, `eq:vinormeq`, `eq:vieq`): if a strictly positive convex combination
of vectors of norm at most `β > 0` attains norm `β`, then all vectors are equal. -/
theorem eq_of_convex_comb_norm {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {β : ℝ} (hβ : 0 < β) {v : ι → E} (hv : ∀ i, ‖v i‖ ≤ β)
    {a : ι → ℝ} (haPos : ∀ i, 0 < a i) (haSum : ∑ i, a i = 1)
    (hNorm : ‖∑ i, a i • v i‖ = β) : ∀ i j, v i = v j :=
  fun i j ↦ eq_of_nonneg_comb_norm hβ hv (fun k ↦ (haPos k).le) haSum hNorm (haPos i) (haPos j)

/-- Lemma 4 (`lemma:total`, Feyzmahdavian–Johansson Theorem 23): under total asynchrony and
block pseudo-contractivity, `asyncIter` converges to the unique fixed point. -/
theorem tendsto_asyncIter_of_blockPseudoContractive_totalAsync {n d : ℕ}
    {T : NetState n d → NetState n d} {K : Fin n → Set ℕ} {t : Fin n → Fin n → ℕ → ℕ}
    {c : ℝ} {xStar : NetState n d} (hCausal : Optimization.IsCausalSchedule K t)
    (hTA : Optimization.IsTotallyAsyncSchedule K t) (hT : Optimization.IsBlockPseudoContractive c
      (fun u : Fin n → LocalSpace d ↦ WithLp.ofLp (T (WithLp.toLp 2 u))))
    (hxStar : T xStar = xStar) (x₀ : NetState n d) :
    (∀ y : NetState n d, T y = y → y = xStar) ∧ Filter.Tendsto (fun k ↦ WithLp.toLp 2
      (Optimization.asyncIter (fun u ↦ WithLp.ofLp (T (WithLp.toLp 2 u))) K t
        (WithLp.ofLp x₀) k)) Filter.atTop (nhds xStar) := by
  have hFix : Function.IsFixedPt (fun u ↦ WithLp.ofLp (T (WithLp.toLp 2 u)))
      (WithLp.ofLp xStar) := congrArg WithLp.ofLp hxStar
  exact ⟨fun y hy ↦ WithLp.ofLp_injective 2
    (hT.subsingleton_fixedPoints (congrArg WithLp.ofLp hy) hFix), tendsto_netState_iff_ofLp.mpr
      (Optimization.tendsto_asyncIter_of_isTotallyAsynchronous hCausal hTA hT hFix
        (WithLp.ofLp x₀))⟩

/-- Lemma 6 (`lemma:partial`, general `0 ∉ K i` form `(eq:nokiincludeallzero)`): under
`(B, D)`-partial asynchrony and `c`-block pseudo-contractivity, `asyncIter` contracts at rate
`c ^ (k / (B + D + 1))`. -/
theorem norm_asyncIter_sub_le_pow_div_of_partialAsync {n d B D : ℕ}
    {T : NetState n d → NetState n d} {K : Fin n → Set ℕ} {t : Fin n → Fin n → ℕ → ℕ}
    {c : ℝ} {xStar : NetState n d} (hPA : Optimization.IsPartiallyAsyncSchedule B D K t)
    (hT : Optimization.IsBlockPseudoContractive c
      (fun u : Fin n → LocalSpace d ↦ WithLp.ofLp (T (WithLp.toLp 2 u))))
    (hxStar : T xStar = xStar) (x₀ : NetState n d) (k : ℕ) :
    blockMaxNorm (WithLp.toLp 2 (Optimization.asyncIter
      (fun u ↦ WithLp.ofLp (T (WithLp.toLp 2 u))) K t (WithLp.ofLp x₀) k) - xStar) ≤
      c ^ (k / (B + D + 1)) * blockMaxNorm (x₀ - xStar) := by
  rw [blockMaxNorm_def, blockMaxNorm_def, WithLp.ofLp_sub, WithLp.ofLp_sub]
  exact Optimization.norm_asyncIter_sub_le_pow_div_of_isPartiallyAsynchronous hPA hT
    (congrArg WithLp.ofLp hxStar) (WithLp.ofLp x₀) k

/-- Lemma 6 (`lemma:partial`, Feyzmahdavian–Johansson Theorem 24, `(eq:linearfey)`): when
additionally `0 ∈ K i` for every node `i`, `c ^ ((k : ℝ) / (B + D + 1))` holds for all `k`. -/
theorem norm_asyncIter_sub_le_rpow_div_of_partialAsync {n d B D : ℕ}
    {T : NetState n d → NetState n d} {K : Fin n → Set ℕ} {t : Fin n → Fin n → ℕ → ℕ}
    {c : ℝ} {xStar : NetState n d} (hPA : Optimization.IsPartiallyAsyncSchedule B D K t)
    (hZero : ∀ i, 0 ∈ K i) (hT : Optimization.IsBlockPseudoContractive c
      (fun u : Fin n → LocalSpace d ↦ WithLp.ofLp (T (WithLp.toLp 2 u))))
    (hxStar : T xStar = xStar) (x₀ : NetState n d) (k : ℕ) :
    blockMaxNorm (WithLp.toLp 2 (Optimization.asyncIter
      (fun u ↦ WithLp.ofLp (T (WithLp.toLp 2 u))) K t (WithLp.ofLp x₀) k) - xStar) ≤
      c ^ ((k : ℝ) / ((B + D + 1 : ℕ) : ℝ)) * blockMaxNorm (x₀ - xStar) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [Optimization.asyncIter_zero]
  have hPA' := Optimization.isPartiallyAsyncSchedule_iff.mp hPA
  have hT' := Optimization.isBlockPseudoContractive_iff.mp hT
  have hepoch : ∀ r : ℕ, Optimization.asyncEpoch K t (r + 1) ≤
      ((1 + r * (B + D + 1) : ℕ) : ℕ∞) := fun r ↦ by
    induction r with
    | zero =>
      rw [Optimization.asyncEpoch_succ]
      refine (add_le_add (csInf_le (OrderBot.bddBelow _) (a := (0 : ℕ∞)) ?_)
        (le_rfl : (1 : ℕ∞) ≤ 1)).trans_eq (by simp)
      exact ⟨0, rfl, fun s _ i ↦ ⟨⟨0, Nat.zero_le s, hZero i⟩, fun _ ↦ by simp⟩⟩
    | succ r ih =>
      rw [Optimization.asyncEpoch_succ]
      refine (add_le_add (csInf_le (OrderBot.bddBelow _)
        (a := ((1 + r * (B + D + 1) + B + D : ℕ) : ℕ∞)) ?_)
        (le_rfl : (1 : ℕ∞) ≤ 1)).trans_eq (by norm_cast; ring)
      refine ⟨_, rfl, fun s hs i ↦ ?_⟩
      obtain ⟨ℓ, hℓIcc, hℓK⟩ := hPA'.1 i (s - B); rw [Finset.mem_Icc] at hℓIcc
      have hℓs : ℓ ≤ s := by omega
      refine ⟨⟨ℓ, hℓs, hℓK⟩, fun j ↦ ih.trans (Nat.cast_le.mpr ?_)⟩
      have := hℓIcc.1.trans (Optimization.le_lastActive hℓs hℓK)
      have := (hPA'.2 i j _ (Optimization.lastActive_mem ⟨ℓ, hℓs, hℓK⟩)).1; omega
  let r : ℕ := (k - 1) / (B + D + 1)
  have hdiv : r * (B + D + 1) ≤ k - 1 := Nat.div_mul_le_self (k - 1) (B + D + 1)
  have hpow := Optimization.norm_asyncIter_sub_le_pow_of_asyncEpoch_le hPA.isCausalSchedule hT
    (congrArg WithLp.ofLp hxStar) (WithLp.ofLp x₀)
    ((hepoch r).trans (Nat.cast_le.mpr (by omega) : _ ≤ (k : ℕ∞)))
  rw [blockMaxNorm_def, blockMaxNorm_def, WithLp.ofLp_sub, WithLp.ofLp_sub]
  refine hpow.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hlt : k - 1 < (r + 1) * (B + D + 1) := by
    rw [mul_comm]; exact Nat.lt_mul_div_succ (k - 1) (Nat.succ_pos _)
  have hr_ge : (k : ℝ) / ((B + D + 1 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast (by omega : k ≤ (r + 1) * (B + D + 1)))
  rcases eq_or_lt_of_le hT'.1 with hc0 | hc_pos
  · rw [← hc0, zero_pow (Nat.succ_ne_zero r), Real.zero_rpow (by positivity)]
  · exact (Real.rpow_natCast c (r + 1)).symm ▸
      Real.rpow_le_rpow_of_exponent_ge hc_pos hT'.2.1.le hr_ge

/-- Proposition 1 (`proposition:copyBertsekas`, Bertsekas–Tsitsiklis Proposition 7.2.3)
specialized to `asyncProxDgdIter`. -/
theorem exists_fixedPt_tendsto_proxDgd_of_bertsekas {n d B D : ℕ}
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} {α : ℝ}
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ} (hPA : AsmPartialAsync G B D K s)
    (hne : (Function.fixedPoints (proxDgdOp W α f h)).Nonempty)
    (hcl : IsClosed (Function.fixedPoints (proxDgdOp W α f h)))
    (hcont : Continuous (proxDgdOp W α f h))
    (hnonexp : ∀ x, ∀ xStar ∈ Function.fixedPoints (proxDgdOp W α f h),
      blockMaxNorm (proxDgdOp W α f h x - xStar) ≤ blockMaxNorm (x - xStar))
    (hcondC : ∀ x, ∀ xStar ∈ Function.fixedPoints (proxDgdOp W α f h),
      (∀ y ∈ Function.fixedPoints (proxDgdOp W α f h),
        blockMaxNorm (x - xStar) ≤ blockMaxNorm (x - y)) → 0 < blockMaxNorm (x - xStar) →
      ∃ i ∈ Optimization.maxBlockCoordSet (WithLp.ofLp x) (WithLp.ofLp xStar),
        ∀ y : NetState n d,
          WithLp.ofLp y ∈ Optimization.maxBlockCylinder (WithLp.ofLp x) (WithLp.ofLp xStar) →
          proxDgdOp W α f h y i ≠ y i)
    (hcondD : ∀ x i, proxDgdOp W α f h x i ≠ x i →
      ∀ xStar ∈ Function.fixedPoints (proxDgdOp W α f h),
      ‖proxDgdOp W α f h x i - xStar i‖ < blockMaxNorm (x - xStar)) (x₀ : NetState n d) :
    ∃ xStar ∈ Function.fixedPoints (proxDgdOp W α f h),
      Filter.Tendsto (asyncProxDgdIter G W α f h K s x₀) Filter.atTop (nhds xStar) := by
  let T' : (Fin n → LocalSpace d) → (Fin n → LocalSpace d) :=
    fun u ↦ WithLp.ofLp (proxDgdOp W α f h (WithLp.toLp 2 u))
  have hFix : ∀ u, u ∈ Function.fixedPoints T' ↔
      WithLp.toLp 2 u ∈ Function.fixedPoints (proxDgdOp W α f h) := fun u ↦
    ⟨fun hu ↦ WithLp.ofLp_injective 2 hu, fun hx ↦ congrArg WithLp.ofLp hx⟩
  obtain ⟨xStar₀, hxStar₀⟩ := hne
  have hpre : Function.fixedPoints T' =
      (WithLp.toLp 2) ⁻¹' Function.fixedPoints (proxDgdOp W α f h) := Set.ext hFix
  obtain ⟨uStar, huStar, hlim⟩ :=
    Optimization.exists_fixedPt_tendsto_asyncIter_of_isPartiallyAsynchronous
      hPA.isPartiallyAsynchronous hPA.hasZeroSelfDelay ⟨WithLp.ofLp xStar₀, (hFix _).mpr hxStar₀⟩
      (hpre ▸ hcl.preimage (PiLp.continuous_toLp 2 _))
      ((PiLp.continuous_ofLp 2 _).comp (hcont.comp (PiLp.continuous_toLp 2 _)))
      (fun u uStar huStar ↦ by
        simpa [T', blockMaxNorm_def, WithLp.ofLp_sub] using
          hnonexp (WithLp.toLp 2 u) (WithLp.toLp 2 uStar) ((hFix uStar).mp huStar))
      (fun u uStar huStar hmin hpos ↦ by
        obtain ⟨i, hi, hne_y⟩ := hcondC (WithLp.toLp 2 u) (WithLp.toLp 2 uStar)
          ((hFix uStar).mp huStar) (fun y hy ↦ by
            simpa [blockMaxNorm_def, WithLp.ofLp_sub] using
              hmin (WithLp.ofLp y) ((hFix _).mpr hy))
          (by simpa [blockMaxNorm_def, WithLp.ofLp_sub] using hpos)
        exact ⟨i, hi, fun v hv ↦ hne_y (WithLp.toLp 2 v) hv⟩)
      (fun u i hne uStar huStar ↦ by
        simpa [T', blockMaxNorm_def, WithLp.ofLp_sub] using
          hcondD (WithLp.toLp 2 u) i hne (WithLp.toLp 2 uStar) ((hFix uStar).mp huStar))
      (WithLp.ofLp x₀)
  refine ⟨WithLp.toLp 2 uStar, (hFix uStar).mp huStar, ?_⟩
  rw [tendsto_netState_iff_ofLp]; simp_rw [asyncProxDgdIter_def]; exact hlim

/-! ### Operator Properties, Contraction, and Nonexpansiveness of `proxDgdOp` -/

section ProxDgdOperator
variable {n d : ℕ}

/-- Under `AsmOptSolExist`, `AsmProb`, and `0 < α`, `proxDgdOp` admits a fixed point. -/
theorem nonempty_fixedPoints_proxDgdOp {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) {f : Fin n → LocalSpace d → ℝ}
    {h : Fin n → LocalSpace d → EReal} {L : Fin n → ℝ} (hOpt : AsmOptSolExist W f h)
    {α : ℝ} (hα : 0 < α) (hp : AsmProb f h L) :
    (Function.fixedPoints (proxDgdOp W α f h)).Nonempty := by
  obtain ⟨xStar, hxStar⟩ := (asmOptSolExist_iff.mp hOpt) α hα
  exact ⟨xStar, (proxDgdOp_eq_self_iff_isMinOn hW hα hp xStar).mpr hxStar⟩

private lemma two_sub_alpha_mul_div_pos {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) {L : Fin n → ℝ} (hL : ∀ i, 0 < L i) {α : ℝ}
    (hα : proxDgdStepCond W L α) (i : Fin n) : 0 < 2 - α * L i / W i i := by
  have h1 := (lt_div_iff₀ (hL i)).mp ((proxDgdStepCond_iff.mp hα).2 i)
  rw [sub_pos, div_lt_iff₀ (hW.diag_pos i)]; linarith

private lemma norm_sub_smul_grad_sq_le_sub_inner {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L : Fin n → ℝ}
    (hp : AsmProb f h L) {α : ℝ} (hα : proxDgdStepCond W L α) (i : Fin n) (u v : LocalSpace d) :
    ‖(u - v) - (α / W i i) • (gradient (f i) u - gradient (f i) v)‖ ^ 2 ≤
      ‖u - v‖ ^ 2 - (α / W i i) * (2 - α * L i / W i i) *
        ⟪gradient (f i) u - gradient (f i) v, u - v⟫_ℝ := by
  have hbh : ‖gradient (f i) u - gradient (f i) v‖ ^ 2 ≤
      L i * ⟪gradient (f i) u - gradient (f i) v, u - v⟫_ℝ :=
    baillon_haddad_of_hasGradientAt (hp.f_convex i) (hp.f_hasGradientAt i)
      (hp.lipschitzWith_grad i) v u
  have hc : 0 < α / W i i := div_pos (proxDgdStepCond_iff.mp hα).1 (hW.diag_pos i)
  have hnorm := norm_sub_sq_real (u - v) ((α / W i i) • (gradient (f i) u - gradient (f i) v))
  have hcomm : ⟪u - v, gradient (f i) u - gradient (f i) v⟫_ℝ =
      ⟪gradient (f i) u - gradient (f i) v, u - v⟫_ℝ := real_inner_comm _ _
  rw [real_inner_smul_right, hcomm, norm_smul, Real.norm_of_nonneg hc.le, mul_pow] at hnorm
  have hmul := mul_le_mul_of_nonneg_left hbh (sq_nonneg (α / W i i))
  have halg : (α / W i i) ^ 2 * (L i * ⟪gradient (f i) u - gradient (f i) v, u - v⟫_ℝ) -
      2 * (α / W i i * ⟪gradient (f i) u - gradient (f i) v, u - v⟫_ℝ) =
      -((α / W i i) * (2 - α * L i / W i i) *
        ⟪gradient (f i) u - gradient (f i) v, u - v⟫_ℝ) := by ring
  linarith

/-- Coordinate gradient-step nonexpansiveness under `proxDgdStepCond`. -/
theorem proxDgdOp_shrink_coord {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    {L : Fin n → ℝ} (hp : AsmProb f h L) {α : ℝ} (hα : proxDgdStepCond W L α)
    (x y : NetState n d) (i : Fin n) :
    ‖(x i - y i) - (α / W i i) • (gradient (f i) (x i) - gradient (f i) (y i))‖ ^ 2 ≤
      ‖x i - y i‖ ^ 2 := by
  have hmono := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (baillon_haddad_of_hasGradientAt
    (hp.f_convex i) (hp.f_hasGradientAt i) (hp.lipschitzWith_grad i) (y i) (x i)))
    (hp.smooth_pos i)
  linarith [norm_sub_smul_grad_sq_le_sub_inner hW hp hα i (x i) (y i), mul_nonneg (mul_pos
    (div_pos (proxDgdStepCond_iff.mp hα).1 (hW.diag_pos i))
    (two_sub_alpha_mul_div_pos hW hp.smooth_pos hα i)).le hmono]

/-- Coordinate gradient-step contraction under `AsmStrongConvexity` and `proxDgdStepCond`. -/
theorem proxDgdOp_shrink_coord_strong {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    {L μ : Fin n → ℝ} (hp : AsmProb f h L) (hsc : AsmStrongConvexity f μ) {α : ℝ}
    (hα : proxDgdStepCond W L α) (x y : NetState n d) (i : Fin n) :
    ‖(x i - y i) - (α / W i i) • (gradient (f i) (x i) - gradient (f i) (y i))‖ ^ 2 ≤
      (1 - (α / W i i) * (μ i * (2 - α * L i / W i i))) * ‖x i - y i‖ ^ 2 := by
  have hsc_in := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hp.f_hasGradientAt i z)).mp (hsc.strong_convex i) (y i) (Set.mem_univ _)
    (x i) (Set.mem_univ _)
  linarith [norm_sub_smul_grad_sq_le_sub_inner hW hp hα i (x i) (y i), mul_le_mul_of_nonneg_left
    hsc_in (mul_pos (div_pos (proxDgdStepCond_iff.mp hα).1 (hW.diag_pos i))
      (two_sub_alpha_mul_div_pos hW hp.smooth_pos hα i)).le]

private lemma proxDgdRate_sq_ge [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ) (L μ : Fin n → ℝ)
    {α : ℝ} (hα : 0 ≤ α) (i : Fin n) :
    1 - α * (μ i * (2 - α * L i / W i i)) ≤ (proxDgdRate W L μ α) ^ 2 := by
  have hle : 1 - α * (μ i * (2 - α * L i / W i i)) ≤
      1 - α * Finset.univ.inf' Finset.univ_nonempty (fun k ↦ μ k * (2 - α * L k / W k k)) := by
    nlinarith [Finset.inf'_le (fun k ↦ μ k * (2 - α * L k / W k k)) (Finset.mem_univ i)]
  rw [proxDgdRate_def]
  by_cases hr : 0 ≤ 1 - α * Finset.univ.inf' Finset.univ_nonempty
      (fun k ↦ μ k * (2 - α * L k / W k k))
  · rwa [Real.sq_sqrt hr]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hr)]; linarith

/-- Comparison of coordinate contraction factor against `(proxDgdRate W L μ α) ^ 2`. -/
theorem proxDgdOp_shrink_coord_rate [NeZero n] {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) {f : Fin n → LocalSpace d → ℝ}
    {h : Fin n → LocalSpace d → EReal} {L μ : Fin n → ℝ} (hp : AsmProb f h L)
    (hsc : AsmStrongConvexity f μ) {α : ℝ} (hα : proxDgdStepCond W L α)
    (x y : NetState n d) (i : Fin n) :
    ‖(x i - y i) - (α / W i i) • (gradient (f i) (x i) - gradient (f i) (y i))‖ ^ 2 ≤
      (proxDgdRate W L μ α) ^ 2 * ‖x i - y i‖ ^ 2 := by
  have hα' := proxDgdStepCond_iff.mp hα
  have hterm := mul_pos (hsc.mu_pos i) (two_sub_alpha_mul_div_pos hW hp.smooth_pos hα i)
  have hdiv : α ≤ α / W i i :=
    (le_div_iff₀ (hW.diag_pos i)).mpr (mul_le_of_le_one_right hα'.1.le (hW.le_one i i))
  exact (proxDgdOp_shrink_coord_strong hW hp hsc hα x y i).trans (mul_le_mul_of_nonneg_right
    ((by nlinarith : 1 - (α / W i i) * (μ i * (2 - α * L i / W i i)) ≤
      1 - α * (μ i * (2 - α * L i / W i i))).trans (proxDgdRate_sq_ge W L μ hα'.1.le i))
    (sq_nonneg _))

private noncomputable def coordDiffVec (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (x y : NetState n d) (i : Fin n) : Fin n → LocalSpace d :=
  Function.update (fun j ↦ x j - y j) i
    ((x i - y i) - (α / W i i) • (gradient (f i) (x i) - gradient (f i) (y i)))

private lemma coordDiffVec_self (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (x y : NetState n d) (i : Fin n) :
    coordDiffVec W α f x y i i =
      (x i - y i) - (α / W i i) • (gradient (f i) (x i) - gradient (f i) (y i)) :=
  Function.update_self i _ _

private lemma coordDiffVec_of_ne (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (x y : NetState n d) {i j : Fin n} (hji : j ≠ i) :
    coordDiffVec W α f x y i j = x j - y j := Function.update_of_ne hji _ _

private lemma norm_coordDiffVec_le {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    {L : Fin n → ℝ} (hp : AsmProb f h L) {α : ℝ} (hα : proxDgdStepCond W L α)
    {x y : NetState n d} {β : ℝ} (hβ : 0 ≤ β) (hbound : ∀ j, ‖x j - y j‖ ≤ β) (i j : Fin n) :
    ‖coordDiffVec W α f x y i j‖ ≤ β := by
  by_cases hji : j = i
  · subst hji; rw [coordDiffVec_self]
    exact (sq_le_sq₀ (norm_nonneg _) hβ).mp ((proxDgdOp_shrink_coord hW hp hα x y j).trans
      ((sq_le_sq₀ (norm_nonneg _) hβ).mpr (hbound j)))
  · rw [coordDiffVec_of_ne W α f x y hji]; exact hbound j

private lemma proxDgdOp_sub_arg_eq {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) (α : ℝ) (f : Fin n → LocalSpace d → ℝ)
    (x y : NetState n d) (i : Fin n) :
    ((mixOp W x) i - α • gradient (f i) (x i)) - ((mixOp W y) i - α • gradient (f i) (y i)) =
      ∑ j : Fin n, W i j • coordDiffVec W α f x y i j := by
  rw [mixOp_apply, mixOp_apply, sub_sub_sub_comm, ← Finset.sum_sub_distrib, ← smul_sub]
  simp_rw [← smul_sub]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ W i j • (x j - y j)) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ W i j • coordDiffVec W α f x y i j)
      (Finset.mem_univ i), coordDiffVec_self]
  have hcongr : ∑ j ∈ Finset.univ.erase i, W i j • (x j - y j) =
      ∑ j ∈ Finset.univ.erase i, W i j • coordDiffVec W α f x y i j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [coordDiffVec_of_ne W α f x y (Finset.ne_of_mem_erase hj)]
  rw [hcongr]; simp only [smul_sub, smul_smul, mul_div_cancel₀ _ (hW.diag_pos i).ne']; abel

private lemma norm_proxDgdOp_sub_le_norm_sum {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) {f : Fin n → LocalSpace d → ℝ}
    {h : Fin n → LocalSpace d → EReal} {L : Fin n → ℝ} (hp : AsmProb f h L) {α : ℝ}
    (hα : 0 < α) (x y : NetState n d) (i : Fin n) :
    ‖proxDgdOp W α f h x i - proxDgdOp W α f h y i‖ ≤
      ‖∑ j : Fin n, W i j • coordDiffVec W α f x y i j‖ := by
  rw [← proxDgdOp_sub_arg_eq hW α f x y i, proxDgdOp_apply hp.h_proper hp.h_lsc hp.h_convex W hα,
    proxDgdOp_apply hp.h_proper hp.h_lsc hp.h_convex W hα]
  simpa [dist_eq_norm] using (TauCeti.lipschitzWith_proximalMap (hp.h_proper i)
    (hp.h_convex i) (hp.h_lsc i) (Real.toNNReal_pos.mpr hα)).dist_le_mul _ _

private lemma norm_proxDgdOp_sub_sq_le_sum {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    {L : Fin n → ℝ} (hp : AsmProb f h L) {α : ℝ} (hα : 0 < α) (x y : NetState n d) (i : Fin n) :
    ‖proxDgdOp W α f h x i - proxDgdOp W α f h y i‖ ^ 2 ≤
      ∑ j : Fin n, W i j * ‖coordDiffVec W α f x y i j‖ ^ 2 :=
  ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (norm_proxDgdOp_sub_le_norm_sum hW hp hα x y i)).trans
    (norm_sum_smul_sq_le (coordDiffVec W α f x y i) (hW.nonneg i) (hW.row_sum i))

/-- `proxDgdOp` is block-nonexpansive with respect to `blockMaxNorm`. -/
theorem proxDgdOp_lipschitz {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    {L : Fin n → ℝ} (hp : AsmProb f h L) {α : ℝ} (hα : proxDgdStepCond W L α) (x y : NetState n d) :
    blockMaxNorm (proxDgdOp W α f h x - proxDgdOp W α f h y) ≤ blockMaxNorm (x - y) :=
  (blockMaxNorm_le_iff (blockMaxNorm_nonneg (x - y))).mpr fun i ↦
    (sq_le_sq₀ (norm_nonneg _) (blockMaxNorm_nonneg _)).mp
      ((norm_proxDgdOp_sub_sq_le_sum hW hp (proxDgdStepCond_iff.mp hα).1 x y i).trans
        ((Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ (norm_nonneg _) (blockMaxNorm_nonneg _)).mpr (norm_coordDiffVec_le hW hp hα
            (blockMaxNorm_nonneg _) (norm_node_le_blockMaxNorm (x - y)) i j))
          (hW.nonneg i j)).trans_eq (by rw [← Finset.sum_mul, hW.row_sum i, one_mul])))

/-- Condition (b) nonexpansiveness of `proxDgdOp` relative to any fixed point `xStar`. -/
theorem proxDgdOp_nonexpansive {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    {L : Fin n → ℝ} (hp : AsmProb f h L) {α : ℝ} (hα : proxDgdStepCond W L α) (x : NetState n d)
    {xStar : NetState n d} (hxStar : proxDgdOp W α f h xStar = xStar) :
    blockMaxNorm (proxDgdOp W α f h x - xStar) ≤ blockMaxNorm (x - xStar) := by
  simpa [hxStar] using proxDgdOp_lipschitz hW hp hα x xStar

/-- `proxDgdOp` is block pseudo-contractive with factor `proxDgdRate W L μ α` under strong
convexity and the delay-free step-size condition. -/
theorem proxDgdOp_block_pseudoContractive [NeZero n] {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) {f : Fin n → LocalSpace d → ℝ}
    {h : Fin n → LocalSpace d → EReal} {L μ : Fin n → ℝ} (hp : AsmProb f h L)
    (hsc : AsmStrongConvexity f μ) {α : ℝ} (hα : proxDgdStepCond W L α) :
    Optimization.IsBlockPseudoContractive (proxDgdRate W L μ α)
      (fun u : Fin n → LocalSpace d ↦ WithLp.ofLp (proxDgdOp W α f h (WithLp.toLp 2 u))) := by
  have hα' := proxDgdStepCond_iff.mp hα
  rw [Optimization.isBlockPseudoContractive_iff]
  refine ⟨proxDgdRate_nonneg W L μ α,
    proxDgdRate_lt_one hW hp.smooth_pos hsc.mu_pos hα, fun u uStar huStar ↦ ?_⟩
  let x : NetState n d := WithLp.toLp 2 u; let xStar : NetState n d := WithLp.toLp 2 uStar
  have hxStar : proxDgdOp W α f h xStar = xStar := WithLp.ofLp_injective 2 huStar
  rw [← WithLp.ofLp_sub (p := 2), ← blockMaxNorm_def, ← WithLp.ofLp_sub (p := 2),
    ← blockMaxNorm_def]
  change blockMaxNorm (proxDgdOp W α f h x - xStar) ≤
    proxDgdRate W L μ α * blockMaxNorm (x - xStar)
  rcases eq_or_lt_of_le (blockMaxNorm_nonneg (x - xStar)) with hzero | hpos
  · rw [sub_eq_zero.mp (blockMaxNorm_eq_zero_iff.mp hzero.symm), hxStar, sub_self,
      blockMaxNorm_zero]
    exact mul_nonneg (proxDgdRate_nonneg W L μ α) le_rfl
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : LocalSpace d, v₀ ≠ 0 := by
    by_contra! hnone
    exact hpos.ne' (blockMaxNorm_eq_zero_iff.mpr (PiLp.ext fun i ↦ hnone ((x - xStar) i)))
  refine (blockMaxNorm_le_iff (mul_nonneg (proxDgdRate_nonneg W L μ α) hpos.le)).mpr fun i ↦ ?_
  have hmu_le_L : μ i ≤ L i := by
    have hsc_i := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun z _ ↦ hp.f_hasGradientAt i z)).mp (hsc.strong_convex i) 0 (Set.mem_univ _)
      v₀ (Set.mem_univ _)
    have hsm_i := hp.f_smooth i v₀ 0; simp only [sub_zero] at hsc_i hsm_i
    exact le_of_mul_le_mul_right (hsc_i.trans ((real_inner_le_norm _ _).trans
      (by nlinarith [norm_nonneg v₀]))) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv₀))
  let s : ℝ := 1 - (α / W i i) * (μ i * (2 - α * L i / W i i))
  have hs_nn : 0 ≤ s := sub_nonneg.mpr <| by
    have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmu_le_L
      (two_sub_alpha_mul_div_pos hW hp.smooth_pos hα i).le) (div_pos hα'.1 (hW.diag_pos i)).le
    linarith [sq_nonneg (1 - α * L i / W i i),
      show (α / W i i) * (L i * (2 - α * L i / W i i)) = 1 - (1 - α * L i / W i i) ^ 2 by ring]
  let M : ℝ := blockMaxNorm (x - xStar)
  have hW_er : ∑ j ∈ Finset.univ.erase i, W i j = 1 - W i i := by
    linarith [Finset.add_sum_erase Finset.univ (W i) (Finset.mem_univ i), hW.row_sum i]
  have hdiag : W i i * ‖coordDiffVec W α f x xStar i i‖ ^ 2 ≤ W i i * s * M ^ 2 := by
    rw [coordDiffVec_self]; simpa [s, mul_assoc] using mul_le_mul_of_nonneg_left
      ((proxDgdOp_shrink_coord_strong hW hp hsc hα x xStar i).trans (mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg ((x - xStar) i)) hpos.le).mpr
          (norm_node_le_blockMaxNorm (x - xStar) i)) hs_nn)) (hW.nonneg i i)
  have hoff : ∑ j ∈ Finset.univ.erase i, W i j * ‖coordDiffVec W α f x xStar i j‖ ^ 2 ≤
      (1 - W i i) * M ^ 2 := (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) hpos.le).mpr ((coordDiffVec_of_ne W α f x xStar
      (Finset.ne_of_mem_erase hj)).symm ▸ norm_node_le_blockMaxNorm (x - xStar) j))
    (hW.nonneg i j)).trans_eq (by rw [← Finset.sum_mul, hW_er])
  have hcoeff : W i i * s + (1 - W i i) = 1 - α * (μ i * (2 - α * L i / W i i)) := by
    simp only [s, mul_sub, mul_one, ← mul_assoc]; rw [mul_div_cancel₀ _ (hW.diag_pos i).ne']
    linarith
  have hsum_eq := norm_proxDgdOp_sub_sq_le_sum hW hp hα'.1 x xStar i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum_eq
  have hle_M : ‖(proxDgdOp W α f h x - xStar) i‖ ^ 2 ≤
      (1 - α * (μ i * (2 - α * L i / W i i))) * M ^ 2 := by
    change ‖proxDgdOp W α f h x i - xStar i‖ ^ 2 ≤ _; conv_lhs => rw [← hxStar]
    rw [← hcoeff]; linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (proxDgdRate_nonneg W L μ α) hpos.le)).mp
    (hle_M.trans ((mul_le_mul_of_nonneg_right (proxDgdRate_sq_ge W L μ hα'.1.le i)
      (sq_nonneg M)).trans_eq (by ring)))

/-- Under `AsmProb`, `AsmStrongConvexity`, and `proxDgdStepCond`, `proxDgdOp` has a unique
fixed point. -/
theorem existsUnique_fixedPt_proxDgdOp [NeZero n] {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) {f : Fin n → LocalSpace d → ℝ}
    {h : Fin n → LocalSpace d → EReal} {L μ : Fin n → ℝ} (hp : AsmProb f h L)
    (hsc : AsmStrongConvexity f μ) {α : ℝ} (hα : proxDgdStepCond W L α) :
    ∃! xStar : NetState n d, proxDgdOp W α f h xStar = xStar := by
  obtain ⟨xStar, hxStar⟩ := nonempty_fixedPoints_proxDgdOp hW
    (asmOptSolExist_of_strongConvexity hW hp hsc) (proxDgdStepCond_iff.mp hα).1 hp
  exact ⟨xStar, hxStar, fun y hy ↦ WithLp.ofLp_injective 2
    ((proxDgdOp_block_pseudoContractive hW hp hsc hα).subsingleton_fixedPoints
      (congrArg WithLp.ofLp hy) (congrArg WithLp.ofLp hxStar))⟩

end ProxDgdOperator

/-! ### Theorem 1 (`thm:total`): Total Asynchrony -/

/-- **Theorem 1** (`thm:total`): under `AsmProb`, `AsmTotalAsync`, `AsmStrongConvexity`, and
`proxDgdStepCond`, `asyncProxDgdIter` converges to the unique fixed point of `proxDgdOp`. -/
theorem tendsto_asyncProxDgdIter_of_totalAsync {n d : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) {f : Fin n → LocalSpace d → ℝ}
    {h : Fin n → LocalSpace d → EReal} {L μ : Fin n → ℝ} (hp : AsmProb f h L)
    {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ} (hTA : AsmTotalAsync G K s)
    (hsc : AsmStrongConvexity f μ) {α : ℝ} (hα : proxDgdStepCond W L α) (x₀ : NetState n d) :
    ∃ xStar : NetState n d, proxDgdOp W α f h xStar = xStar ∧
      (∀ y : NetState n d, proxDgdOp W α f h y = y → y = xStar) ∧
      Filter.Tendsto (asyncProxDgdIter G W α f h K s x₀) Filter.atTop (nhds xStar) := by
  obtain ⟨xStar, hxStar, huniq⟩ := existsUnique_fixedPt_proxDgdOp hW hp hsc hα
  exact ⟨xStar, hxStar, huniq, (funext (asyncProxDgdIter_def G W α f h K s x₀)) ▸
    (tendsto_asyncIter_of_blockPseudoContractive_totalAsync hTA.isCausalSchedule
      hTA.isTotallyAsynchronous (proxDgdOp_block_pseudoContractive hW hp hsc hα) hxStar x₀).2⟩

/-! ### Theorem 2 (`thm:partial`): Partial Asynchrony -/

section Theorem2

private lemma proxDgdOp_condC {n d : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hG : G.Connected) (hW : IsAveragingMatrix G W)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L : Fin n → ℝ}
    (hp : AsmProb f h L) {α : ℝ} (hα : proxDgdStepCond W L α) :
    ∀ x, ∀ xStar ∈ Function.fixedPoints (proxDgdOp W α f h),
      (∀ y ∈ Function.fixedPoints (proxDgdOp W α f h),
        blockMaxNorm (x - xStar) ≤ blockMaxNorm (x - y)) → 0 < blockMaxNorm (x - xStar) →
      ∃ i ∈ Optimization.maxBlockCoordSet (WithLp.ofLp x) (WithLp.ofLp xStar),
        ∀ y : NetState n d,
          WithLp.ofLp y ∈ Optimization.maxBlockCylinder (WithLp.ofLp x) (WithLp.ofLp xStar) →
          proxDgdOp W α f h y i ≠ y i := by
  have hα' := proxDgdStepCond_iff.mp hα
  intro x xStar hxStar hmin hpos
  by_contra hno; push Not at hno; choose y hy_cyl hy_fix using hno
  let I : Set (Fin n) := Optimization.maxBlockCoordSet (WithLp.ofLp x) (WithLp.ofLp xStar)
  have hprop_adj : ∀ i ∈ I, ∀ j, G.Adj i j → j ∈ I := fun i hiI j hij ↦ by
    by_contra hjI
    let yᵢ := y i hiI
    have hyi_cyl := Optimization.mem_maxBlockCylinder_iff.mp (hy_cyl i hiI)
    have hnorm_y_le : ∀ k : Fin n, ‖yᵢ k - xStar k‖ ≤ blockMaxNorm (x - xStar) := fun k ↦ by
      by_cases hk : k ∈ I
      · exact (hyi_cyl.1 k hk).symm ▸ norm_node_le_blockMaxNorm (x - xStar) k
      · simpa [blockMaxNorm_def, WithLp.ofLp_sub] using (hyi_cyl.2 k hk).le
    have hi_eq : ‖x i - xStar i‖ = blockMaxNorm (x - xStar) := by
      simpa [I, Optimization.mem_maxBlockCoordSet_iff, blockMaxNorm_def,
        WithLp.ofLp_sub] using hiI
    have hprox : blockMaxNorm (x - xStar) ≤
        ∑ k : Fin n, W i k * ‖coordDiffVec W α f yᵢ xStar i k‖ := by
      rw [← hi_eq, ← hyi_cyl.1 i hiI]; dsimp [yᵢ]; rw [← hy_fix i hiI]; conv_lhs => rw [← hxStar.eq]
      exact (norm_proxDgdOp_sub_le_norm_sum hW hp hα'.1 yᵢ xStar i).trans
        ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hW.nonneg i k)]))
    have hsum_lt := (Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left
      (norm_coordDiffVec_le hW hp hα (blockMaxNorm_nonneg _) hnorm_y_le i k) (hW.nonneg i k))
      ⟨j, Finset.mem_univ j, by
        rw [coordDiffVec_of_ne W α f yᵢ xStar (G.ne_of_adj hij).symm]
        exact mul_lt_mul_of_pos_left
          (by simpa [blockMaxNorm_def, WithLp.ofLp_sub] using hyi_cyl.2 j hjI)
          (hW.pos_of_adj hij)⟩).trans_eq
      (by rw [← Finset.sum_mul, hW.row_sum i, one_mul])
    linarith
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k : Fin n ↦ ‖x k - xStar k‖)
  have hi₀_mem : i₀ ∈ I := by
    dsimp [I]; rw [Optimization.mem_maxBlockCoordSet_iff, ← WithLp.ofLp_sub (p := 2),
      ← blockMaxNorm_def, blockMaxNorm_eq_sup']; exact hi₀.symm
  have hI_univ : ∀ k : Fin n, k ∈ I := fun k ↦ by
    induction (SimpleGraph.reachable_iff_reflTransGen i₀ k).mp (hG i₀ k) with
    | refl => exact hi₀_mem | tail _ hadj ih => exact hprop_adj _ ih _ hadj
  have hle0 := hmin x (PiLp.ext fun i ↦ (PiLp.ext fun k ↦
    (Optimization.mem_maxBlockCylinder_iff.mp (hy_cyl i (hI_univ i))).1 k (hI_univ k)) ▸
    hy_fix i (hI_univ i))
  rw [sub_self, blockMaxNorm_zero] at hle0; linarith

private lemma proxDgdOp_condD {n d : ℕ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L : Fin n → ℝ}
    (hp : AsmProb f h L) {α : ℝ} (hα : proxDgdStepCond W L α) :
    ∀ x i, proxDgdOp W α f h x i ≠ x i → ∀ xStar ∈ Function.fixedPoints (proxDgdOp W α f h),
      ‖proxDgdOp W α f h x i - xStar i‖ < blockMaxNorm (x - xStar) := by
  have hα' := proxDgdStepCond_iff.mp hα
  intro x i hne xStar hxStar
  refine lt_of_le_of_ne ((norm_node_le_blockMaxNorm (proxDgdOp W α f h x - xStar) i).trans
    (proxDgdOp_nonexpansive hW hp hα x hxStar.eq)) fun heq ↦ ?_
  have hpos : 0 < blockMaxNorm (x - xStar) := lt_of_le_of_ne (blockMaxNorm_nonneg _)
    fun h0 ↦ hne (by rw [sub_eq_zero.mp (blockMaxNorm_eq_zero_iff.mp h0.symm), hxStar.eq])
  let β : ℝ := blockMaxNorm (x - xStar)
  let yi := (mixOp W x) i - α • gradient (f i) (x i)
  let yStar := (mixOp W xStar) i - α • gradient (f i) (xStar i)
  have hfirm := TauCeti.norm_proximalMap_sub_sq_add_norm_sub_sq_le
    (hp.h_proper i) (hp.h_convex i) (hp.h_lsc i) (Real.toNNReal_pos.mpr hα'.1) yi yStar
  rw [← proxDgdOp_apply hp.h_proper hp.h_lsc hp.h_convex W hα'.1 f x i,
    ← proxDgdOp_apply hp.h_proper hp.h_lsc hp.h_convex W hα'.1 f xStar i, hxStar.eq] at hfirm
  have hy_sub := proxDgdOp_sub_arg_eq hW α f x xStar i
  have hjensen : ‖yi - yStar‖ ^ 2 ≤ ∑ j : Fin n, W i j * ‖coordDiffVec W α f x xStar i j‖ ^ 2 :=
    hy_sub ▸ norm_sum_smul_sq_le _ (hW.nonneg i) (hW.row_sum i)
  have hv_le := norm_coordDiffVec_le hW hp hα hpos.le (norm_node_le_blockMaxNorm (x - xStar)) i
  have hsum_le : ∑ j : Fin n, W i j * ‖coordDiffVec W α f x xStar i j‖ ^ 2 ≤ β ^ 2 :=
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) hpos.le).mpr (hv_le j)) (hW.nonneg i j)).trans_eq
      (by rw [← Finset.sum_mul, hW.row_sum i, one_mul])
  have hTi_sq : ‖proxDgdOp W α f h x i - xStar i‖ ^ 2 = β ^ 2 := congrArg (· ^ 2) heq
  have hfirm0 : (yi - proxDgdOp W α f h x i) - (yStar - xStar i) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  have hnorm_sq : ‖yi - yStar‖ ^ 2 = β ^ 2 := le_antisymm (hjensen.trans hsum_le)
    (by linarith [sq_nonneg ‖(yi - proxDgdOp W α f h x i) - (yStar - xStar i)‖])
  have hy_norm_eq : ‖∑ j : Fin n, W i j • coordDiffVec W α f x xStar i j‖ = β :=
    hy_sub ▸ (sq_eq_sq₀ (norm_nonneg _) hpos.le).mp hnorm_sq
  have hvi_eq_beta : ‖coordDiffVec W α f x xStar i i‖ ^ 2 = β ^ 2 := by
    by_contra hneq
    have hlt := (Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) hpos.le).mpr (hv_le j)) (hW.nonneg i j))
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (lt_of_le_of_ne
        ((sq_le_sq₀ (norm_nonneg _) hpos.le).mpr (hv_le i)) hneq) (hW.diag_pos i)⟩).trans_eq
      (by rw [← Finset.sum_mul, hW.row_sum i, one_mul] : ∑ j : Fin n, W i j * β ^ 2 = β ^ 2)
    linarith
  have hgrad_eq : gradient (f i) (x i) = gradient (f i) (xStar i) := by
    have hsub_in := norm_sub_smul_grad_sq_le_sub_inner hW hp hα i (x i) (xStar i)
    rw [← coordDiffVec_self W α f x xStar i, hvi_eq_beta] at hsub_in
    have hin_le := nonpos_of_mul_nonpos_right ((le_sub_comm.mp hsub_in).trans (sub_nonpos.mpr
      ((sq_le_sq₀ (norm_nonneg ((x - xStar) i)) hpos.le).mpr (norm_node_le_blockMaxNorm
        (x - xStar) i)))) (mul_pos (div_pos hα'.1 (hW.diag_pos i))
          (two_sub_alpha_mul_div_pos hW hp.smooth_pos hα i))
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      ((baillon_haddad_of_hasGradientAt (hp.f_convex i) (hp.f_hasGradientAt i)
        (hp.lipschitzWith_grad i) (xStar i) (x i)).trans
        (mul_nonpos_of_nonneg_of_nonpos (hp.smooth_pos i).le hin_le)) (sq_nonneg _))))
  have hdiff : yi - yStar = x i - xStar i := by
    rw [hy_sub]; simp_rw [show ∀ j, W i j • coordDiffVec W α f x xStar i j =
      W i j • (x i - xStar i) from fun j ↦ by
        by_cases hw : 0 < W i j
        · rw [eq_of_nonneg_comb_norm hpos hv_le (hW.nonneg i) (hW.row_sum i) hy_norm_eq
            hw (hW.diag_pos i), coordDiffVec_self, hgrad_eq, sub_self, smul_zero, sub_zero]
        · rw [le_antisymm (not_lt.mp hw) (hW.nonneg i j), zero_smul, zero_smul],
      ← Finset.sum_smul, hW.row_sum i, one_smul]
  exact hne (sub_eq_zero.mp (by rw [show proxDgdOp W α f h x i - x i = (yi - yStar -
    (x i - xStar i)) - ((yi - proxDgdOp W α f h x i) - (yStar - xStar i)) by abel,
    hdiff, hfirm0, sub_self, sub_zero]))

/-- **Theorem 2, Part 1** (`thm:partial`): under `G.Connected`, `AsmOptSolExist`, `AsmProb`,
`AsmPartialAsync`, and `proxDgdStepCond` (without strong convexity), `asyncProxDgdIter` converges
to a fixed point of `proxDgdOp`. -/
theorem exists_fixedPt_tendsto_asyncProxDgdIter_of_partialAsync {n d B D : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} (hG : G.Connected) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) {f : Fin n → LocalSpace d → ℝ}
    {h : Fin n → LocalSpace d → EReal} {L : Fin n → ℝ} (hOpt : AsmOptSolExist W f h)
    (hp : AsmProb f h L) {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ}
    (hPA : AsmPartialAsync G B D K s) {α : ℝ} (hα : proxDgdStepCond W L α) (x₀ : NetState n d) :
    ∃ xStar : NetState n d, proxDgdOp W α f h xStar = xStar ∧
      Filter.Tendsto (asyncProxDgdIter G W α f h K s x₀) Filter.atTop (nhds xStar) := by
  have hα' := proxDgdStepCond_iff.mp hα
  obtain ⟨xStar, hxStar, hlim⟩ := exists_fixedPt_tendsto_proxDgd_of_bertsekas hPA
    (nonempty_fixedPoints_proxDgdOp hW hOpt hα'.1 hp)
    (isClosed_fixedPoints_proxDgdOp W hα'.1 hp) (continuous_proxDgdOp W hα'.1 hp)
    (fun x y hy ↦ proxDgdOp_nonexpansive hW hp hα x hy.eq)
    (proxDgdOp_condC hG hW hp hα) (proxDgdOp_condD hW hp hα) x₀
  exact ⟨xStar, hxStar.eq, hlim⟩

/-- **Theorem 2, Part 2** (`thm:partial`, `(eq:rhodgd)`): adding `AsmStrongConvexity`, the
distance to the fixed point contracts geometrically at rate `ρ ^ (k / (B + D + 1))`. -/
theorem norm_asyncProxDgdIter_sub_le_of_partialAsync {n d B D : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L μ : Fin n → ℝ}
    (hp : AsmProb f h L) (hsc : AsmStrongConvexity f μ) {K : Fin n → Set ℕ}
    {s : Fin n → Fin n → ℕ → ℕ} (hPA : AsmPartialAsync G B D K s) {α : ℝ}
    (hα : proxDgdStepCond W L α) {xStar : NetState n d} (hxStar : proxDgdOp W α f h xStar = xStar)
    (x₀ : NetState n d) (k : ℕ) :
    blockMaxNorm (asyncProxDgdIter G W α f h K s x₀ k - xStar) ≤
      (proxDgdRate W L μ α) ^ (k / (B + D + 1)) * blockMaxNorm (x₀ - xStar) := by
  rw [asyncProxDgdIter_def]
  exact norm_asyncIter_sub_le_pow_div_of_partialAsync hPA.isPartiallyAsynchronous
    (proxDgdOp_block_pseudoContractive hW hp hsc hα) hxStar x₀ k

/-- **Theorem 2, Combined** (`thm:partial`, `(eq:rhodgd)`): under `AsmProb`,
`AsmStrongConvexity`, `AsmPartialAsync`, and `proxDgdStepCond`, `asyncProxDgdIter` converges
to the unique fixed point `xStar` at geometric rate `(proxDgdRate W L μ α) ^ (k / (B + D + 1))`. -/
theorem tendsto_and_norm_asyncProxDgdIter_sub_le_of_partialAsync {n d B D : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L μ : Fin n → ℝ}
    (hp : AsmProb f h L) (hsc : AsmStrongConvexity f μ) {K : Fin n → Set ℕ}
    {s : Fin n → Fin n → ℕ → ℕ} (hPA : AsmPartialAsync G B D K s) {α : ℝ}
    (hα : proxDgdStepCond W L α) (x₀ : NetState n d) :
    ∃ xStar : NetState n d,
      proxDgdOp W α f h xStar = xStar ∧
      (∀ y, proxDgdOp W α f h y = y → y = xStar) ∧
      Filter.Tendsto (asyncProxDgdIter G W α f h K s x₀) Filter.atTop (nhds xStar) ∧
      ∀ k : ℕ, blockMaxNorm (asyncProxDgdIter G W α f h K s x₀ k - xStar) ≤
        (proxDgdRate W L μ α) ^ (k / (B + D + 1)) * blockMaxNorm (x₀ - xStar) := by
  obtain ⟨xStar, hxStar, hxStar_uniq⟩ := existsUnique_fixedPt_proxDgdOp hW hp hsc hα
  obtain ⟨y, hy, _, hlim⟩ :=
    tendsto_asyncProxDgdIter_of_totalAsync hW hp hPA.to_asmTotalAsync hsc hα x₀
  rw [hxStar_uniq y hy] at hlim
  exact ⟨xStar, hxStar, hxStar_uniq, hlim,
    fun k ↦ norm_asyncProxDgdIter_sub_le_of_partialAsync hW hp hsc hPA hα hxStar x₀ k⟩

end Theorem2

/-! ### Theorem 4 (`thm:adapt`) and Realized Epoch Bounds (`eq:mkmupperbound`, `eq:mkbest`) -/

section Theorem4

/-- **Theorem 4** (`thm:adapt`, `arxiv.tex:930–936`): under `AsmProb`, `AsmStrongConvexity`,
`proxDgdStepCond`, and a causal schedule, whenever `delayEpoch G K s m ≤ k`, the error has
contracted by at least `proxDgdRate W L μ α ^ m`. -/
theorem norm_asyncProxDgdIter_sub_le_of_delayEpoch {n d : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) {f : Fin n → LocalSpace d → ℝ}
    {h : Fin n → LocalSpace d → EReal} {L μ : Fin n → ℝ} (hp : AsmProb f h L)
    (hsc : AsmStrongConvexity f μ) {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ}
    (hCausal : Optimization.IsCausalSchedule K (effTimestamp G s)) {α : ℝ}
    (hα : proxDgdStepCond W L α) {xStar : NetState n d} (hxStar : proxDgdOp W α f h xStar = xStar)
    (x₀ : NetState n d) {m k : ℕ} (hk : delayEpoch G K s m ≤ (k : ℕ∞)) :
    blockMaxNorm (asyncProxDgdIter G W α f h K s x₀ k - xStar) ≤
      (proxDgdRate W L μ α) ^ m * blockMaxNorm (x₀ - xStar) := by
  rw [delayEpoch_def] at hk
  rw [asyncProxDgdIter_def, blockMaxNorm_def, blockMaxNorm_def, WithLp.ofLp_sub, WithLp.ofLp_sub]
  exact Optimization.norm_asyncIter_sub_le_pow_of_asyncEpoch_le hCausal
    (proxDgdOp_block_pseudoContractive hW hp hsc hα) (congrArg WithLp.ofLp hxStar)
    (WithLp.ofLp x₀) hk

/-- Delay-adaptive contraction bound expressed in terms of `realizedEpochCount` $m^k$. -/
theorem norm_asyncProxDgdIter_sub_le_realizedEpochCount {n d : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L μ : Fin n → ℝ}
    (hp : AsmProb f h L) (hsc : AsmStrongConvexity f μ) {K : Fin n → Set ℕ}
    {s : Fin n → Fin n → ℕ → ℕ} (hCausal : Optimization.IsCausalSchedule K (effTimestamp G s))
    {α : ℝ} (hα : proxDgdStepCond W L α) {xStar : NetState n d}
    (hxStar : proxDgdOp W α f h xStar = xStar) (x₀ : NetState n d) (k : ℕ) :
    blockMaxNorm (asyncProxDgdIter G W α f h K s x₀ k - xStar) ≤
      (proxDgdRate W L μ α) ^ (realizedEpochCount G K s k) * blockMaxNorm (x₀ - xStar) :=
  norm_asyncProxDgdIter_sub_le_of_delayEpoch hW hp hsc hCausal hα hxStar x₀
    (delayEpoch_realizedEpochCount_le k)

/-- Worst-case lower bound `(eq:mkmupperbound)` on realized epochs: under `(B, D)`-partial
asynchrony, `⌊k / (B + D + 1)⌋ ≤ realizedEpochCount G K s k`. -/
theorem div_le_realizedEpochCount_of_partialAsync {n B D : ℕ} {G : SimpleGraph (Fin n)}
    {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ} (hPA : AsmPartialAsync G B D K s) (k : ℕ) :
    k / (B + D + 1) ≤ realizedEpochCount G K s k :=
  delayEpoch_le_of_le_realizedEpochCount (Nat.div_le_self k (B + D + 1))
    (delayEpoch_def G K s (k / (B + D + 1)) ▸
      (Optimization.asyncEpoch_le_mul_of_isPartiallyAsynchronous
        hPA.isPartiallyAsynchronous (k / (B + D + 1))).trans
        (Nat.cast_le.mpr (Nat.div_mul_le_self k (B + D + 1))))

/-- Best-case epoch upper bound: if after the first `(B + D + 1)` iterations each node updates
at least once per `n`-step cycle with zero delay on adjacent edges, then
`delayEpoch G K s (m + 1) ≤ B + D + 1 + m * n`. -/
theorem bestCase_delayEpoch_le {n B D : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ} (hPA : AsmPartialAsync G B D K s)
    (hCyclic : ∀ r ≥ B + D + 1, ∀ i : Fin n, ∃ ℓ ∈ Finset.Ico r (r + n), ℓ ∈ K i)
    (hZeroDelay : ∀ i j ℓ, B + D + 1 ≤ ℓ → ℓ ∈ K i → G.Adj i j → s i j ℓ = ℓ) (m : ℕ) :
    delayEpoch G K s (m + 1) ≤ ((B + D + 1 + m * n : ℕ) : ℕ∞) := by
  rw [delayEpoch_def]
  induction m with
  | zero =>
    simpa using Optimization.asyncEpoch_le_mul_of_isPartiallyAsynchronous
      hPA.isPartiallyAsynchronous 1
  | succ m ih =>
    have hn_pos := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [Optimization.asyncEpoch_succ]
    refine (add_le_add (csInf_le (OrderBot.bddBelow _)
      (a := ((B + D + 1 + m * n + n - 1 : ℕ) : ℕ∞)) ?_)
      (le_rfl : (1 : ℕ∞) ≤ 1)).trans_eq (by norm_cast; rw [Nat.add_mul, Nat.one_mul]; omega)
    refine ⟨_, rfl, fun s' hs' i ↦ ?_⟩
    obtain ⟨ℓ, hℓIco, hℓK⟩ := hCyclic (B + D + 1 + m * n) (by omega) i
    rw [Finset.mem_Ico] at hℓIco; have hℓs' : ℓ ≤ s' := by omega
    refine ⟨⟨ℓ, hℓs', hℓK⟩, fun j ↦ ?_⟩
    have hLA_mem := Optimization.lastActive_mem ⟨ℓ, hℓs', hℓK⟩
    have hLA_ge := hℓIco.1.trans (Optimization.le_lastActive hℓs' hℓK)
    have heff : effTimestamp G s i j (Optimization.lastActive K i s') =
        Optimization.lastActive K i s' := by
      by_cases hadj : G.Adj i j
      · rw [effTimestamp_of_adj G s hadj]; exact hZeroDelay i j _ (by omega) hLA_mem hadj
      · by_cases hij : i = j
        · subst hij; rw [effTimestamp_self, hPA.s_self i _ hLA_mem]
        · exact effTimestamp_of_not_adj_ne G s hadj hij _
    rw [heff]; exact ih.trans (Nat.cast_le.mpr hLA_ge)

private lemma bestCase_succ_le_realizedEpochCount {n B D : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ}
    (hPA : AsmPartialAsync G B D K s)
    (hCyclic : ∀ r ≥ B + D + 1, ∀ i : Fin n, ∃ ℓ ∈ Finset.Ico r (r + n), ℓ ∈ K i)
    (hZeroDelay : ∀ i j ℓ, B + D + 1 ≤ ℓ → ℓ ∈ K i → G.Adj i j → s i j ℓ = ℓ)
    {k : ℕ} (hge : B + D + 1 ≤ k) : (k - (B + D + 1)) / n + 1 ≤ realizedEpochCount G K s k := by
  have hn_pos := Nat.pos_of_ne_zero (NeZero.ne n)
  have hq := Nat.div_le_self (k - (B + D + 1)) n
  have hmul := Nat.div_mul_le_self (k - (B + D + 1)) n
  exact delayEpoch_le_of_le_realizedEpochCount (by omega)
    ((bestCase_delayEpoch_le hPA hCyclic hZeroDelay ((k - (B + D + 1)) / n)).trans
      (Nat.cast_le.mpr (by omega)))

/-- Best-case realized epoch bound `(eq:mkbest)` in `ℕ`: under a cyclic zero-delay schedule
after iteration `B + D + 1`, `(k - (B + D + 1)) / n ≤ realizedEpochCount G K s k`. -/
theorem bestCase_realizedEpochCount_ge {n B D : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ} (hPA : AsmPartialAsync G B D K s)
    (hCyclic : ∀ r ≥ B + D + 1, ∀ i : Fin n, ∃ ℓ ∈ Finset.Ico r (r + n), ℓ ∈ K i)
    (hZeroDelay : ∀ i j ℓ, B + D + 1 ≤ ℓ → ℓ ∈ K i → G.Adj i j → s i j ℓ = ℓ) (k : ℕ) :
    (k - (B + D + 1)) / n ≤ realizedEpochCount G K s k := by
  rcases lt_or_ge k (B + D + 1) with hlt | hge
  · rw [Nat.sub_eq_zero_of_le hlt.le, Nat.zero_div]; exact Nat.zero_le _
  · exact Nat.le_of_succ_le (bestCase_succ_le_realizedEpochCount hPA hCyclic hZeroDelay hge)

/-- Real-valued form of `(eq:mkbest)`:
`((k : ℝ) - (B + D + 1 : ℝ)) / n ≤ (realizedEpochCount G K s k : ℝ)` for all `k : ℕ`. -/
theorem bestCase_realizedEpochCount_ge_real {n B D : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ} (hPA : AsmPartialAsync G B D K s)
    (hCyclic : ∀ r ≥ B + D + 1, ∀ i : Fin n, ∃ ℓ ∈ Finset.Ico r (r + n), ℓ ∈ K i)
    (hZeroDelay : ∀ i j ℓ, B + D + 1 ≤ ℓ → ℓ ∈ K i → G.Adj i j → s i j ℓ = ℓ) (k : ℕ) :
    ((k : ℝ) - ((B + D + 1 : ℕ) : ℝ)) / (n : ℝ) ≤ (realizedEpochCount G K s k : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))]
  rcases lt_or_ge k (B + D + 1) with hlt | hge
  · have : (k : ℝ) < ((B + D + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    nlinarith [Nat.cast_nonneg (α := ℝ) (realizedEpochCount G K s k)]
  · have hlt := (mul_comm n _).symm ▸
      Nat.lt_mul_div_succ (k - (B + D + 1)) (Nat.pos_of_ne_zero (NeZero.ne n))
    have hk_le := lt_of_lt_of_le hlt
      (Nat.mul_le_mul_right n (bestCase_succ_le_realizedEpochCount hPA hCyclic hZeroDelay hge))
    have hk_real : (k : ℝ) ≤ ((B + D + 1 : ℕ) : ℝ) + (realizedEpochCount G K s k : ℝ) * n := by
      exact_mod_cast (by omega : k ≤ (B + D + 1) + realizedEpochCount G K s k * n)
    linarith

/-- **Theorem 4** (`thm:adapt`, with fixed-point existence, `arxiv.tex:930–936`): under
`AsmProb`, `AsmStrongConvexity`, `proxDgdStepCond`, and a causal schedule, the unique fixed
point `xStar` of `proxDgdOp` satisfies `‖x^k - x^⋆‖_∞^b ≤ ρ^m ‖x^0 - x^⋆‖_∞^b` whenever
`delayEpoch G K s m ≤ k`. -/
theorem exists_fixedPt_norm_asyncProxDgdIter_sub_le_of_delayEpoch {n d : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L μ : Fin n → ℝ}
    (hp : AsmProb f h L) (hsc : AsmStrongConvexity f μ) {K : Fin n → Set ℕ}
    {s : Fin n → Fin n → ℕ → ℕ} (hCausal : Optimization.IsCausalSchedule K (effTimestamp G s))
    {α : ℝ} (hα : proxDgdStepCond W L α) (x₀ : NetState n d) :
    ∃ xStar : NetState n d,
      proxDgdOp W α f h xStar = xStar ∧
      (∀ y, proxDgdOp W α f h y = y → y = xStar) ∧
      ∀ m k : ℕ, delayEpoch G K s m ≤ (k : ℕ∞) →
        blockMaxNorm (asyncProxDgdIter G W α f h K s x₀ k - xStar) ≤
          (proxDgdRate W L μ α) ^ m * blockMaxNorm (x₀ - xStar) := by
  obtain ⟨xStar, hxStar, hxStar_uniq⟩ := existsUnique_fixedPt_proxDgdOp hW hp hsc hα
  exact ⟨xStar, hxStar, hxStar_uniq,
    fun m k hk ↦ norm_asyncProxDgdIter_sub_le_of_delayEpoch hW hp hsc hCausal hα hxStar x₀ hk⟩

/-- Under a causal schedule with `NeZero n`, each delay epoch precedes its successor:
`delayEpoch G K s m ≤ delayEpoch G K s (m + 1)`. -/
theorem delayEpoch_le_succ_of_causal {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ}
    (hCausal : Optimization.IsCausalSchedule K (effTimestamp G s)) (m : ℕ) :
    delayEpoch G K s m ≤ delayEpoch G K s (m + 1) := by
  rw [delayEpoch_def, delayEpoch_def, Optimization.asyncEpoch_succ]
  refine le_add_of_le_left (le_sInf ?_)
  rintro q ⟨k₀, rfl, hk₀⟩
  obtain ⟨hAct, hEp⟩ := hk₀ k₀ le_rfl 0
  have hLA_mem : Optimization.lastActive K 0 k₀ ∈ K 0 := Optimization.lastActive_mem hAct
  have hLA_le : Optimization.lastActive K 0 k₀ ≤ k₀ := Optimization.lastActive_le K 0 k₀
  have hc := (Optimization.isCausalSchedule_iff.mp hCausal) 0 0 _ hLA_mem
  exact (hEp 0).trans (Nat.cast_le.mpr (hc.trans hLA_le))

/-- Under a causal schedule with `NeZero n`, the delay epoch sequence `delayEpoch G K s` is
monotone. -/
theorem monotone_delayEpoch_of_causal {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ}
    (hCausal : Optimization.IsCausalSchedule K (effTimestamp G s)) :
    Monotone (delayEpoch G K s) :=
  monotone_nat_of_le_succ (delayEpoch_le_succ_of_causal hCausal)

/-- Existential form of the sharp repaired interval shrinkage bound for
`\eqref{eq:shrink_error_adapt}` (`arxiv.tex:879, 931`): when `delayEpoch G K s m = k_m` and
`delayEpoch G K s (m + 1) ≤ k`, there exists `t ∈ Finset.Icc k_m k` such that
`‖x^k - x^⋆‖_∞^b ≤ ρ ‖x^t - x^⋆‖_∞^b`. -/
theorem exists_mem_Icc_norm_asyncProxDgdIter_sub_le_delayEpoch {n d : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L μ : Fin n → ℝ}
    (hp : AsmProb f h L) (hsc : AsmStrongConvexity f μ) {K : Fin n → Set ℕ}
    {s : Fin n → Fin n → ℕ → ℕ} (hCausal : Optimization.IsCausalSchedule K (effTimestamp G s))
    {α : ℝ} (hα : proxDgdStepCond W L α) {xStar : NetState n d}
    (hxStar : proxDgdOp W α f h xStar = xStar) (x₀ : NetState n d) {m k_m k : ℕ}
    (hkm : delayEpoch G K s m = (k_m : ℕ∞)) (hk : delayEpoch G K s (m + 1) ≤ (k : ℕ∞)) :
    ∃ t ∈ Finset.Icc k_m k,
      blockMaxNorm (asyncProxDgdIter G W α f h K s x₀ k - xStar) ≤
        proxDgdRate W L μ α * blockMaxNorm (asyncProxDgdIter G W α f h K s x₀ t - xStar) := by
  let S : Set ℕ∞ := {(q : ℕ∞) | ∃ k₀ : ℕ, q = k₀ ∧
    ∀ r ≥ k₀, ∀ i, (∃ ℓ ≤ r, ℓ ∈ K i) ∧
      ∀ j, Optimization.asyncEpoch K (effTimestamp G s) m ≤
        (effTimestamp G s i j (Optimization.lastActive K i r) : ℕ∞)}
  rw [delayEpoch_def, Optimization.asyncEpoch_succ] at hk
  change sInf S + 1 ≤ (k : ℕ∞) at hk
  have hSne : S.Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty.mp hEmpty, sInf_empty, top_add] at hk
    simp at hk
  obtain ⟨k₀, hk₀eq, hk₀spec⟩ := csInf_mem hSne
  rw [hk₀eq] at hk
  have hk₀le : k₀ + 1 ≤ k := by exact_mod_cast hk
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have hrk₀ : k₀ ≤ r := by omega
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Fin n ↦ ‖(asyncProxDgdIter G W α f h K s x₀ (r + 1) - xStar) i‖)
  obtain ⟨hAct, hEpoch⟩ := hk₀spec r hrk₀ i₀
  let T' : (Fin n → LocalSpace d) → (Fin n → LocalSpace d) :=
    fun u ↦ WithLp.ofLp (proxDgdOp W α f h (WithLp.toLp 2 u))
  let z : Fin n → LocalSpace d := fun j ↦
    Optimization.asyncIter T' K (effTimestamp G s) (WithLp.ofLp x₀)
      (effTimestamp G s i₀ j (Optimization.lastActive K i₀ r)) j
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin n ↦ ‖(WithLp.toLp 2 z - xStar) j‖)
  let t : ℕ := effTimestamp G s i₀ j₀ (Optimization.lastActive K i₀ r)
  have ht_ge : k_m ≤ t := by
    have hEp_le := hEpoch j₀
    rw [← delayEpoch_def, hkm] at hEp_le
    exact Nat.cast_le.mp hEp_le
  have ht_le : t ≤ r + 1 := by
    have hLA_mem := Optimization.lastActive_mem hAct
    have hc := (Optimization.isCausalSchedule_iff.mp hCausal) i₀ j₀ _ hLA_mem
    exact hc.trans ((Optimization.lastActive_le K i₀ r).trans (Nat.le_succ r))
  refine ⟨t, Finset.mem_Icc.mpr ⟨ht_ge, ht_le⟩, ?_⟩
  have hT := (Optimization.isBlockPseudoContractive_iff.mp
    (proxDgdOp_block_pseudoContractive hW hp hsc hα)).2.2 z (WithLp.ofLp xStar)
    (congrArg WithLp.ofLp hxStar)
  have hblock_k : blockMaxNorm (asyncProxDgdIter G W α f h K s x₀ (r + 1) - xStar) =
      ‖T' z i₀ - xStar i₀‖ := by
    rw [blockMaxNorm_eq_sup', hi₀]
    change ‖asyncProxDgdIter G W α f h K s x₀ (r + 1) i₀ - xStar i₀‖ = _
    rw [asyncProxDgdIter_def]
    change ‖Optimization.asyncIter T' K (effTimestamp G s) (WithLp.ofLp x₀) (r + 1) i₀ -
      xStar i₀‖ = _
    rw [Optimization.asyncIter_succ_apply_eq_lastActive T' hCausal (WithLp.ofLp x₀) hAct]
  have hnorm_z : ‖z - WithLp.ofLp xStar‖ = ‖(WithLp.toLp 2 z - xStar) j₀‖ := by
    have hsub : z - WithLp.ofLp xStar = WithLp.ofLp (WithLp.toLp 2 z - xStar) := rfl
    rw [hsub, ← blockMaxNorm_def, blockMaxNorm_eq_sup', hj₀]
  have hz_le : ‖(WithLp.toLp 2 z - xStar) j₀‖ ≤
      blockMaxNorm (asyncProxDgdIter G W α f h K s x₀ t - xStar) := by
    have hzj : z j₀ = asyncProxDgdIter G W α f h K s x₀ t j₀ := by rw [asyncProxDgdIter_def]
    change ‖z j₀ - xStar j₀‖ ≤ _
    rw [hzj]
    exact norm_node_le_blockMaxNorm (asyncProxDgdIter G W α f h K s x₀ t - xStar) j₀
  calc blockMaxNorm (asyncProxDgdIter G W α f h K s x₀ (r + 1) - xStar)
      = ‖T' z i₀ - xStar i₀‖ := hblock_k
    _ ≤ ‖T' z - WithLp.ofLp xStar‖ := norm_le_pi_norm (T' z - WithLp.ofLp xStar) i₀
    _ ≤ proxDgdRate W L μ α * ‖z - WithLp.ofLp xStar‖ := hT
    _ = proxDgdRate W L μ α * ‖(WithLp.toLp 2 z - xStar) j₀‖ := by rw [hnorm_z]
    _ ≤ proxDgdRate W L μ α * blockMaxNorm (asyncProxDgdIter G W α f h K s x₀ t - xStar) :=
        mul_le_mul_of_nonneg_left hz_le (proxDgdRate_nonneg W L μ α)

/-- Sharp repaired form of `\eqref{eq:shrink_error_adapt}` (`arxiv.tex:879, 931`): whenever
`delayEpoch G K s m = k_m` and `delayEpoch G K s (m + 1) ≤ k`, the error at iteration `k` is at
most `ρ` times the maximum error over the epoch interval `Finset.Icc k_m k`. -/
theorem norm_asyncProxDgdIter_sub_le_sup_delayEpoch {n d : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L μ : Fin n → ℝ}
    (hp : AsmProb f h L) (hsc : AsmStrongConvexity f μ) {K : Fin n → Set ℕ}
    {s : Fin n → Fin n → ℕ → ℕ} (hCausal : Optimization.IsCausalSchedule K (effTimestamp G s))
    {α : ℝ} (hα : proxDgdStepCond W L α) {xStar : NetState n d}
    (hxStar : proxDgdOp W α f h xStar = xStar) (x₀ : NetState n d) {m k_m k : ℕ}
    (hkm : delayEpoch G K s m = (k_m : ℕ∞)) (hk : delayEpoch G K s (m + 1) ≤ (k : ℕ∞)) :
    blockMaxNorm (asyncProxDgdIter G W α f h K s x₀ k - xStar) ≤
      proxDgdRate W L μ α *
        (Finset.Icc k_m k).sup'
          (Finset.nonempty_Icc.mpr
            (Nat.cast_le.mp (hkm ▸ (delayEpoch_le_succ_of_causal hCausal m).trans hk)))
          (fun t ↦ blockMaxNorm (asyncProxDgdIter G W α f h K s x₀ t - xStar)) := by
  obtain ⟨t, ht, hle⟩ :=
    exists_mem_Icc_norm_asyncProxDgdIter_sub_le_delayEpoch hW hp hsc hCausal hα hxStar x₀ hkm hk
  exact hle.trans (mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun u ↦ blockMaxNorm (asyncProxDgdIter G W α f h K s x₀ u - xStar)) ht)
    (proxDgdRate_nonneg W L μ α))

/-- Special case `m = 0` of `\eqref{eq:shrink_error_adapt}` (`arxiv.tex:879, 931`): when
`delayEpoch G K s 1 ≤ k`, `‖x^k - x^⋆‖_∞^b ≤ ρ ‖x^0 - x^⋆‖_∞^b` holds literally (whereas for
`m ≥ 1` the interval maximum in `norm_asyncProxDgdIter_sub_le_sup_delayEpoch` is required). -/
theorem norm_asyncProxDgdIter_sub_le_zero_of_delayEpoch_one {n d : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal} {L μ : Fin n → ℝ}
    (hp : AsmProb f h L) (hsc : AsmStrongConvexity f μ) {K : Fin n → Set ℕ}
    {s : Fin n → Fin n → ℕ → ℕ} (hCausal : Optimization.IsCausalSchedule K (effTimestamp G s))
    {α : ℝ} (hα : proxDgdStepCond W L α) {xStar : NetState n d}
    (hxStar : proxDgdOp W α f h xStar = xStar) (x₀ : NetState n d) {k : ℕ}
    (hk : delayEpoch G K s 1 ≤ (k : ℕ∞)) :
    blockMaxNorm (asyncProxDgdIter G W α f h K s x₀ k - xStar) ≤
      proxDgdRate W L μ α * blockMaxNorm (x₀ - xStar) := by
  simpa only [pow_one] using
    norm_asyncProxDgdIter_sub_le_of_delayEpoch hW hp hsc hCausal hα hxStar x₀ (m := 1) hk

end Theorem4

end Papers.arxiv_2312_06508
