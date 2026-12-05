module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krieg, Peter Kritzer, "Homogeneous
   algorithms and solvable problems on cones", arXiv:2311.15767,
   https://arxiv.org/abs/2311.15767, DOI: https://doi.org/10.1016/j.jco.2024.101840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15767.HomogeneousSpline

/-!
# Non-Adaptive Information, Homogeneous Optimality, and Error Notions

Formalization of the remaining Section 2 results (`lem:non-ada`, `thm:main`, the full-space
homogeneity bound, and `cor:error-notions`) and the Section 4 ball-scaling complexity lemma from
David Krieg and Peter Kritzer, *Homogeneous algorithms and solvable problems on cones*
(`arXiv:2311.15767`).

## Main declarations

* `Papers.«arxiv-2311.15767».nonempty_infoMapping_of_nonempty`,
  `Papers.«arxiv-2311.15767».nonempty_infoMapping_zero`: nonemptiness helpers for `InfoMapping`.
* `Papers.«arxiv-2311.15767».lem_non_ada_of_alg`, `Papers.«arxiv-2311.15767».lem_non_ada_add`,
  `Papers.«arxiv-2311.15767».lem_non_ada_of_pos`,
  `Papers.«arxiv-2311.15767».lem_non_ada_literal_counterexample`: Lemma 1 (`lem:non-ada`), its
  sharp repairs, and the counterexample when `minErr = 0` is unattained.
* `Papers.«arxiv-2311.15767».exists_homNonAdap_alg_of_err_le`,
  `Papers.«arxiv-2311.15767».thm_main`, `Papers.«arxiv-2311.15767».thm_main_pos`: Theorem 1
  (`thm:main`) and explicit algorithm extraction bounds.
* `Papers.«arxiv-2311.15767».isLinearProblem_closedBall`,
  `Papers.«arxiv-2311.15767».relErr_eq_worstCaseErr_of_isPosHomogeneous`,
  `Papers.«arxiv-2311.15767».norm_sub_le_worstCaseErr_mul_norm`,
  `Papers.«arxiv-2311.15767».relErr_zero_truncation_le`,
  `Papers.«arxiv-2311.15767».cor_error_notions`: full-space error bound and Corollary 1
  (`cor:error-notions`).
* `Papers.«arxiv-2311.15767».infoComp_closedBall_scale`,
  `Papers.«arxiv-2311.15767».infoComp_closedBall_two_mul_scale`: ball-scaling complexity bounds.

## Source correspondence

* `Krieg_Kritzer_Accepted_Manuscript_2024.tex` (`arXiv:2311.15767`):
  - Section 1.2 (`L305-312`, `L352-356`): `thm_main`, `norm_sub_le_worstCaseErr_mul_norm`.
  - Section 2 (`L632-678`, `L731-779`): `lem_non_ada_*`, `thm_main`, `thm_main_pos`,
    `relErr_eq_worstCaseErr_of_isPosHomogeneous`, `relErr_zero_truncation_le`, `cor_error_notions`.
  - Section 4 (`L1088`): `infoComp_closedBall_scale`, `infoComp_closedBall_two_mul_scale`.

## Formalization notes

* Lemma 1 (`lem:non-ada`, `Krieg_Kritzer_Accepted_Manuscript_2024.tex:632-638`, `arXiv:2311.15767`):
  The multiplicative bound `diam(N) ≤ (2 + δ) * inf err(A_n)` fails literally when the infimal
  error is `0` and unattained (`lem_non_ada_literal_counterexample`), and its proof tacitly
  assumes `𝒜_n` is nonempty (`Nonempty (InfoMapping n 𝕂 ℱ Λ)`). Sharp repairs are proved in
  `lem_non_ada_of_alg`, `lem_non_ada_add`, and `lem_non_ada_of_pos`; Theorem 1 (`thm_main`) holds
  unconditionally.
-/

public section

namespace Papers.arxiv_2311_15767

noncomputable section

open scoped ENNReal

/-! ### 1. Non-Adaptivity of Information (`lem:non-ada`) -/

section NonAdaptive

/-- If `Λ` is nonempty, then `InfoMapping n 𝕂 ℱ Λ` is nonempty for all `n`. -/
theorem nonempty_infoMapping_of_nonempty {𝕂 ℱ : Type*} {n : ℕ} {Λ : Set (ℱ → 𝕂)}
    (hΛ : Λ.Nonempty) : Nonempty (InfoMapping n 𝕂 ℱ Λ) :=
  let ⟨L, hL⟩ := hΛ
  ⟨InfoMapping.nonAdaptive (fun _ ↦ L) (fun _ ↦ hL)⟩

/-- For `n = 0`, `InfoMapping 0 𝕂 ℱ Λ` is always nonempty. -/
theorem nonempty_infoMapping_zero {𝕂 ℱ : Type*} {Λ : Set (ℱ → 𝕂)} :
    Nonempty (InfoMapping 0 𝕂 ℱ Λ) :=
  ⟨InfoMapping.nonAdaptive Fin.elim0 (fun j ↦ j.elim0)⟩

private lemma exists_nonAdaptive_infoMapping_of_nonempty {𝕂 ℱ : Type*} [Zero 𝕂] {n : ℕ}
    {Λ : Set (ℱ → 𝕂)} (hN : Nonempty (InfoMapping n 𝕂 ℱ Λ)) :
    ∃ N : InfoMapping n 𝕂 ℱ Λ, N.IsNonAdaptive :=
  let ⟨N₀⟩ := hN
  let L := fun j ↦ N₀.selector j (fun _ ↦ 0)
  ⟨InfoMapping.nonAdaptive L (fun j ↦ N₀.mem_pool j _), InfoMapping.isNonAdaptive_nonAdaptive L _⟩

private lemma infoMapping_eval_eq_eval_zero_of_selector_zero {𝕂 ℱ : Type*} [RCLike 𝕂]
    [AddCommGroup ℱ] [Module 𝕂 ℱ] {n : ℕ} {Λ : Set (ℱ → 𝕂)}
    (hΛ : ∀ L ∈ Λ, IsLinearMap 𝕂 L) (N : InfoMapping n 𝕂 ℱ Λ) {x : ℱ}
    (hx : ∀ j : Fin n,
      N.selector j (fun i : Fin j.1 ↦ N.eval 0 ⟨i.1, i.2.trans j.2⟩) x = 0) :
    N.eval x = N.eval 0 := by
  have hcoord : ∀ m : ℕ, ∀ j : Fin n, j.1 = m → N.eval x j = N.eval 0 j := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro j hj
        have hprev : (fun i : Fin j.1 ↦ N.eval x ⟨i.1, i.2.trans j.2⟩) =
            (fun i : Fin j.1 ↦ N.eval 0 ⟨i.1, i.2.trans j.2⟩) :=
          funext fun i ↦ ih i.1 (hj ▸ i.2) ⟨i.1, i.2.trans j.2⟩ rfl
        rw [N.eval_apply x j, N.eval_apply 0 j, hprev, hx j]
        exact (hΛ _ (N.mem_pool j _)).map_zero.symm
  exact funext fun j ↦ hcoord j.1 j rfl

/-- Algorithm-level Lemma 1 (`lem:non-ada`): for any adaptive algorithm `A` on a linear problem,
freezing its measurement choices along `0` yields a non-adaptive information mapping `N` with
`diamInfo N.eval S F ≤ 2 * worstCaseErr A.eval S F`. -/
theorem lem_non_ada_of_alg {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)} (hP : IsLinearProblem 𝕂 S F Λ)
    {n : ℕ} (A : Alg n 𝕂 ℱ 𝒢 Λ) :
    ∃ N : InfoMapping n 𝕂 ℱ Λ,
      N.IsNonAdaptive ∧ diamInfo N.eval S F ≤ 2 * worstCaseErr A.eval S F := by
  let L : Fin n → (ℱ → 𝕂) :=
    fun j ↦ A.info.selector j (fun i : Fin j.1 ↦ A.info.eval 0 ⟨i.1, i.2.trans j.2⟩)
  let N : InfoMapping n 𝕂 ℱ Λ := InfoMapping.nonAdaptive L (fun j ↦ A.info.mem_pool j _)
  refine ⟨N, InfoMapping.isNonAdaptive_nonAdaptive L _, ?_⟩
  rw [diamInfo_eq_iSup_pairs]
  refine iSup₂_le fun f hf ↦ iSup₂_le fun g hg ↦ iSup_le fun hNfg ↦ ?_
  let h : ℱ := ((1 / 2 : ℝ) : 𝕂) • (f - g)
  have hhF : h ∈ F := hP.midpoint_sub_mem hf hg
  have hnegF : -h ∈ F := hP.neg_mem hhF
  have hLh : ∀ j : Fin n, L j h = 0 := fun j ↦ by
    have hlin := hP.linear_meas (L j) (A.info.mem_pool j _)
    have hfgj : L j f = L j g := by
      simpa [N, InfoMapping.nonAdaptive_eval] using congr_fun hNfg j
    change L j (((1 / 2 : ℝ) : 𝕂) • (f - g)) = 0
    rw [hlin.map_smul, sub_eq_add_neg, hlin.map_add, hlin.map_neg, hfgj, add_neg_cancel, smul_zero]
  have hLnegh : ∀ j : Fin n, L j (-h) = 0 := fun j ↦ by
    rw [(hP.linear_meas (L j) (A.info.mem_pool j _)).map_neg, hLh j, neg_zero]
  have hAeq : A.eval h = A.eval (-h) := by
    simp only [Alg.eval_apply,
      infoMapping_eval_eq_eval_zero_of_selector_zero hP.linear_meas A.info hLh,
      infoMapping_eval_eq_eval_zero_of_selector_zero hP.linear_meas A.info hLnegh]
  have hSdiff : S f - S g = (S h - A.eval h) - (S (-h) - A.eval (-h)) := by
    have hSh : S h = ((1 / 2 : ℝ) : 𝕂) • (S f - S g) := by
      change S (((1 / 2 : ℝ) : 𝕂) • (f - g)) = ((1 / 2 : ℝ) : 𝕂) • (S f - S g)
      rw [hP.linear_sol.map_smul, sub_eq_add_neg, hP.linear_sol.map_add,
        hP.linear_sol.map_neg, ← sub_eq_add_neg]
    rw [hAeq, sub_sub_sub_cancel_right, hP.linear_sol.map_neg, sub_neg_eq_add, hSh, ← add_smul,
      ← RCLike.ofReal_add]
    norm_num
  have hnorm_le : ‖S f - S g‖ ≤ ‖S h - A.eval h‖ + ‖S (-h) - A.eval (-h)‖ := by
    rw [hSdiff]; exact norm_sub_le _ _
  have henorm : (‖S f - S g‖₊ : ℝ≥0∞) ≤
      (‖S h - A.eval h‖₊ : ℝ≥0∞) + (‖S (-h) - A.eval (-h)‖₊ : ℝ≥0∞) := by
    rw [ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq, coe_nnNorm,
      coe_nnNorm, coe_nnNorm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hnorm_le
  rw [two_mul]
  exact henorm.trans (add_le_add (by rw [worstCaseErr_def]; exact le_iSup₂_of_le h hhF le_rfl)
    (by rw [worstCaseErr_def]; exact le_iSup₂_of_le (-h) hnegF le_rfl))

/-- Sharp additive repair of Lemma 1 (`lem:non-ada`): for any `δ > 0`, there exists a non-adaptive
`N` with `diamInfo N.eval S F ≤ 2 * minErr n S F Λ + ENNReal.ofReal δ`. -/
theorem lem_non_ada_add {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)} (hP : IsLinearProblem 𝕂 S F Λ)
    {n : ℕ} (hN : Nonempty (InfoMapping n 𝕂 ℱ Λ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : InfoMapping n 𝕂 ℱ Λ,
      N.IsNonAdaptive ∧ diamInfo N.eval S F ≤ 2 * minErr n S F Λ + ENNReal.ofReal δ := by
  by_cases hm : minErr n S F Λ = ⊤
  · obtain ⟨N, hNa⟩ := exists_nonAdaptive_infoMapping_of_nonempty hN
    exact ⟨N, hNa, by simp [hm]⟩
  · have hlt : minErr n S F Λ < minErr n S F Λ + ENNReal.ofReal (δ / 2) :=
      ENNReal.lt_add_right hm (ENNReal.ofReal_pos.mpr (half_pos hδ)).ne'
    rw [minErr_def] at hlt
    obtain ⟨A, hA⟩ := iInf_lt_iff.mp hlt
    obtain ⟨N, hNa, hdiam⟩ := lem_non_ada_of_alg hP A
    refine ⟨N, hNa, hdiam.trans ?_⟩
    calc 2 * worstCaseErr A.eval S F
        ≤ 2 * (minErr n S F Λ + ENNReal.ofReal (δ / 2)) :=
          mul_le_mul_of_nonneg_left hA.le zero_le
      _ = 2 * minErr n S F Λ + ENNReal.ofReal δ := by
          rw [mul_add, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
          ring_nf

/-- Sharp multiplicative repair of Lemma 1 (`lem:non-ada`) under `0 < minErr n S F Λ`: for any
`δ > 0`, there exists a non-adaptive `N` with
`diamInfo N.eval S F ≤ ENNReal.ofReal (2 + δ) * minErr n S F Λ`. -/
theorem lem_non_ada_of_pos {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)} (hP : IsLinearProblem 𝕂 S F Λ)
    {n : ℕ} (hN : Nonempty (InfoMapping n 𝕂 ℱ Λ))
    (hm_pos : 0 < minErr n S F Λ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : InfoMapping n 𝕂 ℱ Λ,
      N.IsNonAdaptive ∧ diamInfo N.eval S F ≤ ENNReal.ofReal (2 + δ) * minErr n S F Λ := by
  by_cases hm : minErr n S F Λ = ⊤
  · obtain ⟨N, hNa⟩ := exists_nonAdaptive_infoMapping_of_nonempty hN
    refine ⟨N, hNa, ?_⟩
    rw [hm, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith)).ne']
    exact le_top
  · have hm_pos_r : 0 < (minErr n S F Λ).toReal := ENNReal.toReal_pos hm_pos.ne' hm
    have hm_eq : ENNReal.ofReal (minErr n S F Λ).toReal = minErr n S F Λ := ENNReal.ofReal_toReal hm
    have hlt : minErr n S F Λ < ENNReal.ofReal (1 + δ / 2) * minErr n S F Λ := by
      rw [← hm_eq, ← ENNReal.ofReal_mul (by linarith)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith)
    rw [minErr_def] at hlt
    obtain ⟨A, hA⟩ := iInf_lt_iff.mp hlt
    obtain ⟨N, hNa, hdiam⟩ := lem_non_ada_of_alg hP A
    refine ⟨N, hNa, hdiam.trans ?_⟩
    calc 2 * worstCaseErr A.eval S F
        ≤ 2 * (ENNReal.ofReal (1 + δ / 2) * minErr n S F Λ) :=
          mul_le_mul_of_nonneg_left hA.le zero_le
      _ = ENNReal.ofReal (2 + δ) * minErr n S F Λ := by
          rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
          ring_nf

private lemma balanced_closedBall_zero_one {𝕂 ℱ : Type*} [RCLike 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ] :
    Balanced 𝕂 (Metric.closedBall (0 : ℱ) 1) := by
  intro c hc x ⟨y, hy, hyx⟩
  rw [← hyx, mem_closedBall_zero_iff]
  rw [mem_closedBall_zero_iff] at hy
  simpa only [norm_smul, one_mul] using mul_le_mul hc hy (norm_nonneg y) zero_le_one

/-- Genuine-carrier counterexample showing that the literal statement of Lemma 1 (`lem:non-ada`)
without an additive `+ δ` slack or positivity assumption `0 < minErr` fails when `minErr = 0` is
unattained: taking `ℱ = Fin 2 → ℝ`, `F = closedBall 0 1`, `S x = x 0`, and
`Λ = { x ↦ x 0 + (k + 1)⁻¹ * x 1 | k : ℕ }`, we have `minErr 1 S F Λ = 0` while every
`N : InfoMapping 1 ℝ (Fin 2 → ℝ) Λ` has strictly positive `diamInfo N.eval S F`. -/
theorem lem_non_ada_literal_counterexample :
    let F : Set (Fin 2 → ℝ) := Metric.closedBall 0 1
    let S : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0
    let Λ : Set ((Fin 2 → ℝ) → ℝ) :=
      Set.range fun k : ℕ ↦ fun x ↦ x 0 + (1 / ((k : ℝ) + 1)) * x 1
    IsLinearProblem ℝ S F Λ ∧
      Nonempty (InfoMapping 1 ℝ (Fin 2 → ℝ) Λ) ∧
      minErr (𝒢 := ℝ) 1 S F Λ = 0 ∧
      ∀ δ : ℝ, ∀ N : InfoMapping 1 ℝ (Fin 2 → ℝ) Λ, N.IsNonAdaptive →
        ¬ (diamInfo N.eval S F ≤ ENNReal.ofReal (2 + δ) * minErr (𝒢 := ℝ) 1 S F Λ) := by
  dsimp only
  set F : Set (Fin 2 → ℝ) := Metric.closedBall 0 1
  set S : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0
  set Λ : Set ((Fin 2 → ℝ) → ℝ) :=
    Set.range fun k : ℕ ↦ fun x ↦ x 0 + (1 / ((k : ℝ) + 1)) * x 1
  have hP : IsLinearProblem ℝ S F Λ :=
    { nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      convex := (isRealConvex_iff_convex F).mpr (convex_closedBall 0 1)
      balanced := balanced_closedBall_zero_one
      linear_sol := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
      linear_meas := by
        rintro L ⟨k, rfl⟩
        exact ⟨fun x y ↦ by simp; ring, fun c x ↦ by simp; ring⟩ }
  have hmin0 : minErr (𝒢 := ℝ) 1 S F Λ = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
    rw [zero_add]
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (ε := (ε : ℝ)) hε
    let L : Fin 1 → ((Fin 2 → ℝ) → ℝ) := fun _ x ↦ x 0 + (1 / ((k : ℝ) + 1)) * x 1
    let A : Alg 1 ℝ (Fin 2 → ℝ) ℝ Λ := ⟨InfoMapping.nonAdaptive L (fun _ ↦ ⟨k, rfl⟩), fun y ↦ y 0⟩
    have herrA : worstCaseErr A.eval S F ≤ (ε : ℝ≥0∞) := by
      rw [worstCaseErr_def]
      refine iSup₂_le fun x hx ↦ ?_
      have hx1 : |x 1| ≤ 1 := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm x 1).trans (mem_closedBall_zero_iff.mp hx)
      have hdiff : ‖S x - A.eval x‖ ≤ (ε : ℝ) := by
        have hval : S x - A.eval x = -((1 / ((k : ℝ) + 1)) * x 1) := by
          simp [S, A, Alg.eval_apply, L]
        rw [hval, norm_neg, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by positivity : 0 < 1 / ((k : ℝ) + 1))]
        exact (mul_le_mul_of_nonneg_left hx1 (by positivity)).trans (by linarith)
      simpa [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] using ENNReal.ofReal_le_ofReal hdiff
    exact (iInf_le (fun B : Alg 1 ℝ (Fin 2 → ℝ) ℝ Λ ↦ worstCaseErr B.eval S F) A).trans herrA
  refine ⟨hP, nonempty_infoMapping_of_nonempty ⟨_, ⟨0, rfl⟩⟩, hmin0, fun δ N _ hle ↦ ?_⟩
  rw [hmin0, mul_zero, nonpos_iff_eq_zero] at hle
  obtain ⟨k, hk⟩ := N.mem_pool 0 Fin.elim0
  let f : Fin 2 → ℝ := fun i ↦ if i = 0 then -(1 / ((k : ℝ) + 1)) else 1
  have hfF : f ∈ F := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i
    · change ‖-(1 / ((k : ℝ) + 1))‖ ≤ 1
      rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    · norm_num [f]
  have hNf0 : N.eval f = N.eval 0 := by
    ext j; obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    have h0 : ∀ x : Fin 2 → ℝ,
        (fun i : Fin (0 : Fin 1).1 ↦ N.eval x ⟨i.1, i.2.trans (0 : Fin 1).2⟩) = Fin.elim0 :=
      fun x ↦ funext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim
    rw [N.eval_apply f 0, N.eval_apply 0 0, h0 f, h0 0, ← hk]
    simp [f]
  have hpos : (0 : ℝ≥0∞) < (‖S f - S 0‖₊ : ℝ≥0∞) := by
    have hval : S f - S 0 = -(1 / ((k : ℝ) + 1)) := by simp [S, f]
    exact ENNReal.coe_pos.mpr (nnNorm_pos.mpr (hval.symm ▸ neg_ne_zero.mpr (by positivity)))
  have hdiam_pos : 0 < diamInfo N.eval S F := by
    refine lt_of_lt_of_le hpos ?_
    rw [diamInfo_eq_iSup_pairs]
    exact le_iSup₂_of_le f hfF
      (le_iSup₂_of_le (0 : Fin 2 → ℝ) (Metric.mem_closedBall_self zero_le_one)
        (le_iSup_of_le hNf0 le_rfl))
  exact hdiam_pos.ne' hle

end NonAdaptive

/-! ### 2. Optimality of Homogeneous Non-Adaptive Algorithms (`thm:main`) -/

section MainTheorem

/-- Quantitative version of Theorem 1 (`thm:main`): given any algorithm `A` on a linear problem
over a complete space `𝒢` with `worstCaseErr A.eval S F ≤ ENNReal.ofReal ε`, and any `δ > 0`,
there exists a homogeneous non-adaptive algorithm `A'` with
`worstCaseErr A'.eval S F ≤ ENNReal.ofReal (2 + δ) * ENNReal.ofReal ε`. -/
theorem exists_homNonAdap_alg_of_err_le {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂]
    [AddCommGroup ℱ] [Module 𝕂 ℱ] [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)} (hP : IsLinearProblem 𝕂 S F Λ)
    {n : ℕ} (A : Alg n 𝕂 ℱ 𝒢 Λ) {ε δ : ℝ}
    (hA : worstCaseErr A.eval S F ≤ ENNReal.ofReal ε) (hδ : 0 < δ) :
    ∃ A' : Alg n 𝕂 ℱ 𝒢 Λ,
      A'.IsNonAdaptiveHom ∧
        worstCaseErr A'.eval S F ≤ ENNReal.ofReal (2 + δ) * ENNReal.ofReal ε := by
  obtain ⟨N, hN, hdiam⟩ := lem_non_ada_of_alg hP A
  have hS_hom : IsHomogeneous 𝕂 S := fun c f ↦ hP.linear_sol.map_smul c f
  have hN_hom : IsHomogeneous 𝕂 N.eval :=
    N.isHomogeneous_of_nonAdaptive hN fun L hL c f ↦ (hP.linear_meas L hL).map_smul c f
  obtain ⟨φ, hφ_hom, hφ_diam, _⟩ :=
    prop_main_hom hP.nonempty hP.convex hP.balanced hS_hom hN_hom (half_pos hδ)
  refine ⟨Alg.mk N φ, ⟨hN, hφ_hom.comp hN_hom⟩, ?_⟩
  calc worstCaseErr (Alg.mk N φ).eval S F
      = worstCaseErr (φ ∘ N.eval) S F := rfl
    _ ≤ ENNReal.ofReal (1 + δ / 2) * diamInfo N.eval S F := hφ_diam
    _ ≤ ENNReal.ofReal (1 + δ / 2) * (2 * ENNReal.ofReal ε) :=
        mul_le_mul_of_nonneg_left (hdiam.trans (mul_le_mul_of_nonneg_left hA zero_le)) zero_le
    _ = ENNReal.ofReal (2 + δ) * ENNReal.ofReal ε := by
        rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by linarith)]
        ring_nf

/-- Theorem 1 (`thm:main`): for every linear problem `(S, F, Λ)` with complete target space `𝒢`
and every `n : ℕ`, `minHomNonAdapErr n S F Λ ≤ 2 * minErr n S F Λ`. -/
theorem thm_main {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)} (hP : IsLinearProblem 𝕂 S F Λ) (n : ℕ) :
    minHomNonAdapErr n S F Λ ≤ 2 * minErr n S F Λ := by
  by_cases hm : minErr n S F Λ = ⊤
  · rw [hm, ENNReal.mul_top (by norm_num)]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlt : minErr n S F Λ < minErr n S F Λ + ENNReal.ofReal ((ε : ℝ) / 4) :=
    ENNReal.lt_add_right hm (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [minErr_def] at hlt
  obtain ⟨A, hA⟩ := iInf_lt_iff.mp hlt
  obtain ⟨N, hN, hdiam⟩ := lem_non_ada_of_alg hP A
  have hdiam_le : diamInfo N.eval S F ≤ 2 * minErr n S F Λ + ENNReal.ofReal ((ε : ℝ) / 2) := by
    calc diamInfo N.eval S F ≤ 2 * worstCaseErr A.eval S F := hdiam
      _ ≤ 2 * (minErr n S F Λ + ENNReal.ofReal ((ε : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hA.le zero_le
      _ = 2 * minErr n S F Λ + ENNReal.ofReal ((ε : ℝ) / 2) := by
          rw [mul_add, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
          ring_nf
  have hdiam_ne_top : diamInfo N.eval S F ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hm, ENNReal.ofReal_ne_top⟩) hdiam_le
  let D : ℝ := (diamInfo N.eval S F).toReal
  have hD_nonneg : 0 ≤ D := ENNReal.toReal_nonneg
  have hD_eq : ENNReal.ofReal D = diamInfo N.eval S F := ENNReal.ofReal_toReal hdiam_ne_top
  let δ : ℝ := ((ε : ℝ) / 2) / (D + 1)
  have hδ : 0 < δ := div_pos (by positivity) (by linarith)
  have hS_hom : IsHomogeneous 𝕂 S := fun c f ↦ hP.linear_sol.map_smul c f
  have hN_hom : IsHomogeneous 𝕂 N.eval :=
    N.isHomogeneous_of_nonAdaptive hN fun L hL c f ↦ (hP.linear_meas L hL).map_smul c f
  obtain ⟨φ, hφ_hom, hφ_diam, _⟩ :=
    prop_main_hom hP.nonempty hP.convex hP.balanced hS_hom hN_hom hδ
  have hδD : δ * D ≤ (ε : ℝ) / 2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one : D ≤ D + 1) hδ.le).trans
      (div_mul_cancel₀ _ (by linarith)).le
  have herrA' : worstCaseErr (Alg.mk N φ).eval S F ≤ 2 * minErr n S F Λ + (ε : ℝ≥0∞) := by
    calc worstCaseErr (Alg.mk N φ).eval S F
        ≤ ENNReal.ofReal (1 + δ) * diamInfo N.eval S F := hφ_diam
      _ = (1 + ENNReal.ofReal δ) * ENNReal.ofReal D := by
          rw [hD_eq, ENNReal.ofReal_add zero_le_one hδ.le, ENNReal.ofReal_one]
      _ = diamInfo N.eval S F + ENNReal.ofReal (δ * D) := by
          rw [add_mul, one_mul, ← ENNReal.ofReal_mul hδ.le, hD_eq]
      _ ≤ (2 * minErr n S F Λ + ENNReal.ofReal ((ε : ℝ) / 2)) + ENNReal.ofReal ((ε : ℝ) / 2) :=
          add_le_add hdiam_le (ENNReal.ofReal_le_ofReal hδD)
      _ = 2 * minErr n S F Λ + (ε : ℝ≥0∞) := by
          rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          simp [ENNReal.ofReal_coe_nnreal]
  rw [minHomNonAdapErr_def]
  exact (iInf₂_le (Alg.mk N φ) ⟨hN, hφ_hom.comp hN_hom⟩).trans herrA'

/-- Epsilon-extraction corollary of Theorem 1 (`thm:main`) when `minErr n S F Λ < ⊤`: for any
`δ > 0`, there exists a homogeneous non-adaptive algorithm `A` with
`worstCaseErr A.eval S F ≤ ENNReal.ofReal (2 + δ) * minErr n S F Λ + ENNReal.ofReal δ`. -/
theorem thm_main_pos {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)} (hP : IsLinearProblem 𝕂 S F Λ) (n : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hm : minErr n S F Λ < ⊤) :
    ∃ A : Alg n 𝕂 ℱ 𝒢 Λ,
      A.IsNonAdaptiveHom ∧
        worstCaseErr A.eval S F ≤ ENNReal.ofReal (2 + δ) * minErr n S F Λ + ENNReal.ofReal δ := by
  have hlt : minHomNonAdapErr n S F Λ < 2 * minErr n S F Λ + ENNReal.ofReal δ :=
    (thm_main hP n).trans_lt
      (ENNReal.lt_add_right (ENNReal.mul_ne_top (by norm_num) hm.ne)
        (ENNReal.ofReal_pos.mpr hδ).ne')
  rw [minHomNonAdapErr_def] at hlt
  obtain ⟨A, hA⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hA_hom, hA_err⟩ := iInf_lt_iff.mp hA
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
    rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal (by linarith)
  exact ⟨A, hA_hom, hA_err.le.trans (add_le_add (mul_le_mul_of_nonneg_right h2le zero_le) le_rfl)⟩

end MainTheorem

/-! ### 3. Full-Space Error Bound and Equivalence of Error Notions (`cor:error-notions`) -/

section ErrorNotions

/-- Any `𝕂`-linear solution operator `S` and pool `Λ` of `𝕂`-linear functionals form a linear
problem on the closed unit ball `Metric.closedBall (0 : ℱ) 1`. -/
theorem isLinearProblem_closedBall {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ] [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    {S : ℱ → 𝒢} {Λ : Set (ℱ → 𝕂)} (hS : IsLinearMap 𝕂 S) (hΛ : ∀ L ∈ Λ, IsLinearMap 𝕂 L) :
    IsLinearProblem 𝕂 S (Metric.closedBall (0 : ℱ) 1) Λ :=
  { nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    convex := fun f hf g hg a b ha hb hab ↦ by
      rw [mem_closedBall_zero_iff] at hf hg ⊢
      calc ‖(a : 𝕂) • f + (b : 𝕂) • g‖ ≤ ‖(a : 𝕂) • f‖ + ‖(b : 𝕂) • g‖ := norm_add_le _ _
        _ = a * ‖f‖ + b * ‖g‖ := by
            simp only [norm_smul, RCLike.norm_ofReal, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := by gcongr
        _ = 1 := by linarith
    balanced := balanced_closedBall_zero_one
    linear_sol := hS
    linear_meas := hΛ }

private lemma worstCaseErr_closedBall_le_relErr {ℱ 𝒢 : Type*}
    [NormedAddCommGroup ℱ] [NormedAddCommGroup 𝒢] {A S : ℱ → 𝒢}
    (hS0 : S 0 = 0) (hA0 : A 0 = 0) :
    worstCaseErr A S (Metric.closedBall (0 : ℱ) 1) ≤ relErr A S := by
  rw [worstCaseErr_def]
  refine iSup₂_le fun f hf ↦ ?_
  by_cases hf0 : f = 0
  · subst hf0; simp [hS0, hA0]
  · have hf1 : (‖f‖₊ : ℝ≥0∞) ≤ 1 := by
      simpa [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] using
        ENNReal.ofReal_le_ofReal (mem_closedBall_zero_iff.mp hf)
    calc (‖S f - A f‖₊ : ℝ≥0∞)
        = (‖S f - A f‖₊ : ℝ≥0∞) / 1 := (div_one _).symm
      _ ≤ (‖S f - A f‖₊ : ℝ≥0∞) / (‖f‖₊ : ℝ≥0∞) := ENNReal.div_le_div_left hf1 _
      _ ≤ relErr A S := by rw [relErr_def]; exact le_iSup₂_of_le f hf0 le_rfl

/-- For a linear operator `S` and positively homogeneous map `A`, the full-space relative error
`relErr A S` equals the worst-case error `worstCaseErr A S (Metric.closedBall 0 1)` on the unit
ball. -/
theorem relErr_eq_worstCaseErr_of_isPosHomogeneous {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ] [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    {A S : ℱ → 𝒢} (hS : IsLinearMap 𝕂 S) (hA : IsPosHomogeneous 𝕂 A) :
    relErr A S = worstCaseErr A S (Metric.closedBall (0 : ℱ) 1) := by
  refine le_antisymm ?_ (worstCaseErr_closedBall_le_relErr hS.map_zero hA.map_zero)
  rw [relErr_def]
  refine iSup₂_le fun f hf ↦ ?_
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  let r : ℝ := ‖f‖⁻¹
  have hr : 0 < r := inv_pos.mpr hf_pos
  let g : ℱ := (r : 𝕂) • f
  have hgB : g ∈ Metric.closedBall (0 : ℱ) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, RCLike.norm_ofReal, abs_of_pos hr]
    simp [r, hf_pos.ne']
  have hratio : (‖S f - A f‖₊ : ℝ≥0∞) / (‖f‖₊ : ℝ≥0∞) = (‖S g - A g‖₊ : ℝ≥0∞) := by
    rw [← ENNReal.coe_div (nnNorm_ne_zero_iff.mpr hf)]
    congr 1; apply NNReal.coe_injective
    change ‖S f - A f‖ / ‖f‖ = ‖S g - A g‖
    have hdiff : S g - A g = (r : 𝕂) • (S f - A f) := by
      simp only [g, hS.map_smul, hA r hr.le f, smul_sub]
    rw [hdiff, norm_smul, RCLike.norm_ofReal, abs_of_pos hr, inv_mul_eq_div]
  rw [hratio, worstCaseErr_def]
  exact le_iSup₂_of_le g hgB le_rfl

/-- Full-space bound (Section 1.2, `L352-356`): if `A` is positively homogeneous, `S` is linear,
and `worstCaseErr A S (Metric.closedBall 0 1) ≤ ENNReal.ofReal ε` (`0 ≤ ε`), then
`‖S f - A f‖ ≤ ε * ‖f‖` for all `f : ℱ`. -/
theorem norm_sub_le_worstCaseErr_mul_norm {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ] [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    {A S : ℱ → 𝒢} (hS : IsLinearMap 𝕂 S) (hA : IsPosHomogeneous 𝕂 A)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hA_err : worstCaseErr A S (Metric.closedBall (0 : ℱ) 1) ≤ ENNReal.ofReal ε) (f : ℱ) :
    ‖S f - A f‖ ≤ ε * ‖f‖ := by
  by_cases hf0 : f = 0
  · subst hf0; simp [hS.map_zero, hA.map_zero]
  · have hdiv : (‖S f - A f‖₊ : ℝ≥0∞) / (‖f‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal ε := by
      rw [← relErr_eq_worstCaseErr_of_isPosHomogeneous hS hA, relErr_def] at hA_err
      exact (le_iSup₂_of_le f hf0 le_rfl).trans hA_err
    have hmul : (‖S f - A f‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (ε * ‖f‖) := by
      rw [ENNReal.ofReal_mul hε, ← coe_nnNorm f, ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.div_le_iff (ENNReal.coe_ne_zero.mpr (nnNorm_ne_zero_iff.mpr hf0))
        ENNReal.coe_ne_top).mp hdiv
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hmul
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hε (norm_nonneg f))).mp hmul

private lemma infoMapping_eval_zero_eq_zero {𝕂 ℱ : Type*} [RCLike 𝕂]
    [AddCommGroup ℱ] [Module 𝕂 ℱ] {n : ℕ} {Λ : Set (ℱ → 𝕂)}
    (hΛ : ∀ L ∈ Λ, IsLinearMap 𝕂 L) (N : InfoMapping n 𝕂 ℱ Λ) : N.eval 0 = 0 :=
  funext fun j ↦ by rw [N.eval_apply 0 j]; exact (hΛ _ (N.mem_pool j _)).map_zero

private lemma infoMapping_eval_smul_eq_zero {𝕂 ℱ : Type*} [RCLike 𝕂]
    [AddCommGroup ℱ] [Module 𝕂 ℱ] {n : ℕ} {Λ : Set (ℱ → 𝕂)}
    (hΛ : ∀ L ∈ Λ, IsLinearMap 𝕂 L) (N : InfoMapping n 𝕂 ℱ Λ)
    {f : ℱ} (hf : N.eval f = 0) (c : 𝕂) : N.eval (c • f) = 0 := by
  have h0 : N.eval 0 = 0 := infoMapping_eval_zero_eq_zero hΛ N
  rw [← h0]
  refine infoMapping_eval_eq_eval_zero_of_selector_zero hΛ N fun j ↦ ?_
  have hprev : (fun i : Fin j.1 ↦ N.eval 0 ⟨i.1, i.2.trans j.2⟩) =
      (fun i : Fin j.1 ↦ N.eval f ⟨i.1, i.2.trans j.2⟩) := funext fun i ↦ by
    rw [congr_fun h0, congr_fun hf]
  rw [(hΛ _ (N.mem_pool j _)).map_smul, hprev, ← N.eval_apply f j, congr_fun hf j,
    Pi.zero_apply, smul_eq_mul, mul_zero]

/-- Zero truncation of the recovery map (`L760-778`): setting `φ' y = 0` at `y = 0` and
`φ' y = A.recovery y` elsewhere yields an algorithm mapping `0 ↦ 0` without increasing the
relative error `relErr`. -/
theorem relErr_zero_truncation_le {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ] [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    {S : ℱ → 𝒢} {Λ : Set (ℱ → 𝕂)} (hS : IsLinearMap 𝕂 S) (hΛ : ∀ L ∈ Λ, IsLinearMap 𝕂 L)
    {n : ℕ} [DecidableEq (Fin n → 𝕂)] (A : Alg n 𝕂 ℱ 𝒢 Λ) :
    let φ' : (Fin n → 𝕂) → 𝒢 := fun y ↦ if y = 0 then 0 else A.recovery y
    (Alg.mk A.info φ').eval 0 = 0 ∧ relErr (Alg.mk A.info φ').eval S ≤ relErr A.eval S := by
  intro φ'
  refine ⟨by simp [Alg.eval_apply, infoMapping_eval_zero_eq_zero hΛ A.info, φ'], ?_⟩
  by_cases hrec0 : A.recovery 0 = 0
  · have hφ' : φ' = A.recovery := funext fun y ↦ by by_cases hy : y = 0 <;> simp [φ', hy, hrec0]
    simp [Alg.eval_def, hφ']
  · by_cases hker : ∀ f : ℱ, A.info.eval f = 0 → S f = 0
    · rw [relErr_def]
      refine iSup₂_le fun f hf ↦ ?_
      by_cases hNf : A.info.eval f = 0
      · simp [Alg.eval_apply, φ', hNf, hker f hNf]
      · simp only [Alg.eval_apply, φ', hNf, ↓reduceIte]
        rw [relErr_def]; exact le_iSup₂_of_le f hf le_rfl
    · push Not at hker
      obtain ⟨f₀, hNf₀, hSf₀⟩ := hker
      have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ hSf₀ (by subst h0; exact hS.map_zero)
      have hrel_top : relErr A.eval S = ⊤ := by
        by_contra hnt
        let M : ℝ := (relErr A.eval S).toReal + 1
        have hM : 0 < M := by positivity
        have hden : 0 < 2 * (‖S f₀‖ + M * ‖f₀‖ + 1) := by positivity
        let c : ℝ := ‖A.recovery 0‖ / (2 * (‖S f₀‖ + M * ‖f₀‖ + 1))
        have hc : 0 < c := div_pos (norm_pos_iff.mpr hrec0) hden
        let g : ℱ := (c : 𝕂) • f₀
        have hg_ne : g ≠ 0 := smul_ne_zero (RCLike.ofReal_ne_zero.mpr hc.ne') hf₀_ne
        have hNg : A.info.eval g = 0 := infoMapping_eval_smul_eq_zero hΛ A.info hNf₀ (c : 𝕂)
        have hAg : A.eval g = A.recovery 0 := by simp [Alg.eval_apply, hNg]
        have hSg : S g = (c : 𝕂) • S f₀ := hS.map_smul (c : 𝕂) f₀
        have hc_eq : c * (‖S f₀‖ + M * ‖f₀‖ + 1) = ‖A.recovery 0‖ / 2 := by
          dsimp only [c]; field_simp [hden.ne']
        have hgnorm : ‖g‖ = c * ‖f₀‖ := by simp [g, norm_smul, abs_of_pos hc]
        have hlower : M * ‖g‖ ≤ ‖S g - A.eval g‖ := by
          have htri := norm_sub_norm_le (A.recovery 0) ((c : 𝕂) • S f₀)
          rw [norm_sub_rev, ← hSg] at htri
          have hnorm_sg : ‖S g‖ = c * ‖S f₀‖ := by
            rw [hSg, norm_smul, RCLike.norm_ofReal, abs_of_pos hc]
          have hcS : c * ‖S f₀‖ ≤ c * (‖S f₀‖ + M * ‖f₀‖ + 1) :=
            mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (S f₀), norm_nonneg f₀]) hc.le
          have hMg : M * ‖g‖ ≤ c * (‖S f₀‖ + M * ‖f₀‖ + 1) := by
            rw [hgnorm]; nlinarith [norm_nonneg (S f₀), norm_nonneg f₀]
          rw [hAg]
          linarith
        have hdiv : (‖S g - A.eval g‖₊ : ℝ≥0∞) / (‖g‖₊ : ℝ≥0∞) ≤ relErr A.eval S := by
          rw [relErr_def]; exact le_iSup₂_of_le g hg_ne le_rfl
        have hupper_enn : (‖S g - A.eval g‖₊ : ℝ≥0∞) ≤
            ENNReal.ofReal ((relErr A.eval S).toReal * ‖g‖) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hnt,
            ← coe_nnNorm g, ENNReal.ofReal_coe_nnreal]
          exact (ENNReal.div_le_iff (ENNReal.coe_ne_zero.mpr (nnNorm_ne_zero_iff.mpr hg_ne))
            ENNReal.coe_ne_top).mp hdiv
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hupper_enn
        have hupper := (ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg g))).mp hupper_enn
        have hstrict := mul_lt_mul_of_pos_right (lt_add_one (relErr A.eval S).toReal)
          (norm_pos_iff.mpr hg_ne)
        linarith
      rw [hrel_top]; exact le_top

/-- Corollary 1 (`cor:error-notions`): on a normed space `ℱ` with `F = Metric.closedBall 0 1`
and complete target `𝒢`, `minErr n S F Λ ≤ minRelErr n S Λ ≤ 2 * minErr n S F Λ`. -/
theorem cor_error_notions {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    {S : ℱ → 𝒢} {Λ : Set (ℱ → 𝕂)} (hS : IsLinearMap 𝕂 S) (hΛ : ∀ L ∈ Λ, IsLinearMap 𝕂 L)
    (n : ℕ) :
    minErr n S (Metric.closedBall (0 : ℱ) 1) Λ ≤ minRelErr n S Λ ∧
      minRelErr n S Λ ≤ 2 * minErr n S (Metric.closedBall (0 : ℱ) 1) Λ := by
  constructor
  · rw [minRelErr_def]
    refine le_iInf fun A ↦ ?_
    classical
    let A' : Alg n 𝕂 ℱ 𝒢 Λ := Alg.mk A.info (fun y ↦ if y = 0 then 0 else A.recovery y)
    obtain ⟨h0, hrel⟩ := relErr_zero_truncation_le hS hΛ A
    rw [minErr_def]
    exact (iInf_le (fun B : Alg n 𝕂 ℱ 𝒢 Λ ↦
      worstCaseErr B.eval S (Metric.closedBall (0 : ℱ) 1)) A').trans
      ((worstCaseErr_closedBall_le_relErr hS.map_zero h0).trans hrel)
  · have hrel_le : minRelErr n S Λ ≤ minHomNonAdapErr n S (Metric.closedBall (0 : ℱ) 1) Λ := by
      rw [minHomNonAdapErr_def]
      refine le_iInf₂ fun A hA ↦ ?_
      rw [← relErr_eq_worstCaseErr_of_isPosHomogeneous hS hA.2.isPosHomogeneous, minRelErr_def]
      exact iInf_le (fun B : Alg n 𝕂 ℱ 𝒢 Λ ↦ relErr B.eval S) A
    exact hrel_le.trans (thm_main (isLinearProblem_closedBall hS hΛ) n)

end ErrorNotions

/-! ### 4. Ball-Scaling Complexity Bound (`L1088`) -/

section BallScaling

private lemma infoMapping_scale_eval {𝕂 ℱ : Type*} [RCLike 𝕂]
    [AddCommGroup ℱ] [Module 𝕂 ℱ] {n : ℕ} {Λ : Set (ℱ → 𝕂)}
    (hΛ : ∀ L ∈ Λ, IsLinearMap 𝕂 L) (N : InfoMapping n 𝕂 ℱ Λ) {r : ℝ} (f : ℱ) :
    let N' : InfoMapping n 𝕂 ℱ Λ := ⟨fun j y ↦ N.selector j ((r : 𝕂) • y), fun j _ ↦ N.mem_pool j _⟩
    (r : 𝕂) • N'.eval f = N.eval ((r : 𝕂) • f) := by
  intro N'
  have hcoord : ∀ m : ℕ, ∀ j : Fin n, j.1 = m →
      (r : 𝕂) * N'.eval f j = N.eval ((r : 𝕂) • f) j := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro j hj
        have hprev : (r : 𝕂) • (fun i : Fin j.1 ↦ N'.eval f ⟨i.1, i.2.trans j.2⟩) =
            (fun i : Fin j.1 ↦ N.eval ((r : 𝕂) • f) ⟨i.1, i.2.trans j.2⟩) :=
          funext fun i ↦ ih i.1 (hj ▸ i.2) ⟨i.1, i.2.trans j.2⟩ rfl
        rw [N'.eval_apply f j, N.eval_apply ((r : 𝕂) • f) j]
        change (r : 𝕂) * N.selector j
          ((r : 𝕂) • fun i : Fin j.1 ↦ N'.eval f ⟨i.1, i.2.trans j.2⟩) f = _
        rw [hprev]
        exact ((hΛ _ (N.mem_pool j _)).map_smul (r : 𝕂) f).symm
  exact funext fun j ↦ hcoord j.1 j rfl

/-- Ball-scaling complexity lemma (`L1088`): scaling any algorithm on `Metric.closedBall 0 r`
(`r > 0`) by `f ↦ r⁻¹ • A (r • f)` yields `infoComp (ε / r) S (closedBall 0 1) Λ ≤
infoComp ε S (closedBall 0 r) Λ`. -/
theorem infoComp_closedBall_scale {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ] [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    {S : ℱ → 𝒢} {Λ : Set (ℱ → 𝕂)} (hP : IsLinearProblem 𝕂 S (Metric.closedBall (0 : ℱ) 1) Λ)
    {ε r : ℝ} (hr : 0 < r) :
    infoComp (ε / r) S (Metric.closedBall (0 : ℱ) 1) Λ ≤
      infoComp ε S (Metric.closedBall (0 : ℱ) r) Λ := by
  rw [infoComp_def, infoComp_def]
  refine le_iInf₂ fun n ⟨A, hA⟩ ↦ ?_
  let A' : Alg n 𝕂 ℱ 𝒢 Λ :=
    Alg.mk ⟨fun j y ↦ A.info.selector j ((r : 𝕂) • y), fun j _ ↦ A.info.mem_pool j _⟩
      fun y ↦ ((r : 𝕂))⁻¹ • A.recovery ((r : 𝕂) • y)
  have hA'eval : ∀ f : ℱ, A'.eval f = ((r : 𝕂))⁻¹ • A.eval ((r : 𝕂) • f) := fun f ↦ by
    dsimp only [A', Alg.eval_apply]
    rw [infoMapping_scale_eval hP.linear_meas A.info f]
  refine iInf₂_le n ⟨A', ?_⟩
  rw [worstCaseErr_def]
  refine iSup₂_le fun f hf ↦ ?_
  have hrf : (r : 𝕂) • f ∈ Metric.closedBall (0 : ℱ) r := by
    rw [mem_closedBall_zero_iff, norm_smul, RCLike.norm_ofReal, abs_of_pos hr]
    simpa using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hf) hr.le
  have hdiff : S f - A'.eval f = ((r : 𝕂))⁻¹ • (S ((r : 𝕂) • f) - A.eval ((r : 𝕂) • f)) := by
    have hS_scale : S f = ((r : 𝕂))⁻¹ • S ((r : 𝕂) • f) := by
      rw [hP.linear_sol.map_smul, smul_smul, inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr hr.ne'),
        one_smul]
    rw [hS_scale, hA'eval f, smul_sub]
  have hnorm : (‖S f - A'.eval f‖₊ : ℝ≥0∞) =
      ENNReal.ofReal r⁻¹ * (‖S ((r : 𝕂) • f) - A.eval ((r : 𝕂) • f)‖₊ : ℝ≥0∞) := by
    simp only [ENNReal.coe_nnreal_eq, coe_nnNorm]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), hdiff, norm_smul, norm_inv,
      RCLike.norm_ofReal, abs_of_pos hr]
  have hrf_err : (‖S ((r : 𝕂) • f) - A.eval ((r : 𝕂) • f)‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal ε :=
    (by rw [worstCaseErr_def]; exact le_iSup₂_of_le ((r : 𝕂) • f) hrf le_rfl :
      _ ≤ worstCaseErr A.eval S (Metric.closedBall (0 : ℱ) r)).trans hA
  calc (‖S f - A'.eval f‖₊ : ℝ≥0∞)
      = ENNReal.ofReal r⁻¹ * (‖S ((r : 𝕂) • f) - A.eval ((r : 𝕂) • f)‖₊ : ℝ≥0∞) := hnorm
    _ ≤ ENNReal.ofReal r⁻¹ * ENNReal.ofReal ε := mul_le_mul_of_nonneg_left hrf_err zero_le
    _ = ENNReal.ofReal (ε / r) := by
        by_cases hε : 0 ≤ ε
        · rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), inv_mul_eq_div]
        · have hε' : ε ≤ 0 := le_of_not_ge hε
          simp [ENNReal.ofReal_eq_zero.mpr hε',
            ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg hε' hr.le)]

/-- Doubled-ball complexity corollary (`L1088`): for `R > 0`,
`infoComp (ε / R) S (Metric.closedBall 0 1) Λ ≤ infoComp ε S (Metric.closedBall 0 (2 * R)) Λ`. -/
theorem infoComp_closedBall_two_mul_scale {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ] [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    {S : ℱ → 𝒢} {Λ : Set (ℱ → 𝕂)} (hP : IsLinearProblem 𝕂 S (Metric.closedBall (0 : ℱ) 1) Λ)
    {ε R : ℝ} (hR : 0 < R) :
    infoComp (ε / R) S (Metric.closedBall (0 : ℱ) 1) Λ ≤
      infoComp ε S (Metric.closedBall (0 : ℱ) (2 * R)) Λ :=
  (infoComp_closedBall_scale hP hR).trans
    (infoComp_mono_set ε S (Metric.closedBall_subset_closedBall (by linarith)) Λ)

end BallScaling

end

end Papers.arxiv_2311_15767
