module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borzoo Rassouli, Deniz Gündüz,
   "Information-Theoretic Privacy-Preserving Schemes Based On Perfect Privacy", arXiv:2301.11754
   (v1), https://arxiv.org/abs/2301.11754. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11754.FullObservationExact

/-!
# Functional Representation, Prior Invariance, and Curvature in Channel and Prior

Positivity characterization of $G_0(X, Y)$ and the functional representation lemma (`Remark 3`),
prior ($p_X$) invariance of the optimal zero-leakage mechanism `alg1Channel pYX` when
$|\mathcal{X}| = 2$ or $(|\mathcal{X}|, |\mathcal{Y}|) = (3, 2)$ (`Corollary 3.1`),
and concavity of $G_\epsilon(p_X \cdot p_{Y \mid X})$ in $p_{Y \mid X}$ together with convexity of
$G_0, g_0$ in $p_X$ (`Theorem 4`) for `arXiv:2301.11754v1`.

## Main declarations

- `Papers.arxiv_2301_11754.condEntropy2_swap_pos_iff`,
  `Papers.arxiv_2301_11754.fullTradeoff_zero_pos_iff`: $G_0(X, Y) > 0$ if and only if
  $H(Y \mid X) > 0$, i.e., $Y$ is not a deterministic function of $X$.
- `Papers.arxiv_2301_11754.exists_functional_representation`: existence of a finite auxiliary
  variable $U$ independent of $X$ such that $H(Y \mid X, U) = 0$ and $Y = g(X, U)$ on the joint
  support.
- `Papers.arxiv_2301_11754.fullOptimal_prior_invariant_of_card_two`,
  `Papers.arxiv_2301_11754.fullOptimal_prior_invariant_of_card_three_two`: prior invariance of
  the optimal zero-leakage mechanism `alg1Channel pYX` when $|\mathcal{X}| = 2$ or
  $(|\mathcal{X}|, |\mathcal{Y}|) = (3, 2)$.
- `Papers.arxiv_2301_11754.fullTradeoff_concave_in_channel`: concavity of $G_\epsilon$ in
  $p_{Y \mid X}$ for fixed $\epsilon \ge 0$ and $p_X$.
- `Papers.arxiv_2301_11754.fullTradeoff_zero_convex_in_prior`,
  `Papers.arxiv_2301_11754.publicTradeoff_zero_convex_in_prior`: convexity of $G_0$ and $g_0$
  in $p_X$ for fixed $p_{Y \mid X}$.

## Source correspondence

- Section III (`Remark 3`): `condEntropy2_swap_pos_iff`, `fullTradeoff_zero_pos_iff`,
  `exists_functional_representation`.
- Section III (`Corollary 3.1`): `fullOptimal_prior_invariant_of_card_two`,
  `fullOptimal_prior_invariant_of_card_three_two`.
- Section III (`Theorem 4`): `fullTradeoff_concave_in_channel`,
  `fullTradeoff_zero_convex_in_prior`, `publicTradeoff_zero_convex_in_prior`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2301_11754

variable {X Y U V : Type*}

private lemma condEntropy2_eq_zero_of_unique_fst [Fintype X] [Fintype Y] (Q : PMF (X × Y))
    (huniq : ∀ y : Y, ∃ x₀ : X, ∀ x : X, x ≠ x₀ → pmfReal Q (x, y) = 0) :
    condEntropy2 Q = 0 := by
  rw [condEntropy2_eq_zero_iff]
  intro y _
  obtain ⟨x₀, hx₀⟩ := huniq y
  refine ⟨x₀, (ENNReal.toReal_eq_toReal_iff' (Q.apply_ne_top (x₀, y))
    ((jointSnd Q).apply_ne_top y)).1 ?_⟩
  rw [← pmfReal_def, ← pmfReal_def, pmfReal_jointSnd]
  exact (Finset.sum_eq_single x₀ (fun x _ hx ↦ hx₀ x hx)
    (fun h ↦ False.elim (h (Finset.mem_univ x₀)))).symm

/-! ### Positivity of $G_0(X, Y)$ and Functional Representation (`Remark 3`) -/

section Remark3

/-- Conditional entropy $H(Y \mid X)$ is strictly positive if and only if some input $x \in
\mathcal{X}$ transitions with positive joint mass to at least two distinct outputs $y_1 \ne y_2$
in $\mathcal{Y}$. -/
theorem condEntropy2_swap_pos_iff [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    0 < condEntropy2 (pXY.map Prod.swap) ↔
      ∃ (x : X) (y₁ y₂ : Y), y₁ ≠ y₂ ∧ 0 < pmfReal pXY (x, y₁) ∧ 0 < pmfReal pXY (x, y₂) := by
  classical
  have hswap_val : ∀ (y : Y) (x : X), pmfReal (pXY.map Prod.swap) (y, x) = pmfReal pXY (x, y) :=
    fun y x ↦ by
      have heq : pXY.map Prod.swap = pXY.map (Equiv.prodComm X Y) := rfl
      rw [heq, pmfReal_map_equiv]
      rfl
  refine ⟨fun hpos ↦ ?_, ?_⟩
  · by_contra hno
    push Not at hno
    obtain ⟨⟨_, y_def⟩, _⟩ := pXY.support_nonempty
    have hzero : condEntropy2 (pXY.map Prod.swap) = 0 := by
      refine condEntropy2_eq_zero_of_unique_fst _ fun x ↦ ?_
      by_cases hex : ∃ y₀ : Y, 0 < pmfReal pXY (x, y₀)
      · obtain ⟨y₀, hy₀⟩ := hex
        exact ⟨y₀, fun y hy ↦ by
          rw [hswap_val]
          exact le_antisymm (hno x y₀ y hy.symm hy₀) (pmfReal_nonneg _ _)⟩
      · push Not at hex
        exact ⟨y_def, fun y _ ↦ by
          rw [hswap_val]
          exact le_antisymm (hex y) (pmfReal_nonneg _ _)⟩
    linarith
  · rintro ⟨x₀, y₁, y₂, hy₁₂, hy₁, hy₂⟩
    refine lt_of_le_of_ne (condEntropy2_nonneg _) fun h0 ↦ ?_
    have hx₀_pos : 0 < pmfReal (jointFst pXY) x₀ :=
      lt_of_lt_of_le hy₁ (by
        rw [pmfReal_jointFst]
        exact Finset.single_le_sum (f := fun y ↦ pmfReal pXY (x₀, y))
          (fun _ _ ↦ pmfReal_nonneg _ _) (Finset.mem_univ y₁))
    have hx₀_ne : jointSnd (pXY.map Prod.swap) x₀ ≠ 0 := by
      rw [jointSnd_map_swap, ← pmfReal_pos_iff]
      exact hx₀_pos
    obtain ⟨y₀, hy₀⟩ := (condEntropy2_eq_zero_iff _).1 h0.symm x₀ hx₀_ne
    have hy₀_real : pmfReal pXY (x₀, y₀) = pmfReal (jointFst pXY) x₀ := by
      have hr := congrArg ENNReal.toReal hy₀
      rwa [← pmfReal_def, ← pmfReal_def, hswap_val, jointSnd_map_swap] at hr
    by_cases h1 : y₁ = y₀
    · subst h1
      have hsum : pmfReal pXY (x₀, y₂) + pmfReal pXY (x₀, y₁) ≤ pmfReal (jointFst pXY) x₀ := by
        rw [pmfReal_jointFst]
        exact Finset.add_le_sum (f := fun y ↦ pmfReal pXY (x₀, y))
          (fun _ _ ↦ pmfReal_nonneg _ _) (Finset.mem_univ y₂) (Finset.mem_univ y₁) hy₁₂.symm
      linarith
    · have hsum : pmfReal pXY (x₀, y₁) + pmfReal pXY (x₀, y₀) ≤ pmfReal (jointFst pXY) x₀ := by
        rw [pmfReal_jointFst]
        exact Finset.add_le_sum (f := fun y ↦ pmfReal pXY (x₀, y))
          (fun _ _ ↦ pmfReal_nonneg _ _) (Finset.mem_univ y₁) (Finset.mem_univ y₀) h1
      linarith

/-- Zero-leakage full-observation utility $G_0(X, Y)$ is strictly positive if and only if
$H(Y \mid X) > 0$, i.e., $Y$ is not a deterministic function of $X$. -/
theorem fullTradeoff_zero_pos_iff [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    0 < fullTradeoff pXY 0 ↔ 0 < condEntropy2 (pXY.map Prod.swap) := by
  classical
  refine ⟨fun hpos ↦ by linarith [fullTradeoff_le_add_condEntropy pXY le_rfl], fun hce ↦ ?_⟩
  obtain ⟨x₀, y₁, y₂, hy₁₂, hy₁, hy₂⟩ := (condEntropy2_swap_pos_iff pXY).1 hce
  let p₁ := pmfReal pXY (x₀, y₁)
  let p₂ := pmfReal pXY (x₀, y₂)
  let δ := min p₁ p₂
  have hδ_pos : 0 < δ := lt_min hy₁ hy₂
  have hδ_le1 : δ / (2 * p₁) ≤ 2⁻¹ :=
    (div_le_iff₀ (by positivity)).2 (by linarith [min_le_left p₁ p₂])
  have hδ_le2 : δ / (2 * p₂) ≤ 2⁻¹ :=
    (div_le_iff₀ (by positivity)).2 (by linarith [min_le_right p₁ p₂])
  let wTrue : X × Y → ℝ := fun z ↦
    if z = (x₀, y₁) then 2⁻¹ + δ / (2 * p₁)
    else if z = (x₀, y₂) then 2⁻¹ - δ / (2 * p₂) else 2⁻¹
  have hw0 : ∀ z, 0 ≤ wTrue z := fun z ↦ by
    dsimp only [wTrue]; split_ifs
    · exact add_nonneg (by norm_num) (div_nonneg hδ_pos.le (by positivity))
    · linarith
    · norm_num
  have hw1 : ∀ z, wTrue z ≤ 1 := fun z ↦ by
    dsimp only [wTrue]; split_ifs
    · linarith
    · linarith [div_nonneg hδ_pos.le (show 0 ≤ 2 * p₂ by positivity)]
    · norm_num
  let W : X × Y → PMF Bool := fun z ↦
    pmfOfReal (fun b : Bool ↦ if b then wTrue z else 1 - wTrue z)
      (fun b ↦ by cases b <;> simp [hw0 z, sub_nonneg.mpr (hw1 z)])
      (by rw [Fintype.sum_bool]; simp)
  let Δ : X × Y → ℝ := fun z ↦
    if z = (x₀, y₁) then δ / 2 else if z = (x₀, y₂) then -(δ / 2) else 0
  have hprod : ∀ (x : X) (y : Y) (b : Bool), pmfReal pXY (x, y) * pmfReal (W (x, y)) b =
      2⁻¹ * pmfReal pXY (x, y) + (if b then Δ (x, y) else -Δ (x, y)) := fun x y b ↦ by
    dsimp only [W, wTrue, Δ, p₁, p₂]; rw [pmfReal_pmfOfReal]
    by_cases h1 : (x, y) = (x₀, y₁)
    · rw [ite_eq_left h1, ite_eq_left h1, congrArg (pmfReal pXY) h1]
      cases b <;> simp <;> field_simp [hy₁.ne']
      ring
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : (x, y) = (x₀, y₂)
      · rw [ite_eq_left h2, ite_eq_left h2, congrArg (pmfReal pXY) h2]
        cases b <;> simp <;> field_simp [hy₂.ne'] <;> ring
      · rw [ite_eq_right h2, ite_eq_right h2]; cases b <;> simp <;> ring
  have hΔ_sum_y : ∀ x : X, ∑ y : Y, Δ (x, y) = 0 := fun x ↦ by
    dsimp only [Δ]
    by_cases hx : x = x₀
    · subst hx
      have hsplit : (∑ y : Y, if (x, y) = (x, y₁) then δ / 2
          else if (x, y) = (x, y₂) then -(δ / 2) else 0) =
          (∑ y : Y, if y = y₁ then δ / 2 else 0) + (∑ y : Y, if y = y₂ then -(δ / 2) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy1' : y = y₁
        · subst hy1'; simp [hy₁₂]
        · by_cases hy2' : y = y₂
          · subst hy2'; simp [hy₁₂.symm]
          · simp [hy1', hy2']
      rw [hsplit, Finset.sum_ite_eq' Finset.univ y₁, Finset.sum_ite_eq' Finset.univ y₂]; simp
    · exact Finset.sum_eq_zero fun y _ ↦ by
        simp [show (x, y) ≠ (x₀, y₁) from fun h ↦ hx (Prod.mk.inj h).1,
          show (x, y) ≠ (x₀, y₂) from fun h ↦ hx (Prod.mk.inj h).1]
  have hXU_val : ∀ (x : X) (b : Bool),
      pmfReal (fullXU pXY W) (x, b) = 2⁻¹ * pmfReal (jointFst pXY) x := fun x b ↦ by
    rw [pmfReal_fullXU]; simp_rw [hprod]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← pmfReal_jointFst]
    cases b <;> simp [hΔ_sum_y x]
  have hU_val : ∀ b : Bool, pmfReal (fullU pXY W) b = 2⁻¹ := fun b ↦ by
    rw [(jointSnd_fullXU pXY W).symm, pmfReal_jointSnd]
    simp_rw [hXU_val, ← Finset.mul_sum, sum_pmfReal_eq_one, mul_one]
  have hXU0 : mutualInfo2 (fullXU pXY W) = 0 := by
    rw [mutualInfo2_eq_zero_iff, jointFst_fullXU, jointSnd_fullXU]
    exact fun x b ↦ by rw [hXU_val, hU_val, mul_comm]
  have hYU_y1 : pmfReal (fullYU pXY W) (y₁, true) =
      2⁻¹ * pmfReal (jointSnd pXY) y₁ + δ / 2 := by
    rw [pmfReal_fullYU]
    simp_rw [show ∀ x : X, pmfReal pXY (x, y₁) * pmfReal (W (x, y₁)) true =
      2⁻¹ * pmfReal pXY (x, y₁) + Δ (x, y₁) from fun x ↦ by simpa using hprod x y₁ true]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← pmfReal_jointSnd]
    congr 1
    exact (Finset.sum_eq_single x₀ (fun x _ hx ↦ by
        dsimp only [Δ]; simp [show (x, y₁) ≠ (x₀, y₁) from fun h ↦ hx (Prod.mk.inj h).1,
          show (x, y₁) ≠ (x₀, y₂) from fun h ↦ hx (Prod.mk.inj h).1])
      (fun h ↦ False.elim (h (Finset.mem_univ x₀)))).trans (by dsimp only [Δ]; simp)
  have hYU_ne : mutualInfo2 (fullYU pXY W) ≠ 0 := fun h0 ↦ by
    have hind := (mutualInfo2_eq_zero_iff _).1 h0 y₁ true
    rw [jointFst_fullYU, jointSnd_fullYU, hYU_y1, hU_val] at hind; linarith
  exact (lt_of_le_of_ne (mutualInfo2_nonneg _) hYU_ne.symm).trans_le (le_fullTradeoff hXU0.le)

/-- Functional representation lemma: for every finite-alphabet joint distribution `pXY`, there
exist a finite auxiliary alphabet `Fin m`, a mechanism `W : X × Y → PMF (Fin m)`, and a
deterministic function `g : X × Fin m → Y` such that $I(X; U) = 0$, $H(Y \mid X, U) = 0$,
$Y = g(X, U)$ on the support of `fullJoint pXY W`, and $I(Y; U) > 0$ whenever
$H(Y \mid X) > 0$. -/
theorem exists_functional_representation [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    ∃ (m : ℕ) (W : X × Y → PMF (Fin m)) (g : X × Fin m → Y),
      mutualInfo2 (fullXU pXY W) = 0 ∧
        condEntropy2 ((fullJoint pXY W).map fun t ↦ (t.1.2, (t.1.1, t.2))) = 0 ∧
        (∀ x y u, fullJoint pXY W ((x, y), u) ≠ 0 → y = g (x, u)) ∧
        (0 < condEntropy2 (pXY.map Prod.swap) → 0 < mutualInfo2 (fullYU pXY W)) := by
  classical
  obtain ⟨W, hWX_le, hWY⟩ := exists_fullTradeoff_maximizer pXY le_rfl
  have hWX : mutualInfo2 (fullXU pXY W) = 0 := le_antisymm hWX_le (mutualInfo2_nonneg _)
  have hce : condEntropy2 ((fullJoint pXY W).map fun t ↦ (t.1.2, (t.1.1, t.2))) = 0 :=
    fullOptimal_condEntropy2_eq_zero hWX hWY
  let m := Fintype.card (X × Y) + 3
  let Q := (fullJoint pXY W).map fun t : (X × Y) × Fin m ↦ (t.1.2, (t.1.1, t.2))
  have hQ_val : ∀ (y : Y) (x : X) (u : Fin m),
      pmfReal Q (y, (x, u)) = pmfReal (fullJoint pXY W) ((x, y), u) := fun y x u ↦ by
    let e : (X × Y) × Fin m ≃ Y × (X × Fin m) :=
      { toFun := fun t ↦ (t.1.2, (t.1.1, t.2))
        invFun := fun t ↦ ((t.2.1, t.1), t.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    have hQe : Q = (fullJoint pXY W).map e := rfl
    rw [hQe, pmfReal_map_equiv]
    rfl
  obtain ⟨⟨_, y₀⟩, _⟩ := pXY.support_nonempty
  have hce_iff := (condEntropy2_eq_zero_iff Q).1 hce
  let g : X × Fin m → Y := fun xu ↦
    if hxu : jointSnd Q xu ≠ 0 then (hce_iff xu hxu).choose else y₀
  refine ⟨m, W, g, hWX, hce, fun x y u hne ↦ ?_, fun hpos ↦ ?_⟩
  · have hpos_j : 0 < pmfReal (fullJoint pXY W) ((x, y), u) := (pmfReal_pos_iff _ _).2 hne
    have hpos_xu : 0 < pmfReal (jointSnd Q) (x, u) := by
      rw [pmfReal_jointSnd]
      exact lt_of_lt_of_le (hQ_val y x u ▸ hpos_j)
        (Finset.single_le_sum (f := fun y' ↦ pmfReal Q (y', (x, u)))
          (fun _ _ ↦ pmfReal_nonneg _ _) (Finset.mem_univ y))
    have hxu : jointSnd Q (x, u) ≠ 0 := (pmfReal_pos_iff _ _).1 hpos_xu
    have hg_eq : g (x, u) = (hce_iff (x, u) hxu).choose := dite_eq_left hxu
    have hspec := congrArg ENNReal.toReal (hce_iff (x, u) hxu).choose_spec
    rw [← pmfReal_def, ← pmfReal_def, ← hg_eq] at hspec
    by_contra hy_ne
    have hsum : pmfReal Q (y, (x, u)) + pmfReal Q (g (x, u), (x, u)) ≤
        pmfReal (jointSnd Q) (x, u) := by
      rw [pmfReal_jointSnd]
      exact Finset.add_le_sum (f := fun y' ↦ pmfReal Q (y', (x, u)))
        (fun _ _ ↦ pmfReal_nonneg _ _) (Finset.mem_univ y) (Finset.mem_univ (g (x, u))) hy_ne
    rw [hQ_val y x u, hspec] at hsum
    linarith
  · rw [hWY]
    exact (fullTradeoff_zero_pos_iff pXY).2 hpos

end Remark3

/-! ### Prior Invariance of Optimal Zero-Leakage Mechanisms (`Corollary 3.1`) -/

section Corollary3_1

private lemma fullOptimal_alg1Channel_of_subsingleton_support [Fintype X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] (pYX : X → PMF Y) (pX : PMF X) (x₀ : X)
    (hpX0 : ∀ x : X, x ≠ x₀ → pX x = 0) :
    mutualInfo2 (fullYU (channelJoint pX pYX) (alg1Channel pYX)) =
      fullTradeoff (channelJoint pX pYX) 0 := by
  let pXY := channelJoint pX pYX
  have hle := le_fullTradeoff (mutualInfo2_fullXU_alg1Channel pYX pX).le
  have hQ_eq : ∀ y u, pmfReal (fullYU pXY (alg1Channel pYX)) (y, u) =
      pmfReal (fullJoint pXY (alg1Channel pYX)) ((x₀, y), u) := fun y u ↦ by
    rw [pmfReal_fullYU, pmfReal_fullJoint]
    exact Finset.sum_eq_single x₀ (fun x _ hx ↦ by
      rw [pmfReal_channelJoint, (pmfReal_eq_zero_iff _ _).2 (hpX0 x hx), zero_mul, zero_mul])
      (fun h ↦ False.elim (h (Finset.mem_univ x₀)))
  have hcond0 : condEntropy2 (fullYU pXY (alg1Channel pYX)) = 0 := by
    refine condEntropy2_eq_zero_of_unique_fst _ fun u ↦ ?_
    rcases u with y₀ | k
    · exact ⟨y₀, fun y hy ↦ by
        rw [hQ_eq, alg1Channel_fullJoint_inl, ite_eq_right hy, mul_zero]⟩
    · exact ⟨((waterFillSteps (initWaterFillResidual pYX))[k]).2 x₀, fun y hy ↦ by
        rw [hQ_eq, alg1Channel_fullJoint_inr, ite_eq_right hy, mul_zero]⟩
  have hmi : mutualInfo2 (fullYU pXY (alg1Channel pYX)) = entropy2 (jointSnd pXY) := by
    rw [mutualInfo2_def, jointFst_fullYU, jointSnd_fullYU]
    have hce := condEntropy2_def (fullYU pXY (alg1Channel pYX))
    rw [jointSnd_fullYU, hcond0] at hce
    linarith
  exact le_antisymm hle (hmi ▸ fullTradeoff_le_entropy pXY 0)

/-- Prior invariance of the optimal zero-leakage mechanism when $X$ is binary ($|\mathcal{X}| = 2$):
for fixed $p_{Y \mid X}$, `alg1Channel pYX` depends only on $p_{Y \mid X}$ and attains both
$I(X; U) = 0$ and $I(Y; U) = G_0(p_X \cdot p_{Y \mid X})$ for every prior $p_X$. -/
theorem fullOptimal_prior_invariant_of_card_two [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [DecidableEq Y] (hX : Fintype.card X = 2) (pYX : X → PMF Y) (pX : PMF X) :
    mutualInfo2 (fullXU (channelJoint pX pYX) (alg1Channel pYX)) = 0 ∧
      mutualInfo2 (fullYU (channelJoint pX pYX) (alg1Channel pYX)) =
        fullTradeoff (channelJoint pX pYX) 0 := by
  classical
  refine ⟨mutualInfo2_fullXU_alg1Channel pYX pX, ?_⟩
  by_cases hx_full : ∀ x : X, pX x ≠ 0
  · have hx : ∀ x : X, jointFst (channelJoint pX pYX) x ≠ 0 := by
      rw [jointFst_channelJoint]; exact hx_full
    have hkern : condKernelYX (channelJoint pX pYX) = pYX := by
      funext x
      refine pmf_ext_real fun y ↦ ?_
      rw [pmfReal_condKernelYX_of_ne _ (hx x), condProbYX_apply, pmfReal_channelJoint,
        jointFst_channelJoint, mul_div_cancel_left₀ _ ((pmfReal_pos_iff _ _).2 (hx_full x)).ne']
    have hopt := alg1_optimal_of_card_two hX (channelJoint pX pYX) hx
    rwa [hkern] at hopt
  · push Not at hx_full
    obtain ⟨x₁, hx₁⟩ := hx_full
    have hcard_pos : 0 < (Finset.univ.erase x₁ : Finset X).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ, hX]
      norm_num
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 hcard_pos
    have hx₀_ne : x₀ ≠ x₁ := (Finset.mem_erase.1 hx₀).1
    have hpX0 : ∀ x : X, x ≠ x₀ → pX x = 0 := by
      have huniv : (Finset.univ : Finset X) = {x₀, x₁} :=
        (Finset.eq_univ_of_card _ (by rw [Finset.card_pair hx₀_ne, hX])).symm
      intro x hx
      have hmem : x ∈ ({x₀, x₁} : Finset X) := huniv ▸ Finset.mem_univ x
      rcases Finset.mem_insert.1 hmem with rfl | hmem1
      · exact absurd rfl hx
      · rw [Finset.mem_singleton.1 hmem1]
        exact hx₁
    exact fullOptimal_alg1Channel_of_subsingleton_support pYX pX x₀ hpX0

private lemma exists_ordered_triple_of_kernel_three_two [Fintype X] [Fintype Y]
    (hX : Fintype.card X = 3) (hY : Fintype.card Y = 2) (pYX : X → PMF Y) :
    ∃ x₁ x₂ x₃ : X, ∃ y₁ y₂ : Y,
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧ y₁ ≠ y₂ ∧
      (∀ x : X, pmfReal (pYX x₁) y₁ ≤ pmfReal (pYX x) y₁) ∧
      (∀ x : X, pmfReal (pYX x₂) y₂ ≤ pmfReal (pYX x) y₂) := by
  let unifX : PMF X := pmfOfReal (fun _ : X ↦ (3 : ℝ)⁻¹) (fun _ ↦ by norm_num)
    (by simp [hX])
  have hunif_ne : ∀ x : X, jointFst (channelJoint unifX pYX) x ≠ 0 := fun x ↦ by
    rw [jointFst_channelJoint, ← pmfReal_pos_iff, pmfReal_pmfOfReal]
    norm_num
  have hcond : ∀ (y : Y) (x : X),
      condProbYX (channelJoint unifX pYX) y x = pmfReal (pYX x) y := fun y x ↦ by
    rw [condProbYX_apply, pmfReal_channelJoint, jointFst_channelJoint, pmfReal_pmfOfReal,
      mul_div_cancel_left₀ _ (by norm_num)]
  obtain ⟨x₁, x₂, x₃, y₁, y₂, hx12, hx13, hx23, hy12, hmin1, hmin2⟩ :=
    exists_ordered_triple_of_card_three_two hX hY (channelJoint unifX pYX) hunif_ne
  simp_rw [hcond] at hmin1 hmin2
  exact ⟨x₁, x₂, x₃, y₁, y₂, hx12, hx13, hx23, hy12, hmin1, hmin2⟩

private lemma waterFillSteps_target_ne_of_remLevel_zero_local [Fintype X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] (s : WaterFillResidual X Y) {x : X} {y : Y}
    (h0 : s.remLevel x y = 0) :
    ∀ p ∈ waterFillSteps s, p.2 x ≠ y := by
  intro p hp hpx
  have hpos : 0 < p.1 := waterFillSteps_weights_pos s p hp
  have hle_list : ∀ l : List (ℝ × (X → Y)), (∀ q ∈ l, 0 ≤ q.1) → p ∈ l →
      (if p.2 x = y then p.1 else 0) ≤ (l.map fun q ↦ if q.2 x = y then q.1 else 0).sum := by
    intro l hl hmem
    induction l with
    | nil => cases hmem
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.1 hmem with rfl | htl
      · exact le_add_of_nonneg_right (List.sum_nonneg fun r hr ↦ by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
          by_cases hqy : q.2 x = y
          · rw [ite_eq_left hqy]; exact hl q (List.mem_cons_of_mem p hq)
          · rw [ite_eq_right hqy])
      · have hhd : 0 ≤ if hd.2 x = y then hd.1 else 0 := by
          by_cases hhy : hd.2 x = y
          · rw [ite_eq_left hhy]; exact hl hd (List.mem_cons_self ..)
          · rw [ite_eq_right hhy]
        exact le_add_of_nonneg_of_le hhd (ih (fun q hq ↦ hl q (List.mem_cons_of_mem hd hq)) htl)
  have hle := hle_list (waterFillSteps s) (fun q hq ↦ (waterFillSteps_weights_pos s q hq).le) hp
  rw [ite_eq_left hpx, waterFillSteps_sum_indicator, h0] at hle
  linarith

private lemma condEntropy2_alg1Channel_of_card_three_two [Fintype X] [Nonempty X] [Fintype Y]
    [DecidableEq Y] (hX : Fintype.card X = 3) (hY : Fintype.card Y = 2) (pYX : X → PMF Y)
    (pX : PMF X) {x₁ x₂ x₃ : X} {y₁ y₂ : Y}
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃) (hy12 : y₁ ≠ y₂)
    (hmin1 : ∀ x : X, pmfReal (pYX x₁) y₁ ≤ pmfReal (pYX x) y₁)
    (hmin2 : ∀ x : X, pmfReal (pYX x₂) y₂ ≤ pmfReal (pYX x) y₂) :
    condEntropy2 (fullYU (channelJoint pX pYX) (alg1Channel pYX)) =
      (pmfReal (pYX x₃) y₁ - pmfReal (pYX x₁) y₁) * binEntropy2 (pmfReal pX x₁) +
        (pmfReal (pYX x₃) y₂ - pmfReal (pYX x₂) y₂) * binEntropy2 (pmfReal pX x₂) := by
  classical
  let s₀ := initWaterFillResidual pYX
  have hc1 : commonMinYX pYX y₁ = pmfReal (pYX x₁) y₁ := by
    rw [commonMinYX_def]
    exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ x₁))
      (Finset.le_inf' Finset.univ_nonempty _ fun x _ ↦ hmin1 x)
  have hc2 : commonMinYX pYX y₂ = pmfReal (pYX x₂) y₂ := by
    rw [commonMinYX_def]
    exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ x₂))
      (Finset.le_inf' Finset.univ_nonempty _ fun x _ ↦ hmin2 x)
  have hrem11 : s₀.remLevel x₁ y₁ = 0 := by rw [initWaterFillResidual_remLevel, hc1, sub_self]
  have hrem22 : s₀.remLevel x₂ y₂ = 0 := by rw [initWaterFillResidual_remLevel, hc2, sub_self]
  have hrem31 : s₀.remLevel x₃ y₁ = pmfReal (pYX x₃) y₁ - pmfReal (pYX x₁) y₁ := by
    rw [initWaterFillResidual_remLevel, hc1]
  have hrem32 : s₀.remLevel x₃ y₂ = pmfReal (pYX x₃) y₂ - pmfReal (pYX x₂) y₂ := by
    rw [initWaterFillResidual_remLevel, hc2]
  have hunivX : (Finset.univ : Finset X) = {x₁, x₂, x₃} := by
    refine (Finset.eq_univ_of_card {x₁, x₂, x₃} ?_).symm
    rw [Finset.card_insert_of_notMem (by simp [hx12, hx13]), Finset.card_pair hx23, hX]
  have hunivY : (Finset.univ : Finset Y) = {y₁, y₂} :=
    (Finset.eq_univ_of_card {y₁, y₂} (by rw [Finset.card_pair hy12, hY])).symm
  have hent_two : ∀ q : PMF Y, entropy2 q = binEntropy2 (pmfReal q y₁) := fun q ↦ by
    have hsum : pmfReal q y₁ + pmfReal q y₂ = 1 := by
      rw [← Finset.sum_pair hy12, ← hunivY, sum_pmfReal_eq_one]
    rw [entropy2_def, hunivY, Finset.sum_pair hy12, binEntropy2_eq_negMulLog,
      show pmfReal q y₂ = 1 - pmfReal q y₁ by linarith]
  have hpmf_map : ∀ (g : X → Y) (y : Y),
      pmfReal (pX.map g) y = ∑ x : X, if g x = y then pmfReal pX x else 0 := fun g y ↦ by
    rw [pmfReal_def, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun x _ ↦ by
      split_ifs <;> [exact pX.apply_ne_top x; simp]]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : g x = y <;> [rw [ite_eq_left h.symm, ite_eq_left h, pmfReal_def];
      rw [ite_eq_right (Ne.symm h), ite_eq_right h, ENNReal.toReal_zero]]
  have hstep_ent : ∀ p ∈ waterFillSteps s₀, entropy2 (pX.map p.2) =
      (if p.2 x₃ = y₁ then binEntropy2 (pmfReal pX x₁) else 0) +
      (if p.2 x₃ = y₂ then binEntropy2 (pmfReal pX x₂) else 0) := fun p hp ↦ by
    have hp1_eq : p.2 x₁ = y₂ :=
      (by simpa using (hunivY ▸ Finset.mem_univ (p.2 x₁) : p.2 x₁ ∈ ({y₁, y₂} : Finset Y)) :
        p.2 x₁ = y₁ ∨ p.2 x₁ = y₂).resolve_left
        (waterFillSteps_target_ne_of_remLevel_zero_local s₀ hrem11 p hp)
    have hp2_eq : p.2 x₂ = y₁ :=
      (by simpa using (hunivY ▸ Finset.mem_univ (p.2 x₂) : p.2 x₂ ∈ ({y₁, y₂} : Finset Y)) :
        p.2 x₂ = y₁ ∨ p.2 x₂ = y₂).resolve_right
        (waterFillSteps_target_ne_of_remLevel_zero_local s₀ hrem22 p hp)
    have hm3 : p.2 x₃ ∈ ({y₁, y₂} : Finset Y) := hunivY ▸ Finset.mem_univ (p.2 x₃)
    rw [hent_two, hpmf_map, hunivX, Finset.sum_insert (by simp [hx12, hx13]),
      Finset.sum_pair hx23, hp1_eq, hp2_eq]
    rcases (by simpa using hm3 : p.2 x₃ = y₁ ∨ p.2 x₃ = y₂) with h3 | h3
    · rw [h3, ite_eq_left rfl, ite_eq_right hy12.symm, ite_eq_left rfl, ite_eq_left rfl,
        ite_eq_right hy12, zero_add, add_zero]
      have hsumX := sum_pmfReal_eq_one pX
      rw [hunivX, Finset.sum_insert (by simp [hx12, hx13]), Finset.sum_pair hx23] at hsumX
      rw [show pmfReal pX x₂ + pmfReal pX x₃ = 1 - pmfReal pX x₁ by linarith, binEntropy2_one_sub]
    · simp [h3, hy12.symm]
  let W := alg1Channel pYX
  rw [condEntropy2_fullYU_eq, Fintype.sum_sum_type]
  have hinl0 : (∑ y₀ : Y, if hu : fullU (channelJoint pX pYX) W (Sum.inl y₀) ≠ 0 then
      pmfReal (fullU (channelJoint pX pYX) W) (Sum.inl y₀) *
        entropy2 (condPMF (fullYU (channelJoint pX pYX) W) (Sum.inl y₀)
          (by rw [jointSnd_fullYU]; exact hu)) else 0) = 0 :=
    Finset.sum_eq_zero fun y₀ _ ↦ by
      split_ifs with hu; swap; · rfl
      have hpure : condPMF (fullYU (channelJoint pX pYX) W) (Sum.inl y₀)
          (by rw [jointSnd_fullYU]; exact hu) = PMF.pure y₀ := pmf_ext_real fun y ↦ by
        rw [pmfReal_condPMF, jointSnd_fullYU, pmfReal_fullYU, alg1Channel_fullU_inl]; dsimp only [W]
        simp_rw [← pmfReal_fullJoint, alg1Channel_fullJoint_inl, ← Finset.sum_mul,
          sum_pmfReal_eq_one, one_mul]
        have hc_pos : commonMinYX pYX y₀ ≠ 0 := by
          have h := (pmfReal_pos_iff _ _).2 hu; rw [alg1Channel_fullU_inl] at h; exact h.ne'
        by_cases hy : y = y₀
        · subst hy; rw [ite_eq_left rfl, div_self hc_pos, pmfReal_def,
            PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one]
        · rw [ite_eq_right hy, zero_div, pmfReal_def, PMF.pure_apply,
            ite_eq_right hy, ENNReal.toReal_zero]
      rw [hpure, entropy2_pure, mul_zero]
  rw [hinl0, zero_add]
  have hterm : ∀ k : Fin (waterFillSteps s₀).length,
      (if hu : fullU (channelJoint pX pYX) W (Sum.inr k) ≠ 0 then
        pmfReal (fullU (channelJoint pX pYX) W) (Sum.inr k) *
          entropy2 (condPMF (fullYU (channelJoint pX pYX) W) (Sum.inr k)
            (by rw [jointSnd_fullYU]; exact hu)) else 0) =
      ((waterFillSteps s₀)[k]).1 * entropy2 (pX.map ((waterFillSteps s₀)[k]).2) := fun k ↦ by
    have hk_pos : 0 < ((waterFillSteps s₀)[k]).1 :=
      waterFillSteps_weights_pos _ _ (List.getElem_mem k.isLt)
    have hu_ne : fullU (channelJoint pX pYX) W (Sum.inr k) ≠ 0 := by
      rw [← pmfReal_pos_iff, alg1Channel_fullU_inr]; exact hk_pos
    rw [dite_eq_left hu_ne, alg1Channel_fullU_inr]; congr 2
    refine pmf_ext_real fun y ↦ ?_
    rw [pmfReal_condPMF, jointSnd_fullYU, pmfReal_fullYU, alg1Channel_fullU_inr]; dsimp only [W]
    simp_rw [← pmfReal_fullJoint, alg1Channel_fullJoint_inr]
    rw [hpmf_map, show (∑ x : X, pmfReal pX x *
        (if y = ((waterFillSteps s₀)[k]).2 x then ((waterFillSteps s₀)[k]).1 else 0)) =
        ((waterFillSteps s₀)[k]).1 *
          ∑ x : X, if ((waterFillSteps s₀)[k]).2 x = y then pmfReal pX x else 0 by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hy : ((waterFillSteps s₀)[k]).2 x = y <;>
        [rw [ite_eq_left hy.symm, ite_eq_left hy, mul_comm];
         rw [ite_eq_right (Ne.symm hy), ite_eq_right hy, mul_zero, mul_zero]],
      mul_div_cancel_left₀ _ hk_pos.ne']
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k,
    ← list_sum_map_eq_fin_sum (waterFillSteps s₀) (fun p ↦ p.1 * entropy2 (pX.map p.2)),
    List.map_congr_left (g := fun p ↦
      (if p.2 x₃ = y₁ then p.1 else 0) * binEntropy2 (pmfReal pX x₁) +
      (if p.2 x₃ = y₂ then p.1 else 0) * binEntropy2 (pmfReal pX x₂))
      (fun p hp ↦ by rw [hstep_ent p hp]; split_ifs <;> ring)]
  have hlist_add : ∀ (l : List (ℝ × (X → Y))) (f g : ℝ × (X → Y) → ℝ),
      (l.map fun p ↦ f p + g p).sum = (l.map f).sum + (l.map g).sum := fun l f g ↦ by
    induction l with
    | nil => norm_num
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hlist_mul : ∀ (l : List (ℝ × (X → Y))) (f : ℝ × (X → Y) → ℝ) (c : ℝ),
      (l.map fun p ↦ f p * c).sum = (l.map f).sum * c := fun l f c ↦ by
    induction l with
    | nil => norm_num
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hlist_add, hlist_mul, hlist_mul, waterFillSteps_sum_indicator,
    waterFillSteps_sum_indicator, hrem31, hrem32]

private lemma fullTradeoff_zero_le_of_two_support [Fintype X] [Fintype Y] [Nonempty Y]
    (pYX : X → PMF Y) (pX : PMF X) {x_a x_b : X} (hxab : x_a ≠ x_b)
    (hsupp : ∀ x : X, x ≠ x_a → x ≠ x_b → pX x = 0)
    (ha : pX x_a ≠ 0) (hb : pX x_b ≠ 0) :
    fullTradeoff (channelJoint pX pYX) 0 ≤
      entropy2 (jointSnd (channelJoint pX pYX)) -
        (1 - ∑ y : Y, min (pmfReal (pYX x_a) y) (pmfReal (pYX x_b) y)) *
          binEntropy2 (pmfReal pX x_a) := by
  classical
  have hsum_ab : pmfReal pX x_a + pmfReal pX x_b = 1 := by
    rw [← Finset.sum_pair hxab, ← sum_pmfReal_eq_one pX]
    refine Finset.sum_subset (Finset.subset_univ {x_a, x_b}) fun x _ hmem ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    exact (pmfReal_eq_zero_iff _ _).2 (hsupp x hmem.1 hmem.2)
  let f : Fin 2 → X := fun i ↦ if i = 0 then x_a else x_b
  let pX' : PMF (Fin 2) := pmfOfReal (fun i : Fin 2 ↦ pmfReal pX (f i))
    (fun i ↦ pmfReal_nonneg _ _) (by rw [Fin.sum_univ_two]; exact hsum_ab)
  let pYX' : Fin 2 → PMF Y := fun i ↦ pYX (f i)
  have hsum_two : ∀ g : X → ℝ, (∀ x, pX x = 0 → g x = 0) →
      ∑ x : X, g x = g x_a + g x_b := fun g hg0 ↦ by
    rw [← Finset.sum_pair hxab]
    refine (Finset.sum_subset (Finset.subset_univ {x_a, x_b}) fun x _ hmem ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    exact hg0 x (hsupp x hmem.1 hmem.2)
  have hsnd_eq : jointSnd (channelJoint pX pYX) = jointSnd (channelJoint pX' pYX') := by
    refine pmf_ext_real fun y ↦ ?_
    rw [pmfReal_jointSnd, pmfReal_jointSnd, Fin.sum_univ_two,
      hsum_two (fun x ↦ pmfReal (channelJoint pX pYX) (x, y)) (fun x hx0 ↦ by
        rw [pmfReal_channelJoint, (pmfReal_eq_zero_iff _ _).2 hx0, zero_mul])]
    simp [pX', pYX', f, pmfReal_channelJoint]
  have hle_two : fullTradeoff (channelJoint pX pYX) 0 ≤
      fullTradeoff (channelJoint pX' pYX') 0 := by
    refine fullTradeoff_le le_rfl fun W hW_le ↦ ?_
    have hW0 : mutualInfo2 (fullXU (channelJoint pX pYX) W) = 0 :=
      le_antisymm hW_le (mutualInfo2_nonneg _)
    let W' : Fin 2 × Y → PMF (Fin (Fintype.card (X × Y) + 3)) := fun ⟨i, y⟩ ↦ W (f i, y)
    have hU_eq : fullU (channelJoint pX' pYX') W' = fullU (channelJoint pX pYX) W := by
      refine pmf_ext_real fun u ↦ ?_
      rw [pmfReal_fullU, pmfReal_fullU, Fin.sum_univ_two,
        hsum_two (fun x ↦ ∑ y : Y, pmfReal (channelJoint pX pYX) (x, y) * pmfReal (W (x, y)) u)
          (fun x hx0 ↦ Finset.sum_eq_zero fun y _ ↦ by
            rw [pmfReal_channelJoint, (pmfReal_eq_zero_iff _ _).2 hx0, zero_mul, zero_mul])]
      simp [pX', pYX', W', f, pmfReal_channelJoint]
    have hYU_eq : fullYU (channelJoint pX' pYX') W' = fullYU (channelJoint pX pYX) W := by
      refine pmf_ext_real fun ⟨y, u⟩ ↦ ?_
      rw [pmfReal_fullYU, pmfReal_fullYU, Fin.sum_univ_two,
        hsum_two (fun x ↦ pmfReal (channelJoint pX pYX) (x, y) * pmfReal (W (x, y)) u)
          (fun x hx0 ↦ by
            rw [pmfReal_channelJoint, (pmfReal_eq_zero_iff _ _).2 hx0, zero_mul, zero_mul])]
      simp [pX', pYX', W', f, pmfReal_channelJoint]
    have hXU'_0 : mutualInfo2 (fullXU (channelJoint pX' pYX') W') = 0 := by
      rw [mutualInfo2_eq_zero_iff, jointFst_fullXU, jointSnd_fullXU, jointFst_channelJoint]
      intro i u
      have hi := (mutualInfo2_eq_zero_iff _).1 hW0 (f i) u
      rw [jointFst_fullXU, jointSnd_fullXU, jointFst_channelJoint] at hi
      rw [pmfReal_fullXU, hU_eq]
      dsimp only [pX', pYX', W']
      rw [pmfReal_pmfOfReal]
      simpa [pmfReal_fullXU, pmfReal_channelJoint] using hi
    rw [← hYU_eq]
    exact le_fullTradeoff hXU'_0.le
  refine hle_two.trans_eq ?_
  rw [fullTradeoff_zero_eq_of_card_two (by decide) (channelJoint pX' pYX'), ← hsnd_eq,
    jointFst_channelJoint, entropy2_fin2]
  have hpX'0 : pmfReal pX' 0 = pmfReal pX x_a := by simp [pX', f]
  rw [hpX'0]
  have hinf : ∀ y : Y,
      (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦
        condProbYX (channelJoint pX' pYX') y i) =
      min (pmfReal (pYX x_a) y) (pmfReal (pYX x_b) y) := fun y ↦ by
    have hc0 : condProbYX (channelJoint pX' pYX') y 0 = pmfReal (pYX x_a) y := by
      rw [condProbYX_apply, pmfReal_channelJoint, jointFst_channelJoint]
      dsimp only [pX', pYX', f]
      simp only [↓reduceIte, pmfReal_pmfOfReal]
      exact mul_div_cancel_left₀ _ ((pmfReal_pos_iff _ _).2 ha).ne'
    have hc1 : condProbYX (channelJoint pX' pYX') y 1 = pmfReal (pYX x_b) y := by
      rw [condProbYX_apply, pmfReal_channelJoint, jointFst_channelJoint]
      dsimp only [pX', pYX', f]
      simp only [one_ne_zero, ↓reduceIte, pmfReal_pmfOfReal]
      exact mul_div_cancel_left₀ _ ((pmfReal_pos_iff _ _).2 hb).ne'
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
    · rw [← hc0, ← hc1]
      exact le_min (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.inf'_le _ (Finset.mem_univ 1))
    · fin_cases i <;> dsimp
      · rw [hc0]; exact min_le_left _ _
      · rw [hc1]; exact min_le_right _ _
  simp_rw [hinf]

/-- Prior invariance of the optimal zero-leakage mechanism when $(|\mathcal{X}|, |\mathcal{Y}|) =
(3, 2)$: for fixed $p_{Y \mid X}$, `alg1Channel pYX` depends only on $p_{Y \mid X}$ and attains
both $I(X; U) = 0$ and $I(Y; U) = G_0(p_X \cdot p_{Y \mid X})$ for every prior $p_X$. -/
theorem fullOptimal_prior_invariant_of_card_three_two [Fintype X] [Nonempty X] [Fintype Y]
    [Nonempty Y] [DecidableEq Y] (hX : Fintype.card X = 3) (hY : Fintype.card Y = 2)
    (pYX : X → PMF Y) (pX : PMF X) :
    mutualInfo2 (fullXU (channelJoint pX pYX) (alg1Channel pYX)) = 0 ∧
      mutualInfo2 (fullYU (channelJoint pX pYX) (alg1Channel pYX)) =
        fullTradeoff (channelJoint pX pYX) 0 := by
  classical
  refine ⟨mutualInfo2_fullXU_alg1Channel pYX pX, ?_⟩
  by_cases hx_full : ∀ x : X, pX x ≠ 0
  · have hx : ∀ x : X, jointFst (channelJoint pX pYX) x ≠ 0 := by
      rw [jointFst_channelJoint]; exact hx_full
    have hkern : condKernelYX (channelJoint pX pYX) = pYX := funext fun x ↦ pmf_ext_real fun y ↦ by
      rw [pmfReal_condKernelYX_of_ne _ (hx x), condProbYX_apply, pmfReal_channelJoint,
        jointFst_channelJoint, mul_div_cancel_left₀ _ ((pmfReal_pos_iff _ _).2 (hx_full x)).ne']
    have hopt := alg1_optimal_of_card_three_two hX hY (channelJoint pX pYX) hx
    rwa [hkern] at hopt
  · push Not at hx_full
    obtain ⟨x₀, hx₀⟩ := hx_full
    obtain ⟨x₁, x₂, x₃, y₁, y₂, hx12, hx13, hx23, hy12, hmin1, hmin2⟩ :=
      exists_ordered_triple_of_kernel_three_two hX hY pYX
    have hunivX : (Finset.univ : Finset X) = {x₁, x₂, x₃} :=
      (Finset.eq_univ_of_card {x₁, x₂, x₃} (by
        rw [Finset.card_insert_of_notMem (by simp [hx12, hx13]), Finset.card_pair hx23, hX])).symm
    have hunivY : (Finset.univ : Finset Y) = {y₁, y₂} :=
      (Finset.eq_univ_of_card {y₁, y₂} (by rw [Finset.card_pair hy12, hY])).symm
    have hsumY : ∀ x : X, pmfReal (pYX x) y₁ + pmfReal (pYX x) y₂ = 1 := fun x ↦ by
      rw [← Finset.sum_pair hy12, ← hunivY, sum_pmfReal_eq_one]
    have hle := le_fullTradeoff (mutualInfo2_fullXU_alg1Channel pYX pX).le
    have hmi_alg : mutualInfo2 (fullYU (channelJoint pX pYX) (alg1Channel pYX)) =
        entropy2 (jointSnd (channelJoint pX pYX)) -
          (pmfReal (pYX x₃) y₁ - pmfReal (pYX x₁) y₁) * binEntropy2 (pmfReal pX x₁) -
          (pmfReal (pYX x₃) y₂ - pmfReal (pYX x₂) y₂) * binEntropy2 (pmfReal pX x₂) := by
      rw [mutualInfo2_eq_entropy_sub_condEntropy, jointFst_fullYU,
        condEntropy2_alg1Channel_of_card_three_two hX hY pYX pX hx12 hx13 hx23 hy12 hmin1 hmin2]
      ring
    have hface : ∀ {a b : X} (hab : a ≠ b) (hsupp : ∀ x, x ≠ a → x ≠ b → pX x = 0),
        (entropy2 (jointSnd (channelJoint pX pYX)) -
          (1 - (min (pmfReal (pYX a) y₁) (pmfReal (pYX b) y₁) +
            min (pmfReal (pYX a) y₂) (pmfReal (pYX b) y₂))) * binEntropy2 (pmfReal pX a) =
          mutualInfo2 (fullYU (channelJoint pX pYX) (alg1Channel pYX))) →
        mutualInfo2 (fullYU (channelJoint pX pYX) (alg1Channel pYX)) =
          fullTradeoff (channelJoint pX pYX) 0 := fun {a b} hab hsupp heq ↦ by
      by_cases ha : pX a = 0
      · exact fullOptimal_alg1Channel_of_subsingleton_support pYX pX b
          (fun x hxb ↦ by by_cases hxa : x = a <;> [exact hxa ▸ ha; exact hsupp x hxa hxb])
      · by_cases hb : pX b = 0
        · exact fullOptimal_alg1Channel_of_subsingleton_support pYX pX a
            (fun x hxa ↦ by by_cases hxb : x = b <;> [exact hxb ▸ hb; exact hsupp x hxa hxb])
        · have hup := fullTradeoff_zero_le_of_two_support pYX pX hab hsupp ha hb
          rw [hunivY, Finset.sum_pair hy12] at hup
          exact le_antisymm hle (hup.trans_eq heq)
    have hmemX : ∀ x : X, x = x₁ ∨ x = x₂ ∨ x = x₃ := fun x ↦ by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        (hunivX ▸ Finset.mem_univ x : x ∈ ({x₁, x₂, x₃} : Finset X))
    rcases hmemX x₀ with hx0_eq | hx0_eq | hx0_eq <;> rw [hx0_eq] at hx₀
    · refine hface hx23 (fun x h2 h3 ↦ (hmemX x).elim (fun h ↦ h ▸ hx₀)
        (fun h ↦ h.elim (fun h ↦ absurd h h2) (fun h ↦ absurd h h3))) ?_
      rw [min_eq_right (by linarith [hmin2 x₃, hsumY x₂, hsumY x₃]), min_eq_left (hmin2 x₃),
        hmi_alg, (pmfReal_eq_zero_iff _ _).2 hx₀, binEntropy2_zero,
        show 1 - (pmfReal (pYX x₃) y₁ + pmfReal (pYX x₂) y₂) =
          pmfReal (pYX x₃) y₂ - pmfReal (pYX x₂) y₂ by linarith [hsumY x₃]]
      ring
    · refine hface hx13 (fun x h1 h3 ↦ (hmemX x).elim (fun h ↦ absurd h h1)
        (fun h ↦ h.elim (fun h ↦ h ▸ hx₀) (fun h ↦ absurd h h3))) ?_
      rw [min_eq_left (hmin1 x₃), min_eq_right (by linarith [hmin1 x₃, hsumY x₁, hsumY x₃]),
        hmi_alg, (pmfReal_eq_zero_iff _ _).2 hx₀, binEntropy2_zero,
        show 1 - (pmfReal (pYX x₁) y₁ + pmfReal (pYX x₃) y₂) =
          pmfReal (pYX x₃) y₁ - pmfReal (pYX x₁) y₁ by linarith [hsumY x₃]]
      ring
    · refine hface hx12 (fun x h1 h2 ↦ (hmemX x).elim (fun h ↦ absurd h h1)
        (fun h ↦ h.elim (fun h ↦ absurd h h2) (fun h ↦ h ▸ hx₀))) ?_
      have hp3_zero : pmfReal pX x₃ = 0 := (pmfReal_eq_zero_iff _ _).2 hx₀
      have hsumX := sum_pmfReal_eq_one pX
      rw [hunivX, Finset.sum_insert (by simp [hx12, hx13]), Finset.sum_pair hx23, hp3_zero] at hsumX
      rw [min_eq_left (hmin1 x₂), min_eq_right (hmin2 x₁), hmi_alg,
        show pmfReal pX x₂ = 1 - pmfReal pX x₁ by linarith, binEntropy2_one_sub,
        show 1 - (pmfReal (pYX x₁) y₁ + pmfReal (pYX x₂) y₂) =
          (pmfReal (pYX x₃) y₁ - pmfReal (pYX x₁) y₁) +
            (pmfReal (pYX x₃) y₂ - pmfReal (pYX x₂) y₂) by linarith [hsumY x₃]]
      ring

end Corollary3_1

/-! ### Concavity in $p_{Y \mid X}$ and Convexity in $p_X$ (`Theorem 4`) -/

section Theorem4

private lemma pmfReal_map_inl {α β : Type*} (p : PMF α) (a : α) :
    pmfReal (p.map Sum.inl : PMF (α ⊕ β)) (Sum.inl a) = pmfReal p a := by
  classical simp [pmfReal_def, PMF.map_apply]

private lemma pmfReal_map_inl_inr {α β : Type*} (p : PMF α) (b : β) :
    pmfReal (p.map Sum.inl : PMF (α ⊕ β)) (Sum.inr b) = 0 := by simp [pmfReal_def, PMF.map_apply]

private lemma pmfReal_map_inr {α β : Type*} (p : PMF β) (b : β) :
    pmfReal (p.map Sum.inr : PMF (α ⊕ β)) (Sum.inr b) = pmfReal p b := by
  classical simp [pmfReal_def, PMF.map_apply]

private lemma pmfReal_map_inr_inl {α β : Type*} (p : PMF β) (a : α) :
    pmfReal (p.map Sum.inr : PMF (α ⊕ β)) (Sum.inl a) = 0 := by simp [pmfReal_def, PMF.map_apply]

private def prodSumEquiv (α β : Type*) : (α × β) ⊕ (α × β) ≃ α × (β ⊕ β) where
  toFun := Sum.elim (fun p ↦ (p.1, Sum.inl p.2)) (fun p ↦ (p.1, Sum.inr p.2))
  invFun p := Sum.elim (fun u ↦ Sum.inl (p.1, u)) (fun u ↦ Sum.inr (p.1, u)) p.2
  left_inv p := by cases p <;> rfl
  right_inv := fun ⟨_, z⟩ ↦ by cases z <;> rfl

private lemma entropy2_sum_mix_local [Fintype U] [Fintype V] {a b : ℝ≥0} (hab : a + b = 1)
    (p₁ : PMF U) (p₂ : PMF V) :
    entropy2 ((p₁.map Sum.inl).mix hab (p₂.map Sum.inr)) =
      (a : ℝ) * entropy2 p₁ + (b : ℝ) * entropy2 p₂ + binEntropy2 a := by
  let p : PMF (U ⊕ V) := (p₁.map Sum.inl).mix hab (p₂.map Sum.inr)
  have hmul : ∀ c t : ℝ, 0 ≤ c → 0 ≤ t →
      Real.negMulLog (c * t) = c * Real.negMulLog t + Real.negMulLog c * t := fun c t hc ht ↦ by
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp
    · rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp
      · rw [Real.negMulLog, Real.negMulLog, Real.negMulLog, Real.log_mul hc_pos.ne' ht_pos.ne']
        ring
  have hL : ∀ u : U, Real.negMulLog (pmfReal p (Sum.inl u)) =
      (a : ℝ) * Real.negMulLog (pmfReal p₁ u) + Real.negMulLog a * pmfReal p₁ u := fun u ↦ by
    have hp : pmfReal p (Sum.inl u) = (a : ℝ) * pmfReal p₁ u := by
      rw [pmfReal_mix, pmfReal_map_inl, pmfReal_map_inr_inl, mul_zero, add_zero]
    exact hp ▸ hmul _ _ a.2 (pmfReal_nonneg _ _)
  have hR : ∀ v : V, Real.negMulLog (pmfReal p (Sum.inr v)) =
      (b : ℝ) * Real.negMulLog (pmfReal p₂ v) + Real.negMulLog b * pmfReal p₂ v := fun v ↦ by
    have hp : pmfReal p (Sum.inr v) = (b : ℝ) * pmfReal p₂ v := by
      rw [pmfReal_mix, pmfReal_map_inl_inr, pmfReal_map_inr, mul_zero, zero_add]
    exact hp ▸ hmul _ _ b.2 (pmfReal_nonneg _ _)
  dsimp only [p] at hL hR
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  rw [entropy2_def, entropy2_def, entropy2_def, binEntropy2_eq_negMulLog, Fintype.sum_sum_type]
  simp_rw [hL, hR]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_pmfReal_eq_one, sum_pmfReal_eq_one, mul_one, mul_one,
    eq_sub_of_add_eq' hab_r]
  ring

/-- Concavity of $G_\epsilon(p_X \cdot p_{Y \mid X})$ as a function of the conditional channel
$p_{Y \mid X}$ for fixed privacy budget $\epsilon \ge 0$ and input distribution $p_X$. -/
theorem fullTradeoff_concave_in_channel [Fintype X] [Fintype Y]
    (pX : PMF X) {ε : ℝ} (hε : 0 ≤ ε) {a b : ℝ≥0} (hab : a + b = 1)
    (pYX₁ pYX₂ : X → PMF Y) :
    (a : ℝ) * fullTradeoff (channelJoint pX pYX₁) ε +
      (b : ℝ) * fullTradeoff (channelJoint pX pYX₂) ε ≤
      fullTradeoff (channelJoint pX (channelMix a b hab pYX₁ pYX₂)) ε := by
  classical
  let pXY₁ := channelJoint pX pYX₁
  let pXY₂ := channelJoint pX pYX₂
  let pYX := channelMix a b hab pYX₁ pYX₂
  let pXY := channelJoint pX pYX
  obtain ⟨W₁, hW₁X, hW₁Y⟩ := exists_fullTradeoff_maximizer pXY₁ hε
  obtain ⟨W₂, hW₂X, hW₂Y⟩ := exists_fullTradeoff_maximizer pXY₂ hε
  let U := Fin (Fintype.card (X × Y) + 3)
  let α : X × Y → ℝ≥0 := fun ⟨x, y⟩ ↦
    if (pYX x) y ≠ 0 then ⟨(a : ℝ) * pmfReal (pYX₁ x) y / pmfReal (pYX x) y,
      div_nonneg (mul_nonneg a.2 (pmfReal_nonneg _ _)) (pmfReal_nonneg _ _)⟩ else 1
  let β : X × Y → ℝ≥0 := fun ⟨x, y⟩ ↦
    if (pYX x) y ≠ 0 then ⟨(b : ℝ) * pmfReal (pYX₂ x) y / pmfReal (pYX x) y,
      div_nonneg (mul_nonneg b.2 (pmfReal_nonneg _ _)) (pmfReal_nonneg _ _)⟩ else 0
  have hmix_y : ∀ x y, pmfReal (pYX x) y =
      (a : ℝ) * pmfReal (pYX₁ x) y + (b : ℝ) * pmfReal (pYX₂ x) y :=
    fun x y ↦ pmfReal_mix hab (pYX₁ x) (pYX₂ x) y
  have hαβ : ∀ z : X × Y, α z + β z = 1 := fun ⟨x, y⟩ ↦ by
    ext; dsimp only [α, β]
    by_cases hy : (pYX x) y = 0
    · simp [hy]
    · simp only [hy, ne_eq, not_false_eq_true, ↓reduceIte]
      change (a : ℝ) * pmfReal (pYX₁ x) y / pmfReal (pYX x) y +
        (b : ℝ) * pmfReal (pYX₂ x) y / pmfReal (pYX x) y = 1
      rw [← add_div, ← hmix_y x y, div_self ((pmfReal_pos_iff _ _).2 hy).ne']
  let W : X × Y → PMF (U ⊕ U) := fun z ↦
    ((W₁ z).map Sum.inl).mix (hαβ z) ((W₂ z).map Sum.inr)
  have hbranch : ∀ {c : ℝ≥0} {q : X → PMF Y} {Wq : X × Y → PMF U} {γ : X × Y → ℝ≥0}
      (hle : ∀ x y, (c : ℝ) * pmfReal (q x) y ≤ pmfReal (pYX x) y)
      (hγ : ∀ x y, (pYX x) y ≠ 0 → (γ (x, y) : ℝ) = (c : ℝ) * pmfReal (q x) y / pmfReal (pYX x) y)
      (x : X) (y : Y) (u : U),
      pmfReal pX x * pmfReal (pYX x) y * ((γ (x, y) : ℝ) * pmfReal (Wq (x, y)) u) =
        (c : ℝ) * pmfReal (fullJoint (channelJoint pX q) Wq) ((x, y), u) :=
    fun {c q Wq γ} hle hγ x y u ↦ by
      rw [pmfReal_fullJoint, pmfReal_channelJoint]
      by_cases hy : (pYX x) y = 0
      · have hyr : pmfReal (pYX x) y = 0 := (pmfReal_eq_zero_iff _ _).2 hy
        have hle' := hle x y; rw [hyr] at hle'
        have hc0 : (c : ℝ) * pmfReal (q x) y = 0 :=
          le_antisymm hle' (mul_nonneg c.2 (pmfReal_nonneg _ _))
        rw [hyr, mul_zero, zero_mul,
          show (c : ℝ) * (pmfReal pX x * pmfReal (q x) y * pmfReal (Wq (x, y)) u) =
            pmfReal pX x * ((c : ℝ) * pmfReal (q x) y) * pmfReal (Wq (x, y)) u by ring,
          hc0, mul_zero, zero_mul]
      · rw [hγ x y hy]; field_simp [((pmfReal_pos_iff _ _).2 hy).ne']
  have hjoint_inl : ∀ (x : X) (y : Y) (u : U), pmfReal (fullJoint pXY W) ((x, y), Sum.inl u) =
      (a : ℝ) * pmfReal (fullJoint pXY₁ W₁) ((x, y), u) := fun x y u ↦ by
    rw [pmfReal_fullJoint, pmfReal_channelJoint]; dsimp only [W]
    rw [pmfReal_mix, pmfReal_map_inl, pmfReal_map_inr_inl, mul_zero, add_zero]
    exact hbranch (fun x y ↦ by
        rw [hmix_y]; exact le_add_of_nonneg_right (mul_nonneg b.2 (pmfReal_nonneg _ _)))
      (fun x y hy ↦ by dsimp only [α]; simp only [hy, ne_eq, not_false_eq_true, ↓reduceIte]; rfl)
      x y u
  have hjoint_inr : ∀ (x : X) (y : Y) (u : U), pmfReal (fullJoint pXY W) ((x, y), Sum.inr u) =
      (b : ℝ) * pmfReal (fullJoint pXY₂ W₂) ((x, y), u) := fun x y u ↦ by
    rw [pmfReal_fullJoint, pmfReal_channelJoint]; dsimp only [W]
    rw [pmfReal_mix, pmfReal_map_inl_inr, pmfReal_map_inr, mul_zero, zero_add]
    exact hbranch (fun x y ↦ by
        rw [hmix_y]; exact le_add_of_nonneg_left (mul_nonneg a.2 (pmfReal_nonneg _ _)))
      (fun x y hy ↦ by dsimp only [β]; simp only [hy, ne_eq, not_false_eq_true, ↓reduceIte]; rfl)
      x y u
  have hU_eq : fullU pXY W =
      ((fullU pXY₁ W₁).map Sum.inl).mix hab ((fullU pXY₂ W₂).map Sum.inr) :=
    pmf_ext_real fun z ↦ by
      rw [pmfReal_fullU, pmfReal_mix]
      rcases z with u | u
      · rw [pmfReal_map_inl, pmfReal_map_inr_inl, mul_zero, add_zero, pmfReal_fullU]
        simp_rw [← pmfReal_fullJoint, hjoint_inl, pmfReal_fullJoint, ← Finset.mul_sum]
      · rw [pmfReal_map_inl_inr, pmfReal_map_inr, mul_zero, zero_add, pmfReal_fullU]
        simp_rw [← pmfReal_fullJoint, hjoint_inr, pmfReal_fullJoint, ← Finset.mul_sum]
  have hXU_eq : fullXU pXY W = (((fullXU pXY₁ W₁).map Sum.inl).mix hab
      ((fullXU pXY₂ W₂).map Sum.inr)).map (prodSumEquiv X U) :=
    pmf_ext_real fun ⟨x, z⟩ ↦ by
      rw [pmfReal_map_equiv, pmfReal_fullXU, pmfReal_mix]
      rcases z with u | u <;> simp only [prodSumEquiv, Equiv.coe_fn_symm_mk, Sum.elim_inl,
        Sum.elim_inr, pmfReal_map_inl, pmfReal_map_inr_inl, pmfReal_map_inl_inr, pmfReal_map_inr,
        mul_zero, add_zero, zero_add, pmfReal_fullXU]
      · simp_rw [← pmfReal_fullJoint, hjoint_inl, ← Finset.mul_sum]
      · simp_rw [← pmfReal_fullJoint, hjoint_inr, ← Finset.mul_sum]
  have hYU_eq : fullYU pXY W = (((fullYU pXY₁ W₁).map Sum.inl).mix hab
      ((fullYU pXY₂ W₂).map Sum.inr)).map (prodSumEquiv Y U) :=
    pmf_ext_real fun ⟨y, z⟩ ↦ by
      rw [pmfReal_map_equiv, pmfReal_fullYU, pmfReal_mix]
      rcases z with u | u <;> simp only [prodSumEquiv, Equiv.coe_fn_symm_mk, Sum.elim_inl,
        Sum.elim_inr, pmfReal_map_inl, pmfReal_map_inr_inl, pmfReal_map_inl_inr, pmfReal_map_inr,
        mul_zero, add_zero, zero_add, pmfReal_fullYU]
      · simp_rw [← pmfReal_fullJoint, hjoint_inl, ← Finset.mul_sum]
      · simp_rw [← pmfReal_fullJoint, hjoint_inr, ← Finset.mul_sum]
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hW_leak : mutualInfo2 (fullXU pXY W) ≤ ε := by
    have hmi : mutualInfo2 (fullXU pXY W) =
        (a : ℝ) * mutualInfo2 (fullXU pXY₁ W₁) + (b : ℝ) * mutualInfo2 (fullXU pXY₂ W₂) := by
      rw [mutualInfo2_def, mutualInfo2_def, mutualInfo2_def, jointFst_fullXU, jointSnd_fullXU,
        jointFst_fullXU, jointSnd_fullXU, jointFst_fullXU, jointSnd_fullXU]
      dsimp only [pXY, pXY₁, pXY₂]
      rw [jointFst_channelJoint, jointFst_channelJoint, jointFst_channelJoint, hU_eq, hXU_eq,
        entropy2_map_equiv (prodSumEquiv X U), entropy2_sum_mix_local hab,
        entropy2_sum_mix_local hab]
      have h1 : entropy2 pX = ((a : ℝ) + (b : ℝ)) * entropy2 pX := by rw [hab_r, one_mul]
      conv_lhs => enter [1, 1]; rw [h1]
      dsimp only [pXY₁, pXY₂]; ring
    rw [hmi]
    calc (a : ℝ) * mutualInfo2 (fullXU pXY₁ W₁) + (b : ℝ) * mutualInfo2 (fullXU pXY₂ W₂)
        ≤ (a : ℝ) * ε + (b : ℝ) * ε := by gcongr
      _ = ε := by rw [← add_mul, hab_r, one_mul]
  have hsnd_mix : jointSnd pXY = (jointSnd pXY₁).mix hab (jointSnd pXY₂) :=
    pmf_ext_real fun y ↦ by
      rw [pmfReal_mix, pmfReal_jointSnd, pmfReal_jointSnd, pmfReal_jointSnd]
      simp_rw [show ∀ x : X, pmfReal pXY (x, y) = (a : ℝ) * pmfReal pXY₁ (x, y) +
          (b : ℝ) * pmfReal pXY₂ (x, y) from fun x ↦ by
        rw [pmfReal_channelJoint, pmfReal_channelJoint, pmfReal_channelJoint, hmix_y x y]; ring,
        Finset.sum_add_distrib, ← Finset.mul_sum]
  have hW_util : (a : ℝ) * fullTradeoff pXY₁ ε + (b : ℝ) * fullTradeoff pXY₂ ε ≤
      mutualInfo2 (fullYU pXY W) := by
    rw [← hW₁Y, ← hW₂Y, mutualInfo2_def, mutualInfo2_def, mutualInfo2_def,
      jointFst_fullYU, jointSnd_fullYU, jointFst_fullYU, jointSnd_fullYU,
      jointFst_fullYU, jointSnd_fullYU, hsnd_mix, hU_eq, hYU_eq,
      entropy2_map_equiv (prodSumEquiv Y U), entropy2_sum_mix_local hab, entropy2_sum_mix_local hab]
    linarith [entropy2_mix_le hab (jointSnd pXY₁) (jointSnd pXY₂)]
  exact hW_util.trans (le_fullTradeoff hW_leak)

private lemma fullYU_prior_mix_mutualInfo2_le [Fintype X] [Fintype Y] [Fintype U]
    (pYX : X → PMF Y) {a b : ℝ≥0} (ha_pos : 0 < a) (hb_pos : 0 < b) (hab : a + b = 1)
    (pX₁ pX₂ : PMF X) (W : X × Y → PMF U)
    (hWX : mutualInfo2 (fullXU (channelJoint (pX₁.mix hab pX₂) pYX) W) = 0) :
    mutualInfo2 (fullXU (channelJoint pX₁ pYX) W) = 0 ∧
      mutualInfo2 (fullXU (channelJoint pX₂ pYX) W) = 0 ∧
      mutualInfo2 (fullYU (channelJoint (pX₁.mix hab pX₂) pYX) W) ≤
        (a : ℝ) * mutualInfo2 (fullYU (channelJoint pX₁ pYX) W) +
          (b : ℝ) * mutualInfo2 (fullYU (channelJoint pX₂ pYX) W) := by
  let pX := pX₁.mix hab pX₂
  let pXY := channelJoint pX pYX
  let pXY₁ := channelJoint pX₁ pYX
  let pXY₂ := channelJoint pX₂ pYX
  have hWX_eq := (mutualInfo2_eq_zero_iff _).1 hWX
  rw [jointFst_fullXU, jointSnd_fullXU, jointFst_channelJoint] at hWX_eq
  have hrow_eq : ∀ (x : X) (u : U), pmfReal pX x ≠ 0 →
      (∑ y : Y, pmfReal (pYX x) y * pmfReal (W (x, y)) u) = pmfReal (fullU pXY W) u :=
    fun x u hx_ne ↦ by
      have h := hWX_eq x u
      rw [pmfReal_fullXU] at h; simp_rw [pmfReal_channelJoint, mul_assoc, ← Finset.mul_sum] at h
      exact mul_left_cancel₀ hx_ne h
  have hU_invar : ∀ (q : PMF X) (u : U), (∀ x, pmfReal pX x = 0 → pmfReal q x = 0) →
      pmfReal (fullU (channelJoint q pYX) W) u = pmfReal (fullU pXY W) u := fun q u hq0 ↦ by
    rw [pmfReal_fullU]; simp_rw [pmfReal_channelJoint, mul_assoc, ← Finset.mul_sum]
    have hterm : ∀ x : X, pmfReal q x * (∑ y : Y, pmfReal (pYX x) y * pmfReal (W (x, y)) u) =
        pmfReal q x * pmfReal (fullU pXY W) u := fun x ↦ by
      by_cases hx0 : pmfReal pX x = 0 <;> [rw [hq0 x hx0, zero_mul, zero_mul]; rw [hrow_eq x u hx0]]
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.sum_mul, sum_pmfReal_eq_one, one_mul]
  have hleak : ∀ (q : PMF X), (∀ x, pmfReal pX x = 0 → pmfReal q x = 0) →
      mutualInfo2 (fullXU (channelJoint q pYX) W) = 0 := fun q hq0 ↦ by
    rw [mutualInfo2_eq_zero_iff, jointFst_fullXU, jointSnd_fullXU, jointFst_channelJoint]
    intro x u; rw [pmfReal_fullXU, hU_invar q u hq0]
    simp_rw [pmfReal_channelJoint, mul_assoc, ← Finset.mul_sum]
    by_cases hx0 : pmfReal pX x = 0 <;> [rw [hq0 x hx0, zero_mul, zero_mul]; rw [hrow_eq x u hx0]]
  have hpX1_van : ∀ x : X, pmfReal pX x = 0 → pmfReal pX₁ x = 0 := fun x hx0 ↦ by
    have hle : (a : ℝ) * pmfReal pX₁ x ≤ pmfReal pX x := by
      rw [pmfReal_mix]; exact le_add_of_nonneg_right (mul_nonneg b.2 (pmfReal_nonneg _ _))
    rw [hx0] at hle
    exact (mul_eq_zero.1 (le_antisymm hle
      (mul_nonneg a.2 (pmfReal_nonneg _ _)))).resolve_left (NNReal.coe_pos.mpr ha_pos).ne'
  have hpX2_van : ∀ x : X, pmfReal pX x = 0 → pmfReal pX₂ x = 0 := fun x hx0 ↦ by
    have hle : (b : ℝ) * pmfReal pX₂ x ≤ pmfReal pX x := by
      rw [pmfReal_mix]; exact le_add_of_nonneg_left (mul_nonneg a.2 (pmfReal_nonneg _ _))
    rw [hx0] at hle
    exact (mul_eq_zero.1 (le_antisymm hle
      (mul_nonneg b.2 (pmfReal_nonneg _ _)))).resolve_left (NNReal.coe_pos.mpr hb_pos).ne'
  refine ⟨hleak pX₁ hpX1_van, hleak pX₂ hpX2_van, ?_⟩
  obtain ⟨⟨_, y₀⟩, _⟩ := pXY.support_nonempty
  have : Nonempty Y := ⟨y₀⟩
  let pU := fullU pXY W
  let S₁ := (fullYU pXY₁ W).map Prod.swap
  let S₂ := (fullYU pXY₂ W).map Prod.swap
  let S := (fullYU pXY W).map Prod.swap
  have hfst_swap : ∀ Q : PMF (Y × U), jointFst (Q.map Prod.swap) = jointSnd Q := fun Q ↦ by
    rw [jointFst_def, jointSnd_def, PMF.map_comp]; rfl
  have hS₁ : S₁ = channelJoint pU (condKernelYX S₁) := by
    rw [← show jointFst S₁ = pU from by
      rw [hfst_swap, jointSnd_fullYU]; exact pmf_ext_real fun u ↦ hU_invar pX₁ u hpX1_van,
      channelJoint_condKernelYX]
  have hS₂ : S₂ = channelJoint pU (condKernelYX S₂) := by
    rw [← show jointFst S₂ = pU from by
      rw [hfst_swap, jointSnd_fullYU]; exact pmf_ext_real fun u ↦ hU_invar pX₂ u hpX2_van,
      channelJoint_condKernelYX]
  have hswap_real : ∀ (Q : PMF (Y × U)) (u : U) (y : Y),
      pmfReal (Q.map Prod.swap) (u, y) = pmfReal Q (y, u) := fun Q u y ↦ by
    rw [show Q.map Prod.swap = Q.map (Equiv.prodComm Y U) from rfl, pmfReal_map_equiv]; rfl
  have hS : S = channelJoint pU (channelMix a b hab (condKernelYX S₁) (condKernelYX S₂)) :=
    pmf_ext_real fun ⟨u, y⟩ ↦ by
      have hcm : channelMix a b hab (condKernelYX S₁) (condKernelYX S₂) u =
          (condKernelYX S₁ u).mix hab (condKernelYX S₂ u) := rfl
      rw [hswap_real, pmfReal_channelJoint, hcm, pmfReal_mix, mul_add, ← mul_assoc, ← mul_assoc,
        mul_comm (pmfReal pU u) (a : ℝ), mul_comm (pmfReal pU u) (b : ℝ), mul_assoc, mul_assoc,
        ← pmfReal_channelJoint, ← pmfReal_channelJoint, ← hS₁, ← hS₂, hswap_real, hswap_real,
        pmfReal_fullYU, pmfReal_fullYU, pmfReal_fullYU]
      simp_rw [show ∀ x : X, pmfReal pXY (x, y) * pmfReal (W (x, y)) u =
          (a : ℝ) * (pmfReal pXY₁ (x, y) * pmfReal (W (x, y)) u) +
            (b : ℝ) * (pmfReal pXY₂ (x, y) * pmfReal (W (x, y)) u) from fun x ↦ by
        rw [pmfReal_channelJoint, pmfReal_channelJoint, pmfReal_channelJoint, pmfReal_mix]; ring,
        Finset.sum_add_distrib, ← Finset.mul_sum]
  have hconv := mutualInfo2_channelJoint_mix_le pU hab (condKernelYX S₁) (condKernelYX S₂)
  rwa [← hS, ← hS₁, ← hS₂, mutualInfo2_swap, mutualInfo2_swap, mutualInfo2_swap] at hconv

private lemma convex_in_prior_of_pos (f : PMF X → ℝ)
    (hpos : ∀ {a b : ℝ≥0}, 0 < a → 0 < b → (hab : a + b = 1) → ∀ p₁ p₂ : PMF X,
      f (p₁.mix hab p₂) ≤ (a : ℝ) * f p₁ + (b : ℝ) * f p₂)
    {a b : ℝ≥0} (hab : a + b = 1) (p₁ p₂ : PMF X) :
    f (p₁.mix hab p₂) ≤ (a : ℝ) * f p₁ + (b : ℝ) * f p₂ := by
  rcases eq_or_lt_of_le a.2 with ha0 | ha_pos
  · have ha' : a = 0 := Subtype.ext ha0.symm; subst ha'
    have hb' : b = 1 := by simpa using hab
    subst hb'
    rw [show p₁.mix hab p₂ = p₂ from pmf_ext_real fun _ ↦ by simp [pmfReal_mix]]; simp
  · rcases eq_or_lt_of_le b.2 with hb0 | hb_pos
    · have hb' : b = 0 := Subtype.ext hb0.symm; subst hb'
      have ha' : a = 1 := by simpa using hab
      subst ha'
      rw [show p₁.mix hab p₂ = p₁ from pmf_ext_real fun _ ↦ by simp [pmfReal_mix]]; simp
    · exact hpos ha_pos hb_pos hab p₁ p₂

/-- Convexity of $G_0(p_X \cdot p_{Y \mid X})$ as a function of the prior $p_X$ for fixed
conditional distribution $p_{Y \mid X}$. -/
theorem fullTradeoff_zero_convex_in_prior [Fintype X] [Fintype Y]
    (pYX : X → PMF Y) {a b : ℝ≥0} (hab : a + b = 1) (pX₁ pX₂ : PMF X) :
    fullTradeoff (channelJoint (pX₁.mix hab pX₂) pYX) 0 ≤
      (a : ℝ) * fullTradeoff (channelJoint pX₁ pYX) 0 +
        (b : ℝ) * fullTradeoff (channelJoint pX₂ pYX) 0 := by
  refine convex_in_prior_of_pos (fun pX ↦ fullTradeoff (channelJoint pX pYX) 0)
    (fun {a' b'} ha_pos hb_pos hab' q₁ q₂ ↦ ?_) hab pX₁ pX₂
  obtain ⟨W, hWX_le, hWY⟩ :=
    exists_fullTradeoff_maximizer (channelJoint (q₁.mix hab' q₂) pYX) le_rfl
  obtain ⟨h1, h2, hconv⟩ := fullYU_prior_mix_mutualInfo2_le pYX ha_pos hb_pos hab' q₁ q₂ W
    (le_antisymm hWX_le (mutualInfo2_nonneg _))
  rw [hWY] at hconv
  exact hconv.trans (add_le_add (mul_le_mul_of_nonneg_left (le_fullTradeoff h1.le) a'.2)
    (mul_le_mul_of_nonneg_left (le_fullTradeoff h2.le) b'.2))

/-- Convexity of $g_0(p_X \cdot p_{Y \mid X})$ as a function of the prior $p_X$ for fixed
conditional distribution $p_{Y \mid X}$. -/
theorem publicTradeoff_zero_convex_in_prior [Fintype X] [Fintype Y]
    (pYX : X → PMF Y) {a b : ℝ≥0} (hab : a + b = 1) (pX₁ pX₂ : PMF X) :
    publicTradeoff (channelJoint (pX₁.mix hab pX₂) pYX) 0 ≤
      (a : ℝ) * publicTradeoff (channelJoint pX₁ pYX) 0 +
        (b : ℝ) * publicTradeoff (channelJoint pX₂ pYX) 0 := by
  refine convex_in_prior_of_pos (fun pX ↦ publicTradeoff (channelJoint pX pYX) 0)
    (fun {a' b'} ha_pos hb_pos hab' q₁ q₂ ↦ ?_) hab pX₁ pX₂
  obtain ⟨W, hWX_le, hWY⟩ :=
    exists_publicTradeoff_maximizer (channelJoint (q₁.mix hab' q₂) pYX) le_rfl
  have hWX : mutualInfo2 (fullXU (channelJoint (q₁.mix hab' q₂) pYX) (publicToFull W)) = 0 := by
    rw [← publicXU_def]; exact le_antisymm hWX_le (mutualInfo2_nonneg _)
  obtain ⟨h1, h2, hconv⟩ :=
    fullYU_prior_mix_mutualInfo2_le pYX ha_pos hb_pos hab' q₁ q₂ (publicToFull W) hWX
  rw [← publicXU_def] at h1 h2
  rw [← publicYU_def, ← publicYU_def, ← publicYU_def, hWY] at hconv
  exact hconv.trans (add_le_add (mul_le_mul_of_nonneg_left (le_publicTradeoff h1.le) a'.2)
    (mul_le_mul_of_nonneg_left (le_publicTradeoff h2.le) b'.2))

end Theorem4

end Papers.arxiv_2301_11754
