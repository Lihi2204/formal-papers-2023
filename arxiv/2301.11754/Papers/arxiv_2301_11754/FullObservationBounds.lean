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

public import Papers.arxiv_2301_11754.WaterFillingAlgorithm

/-!
# Binary-Entropy Lower Bound, General Upper Bound, and Cyclic Channel Example

Binary-entropy lower bound for non-constant deterministic pushforwards (`Lemma 2`,
and `Appendix B`), computable general upper bound on $G_0(X, Y)$ (`Theorem 2`, `Eq. (9)`), and
exact evaluation on the cyclic $(K - 1)$-uniform channel (`Example 2`) for `arXiv:2301.11754v1`.

## Main declarations

- `Papers.arxiv_2301_11754.entropy2_map_ge_binEntropy2_min`: lower bound
  $H(f(X)) \ge H_b(\min_{x \in \mathcal{X}} p_X(x))$ for any $f : \mathcal{X} \to \mathcal{Z}$
  whose pushforward takes at least two distinct positive-probability values (`Lemma 2`).
- `Papers.arxiv_2301_11754.fullTradeoff_zero_le`: upper bound
  $G_0(X, Y) \le H(Y) - (1 - \sum_y \min_x p(y \mid x)) H_b(\min_x p_X(x))$ (`Theorem 2`,
  `Eq. (9)`).
- `Papers.arxiv_2301_11754.cyclicUnifChannel`,
  `Papers.arxiv_2301_11754.cyclicUnifChannel_spec`: cyclic $(K - 1)$-uniform channel on
  `Fin K` ($K > 2$) achieving $H(Y \mid X) = \log_2(K - 1)$ and exact tightness of the upper
  bound $G_0(X, Y) = \frac{K - 1}{K} \log_2(K - 1)$ (`Example 2`).

## Source correspondence

- Section III (`Lemma 2`) and `Appendix B`:
  `entropy2_map_ge_binEntropy2_min`.
- Section III (`Theorem 2`, `Eq. (9)`): `fullTradeoff_zero_le`.
- Section III (`Example 2`): `cyclicUnifChannel`, `cyclicUnifChannel_spec`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2301_11754

variable {X Y Z : Type*}

/-- Binary-entropy lower bound on any non-constant deterministic pushforward $f(X)$:
$H(f(X)) \ge H_b(\min_{x \in \mathcal{X}} p_X(x))$. -/
theorem entropy2_map_ge_binEntropy2_min [Fintype X] [Nonempty X] [Fintype Z]
    (p : PMF X) (f : X → Z)
    (hf : ∃ z₁ z₂ : Z, z₁ ≠ z₂ ∧ 0 < pmfReal (p.map f) z₁ ∧ 0 < pmfReal (p.map f) z₂) :
    binEntropy2 (Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ pmfReal p x) ≤
      entropy2 (p.map f) := by
  classical
  set m := Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ pmfReal p x
  obtain ⟨xStar, _, hxStar⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty fun x : X ↦ pmfReal p x
  have hm_nn : 0 ≤ m := Finset.le_inf' Finset.univ_nonempty _ fun x _ ↦ pmfReal_nonneg p x
  let g : Z → Bool := fun z ↦ decide (z = f xStar)
  have hdp : entropy2 ((p.map f).map g) ≤ entropy2 (p.map f) := entropy2_map_le (p.map f) g
  have hcomp : (p.map f).map g = p.map (g ∘ f) := p.map_comp f g
  rw [hcomp, entropy2_bool] at hdp
  set q := pmfReal (p.map (g ∘ f)) true
  have hq_eq : q = ∑ x ∈ Finset.univ.filter (fun x : X ↦ f x = f xStar), pmfReal p x := by
    dsimp only [q]
    rw [pmfReal_def, PMF.map_apply,
      tsum_eq_sum (s := Finset.univ) (fun x hx ↦ False.elim (hx (Finset.mem_univ x))),
      ENNReal.toReal_sum (fun x _ ↦ by split_ifs <;> simp [p.apply_ne_top]), Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : f x = f xStar
    · simp [g, hx, pmfReal_def]
    · simp [g, hx]
  have h1q_eq : 1 - q =
      ∑ x ∈ Finset.univ.filter (fun x : X ↦ f x ≠ f xStar), pmfReal p x := by
    have hsum : q + ∑ x ∈ Finset.univ.filter (fun x : X ↦ f x ≠ f xStar), pmfReal p x = 1 := by
      rw [hq_eq, Finset.sum_filter_add_sum_filter_not, sum_pmfReal_eq_one]
    linarith
  have hm_le_q : m ≤ q := by
    change (Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ pmfReal p x) ≤ q
    rw [hxStar, hq_eq]
    exact Finset.single_le_sum (fun x _ ↦ pmfReal_nonneg p x)
      (Finset.mem_filter.2 ⟨Finset.mem_univ xStar, rfl⟩)
  have hm_le_1q : m ≤ 1 - q := by
    obtain ⟨z₁, z₂, hz₁₂, hz₁, hz₂⟩ := hf
    have hex_ne : ∃ z : Z, z ≠ f xStar ∧ 0 < pmfReal (p.map f) z := by
      by_cases h1 : z₁ = f xStar
      · exact ⟨z₂, fun h2 ↦ hz₁₂ (h1.trans h2.symm), hz₂⟩
      · exact ⟨z₁, h1, hz₁⟩
    obtain ⟨z, hz_ne, hz_pos⟩ := hex_ne
    have hex_x : ∃ x₁ : X, f x₁ = z ∧ 0 < pmfReal p x₁ := by
      by_contra hno
      push Not at hno
      have h0 : pmfReal (p.map f) z = 0 := by
        rw [pmfReal_def, PMF.map_apply,
          tsum_eq_sum (s := Finset.univ) (fun x hx ↦ False.elim (hx (Finset.mem_univ x))),
          ENNReal.toReal_sum (fun x _ ↦ by split_ifs <;> simp [p.apply_ne_top])]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        split_ifs with hfx
        · rw [← pmfReal_def]; exact le_antisymm (hno x hfx.symm) (pmfReal_nonneg p x)
        · exact ENNReal.toReal_zero
      linarith
    obtain ⟨x₁, hx₁, _⟩ := hex_x
    rw [h1q_eq]
    exact (Finset.inf'_le _ (Finset.mem_univ x₁)).trans
      (Finset.single_le_sum (fun x _ ↦ pmfReal_nonneg p x)
        (Finset.mem_filter.2 ⟨Finset.mem_univ x₁, hx₁ ▸ hz_ne⟩))
  have hbin : binEntropy2 m ≤ binEntropy2 q := by
    rcases le_total q 2⁻¹ with hq_half | hq_half
    · exact binEntropy2_monoOn ⟨hm_nn, hm_le_q.trans hq_half⟩ ⟨hm_nn.trans hm_le_q, hq_half⟩
        hm_le_q
    · rw [← binEntropy2_one_sub q]
      have h1q_half : 1 - q ≤ 2⁻¹ := by linarith
      exact binEntropy2_monoOn ⟨hm_nn, hm_le_1q.trans h1q_half⟩ ⟨hm_nn.trans hm_le_1q, h1q_half⟩
        hm_le_1q
  exact hbin.trans hdp

private lemma map_pos_of_fullJoint_pos {X Y U : Type*} [Finite X]
    {pXY : PMF (X × Y)} {W : X × Y → PMF U} {u : U} (hu : fullU pXY W u ≠ 0)
    (f : X → Y) (x : X) (hp : 0 < pmfReal (fullJoint pXY W) ((x, f x), u))
    (hmap : condPMF (fullYU pXY W) u (by simpa using hu) = (jointFst pXY).map f) :
    0 < pmfReal ((jointFst pXY).map f) (f x) := by
  let _ := Fintype.ofFinite X
  rw [← hmap, pmfReal_condPMF, jointSnd_fullYU,
    div_pos_iff_of_pos_right ((pmfReal_pos_iff _ _).2 hu), pmfReal_fullYU]
  rw [pmfReal_fullJoint] at hp
  exact lt_of_lt_of_le hp
    (Finset.single_le_sum (f := fun x' : X ↦ pmfReal pXY (x', f x) * pmfReal (W (x', f x)) u)
      (fun x' _ ↦ mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _))
      (Finset.mem_univ x))

/-- General upper bound on the zero-leakage full-observation utility-privacy trade-off:
$$G_0(X, Y) \le H(Y) - \left(1 - \sum_{y \in \mathcal{Y}} \min_{x \in \mathcal{X}}
p(y \mid x)\right) H_b\left(\min_{x \in \mathcal{X}} p_X(x)\right).$$ -/
theorem fullTradeoff_zero_le [Fintype X] [Nonempty X] [Fintype Y]
    (pXY : PMF (X × Y)) :
    fullTradeoff pXY 0 ≤ entropy2 (jointSnd pXY) -
      (1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x) *
        binEntropy2
          (Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ pmfReal (jointFst pXY) x) := by
  classical
  by_cases hx : ∀ x : X, jointFst pXY x ≠ 0
  · obtain ⟨W, hWX_le, hWY⟩ := exists_fullTradeoff_maximizer pXY le_rfl
    have hWX : mutualInfo2 (fullXU pXY W) = 0 := le_antisymm hWX_le (mutualInfo2_nonneg _)
    let U := Fin (Fintype.card (X × Y) + 3)
    let Uy : Y → Finset U := fun y ↦
      Finset.univ.filter fun u : U ↦ ∀ x : X, 0 < pmfReal (fullJoint pXY W) ((x, y), u)
    have hUy_disj : Pairwise fun y₁ y₂ ↦ Disjoint (Uy y₁) (Uy y₂) := by
      intro y₁ y₂ hy₁₂
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      obtain ⟨x₀⟩ := ‹Nonempty X›
      have hp₁ : 0 < pmfReal (fullJoint pXY W) ((x₀, y₁), u) := (Finset.mem_filter.1 hu₁).2 x₀
      have hp₂ : 0 < pmfReal (fullJoint pXY W) ((x₀, y₂), u) := (Finset.mem_filter.1 hu₂).2 x₀
      have hu_ne : fullU pXY W u ≠ 0 := fullU_ne_zero_of_fullJoint_pos hp₁
      exact hy₁₂ ((fullOptimal_atom_unique_y hWX hWY (hx x₀) hu_ne).1.unique hp₁ hp₂)
    have hUy_le : ∀ y : Y, (∑ u ∈ Uy y, pmfReal (fullU pXY W) u) ≤
        Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x := by
      intro y
      refine Finset.le_inf' Finset.univ_nonempty _ fun x _ ↦ ?_
      have hx_pos : 0 < pmfReal (jointFst pXY) x := (pmfReal_pos_iff _ _).2 (hx x)
      have hterm : ∀ u ∈ Uy y,
          pmfReal (fullJoint pXY W) ((x, y), u) =
            pmfReal (jointFst pXY) x * pmfReal (fullU pXY W) u := fun u hu_mem ↦ by
        have hp : 0 < pmfReal (fullJoint pXY W) ((x, y), u) := (Finset.mem_filter.1 hu_mem).2 x
        have hu_ne : fullU pXY W u ≠ 0 := fullU_ne_zero_of_fullJoint_pos hp
        have hcond := ((fullOptimal_atom_unique_y hWX hWY (hx x) hu_ne).2.2 y hp).1
        rw [pmfReal_condPMF, jointSnd_fullJoint] at hcond
        rw [← hcond, div_mul_cancel₀ _ ((pmfReal_pos_iff _ _).2 hu_ne).ne']
      have hsum_le : pmfReal (jointFst pXY) x * (∑ u ∈ Uy y, pmfReal (fullU pXY W) u) ≤
          pmfReal pXY (x, y) := by
        rw [Finset.mul_sum]
        calc ∑ u ∈ Uy y, pmfReal (jointFst pXY) x * pmfReal (fullU pXY W) u
            = ∑ u ∈ Uy y, pmfReal (fullJoint pXY W) ((x, y), u) :=
              Finset.sum_congr rfl fun u hu ↦ (hterm u hu).symm
          _ ≤ ∑ u : U, pmfReal (fullJoint pXY W) ((x, y), u) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ pmfReal_nonneg _ _
          _ = pmfReal pXY (x, y) := by
              simp_rw [pmfReal_fullJoint, ← Finset.mul_sum, sum_pmfReal_eq_one, mul_one]
      rw [condProbYX_apply, le_div_iff₀ hx_pos, mul_comm]
      exact hsum_le
    let Utilde : Finset U := Finset.univ.biUnion Uy
    have hUtilde_le : (∑ u ∈ Utilde, pmfReal (fullU pXY W) u) ≤
        ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x := by
      rw [Finset.sum_biUnion (fun y₁ _ y₂ _ hy ↦ hUy_disj hy)]
      exact Finset.sum_le_sum fun y _ ↦ hUy_le y
    set mX := binEntropy2
      (Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ pmfReal (jointFst pXY) x)
    have hmX_nn : 0 ≤ mX := binEntropy2_nonneg
      (Finset.le_inf' Finset.univ_nonempty _ fun x _ ↦ pmfReal_nonneg _ _)
      ((Finset.inf'_le _ (Finset.mem_univ (Nonempty.some inferInstance))).trans
        (pmfReal_le_one _ _))
    have hnot_mem_ge : ∀ u ∉ Utilde, ∀ hu : fullU pXY W u ≠ 0,
        mX ≤ entropy2 (condPMF (fullYU pXY W) u (by simpa using hu)) := by
      intro u hu_not hu
      let f : X → Y := fun x ↦ (fullOptimal_atom_unique_y hWX hWY (hx x) hu).1.exists.choose
      have hf_spec : ∀ x : X, 0 < pmfReal (fullJoint pXY W) ((x, f x), u) :=
        fun x ↦ (fullOptimal_atom_unique_y hWX hWY (hx x) hu).1.exists.choose_spec
      have hcond_map : condPMF (fullYU pXY W) u (by simpa using hu) = (jointFst pXY).map f := by
        refine pmf_ext_real fun y ↦ ?_
        rw [pmfReal_condPMF, jointSnd_fullYU, pmfReal_fullYU]
        have hrow : ∀ x : X, pmfReal (fullJoint pXY W) ((x, y), u) =
            pmfReal (fullU pXY W) u *
              (if f x = y then pmfReal (jointFst pXY) x else 0) := fun x ↦ by
          have huniq := (fullOptimal_atom_unique_y hWX hWY (hx x) hu).2.2 (f x) (hf_spec x)
          rw [pmfReal_condPMF, jointSnd_fullJoint] at huniq
          have hur : pmfReal (fullU pXY W) u ≠ 0 := ((pmfReal_pos_iff _ _).2 hu).ne'
          by_cases hy : f x = y
          · rcases hy with rfl
            rw [ite_eq_left rfl, ← huniq.1, mul_div_cancel₀ _ hur]
          · rw [ite_eq_right hy, mul_zero]
            have h0 := huniq.2 y (Ne.symm hy)
            rw [pmfReal_condPMF, jointSnd_fullJoint, div_eq_zero_iff] at h0
            rcases h0 with hJ0 | hU0
            · exact hJ0
            · exact absurd hU0 hur
        simp_rw [← pmfReal_fullJoint, hrow, ← Finset.mul_sum,
          mul_div_cancel_left₀ _ ((pmfReal_pos_iff _ _).2 hu).ne']
        rw [pmfReal_def, PMF.map_apply,
          tsum_eq_sum (s := Finset.univ) (fun x hx ↦ False.elim (hx (Finset.mem_univ x))),
          ENNReal.toReal_sum (fun x _ ↦ by split_ifs <;> simp [(jointFst pXY).apply_ne_top])]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hy : f x = y
        · rw [ite_eq_left hy, ite_eq_left hy.symm, pmfReal_def]
        · rw [ite_eq_right hy, ite_eq_right (Ne.symm hy), ENNReal.toReal_zero]
      rw [hcond_map]
      refine entropy2_map_ge_binEntropy2_min (jointFst pXY) f ?_
      obtain ⟨x₁⟩ := ‹Nonempty X›
      have hu_not_y : u ∉ Uy (f x₁) := fun hmem ↦
        hu_not (Finset.mem_biUnion.2 ⟨f x₁, Finset.mem_univ _, hmem⟩)
      rw [Finset.mem_filter, eq_true (Finset.mem_univ _), true_and, not_forall] at hu_not_y
      obtain ⟨x₂, hx₂_not⟩ := hu_not_y
      exact ⟨f x₁, f x₂, fun heq ↦ hx₂_not (heq ▸ hf_spec x₂),
        map_pos_of_fullJoint_pos hu f x₁ (hf_spec x₁) hcond_map,
        map_pos_of_fullJoint_pos hu f x₂ (hf_spec x₂) hcond_map⟩
    have hcond_ge :
        (1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x) *
          mX ≤ condEntropy2 (fullYU pXY W) := by
      rw [condEntropy2_fullYU_eq, ← Finset.sum_sdiff (Finset.subset_univ Utilde)]
      have h1 : 0 ≤ ∑ u ∈ Utilde, if hu : fullU pXY W u ≠ 0 then
          pmfReal (fullU pXY W) u *
            entropy2 (condPMF (fullYU pXY W) u (by simpa using hu)) else 0 :=
        Finset.sum_nonneg fun u _ ↦ by
          split_ifs
          · exact mul_nonneg (pmfReal_nonneg _ _) (entropy2_nonneg _)
          · exact le_rfl
      have h2 : (∑ u ∈ Finset.univ \ Utilde, pmfReal (fullU pXY W) u) * mX ≤
          ∑ u ∈ Finset.univ \ Utilde, if hu : fullU pXY W u ≠ 0 then
            pmfReal (fullU pXY W) u *
              entropy2 (condPMF (fullYU pXY W) u (by simpa using hu)) else 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun u hu_mem ↦ ?_
        have hu_not : u ∉ Utilde := (Finset.mem_sdiff.1 hu_mem).2
        by_cases hu : fullU pXY W u = 0
        · simp [hu, (pmfReal_eq_zero_iff _ _).2 hu]
        · rw [dite_eq_left hu]
          exact mul_le_mul_of_nonneg_left (hnot_mem_ge u hu_not hu) (pmfReal_nonneg _ _)
      have hcomp_sum : (∑ u ∈ Finset.univ \ Utilde, pmfReal (fullU pXY W) u) =
          1 - ∑ u ∈ Utilde, pmfReal (fullU pXY W) u := by
        have hadd := Finset.sum_sdiff (f := fun u : U ↦ pmfReal (fullU pXY W) u)
          (Finset.subset_univ Utilde)
        rw [sum_pmfReal_eq_one] at hadd
        linarith
      have hrem_ge : (1 - ∑ y : Y,
          Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x) ≤
          ∑ u ∈ Finset.univ \ Utilde, pmfReal (fullU pXY W) u := by
        rw [hcomp_sum]
        exact sub_le_sub_left hUtilde_le 1
      calc (1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x) * mX
          ≤ (∑ u ∈ Finset.univ \ Utilde, pmfReal (fullU pXY W) u) * mX :=
            mul_le_mul_of_nonneg_right hrem_ge hmX_nn
        _ ≤ _ := h2
        _ ≤ _ := le_add_of_nonneg_right h1
    rw [← hWY, mutualInfo2_eq_entropy_sub_condEntropy, jointFst_fullYU]
    linarith
  · push Not at hx
    obtain ⟨x₀, hx₀⟩ := hx
    have hinf0 : Finset.univ.inf' Finset.univ_nonempty (fun x : X ↦ pmfReal (jointFst pXY) x) = 0 :=
      le_antisymm
        ((Finset.inf'_le (fun x : X ↦ pmfReal (jointFst pXY) x) (Finset.mem_univ x₀)).trans_eq
          ((pmfReal_eq_zero_iff _ _).2 hx₀))
        (Finset.le_inf' Finset.univ_nonempty _ fun x _ ↦ pmfReal_nonneg _ _)
    rw [hinf0, binEntropy2_zero, mul_zero, sub_zero]
    exact fullTradeoff_le_entropy pXY 0

/-- Cyclic $(K - 1)$-uniform channel on `Fin K`: conditioned on $X = x$, $Y$ is uniformly
distributed on $\{x, x + 1, \dots, x + K - 2\} \pmod K$ (all elements except $x - 1$). -/
@[nolint defsWithUnderscore]
def cyclicUnifChannel (K : ℕ) (hK : 2 < K) : Fin K → PMF (Fin K) :=
  fun x ↦ pmfOfReal
    (fun y : Fin K ↦ if y.1 = (x.1 + K - 1) % K then 0 else 1 / ((K : ℝ) - 1))
    (fun y ↦ by
      split_ifs
      · exact le_rfl
      · have : (2 : ℝ) < K := by exact_mod_cast hK
        exact div_nonneg zero_le_one (by linarith))
    (by
      have hK_pos : 0 < K := by omega
      let xPred : Fin K := ⟨(x.1 + K - 1) % K, Nat.mod_lt _ hK_pos⟩
      have hrew : ∀ y : Fin K,
          (if y.1 = (x.1 + K - 1) % K then (0 : ℝ) else 1 / ((K : ℝ) - 1)) =
            if y = xPred then 0 else 1 / ((K : ℝ) - 1) := fun y ↦ by
        simp [Fin.ext_iff, xPred]
      simp_rw [hrew]
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ xPred), ite_eq_left rfl, add_zero]
      have hconst : ∀ y ∈ Finset.univ.erase xPred,
          (if y = xPred then (0 : ℝ) else 1 / ((K : ℝ) - 1)) = 1 / ((K : ℝ) - 1) := fun y hy ↦
        ite_eq_right (Finset.mem_erase.1 hy).1
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      have hKm1_ne : (K : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) < K := by exact_mod_cast hK
        linarith
      exact mul_one_div_cancel hKm1_ne)

/-- Pointwise mass of `cyclicUnifChannel K hK x` at `y`. -/
@[simp, grind =] lemma pmfReal_cyclicUnifChannel (K : ℕ) (hK : 2 < K) [NeZero K] (x y : Fin K) :
    pmfReal (cyclicUnifChannel K hK x) y =
      if y = x - 1 then 0 else 1 / ((K : ℝ) - 1) := by
  dsimp only [cyclicUnifChannel]
  rw [pmfReal_pmfOfReal]
  have hsub : (⟨(x.1 + K - 1) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) = x - 1 := by
    rw [eq_sub_iff_add_eq, Fin.ext_iff, Fin.val_add]
    have hadd : x.1 + K - 1 + 1 = x.1 + K := by omega
    dsimp
    rw [Nat.mod_eq_of_lt (by omega : 1 < K), Nat.mod_add_mod, hadd,
      Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
  have hiff : y.1 = (x.1 + K - 1) % K ↔ y = x - 1 := by
    rw [← hsub, Fin.ext_iff]
  by_cases h : y = x - 1
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h (hiff.1 h')), ite_eq_right h]

private lemma entropy2_eq_log2_of_uniform_fin {K : ℕ} (hK : 0 < K) (p : PMF (Fin K))
    (hp : ∀ x : Fin K, pmfReal p x = 1 / (K : ℝ)) :
    entropy2 p = log2 (K : ℝ) := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  rw [entropy2_def]
  simp_rw [hp]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.negMulLog,
    Real.log_div one_ne_zero hK_pos.ne', Real.log_one, zero_sub, log2_def]
  field_simp

/-- Exact evaluation of $H(Y \mid X)$, the binary-entropy upper bound, and $G_0(X, Y)$ for the
cyclic $(K - 1)$-uniform channel with uniform input $X$. -/
theorem cyclicUnifChannel_spec (K : ℕ) (hK : 2 < K) :
    let _ : NeZero K := ⟨by omega⟩
    let pX : PMF (Fin K) := pmfOfReal (fun _ : Fin K ↦ 1 / (K : ℝ))
      (fun _ ↦ by positivity) (by simp [Finset.sum_const, nsmul_eq_mul])
    let pXY := channelJoint pX (cyclicUnifChannel K hK)
    condEntropy2 (pXY.map Prod.swap) = log2 ((K : ℝ) - 1) ∧
    entropy2 (jointSnd pXY) -
      (1 - ∑ y : Fin K, Finset.univ.inf' Finset.univ_nonempty fun x : Fin K ↦ condProbYX pXY y x) *
        binEntropy2
          (Finset.univ.inf' Finset.univ_nonempty fun x : Fin K ↦ pmfReal (jointFst pXY) x) =
      (((K : ℝ) - 1) / K) * log2 ((K : ℝ) - 1) ∧
    fullTradeoff pXY 0 = (((K : ℝ) - 1) / K) * log2 ((K : ℝ) - 1) := by
  intro _ pX pXY
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) < K := by exact_mod_cast hK
    linarith
  have hpX_val : ∀ x : Fin K, pmfReal pX x = 1 / (K : ℝ) := fun x ↦ by
    dsimp only [pX]
    exact pmfReal_pmfOfReal (fun _ : Fin K ↦ 1 / (K : ℝ)) _ _ x
  have hpXY_val : ∀ x y : Fin K, pmfReal pXY (x, y) =
      if y = x - 1 then 0 else 1 / ((K : ℝ) * ((K : ℝ) - 1)) := fun x y ↦ by
    rw [pmfReal_channelJoint, hpX_val x, pmfReal_cyclicUnifChannel K hK x y]
    by_cases hy : y = x - 1
    · rw [ite_eq_left hy, ite_eq_left hy, mul_zero]
    · rw [ite_eq_right hy, ite_eq_right hy, one_div_mul_one_div]
  have hSnd_val : ∀ y : Fin K, pmfReal (jointSnd pXY) y = 1 / (K : ℝ) := fun y ↦ by
    rw [pmfReal_jointSnd]
    have hterm : ∀ x : Fin K, pmfReal pXY (x, y) =
        if x = y + 1 then 0 else 1 / ((K : ℝ) * ((K : ℝ) - 1)) := fun x ↦ by
      rw [hpXY_val x y]
      by_cases h : y = x - 1
      · have h' : x = y + 1 := (eq_sub_iff_add_eq.mp h).symm
        rw [ite_eq_left h, ite_eq_left h']
      · have h' : x ≠ y + 1 := fun heq ↦ h (eq_sub_iff_add_eq.mpr heq.symm)
        rw [ite_eq_right h, ite_eq_right h']
    simp_rw [hterm]
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (y + 1)), ite_eq_left rfl, add_zero]
    have hconst : ∀ x ∈ Finset.univ.erase (y + 1),
        (if x = y + 1 then (0 : ℝ) else 1 / ((K : ℝ) * ((K : ℝ) - 1))) =
          1 / ((K : ℝ) * ((K : ℝ) - 1)) := fun x hx ↦
      ite_eq_right (Finset.mem_erase.1 hx).1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    field_simp
  have hEntX : entropy2 (jointFst pXY) = log2 (K : ℝ) := by
    rw [jointFst_channelJoint]
    exact entropy2_eq_log2_of_uniform_fin (by omega) pX hpX_val
  have hEntY : entropy2 (jointSnd pXY) = log2 (K : ℝ) :=
    entropy2_eq_log2_of_uniform_fin (by omega) (jointSnd pXY) hSnd_val
  have hCondYX : condEntropy2 (pXY.map Prod.swap) = log2 ((K : ℝ) - 1) := by
    have hswap : pXY.map Prod.swap = pXY.map (Equiv.prodComm (Fin K) (Fin K)) := rfl
    have hSndSwap : jointSnd (pXY.map (Equiv.prodComm (Fin K) (Fin K))) = jointFst pXY := by
      refine pmf_ext_real fun x ↦ ?_
      rw [pmfReal_jointSnd, pmfReal_jointFst]
      simp_rw [pmfReal_map_equiv]
      rfl
    rw [condEntropy2_def, hswap, entropy2_map_equiv, hSndSwap, hEntX, entropy2_def,
      Fintype.sum_prod_type]
    have hrow : ∀ x : Fin K,
        (∑ y : Fin K, Real.negMulLog (pmfReal pXY (x, y))) =
          (Real.log (K : ℝ) + Real.log ((K : ℝ) - 1)) / (K : ℝ) := fun x ↦ by
      simp_rw [hpXY_val x]
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (x - 1)), ite_eq_left rfl,
        Real.negMulLog_zero, add_zero]
      have hconst : ∀ y ∈ Finset.univ.erase (x - 1),
          Real.negMulLog (if y = x - 1 then 0 else 1 / ((K : ℝ) * ((K : ℝ) - 1))) =
            Real.negMulLog (1 / ((K : ℝ) * ((K : ℝ) - 1))) := fun y hy ↦ by
        rw [ite_eq_right (Finset.mem_erase.1 hy).1]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one, Real.negMulLog,
        Real.log_div one_ne_zero (mul_ne_zero hK_pos.ne' hKm1_pos.ne'), Real.log_one, zero_sub,
        Real.log_mul hK_pos.ne' hKm1_pos.ne']
      field_simp
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hK_pos.ne', log2_def, log2_def]
    ring
  have hbin_eq : binEntropy2 (1 / (K : ℝ)) =
      log2 (K : ℝ) - (((K : ℝ) - 1) / K) * log2 ((K : ℝ) - 1) := by
    rw [binEntropy2_eq_negMulLog, Real.negMulLog, Real.negMulLog, log2_def, log2_def]
    have h1K : 1 - 1 / (K : ℝ) = ((K : ℝ) - 1) / K := by field_simp
    rw [h1K, Real.log_div one_ne_zero hK_pos.ne', Real.log_one, zero_sub,
      Real.log_div hKm1_pos.ne' hK_pos.ne']
    field_simp
    ring
  have hinf_cond : ∀ y : Fin K,
      (Finset.univ.inf' Finset.univ_nonempty fun x : Fin K ↦ condProbYX pXY y x) = 0 := fun y ↦ by
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun x _ ↦ condProbYX_nonneg _ _ _)
    have h0 : condProbYX pXY y (y + 1) = 0 := by
      rw [condProbYX_apply, hpXY_val (y + 1) y, ite_eq_left (by simp), zero_div]
    exact
      (Finset.inf'_le (fun x : Fin K ↦ condProbYX pXY y x) (Finset.mem_univ (y + 1))).trans_eq h0
  have hinf_X : (Finset.univ.inf' Finset.univ_nonempty fun x : Fin K ↦ pmfReal (jointFst pXY) x) =
      1 / (K : ℝ) := by
    have hfst_val : ∀ x : Fin K, pmfReal (jointFst pXY) x = 1 / (K : ℝ) := fun x ↦ by
      rw [jointFst_channelJoint, hpX_val x]
    simp_rw [hfst_val]
    exact Finset.inf'_const Finset.univ_nonempty (1 / (K : ℝ))
  have hub_eq : entropy2 (jointSnd pXY) -
      (1 - ∑ y : Fin K, Finset.univ.inf' Finset.univ_nonempty fun x : Fin K ↦ condProbYX pXY y x) *
        binEntropy2
          (Finset.univ.inf' Finset.univ_nonempty fun x : Fin K ↦ pmfReal (jointFst pXY) x) =
      (((K : ℝ) - 1) / K) * log2 ((K : ℝ) - 1) := by
    simp_rw [hinf_cond, Finset.sum_const_zero, sub_zero, one_mul, hinf_X, hEntY, hbin_eq]
    ring
  refine ⟨hCondYX, hub_eq, le_antisymm ((fullTradeoff_zero_le pXY).trans_eq hub_eq) ?_⟩
  let g : Fin (K - 1) → Fin K → Fin K := fun u x ↦
    let uK : Fin K := ⟨u.1, by omega⟩
    if x = uK + 1 then ⟨K - 1, by omega⟩ else uK
  have hg_ne : ∀ u : Fin (K - 1), ∀ x : Fin K, g u x ≠ x - 1 := fun u x ↦ by
    dsimp only [g]
    by_cases hx : x = ⟨u.1, by omega⟩ + 1
    · rw [ite_eq_left hx]
      intro heq
      have h1 : (⟨K - 1, by omega⟩ : Fin K) = ⟨u.1, by omega⟩ := by
        simpa [hx] using heq
      have h2 := congrArg Fin.val h1
      dsimp at h2
      omega
    · rw [ite_eq_right hx]
      intro heq
      exact hx (eq_add_of_sub_eq heq.symm)
  have hg_inj : ∀ x : Fin K, Function.Injective (fun u : Fin (K - 1) ↦ g u x) := by
    intro x u₁ u₂ heq
    dsimp only [g] at heq
    by_cases h1 : x = ⟨u₁.1, by omega⟩ + 1 <;> by_cases h2 : x = ⟨u₂.1, by omega⟩ + 1
    · have hadd : (⟨u₁.1, by omega⟩ : Fin K) + 1 = ⟨u₂.1, by omega⟩ + 1 := h1.symm.trans h2
      have hadd' : (⟨u₁.1, by omega⟩ : Fin K) = ⟨u₂.1, by omega⟩ := add_right_cancel hadd
      have hval : (⟨u₁.1, by omega⟩ : Fin K).1 = (⟨u₂.1, by omega⟩ : Fin K).1 :=
        congrArg Fin.val hadd'
      exact Fin.ext hval
    · rw [ite_eq_left h1, ite_eq_right h2] at heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
    · rw [ite_eq_right h1, ite_eq_left h2] at heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
    · rw [ite_eq_right h1, ite_eq_right h2] at heq
      have hval : (⟨u₁.1, by omega⟩ : Fin K).1 = (⟨u₂.1, by omega⟩ : Fin K).1 :=
        congrArg Fin.val heq
      exact Fin.ext hval
  have hg_surj : ∀ x y : Fin K, y ≠ x - 1 → ∃ u : Fin (K - 1), g u x = y := by
    intro x y hy
    let S : Finset (Fin K) := Finset.univ.erase (x - 1)
    have hsub : (Finset.univ : Finset (Fin (K - 1))).image (fun u ↦ g u x) ⊆ S := by
      intro y' hy'
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hy'
      exact Finset.mem_erase.2 ⟨hg_ne u x, Finset.mem_univ _⟩
    have hcard : ((Finset.univ : Finset (Fin (K - 1))).image (fun u ↦ g u x)).card = S.card := by
      rw [Finset.card_image_of_injective _ (hg_inj x), Finset.card_univ, Fintype.card_fin,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have himg : y ∈ (Finset.univ : Finset (Fin (K - 1))).image (fun u ↦ g u x) := by
      rw [Finset.eq_of_subset_of_card_le hsub hcard.ge]
      exact Finset.mem_erase.2 ⟨hy, Finset.mem_univ y⟩
    obtain ⟨u, _, hu⟩ := Finset.mem_image.1 himg
    exact ⟨u, hu⟩
  let W : Fin K × Fin K → PMF (Fin (K - 1)) := fun ⟨x, y⟩ ↦
    if hy : y ≠ x - 1 then PMF.pure (hg_surj x y hy).choose
    else PMF.pure ⟨0, by omega⟩
  have hJ_val : ∀ x y : Fin K, ∀ u : Fin (K - 1),
      pmfReal (fullJoint pXY W) ((x, y), u) =
        if g u x = y then 1 / ((K : ℝ) * ((K : ℝ) - 1)) else 0 := fun x y u ↦ by
    rw [pmfReal_fullJoint, hpXY_val x y]
    by_cases hy : y = x - 1
    · have hne : g u x ≠ y := hy ▸ hg_ne u x
      rw [ite_eq_left hy, zero_mul, ite_eq_right hne]
    · have hW : W (x, y) = PMF.pure (hg_surj x y hy).choose := dite_eq_left hy
      rw [ite_eq_right hy, hW, pmfReal_def, PMF.pure_apply]
      by_cases hu : u = (hg_surj x y hy).choose
      · have hgu : g u x = y := hu ▸ (hg_surj x y hy).choose_spec
        rw [ite_eq_left hu, ite_eq_left hgu, ENNReal.toReal_one, mul_one]
      · have hgu : g u x ≠ y := fun heq ↦
          hu (hg_inj x (heq.trans (hg_surj x y hy).choose_spec.symm))
        rw [ite_eq_right hu, ite_eq_right hgu, ENNReal.toReal_zero, mul_zero]
  have hU_val : ∀ u : Fin (K - 1),
      pmfReal (fullU pXY W) u = 1 / ((K : ℝ) - 1) := fun u ↦ by
    rw [pmfReal_fullU]
    simp_rw [← pmfReal_fullJoint, hJ_val]
    have hinner : ∀ x : Fin K,
        (∑ y : Fin K, if g u x = y then 1 / ((K : ℝ) * ((K : ℝ) - 1)) else 0) =
          1 / ((K : ℝ) * ((K : ℝ) - 1)) := fun x ↦ by
      rw [Finset.sum_ite_eq Finset.univ (g u x)]
      simp only [Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← one_div_mul_one_div, ← mul_assoc, mul_one_div_cancel hK_pos.ne', one_mul]
  have hWX : mutualInfo2 (fullXU pXY W) = 0 := by
    rw [mutualInfo2_eq_zero_iff, jointFst_fullXU, jointSnd_fullXU, jointFst_channelJoint]
    intro x u
    rw [pmfReal_fullXU]
    simp_rw [← pmfReal_fullJoint, hJ_val]
    rw [Finset.sum_ite_eq Finset.univ (g u x)]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [hpX_val x, hU_val u, ← one_div_mul_one_div, mul_comm]
  have hWY : mutualInfo2 (fullYU pXY W) = (((K : ℝ) - 1) / K) * log2 ((K : ℝ) - 1) := by
    rw [mutualInfo2_eq_entropy_sub_condEntropy, jointFst_fullYU, hEntY, condEntropy2_fullYU_eq]
    have hterm : ∀ u : Fin (K - 1),
        (if hu : fullU pXY W u ≠ 0 then
          pmfReal (fullU pXY W) u *
            entropy2 (condPMF (fullYU pXY W) u (by simpa using hu)) else 0) =
          (1 / ((K : ℝ) - 1)) * binEntropy2 (1 / (K : ℝ)) := fun u ↦ by
      have hu : fullU pXY W u ≠ 0 := by
        rw [← pmfReal_pos_iff, hU_val u]
        exact one_div_pos.mpr hKm1_pos
      rw [dite_eq_left hu, hU_val u]
      congr 1
      have hmap : condPMF (fullYU pXY W) u (by simpa using hu) = pX.map (g u) := by
        refine pmf_ext_real fun y ↦ ?_
        rw [pmfReal_condPMF, jointSnd_fullYU, pmfReal_fullYU, hU_val u]
        simp_rw [← pmfReal_fullJoint, hJ_val]
        rw [pmfReal_def, PMF.map_apply,
          tsum_eq_sum (s := Finset.univ) (fun x hx ↦ False.elim (hx (Finset.mem_univ x))),
          ENNReal.toReal_sum (fun x _ ↦ by split_ifs <;> simp [pX.apply_ne_top])]
        have hsum_eq : (∑ x : Fin K, if g u x = y then 1 / ((K : ℝ) * ((K : ℝ) - 1)) else 0) =
            (1 / ((K : ℝ) - 1)) * ∑ x : Fin K, (if y = g u x then pX x else 0).toReal := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hy : g u x = y
          · rw [ite_eq_left hy, ite_eq_left hy.symm, ← pmfReal_def, hpX_val x]
            field_simp
          · rw [ite_eq_right hy, ite_eq_right (Ne.symm hy), ENNReal.toReal_zero, mul_zero]
        rw [hsum_eq, mul_div_cancel_left₀ _ (one_div_pos.mpr hKm1_pos).ne']
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hy : y = g u x
        · rw [ite_eq_left hy, ite_eq_left hy]
        · rw [ite_eq_right hy, ite_eq_right hy]
      rw [hmap]
      let uK : Fin K := ⟨u.1, by omega⟩
      let e : Fin K ≃ Unit ⊕ Fin (K - 1) :=
        { toFun := fun y ↦
            if hy : y = ⟨K - 1, by omega⟩ then Sum.inl ()
            else Sum.inr ⟨y.1, by
              have hy' : y.1 ≠ K - 1 := fun h ↦ hy (Fin.ext h)
              omega⟩
          invFun := Sum.elim (fun _ ↦ ⟨K - 1, by omega⟩) (fun i ↦ ⟨i.1, by omega⟩)
          left_inv := fun y ↦ by
            by_cases hy : y = ⟨K - 1, by omega⟩
            · simp [hy]
            · simp [hy]
          right_inv := fun z ↦ by
            rcases z with ⟨⟩ | ⟨i, hi⟩
            · simp
            · have hne : (⟨i, by omega⟩ : Fin K) ≠ ⟨K - 1, by omega⟩ := fun h ↦ by
                have := congrArg Fin.val h
                dsimp at this
                omega
              simp [hne] }
      have hent_e : entropy2 (pX.map (g u)) = entropy2 ((pX.map (g u)).map e) :=
        (entropy2_map_equiv e _).symm
      rw [hent_e, entropy2_def, Fintype.sum_sum_type, Fintype.sum_unique]
      have hp_inl : pmfReal ((pX.map (g u)).map e) (Sum.inl ()) = 1 / (K : ℝ) := by
        rw [pmfReal_map_equiv]
        have he_symm : e.symm (Sum.inl ()) = ⟨K - 1, by omega⟩ := rfl
        rw [he_symm, pmfReal_def, PMF.map_apply,
          tsum_eq_sum (s := Finset.univ) (fun x hx ↦ False.elim (hx (Finset.mem_univ x))),
          ENNReal.toReal_sum (fun x _ ↦ by split_ifs <;> simp [pX.apply_ne_top]),
          Finset.sum_eq_single (uK + 1) (fun x _ hx ↦ by
            rw [ite_eq_right (fun h ↦ hx (by
              dsimp only [g] at h
              by_cases hx1 : x = uK + 1
              · exact hx1
              · rw [ite_eq_right hx1] at h
                have := congrArg Fin.val h
                dsimp [uK] at this
                omega)), ENNReal.toReal_zero])
            (fun h ↦ False.elim (h (Finset.mem_univ _))),
          ite_eq_left (by dsimp [g, uK]; simp), ← pmfReal_def, hpX_val]
      have hp_inr : ∀ i : Fin (K - 1), pmfReal ((pX.map (g u)).map e) (Sum.inr i) =
          if i = u then ((K : ℝ) - 1) / K else 0 := fun i ↦ by
        rw [pmfReal_map_equiv]
        have he_symm : e.symm (Sum.inr i) = ⟨i.1, by omega⟩ := rfl
        rw [he_symm]
        by_cases hi : i = u
        · rcases hi with rfl
          rw [ite_eq_left rfl, pmfReal_def, PMF.map_apply,
            tsum_eq_sum (s := Finset.univ) (fun x hx ↦ False.elim (hx (Finset.mem_univ x))),
            ENNReal.toReal_sum (fun x _ ↦ by split_ifs <;> simp [pX.apply_ne_top])]
          have hsum_eq :
              (∑ x : Fin K, (if (⟨i.1, by omega⟩ : Fin K) = g i x then pX x else 0).toReal) =
                ((K : ℝ) - 1) / K := by
            rw [← Finset.sum_erase_add Finset.univ
              (fun x : Fin K ↦ (if (⟨i.1, by omega⟩ : Fin K) = g i x then pX x else 0).toReal)
              (Finset.mem_univ (uK + 1))]
            have hnot : (⟨i.1, by omega⟩ : Fin K) ≠ g i (uK + 1) := by
              have hgu : g i (uK + 1) = ⟨K - 1, by omega⟩ := ite_eq_left rfl
              rw [hgu]
              intro h
              have := congrArg Fin.val h
              dsimp at this
              omega
            rw [ite_eq_right hnot, ENNReal.toReal_zero, add_zero]
            have hconst : ∀ x ∈ Finset.univ.erase (uK + 1),
                (if (⟨i.1, by omega⟩ : Fin K) = g i x then pX x else 0).toReal = 1 / (K : ℝ) := by
              intro x hx
              have hx1 : x ≠ uK + 1 := (Finset.mem_erase.1 hx).1
              have hgu : g i x = ⟨i.1, by omega⟩ := ite_eq_right hx1
              rw [ite_eq_left hgu.symm, ← pmfReal_def, hpX_val]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
            ring
          convert hsum_eq
        · rw [ite_eq_right hi, pmfReal_def, PMF.map_apply,
            tsum_eq_sum (s := Finset.univ) (fun x hx ↦ False.elim (hx (Finset.mem_univ x))),
            ENNReal.toReal_sum (fun x _ ↦ by split_ifs <;> simp [pX.apply_ne_top])]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          rw [ite_eq_right (fun h ↦ by
            dsimp only [g] at h
            by_cases hx1 : x = uK + 1
            · rw [ite_eq_left hx1] at h
              have := congrArg Fin.val h
              dsimp at this
              omega
            · rw [ite_eq_right hx1] at h
              have := congrArg Fin.val h
              dsimp [uK] at this
              exact hi (Fin.ext this)), ENNReal.toReal_zero]
      rw [hp_inl]
      simp_rw [hp_inr]
      have hite : ∀ x : Fin (K - 1),
          Real.negMulLog (if x = u then ((K : ℝ) - 1) / K else 0) =
            if x = u then Real.negMulLog (((K : ℝ) - 1) / K) else 0 := fun x ↦ by
        by_cases hx : x = u <;> simp [hx]
      simp_rw [hite]
      rw [Finset.sum_ite_eq' Finset.univ u]
      simp only [Finset.mem_univ, ↓reduceIte, binEntropy2_eq_negMulLog]
      have h1K : 1 - 1 / (K : ℝ) = ((K : ℝ) - 1) / K := by field_simp
      rw [h1K]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_one, ← mul_assoc, mul_one_div_cancel hKm1_pos.ne', one_mul,
      hbin_eq]
    ring
  exact hWY ▸ le_fullTradeoff hWX.le

end Papers.arxiv_2301_11754
