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

public import Papers.arxiv_2301_11754.FullObservationStructure
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Public-Observation Support-Rank Bound and Perfect-Privacy Rank Lower Bounds

Conditional probability matrix $\mathbf{P}_{X \mid Y}$, backward-polytope characterization of
public-observation perfect privacy, cardinality-rank bound on posterior supports of optimal
zero-leakage public mechanisms (`Lemma 4`), and matrix-rank / marginal-entropy
lower bounds on $g_0(X, Y)$ and $G_0(X, Y)$ (`Section V, Eqs. (40)-(41)`) for `arXiv:2301.11754v1`.

## Main declarations

- `Papers.arxiv_2301_11754.condMatrixXY`: conditional probability matrix
  $\mathbf{P}_{X \mid Y} \in \mathbb{R}^{\mathcal{X} \times \mathcal{Y}}$.
- `Papers.arxiv_2301_11754.publicOptimal_support_card_le_rank`,
  `Papers.arxiv_2301_11754.publicOptimal_support_card_le_two_of_binary`: posterior support-size
  upper bound $|\{y \in \mathcal{Y} \mid p(y \mid u) > 0\}| \le
  \mathrm{rank}(\mathbf{P}_{X \mid Y})$ for optimal public perfect-privacy mechanisms (`Lemma 4`)
  and binary specialization $|\mathcal{X}| = 2$.
- `Papers.arxiv_2301_11754.publicTradeoff_zero_ge_rank`,
  `Papers.arxiv_2301_11754.fullTradeoff_zero_ge_entropy_sub`,
  `Papers.arxiv_2301_11754.fullTradeoff_zero_ge_rank`: perfect-privacy utility lower bounds
  $g_0(X, Y) \ge (H(Y) - \log_2 \mathrm{rank}(\mathbf{P}_{X \mid Y}))^+$,
  $G_0(X, Y) \ge H(Y) - H(X)$, and
  $G_0(X, Y) \ge (H(Y) - \min\{H(X), \log_2 \mathrm{rank}(\mathbf{P}_{X \mid Y})\})^+$
  (`Section V, Eqs. (40)-(41)`).

## Source correspondence

- Section IV (`Lemma 4`): `condMatrixXY`,
  `publicOptimal_support_card_le_rank`, `publicOptimal_support_card_le_two_of_binary`.
- Section V (`Eqs. (40)-(41)`): `publicTradeoff_zero_ge_rank`,
  `fullTradeoff_zero_ge_entropy_sub`, `fullTradeoff_zero_ge_rank`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2301_11754

/-! ### Conditional Matrix and Backward-Polytope Helpers -/

section PolytopeHelpers

variable {X Y U V : Type*}

/-- Conditional probability matrix $\mathbf{P}_{X \mid Y} \in
\mathbb{R}^{\mathcal{X} \times \mathcal{Y}}$ with entries $p_{X \mid Y}(x \mid y)$ when
$p_Y(y) > 0$ and $0$ when $p_Y(y) = 0$. -/
@[nolint defsWithUnderscore]
def condMatrixXY (pXY : PMF (X × Y)) : Matrix X Y ℝ :=
  Matrix.of fun x y ↦ if hy : jointSnd pXY y ≠ 0 then pmfReal (condPMF pXY y hy) x else 0

/-- Matrix-entry evaluation of `condMatrixXY pXY`. -/
@[simp, grind =] lemma condMatrixXY_apply (pXY : PMF (X × Y))
    (x : X) (y : Y) : condMatrixXY pXY x y =
      if hy : jointSnd pXY y ≠ 0 then pmfReal (condPMF pXY y hy) x else 0 := by
  rw [condMatrixXY, Matrix.of_apply]

/-- Column-sum normalization $\sum_{x \in \mathcal{X}} \mathbf{P}_{X \mid Y}(x, y) = 1$ for every
realization $y$ with positive marginal mass $p_Y(y) > 0$. -/
lemma condMatrixXY_col_sum [Fintype X] (pXY : PMF (X × Y))
    {y : Y} (hy : jointSnd pXY y ≠ 0) : ∑ x : X, condMatrixXY pXY x y = 1 := by
  simp only [condMatrixXY_apply, dite_eq_left hy, sum_pmfReal_eq_one]

/-- Product identity $\mathbf{P}_{X \mid Y}(x, y) \, p_Y(y) = p_{XY}(x, y)$. -/
lemma condMatrixXY_mul_jointSnd (pXY : PMF (X × Y))
    (x : X) (y : Y) : condMatrixXY pXY x y * pmfReal (jointSnd pXY) y = pmfReal pXY (x, y) := by
  by_cases hy : jointSnd pXY y = 0
  · simp [hy, (pmfReal_eq_zero_iff _ _).2 hy, pmfReal_eq_zero_of_jointSnd_eq_zero pXY hy x]
  · rw [condMatrixXY_apply, dite_eq_left hy, pmfReal_condPMF,
      div_mul_cancel₀ _ ((pmfReal_pos_iff _ _).2 hy).ne']

/-- Marginal recovery $\sum_{y \in \mathcal{Y}} \mathbf{P}_{X \mid Y}(x, y) \, p_Y(y) = p_X(x)$. -/
lemma sum_condMatrixXY_mul_jointSnd [Fintype Y] (pXY : PMF (X × Y)) (x : X) :
    ∑ y : Y, condMatrixXY pXY x y * pmfReal (jointSnd pXY) y = pmfReal (jointFst pXY) x := by
  simp_rw [condMatrixXY_mul_jointSnd, ← pmfReal_jointFst]

private lemma condPMF_publicYU_mem_polytope [Fintype X] [Fintype Y] [Fintype U]
    {pXY : PMF (X × Y)} {W : Y → PMF U} (hXU : mutualInfo2 (publicXU pXY W) = 0)
    (u : U) (hu : publicU pXY W u ≠ 0) :
    condPMF (publicYU pXY W) u (by simpa [jointSnd_publicYU] using hu) ∈
      publicPerfectPrivacyPolytope pXY := by
  rw [mutualInfo2_eq_zero_iff, jointFst_publicXU, jointSnd_publicXU] at hXU
  have hu_pos : 0 < pmfReal (publicU pXY W) u := (pmfReal_pos_iff _ _).2 hu
  refine ⟨fun y hy ↦ by rw [← pmfReal_eq_zero_iff, pmfReal_condPMF, pmfReal_publicYU,
    (pmfReal_eq_zero_iff _ _).2 hy, zero_mul, zero_div], fun x ↦ ?_⟩
  have hterm : ∀ y : Y, (if hy : jointSnd pXY y ≠ 0 then pmfReal (condPMF pXY y hy) x *
      pmfReal (condPMF (publicYU pXY W) u (by simpa [jointSnd_publicYU] using hu)) y else 0) =
      pmfReal pXY (x, y) * pmfReal (W y) u / pmfReal (publicU pXY W) u := fun y ↦ by
    rw [pmfReal_condPMF, pmfReal_publicYU, jointSnd_publicYU]
    by_cases hy : jointSnd pXY y = 0
    · simp [hy, pmfReal_eq_zero_of_jointSnd_eq_zero pXY hy x]
    · rw [dite_eq_left hy, pmfReal_condPMF, mul_div_assoc', ← mul_assoc,
        div_mul_cancel₀ _ ((pmfReal_pos_iff _ _).2 hy).ne']
  simp_rw [hterm, ← Finset.sum_div, ← pmfReal_publicXU, hXU x u, mul_div_cancel_right₀ _ hu_pos.ne']

/-- Sufficient condition for zero leakage $I(X; U) = 0$ of a public mechanism `W`: every active
conditional posterior $p_{Y \mid U = u}$ belongs to `publicPerfectPrivacyPolytope pXY`. -/
lemma mutualInfo2_publicXU_eq_zero_of_mem_polytope [Fintype X] [Fintype Y] [Fintype U]
    {pXY : PMF (X × Y)} {W : Y → PMF U}
    (hmem : ∀ (u : U) (hu : publicU pXY W u ≠ 0),
      condPMF (publicYU pXY W) u (by simpa [jointSnd_publicYU] using hu) ∈
        publicPerfectPrivacyPolytope pXY) : mutualInfo2 (publicXU pXY W) = 0 := by
  rw [mutualInfo2_eq_zero_iff, jointFst_publicXU, jointSnd_publicXU]; intro x u
  by_cases hu : publicU pXY W u = 0
  · have hur : pmfReal (publicU pXY W) u = 0 := (pmfReal_eq_zero_iff _ _).2 hu
    have hle : pmfReal (publicXU pXY W) (x, u) ≤ pmfReal (publicU pXY W) u := by
      rw [pmfReal_publicXU, pmfReal_publicU]
      exact Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right
        (pmfReal_jointSnd pXY y ▸ Finset.single_le_sum (fun x' _ ↦ pmfReal_nonneg pXY (x', y))
          (Finset.mem_univ x)) (pmfReal_nonneg _ _)
    rw [hur] at hle; rw [le_antisymm hle (pmfReal_nonneg _ _), hur, mul_zero]
  · have hu_pos : 0 < pmfReal (publicU pXY W) u := (pmfReal_pos_iff _ _).2 hu
    rw [← (hmem u hu).2 x, Finset.sum_mul, pmfReal_publicXU]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [pmfReal_condPMF, pmfReal_publicYU, jointSnd_publicYU]
    by_cases hy : jointSnd pXY y = 0
    · simp [hy, pmfReal_eq_zero_of_jointSnd_eq_zero pXY hy x]
    · rw [dite_eq_left hy, pmfReal_condPMF, mul_div_assoc', ← mul_assoc,
        div_mul_cancel₀ _ ((pmfReal_pos_iff _ _).2 hy).ne',
        div_mul_cancel₀ _ hu_pos.ne']

private lemma decomp_le_publicTradeoff_zero [Fintype X] [Fintype Y] (pXY : PMF (X × Y))
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (q : ι → PMF Y) (hw0 : ∀ j, 0 ≤ w j)
    (hw1 : ∑ j, w j = 1) (hq_mem : ∀ j, q j ∈ publicPerfectPrivacyPolytope pXY)
    (hq_mix : ∀ y, ∑ j, w j * pmfReal (q j) y = pmfReal (jointSnd pXY) y) :
    entropy2 (jointSnd pXY) - ∑ j, w j * entropy2 (q j) ≤ publicTradeoff pXY 0 := by
  let e := (Fintype.equivFin ι).symm
  obtain ⟨_, _, _, _, _, _, _, hval, hmin⟩ := publicTradeoff_zero_lp pXY
  rw [hval, ← e.sum_comp]
  exact sub_le_sub_left (hmin (Fintype.card ι) (w ∘ e) (q ∘ e) (fun k ↦ hw0 (e k))
    (e.sum_comp w ▸ hw1) (fun k ↦ hq_mem (e k))
    (fun y ↦ (e.sum_comp fun j ↦ w j * pmfReal (q j) y).trans (hq_mix y))) _

/-- Existence of a finite-alphabet `PMF` realizing prescribed nonnegative real weights summing to
$1$. -/
lemma pmf_ofFintype_real_eq {α : Type*} [Fintype α] (f : α → ℝ)
    (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∑ a : α, f a = 1) : ∃ p : PMF α, ∀ a, pmfReal p a = f a :=
  ⟨pmfOfReal f hf0 hf1, pmfReal_pmfOfReal f hf0 hf1⟩

/-- Real probability mass of an injective pushforward `p.map f` at `f a`. -/
lemma pmfReal_map_inj {α β : Type*} (p : PMF α) {f : α → β}
    (hf : Function.Injective f) (a : α) : pmfReal (p.map f) (f a) = pmfReal p a := by
  classical
  rw [pmfReal_def, PMF.map_apply, tsum_eq_single a fun a' ha' ↦ ite_eq_right fun h ↦
    ha' (hf h.symm), ite_eq_left rfl, pmfReal_def]

/-- Vanishing of `pmfReal (p.map f)` outside the range of `f`. -/
lemma pmfReal_map_not_mem {α β : Type*} (p : PMF α) {f : α → β} {b : β}
    (hb : b ∉ Set.range f) : pmfReal (p.map f) b = 0 := by
  classical
  rw [pmfReal_def, PMF.map_apply, tsum_eq_zero_iff.2 fun a ↦
    ite_eq_right fun h ↦ hb ⟨a, h.symm⟩, ENNReal.toReal_zero]

/-- Invariance of `entropy2` under an injective alphabet map `f : α → β`. -/
lemma entropy2_map_inj {α β : Type*} [Fintype α] [Fintype β] (p : PMF α)
    {f : α → β} (hf : Function.Injective f) : entropy2 (p.map f) = entropy2 p := by
  classical
  rw [entropy2_def, entropy2_def]; congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun b _ hb ↦ by
    have hnb : b ∉ Set.range f := fun ⟨a, ha⟩ ↦
      hb (Finset.mem_image.2 ⟨a, Finset.mem_univ a, ha⟩)
    simp [pmfReal_map_not_mem p hnb], Finset.sum_image fun a₁ _ a₂ _ h ↦ hf h]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [pmfReal_map_inj p hf a]

/-- Invariance of public-mechanism leakage $I(X; U)$ and utility $I(Y; U)$ under an injective
output relabeling `f : U → V`. -/
lemma mutualInfo2_public_map_inj [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    (pXY : PMF (X × Y)) (W : Y → PMF U) {f : U → V} (hf : Function.Injective f) :
    mutualInfo2 (publicXU pXY fun y ↦ (W y).map f) = mutualInfo2 (publicXU pXY W) ∧
      mutualInfo2 (publicYU pXY fun y ↦ (W y).map f) = mutualInfo2 (publicYU pXY W) := by
  classical
  have hinjX : Function.Injective (Prod.map (id : X → X) f) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (Prod.mk.inj h).1 (hf (Prod.mk.inj h).2)
  have hinjY : Function.Injective (Prod.map (id : Y → Y) f) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (Prod.mk.inj h).1 (hf (Prod.mk.inj h).2)
  have hmapXU : (publicXU pXY fun y ↦ (W y).map f) = (publicXU pXY W).map (Prod.map id f) :=
    pmf_ext_real fun ⟨x, v⟩ ↦ by
      rw [pmfReal_publicXU]; by_cases hv : v ∈ Set.range f
      · obtain ⟨u, rfl⟩ := hv
        rw [show (x, f u) = Prod.map id f (x, u) from rfl, pmfReal_map_inj _ hinjX,
            pmfReal_publicXU]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [pmfReal_map_inj _ hf]
      · rw [pmfReal_map_not_mem _ fun ⟨p, h⟩ ↦ hv ⟨p.2, (Prod.mk.inj h).2⟩]
        exact Finset.sum_eq_zero fun y _ ↦ by rw [pmfReal_map_not_mem _ hv, mul_zero]
  have hmapYU : (publicYU pXY fun y ↦ (W y).map f) = (publicYU pXY W).map (Prod.map id f) :=
    pmf_ext_real fun ⟨y, v⟩ ↦ by
      rw [pmfReal_publicYU]; by_cases hv : v ∈ Set.range f
      · obtain ⟨u, rfl⟩ := hv
        rw [show (y, f u) = Prod.map id f (y, u) from rfl,
          pmfReal_map_inj _ hinjY, pmfReal_publicYU, pmfReal_map_inj _ hf]
      · have hnot : (y, v) ∉ Set.range (Prod.map (id : Y → Y) f) :=
          fun ⟨p, h⟩ ↦ hv ⟨p.2, (Prod.mk.inj h).2⟩
        rw [pmfReal_map_not_mem _ hnot, pmfReal_map_not_mem _ hv, mul_zero]
  have hsndU : (publicU pXY fun y ↦ (W y).map f) = (publicU pXY W).map f :=
    pmf_ext_real fun v ↦ by
      rw [pmfReal_publicU]; by_cases hv : v ∈ Set.range f
      · obtain ⟨u, rfl⟩ := hv; rw [pmfReal_map_inj _ hf, pmfReal_publicU]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [pmfReal_map_inj _ hf]
      · rw [pmfReal_map_not_mem _ hv]
        exact Finset.sum_eq_zero fun y _ ↦ by rw [pmfReal_map_not_mem _ hv, mul_zero]
  exact ⟨by rw [mutualInfo2_def, mutualInfo2_def, jointFst_publicXU, jointFst_publicXU,
    jointSnd_publicXU, jointSnd_publicXU, hsndU, hmapXU, entropy2_map_inj _ hf,
    entropy2_map_inj _ hinjX],
    by rw [mutualInfo2_def, mutualInfo2_def, jointFst_publicYU, jointFst_publicYU,
    jointSnd_publicYU, jointSnd_publicYU, hsndU, hmapYU, entropy2_map_inj _ hf,
    entropy2_map_inj _ hinjY]⟩

/-- Base-2 entropy of a PMF supported on two distinct points `y₀ ≠ y₁` with masses `f` and
`1 - f` equals `binEntropy2 f`. -/
lemma entropy2_two_point [Fintype Y] (q : PMF Y) {y₀ y₁ : Y} (hne : y₀ ≠ y₁)
    {f : ℝ} (hq0 : pmfReal q y₀ = f) (hq1 : pmfReal q y₁ = 1 - f)
    (hq_other : ∀ y, y ≠ y₀ → y ≠ y₁ → pmfReal q y = 0) : entropy2 q = binEntropy2 f := by
  classical
  rw [entropy2_def, binEntropy2_eq_negMulLog]; congr 1
  rw [← Finset.sum_subset (Finset.subset_univ {y₀, y₁}) fun y _ hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    simp [hq_other y hy.1 hy.2], Finset.sum_pair hne, hq0, hq1]

/-- Concavity inequality $(1 - t) H(q_1) + t H(q_2) \le H(q)$ for a convex combination of PMFs
expressed via pointwise `pmfReal` masses. -/
lemma entropy2_convex_comb [Fintype Y] (q q₁ q₂ : PMF Y) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hmix : ∀ y : Y, pmfReal q y = (1 - t) * pmfReal q₁ y + t * pmfReal q₂ y) :
    (1 - t) * entropy2 q₁ + t * entropy2 q₂ ≤ entropy2 q := by
  rw [entropy2_def, entropy2_def, entropy2_def,
    show (1 - t) * ((∑ y : Y, Real.negMulLog (pmfReal q₁ y)) / Real.log 2) +
      t * ((∑ y : Y, Real.negMulLog (pmfReal q₂ y)) / Real.log 2) =
      (∑ y : Y, ((1 - t) * Real.negMulLog (pmfReal q₁ y) + t * Real.negMulLog (pmfReal q₂ y))) /
        Real.log 2 by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ ?_) (by positivity)
  rw [hmix y]; exact Real.concaveOn_negMulLog.2 (pmfReal_nonneg q₁ y) (pmfReal_nonneg q₂ y)
    (sub_nonneg.mpr ht1) ht0 (by ring)

/-- Enumeration of a two-element finite type `X` given a distinguished element `x₀ : X`. -/
lemma binary_exists_other {X : Type*} [Fintype X] [DecidableEq X]
    (hX : Fintype.card X = 2) (x₀ : X) :
    ∃ x₁ : X, x₁ ≠ x₀ ∧ Finset.univ = ({x₀, x₁} : Finset X) := by
  have hx₁ : ∃ x₁ : X, x₁ ≠ x₀ := by
    by_contra h; push Not at h
    exact absurd (Fintype.card_le_one_iff.2 fun a b ↦ (h a).trans (h b).symm) (by omega)
  obtain ⟨x₁, hx₁_ne⟩ := hx₁
  exact ⟨x₁, hx₁_ne,
    (Finset.eq_univ_of_card {x₀, x₁} (by rw [Finset.card_pair hx₁_ne.symm, hX])).symm⟩

/-- Complementary row relation $\mathbf{P}_{X \mid Y}(x_1, y) = 1 - \mathbf{P}_{X \mid Y}(x_0, y)$
when $|\mathcal{X}| = 2$ and $p_Y(y) > 0$. -/
lemma condMatrixXY_binary_other [Fintype X]
    (hX : Fintype.card X = 2) (pXY : PMF (X × Y)) {x₀ x₁ : X} (hx : x₁ ≠ x₀)
    {y : Y} (hy : jointSnd pXY y ≠ 0) : condMatrixXY pXY x₁ y = 1 - condMatrixXY pXY x₀ y := by
  classical
  obtain ⟨x₁', hx₁', huniv⟩ := binary_exists_other hX x₀
  have hx_eq : x₁ = x₁' := by
    have hmem : x₁ ∈ ({x₀, x₁'} : Finset X) := huniv ▸ Finset.mem_univ x₁
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; exact hmem.resolve_left hx
  subst hx_eq; have hsum := condMatrixXY_col_sum pXY hy
  rw [huniv, Finset.sum_pair hx₁'.symm] at hsum; linarith

/-- Single-row linear balance criterion for membership in `publicPerfectPrivacyPolytope pXY` when
$|\mathcal{X}| = 2$. -/
lemma polytope_mem_of_binary_eq [Fintype X] [Fintype Y]
    (hX : Fintype.card X = 2) (pXY : PMF (X × Y)) (x₀ : X) (q : PMF Y)
    (hsupp : ∀ y : Y, jointSnd pXY y = 0 → q y = 0)
    (hbal : ∑ y : Y, (condMatrixXY pXY x₀ y - pmfReal (jointFst pXY) x₀) * pmfReal q y = 0) :
    q ∈ publicPerfectPrivacyPolytope pXY := by
  classical
  obtain ⟨x₁, hx₁, huniv⟩ := binary_exists_other hX x₀
  have hp1 : pmfReal (jointFst pXY) x₁ = 1 - pmfReal (jointFst pXY) x₀ := by
    have hsum := sum_pmfReal_eq_one (jointFst pXY)
    rw [huniv, Finset.sum_pair hx₁.symm] at hsum; linarith
  have hqx₀ : ∑ y : Y, condMatrixXY pXY x₀ y * pmfReal q y = pmfReal (jointFst pXY) x₀ := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_pmfReal_eq_one, mul_one] at hbal
    linarith
  refine ⟨hsupp, fun x ↦ ?_⟩
  have hmem : x ∈ ({x₀, x₁} : Finset X) := huniv ▸ Finset.mem_univ x
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | hx
  · simpa [condMatrixXY_apply] using hqx₀
  · rw [hx, hp1, ← sum_pmfReal_eq_one q, ← hqx₀, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : jointSnd pXY y = 0
    · simp [hy, (pmfReal_eq_zero_iff q y).2 (hsupp y hy)]
    · have hc1 : pmfReal (condPMF pXY y hy) x₁ = 1 - condMatrixXY pXY x₀ y := by
        rw [← condMatrixXY_binary_other hX pXY hx₁ hy, condMatrixXY_apply, dite_eq_left hy]
      rw [dite_eq_left hy, hc1]; ring

/-- Reindexing a `dite`-guarded sum over `α` to a sum over the subtype `S : Finset α`. -/
lemma sum_dite_eq_sum_coe {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    (f : ∀ a : α, a ∈ S → ℝ) :
    ∑ a : α, (if ha : a ∈ S then f a ha else 0) = ∑ a : S, f a.1 a.2 := by
  rw [← Finset.sum_subset (Finset.subset_univ S) fun a _ ha ↦ dite_eq_right fun h ↦ absurd h ha,
    ← Finset.sum_coe_sort S]; exact Finset.sum_congr rfl fun a _ ↦ dite_eq_left a.2

/-- Construction of a two-point `PMF` on `Y` with prescribed weight `f ∈ [0, 1]` on `a` and
`1 - f` on `b`, together with its binary entropy `binEntropy2 f`. -/
lemma two_point_pmf {Y : Type*} [Fintype Y]
    (a b : Y) (hne : a ≠ b) {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    ∃ q : PMF Y, pmfReal q a = f ∧ pmfReal q b = 1 - f ∧
      (∀ y, y ≠ a → y ≠ b → pmfReal q y = 0) ∧ entropy2 q = binEntropy2 f := by
  classical
  obtain ⟨q, hq⟩ := pmf_ofFintype_real_eq
    (fun y : Y ↦ if y = a then f else if y = b then 1 - f else 0)
    (fun y ↦ by split_ifs <;> linarith)
    (by rw [← Finset.sum_subset (Finset.subset_univ {a, b}) fun y _ hy ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
          simp [hy.1, hy.2], Finset.sum_pair hne]; simp [hne.symm])
  refine ⟨q, by simp [hq], by simp [hq, hne.symm], fun y ha hb ↦ by simp [hq, ha, hb],
    entropy2_two_point q hne (by simp [hq]) (by simp [hq, hne.symm])
      (fun y ha hb ↦ by simp [hq, ha, hb])⟩

/-- Zero-mean linear balance identity $\sum_y (\mathbf{P}_{X \mid Y}(x_0, y) - p_X(x_0)) q(y) = 0$
for any distribution `q ∈ publicPerfectPrivacyPolytope pXY`. -/
lemma polytope_balance_eq {X Y : Type*} [Fintype Y]
    (pXY : PMF (X × Y)) (x₀ : X) (q : PMF Y) (hq : q ∈ publicPerfectPrivacyPolytope pXY) :
    ∑ y : Y, (condMatrixXY pXY x₀ y - pmfReal (jointFst pXY) x₀) * pmfReal q y = 0 := by
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_pmfReal_eq_one, mul_one]
  have h1 : ∑ y : Y, condMatrixXY pXY x₀ y * pmfReal q y = pmfReal (jointFst pXY) x₀ := by
    rw [← hq.2 x₀]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : jointSnd pXY y = 0
    · simp [hy, (pmfReal_eq_zero_iff q y).2 (hq.1 y hy)]
    · rw [condMatrixXY_apply, dite_eq_left hy, dite_eq_left hy]
  linarith

/-- Enumeration of a three-element finite type `Y` by three pairwise distinct elements. -/
lemma ternary_univ_eq {Y : Type*} [Fintype Y] [DecidableEq Y]
    (hY : Fintype.card Y = 3) {a b c : Y} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Finset.univ : Finset Y) = {a, b, c} :=
  (Finset.eq_univ_of_card {a, b, c} (by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc, hY])).symm

/-- Entropy lower bound for a three-point `PMF` satisfying a linear balance constraint against two
extreme two-point distributions sharing a common pivot `y₁`. -/
lemma ternary_wedge_entropy_le {Y : Type*} [Fintype Y]
    (hY_card : Fintype.card Y = 3) {y₁ y₂ y₃ : Y} (hy12 : y₁ ≠ y₂)
    (hy13 : y₁ ≠ y₃) (hy23 : y₂ ≠ y₃) {c₁ c₂ c₃ p : ℝ} (hc1 : c₁ ≠ p)
    (_hc2 : c₂ ≠ p) (_hc3 : c₃ ≠ p) (hc12 : c₁ ≠ c₂) (hc13 : c₁ ≠ c₃)
    {q : PMF Y} (hsum1 : ∑ y : Y, pmfReal q y = 1)
    (hbal : (c₁ - p) * pmfReal q y₁ + (c₂ - p) * pmfReal q y₂ + (c₃ - p) * pmfReal q y₃ = 0)
    (ha₂ : 0 ≤ (c₁ - p) / (c₁ - c₂)) (ha₂1 : (c₁ - p) / (c₁ - c₂) ≤ 1)
    (ha₃ : 0 ≤ (c₁ - p) / (c₁ - c₃)) (ha₃1 : (c₁ - p) / (c₁ - c₃) ≤ 1) :
    (pmfReal q y₂ / ((c₁ - p) / (c₁ - c₂))) * binEntropy2 ((c₁ - p) / (c₁ - c₂)) +
      (pmfReal q y₃ / ((c₁ - p) / (c₁ - c₃))) * binEntropy2 ((c₁ - p) / (c₁ - c₃)) ≤
      entropy2 q := by
  classical
  let f₂ := (c₁ - p) / (c₁ - c₂); let f₃ := (c₁ - p) / (c₁ - c₃)
  have hf₂0 : 0 < f₂ := lt_of_le_of_ne ha₂
    (div_ne_zero (sub_ne_zero.mpr hc1) (sub_ne_zero.mpr hc12)).symm
  have hf₃0 : 0 < f₃ := lt_of_le_of_ne ha₃
    (div_ne_zero (sub_ne_zero.mpr hc1) (sub_ne_zero.mpr hc13)).symm
  obtain ⟨q₂₁, hq21_2, hq21_1, hq21_o, hq21_ent⟩ := two_point_pmf y₂ y₁ hy12.symm ha₂ ha₂1
  obtain ⟨q₃₁, hq31_3, hq31_1, hq31_o, hq31_ent⟩ := two_point_pmf y₃ y₁ hy13.symm ha₃ ha₃1
  let t := pmfReal q y₃ / f₃
  have ht0 : 0 ≤ t := div_nonneg (pmfReal_nonneg _ _) hf₃0.le
  rw [ternary_univ_eq hY_card hy12 hy13 hy23, Finset.sum_insert (by simp [hy12, hy13]),
    Finset.sum_pair hy23] at hsum1
  have hq1_sub : pmfReal q y₁ = 1 - pmfReal q y₂ - pmfReal q y₃ := by linarith
  have hlin : (c₁ - c₂) * pmfReal q y₂ + (c₁ - c₃) * pmfReal q y₃ = c₁ - p := by
    rw [hq1_sub] at hbal; linarith
  have hc1p : c₁ - p ≠ 0 := sub_ne_zero.mpr hc1
  have hc12' : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hc12
  have hc13' : c₁ - c₃ ≠ 0 := sub_ne_zero.mpr hc13
  have h1t : 1 - t = pmfReal q y₂ / f₂ := by
    dsimp [t, f₂, f₃]; field_simp; linarith
  have ht1 : t ≤ 1 := by linarith [div_nonneg (pmfReal_nonneg q y₂) hf₂0.le]
  have hmix : ∀ y : Y, pmfReal q y = (1 - t) * pmfReal q₂₁ y + t * pmfReal q₃₁ y := fun y ↦ by
    have hm : y ∈ ({y₁, y₂, y₃} : Finset Y) :=
      ternary_univ_eq hY_card hy12 hy13 hy23 ▸ Finset.mem_univ y
    rcases Finset.mem_insert.1 hm with h_eq1 | hm'
    · rw [h_eq1, hq1_sub, hq21_1, hq31_1, h1t]
      dsimp only [t, f₂, f₃]; field_simp; rw [← hlin]; ring
    · rcases Finset.mem_insert.1 hm' with h_eq2 | hm''
      · rw [h_eq2, hq21_2, hq31_o y₂ hy23 hy12.symm, h1t, mul_zero, add_zero]
        exact (div_mul_cancel₀ _ hf₂0.ne').symm
      · rw [Finset.mem_singleton.1 hm'', hq21_o y₃ hy23.symm hy13.symm, hq31_3, mul_zero, zero_add]
        exact (div_mul_cancel₀ _ hf₃0.ne').symm
  have hc := entropy2_convex_comb q q₂₁ q₃₁ ht0 ht1 hmix
  rwa [hq21_ent, hq31_ent, h1t] at hc

end PolytopeHelpers

/-! ### Cardinality-Rank Bound (`Lemma 4`) -/

section Lemma4

variable {X Y U : Type*}

private lemma exists_polytope_split_of_ker [Finite X] [Fintype Y]
    {pXY : PMF (X × Y)} {q : PMF Y} (hq : q ∈ publicPerfectPrivacyPolytope pXY)
    {S : Finset Y} (hS : S = Finset.univ.filter fun y : Y ↦ 0 < pmfReal q y)
    {v₀ : S → ℝ} (hv₀_ne : v₀ ≠ 0)
    (hv₀_ker : ∀ x : X, ∑ y : S, condMatrixXY pXY x y.1 * v₀ y = 0) :
    ∃ q₁ q₂ : PMF Y, q₁ ≠ q₂ ∧
      q = q₁.mix (a := (2⁻¹ : ℝ≥0)) (b := (2⁻¹ : ℝ≥0)) (by norm_num) q₂ ∧
      q₁ ∈ publicPerfectPrivacyPolytope pXY ∧ q₂ ∈ publicPerfectPrivacyPolytope pXY := by
  classical
  let _ := Fintype.ofFinite X
  have hS_supp : ∀ y : Y, y ∈ S ↔ 0 < pmfReal q y := fun y ↦ by rw [hS, Finset.mem_filter]; simp
  have hS_zero : ∀ y : Y, y ∉ S → pmfReal q y = 0 := fun y hy ↦
    le_antisymm (not_lt.mp ((hS_supp y).not.mp hy)) (pmfReal_nonneg q y)
  have hS_snd : ∀ y : S, jointSnd pXY y.1 ≠ 0 := fun y hy0 ↦
    ((hS_supp y.1).1 y.2).ne' ((pmfReal_eq_zero_iff q y.1).2 (hq.1 y.1 hy0))
  have hv₀_sum : ∑ y : S, v₀ y = 0 := by
    calc ∑ y : S, v₀ y = ∑ y : S, (∑ x : X, condMatrixXY pXY x y.1) * v₀ y :=
          Finset.sum_congr rfl fun y _ ↦ by rw [condMatrixXY_col_sum pXY (hS_snd y), one_mul]
      _ = ∑ x : X, ∑ y : S, condMatrixXY pXY x y.1 * v₀ y := by
          simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun x _ ↦ hv₀_ker x
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : S, v₀ y₀ ≠ 0 := by by_contra h; push Not at h; exact hv₀_ne (funext h)
  let v : Y → ℝ := fun y ↦ if hy : y ∈ S then v₀ ⟨y, hy⟩ else 0
  let M : ℝ := 1 + ∑ y : Y, |v y|; have hM_pos : 0 < M := by positivity
  have him_ne : (S.image (pmfReal q)).Nonempty := ⟨pmfReal q y₀.1, Finset.mem_image_of_mem _ y₀.2⟩
  let qmin : ℝ := (S.image (pmfReal q)).min' him_ne
  have hqmin_pos : 0 < qmin := by
    obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.1 (Finset.min'_mem (S.image (pmfReal q)) him_ne)
    change 0 < (S.image (pmfReal q)).min' him_ne; rw [← hy_eq]; exact (hS_supp y).1 hy
  let δ : ℝ := qmin / (2 * M); have hδ_pos : 0 < δ := by positivity
  have hpos_pmf : ∀ s : ℝ, |s| ≤ 1 → ∃ q' : PMF Y,
      (∀ y, pmfReal q' y = pmfReal q y + s * δ * v y) ∧ q' ∈ publicPerfectPrivacyPolytope pXY :=
    fun s hs ↦ by
      have h0 : ∀ y : Y, 0 ≤ pmfReal q y + s * δ * v y := fun y ↦ by
        by_cases hy : y ∈ S
        · have hb : δ * |v y| ≤ pmfReal q y / 2 := by
            calc δ * |v y| = (qmin / 2) * (|v y| / M) := by dsimp [δ]; field_simp
              _ ≤ (qmin / 2) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hM_pos).2 (by
                linarith [Finset.single_le_sum (f := fun y' : Y ↦ |v y'|)
                  (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y)])) (by positivity)
              _ ≤ pmfReal q y / 2 := by
                linarith [Finset.min'_le _ _ (Finset.mem_image_of_mem (pmfReal q) hy)]
          have habs : |s * δ * v y| ≤ pmfReal q y / 2 := by
            rw [abs_mul, abs_mul, abs_of_pos hδ_pos]
            calc |s| * δ * |v y| ≤ 1 * δ * |v y| := by gcongr
              _ ≤ pmfReal q y / 2 := by linarith
          linarith [(abs_le.1 habs).1, pmfReal_nonneg q y]
        · simp [v, hy, hS_zero y hy]
      have hv_sum : ∑ y : Y, v y = 0 :=
        (sum_dite_eq_sum_coe S fun y hy ↦ v₀ ⟨y, hy⟩).trans hv₀_sum
      obtain ⟨q', hq'⟩ := pmf_ofFintype_real_eq _ h0 (by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_pmfReal_eq_one, hv_sum, mul_zero,
          add_zero])
      refine ⟨q', hq', fun y hy ↦ ?_, fun x ↦ ?_⟩
      · have hyS : y ∉ S := fun h ↦ hS_snd ⟨y, h⟩ hy
        rw [← pmfReal_eq_zero_iff, hq' y, hS_zero y hyS]; simp [v, hyS]
      · have hvx : ∑ y : Y, condMatrixXY pXY x y * v y = 0 :=
          (Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ S <;> simp [v, hy]).trans
            ((sum_dite_eq_sum_coe S fun y hy ↦ condMatrixXY pXY x y * v₀ ⟨y, hy⟩).trans (hv₀_ker x))
        have hterm : ∀ y : Y,
            (if hy : jointSnd pXY y ≠ 0 then pmfReal (condPMF pXY y hy) x * pmfReal q' y else 0) =
              (if hy : jointSnd pXY y ≠ 0 then pmfReal (condPMF pXY y hy) x * pmfReal q y else 0) +
                s * δ * (condMatrixXY pXY x y * v y) := fun y ↦ by
          by_cases hy : jointSnd pXY y ≠ 0
          · rw [dite_eq_left hy, dite_eq_left hy, condMatrixXY_apply, dite_eq_left hy, hq' y]; ring
          · simp [hy]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hvx, mul_zero, add_zero]
        exact hq.2 x
  obtain ⟨q₁, hq₁, hq₁_mem⟩ := hpos_pmf 1 (by norm_num)
  obtain ⟨q₂, hq₂, hq₂_mem⟩ := hpos_pmf (-1) (by norm_num)
  refine ⟨q₁, q₂, fun heq ↦ hy₀ ?_, pmf_ext_real fun y ↦ ?_, hq₁_mem, hq₂_mem⟩
  · have hdiff := congrArg (fun p : PMF Y ↦ pmfReal p y₀.1) heq
    rw [hq₁ y₀.1, hq₂ y₀.1, show v y₀.1 = v₀ y₀ from dite_eq_left y₀.2] at hdiff
    exact (mul_eq_zero.1 (by linarith : 2 * δ * v₀ y₀ = 0)).resolve_left (by positivity)
  · rw [pmfReal_mix, hq₁ y, hq₂ y]; norm_num; ring_nf

/-- Posterior support-rank bound for optimal zero-leakage public mechanisms: if `W : Y → PMF U`
achieves $g_0(X, Y)$ with $I(X; U) = 0$, then every active realization $u \in \mathcal{U}$
($p_U(u) > 0$) satisfies
$|\{y \in \mathcal{Y} \mid p_{Y \mid U}(y \mid u) > 0\}| \le \mathrm{rank}(\mathbf{P}_{X \mid Y})$.
-/
theorem publicOptimal_support_card_le_rank [Fintype X] [Fintype Y] [Fintype U]
    {pXY : PMF (X × Y)} {W : Y → PMF U} (hXU : mutualInfo2 (publicXU pXY W) = 0)
    (hopt : mutualInfo2 (publicYU pXY W) = publicTradeoff pXY 0)
    (u : U) (hu : publicU pXY W u ≠ 0) :
    (Finset.univ.filter fun y : Y ↦
      0 < pmfReal (condPMF (publicYU pXY W) u (by simpa [jointSnd_publicYU] using hu)) y).card ≤
      (condMatrixXY pXY).rank := by
  classical
  by_contra! hlt
  let q : PMF Y := condPMF (publicYU pXY W) u (by simpa [jointSnd_publicYU] using hu)
  let S : Finset Y := Finset.univ.filter fun y : Y ↦ 0 < pmfReal q y
  have hS_lt : (condMatrixXY pXY).rank < S.card := hlt
  have hq_mem : q ∈ publicPerfectPrivacyPolytope pXY := condPMF_publicYU_mem_polytope hXU u hu
  let T : (S → ℝ) →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun v x ↦ ∑ y : S, condMatrixXY pXY x y.1 * v y
      map_add' := fun v₁ v₂ ↦ by ext x; simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by ring }
  have hfin_range : Module.finrank ℝ (LinearMap.range T) ≤ (condMatrixXY pXY).rank :=
    (Submodule.finrank_mono (by
      rintro z ⟨v, rfl⟩; refine ⟨fun y ↦ if hy : y ∈ S then v ⟨y, hy⟩ else 0, funext fun x ↦ ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      exact (Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ S <;> simp [hy]).trans
        (sum_dite_eq_sum_coe S fun y hy ↦ condMatrixXY pXY x y * v ⟨y, hy⟩))).trans_eq rfl
  have hrk_null := LinearMap.finrank_range_add_finrank_ker T
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrk_null
  have hnt : Nontrivial (LinearMap.ker T) := (Module.finrank_pos_iff (R := ℝ)).1 (by omega)
  obtain ⟨⟨v₀, hv₀_mem⟩, hv₀_ne_sub⟩ := @exists_ne (LinearMap.ker T) hnt 0
  obtain ⟨q₁, q₂, hq_ne, hq_mix, hq₁_mem, hq₂_mem⟩ := exists_polytope_split_of_ker hq_mem rfl
    (fun h ↦ hv₀_ne_sub (Subtype.ext h)) (fun x ↦ congrFun (LinearMap.mem_ker.1 hv₀_mem) x)
  have hmix_lt : (2⁻¹ : ℝ) * entropy2 q₁ + (2⁻¹ : ℝ) * entropy2 q₂ < entropy2 q := by
    have hlt' := entropy2_mix_lt_of_ne (by norm_num : (0 : ℝ≥0) < 2⁻¹)
      (by norm_num : (0 : ℝ≥0) < 2⁻¹) (by norm_num) hq_ne
    rwa [← hq_mix] at hlt'
  let w' : U ⊕ Bool → ℝ
    | Sum.inl u' => if u' = u then 0 else pmfReal (publicU pXY W) u'
    | Sum.inr _ => (2⁻¹ : ℝ) * pmfReal (publicU pXY W) u
  let q' : U ⊕ Bool → PMF Y
    | Sum.inl u' => if hu' : publicU pXY W u' ≠ 0 then
        condPMF (publicYU pXY W) u' (by simpa [jointSnd_publicYU] using hu') else jointSnd pXY
    | Sum.inr true => q₁
    | Sum.inr false => q₂
  have hsum_w'_mul : ∀ φ : PMF Y → ℝ, (∑ s : U ⊕ Bool, w' s * φ (q' s)) =
      (∑ u' ∈ Finset.univ.erase u, pmfReal (publicU pXY W) u' *
        φ (if hu' : publicU pXY W u' ≠ 0 then
          condPMF (publicYU pXY W) u' (by simpa [jointSnd_publicYU] using hu') else jointSnd pXY)) +
      (2⁻¹ : ℝ) * pmfReal (publicU pXY W) u * (φ q₁ + φ q₂) := fun φ ↦ by
    rw [Fintype.sum_sum_type, Fintype.sum_bool,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    simp only [w', q', ite_true, zero_mul, zero_add]
    rw [Finset.sum_congr rfl fun u' hu' ↦ by rw [ite_eq_right (Finset.mem_erase.1 hu').1]]; ring
  have hw'0 : ∀ s, 0 ≤ w' s := fun s ↦ by
    rcases s with u' | b <;> dsimp [w']
    · split_ifs <;> [exact le_rfl; exact pmfReal_nonneg _ _]
    · exact mul_nonneg (by norm_num) (pmfReal_nonneg _ _)
  have hw'1 : ∑ s, w' s = 1 := by
    have h := hsum_w'_mul (fun _ ↦ 1); simp only [mul_one] at h
    have hsumU := sum_pmfReal_eq_one (publicU pXY W)
    rw [← Finset.add_sum_erase Finset.univ (pmfReal (publicU pXY W)) (Finset.mem_univ u)] at hsumU
    linarith
  have hq'_mem : ∀ s, q' s ∈ publicPerfectPrivacyPolytope pXY := fun s ↦ by
    rcases s with u' | b <;> dsimp [q']
    · by_cases hu' : publicU pXY W u' ≠ 0
      · rw [dite_eq_left hu']; exact condPMF_publicYU_mem_polytope hXU u' hu'
      · rw [dite_eq_right hu']
        exact ⟨fun _ hy ↦ hy, fun x ↦ by
          have h := sum_condMatrixXY_mul_jointSnd pXY x
          simp_rw [condMatrixXY_apply, dite_mul, zero_mul] at h; exact h⟩
    · cases b <;> [exact hq₂_mem; exact hq₁_mem]
  have hq'_mix : ∀ y : Y, ∑ s, w' s * pmfReal (q' s) y = pmfReal (jointSnd pXY) y := fun y ↦ by
    rw [hsum_w'_mul (fun p ↦ pmfReal p y)]
    have hmix_y := congrArg (fun p : PMF Y ↦ pmfReal p y) hq_mix; rw [pmfReal_mix] at hmix_y
    have hterm_er : ∀ u' ∈ Finset.univ.erase u,
        pmfReal (publicU pXY W) u' * pmfReal (if hu' : publicU pXY W u' ≠ 0 then
          condPMF (publicYU pXY W) u' (by simpa [jointSnd_publicYU] using hu')
        else jointSnd pXY) y = pmfReal (jointSnd pXY) y * pmfReal (W y) u' := fun u' _ ↦ by
      by_cases hu'0 : publicU pXY W u' = 0
      · have hur : pmfReal (publicU pXY W) u' = 0 := (pmfReal_eq_zero_iff _ _).2 hu'0
        have hle : pmfReal (jointSnd pXY) y * pmfReal (W y) u' ≤ pmfReal (publicU pXY W) u' := by
          rw [pmfReal_publicU]
          exact Finset.single_le_sum (f := fun y' ↦ pmfReal (jointSnd pXY) y' * pmfReal (W y') u')
            (fun _ _ ↦ mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _)) (Finset.mem_univ y)
        rw [hur] at hle
        rw [hur, zero_mul, le_antisymm hle (mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _))]
      · rw [dite_eq_left hu'0, pmfReal_condPMF, pmfReal_publicYU, jointSnd_publicYU,
          mul_div_cancel₀ _ ((pmfReal_pos_iff _ _).2 hu'0).ne']
    rw [Finset.sum_congr rfl hterm_er]
    have hsum_W : ∑ u' : U, pmfReal (jointSnd pXY) y * pmfReal (W y) u' =
        pmfReal (jointSnd pXY) y := by rw [← Finset.mul_sum, sum_pmfReal_eq_one, mul_one]
    rw [← Finset.add_sum_erase Finset.univ (fun u' ↦ pmfReal (jointSnd pXY) y * pmfReal (W y) u')
      (Finset.mem_univ u)] at hsum_W
    have hu_term : pmfReal (publicU pXY W) u * pmfReal q y =
        pmfReal (jointSnd pXY) y * pmfReal (W y) u := by
      dsimp [q]; rw [pmfReal_condPMF, pmfReal_publicYU, jointSnd_publicYU,
        mul_div_cancel₀ _ ((pmfReal_pos_iff _ _).2 hu).ne']
    have hcomb : (2⁻¹ : ℝ) * pmfReal (publicU pXY W) u * (pmfReal q₁ y + pmfReal q₂ y) =
        pmfReal (publicU pXY W) u * pmfReal q y := by
      calc (2⁻¹ : ℝ) * pmfReal (publicU pXY W) u * (pmfReal q₁ y + pmfReal q₂ y)
          = pmfReal (publicU pXY W) u *
              (((2⁻¹ : ℝ≥0) : ℝ) * pmfReal q₁ y + ((2⁻¹ : ℝ≥0) : ℝ) * pmfReal q₂ y) := by
            norm_num; ring
        _ = pmfReal (publicU pXY W) u * pmfReal q y := by rw [← hmix_y]
    linarith
  have hle_lp := decomp_le_publicTradeoff_zero pXY w' q' hw'0 hw'1 hq'_mem hq'_mix
  have hent_lt : ∑ s, w' s * entropy2 (q' s) < condEntropy2 (publicYU pXY W) := by
    rw [hsum_w'_mul entropy2, condEntropy2_publicYU_eq,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), dite_eq_left hu]
    have hterm_er : ∀ u' ∈ Finset.univ.erase u,
        pmfReal (publicU pXY W) u' * entropy2 (if hu' : publicU pXY W u' ≠ 0 then
          condPMF (publicYU pXY W) u' (by simpa [jointSnd_publicYU] using hu')
        else jointSnd pXY) = if hu' : publicU pXY W u' ≠ 0 then pmfReal (publicU pXY W) u' *
          entropy2 (condPMF (publicYU pXY W) u' (by simpa [jointSnd_publicYU] using hu'))
        else 0 := fun u' _ ↦ by
      by_cases hu'0 : publicU pXY W u' = 0 <;> simp [hu'0, (pmfReal_eq_zero_iff _ _).2]
    rw [Finset.sum_congr rfl hterm_er]
    have hu_pos : 0 < pmfReal (publicU pXY W) u := (pmfReal_pos_iff _ _).2 hu
    have hlt_u : (2⁻¹ : ℝ) * pmfReal (publicU pXY W) u * (entropy2 q₁ + entropy2 q₂) <
        pmfReal (publicU pXY W) u * entropy2 q :=
      (by ring : (2⁻¹ : ℝ) * pmfReal (publicU pXY W) u * (entropy2 q₁ + entropy2 q₂) =
        pmfReal (publicU pXY W) u * ((2⁻¹ : ℝ) * entropy2 q₁ + (2⁻¹ : ℝ) * entropy2 q₂)).symm ▸
        mul_lt_mul_of_pos_left hmix_lt hu_pos
    change _ + _ < pmfReal (publicU pXY W) u * entropy2 q + _; linarith
  have hI_eq : mutualInfo2 (publicYU pXY W) =
      entropy2 (jointSnd pXY) - condEntropy2 (publicYU pXY W) := by
    rw [mutualInfo2_eq_entropy_sub_condEntropy, jointFst_publicYU]
  rw [← hopt, hI_eq] at hle_lp
  have hent_lt' : ∑ j, w' j * entropy2 (q' j) < condEntropy2 (publicYU pXY W) := hent_lt
  linarith

/-- For binary private data ($|\mathcal{X}| = 2$), every active realization $u$ of an optimal
zero-leakage public mechanism is supported on at most $2$ realizations of $Y$. -/
theorem publicOptimal_support_card_le_two_of_binary [Fintype X] [Fintype Y] [Fintype U]
    (hX : Fintype.card X = 2) {pXY : PMF (X × Y)} {W : Y → PMF U}
    (hXU : mutualInfo2 (publicXU pXY W) = 0)
    (hopt : mutualInfo2 (publicYU pXY W) = publicTradeoff pXY 0)
    (u : U) (hu : publicU pXY W u ≠ 0) :
    (Finset.univ.filter fun y : Y ↦
      0 < pmfReal (condPMF (publicYU pXY W) u (by simpa [jointSnd_publicYU] using hu)) y).card ≤
      2 :=
  (publicOptimal_support_card_le_rank hXU hopt u hu).trans
    ((condMatrixXY pXY).rank_le_card_height.trans_eq hX)

end Lemma4

/-! ### Matrix-Rank and Entropy Lower Bounds (`Section V, Eqs. (40)-(41)`) -/

section RankLowerBounds

variable {X Y : Type*}

/-- Matrix-rank lower bound on perfect-privacy public utility:
$$g_0(X, Y) \ge \left(H(Y) - \log_2 \mathrm{rank}(\mathbf{P}_{X \mid Y})\right)^+.$$ -/
theorem publicTradeoff_zero_ge_rank [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    posPart (entropy2 (jointSnd pXY) - log2 ((condMatrixXY pXY).rank : ℝ)) ≤
      publicTradeoff pXY 0 := by
  classical
  obtain ⟨W, hW_le, hW_eq⟩ := exists_publicTradeoff_maximizer pXY le_rfl
  have hXU : mutualInfo2 (publicXU pXY W) = 0 := le_antisymm hW_le (mutualInfo2_nonneg _)
  have h0 : 0 ≤ publicTradeoff pXY 0 := hW_eq ▸ mutualInfo2_nonneg _
  rw [posPart_def]
  refine max_le h0 ?_
  have hce_le : condEntropy2 (publicYU pXY W) ≤ log2 ((condMatrixXY pXY).rank : ℝ) := by
    rw [condEntropy2_publicYU_eq]
    calc (∑ u : Fin (Fintype.card Y + 3),
            if hu : publicU pXY W u ≠ 0 then
              pmfReal (publicU pXY W) u *
                entropy2 (condPMF (publicYU pXY W) u (by simpa [jointSnd_publicYU] using hu))
            else 0)
        ≤ ∑ u : Fin (Fintype.card Y + 3),
            pmfReal (publicU pXY W) u * log2 ((condMatrixXY pXY).rank : ℝ) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          by_cases hu : publicU pXY W u = 0
          · simp [hu, (pmfReal_eq_zero_iff _ _).2 hu]
          · rw [dite_eq_left hu]
            refine mul_le_mul_of_nonneg_left ?_ (pmfReal_nonneg _ _)
            let q := condPMF (publicYU pXY W) u (by simpa [jointSnd_publicYU] using hu)
            let S : Finset Y := Finset.univ.filter fun y : Y ↦ 0 < pmfReal q y
            have hsub : q.support ⊆ (S : Set Y) := fun y hy ↦ by
              rw [Finset.mem_coe, Finset.mem_filter]
              exact ⟨Finset.mem_univ y, (pmfReal_pos_iff q y).2 ((PMF.mem_support_iff q y).1 hy)⟩
            obtain ⟨y₀, hy₀⟩ := q.support_nonempty
            have hS_pos : 0 < (S.card : ℝ) :=
              Nat.cast_pos.2 (Finset.card_pos.2 ⟨y₀, hsub hy₀⟩)
            have hS_le : S.card ≤ (condMatrixXY pXY).rank :=
              publicOptimal_support_card_le_rank hXU hW_eq u hu
            exact (entropy2_le_log2_card_of_support_subset q S hsub).trans
              (log2_le_log2 hS_pos (Nat.cast_le.2 hS_le))
      _ = log2 ((condMatrixXY pXY).rank : ℝ) := by
          rw [← Finset.sum_mul, sum_pmfReal_eq_one, one_mul]
  rw [← hW_eq, mutualInfo2_eq_entropy_sub_condEntropy, jointFst_publicYU]
  linarith

/-- Marginal-entropy difference lower bound on perfect-privacy full-observation utility:
$$G_0(X, Y) \ge H(Y) - H(X).$$ -/
theorem fullTradeoff_zero_ge_entropy_sub [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    entropy2 (jointSnd pXY) - entropy2 (jointFst pXY) ≤ fullTradeoff pXY 0 := by
  obtain ⟨W, hW_le, hW_eq⟩ := exists_fullTradeoff_maximizer pXY le_rfl
  have hXU : mutualInfo2 (fullXU pXY W) = 0 := le_antisymm hW_le (mutualInfo2_nonneg _)
  have hce_zero := fullOptimal_condEntropy2_eq_zero hXU hW_eq
  have hinj1 : Function.Injective
      (fun t : (X × Y) × Fin (Fintype.card (X × Y) + 3) ↦ (t.1.2, (t.1.1, t.2))) :=
    fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦
      Prod.ext (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj h).1)
        (Prod.mk.inj (Prod.mk.inj h).2).2
  have hsnd1 : jointSnd ((fullJoint pXY W).map fun t ↦ (t.1.2, (t.1.1, t.2))) = fullXU pXY W := by
    rw [jointSnd_def, fullXU_def, PMF.map_comp]; rfl
  rw [condEntropy2_def, entropy2_map_inj _ hinj1, hsnd1] at hce_zero
  have hinj2 : Function.Injective
      (fun t : (X × Y) × Fin (Fintype.card (X × Y) + 3) ↦ (t.1.1, (t.1.2, t.2))) :=
    fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦
      Prod.ext (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
        (Prod.mk.inj (Prod.mk.inj h).2).2
  have hsnd2 : jointSnd ((fullJoint pXY W).map fun t ↦ (t.1.1, (t.1.2, t.2))) = fullYU pXY W := by
    rw [jointSnd_def, fullYU_def, PMF.map_comp]; rfl
  have hce_nn := condEntropy2_nonneg ((fullJoint pXY W).map fun t ↦ (t.1.1, (t.1.2, t.2)))
  rw [condEntropy2_def, entropy2_map_inj _ hinj2, hsnd2] at hce_nn
  rw [mutualInfo2_def, jointFst_fullXU, jointSnd_fullXU] at hXU
  rw [← hW_eq, mutualInfo2_def, jointFst_fullYU, jointSnd_fullYU]
  linarith

/-- Combined rank and marginal-entropy lower bound on perfect-privacy full-observation utility:
$$G_0(X, Y) \ge \left(H(Y) -
  \min\left\{H(X), \log_2 \mathrm{rank}(\mathbf{P}_{X \mid Y})\right\}\right)^+.$$ -/
theorem fullTradeoff_zero_ge_rank [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    posPart (entropy2 (jointSnd pXY) -
      min (entropy2 (jointFst pXY)) (log2 ((condMatrixXY pXY).rank : ℝ))) ≤
      fullTradeoff pXY 0 := by
  have hpub : posPart (entropy2 (jointSnd pXY) - log2 ((condMatrixXY pXY).rank : ℝ)) ≤
      fullTradeoff pXY 0 :=
    (publicTradeoff_zero_ge_rank pXY).trans (publicTradeoff_le_fullTradeoff pXY 0)
  rcases min_cases (entropy2 (jointFst pXY)) (log2 ((condMatrixXY pXY).rank : ℝ)) with
    ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin, posPart_def]
    exact max_le ((posPart_nonneg _).trans hpub) (fullTradeoff_zero_ge_entropy_sub pXY)
  · rwa [hmin]

end RankLowerBounds

end Papers.arxiv_2301_11754
