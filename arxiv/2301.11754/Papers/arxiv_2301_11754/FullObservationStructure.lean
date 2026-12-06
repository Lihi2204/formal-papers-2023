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

public import Papers.arxiv_2301_11754.TradeoffGeometry

/-!
# Optimal Full-Observation Mechanisms and Polytope Extreme Points

Structural characterization of optimal zero-leakage full-observation privacy mechanisms (`Lemma 1`,
and `Appendix A`), together with the extreme points and multilinear convex-combination
decomposition of the full-data perfect-privacy polytope (`Section III`, `Figure 2`) for
`arXiv:2301.11754v1`.

## Main declarations

- `Papers.arxiv_2301_11754.fullOptimal_atom_unique_y`: for an optimal zero-leakage full-data
  mechanism, each $(x, u)$ with $p_X(x) > 0$ and $p_U(u) > 0$ has a unique $y \in \mathcal{Y}$ with
  $p(x, y, u) > 0$, and $p_{XY \mid U}(x, y_0 \mid u) = p_X(x)$.
- `Papers.arxiv_2301_11754.fullOptimal_condEntropy2_eq_zero`: $H(Y \mid X, U^*) = 0$.
- `Papers.arxiv_2301_11754.fullOptimal_card_ge`: output alphabet lower bound
  $|\mathcal{U}^*| \ge |\{y \in \mathcal{Y} \mid p(x, y) > 0\}|$ for every $x \in \mathcal{X}$.
- `Papers.arxiv_2301_11754.fullVertexPMF`,
  `Papers.arxiv_2301_11754.isExtreme_fullVertexPMF`,
  `Papers.arxiv_2301_11754.fullPerfectPrivacyPolytope_convex_comb`,
  `Papers.arxiv_2301_11754.fullPerfectPrivacyPolytope_vertex_card_le`,
  `Papers.arxiv_2301_11754.fullTradeoff_zero_vertex_lp`: extreme points of the full-data
  perfect-privacy polytope, multilinear vertex decomposition, LP vertex count bound, and LP
  characterization of $G_0(X, Y)$.

## Source correspondence

- Section III (`Lemma 1`) and `Appendix A`:
  `fullOptimal_atom_unique_y`, `fullOptimal_condEntropy2_eq_zero`, `fullOptimal_card_ge`.
- Section III (extreme points and LP vertex decomposition, `Figure 2`):
  `fullVertexPMF`, `isExtreme_fullVertexPMF`, `fullPerfectPrivacyPolytope_convex_comb`,
  `fullPerfectPrivacyPolytope_vertex_card_le`, `fullTradeoff_zero_vertex_lp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2301_11754

/-- Second marginal of `fullJoint pXY W` equals `fullU pXY W`. -/
@[simp] lemma jointSnd_fullJoint {X Y U : Type*}
    (pXY : PMF (X × Y)) (W : X × Y → PMF U) :
    jointSnd (fullJoint pXY W) = fullU pXY W := by
  rw [jointSnd_def, fullU_def]

/-- Second marginal of `pXY.map Prod.swap` equals `jointFst pXY`. -/
@[simp] lemma jointSnd_map_swap {X Y : Type*} (pXY : PMF (X × Y)) :
    jointSnd (pXY.map Prod.swap) = jointFst pXY := by
  rw [jointSnd_def, jointFst_def, PMF.map_comp]
  rfl

/-- Construct a finite-alphabet `PMF` from nonnegative real weights summing to `1`. -/
@[nolint defsWithUnderscore]
def pmfOfReal {α : Type*} [Fintype α] (v : α → ℝ) (hv0 : ∀ a, 0 ≤ v a)
    (hv1 : ∑ a : α, v a = 1) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (v a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hv0 a, hv1, ENNReal.ofReal_one])

/-- Pointwise real mass of `pmfOfReal v hv0 hv1`. -/
@[simp, grind =] lemma pmfReal_pmfOfReal {α : Type*} [Fintype α] (v : α → ℝ) (hv0 : ∀ a, 0 ≤ v a)
    (hv1 : ∑ a : α, v a = 1) (a : α) :
    pmfReal (pmfOfReal v hv0 hv1) a = v a := by
  rw [pmfReal_def, pmfOfReal, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hv0 a)]

/-- Equivalence between `List.map` sum and `Fin l.length` indexed sum over `ℝ`. -/
lemma list_sum_map_eq_fin_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.sum_cons]
    have h : (∑ i : Fin (hd :: tl).length, f (hd :: tl)[i]) =
        ∑ i : Fin (tl.length + 1), f (hd :: tl)[i.1] := rfl
    rw [h, Fin.sum_univ_succ, ih]
    rfl

/-- Positivity of `fullU pXY W u` from positivity of a joint atom `fullJoint pXY W ((x, y), u)`. -/
lemma fullU_ne_zero_of_fullJoint_pos {X Y U : Type*}
    {pXY : PMF (X × Y)} {W : X × Y → PMF U} {x : X} {y : Y} {u : U}
    (hp : 0 < pmfReal (fullJoint pXY W) ((x, y), u)) :
    fullU pXY W u ≠ 0 := by
  classical
  intro hu0
  have hle : pmfReal (fullJoint pXY W) ((x, y), u) ≤ pmfReal (fullU pXY W) u := by
    rw [pmfReal_def, pmfReal_def]
    refine ENNReal.toReal_mono ((fullU pXY W).apply_ne_top u) ?_
    have hdef : fullU pXY W = (fullJoint pXY W).map Prod.snd := fullU_def pXY W
    rw [hdef, PMF.map_apply]
    exact (ite_eq_left rfl).symm.trans_le
      (le_tsum (fun a : (X × Y) × U ↦ if u = a.2 then (fullJoint pXY W) a else 0)
        ((x, y), u))
  rw [(pmfReal_eq_zero_iff _ _).2 hu0] at hle
  linarith

/-! ### Deterministic-Fiber Structure of Optimal Mechanisms (`Lemma 1`, `Appendix A`) -/

section Lemma1

variable {X Y U : Type*}

private def atomSplitWeight [DecidableEq X] [DecidableEq Y] [DecidableEq U]
    (W : X × Y → PMF U) (x₀ : X) (y₁ y₂ : Y) (u₀ : U) (α β : ℝ) :
    X × Y → U ⊕ Bool → ℝ
  | xy, Sum.inl u => if u = u₀ then 0 else pmfReal (W xy) u
  | xy, Sum.inr true =>
      if xy = (x₀, y₁) then pmfReal (W xy) u₀
      else if xy = (x₀, y₂) then 0 else α * pmfReal (W xy) u₀
  | xy, Sum.inr false =>
      if xy = (x₀, y₁) then 0
      else if xy = (x₀, y₂) then pmfReal (W xy) u₀ else β * pmfReal (W xy) u₀

private lemma atomSplitWeight_nonneg [DecidableEq X] [DecidableEq Y] [DecidableEq U]
    (W : X × Y → PMF U) (x₀ : X) (y₁ y₂ : Y) (u₀ : U) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (xy : X × Y) (z : U ⊕ Bool) : 0 ≤ atomSplitWeight W x₀ y₁ y₂ u₀ α β xy z := by
  rcases z with u | b
  · dsimp only [atomSplitWeight]
    split_ifs <;> simp [pmfReal_nonneg]
  · cases b <;> dsimp only [atomSplitWeight] <;> split_ifs <;>
      simp [pmfReal_nonneg, mul_nonneg, hα, hβ]

private lemma sum_atomSplitWeight [Fintype U] [DecidableEq X] [DecidableEq Y] [DecidableEq U]
    (W : X × Y → PMF U) (x₀ : X) (y₁ y₂ : Y) (hy₁₂ : y₁ ≠ y₂) (u₀ : U)
    {α β : ℝ} (hab : α + β = 1) (xy : X × Y) :
    ∑ z : U ⊕ Bool, atomSplitWeight W x₀ y₁ y₂ u₀ α β xy z = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  have hbool : atomSplitWeight W x₀ y₁ y₂ u₀ α β xy (Sum.inr true) +
      atomSplitWeight W x₀ y₁ y₂ u₀ α β xy (Sum.inr false) = pmfReal (W xy) u₀ := by
    dsimp only [atomSplitWeight]
    by_cases h1 : xy = (x₀, y₁)
    · have h2 : xy ≠ (x₀, y₂) := fun h ↦ hy₁₂ (Prod.mk.inj (h1.symm.trans h)).2
      rw [ite_eq_left h1, ite_eq_left h1, add_zero]
    · by_cases h2 : xy = (x₀, y₂)
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, zero_add]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
        calc α * pmfReal (W xy) u₀ + β * pmfReal (W xy) u₀
            = (α + β) * pmfReal (W xy) u₀ := by ring
          _ = pmfReal (W xy) u₀ := by rw [hab, one_mul]
  have hinl : (∑ u : U, atomSplitWeight W x₀ y₁ y₂ u₀ α β xy (Sum.inl u)) +
      pmfReal (W xy) u₀ = ∑ u : U, pmfReal (W xy) u := by
    dsimp only [atomSplitWeight]
    rw [← Finset.add_sum_erase Finset.univ (fun u ↦ pmfReal (W xy) u) (Finset.mem_univ u₀),
      ← Finset.add_sum_erase Finset.univ
        (fun u ↦ if u = u₀ then (0 : ℝ) else pmfReal (W xy) u) (Finset.mem_univ u₀),
      ite_eq_left rfl, zero_add, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun u hu ↦ ite_eq_right (Finset.mem_erase.1 hu).1
  rw [hbool, hinl, sum_pmfReal_eq_one]

private def atomSplitChannel [Fintype U] [DecidableEq X] [DecidableEq Y] [DecidableEq U]
    (W : X × Y → PMF U) (x₀ : X) (y₁ y₂ : Y) (hy₁₂ : y₁ ≠ y₂) (u₀ : U)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α + β = 1) :
    X × Y → PMF (U ⊕ Bool) :=
  fun xy ↦ pmfOfReal (atomSplitWeight W x₀ y₁ y₂ u₀ α β xy)
    (atomSplitWeight_nonneg W x₀ y₁ y₂ u₀ hα hβ xy)
    (sum_atomSplitWeight W x₀ y₁ y₂ hy₁₂ u₀ hab xy)

private lemma atomSplit_delta_sum_y [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (x₀ : X) (y₁ y₂ : Y) (hy₁₂ : y₁ ≠ y₂) (c : ℝ) (x : X) :
    (∑ y : Y, if (x, y) = (x₀, y₁) then c else if (x, y) = (x₀, y₂) then -c else 0) = 0 := by
  by_cases hx : x = x₀
  · rcases hx with rfl
    have hsum : (∑ y : Y, if (x, y) = (x, y₁) then c else
        if (x, y) = (x, y₂) then -c else 0) =
        (∑ y : Y, if y = y₁ then c else 0) + (∑ y : Y, if y = y₂ then -c else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy1 : y = y₁
      · rcases hy1 with rfl; simp [hy₁₂]
      · by_cases hy2 : y = y₂
        · rcases hy2 with rfl; simp [hy₁₂.symm]
        · simp [hy1, hy2]
    rw [hsum, Finset.sum_ite_eq' Finset.univ y₁ (fun _ ↦ c),
      Finset.sum_ite_eq' Finset.univ y₂ (fun _ ↦ -c)]
    simp
  · refine Finset.sum_eq_zero fun y _ ↦ ?_
    have h1 : (x, y) ≠ (x₀, y₁) := fun h ↦ hx (Prod.mk.inj h).1
    have h2 : (x, y) ≠ (x₀, y₂) := fun h ↦ hx (Prod.mk.inj h).1
    simp [h1, h2]

private lemma atomSplit_fullJoint_inr [DecidableEq X] [DecidableEq Y] [DecidableEq U]
    (pXY : PMF (X × Y)) (W : X × Y → PMF U) (W' : X × Y → PMF (U ⊕ Bool))
    (x₀ : X) (y₁ y₂ : Y) (hy₁₂ : y₁ ≠ y₂) (u₀ : U) (α β : ℝ)
    (hW'_real : ∀ xy z, pmfReal (W' xy) z = atomSplitWeight W x₀ y₁ y₂ u₀ α β xy z)
    (hα_def : α = pmfReal (fullJoint pXY W) ((x₀, y₁), u₀) /
      (pmfReal (fullJoint pXY W) ((x₀, y₁), u₀) +
        pmfReal (fullJoint pXY W) ((x₀, y₂), u₀)))
    (hβ_def : β = pmfReal (fullJoint pXY W) ((x₀, y₂), u₀) /
      (pmfReal (fullJoint pXY W) ((x₀, y₁), u₀) +
        pmfReal (fullJoint pXY W) ((x₀, y₂), u₀)))
    (hs_ne : pmfReal (fullJoint pXY W) ((x₀, y₁), u₀) +
      pmfReal (fullJoint pXY W) ((x₀, y₂), u₀) ≠ 0)
    (b : Bool) (xy : X × Y) :
    let q₁ := pmfReal (fullJoint pXY W) ((x₀, y₁), u₀)
    let q₂ := pmfReal (fullJoint pXY W) ((x₀, y₂), u₀)
    let d := (if b then (1 : ℝ) else -1) * (q₁ * q₂ / (q₁ + q₂))
    pmfReal (fullJoint pXY W') (xy, Sum.inr b) =
      (if b then α else β) * pmfReal (fullJoint pXY W) (xy, u₀) +
        (if xy = (x₀, y₁) then d else if xy = (x₀, y₂) then -d else 0) := by
  intro q₁ q₂ d
  rw [pmfReal_fullJoint, hW'_real, pmfReal_fullJoint]
  have hq₁ : pmfReal pXY (x₀, y₁) * pmfReal (W (x₀, y₁)) u₀ = q₁ :=
    (pmfReal_fullJoint pXY W x₀ y₁ u₀).symm
  have hq₂ : pmfReal pXY (x₀, y₂) * pmfReal (W (x₀, y₂)) u₀ = q₂ :=
    (pmfReal_fullJoint pXY W x₀ y₂ u₀).symm
  have hs : q₁ + q₂ ≠ 0 := hs_ne
  by_cases h1 : xy = (x₀, y₁)
  · have h2 : xy ≠ (x₀, y₂) := fun h ↦ hy₁₂ (Prod.mk.inj (h1.symm.trans h)).2
    cases b <;> simp only [atomSplitWeight, h1, ↓reduceIte, d, Bool.false_eq_true, one_mul, neg_mul]
    · rw [mul_zero, hq₁, hβ_def]
      change 0 = q₂ / (q₁ + q₂) * q₁ + -(q₁ * q₂ / (q₁ + q₂))
      field_simp [hs]; ring
    · rw [hq₁, hα_def]
      change q₁ = q₁ / (q₁ + q₂) * q₁ + q₁ * q₂ / (q₁ + q₂)
      field_simp [hs]
  · by_cases h2 : xy = (x₀, y₂)
    · have h21 : (x₀, y₂) ≠ (x₀, y₁) := fun h ↦ hy₁₂ (Prod.mk.inj h).2.symm
      cases b <;> simp only [atomSplitWeight, ↓reduceIte, h2, d, Bool.false_eq_true,
        one_mul, neg_mul]
      · rw [ite_eq_right h21, ite_eq_right h21, hq₂, hβ_def]
        change q₂ = q₂ / (q₁ + q₂) * q₂ + - -(q₁ * q₂ / (q₁ + q₂))
        field_simp [hs]; ring
      · rw [ite_eq_right h21, ite_eq_right h21, mul_zero, hq₂, hα_def]
        change 0 = q₁ / (q₁ + q₂) * q₂ + -(q₁ * q₂ / (q₁ + q₂))
        field_simp [hs]; ring
    · cases b <;> simp [atomSplitWeight, h1, h2, mul_left_comm]

private lemma exists_unique_y_of_fullOptimal [Fintype X] [Fintype Y] [Fintype U]
    {pXY : PMF (X × Y)} {W : X × Y → PMF U}
    (hX : mutualInfo2 (fullXU pXY W) = 0)
    (hY : mutualInfo2 (fullYU pXY W) = fullTradeoff pXY 0)
    {x₀ : X} (hx₀ : jointFst pXY x₀ ≠ 0) {u₀ : U} (hu₀ : fullU pXY W u₀ ≠ 0) :
    ∃! y : Y, 0 < pmfReal (fullJoint pXY W) ((x₀, y), u₀) := by
  classical
  have hX_ind : ∀ x u, pmfReal (fullXU pXY W) (x, u) =
      pmfReal (jointFst pXY) x * pmfReal (fullU pXY W) u := by
    rw [mutualInfo2_eq_zero_iff, jointFst_fullXU, jointSnd_fullXU] at hX
    exact hX
  have hx₀_pos : 0 < pmfReal (jointFst pXY) x₀ := (pmfReal_pos_iff _ _).2 hx₀
  have hu₀_pos : 0 < pmfReal (fullU pXY W) u₀ := (pmfReal_pos_iff _ _).2 hu₀
  have hex : ∃ y : Y, 0 < pmfReal (fullJoint pXY W) ((x₀, y), u₀) := by
    by_contra hno
    push Not at hno
    have h0 : pmfReal (fullXU pXY W) (x₀, u₀) = 0 := by
      rw [pmfReal_fullXU]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [← pmfReal_fullJoint]
      exact le_antisymm (hno y) (pmfReal_nonneg _ _)
    have hpos : 0 < pmfReal (fullXU pXY W) (x₀, u₀) := by
      rw [hX_ind x₀ u₀]
      exact mul_pos hx₀_pos hu₀_pos
    linarith
  obtain ⟨y₁, hy₁⟩ := hex
  refine ⟨y₁, hy₁, fun y₂ hy₂ ↦ ?_⟩
  by_contra hy₁₂
  set q₁ := pmfReal (fullJoint pXY W) ((x₀, y₂), u₀)
  set q₂ := pmfReal (fullJoint pXY W) ((x₀, y₁), u₀)
  set s := q₁ + q₂
  have hs_pos : 0 < s := add_pos hy₂ hy₁
  set α := q₁ / s
  set β := q₂ / s
  have hα_pos : 0 < α := div_pos hy₂ hs_pos
  have hβ_pos : 0 < β := div_pos hy₁ hs_pos
  have hab : α + β = 1 := by
    dsimp only [α, β, s]
    rw [← add_div, div_self hs_pos.ne']
  let W' := atomSplitChannel W x₀ y₂ y₁ hy₁₂ u₀ hα_pos.le hβ_pos.le hab
  have hW'_real : ∀ xy z, pmfReal (W' xy) z = atomSplitWeight W x₀ y₂ y₁ u₀ α β xy z :=
    fun xy z ↦ pmfReal_pmfOfReal _ _ _ z
  have hJ_inr : ∀ b : Bool, ∀ xy : X × Y,
      pmfReal (fullJoint pXY W') (xy, Sum.inr b) =
        (if b then α else β) * pmfReal (fullJoint pXY W) (xy, u₀) +
          (if xy = (x₀, y₂) then (if b then (1 : ℝ) else -1) * (q₁ * q₂ / s)
          else if xy = (x₀, y₁) then -((if b then (1 : ℝ) else -1) * (q₁ * q₂ / s))
          else 0) :=
    atomSplit_fullJoint_inr pXY W W' x₀ y₂ y₁ hy₁₂ u₀ α β hW'_real rfl rfl hs_pos.ne'
  have hXU_inr : ∀ b : Bool, ∀ x : X,
      pmfReal (fullXU pXY W') (x, Sum.inr b) =
        (if b then α else β) * pmfReal (fullXU pXY W) (x, u₀) := fun b x ↦ by
    rw [pmfReal_fullXU, pmfReal_fullXU]
    simp_rw [← pmfReal_fullJoint, hJ_inr b, Finset.sum_add_distrib, ← Finset.mul_sum,
      atomSplit_delta_sum_y x₀ y₂ y₁ hy₁₂ _ x, add_zero]
  have hU_inr : ∀ b : Bool,
      pmfReal (fullU pXY W') (Sum.inr b) =
        (if b then α else β) * pmfReal (fullU pXY W) u₀ := fun b ↦ by
    rw [← jointSnd_fullXU, ← jointSnd_fullXU, pmfReal_jointSnd, pmfReal_jointSnd]
    simp_rw [hXU_inr b, ← Finset.mul_sum]
  have hU_inl_ne : ∀ u ≠ u₀, pmfReal (fullU pXY W') (Sum.inl u) = pmfReal (fullU pXY W) u :=
    fun u hu ↦ by
      rw [pmfReal_fullU, pmfReal_fullU]
      exact Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun y' _ ↦ by
        simp [hW'_real, atomSplitWeight, hu]
  have hW'_ind : mutualInfo2 (fullXU pXY W') = 0 := by
    rw [mutualInfo2_eq_zero_iff, jointFst_fullXU, jointSnd_fullXU]
    intro x z
    rcases z with u | b
    · by_cases hu : u = u₀
      · rcases hu with rfl
        have h1 : pmfReal (fullXU pXY W') (x, Sum.inl u) = 0 := by
          rw [pmfReal_fullXU]
          exact Finset.sum_eq_zero fun y _ ↦ by simp [hW'_real, atomSplitWeight]
        have h2 : pmfReal (fullU pXY W') (Sum.inl u) = 0 := by
          rw [pmfReal_fullU]
          exact Finset.sum_eq_zero fun x' _ ↦ Finset.sum_eq_zero fun y' _ ↦ by
            simp [hW'_real, atomSplitWeight]
        rw [h1, h2, mul_zero]
      · have h1 : pmfReal (fullXU pXY W') (x, Sum.inl u) = pmfReal (fullXU pXY W) (x, u) := by
          rw [pmfReal_fullXU, pmfReal_fullXU]
          exact Finset.sum_congr rfl fun y _ ↦ by simp [hW'_real, atomSplitWeight, hu]
        rw [h1, hU_inl_ne u hu, hX_ind]
    · rw [hXU_inr b, hU_inr b, hX_ind]
      ring
  have hle_G : mutualInfo2 (fullYU pXY W') ≤ fullTradeoff pXY 0 := le_fullTradeoff hW'_ind.le
  have hU'_true_ne : fullU pXY W' (Sum.inr true) ≠ 0 := by
    rw [← pmfReal_pos_iff, hU_inr true, ite_eq_left rfl]
    exact mul_pos hα_pos hu₀_pos
  have hU'_false_ne : fullU pXY W' (Sum.inr false) ≠ 0 := by
    rw [← pmfReal_pos_iff, hU_inr false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact mul_pos hβ_pos hu₀_pos
  let qT := condPMF (fullYU pXY W') (Sum.inr true) (by simpa using hU'_true_ne)
  let qF := condPMF (fullYU pXY W') (Sum.inr false) (by simpa using hU'_false_ne)
  let q0 := condPMF (fullYU pXY W) u₀ (by simpa using hu₀)
  have hYU_inr : ∀ b : Bool, ∀ y : Y,
      pmfReal (fullYU pXY W') (y, Sum.inr b) =
        (if b then α else β) * pmfReal (fullYU pXY W) (y, u₀) +
          (if (x₀, y) = (x₀, y₂) then (if b then (1 : ℝ) else -1) * (q₁ * q₂ / s)
          else if (x₀, y) = (x₀, y₁) then -((if b then (1 : ℝ) else -1) * (q₁ * q₂ / s))
          else 0) := fun b y ↦ by
    rw [pmfReal_fullYU, pmfReal_fullYU]
    simp_rw [← pmfReal_fullJoint, hJ_inr b, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_eq_single x₀ (fun x _ hx ↦ by
      have h1 : (x, y) ≠ (x₀, y₂) := fun h ↦ hx (Prod.mk.inj h).1
      have h2 : (x, y) ≠ (x₀, y₁) := fun h ↦ hx (Prod.mk.inj h).1
      simp [h1, h2]) (fun h ↦ False.elim (h (Finset.mem_univ _)))
  let aNN : ℝ≥0 := ⟨α, hα_pos.le⟩
  let bNN : ℝ≥0 := ⟨β, hβ_pos.le⟩
  have habNN : aNN + bNN = 1 := Subtype.ext hab
  have hSnd' : jointSnd (fullYU pXY W') = fullU pXY W' := jointSnd_fullYU pXY W'
  have hSnd : jointSnd (fullYU pXY W) = fullU pXY W := jointSnd_fullYU pXY W
  have hmix_eq : qT.mix habNN qF = q0 := by
    refine pmf_ext_real fun y ↦ ?_
    rw [pmfReal_mix, pmfReal_condPMF, pmfReal_condPMF, pmfReal_condPMF, hSnd', hSnd,
      hU_inr true, hU_inr false, hYU_inr true, hYU_inr false]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
    set c := if (x₀, y) = (x₀, y₂) then q₁ * q₂ / s
      else if (x₀, y) = (x₀, y₁) then -(q₁ * q₂ / s) else 0
    have hc_neg : (if (x₀, y) = (x₀, y₂) then -(q₁ * q₂ / s)
        else if (x₀, y) = (x₀, y₁) then - -(q₁ * q₂ / s) else 0) = -c := by
      dsimp only [c]
      split_ifs <;> ring
    rw [hc_neg]
    change α * ((α * pmfReal (fullYU pXY W) (y, u₀) + c) / (α * pmfReal (fullU pXY W) u₀)) +
        β * ((β * pmfReal (fullYU pXY W) (y, u₀) + -c) / (β * pmfReal (fullU pXY W) u₀)) =
      pmfReal (fullYU pXY W) (y, u₀) / pmfReal (fullU pXY W) u₀
    have hα_ne : α ≠ 0 := hα_pos.ne'
    have hβ_ne : β ≠ 0 := hβ_pos.ne'
    rw [← mul_div_assoc, mul_div_mul_left _ _ hα_ne, ← mul_div_assoc,
      mul_div_mul_left _ _ hβ_ne, ← add_div]
    congr 1
    calc (α * pmfReal (fullYU pXY W) (y, u₀) + c) +
          (β * pmfReal (fullYU pXY W) (y, u₀) + -c)
        = (α + β) * pmfReal (fullYU pXY W) (y, u₀) := by ring
      _ = pmfReal (fullYU pXY W) (y, u₀) := by rw [hab, one_mul]
  have hne_TF : qT ≠ qF := by
    intro heq
    have hval := congrArg (fun p ↦ pmfReal p y₂) heq
    rw [pmfReal_condPMF, pmfReal_condPMF, hSnd', hU_inr true, hU_inr false,
      hYU_inr true, hYU_inr false] at hval
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] at hval
    have hdiff : (α * pmfReal (fullYU pXY W) (y₂, u₀) + q₁ * q₂ / s) /
        (α * pmfReal (fullU pXY W) u₀) -
      (β * pmfReal (fullYU pXY W) (y₂, u₀) + -(q₁ * q₂ / s)) /
        (β * pmfReal (fullU pXY W) u₀) = 0 := sub_eq_zero.mpr hval
    have hdiff2 : (α * pmfReal (fullYU pXY W) (y₂, u₀) + q₁ * q₂ / s) /
        (α * pmfReal (fullU pXY W) u₀) -
      (β * pmfReal (fullYU pXY W) (y₂, u₀) + -(q₁ * q₂ / s)) /
        (β * pmfReal (fullU pXY W) u₀) =
      s / pmfReal (fullU pXY W) u₀ := by
      have hα_ne : α ≠ 0 := hα_pos.ne'
      have hβ_ne : β ≠ 0 := hβ_pos.ne'
      have hu_ne : pmfReal (fullU pXY W) u₀ ≠ 0 := hu₀_pos.ne'
      have hs_ne : s ≠ 0 := hs_pos.ne'
      have hq₁_ne : q₁ ≠ 0 := hy₂.ne'
      have hq₂_ne : q₂ ≠ 0 := hy₁.ne'
      dsimp only [α, β]
      field_simp
      ring
    rw [hdiff2] at hdiff
    have hpos_div : 0 < s / pmfReal (fullU pXY W) u₀ := div_pos hs_pos hu₀_pos
    linarith
  have hent_lt : (aNN : ℝ) * entropy2 qT + (bNN : ℝ) * entropy2 qF < entropy2 q0 := by
    rw [← hmix_eq]
    exact entropy2_mix_lt_of_ne hα_pos hβ_pos habNN hne_TF
  have hterm_lt : pmfReal (fullU pXY W') (Sum.inr true) * entropy2 qT +
      pmfReal (fullU pXY W') (Sum.inr false) * entropy2 qF <
      pmfReal (fullU pXY W) u₀ * entropy2 q0 := by
    rw [hU_inr true, hU_inr false]
    simp only [↓reduceIte, Bool.false_eq_true]
    have hmul := mul_lt_mul_of_pos_left hent_lt hu₀_pos
    have h1 : pmfReal (fullU pXY W) u₀ * ((aNN : ℝ) * entropy2 qT + (bNN : ℝ) * entropy2 qF) =
        α * pmfReal (fullU pXY W) u₀ * entropy2 qT +
          β * pmfReal (fullU pXY W) u₀ * entropy2 qF := by
      change pmfReal (fullU pXY W) u₀ * (α * entropy2 qT + β * entropy2 qF) = _
      ring
    linarith
  have hcond_lt : condEntropy2 (fullYU pXY W') < condEntropy2 (fullYU pXY W) := by
    rw [condEntropy2_fullYU_eq, condEntropy2_fullYU_eq, Fintype.sum_sum_type, Fintype.sum_bool]
    have hU'_inl0 : fullU pXY W' (Sum.inl u₀) = 0 := by
      rw [← pmfReal_eq_zero_iff, pmfReal_fullU]
      exact Finset.sum_eq_zero fun x' _ ↦ Finset.sum_eq_zero fun y' _ ↦ by
        simp [hW'_real, atomSplitWeight]
    have hsplit_W' : (∑ u : U, if hu : fullU pXY W' (Sum.inl u) ≠ 0 then
        pmfReal (fullU pXY W') (Sum.inl u) *
          entropy2 (condPMF (fullYU pXY W') (Sum.inl u) (by simpa using hu)) else 0) =
        ∑ u ∈ Finset.univ.erase u₀, if hu : fullU pXY W u ≠ 0 then
          pmfReal (fullU pXY W) u *
            entropy2 (condPMF (fullYU pXY W) u (by simpa using hu)) else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀),
        dite_eq_right (not_not.mpr hU'_inl0), zero_add]
      refine Finset.sum_congr rfl fun u hu_mem ↦ ?_
      have hu_ne : u ≠ u₀ := (Finset.mem_erase.1 hu_mem).1
      by_cases hu : fullU pXY W u = 0
      · have hu' : fullU pXY W' (Sum.inl u) = 0 := by
          rw [← pmfReal_eq_zero_iff, hU_inl_ne u hu_ne, pmfReal_eq_zero_iff]
          exact hu
        simp [hu, hu']
      · have hu' : fullU pXY W' (Sum.inl u) ≠ 0 := by
          rw [← pmfReal_pos_iff, hU_inl_ne u hu_ne, pmfReal_pos_iff]
          exact hu
        rw [dite_eq_left hu', dite_eq_left hu, hU_inl_ne u hu_ne]
        congr 2
        refine pmf_ext_real fun y ↦ ?_
        rw [pmfReal_condPMF, pmfReal_condPMF, jointSnd_fullYU, jointSnd_fullYU, hU_inl_ne u hu_ne]
        congr 1
        rw [pmfReal_fullYU, pmfReal_fullYU]
        exact Finset.sum_congr rfl fun x' _ ↦ by simp [hW'_real, atomSplitWeight, hu_ne]
    have hsplit_W : (∑ u : U, if hu : fullU pXY W u ≠ 0 then
        pmfReal (fullU pXY W) u *
          entropy2 (condPMF (fullYU pXY W) u (by simpa using hu)) else 0) =
        pmfReal (fullU pXY W) u₀ * entropy2 q0 +
          ∑ u ∈ Finset.univ.erase u₀, if hu : fullU pXY W u ≠ 0 then
            pmfReal (fullU pXY W) u *
              entropy2 (condPMF (fullYU pXY W) u (by simpa using hu)) else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀), dite_eq_left hu₀]
    rw [hsplit_W', hsplit_W, dite_eq_left hU'_true_ne, dite_eq_left hU'_false_ne]
    change _ + (pmfReal (fullU pXY W') (Sum.inr true) * entropy2 qT +
      pmfReal (fullU pXY W') (Sum.inr false) * entropy2 qF) < _
    linarith
  have hYU_lt : mutualInfo2 (fullYU pXY W) < mutualInfo2 (fullYU pXY W') := by
    rw [mutualInfo2_eq_entropy_sub_condEntropy, mutualInfo2_eq_entropy_sub_condEntropy,
      jointFst_fullYU, jointFst_fullYU]
    linarith
  linarith

/-- Uniqueness of the active output fiber $y \in \mathcal{Y}$ for each $(x, u)$ with $p_X(x) > 0$
and $p_U(u) > 0$ under an optimal zero-leakage full-observation mechanism, together with the
conditional mass identity $p_{XY \mid U}(x, y_0 \mid u) = p_X(x)$. -/
theorem fullOptimal_atom_unique_y [Fintype X] [Fintype Y] [Fintype U]
    {pXY : PMF (X × Y)} {W : X × Y → PMF U}
    (hX : mutualInfo2 (fullXU pXY W) = 0)
    (hY : mutualInfo2 (fullYU pXY W) = fullTradeoff pXY 0)
    {x : X} (hx : jointFst pXY x ≠ 0) {u : U} (hu : fullU pXY W u ≠ 0) :
    (∃! y : Y, 0 < pmfReal (fullJoint pXY W) ((x, y), u)) ∧
      (Finset.univ.filter fun y : Y ↦ 0 < pmfReal (fullJoint pXY W) ((x, y), u)).card = 1 ∧
      ∀ y₀ : Y, 0 < pmfReal (fullJoint pXY W) ((x, y₀), u) →
        pmfReal (condPMF (fullJoint pXY W) u (by simpa [jointSnd_fullJoint] using hu))
          (x, y₀) = pmfReal (jointFst pXY) x ∧
        ∀ y ≠ y₀,
          pmfReal (condPMF (fullJoint pXY W) u (by simpa [jointSnd_fullJoint] using hu))
            (x, y) = 0 := by
  classical
  have huniq := exists_unique_y_of_fullOptimal hX hY hx hu
  refine ⟨huniq, ?_, ?_⟩
  · obtain ⟨y₀, hy₀, hy_uniq⟩ := huniq
    have hfilt : (Finset.univ.filter fun y : Y ↦ 0 < pmfReal (fullJoint pXY W) ((x, y), u)) =
        {y₀} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hy ↦ hy_uniq y hy, fun hy ↦ hy ▸ hy₀⟩
    rw [hfilt, Finset.card_singleton]
  · intro y₀ hy₀
    have hu_snd : jointSnd (fullJoint pXY W) u ≠ 0 := by simpa [jointSnd_fullJoint] using hu
    have hzero : ∀ y ≠ y₀, pmfReal (condPMF (fullJoint pXY W) u hu_snd) (x, y) = 0 := by
      intro y hy
      have hnot : ¬(0 < pmfReal (fullJoint pXY W) ((x, y), u)) :=
        fun hpos ↦ hy (huniq.unique hpos hy₀)
      have hj0 : pmfReal (fullJoint pXY W) ((x, y), u) = 0 :=
        le_antisymm (not_lt.mp hnot) (pmfReal_nonneg _ _)
      rw [pmfReal_condPMF, hj0, zero_div]
    refine ⟨?_, hzero⟩
    have hsum : pmfReal (condPMF (fullJoint pXY W) u hu_snd) (x, y₀) =
        ∑ y : Y, pmfReal (condPMF (fullJoint pXY W) u hu_snd) (x, y) :=
      (Finset.sum_eq_single y₀ (fun y _ hy ↦ hzero y hy)
        (fun h ↦ False.elim (h (Finset.mem_univ y₀)))).symm
    rw [hsum]
    simp_rw [pmfReal_condPMF, jointSnd_fullJoint, ← Finset.sum_div, pmfReal_fullJoint,
      ← pmfReal_fullXU]
    have hX_ind : pmfReal (fullXU pXY W) (x, u) =
        pmfReal (jointFst pXY) x * pmfReal (fullU pXY W) u := by
      rw [mutualInfo2_eq_zero_iff, jointFst_fullXU, jointSnd_fullXU] at hX
      exact hX x u
    rw [hX_ind, mul_div_cancel_right₀ _ ((pmfReal_pos_iff _ _).2 hu).ne']

/-- Vanishing conditional entropy $H(Y \mid X, U^*) = 0$ for any optimal zero-leakage
full-observation mechanism. -/
theorem fullOptimal_condEntropy2_eq_zero [Fintype X] [Fintype Y] [Fintype U]
    {pXY : PMF (X × Y)} {W : X × Y → PMF U}
    (hX : mutualInfo2 (fullXU pXY W) = 0)
    (hY : mutualInfo2 (fullYU pXY W) = fullTradeoff pXY 0) :
    condEntropy2 ((fullJoint pXY W).map fun t ↦ (t.1.2, (t.1.1, t.2))) = 0 := by
  let e : (X × Y) × U ≃ Y × (X × U) :=
    { toFun := fun t ↦ (t.1.2, (t.1.1, t.2))
      invFun := fun t ↦ ((t.2.1, t.1), t.2.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have hmap : ((fullJoint pXY W).map fun t ↦ (t.1.2, (t.1.1, t.2))) = (fullJoint pXY W).map e :=
    rfl
  have hsnd : jointSnd ((fullJoint pXY W).map e) = fullXU pXY W := by
    refine pmf_ext_real fun ⟨x, u⟩ ↦ ?_
    rw [pmfReal_jointSnd, pmfReal_fullXU]
    simp_rw [pmfReal_map_equiv, e, Equiv.coe_fn_symm_mk, pmfReal_fullJoint]
  rw [hmap, condEntropy2_eq_zero_iff]
  rintro ⟨x, u⟩ hxu
  rw [hsnd] at hxu
  have hX_ind : pmfReal (fullXU pXY W) (x, u) =
      pmfReal (jointFst pXY) x * pmfReal (fullU pXY W) u := by
    rw [mutualInfo2_eq_zero_iff, jointFst_fullXU, jointSnd_fullXU] at hX
    exact hX x u
  have hpos : 0 < pmfReal (fullXU pXY W) (x, u) := (pmfReal_pos_iff _ _).2 hxu
  have hx : jointFst pXY x ≠ 0 := by
    rw [← pmfReal_pos_iff]
    by_contra hx0
    have hxr : pmfReal (jointFst pXY) x = 0 := le_antisymm (not_lt.mp hx0) (pmfReal_nonneg _ _)
    rw [hxr, zero_mul] at hX_ind
    linarith
  have hu : fullU pXY W u ≠ 0 := by
    rw [← pmfReal_pos_iff]
    by_contra hu0
    have hur : pmfReal (fullU pXY W) u = 0 := le_antisymm (not_lt.mp hu0) (pmfReal_nonneg _ _)
    rw [hur, mul_zero] at hX_ind
    linarith
  obtain ⟨⟨y₀, hy₀, _⟩, _, hcond⟩ := fullOptimal_atom_unique_y hX hY hx hu
  have hy₀_eq := (hcond y₀ hy₀).1
  rw [pmfReal_condPMF, jointSnd_fullJoint] at hy₀_eq
  have hur : pmfReal (fullU pXY W) u ≠ 0 := ((pmfReal_pos_iff _ _).2 hu).ne'
  have hj_eq : pmfReal (fullJoint pXY W) ((x, y₀), u) = pmfReal (fullXU pXY W) (x, u) := by
    rw [hX_ind, ← hy₀_eq, div_mul_cancel₀ _ hur]
  refine ⟨y₀, ?_⟩
  rw [hsnd]
  refine (ENNReal.toReal_eq_toReal_iff' ((fullJoint pXY W).map e |>.apply_ne_top _)
    ((fullXU pXY W).apply_ne_top _)).1 ?_
  rw [← pmfReal_def, ← pmfReal_def, pmfReal_map_equiv]
  exact hj_eq

/-- Output alphabet cardinality lower bound $|\mathcal{U}^*| \ge |\{y \in \mathcal{Y} \mid
p(x, y) > 0\}|$ for every $x \in \mathcal{X}$ under an optimal zero-leakage full-observation
mechanism. -/
theorem fullOptimal_card_ge [Fintype X] [Fintype Y] [Fintype U]
    {pXY : PMF (X × Y)} {W : X × Y → PMF U}
    (hX : mutualInfo2 (fullXU pXY W) = 0)
    (hY : mutualInfo2 (fullYU pXY W) = fullTradeoff pXY 0)
    (x : X) :
    (Finset.univ.filter fun y : Y ↦ 0 < pmfReal pXY (x, y)).card ≤ Fintype.card U := by
  classical
  by_cases hx : jointFst pXY x = 0
  · have hempty : (Finset.univ.filter fun y : Y ↦ 0 < pmfReal pXY (x, y)) = ∅ := by
      ext y
      simp [pmfReal_eq_zero_of_jointFst_eq_zero pXY hx y]
    simp [hempty]
  · set S := Finset.univ.filter fun y : Y ↦ 0 < pmfReal pXY (x, y)
    have hex_u : ∀ y ∈ S, ∃ u : U, 0 < pmfReal (W (x, y)) u := by
      intro y _
      by_contra hno
      push Not at hno
      have hsum : ∑ u : U, pmfReal (W (x, y)) u = 0 :=
        Finset.sum_eq_zero fun u _ ↦ le_antisymm (hno u) (pmfReal_nonneg _ _)
      linarith [sum_pmfReal_eq_one (W (x, y))]
    let φ : S → U := fun ⟨y, hy⟩ ↦ (hex_u y hy).choose
    have hinj : Function.Injective φ := by
      rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
      let u := φ ⟨y₁, hy₁⟩
      have hu₁ : 0 < pmfReal (W (x, y₁)) u := (hex_u y₁ hy₁).choose_spec
      have hu₂ : 0 < pmfReal (W (x, y₂)) u := by
        change 0 < pmfReal (W (x, y₂)) (φ ⟨y₁, hy₁⟩)
        rw [heq]
        exact (hex_u y₂ hy₂).choose_spec
      have hp₁ : 0 < pmfReal pXY (x, y₁) := (Finset.mem_filter.1 hy₁).2
      have hp₂ : 0 < pmfReal pXY (x, y₂) := (Finset.mem_filter.1 hy₂).2
      have hj₁ : 0 < pmfReal (fullJoint pXY W) ((x, y₁), u) := by
        rw [pmfReal_fullJoint]
        exact mul_pos hp₁ hu₁
      have hj₂ : 0 < pmfReal (fullJoint pXY W) ((x, y₂), u) := by
        rw [pmfReal_fullJoint]
        exact mul_pos hp₂ hu₂
      have hu_ne : fullU pXY W u ≠ 0 := fullU_ne_zero_of_fullJoint_pos hj₁
      exact Subtype.ext ((fullOptimal_atom_unique_y hX hY hx hu_ne).1.unique hj₁ hj₂)
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective φ hinj

end Lemma1

/-! ### Extreme Points and Multilinear Vertex Decomposition (`Section III`, `Figure 2`) -/

section PolytopeVertices

variable {X Y : Type*}

/-- Extreme-point joint PMF on `X × Y` assigning $p_X(x)$ to $(x, f(x))$ and $0$ elsewhere. -/
@[expose, nolint defsWithUnderscore]
def fullVertexPMF (pXY : PMF (X × Y)) (f : X → Y) : PMF (X × Y) :=
  (jointFst pXY).map fun x ↦ (x, f x)

/-- Definitional unfolding of `fullVertexPMF`. -/
lemma fullVertexPMF_def (pXY : PMF (X × Y)) (f : X → Y) :
    fullVertexPMF pXY f = (jointFst pXY).map fun x ↦ (x, f x) := rfl

/-- Pointwise mass of `fullVertexPMF pXY f` along the graph $(x, f(x))$. -/
@[simp, grind =] lemma pmfReal_fullVertexPMF_self (pXY : PMF (X × Y)) (f : X → Y) (x : X) :
    pmfReal (fullVertexPMF pXY f) (x, f x) = pmfReal (jointFst pXY) x := by
  rw [fullVertexPMF_def, pmfReal_def, PMF.map_apply,
    tsum_eq_single x (fun x' hx' ↦ ite_eq_right fun h ↦ hx' (Prod.mk.inj h).1.symm),
    ite_eq_left rfl, pmfReal_def]

/-- Vanishing of `fullVertexPMF pXY f` off the graph $(x, f(x))$. -/
lemma pmfReal_fullVertexPMF_ne (pXY : PMF (X × Y)) (f : X → Y)
    {x : X} {y : Y} (hy : y ≠ f x) :
    pmfReal (fullVertexPMF pXY f) (x, y) = 0 := by
  rw [fullVertexPMF_def, pmfReal_def, PMF.map_apply,
    tsum_eq_sum (s := (∅ : Finset X)) (fun x' _ ↦ ite_eq_right fun h ↦ by
      have hx' : x' = x := (Prod.mk.inj h).1.symm
      subst hx'
      exact hy (Prod.mk.inj h).2),
    Finset.sum_empty, ENNReal.toReal_zero]

/-- First marginal of `fullVertexPMF pXY f` equals $p_X$. -/
@[simp] lemma jointFst_fullVertexPMF (pXY : PMF (X × Y)) (f : X → Y) :
    jointFst (fullVertexPMF pXY f) = jointFst pXY := by
  rw [fullVertexPMF_def, jointFst_def, PMF.map_comp]
  exact PMF.map_id _

/-- Every vertex `fullVertexPMF pXY f` belongs to `fullPerfectPrivacyPolytope pXY`. -/
@[simp] theorem fullVertexPMF_mem_polytope (pXY : PMF (X × Y)) (f : X → Y) :
    fullVertexPMF pXY f ∈ fullPerfectPrivacyPolytope pXY :=
  jointFst_fullVertexPMF pXY f

private lemma eq_fullVertexPMF_of_mix_le [Finite Y] (pXY : PMF (X × Y)) (f : X → Y)
    {q₁ q₂ : PMF (X × Y)} (hq₁ : q₁ ∈ fullPerfectPrivacyPolytope pXY)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hmix : ∀ x y, a * pmfReal q₁ (x, y) + b * pmfReal q₂ (x, y) =
      pmfReal (fullVertexPMF pXY f) (x, y)) :
    q₁ = fullVertexPMF pXY f := by
  have := Fintype.ofFinite Y
  refine pmf_ext_real fun ⟨x, y⟩ ↦ ?_
  have hne : ∀ y' ≠ f x, pmfReal q₁ (x, y') = 0 := fun y' hy' ↦ by
    have hm := hmix x y'
    rw [pmfReal_fullVertexPMF_ne pXY f hy'] at hm
    have h1_nn : 0 ≤ a * pmfReal q₁ (x, y') := mul_nonneg ha.le (pmfReal_nonneg _ _)
    have h2_nn : 0 ≤ b * pmfReal q₂ (x, y') := mul_nonneg hb.le (pmfReal_nonneg _ _)
    have ha0 : a * pmfReal q₁ (x, y') = 0 := by linarith
    exact (mul_eq_zero.mp ha0).resolve_left ha.ne'
  by_cases hy : y = f x
  · subst hy
    rw [pmfReal_fullVertexPMF_self]
    have hsum : pmfReal q₁ (x, f x) = ∑ y' : Y, pmfReal q₁ (x, y') :=
      (Finset.sum_eq_single (f x) (fun y' _ hy' ↦ hne y' hy')
        (fun h ↦ False.elim (h (Finset.mem_univ _)))).symm
    rw [hsum, ← pmfReal_jointFst, show jointFst q₁ = jointFst pXY from hq₁]
  · rw [pmfReal_fullVertexPMF_ne pXY f hy, hne y hy]

/-- Extreme-point property of `fullVertexPMF pXY f` inside `fullPerfectPrivacyPolytope pXY`. -/
theorem isExtreme_fullVertexPMF [Finite Y] (pXY : PMF (X × Y)) (f : X → Y)
    {q₁ q₂ : PMF (X × Y)} (hq₁ : q₁ ∈ fullPerfectPrivacyPolytope pXY)
    (hq₂ : q₂ ∈ fullPerfectPrivacyPolytope pXY) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hmix : ∀ x y, a * pmfReal q₁ (x, y) + b * pmfReal q₂ (x, y) =
      pmfReal (fullVertexPMF pXY f) (x, y)) :
    q₁ = fullVertexPMF pXY f ∧ q₂ = fullVertexPMF pXY f :=
  ⟨eq_fullVertexPMF_of_mix_le pXY f hq₁ ha hb hmix,
   eq_fullVertexPMF_of_mix_le pXY f hq₂ hb ha fun x y ↦ (add_comm _ _).trans (hmix x y)⟩

private lemma sum_pi_prod {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (c : X → Y → ℝ) :
    (∑ f : X → Y, ∏ x : X, c x (f x)) = ∏ x : X, ∑ y : Y, c x y :=
  (Fintype.prod_sum fun x y ↦ c x y).symm

/-- Explicit multilinear convex-combination decomposition of any element of
`fullPerfectPrivacyPolytope pXY` over deterministic-fiber vertices supported on `q`. -/
theorem fullPerfectPrivacyPolytope_convex_comb [Fintype X] [Fintype Y] [DecidableEq X]
    (pXY : PMF (X × Y)) {q : PMF (X × Y)} (hq : q ∈ fullPerfectPrivacyPolytope pXY) :
    ∃ w : (X → Y) → ℝ,
      (∀ f, 0 ≤ w f) ∧
      (∑ f ∈ Finset.univ.filter fun f : X → Y ↦
        ∀ x, jointFst pXY x ≠ 0 → q (x, f x) ≠ 0, w f) = 1 ∧
      ∀ x y, (∑ f ∈ Finset.univ.filter fun f : X → Y ↦
        ∀ x, jointFst pXY x ≠ 0 → q (x, f x) ≠ 0,
        w f * pmfReal (fullVertexPMF pXY f) (x, y)) = pmfReal q (x, y) := by
  classical
  obtain ⟨⟨_, y₀⟩, _⟩ := pXY.support_nonempty
  let c : X → Y → ℝ := fun x y ↦
    if jointFst pXY x ≠ 0 then pmfReal q (x, y) / pmfReal (jointFst pXY) x
    else if y = y₀ then 1 else 0
  have hc_nn : ∀ x y, 0 ≤ c x y := fun x y ↦ by
    dsimp only [c]
    split_ifs
    · exact div_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _)
    · exact zero_le_one
    · exact le_rfl
  have hc_sum : ∀ x : X, ∑ y : Y, c x y = 1 := fun x ↦ by
    dsimp only [c]
    by_cases hx : jointFst pXY x = 0
    · simp [hx]
    · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte, ← Finset.sum_div, ← pmfReal_jointFst,
        show jointFst q = jointFst pXY from hq]
      exact div_self ((pmfReal_pos_iff _ _).2 hx).ne'
  have hc_mul : ∀ x y, pmfReal (jointFst pXY) x * c x y = pmfReal q (x, y) := fun x y ↦ by
    dsimp only [c]
    by_cases hx : jointFst pXY x = 0
    · have hq0 : jointFst q x = 0 := by rwa [show jointFst q = jointFst pXY from hq]
      simp [hx, (pmfReal_eq_zero_iff _ _).2 hx, pmfReal_eq_zero_of_jointFst_eq_zero q hq0 y]
    · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte]
      exact mul_div_cancel₀ _ ((pmfReal_pos_iff _ _).2 hx).ne'
  let w : (X → Y) → ℝ := fun f ↦ ∏ x : X, c x (f x)
  let S : Finset (X → Y) :=
    Finset.univ.filter fun f : X → Y ↦ ∀ x, jointFst pXY x ≠ 0 → q (x, f x) ≠ 0
  have hw_nn : ∀ f, 0 ≤ w f := fun f ↦ Finset.prod_nonneg fun x _ ↦ hc_nn x (f x)
  have hw_zero_not_mem : ∀ f ∉ S, w f = 0 := by
    intro f hf
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hf
    obtain ⟨x, hx, hq0⟩ := hf
    have hcx0 : c x (f x) = 0 := by
      simp [c, hx, (pmfReal_eq_zero_iff _ _).2 hq0]
    exact Finset.prod_eq_zero (Finset.mem_univ x) hcx0
  have hw_sum : ∑ f ∈ S, w f = 1 := by
    have hsub : S ⊆ Finset.univ := Finset.filter_subset _ _
    rw [Finset.sum_subset hsub (fun f _ hf ↦ hw_zero_not_mem f hf)]
    dsimp only [w]
    rw [sum_pi_prod]
    exact Finset.prod_eq_one fun x _ ↦ hc_sum x
  refine ⟨w, hw_nn, hw_sum, fun x y ↦ ?_⟩
  have hsub : S ⊆ Finset.univ := Finset.filter_subset _ _
  rw [Finset.sum_subset hsub (fun f _ hf ↦ by simp [hw_zero_not_mem f hf])]
  have hterm : ∀ f : X → Y, w f * pmfReal (fullVertexPMF pXY f) (x, y) =
      pmfReal (jointFst pXY) x *
        ∏ x' : X, (if x' = x then (if y = f x then c x y else 0) else c x' (f x')) := fun f ↦ by
    by_cases hy : y = f x
    · subst hy
      rw [pmfReal_fullVertexPMF_self, mul_comm (w f)]
      congr 1
      dsimp only [w]
      refine Finset.prod_congr rfl fun x' _ ↦ ?_
      by_cases hx' : x' = x
      · subst hx'; simp
      · simp [hx']
    · rw [pmfReal_fullVertexPMF_ne pXY f hy, mul_zero]
      symm
      rw [mul_eq_zero]
      right
      exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hy])
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum_pi : (∑ f : X → Y, ∏ x' : X,
      if x' = x then (if y = f x then c x y else 0) else c x' (f x')) =
      ∏ x' : X, ∑ y' : Y, if x' = x then (if y = y' then c x y else 0) else c x' y' := by
    have heq : (fun f : X → Y ↦ ∏ x' : X,
        if x' = x then (if y = f x then c x y else 0) else c x' (f x')) =
        fun f : X → Y ↦ ∏ x' : X,
          if x' = x then (if y = f x' then c x y else 0) else c x' (f x') :=
      funext fun f ↦ Finset.prod_congr rfl fun x' _ ↦ by by_cases hx' : x' = x <;> simp [hx']
    rw [heq, sum_pi_prod (fun x' y' ↦ if x' = x then (if y = y' then c x y else 0) else c x' y')]
  rw [hsum_pi]
  have hprod : (∏ x' : X, ∑ y' : Y,
      if x' = x then (if y = y' then c x y else 0) else c x' y') = c x y := by
    rw [Finset.prod_eq_single x (fun x' _ hx' ↦ by simp [hx', hc_sum x'])
      (fun h ↦ False.elim (h (Finset.mem_univ x)))]
    simp
  rw [hprod, hc_mul]

/-- Cardinality bound on the active extreme points of `fullPerfectPrivacyPolytope pXY`:
$|\{f : \mathcal{X} \to \mathcal{Y} \mid \forall x,\; p_{XY}(x, f(x)) > 0\}| \le
\prod_{x \in \mathcal{X}} |\{y \in \mathcal{Y} \mid p_{XY}(x, y) > 0\}| \le
|\mathcal{Y}|^{|\mathcal{X}|}$. -/
theorem fullPerfectPrivacyPolytope_vertex_card_le [Fintype X] [Fintype Y] [DecidableEq X]
    (pXY : PMF (X × Y)) (hx : ∀ x : X, jointFst pXY x ≠ 0) :
    (Finset.univ.filter fun f : X → Y ↦
      ∀ x, jointFst pXY x ≠ 0 → pXY (x, f x) ≠ 0).card ≤
      ∏ x : X, (Finset.univ.filter fun y : Y ↦ 0 < pmfReal pXY (x, y)).card ∧
    (∏ x : X, (Finset.univ.filter fun y : Y ↦ 0 < pmfReal pXY (x, y)).card) ≤
      Fintype.card Y ^ Fintype.card X := by
  classical
  let S : Finset (X → Y) :=
    Finset.univ.filter fun f : X → Y ↦ ∀ x, jointFst pXY x ≠ 0 → pXY (x, f x) ≠ 0
  let T : X → Finset Y := fun x ↦ Finset.univ.filter fun y : Y ↦ 0 < pmfReal pXY (x, y)
  have h1 : S.card ≤ ∏ x : X, (T x).card := by
    rw [← Finset.card_pi]
    refine Finset.card_le_card_of_injOn
      (fun f : X → Y ↦ fun x (_ : x ∈ (Finset.univ : Finset X)) ↦ f x)
      (fun f hf ↦ Finset.mem_pi.2 fun x _ ↦ Finset.mem_filter.2
        ⟨Finset.mem_univ _, (pmfReal_pos_iff _ _).2 ((Finset.mem_filter.1 hf).2 x (hx x))⟩)
      (fun f₁ _ f₂ _ h ↦ funext fun x ↦ congrFun (congrFun h x) (Finset.mem_univ x))
  have h2 : (∏ x : X, (T x).card) ≤ Fintype.card Y ^ Fintype.card X := by
    calc (∏ x : X, (T x).card)
        ≤ ∏ _x : X, Fintype.card Y :=
          Finset.prod_le_prod fun x _ ↦ Finset.card_le_univ _
      _ = Fintype.card Y ^ Fintype.card X := by simp
  exact ⟨h1, h2⟩

/-- Linear-program characterization of $G_0(X, Y)$ over the extreme points `fullVertexPMF pXY f`
supported on `pXY`. -/
theorem fullTradeoff_zero_vertex_lp [Fintype X] [Fintype Y] [DecidableEq X]
    (pXY : PMF (X × Y)) (hx : ∀ x : X, jointFst pXY x ≠ 0) :
    let S : Finset (X → Y) :=
      Finset.univ.filter fun f : X → Y ↦ ∀ x, jointFst pXY x ≠ 0 → pXY (x, f x) ≠ 0
    ∃ w : (X → Y) → ℝ,
      (∀ f, 0 ≤ w f) ∧
      (∑ f ∈ S, w f = 1) ∧
      (∀ x y, ∑ f ∈ S, w f * pmfReal (fullVertexPMF pXY f) (x, y) = pmfReal pXY (x, y)) ∧
      fullTradeoff pXY 0 = entropy2 (jointSnd pXY) -
        ∑ f ∈ S, w f * entropy2 (jointSnd (fullVertexPMF pXY f)) ∧
      (∀ w' : (X → Y) → ℝ, (∀ f ∈ S, 0 ≤ w' f) → (∑ f ∈ S, w' f = 1) →
        (∀ x y, ∑ f ∈ S, w' f * pmfReal (fullVertexPMF pXY f) (x, y) = pmfReal pXY (x, y)) →
        ∑ f ∈ S, w f * entropy2 (jointSnd (fullVertexPMF pXY f)) ≤
          ∑ f ∈ S, w' f * entropy2 (jointSnd (fullVertexPMF pXY f))) := by
  classical
  intro S
  obtain ⟨W, hWX_le, hWY⟩ := exists_fullTradeoff_maximizer pXY le_rfl
  have hWX : mutualInfo2 (fullXU pXY W) = 0 := le_antisymm hWX_le (mutualInfo2_nonneg _)
  let U := Fin (Fintype.card (X × Y) + 3)
  obtain ⟨⟨_, y₀⟩, _⟩ := pXY.support_nonempty
  let fOf : U → X → Y := fun u x ↦
    if hu : fullU pXY W u ≠ 0 then
      (fullOptimal_atom_unique_y hWX hWY (hx x) hu).1.exists.choose
    else y₀
  have hfOf_mem : ∀ u (hu : fullU pXY W u ≠ 0), fOf u ∈ S := fun u hu ↦ by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun x _ ↦ ?_⟩
    have hspec : 0 < pmfReal (fullJoint pXY W) ((x, fOf u x), u) := by
      simp only [fOf, dite_eq_left hu]
      exact (fullOptimal_atom_unique_y hWX hWY (hx x) hu).1.exists.choose_spec
    rw [pmfReal_fullJoint] at hspec
    rw [← pmfReal_pos_iff]
    by_contra hp0
    have hpr : pmfReal pXY (x, fOf u x) = 0 := le_antisymm (not_lt.mp hp0) (pmfReal_nonneg _ _)
    rw [hpr, zero_mul] at hspec
    linarith
  have hcond_eq : ∀ u (hu : fullU pXY W u ≠ 0),
      condPMF (fullJoint pXY W) u (by simpa [jointSnd_fullJoint] using hu) =
        fullVertexPMF pXY (fOf u) := fun u hu ↦ by
    refine pmf_ext_real fun ⟨x, y⟩ ↦ ?_
    have hspec : 0 < pmfReal (fullJoint pXY W) ((x, fOf u x), u) := by
      simp only [fOf, dite_eq_left hu]
      exact (fullOptimal_atom_unique_y hWX hWY (hx x) hu).1.exists.choose_spec
    have huniq := (fullOptimal_atom_unique_y hWX hWY (hx x) hu).2.2 (fOf u x) hspec
    by_cases hy : y = fOf u x
    · subst hy
      rw [pmfReal_fullVertexPMF_self]
      exact huniq.1
    · rw [pmfReal_fullVertexPMF_ne pXY (fOf u) hy]
      exact huniq.2 y hy
  let w : (X → Y) → ℝ := fun f ↦
    ∑ u : U, if fullU pXY W u ≠ 0 ∧ fOf u = f then pmfReal (fullU pXY W) u else 0
  have hw_nn : ∀ f, 0 ≤ w f := fun f ↦
    Finset.sum_nonneg fun u _ ↦ by
      split_ifs
      · exact pmfReal_nonneg _ _
      · exact le_rfl
  have hw_sum : ∑ f ∈ S, w f = 1 := by
    dsimp only [w]
    rw [Finset.sum_comm]
    trans (∑ u : U, pmfReal (fullU pXY W) u)
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : fullU pXY W u = 0
      · simp [hu, (pmfReal_eq_zero_iff _ _).2 hu]
      · simp only [hu, ne_eq, not_false_eq_true, true_and]
        have hswap_ite : ∀ f : X → Y, (if fOf u = f then pmfReal (fullU pXY W) u else 0) =
            if f = fOf u then pmfReal (fullU pXY W) u else 0 := fun f ↦ by
          by_cases hf : f = fOf u
          · subst hf; simp
          · simp [hf, Ne.symm hf]
        simp_rw [hswap_ite]
        rw [Finset.sum_ite_eq' S (fOf u) (fun _ ↦ pmfReal (fullU pXY W) u),
          ite_eq_left (hfOf_mem u hu)]
    · exact sum_pmfReal_eq_one _
  have hw_mix : ∀ x y,
      ∑ f ∈ S, w f * pmfReal (fullVertexPMF pXY f) (x, y) = pmfReal pXY (x, y) := by
    intro x y
    dsimp only [w]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    trans (∑ u : U, pmfReal (fullJoint pXY W) ((x, y), u))
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : fullU pXY W u = 0
      · have hur : pmfReal (fullU pXY W) u = 0 := (pmfReal_eq_zero_iff _ _).2 hu
        have hj0 : pmfReal (fullJoint pXY W) ((x, y), u) = 0 := by
          have hle : pmfReal (fullJoint pXY W) ((x, y), u) ≤ pmfReal (fullU pXY W) u := by
            rw [← jointSnd_fullJoint, pmfReal_jointSnd, Fintype.sum_prod_type]
            exact (Finset.single_le_sum (f := fun y' ↦ pmfReal (fullJoint pXY W) ((x, y'), u))
              (fun _ _ ↦ pmfReal_nonneg _ _) (Finset.mem_univ y)).trans
              (Finset.single_le_sum
                (f := fun x' ↦ ∑ y' : Y, pmfReal (fullJoint pXY W) ((x', y'), u))
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pmfReal_nonneg _ _) (Finset.mem_univ x))
          rw [hur] at hle
          exact le_antisymm hle (pmfReal_nonneg _ _)
        simp [hu, hj0]
      · have hterm : ∀ f : X → Y, (if fullU pXY W u ≠ 0 ∧ fOf u = f then
            pmfReal (fullU pXY W) u else 0) * pmfReal (fullVertexPMF pXY f) (x, y) =
            if f = fOf u then pmfReal (fullU pXY W) u *
              pmfReal (fullVertexPMF pXY (fOf u)) (x, y) else 0 := fun f ↦ by
          by_cases hf : f = fOf u
          · subst hf; simp [hu]
          · simp [hf, Ne.symm hf]
        simp_rw [hterm, Finset.sum_ite_eq' S (fOf u), ite_eq_left (hfOf_mem u hu),
          ← hcond_eq u hu, pmfReal_condPMF, jointSnd_fullJoint,
          mul_div_cancel₀ _ ((pmfReal_pos_iff _ _).2 hu).ne']
    · simp_rw [pmfReal_fullJoint, ← Finset.mul_sum, sum_pmfReal_eq_one, mul_one]
  have hval : fullTradeoff pXY 0 = entropy2 (jointSnd pXY) -
      ∑ f ∈ S, w f * entropy2 (jointSnd (fullVertexPMF pXY f)) := by
    rw [← hWY, mutualInfo2_eq_entropy_sub_condEntropy, jointFst_fullYU, condEntropy2_fullYU_eq]
    congr 1
    dsimp only [w]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : fullU pXY W u = 0
    · simp [hu]
    · rw [dite_eq_left hu]
      have hterm : ∀ f : X → Y, (if fullU pXY W u ≠ 0 ∧ fOf u = f then
          pmfReal (fullU pXY W) u else 0) * entropy2 (jointSnd (fullVertexPMF pXY f)) =
          if f = fOf u then pmfReal (fullU pXY W) u *
            entropy2 (jointSnd (fullVertexPMF pXY (fOf u))) else 0 := fun f ↦ by
        by_cases hf : f = fOf u
        · subst hf; simp [hu]
        · simp [hf, Ne.symm hf]
      simp_rw [hterm, Finset.sum_ite_eq' S (fOf u), ite_eq_left (hfOf_mem u hu)]
      congr 2
      rw [← hcond_eq u hu]
      refine pmf_ext_real fun y ↦ ?_
      rw [pmfReal_jointSnd, pmfReal_condPMF, jointSnd_fullYU, pmfReal_fullYU, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [pmfReal_condPMF, jointSnd_fullJoint, pmfReal_fullJoint]
  refine ⟨w, hw_nn, hw_sum, hw_mix, hval, ?_⟩
  intro w' hw'0 hw'1 hw'_mix
  obtain ⟨N, w₀, q₀, hw₀0, hw₀1, hq₀_mem, hq₀_mix, hval₀, hmin₀⟩ := fullTradeoff_zero_lp pXY
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hsum_f : ∀ g : (X → Y) → ℝ, ∑ i : Fin S.card, g (e i) = ∑ f ∈ S, g f := fun g ↦
    (Fintype.sum_equiv e (fun i : Fin S.card ↦ g (e i)) (fun x : S ↦ g x.1) fun _ ↦ rfl).trans
      (Finset.sum_coe_sort S g)
  have hmin_le : ∑ i : Fin N, w₀ i * entropy2 (jointSnd (q₀ i)) ≤
      ∑ f ∈ S, w' f * entropy2 (jointSnd (fullVertexPMF pXY f)) := by
    have hle' := hmin₀ S.card (fun i ↦ w' (e i)) (fun i ↦ fullVertexPMF pXY (e i))
      (fun i ↦ hw'0 _ (e i).2)
      (by simpa using (hsum_f w').trans hw'1)
      (fun i ↦ fullVertexPMF_mem_polytope pXY (e i))
      (fun x y ↦ (hsum_f fun f ↦ w' f * pmfReal (fullVertexPMF pXY f) (x, y)).trans
        (hw'_mix x y))
    simpa using hle'.trans_eq
      (hsum_f fun f ↦ w' f * entropy2 (jointSnd (fullVertexPMF pXY f)))
  linarith

end PolytopeVertices

end Papers.arxiv_2301_11754
