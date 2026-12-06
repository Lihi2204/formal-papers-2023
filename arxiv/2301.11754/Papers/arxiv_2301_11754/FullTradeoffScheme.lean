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
# Achievable Full-Observation Trade-Off Schemes via Subset $k$-Independence

Achievable privacy-preserving schemes for $\epsilon \in [0, I(X; Y)]$ via `Algorithm 1` on subset
projections $Z = X \cdot \mathbf{1}_{\{X \in \mathcal{X}'\}}$ (`Proposition 1`, `Eqs. (54)-(60)`),
greedy slope selection (`Algorithm 2`, `Eqs. (61)-(63)`), and non-algorithmic point sets
(`Remark 6`, `main.tex:1250-1257`) with a counterexample to the literal $x$-coordinate in
`Remark 6` (`main.tex:1253`) of `arXiv:2301.11754v1`.

## Main declarations

- `Papers.arxiv_2301_11754.subsetProj`, `Papers.arxiv_2301_11754.subsetZY`: subset projection
  onto `Option S` and induced $(Z, Y)$ law (`Eqs. (54)-(55)`).
- `Papers.arxiv_2301_11754.prop1SubChannel`,
  `Papers.arxiv_2301_11754.isKIndependent_prop1SubChannel`,
  `Papers.arxiv_2301_11754.mutualInfo2_fullXU_prop1SubChannel`: induced mechanism,
  $k$-independence, and $I(X; U) = I(X; Y) - I(Z; Y)$ (`Eqs. (56)-(60)`).
- `Papers.arxiv_2301_11754.prop1Points`, `Papers.arxiv_2301_11754.prop1_achievable`: achievable
  point set $\mathcal{P}$ and envelope lower bound (`Proposition 1`).
- `Papers.arxiv_2301_11754.prop1SlopeBound`, `Papers.arxiv_2301_11754.alg2Subset`,
  `Papers.arxiv_2301_11754.alg2Points`, `Papers.arxiv_2301_11754.alg2_achievable`: secant slope
  bound $f(p_{XY}, S)$ in `WithTop ℝ`, greedy subsets $\mathcal{X}_k$, and simplified scheme
  (`Algorithm 2`).
- `Papers.arxiv_2301_11754.nonAlgPoints`, `Papers.arxiv_2301_11754.alg2NonAlgPoints`,
  `Papers.arxiv_2301_11754.nonAlgPoints_le_fullTradeoff`,
  `Papers.arxiv_2301_11754.alg2NonAlgPoints_le_fullTradeoff`,
  `Papers.arxiv_2301_11754.remark6_literal_x_counterexample`: non-algorithmic bounds and
  counterexample to the literal $x$-coordinate in `Remark 6` (`main.tex:1253`).

## Source correspondence

- Section III (`Proposition 1`, `Eqs. (54)-(60)`, `main.tex:1149-1178`): `subsetProj`,
  `subsetZY`, `pmfReal_jointFst_subsetZY_some`, `pmfReal_jointFst_subsetZY_none`,
  `condProbYX_subsetZY_some`, `condProbYX_subsetZY_none`, `prop1SubChannel`,
  `mutualInfo2_subsetZY_prop1SubChannel`, `isKIndependent_prop1SubChannel`,
  `mutualInfo2_fullXU_prop1SubChannel`, `prop1Point`, `prop1LeftPoint`, `prop1RightPoint`,
  `prop1Points`, `prop1_achievable`.
- Section III (`Eqs. (61)-(63)`, `Algorithm 2`, `main.tex:1186-1248`): `prop1Slope`,
  `prop1SlopeBound`, `prop1Slope_eq_and_le`, `alg2Subset`, `alg2Subset_card`, `alg2Subset_mono`,
  `alg2ActiveIndices`, `alg2Points`, `alg2_achievable`.
- Section III (`Remark 6`, `main.tex:1250-1257`): `nonAlgPoint`, `nonAlgLeftPoint`,
  `nonAlgPoints`, `alg2NonAlgPoints`, `nonAlgPoints_le_fullTradeoff`,
  `alg2NonAlgPoints_le_fullTradeoff`, `rem6CounterJoint`, `remark6_literal_x_counterexample`.

## Formalization Notes

- In Section III (`Remark 6`, `main.tex:1250-1257` of `arXiv:2301.11754v1`), the
  $x$-coordinate of $\tilde{P}_{\mathcal{X}'}$ is written as $I(X; Y) - I(X; Z)$ instead of
  $I(X; Y) - I(Z; Y)$ (`Eq. (60)`, `main.tex:1176`). Since $I(X; Z) = H(Z)$ can exceed
  $I(Z; Y)$, `remark6_literal_x_counterexample` shows on `rem6CounterJoint` (`Fin 3 × Fin 2`,
  uniform $X$, $Y = \mathbf{1}_{\{X = 2\}}$, $\mathcal{X}' = \{0\}$) that $G_0(X, Y) = 0$ while
  $I(X; Y) - I(X; Z) = 0$ and $\tilde{y}_{\{0\}} = \frac{1}{2} H_b(1/3) > 0$, violating
  $\mathrm{uce}_{[\tilde{\mathcal{P}}]}(0) \le G_0(X, Y)$. Using $I(X; Y) - I(Z; Y)$ in
  `nonAlgPoint` restores $\mathrm{uce}_{[\tilde{\mathcal{P}}]}(\epsilon) \le G_\epsilon(X, Y)$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2301_11754

/-! ### Auxiliary Subset Projection and Induced Pair $(Z, Y)$ (`Eqs. (54)-(55)`) -/

section SubsetProjection

variable {X Y : Type*}

private lemma pmfReal_map_fiber_finset {α β : Type*} (f : α → β) (p : PMF α)
    (s : Finset α) (b : β) (hs : ∀ a, f a = b ↔ a ∈ s) :
    pmfReal (p.map f) b = ∑ a ∈ s, pmfReal p a := by
  classical
  rw [pmfReal_def, PMF.map_apply, tsum_eq_sum (s := s) fun a ha ↦
    ite_eq_right fun h ↦ ha ((hs a).1 h.symm)]
  rw [ENNReal.toReal_sum (fun a _ ↦ by split_ifs <;> simp [p.apply_ne_top])]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [ite_eq_left ((hs a).2 ha).symm, pmfReal_def]

/-- Auxiliary subset projection $Z = X \cdot \mathbf{1}_{\{X \in S\}}$ onto `Option S`. -/
@[nolint defsWithUnderscore]
def subsetProj [DecidableEq X] (S : Finset X) (x : X) : Option S :=
  if hx : x ∈ S then some ⟨x, hx⟩ else none

/-- Definitional unfolding of `subsetProj`. -/
lemma subsetProj_def [DecidableEq X] (S : Finset X) (x : X) :
    subsetProj S x = if hx : x ∈ S then some ⟨x, hx⟩ else none := by unfold subsetProj; rfl

/-- Evaluation of `subsetProj S x` when $x \in S$. -/
@[simp] lemma subsetProj_of_mem [DecidableEq X] {S : Finset X} {x : X} (hx : x ∈ S) :
    subsetProj S x = some ⟨x, hx⟩ := by rw [subsetProj_def, dite_eq_left hx]

/-- Evaluation of `subsetProj S x` when $x \notin S$. -/
@[simp] lemma subsetProj_of_notMem [DecidableEq X] {S : Finset X} {x : X} (hx : x ∉ S) :
    subsetProj S x = none := by rw [subsetProj_def, dite_eq_right hx]

/-- Characterization of `subsetProj S x = some z`. -/
@[simp] lemma subsetProj_eq_some_iff [DecidableEq X] {S : Finset X} {x : X} {z : S} :
    subsetProj S x = some z ↔ x = z.1 := by
  rw [subsetProj_def]; split_ifs with hx; · simp [Subtype.ext_iff]
  · exact ⟨fun h ↦ by simp at h, fun h ↦ False.elim (hx (h ▸ z.2))⟩

/-- Characterization of `subsetProj S x = none`. -/
@[simp] lemma subsetProj_eq_none_iff [DecidableEq X] {S : Finset X} {x : X} :
    subsetProj S x = none ↔ x ∉ S := by rw [subsetProj_def]; split_ifs with hx <;> simp [hx]

/-- Induced joint distribution of $(Z, Y)$ on `Option S × Y` where
$Z = X \cdot \mathbf{1}_{\{X \in S\}}$. -/
@[nolint defsWithUnderscore]
def subsetZY [DecidableEq X] (pXY : PMF (X × Y)) (S : Finset X) : PMF (Option S × Y) :=
  pXY.map fun p ↦ (subsetProj S p.1, p.2)

/-- Definitional unfolding of `subsetZY`. -/
lemma subsetZY_def [DecidableEq X] (pXY : PMF (X × Y)) (S : Finset X) :
    subsetZY pXY S = pXY.map fun p ↦ (subsetProj S p.1, p.2) := by unfold subsetZY; rfl

/-- Second marginal of `subsetZY pXY S` equals $p_Y$. -/
@[simp] lemma jointSnd_subsetZY [DecidableEq X] (pXY : PMF (X × Y)) (S : Finset X) :
    jointSnd (subsetZY pXY S) = jointSnd pXY := by
  rw [jointSnd_def, subsetZY_def, jointSnd_def, PMF.map_comp]; rfl

/-- First marginal of `subsetZY pXY S` is the pushforward of $p_X$ along `subsetProj S`. -/
lemma jointFst_subsetZY [DecidableEq X] (pXY : PMF (X × Y)) (S : Finset X) :
    jointFst (subsetZY pXY S) = (jointFst pXY).map (subsetProj S) := by
  rw [jointFst_def, subsetZY_def, jointFst_def, PMF.map_comp, PMF.map_comp]; rfl

/-- Pointwise mass of `subsetZY pXY S` on `(some z, y)` for $z \in S$. -/
@[simp] lemma pmfReal_subsetZY_some [DecidableEq X]
    (pXY : PMF (X × Y)) (S : Finset X) (z : S) (y : Y) :
    pmfReal (subsetZY pXY S) (some z, y) = pmfReal pXY (z.1, y) := by
  rw [subsetZY_def, pmfReal_map_fiber_finset (fun p : X × Y ↦ (subsetProj S p.1, p.2)) pXY
    {(z.1, y)} (some z, y) (fun ⟨x, y'⟩ ↦ by simp), Finset.sum_singleton]

/-- Pointwise mass of `subsetZY pXY S` on `(none, y)`. -/
@[simp] lemma pmfReal_subsetZY_none [Fintype X] [DecidableEq X]
    (pXY : PMF (X × Y)) (S : Finset X) (y : Y) :
    pmfReal (subsetZY pXY S) (none, y) = ∑ x ∈ Finset.univ \ S, pmfReal pXY (x, y) := by
  rw [subsetZY_def, pmfReal_map_fiber_finset (fun p : X × Y ↦ (subsetProj S p.1, p.2)) pXY
    ((Finset.univ \ S).map ⟨fun x ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).1⟩) (none, y)
    (fun ⟨x, y'⟩ ↦ by
      simp only [Prod.mk.injEq, subsetProj_eq_none_iff, Finset.mem_map, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨hx, hy⟩ ↦ ⟨x, hx, Prod.ext rfl hy.symm⟩,
        fun ⟨_, hx', hxy⟩ ↦ by cases hxy; exact ⟨hx', rfl⟩⟩), Finset.sum_map]; rfl

/-- Marginal probability $p_Z(\mathrm{some}\, z) = p_X(z)$ for $z \in S$. -/
@[simp] lemma pmfReal_jointFst_subsetZY_some [DecidableEq X]
    (pXY : PMF (X × Y)) (S : Finset X) (z : S) :
    pmfReal (jointFst (subsetZY pXY S)) (some z) = pmfReal (jointFst pXY) z.1 := by
  rw [jointFst_subsetZY, pmfReal_map_fiber_finset (subsetProj S) (jointFst pXY) {z.1} (some z)
    (fun x ↦ by simp), Finset.sum_singleton]

/-- Marginal probability $p_Z(\mathrm{none}) = \sum_{x \in \mathcal{X} \setminus S} p_X(x)$. -/
@[simp] lemma pmfReal_jointFst_subsetZY_none [Fintype X] [DecidableEq X]
    (pXY : PMF (X × Y)) (S : Finset X) :
    pmfReal (jointFst (subsetZY pXY S)) none = ∑ x ∈ Finset.univ \ S, pmfReal (jointFst pXY) x := by
  rw [jointFst_subsetZY, pmfReal_map_fiber_finset (subsetProj S) (jointFst pXY)
    (Finset.univ \ S) none (fun x ↦ by simp)]

/-- Conditional probability $p_{Y \mid Z}(y \mid \mathrm{some}\, z) = p_{Y \mid X}(y \mid z)$. -/
lemma condProbYX_subsetZY_some [DecidableEq X]
    (pXY : PMF (X × Y)) (S : Finset X) (y : Y) (z : S) :
    condProbYX (subsetZY pXY S) y (some z) = condProbYX pXY y z.1 := by
  rw [condProbYX_apply, condProbYX_apply, pmfReal_subsetZY_some, pmfReal_jointFst_subsetZY_some]

/-- Conditional probability $p_{Y \mid Z}(y \mid \mathrm{none})$ over $\mathcal{X} \setminus S$. -/
lemma condProbYX_subsetZY_none [Fintype X] [DecidableEq X]
    (pXY : PMF (X × Y)) (S : Finset X) (y : Y) :
    condProbYX (subsetZY pXY S) y none = (∑ x ∈ Finset.univ \ S, pmfReal pXY (x, y)) /
      (∑ x ∈ Finset.univ \ S, pmfReal (jointFst pXY) x) := by
  rw [condProbYX_apply, pmfReal_subsetZY_none, pmfReal_jointFst_subsetZY_none]

/-- Conditional kernel evaluation at `none` when $\sum_{x \notin S} p_X(x) > 0$. -/
lemma pmfReal_condKernelYX_subsetZY_none [Fintype X] [DecidableEq X] [Nonempty Y]
    (pXY : PMF (X × Y)) (S : Finset X)
    (hpos : 0 < ∑ x ∈ Finset.univ \ S, pmfReal (jointFst pXY) x) (y : Y) :
    pmfReal (condKernelYX (subsetZY pXY S) none) y =
      (∑ x ∈ Finset.univ \ S, pmfReal pXY (x, y)) /
        (∑ x ∈ Finset.univ \ S, pmfReal (jointFst pXY) x) := by
  have hne : jointFst (subsetZY pXY S) none ≠ 0 := by
    rwa [← pmfReal_pos_iff, pmfReal_jointFst_subsetZY_none]
  rw [pmfReal_condKernelYX_of_ne (subsetZY pXY S) hne y, condProbYX_subsetZY_none]

private def subsetProjRestrict [DecidableEq X] (S₁ S₂ : Finset X) : Option S₂ → Option S₁
  | none => none
  | some z => if hz : z.1 ∈ S₁ then some ⟨z.1, hz⟩ else none

private lemma subsetProjRestrict_comp [DecidableEq X] {S₁ S₂ : Finset X} (h : S₁ ⊆ S₂) (x : X) :
    subsetProjRestrict S₁ S₂ (subsetProj S₂ x) = subsetProj S₁ x := by
  by_cases hx₁ : x ∈ S₁
  · rw [subsetProj_of_mem (h hx₁), subsetProj_of_mem hx₁]; simp [subsetProjRestrict, hx₁]
  · by_cases hx₂ : x ∈ S₂
    · rw [subsetProj_of_mem hx₂, subsetProj_of_notMem hx₁]; simp [subsetProjRestrict, hx₁]
    · rw [subsetProj_of_notMem hx₂, subsetProj_of_notMem hx₁]; rfl

/-- At $S = \emptyset$, $Z$ is deterministically `none` and $I(Z; Y) = 0$. -/
@[simp] lemma mutualInfo2_subsetZY_empty [DecidableEq X] [Fintype Y] (pXY : PMF (X × Y)) :
    mutualInfo2 (subsetZY pXY ∅) = 0 := by
  rw [mutualInfo2_eq_zero_iff]; rintro (_ | ⟨x, hx⟩) y
  · have hnone1 : pmfReal (jointFst (subsetZY pXY ∅)) none = 1 := by
      have h := sum_pmfReal_eq_one (jointFst (subsetZY pXY ∅))
      rwa [Fintype.sum_option, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
    have hy : pmfReal (subsetZY pXY ∅) (none, y) = pmfReal (jointSnd pXY) y := by
      have h := pmfReal_jointSnd (subsetZY pXY ∅) y
      rw [jointSnd_subsetZY, Fintype.sum_option, Finset.univ_eq_empty, Finset.sum_empty,
        add_zero] at h; exact h.symm
    rw [hy, jointSnd_subsetZY, hnone1, one_mul]
  · exact False.elim (Finset.notMem_empty x hx)

/-- Data-processing upper bound $I(Z; Y) \le I(X; Y)$ for any subset $S \subseteq \mathcal{X}$. -/
lemma mutualInfo2_subsetZY_le [Fintype X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) (S : Finset X) : mutualInfo2 (subsetZY pXY S) ≤ mutualInfo2 pXY := by
  have hmap : (subsetZY pXY S).map Prod.swap =
      (pXY.map Prod.swap).map fun p ↦ (p.1, subsetProj S p.2) := by
    rw [subsetZY_def, PMF.map_comp, PMF.map_comp]; rfl
  rw [← mutualInfo2_swap (subsetZY pXY S), hmap, ← mutualInfo2_swap pXY]
  exact mutualInfo2_data_processing_func (pXY.map Prod.swap) (subsetProj S)

/-- Monotonicity of $I(Z_S; Y)$ with respect to subset inclusion $S_1 \subseteq S_2$. -/
lemma mutualInfo2_subsetZY_mono [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) {S₁ S₂ : Finset X} (h : S₁ ⊆ S₂) :
    mutualInfo2 (subsetZY pXY S₁) ≤ mutualInfo2 (subsetZY pXY S₂) := by
  have hmap : (subsetZY pXY S₁).map Prod.swap =
      ((subsetZY pXY S₂).map Prod.swap).map fun p ↦ (p.1, subsetProjRestrict S₁ S₂ p.2) := by
    rw [subsetZY_def, subsetZY_def, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    congr 1; ext ⟨x, y⟩ <;> simp [subsetProjRestrict_comp h x]
  rw [← mutualInfo2_swap (subsetZY pXY S₁), hmap, ← mutualInfo2_swap (subsetZY pXY S₂)]
  exact mutualInfo2_data_processing_func ((subsetZY pXY S₂).map Prod.swap)
    (subsetProjRestrict S₁ S₂)

end SubsetProjection

/-! ### Induced Mechanism, $k$-Independence, and Prior-Free Leakage (`Eqs. (56)-(60)`) -/

section Prop1Mechanism

variable {X Y : Type*}

private lemma entropy2_map_left_inv {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (g : α → β) (f : β → α) (hfg : ∀ a, f (g a) = a) :
    entropy2 (p.map g) = entropy2 p := by
  refine le_antisymm (entropy2_map_le p g) ?_
  have hid : (p.map g).map f = p := by
    rw [PMF.map_comp]; convert PMF.map_id p; ext a; exact hfg a
  have hle := entropy2_map_le (p.map g) f; rwa [hid] at hle

private lemma negMulLog_mul_real (c t : ℝ) :
    Real.negMulLog (c * t) = c * Real.negMulLog t + Real.negMulLog c * t := by
  rcases eq_or_ne c 0 with rfl | hc; · simp
  rcases eq_or_ne t 0 with rfl | ht; · simp
  simp only [Real.negMulLog, Real.log_mul hc ht]; ring

private lemma sum_option_subset [Fintype X] [DecidableEq X] (S : Finset X)
    (f : Option S → ℝ) (g : X → ℝ) (hnone : f none = ∑ x ∈ Finset.univ \ S, g x)
    (hsome : ∀ z : S, f (some z) = g z.1) : ∑ z : Option S, f z = ∑ x : X, g x := by
  rw [Fintype.sum_option, hnone]; simp_rw [hsome]
  rw [Finset.sum_coe_sort S g, Finset.sum_sdiff (Finset.subset_univ S)]

private lemma entropy2_fullJoint_sub {A B V : Type*} [Fintype A] [Fintype B] [Fintype V]
    (p : PMF (A × B)) (K : A × B → PMF V) :
    entropy2 (fullJoint p K) - entropy2 p =
      ∑ a : A, ∑ b : B, pmfReal p (a, b) * entropy2 (K (a, b)) := by
  rw [entropy2_def, entropy2_def, ← sub_div, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  have hinner : ∀ a : A, ∀ b : B,
      (∑ v : V, Real.negMulLog (pmfReal (fullJoint p K) ((a, b), v))) -
        Real.negMulLog (pmfReal p (a, b)) =
        pmfReal p (a, b) * ∑ v : V, Real.negMulLog (pmfReal (K (a, b)) v) := fun a b ↦ by
    simp_rw [pmfReal_fullJoint, negMulLog_mul_real, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_pmfReal_eq_one, mul_one]; ring
  simp_rw [← Finset.sum_sub_distrib, hinner, Finset.sum_div, mul_div_assoc, ← entropy2_def]

private lemma entropy2_fullJoint_eq_entropy2_fullXU {A B V : Type*}
    [Fintype A] [Fintype B] [Fintype V] (p : PMF (A × B)) (K : A × B → PMF V)
    (huniq : ∀ a u b₁ b₂, 0 < pmfReal (fullJoint p K) ((a, b₁), u) →
      0 < pmfReal (fullJoint p K) ((a, b₂), u) → b₁ = b₂) :
    entropy2 (fullJoint p K) = entropy2 (fullXU p K) := by
  rw [entropy2_def, entropy2_def]; congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset B))]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hex : ∃ b₀ : B, 0 < pmfReal (fullJoint p K) ((a, b₀), u)
  · obtain ⟨b₀, hb₀⟩ := hex
    have hzero : ∀ b ≠ b₀, pmfReal (fullJoint p K) ((a, b), u) = 0 := fun b hne ↦
      le_antisymm (not_lt.mp fun hp ↦ hne (huniq a u b b₀ hp hb₀)) (pmfReal_nonneg _ _)
    rw [Finset.sum_eq_single b₀ (fun b _ hne ↦ by simp [hzero b hne])
      (fun h ↦ False.elim (h (Finset.mem_univ b₀))), pmfReal_fullXU]
    simp_rw [← pmfReal_fullJoint]
    rw [Finset.sum_eq_single b₀ (fun b _ hne ↦ hzero b hne)
      (fun h ↦ False.elim (h (Finset.mem_univ b₀)))]
  · push Not at hex
    have hzero : ∀ b : B, pmfReal (fullJoint p K) ((a, b), u) = 0 := fun b ↦
      le_antisymm (hex b) (pmfReal_nonneg _ _)
    have h2 : pmfReal (fullXU p K) (a, u) = 0 := by
      rw [pmfReal_fullXU]; simp_rw [← pmfReal_fullJoint, hzero, Finset.sum_const_zero]
    simp [hzero, h2]

private lemma condProbYX_le_condKernelYX {A B : Type*} [Nonempty B]
    (p : PMF (A × B)) (a : A) (b : B) : condProbYX p b a ≤ pmfReal (condKernelYX p a) b := by
  by_cases ha : jointFst p a = 0
  · rw [condProbYX_apply, (pmfReal_eq_zero_iff _ _).2 ha, div_zero]; exact pmfReal_nonneg _ _
  · rw [pmfReal_condKernelYX_of_ne p ha b]

private lemma alg1Channel_utility_ge_closedForm {A B : Type*}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [DecidableEq B] (p : PMF (A × B)) :
    posPart (entropy2 (jointSnd p) -
      (1 - ∑ b : B, Finset.univ.inf' Finset.univ_nonempty fun a : A ↦ condProbYX p b a) *
        min (entropy2 (jointFst p)) (log2 (Fintype.card B : ℝ))) ≤
      mutualInfo2 (fullYU p (alg1Channel (condKernelYX p))) := by
  have hge := mutualInfo2_fullYU_alg1Channel_ge (condKernelYX p) (jointFst p)
  rw [channelJoint_condKernelYX] at hge
  have hinf : ∀ b : B, (Finset.univ.inf' Finset.univ_nonempty fun a : A ↦ condProbYX p b a) ≤
      commonMinYX (condKernelYX p) b := fun b ↦ by
    rw [commonMinYX_def]; exact Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦
      (Finset.inf'_le _ (Finset.mem_univ a)).trans (condProbYX_le_condKernelYX p a b)
  have hsub := sub_le_sub_left (Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hinf b) 1
  have hmin_nn : 0 ≤ min (entropy2 (jointFst p)) (log2 (Fintype.card B : ℝ)) :=
    le_min (entropy2_nonneg _) (log2_nonneg (by exact_mod_cast Fintype.card_pos (α := B)))
  exact (posPart_le_posPart (sub_le_sub_left (mul_le_mul_of_nonneg_right hsub hmin_nn) _)).trans hge

/-- Full-data privacy mechanism on `X × Y` induced by applying `alg1Channel` to `(Z, Y)`. -/
@[nolint defsWithUnderscore]
def prop1SubChannel [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (pXY : PMF (X × Y)) (S : Finset X) : X × Y → PMF (Y ⊕
      Fin (waterFillSteps (initWaterFillResidual (condKernelYX (subsetZY pXY S)))).length) :=
  fun xy ↦ alg1Channel (condKernelYX (subsetZY pXY S)) (subsetProj S xy.1, xy.2)

/-- Definitional unfolding of `prop1SubChannel`. -/
lemma prop1SubChannel_def [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (pXY : PMF (X × Y)) (S : Finset X) (xy : X × Y) : prop1SubChannel pXY S xy =
      alg1Channel (condKernelYX (subsetZY pXY S)) (subsetProj S xy.1, xy.2) := by
  unfold prop1SubChannel; rfl

/-- Pointwise decomposition of `prop1SubChannel pXY S (x, y)` into $x \in S$ and $x \notin S$. -/
lemma prop1SubChannel_apply [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (pXY : PMF (X × Y)) (S : Finset X) (x : X) (y : Y) :
    prop1SubChannel pXY S (x, y) =
      if hx : x ∈ S then alg1Channel (condKernelYX (subsetZY pXY S)) (some ⟨x, hx⟩, y)
      else alg1Channel (condKernelYX (subsetZY pXY S)) (none, y) := by
  rw [prop1SubChannel_def]; split_ifs with hx <;> simp [hx]

/-- Induced `(Y, U)` joint distribution under `prop1SubChannel pXY S`. -/
lemma fullYU_prop1SubChannel [Finite X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (pXY : PMF (X × Y)) (S : Finset X) : fullYU pXY (prop1SubChannel pXY S) =
      fullYU (subsetZY pXY S) (alg1Channel (condKernelYX (subsetZY pXY S))) := by
  cases nonempty_fintype X; refine pmf_ext_real fun ⟨y, u⟩ ↦ ?_
  rw [pmfReal_fullYU, pmfReal_fullYU]; symm
  refine sum_option_subset S
    (fun z ↦ pmfReal (subsetZY pXY S) (z, y) *
      pmfReal (alg1Channel (condKernelYX (subsetZY pXY S)) (z, y)) u)
    (fun x ↦ pmfReal pXY (x, y) * pmfReal (prop1SubChannel pXY S (x, y)) u) ?_ ?_
  · rw [pmfReal_subsetZY_none, Finset.sum_mul]; exact Finset.sum_congr rfl fun x hx ↦ by
      rw [prop1SubChannel_def, subsetProj_of_notMem (Finset.mem_sdiff.1 hx).2]
  · intro z; rw [pmfReal_subsetZY_some, prop1SubChannel_def, subsetProj_of_mem z.2]

/-- Induced marginal of `U` under `prop1SubChannel pXY S`. -/
lemma fullU_prop1SubChannel [Finite X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (pXY : PMF (X × Y)) (S : Finset X) : fullU pXY (prop1SubChannel pXY S) =
      fullU (subsetZY pXY S) (alg1Channel (condKernelYX (subsetZY pXY S))) := by
  rw [← jointSnd_fullYU, ← jointSnd_fullYU, fullYU_prop1SubChannel]

/-- Pushing forward `(X, U)` along `subsetProj S` recovers `fullXU` on `subsetZY pXY S`. -/
lemma map_subsetProj_fullXU_prop1SubChannel [Finite X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (pXY : PMF (X × Y)) (S : Finset X) :
    ((fullXU pXY (prop1SubChannel pXY S)).map fun p ↦ (subsetProj S p.1, p.2)) =
      fullXU (subsetZY pXY S) (alg1Channel (condKernelYX (subsetZY pXY S))) := by
  cases nonempty_fintype X; rw [← subsetZY_def]; refine pmf_ext_real fun ⟨z, u⟩ ↦ ?_
  rcases z with _ | z
  · rw [pmfReal_subsetZY_none, pmfReal_fullXU]
    have hrow : ∀ x ∈ Finset.univ \ S, pmfReal (fullXU pXY (prop1SubChannel pXY S)) (x, u) =
        ∑ y : Y, pmfReal pXY (x, y) *
          pmfReal (alg1Channel (condKernelYX (subsetZY pXY S)) (none, y)) u := fun x hx ↦ by
      rw [pmfReal_fullXU]; exact Finset.sum_congr rfl fun y _ ↦ by
        rw [prop1SubChannel_def, subsetProj_of_notMem (Finset.mem_sdiff.1 hx).2]
    rw [Finset.sum_congr rfl hrow, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [← Finset.sum_mul, pmfReal_subsetZY_none]
  · rw [pmfReal_subsetZY_some, pmfReal_fullXU, pmfReal_fullXU]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [pmfReal_subsetZY_some, prop1SubChannel_def, subsetProj_of_mem z.2]

/-- Zero privacy leakage between $Z = X \cdot \mathbf{1}_{\{X \in S\}}$ and $U$: $I(Z; U) = 0$. -/
theorem mutualInfo2_subsetZY_prop1SubChannel [Finite X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (pXY : PMF (X × Y)) (S : Finset X) :
    mutualInfo2 ((fullXU pXY (prop1SubChannel pXY S)).map fun p ↦ (subsetProj S p.1, p.2)) = 0 := by
  rw [map_subsetProj_fullXU_prop1SubChannel]
  have h := mutualInfo2_fullXU_alg1Channel (condKernelYX (subsetZY pXY S))
    (jointFst (subsetZY pXY S)); rwa [channelJoint_condKernelYX] at h

/-- Equivalence between $I(Z; U) = 0$ and $p_{XU}(x, u) = p_X(x) p_U(u)$ for every $x \in S$. -/
lemma mutualInfo2_subsetProj_eq_zero_iff {U : Type*} [Finite X] [DecidableEq X] [Fintype U]
    (pXU : PMF (X × U)) (S : Finset X) :
    mutualInfo2 (pXU.map fun p ↦ (subsetProj S p.1, p.2)) = 0 ↔ ∀ x ∈ S, ∀ u : U,
      pmfReal pXU (x, u) = pmfReal (jointFst pXU) x * pmfReal (jointSnd pXU) u := by
  cases nonempty_fintype X; rw [← subsetZY_def, mutualInfo2_eq_zero_iff]
  refine ⟨fun h x hx u ↦ by simpa using h (some ⟨x, hx⟩) u, fun h z u ↦ ?_⟩
  rcases z with _ | z
  · rw [pmfReal_subsetZY_none, pmfReal_jointFst_subsetZY_none, jointSnd_subsetZY]
    have hS : ∑ x ∈ S, pmfReal pXU (x, u) =
        (∑ x ∈ S, pmfReal (jointFst pXU) x) * pmfReal (jointSnd pXU) u := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x hx ↦ h x hx u
    have hu := Finset.sum_sdiff (f := fun x ↦ pmfReal pXU (x, u)) (Finset.subset_univ S)
    have hx := Finset.sum_sdiff (f := fun x ↦ pmfReal (jointFst pXU) x) (Finset.subset_univ S)
    rw [← pmfReal_jointSnd] at hu; rw [sum_pmfReal_eq_one] at hx
    have hx' : ∑ x ∈ Finset.univ \ S, pmfReal (jointFst pXU) x =
        1 - ∑ x ∈ S, pmfReal (jointFst pXU) x := by linarith
    rw [hx', sub_mul, one_mul]; linarith
  · simpa using h z.1 z.2 u

/-- $k$-independence of `prop1SubChannel pXY S`: `IsKIndependent (fullXU pXY ...) S.card`. -/
theorem isKIndependent_prop1SubChannel [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (pXY : PMF (X × Y)) (S : Finset X) :
    IsKIndependent (fullXU pXY (prop1SubChannel pXY S)) S.card := by
  have hind := (mutualInfo2_subsetProj_eq_zero_iff
    (fullXU pXY (prop1SubChannel pXY S)) S).1 (mutualInfo2_subsetZY_prop1SubChannel pXY S)
  rw [isKIndependent_def]
  exact Finset.card_le_card fun x hx ↦ Finset.mem_filter.2 ⟨Finset.mem_univ x, hind x hx⟩

/-- Conditional mutual information identity $I(X; Y \mid Z) = I(X; Y) - I(Z; Y)$. -/
lemma condMutualInfo2_subsetProj [Fintype X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) (S : Finset X) :
    condMutualInfo2 (pXY.map fun p ↦ (p.1, p.2, subsetProj S p.1)) =
      mutualInfo2 pXY - mutualInfo2 (subsetZY pXY S) := by
  let pXYZ : PMF (X × Y × Option S) := pXY.map fun p ↦ (p.1, p.2, subsetProj S p.1)
  have hZ : tripleZ pXYZ = jointFst (subsetZY pXY S) := by
    rw [tripleZ_def, jointFst_def, subsetZY_def, PMF.map_comp, PMF.map_comp]; rfl
  have hYZ : entropy2 (tripleYZ pXYZ) = entropy2 (subsetZY pXY S) := by
    have hmap : tripleYZ pXYZ = (subsetZY pXY S).map (Equiv.prodComm (Option S) Y) := by
      rw [tripleYZ_def, subsetZY_def, PMF.map_comp, PMF.map_comp]; rfl
    rw [hmap, entropy2_map_equiv]
  have hXZ : entropy2 (tripleXZ pXYZ) = entropy2 (jointFst pXY) := by
    have hmap : tripleXZ pXYZ = (jointFst pXY).map fun x ↦ (x, subsetProj S x) := by
      rw [tripleXZ_def, jointFst_def, PMF.map_comp, PMF.map_comp]; rfl
    rw [hmap]; exact entropy2_map_left_inv _ _ Prod.fst fun _ ↦ rfl
  have hTot := entropy2_map_left_inv pXY (fun p ↦ (p.1, p.2, subsetProj S p.1))
    (fun t ↦ (t.1, t.2.1)) fun _ ↦ rfl
  rw [condMutualInfo2_def, hXZ, hYZ, hTot, hZ, mutualInfo2_def, mutualInfo2_def,
    jointSnd_subsetZY]; ring

/-- Prior-free privacy leakage identity $I(X; U) = I(X; Y) - I(Z; Y)$ for `prop1SubChannel`. -/
theorem mutualInfo2_fullXU_prop1SubChannel [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (pXY : PMF (X × Y)) (S : Finset X) :
    mutualInfo2 (fullXU pXY (prop1SubChannel pXY S)) =
      mutualInfo2 pXY - mutualInfo2 (subsetZY pXY S) := by
  let pZY := subsetZY pXY S; let pYZ := condKernelYX pZY
  let W_Z := alg1Channel pYZ; let W := prop1SubChannel pXY S
  have hpZY_eq : channelJoint (jointFst pZY) pYZ = pZY := channelJoint_condKernelYX pZY
  have huniq_Z : ∀ (z : Option S) u y₁ y₂, 0 < pmfReal (fullJoint pZY W_Z) ((z, y₁), u) →
      0 < pmfReal (fullJoint pZY W_Z) ((z, y₂), u) → y₁ = y₂ := fun z u y₁ y₂ h₁ h₂ ↦ by
    rw [← hpZY_eq] at h₁ h₂; exact alg1Channel_unique_y pYZ (jointFst pZY) h₁ h₂
  have hle_joint : ∀ x y u, pmfReal (fullJoint pXY W) ((x, y), u) ≤
      pmfReal (fullJoint pZY W_Z) ((subsetProj S x, y), u) := fun x y u ↦ by
    rw [pmfReal_fullJoint, pmfReal_fullJoint]; dsimp only [W, pZY, W_Z, pYZ]
    rw [prop1SubChannel_def]; refine mul_le_mul_of_nonneg_right ?_ (pmfReal_nonneg _ _)
    by_cases hx : x ∈ S
    · rw [subsetProj_of_mem hx, pmfReal_subsetZY_some]
    · rw [subsetProj_of_notMem hx, pmfReal_subsetZY_none]
      exact Finset.single_le_sum (f := fun x' ↦ pmfReal pXY (x', y))
        (fun x' _ ↦ pmfReal_nonneg _ _) (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx⟩)
  have huniq_X : ∀ x u y₁ y₂, 0 < pmfReal (fullJoint pXY W) ((x, y₁), u) →
      0 < pmfReal (fullJoint pXY W) ((x, y₂), u) → y₁ = y₂ := fun x u y₁ y₂ h₁ h₂ ↦
    huniq_Z (subsetProj S x) u y₁ y₂
      (lt_of_lt_of_le h₁ (hle_joint x y₁ u)) (lt_of_lt_of_le h₂ (hle_joint x y₂ u))
  have hent_X := entropy2_fullJoint_eq_entropy2_fullXU pXY W huniq_X
  have hent_Z := entropy2_fullJoint_eq_entropy2_fullXU pZY W_Z huniq_Z
  have hsub_eq : entropy2 (fullJoint pXY W) - entropy2 pXY =
      entropy2 (fullJoint pZY W_Z) - entropy2 pZY := by
    rw [entropy2_fullJoint_sub pXY W, entropy2_fullJoint_sub pZY W_Z,
      Finset.sum_comm (s := (Finset.univ : Finset X)),
      Finset.sum_comm (s := (Finset.univ : Finset (Option S)))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; symm
    refine sum_option_subset S (fun z ↦ pmfReal pZY (z, y) * entropy2 (W_Z (z, y)))
      (fun x ↦ pmfReal pXY (x, y) * entropy2 (W (x, y))) ?_ ?_
    · dsimp only [pZY, W]; rw [pmfReal_subsetZY_none, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [prop1SubChannel_def, subsetProj_of_notMem (Finset.mem_sdiff.1 hx).2]
    · intro z; dsimp only [pZY, W]
      rw [pmfReal_subsetZY_some, prop1SubChannel_def, subsetProj_of_mem z.2]
  have hIZU : mutualInfo2 (fullXU pZY W_Z) = 0 := by
    have h := mutualInfo2_fullXU_alg1Channel pYZ (jointFst pZY); rwa [hpZY_eq] at h
  rw [mutualInfo2_def, jointFst_fullXU, jointSnd_fullXU] at hIZU
  have hU_eq := congrArg entropy2 (fullU_prop1SubChannel pXY S)
  have hsnd_eq := congrArg entropy2 (jointSnd_subsetZY pXY S)
  rw [mutualInfo2_def, jointFst_fullXU, jointSnd_fullXU, ← hent_X,
    mutualInfo2_def pXY, mutualInfo2_def pZY, hsnd_eq]; linarith

/-- Closed-form utility lower bound achieved by `prop1SubChannel pXY S`. -/
lemma mutualInfo2_fullYU_prop1SubChannel_ge [Finite X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (pXY : PMF (X × Y)) (S : Finset X) :
    let pZY := subsetZY pXY S
    posPart (entropy2 (jointSnd pXY) -
      (1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun z : Option S ↦ condProbYX pZY y z) *
        min (entropy2 (jointFst pZY)) (log2 (Fintype.card Y : ℝ))) ≤
      mutualInfo2 (fullYU pXY (prop1SubChannel pXY S)) := by
  intro pZY; rw [fullYU_prop1SubChannel, ← jointSnd_subsetZY pXY S]
  exact alg1Channel_utility_ge_closedForm pZY

end Prop1Mechanism

/-! ### Achievable Point Collection and Upper Concave Envelope Bound (`Proposition 1`) -/

section Prop1Envelope

variable {X Y : Type*}

/-- Achievable utility-privacy point $P_S = (I(X; U), I(Y; U))$ obtained from `prop1SubChannel`. -/
@[nolint defsWithUnderscore]
def prop1Point [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (pXY : PMF (X × Y)) (S : Finset X) : ℝ × ℝ :=
  (mutualInfo2 (fullXU pXY (prop1SubChannel pXY S)),
    mutualInfo2 (fullYU pXY (prop1SubChannel pXY S)))

/-- Definitional unfolding of `prop1Point`. -/
lemma prop1Point_def [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (pXY : PMF (X × Y)) (S : Finset X) :
    prop1Point pXY S = (mutualInfo2 (fullXU pXY (prop1SubChannel pXY S)),
      mutualInfo2 (fullYU pXY (prop1SubChannel pXY S))) := by unfold prop1Point; rfl

/-- Prior-free evaluation $(P_S)_x = I(X; Y) - I(Z; Y)$ of `prop1Point pXY S`. -/
@[simp] lemma prop1Point_fst [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (pXY : PMF (X × Y)) (S : Finset X) :
    (prop1Point pXY S).1 = mutualInfo2 pXY - mutualInfo2 (subsetZY pXY S) := by
  rw [prop1Point_def, mutualInfo2_fullXU_prop1SubChannel]

/-- Unfolding of the $y$-coordinate of `prop1Point pXY S`. -/
@[simp] lemma prop1Point_snd [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (pXY : PMF (X × Y)) (S : Finset X) :
    (prop1Point pXY S).2 = mutualInfo2 (fullYU pXY (prop1SubChannel pXY S)) := by
  rw [prop1Point_def]

/-- Full-data achievability of `prop1Point pXY S`. -/
lemma isFullAchievable_prop1Point [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (pXY : PMF (X × Y)) (S : Finset X) :
    IsFullAchievable pXY (prop1Point pXY S) := by
  rw [prop1Point_def]; exact isFullAchievable_of_channel pXY (prop1SubChannel pXY S)

/-- Leftmost water-filling point $L = (0, I(Y; U))$ obtained from `alg1Channel` on $(X, Y)$. -/
@[nolint defsWithUnderscore]
def prop1LeftPoint [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (pXY : PMF (X × Y)) : ℝ × ℝ :=
  (0, mutualInfo2 (fullYU pXY (alg1Channel (condKernelYX pXY))))

/-- Definitional unfolding of `prop1LeftPoint`. -/
lemma prop1LeftPoint_def [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (pXY : PMF (X × Y)) :
    prop1LeftPoint pXY = (0, mutualInfo2 (fullYU pXY (alg1Channel (condKernelYX pXY)))) := by
  unfold prop1LeftPoint; rfl

/-- Zero $x$-coordinate of `prop1LeftPoint pXY`. -/
@[simp] lemma prop1LeftPoint_fst [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (pXY : PMF (X × Y)) : (prop1LeftPoint pXY).1 = 0 := by rw [prop1LeftPoint_def]

/-- Utility $y$-coordinate of `prop1LeftPoint pXY`. -/
@[simp] lemma prop1LeftPoint_snd [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (pXY : PMF (X × Y)) :
    (prop1LeftPoint pXY).2 = mutualInfo2 (fullYU pXY (alg1Channel (condKernelYX pXY))) := by
  rw [prop1LeftPoint_def]

/-- Full-data achievability of `prop1LeftPoint pXY`. -/
lemma isFullAchievable_prop1LeftPoint [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (pXY : PMF (X × Y)) :
    IsFullAchievable pXY (prop1LeftPoint pXY) := by
  have h0 : mutualInfo2 (fullXU pXY (alg1Channel (condKernelYX pXY))) = 0 := by
    have h := mutualInfo2_fullXU_alg1Channel (condKernelYX pXY) (jointFst pXY)
    rwa [channelJoint_condKernelYX] at h
  rw [prop1LeftPoint_def, ← h0]
  exact isFullAchievable_of_channel pXY (alg1Channel (condKernelYX pXY))

/-- Rightmost utility-privacy point $R = (I(X; Y), H(Y))$ under zero privacy restriction. -/
@[nolint defsWithUnderscore]
def prop1RightPoint [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) : ℝ × ℝ :=
  (mutualInfo2 pXY, entropy2 (jointSnd pXY))

/-- Definitional unfolding of `prop1RightPoint`. -/
lemma prop1RightPoint_def [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    prop1RightPoint pXY = (mutualInfo2 pXY, entropy2 (jointSnd pXY)) := by
  unfold prop1RightPoint; rfl

/-- Leakage $x$-coordinate of `prop1RightPoint pXY`. -/
@[simp] lemma prop1RightPoint_fst [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    (prop1RightPoint pXY).1 = mutualInfo2 pXY := by rw [prop1RightPoint_def]

/-- Utility $y$-coordinate of `prop1RightPoint pXY`. -/
@[simp] lemma prop1RightPoint_snd [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    (prop1RightPoint pXY).2 = entropy2 (jointSnd pXY) := by rw [prop1RightPoint_def]

/-- Full-data achievability of `prop1RightPoint pXY`. -/
lemma isFullAchievable_prop1RightPoint [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    IsFullAchievable pXY (prop1RightPoint pXY) := by
  rw [prop1RightPoint_def]; exact rightmost_isFullAchievable pXY

private abbrev IsBoundedSchemeSet [Fintype X] [Fintype Y]
    (pXY : PMF (X × Y)) (P : Finset (ℝ × ℝ)) : Prop :=
  (∃ pL ∈ P, pL.1 = 0) ∧ prop1RightPoint pXY ∈ P ∧
    ∀ p ∈ P, (0 ≤ p.1 ∧ p.1 ≤ mutualInfo2 pXY) ∧ p.2 ≤ entropy2 (jointSnd pXY)

private lemma isBoundedSchemeSet_min_max [Fintype X] [Fintype Y]
    {pXY : PMF (X × Y)} {P : Finset (ℝ × ℝ)} (hP : IsBoundedSchemeSet pXY P) (hne : P.Nonempty) :
    (P.image Prod.fst).min' (hne.image Prod.fst) = 0 ∧
      (P.image Prod.fst).max' (hne.image Prod.fst) = mutualInfo2 pXY := by
  obtain ⟨pL, hpL, hpL1⟩ := hP.1
  refine ⟨le_antisymm ((Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hpL)).trans_eq hpL1)
    (Finset.le_min' _ _ _ fun x hx ↦ ?_),
    le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_) (prop1RightPoint_fst pXY ▸
      Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.fst hP.2.1))⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx; exact (hP.2.2 p hp).1.1
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx; exact (hP.2.2 p hp).1.2

private lemma isBoundedSchemeSet_monotoneOn [Fintype X] [Fintype Y]
    {pXY : PMF (X × Y)} {P : Finset (ℝ × ℝ)} (hP : IsBoundedSchemeSet pXY P) :
    MonotoneOn (upperConcaveEnvelope P) (Set.Icc 0 (mutualInfo2 pXY)) := by
  obtain ⟨hmin, hmax⟩ := isBoundedSchemeSet_min_max hP ⟨prop1RightPoint pXY, hP.2.1⟩
  have hR' : (mutualInfo2 pXY, entropy2 (jointSnd pXY)) ∈ P := by
    rw [← prop1RightPoint_def]; exact hP.2.1
  have hmono := monotoneOn_upperConcaveEnvelope_of_mem_right pXY hR'
    fun p hp ↦ ⟨(hP.2.2 p hp).1.2, (hP.2.2 p hp).2⟩
  rwa [hmin, hmax] at hmono

private lemma isBoundedSchemeSet_uce_le_of_dom [Fintype X] [Fintype Y]
    {pXY : PMF (X × Y)} {P₁ P₂ : Finset (ℝ × ℝ)}
    (hP₁ : IsBoundedSchemeSet pXY P₁) (hP₂ : IsBoundedSchemeSet pXY P₂)
    (hdom : ∀ p₁ ∈ P₁, ∃ p₂ ∈ P₂, p₁.1 = p₂.1 ∧ p₁.2 ≤ p₂.2)
    {ε : ℝ} (hε : ε ∈ Set.Icc 0 (mutualInfo2 pXY)) :
    upperConcaveEnvelope P₁ ε ≤ upperConcaveEnvelope P₂ ε := by
  have hne₁ : P₁.Nonempty := ⟨prop1RightPoint pXY, hP₁.2.1⟩
  have hne₂ : P₂.Nonempty := ⟨prop1RightPoint pXY, hP₂.2.1⟩
  obtain ⟨hmin₁, hmax₁⟩ := isBoundedSchemeSet_min_max hP₁ hne₁
  obtain ⟨hmin₂, hmax₂⟩ := isBoundedSchemeSet_min_max hP₂ hne₂
  have hset : Set.Icc ((P₁.image Prod.fst).min' (hne₁.image Prod.fst))
      ((P₁.image Prod.fst).max' (hne₁.image Prod.fst)) =
      Set.Icc ((P₂.image Prod.fst).min' (hne₂.image Prod.fst))
        ((P₂.image Prod.fst).max' (hne₂.image Prod.fst)) := by rw [hmin₁, hmax₁, hmin₂, hmax₂]
  have hconc₂ := concaveOn_upperConcaveEnvelope hne₂; rw [← hset] at hconc₂
  refine upperConcaveEnvelope_le_of_concaveOn hne₁ hconc₂ (fun p₁ hp₁ ↦ ?_) (by rwa [hmin₁, hmax₁])
  obtain ⟨p₂, hp₂, h1, h2⟩ := hdom p₁ hp₁
  rw [h1]; exact h2.trans (le_upperConcaveEnvelope_of_mem hp₂)

/-- Achievable point collection $\mathcal{P} = \{P_S \mid 1 \le |S| \le |\mathcal{X}| - 2\} \cup
\{L, R\}$ on the utility-privacy plane. -/
@[nolint defsWithUnderscore]
def prop1Points [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (pXY : PMF (X × Y)) : Finset (ℝ × ℝ) := by
  classical
  exact ((Finset.univ.powerset.filter fun S : Finset X ↦
      1 ≤ S.card ∧ S.card ≤ Fintype.card X - 2).image (prop1Point pXY)) ∪
    {prop1LeftPoint pXY, prop1RightPoint pXY}

/-- Membership characterization for `prop1Points pXY`. -/
@[simp] lemma mem_prop1Points [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (pXY : PMF (X × Y)) (P : ℝ × ℝ) :
    P ∈ prop1Points pXY ↔ P = prop1LeftPoint pXY ∨ P = prop1RightPoint pXY ∨
      ∃ S : Finset X, (1 ≤ S.card ∧ S.card ≤ Fintype.card X - 2) ∧ prop1Point pXY S = P := by
  classical unfold prop1Points
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset,
    Finset.subset_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  rw [or_comm, or_assoc]

/-- Nonemptiness of `prop1Points pXY`. -/
lemma prop1Points_nonempty [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (pXY : PMF (X × Y)) : (prop1Points pXY).Nonempty :=
  ⟨prop1RightPoint pXY, by simp⟩

private lemma isBoundedSchemeSet_prop1Points [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (pXY : PMF (X × Y)) :
    IsBoundedSchemeSet pXY (prop1Points pXY) := by
  refine ⟨⟨prop1LeftPoint pXY, by simp, prop1LeftPoint_fst pXY⟩, by simp, fun P hP ↦ ?_⟩
  rcases (mem_prop1Points pXY P).1 hP with rfl | rfl | ⟨S, _, rfl⟩
  · refine ⟨⟨le_rfl, mutualInfo2_nonneg pXY⟩, ?_⟩; rw [prop1LeftPoint_snd]
    exact (mutualInfo2_le_entropy_left _).trans_eq (congrArg entropy2 (jointFst_fullYU _ _))
  · exact ⟨⟨mutualInfo2_nonneg pXY, le_rfl⟩, le_rfl⟩
  · rw [prop1Point_fst, prop1Point_snd]
    refine ⟨⟨sub_nonneg.mpr (mutualInfo2_subsetZY_le pXY S), ?_⟩,
      (mutualInfo2_le_entropy_left _).trans_eq (congrArg entropy2 (jointFst_fullYU _ _))⟩
    linarith [mutualInfo2_nonneg (subsetZY pXY S)]

/-- Achievability, monotonicity, and full-observation trade-off lower bound for the upper concave
envelope of `prop1Points pXY` across $\epsilon \in [0, I(X; Y)]$. -/
theorem prop1_achievable [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (pXY : PMF (X × Y)) :
    (∀ P ∈ prop1Points pXY, IsFullAchievable pXY P) ∧
      (∀ ε ∈ Set.Icc 0 (mutualInfo2 pXY),
        IsFullAchievable pXY (ε, upperConcaveEnvelope (prop1Points pXY) ε) ∧
          upperConcaveEnvelope (prop1Points pXY) ε ≤ fullTradeoff pXY ε) ∧
      MonotoneOn (upperConcaveEnvelope (prop1Points pXY)) (Set.Icc 0 (mutualInfo2 pXY)) := by
  have hach : ∀ P ∈ prop1Points pXY, IsFullAchievable pXY P := by
    intro P hP; rcases (mem_prop1Points pXY P).1 hP with rfl | rfl | ⟨S, _, rfl⟩
    · exact isFullAchievable_prop1LeftPoint pXY
    · exact isFullAchievable_prop1RightPoint pXY
    · exact isFullAchievable_prop1Point pXY S
  have hb := isBoundedSchemeSet_prop1Points pXY
  obtain ⟨hmin, hmax⟩ := isBoundedSchemeSet_min_max hb (prop1Points_nonempty pXY)
  exact ⟨hach, fun ε hε ↦ upperConcaveEnvelope_fullAchievable pXY (prop1Points_nonempty pXY) hach
    (by rwa [hmin, hmax]), isBoundedSchemeSet_monotoneOn hb⟩

end Prop1Envelope

/-! ### Secant-Slope Upper Bound and Greedy Subset Scheme (`Eqs. (61)-(63)`, `Algorithm 2`) -/

section GreedySlopeScheme

variable {X Y : Type*}

/-- Secant slope $m_S = (H(Y) - I(Y; U)) / (I(X; Y) - I(X; U))$ from $R$ to $P_S$. -/
@[nolint defsWithUnderscore]
def prop1Slope [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (pXY : PMF (X × Y)) (S : Finset X) : ℝ :=
  (entropy2 (jointSnd pXY) - (prop1Point pXY S).2) / (mutualInfo2 pXY - (prop1Point pXY S).1)

/-- Definitional unfolding of `prop1Slope`. -/
lemma prop1Slope_def [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (pXY : PMF (X × Y)) (S : Finset X) :
    prop1Slope pXY S = (entropy2 (jointSnd pXY) - (prop1Point pXY S).2) /
      (mutualInfo2 pXY - (prop1Point pXY S).1) := by unfold prop1Slope; rfl

/-- Pre-algorithm upper bound $f(p_{XY}, S)$ in `WithTop ℝ` on the secant slope from $R$ to $P_S$,
returning $\top$ ($+\infty$) when $I(Z_S; Y) = 0$ so non-informative subsets are never selected
ahead of positive-$I(Z_S; Y)$ subsets in `alg2Subset`. -/
@[nolint defsWithUnderscore]
def prop1SlopeBound [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) (S : Finset X) : WithTop ℝ :=
  let pZY := subsetZY pXY S
  if mutualInfo2 pZY = 0 then ⊤
  else ↑(min (entropy2 (jointSnd pXY))
    ((1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun z : Option S ↦ condProbYX pZY y z) *
      min (entropy2 (jointFst pZY)) (log2 (Fintype.card Y : ℝ))) / mutualInfo2 pZY)

/-- Definitional unfolding of `prop1SlopeBound`. -/
lemma prop1SlopeBound_def [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) (S : Finset X) :
    prop1SlopeBound pXY S =
      if mutualInfo2 (subsetZY pXY S) = 0 then ⊤
      else ↑(min (entropy2 (jointSnd pXY))
        ((1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty
            fun z : Option S ↦ condProbYX (subsetZY pXY S) y z) *
          min (entropy2 (jointFst (subsetZY pXY S))) (log2 (Fintype.card Y : ℝ))) /
        mutualInfo2 (subsetZY pXY S)) := by unfold prop1SlopeBound; rfl

/-- Degenerate value `prop1SlopeBound pXY S = ⊤` when $I(Z_S; Y) = 0$. -/
lemma prop1SlopeBound_eq_top [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) (S : Finset X) (hzero : mutualInfo2 (subsetZY pXY S) = 0) :
    prop1SlopeBound pXY S = ⊤ := by
  rw [prop1SlopeBound_def, ite_eq_left hzero]

/-- Finite value of `prop1SlopeBound` when $I(Z_S; Y) > 0$. -/
lemma prop1SlopeBound_of_pos [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) (S : Finset X) (hpos : 0 < mutualInfo2 (subsetZY pXY S)) :
    prop1SlopeBound pXY S = ↑(min (entropy2 (jointSnd pXY))
      ((1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty
          fun z : Option S ↦ condProbYX (subsetZY pXY S) y z) *
        min (entropy2 (jointFst (subsetZY pXY S))) (log2 (Fintype.card Y : ℝ))) /
      mutualInfo2 (subsetZY pXY S)) := by
  rw [prop1SlopeBound_def, ite_eq_right hpos.ne']

/-- Secant slope identity $m_S = (H(Y) - I(Y; U)) / I(Z; Y)$ and upper bound
$m_S \le f(p_{XY}, S)$ whenever $I(Z; Y) > 0$. -/
theorem prop1Slope_eq_and_le [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (pXY : PMF (X × Y)) (S : Finset X)
    (hpos : 0 < mutualInfo2 (subsetZY pXY S)) :
    prop1Slope pXY S =
        (entropy2 (jointSnd pXY) - (prop1Point pXY S).2) / mutualInfo2 (subsetZY pXY S) ∧
      (prop1Slope pXY S : WithTop ℝ) ≤ prop1SlopeBound pXY S := by
  have heq : prop1Slope pXY S =
      (entropy2 (jointSnd pXY) - (prop1Point pXY S).2) / mutualInfo2 (subsetZY pXY S) := by
    rw [prop1Slope_def, prop1Point_fst]; congr 1; ring
  refine ⟨heq, ?_⟩; rw [heq, prop1SlopeBound_of_pos pXY S hpos, WithTop.coe_le_coe]
  refine div_le_div_of_nonneg_right (le_min ?_ ?_) hpos.le
  · rw [prop1Point_snd]; linarith [mutualInfo2_nonneg (fullYU pXY (prop1SubChannel pXY S))]
  · have hge := mutualInfo2_fullYU_prop1SubChannel_ge pXY S; dsimp only at hge; rw [prop1Point_snd]
    linarith [le_posPart (entropy2 (jointSnd pXY) -
      (1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty
          fun z : Option S ↦ condProbYX (subsetZY pXY S) y z) *
        min (entropy2 (jointFst (subsetZY pXY S))) (log2 (Fintype.card Y : ℝ)))]

/-- Greedy nested subset sequence $\mathcal{X}_k \subseteq \mathcal{X}$ starting at $\emptyset$ and
adjoining $x \notin \mathcal{X}_{k-1}$ minimizing `prop1SlopeBound pXY (insert x prev)`. -/
@[nolint defsWithUnderscore]
def alg2Subset [Fintype X] [DecidableEq X] [Fintype Y] (pXY : PMF (X × Y)) : ℕ → Finset X
  | 0 => ∅
  | k + 1 =>
      let prev := alg2Subset pXY k
      if hne : (Finset.univ \ prev).Nonempty then
        insert (Finset.exists_min_image (Finset.univ \ prev)
          (fun x ↦ prop1SlopeBound pXY (insert x prev)) hne).choose prev
      else prev

/-- Initial empty greedy subset $\mathcal{X}_0 = \emptyset$. -/
@[simp] lemma alg2Subset_zero [Fintype X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) : alg2Subset pXY 0 = ∅ := by unfold alg2Subset; rfl

/-- Stepwise inclusion $\mathcal{X}_k \subseteq \mathcal{X}_{k+1}$ of the greedy subsets. -/
lemma alg2Subset_subset_succ [Fintype X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) (k : ℕ) : alg2Subset pXY k ⊆ alg2Subset pXY (k + 1) := by
  rw [alg2Subset]; split_ifs <;> [exact Finset.subset_insert _ _; exact Finset.Subset.refl _]

/-- Monotonicity $\mathcal{X}_j \subseteq \mathcal{X}_k$ for $j \le k$. -/
lemma alg2Subset_mono [Fintype X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) : Monotone (alg2Subset pXY) :=
  monotone_nat_of_le_succ (alg2Subset_subset_succ pXY)

/-- Exact cardinality $|\mathcal{X}_k| = k$ for all $k \le |\mathcal{X}|$. -/
lemma alg2Subset_card [Fintype X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) {k : ℕ} (hk : k ≤ Fintype.card X) : (alg2Subset pXY k).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    have hne : (Finset.univ \ alg2Subset pXY k).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hprev]; omega)
    rw [alg2Subset, dite_eq_left hne]
    have hmem := (Finset.exists_min_image (Finset.univ \ alg2Subset pXY k)
      (fun x ↦ prop1SlopeBound pXY (insert x (alg2Subset pXY k))) hne).choose_spec.1
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hmem).2, hprev]

/-- Stepwise greedy optimality of `alg2Subset` for $k < |\mathcal{X}|$. -/
lemma alg2Subset_min_slopeBound [Fintype X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) {k : ℕ} (hk : k < Fintype.card X) :
    ∃ x₀ ∉ alg2Subset pXY k, alg2Subset pXY (k + 1) = insert x₀ (alg2Subset pXY k) ∧
      ∀ x ∉ alg2Subset pXY k, prop1SlopeBound pXY (alg2Subset pXY (k + 1)) ≤
        prop1SlopeBound pXY (insert x (alg2Subset pXY k)) := by
  have hprev := alg2Subset_card pXY hk.le
  have hne : (Finset.univ \ alg2Subset pXY k).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hprev]; omega)
  let ex := Finset.exists_min_image (Finset.univ \ alg2Subset pXY k)
    (fun x ↦ prop1SlopeBound pXY (insert x (alg2Subset pXY k))) hne
  have hstep : alg2Subset pXY (k + 1) = insert ex.choose (alg2Subset pXY k) := by
    rw [alg2Subset, dite_eq_left hne]
  exact ⟨ex.choose, (Finset.mem_sdiff.1 ex.choose_spec.1).2, hstep, fun x hx ↦
    hstep.symm ▸ ex.choose_spec.2 x (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx⟩)⟩

/-- Active iteration indices $k \in \{1, \dots, |\mathcal{X}| - 2\}$ with
$I(Z_{k-1}; Y) \ne I(X; Y)$. -/
@[nolint defsWithUnderscore]
def alg2ActiveIndices [Fintype X] [DecidableEq X] [Fintype Y] (pXY : PMF (X × Y)) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (Fintype.card X - 2)).filter fun k ↦
    mutualInfo2 (subsetZY pXY (alg2Subset pXY (k - 1))) ≠ mutualInfo2 pXY

/-- Membership characterization for `alg2ActiveIndices pXY`. -/
@[simp] lemma mem_alg2ActiveIndices [Fintype X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) (k : ℕ) :
    k ∈ alg2ActiveIndices pXY ↔ (1 ≤ k ∧ k ≤ Fintype.card X - 2) ∧
      mutualInfo2 (subsetZY pXY (alg2Subset pXY (k - 1))) ≠ mutualInfo2 pXY := by
  classical unfold alg2ActiveIndices; simp [Finset.mem_Icc]

/-- Equivalence of $I(Z_{k-1}; Y) \ne I(X; Y)$ and $\forall j < k,\, I(Z_j; Y) \ne I(X; Y)$. -/
lemma alg2ActiveIndices_while_iff [Fintype X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card X - 2) :
    k ∈ alg2ActiveIndices pXY ↔
      ∀ j < k, mutualInfo2 (subsetZY pXY (alg2Subset pXY j)) ≠ mutualInfo2 pXY := by
  rw [mem_alg2ActiveIndices, and_iff_right ⟨hk1, hk2⟩]
  refine ⟨fun hne j hj heq ↦ hne ?_, fun hall ↦ hall (k - 1) (by omega)⟩
  have hmono := mutualInfo2_subsetZY_mono pXY (alg2Subset_mono pXY (show j ≤ k - 1 by omega))
  exact le_antisymm (mutualInfo2_subsetZY_le pXY _) (heq ▸ hmono)

/-- Simplified achievable point collection along `alg2Subset` together with $L$ and $R$. -/
@[nolint defsWithUnderscore]
def alg2Points [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (pXY : PMF (X × Y)) : Finset (ℝ × ℝ) := by
  classical
  exact ((alg2ActiveIndices pXY).image fun k ↦ prop1Point pXY (alg2Subset pXY k)) ∪
    {prop1LeftPoint pXY, prop1RightPoint pXY}

/-- Membership characterization for `alg2Points pXY`. -/
@[simp] lemma mem_alg2Points [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (pXY : PMF (X × Y)) (P : ℝ × ℝ) :
    P ∈ alg2Points pXY ↔ P = prop1LeftPoint pXY ∨ P = prop1RightPoint pXY ∨
      ∃ k ∈ alg2ActiveIndices pXY, prop1Point pXY (alg2Subset pXY k) = P := by
  classical unfold alg2Points
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  rw [or_comm, or_assoc]

/-- Inclusion of `alg2Points pXY` in `prop1Points pXY`. -/
lemma alg2Points_subset_prop1Points [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (pXY : PMF (X × Y)) :
    alg2Points pXY ⊆ prop1Points pXY := by
  intro P hP; rcases (mem_alg2Points pXY P).1 hP with rfl | rfl | ⟨k, hk, rfl⟩
  · simp
  · simp
  · obtain ⟨⟨hk1, hk2⟩, _⟩ := (mem_alg2ActiveIndices pXY k).1 hk
    have hcard := alg2Subset_card pXY (k := k) (by omega)
    exact (mem_prop1Points pXY _).2 (Or.inr (Or.inr ⟨alg2Subset pXY k, ⟨by omega, by omega⟩, rfl⟩))

private lemma isBoundedSchemeSet_alg2Points [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (pXY : PMF (X × Y)) :
    IsBoundedSchemeSet pXY (alg2Points pXY) :=
  ⟨⟨prop1LeftPoint pXY, by simp, prop1LeftPoint_fst pXY⟩, by simp, fun P hP ↦
    (isBoundedSchemeSet_prop1Points pXY).2.2 P (alg2Points_subset_prop1Points pXY hP)⟩

/-- Achievability, envelope comparison, monotonicity, and full-observation trade-off lower bound
for `alg2Points pXY` across $\epsilon \in [0, I(X; Y)]$. -/
theorem alg2_achievable [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (pXY : PMF (X × Y)) :
    (∀ P ∈ alg2Points pXY, IsFullAchievable pXY P) ∧
      (∀ ε ∈ Set.Icc 0 (mutualInfo2 pXY),
        IsFullAchievable pXY (ε, upperConcaveEnvelope (alg2Points pXY) ε) ∧
          upperConcaveEnvelope (alg2Points pXY) ε ≤
            upperConcaveEnvelope (prop1Points pXY) ε ∧
          upperConcaveEnvelope (alg2Points pXY) ε ≤ fullTradeoff pXY ε) ∧
      MonotoneOn (upperConcaveEnvelope (alg2Points pXY)) (Set.Icc 0 (mutualInfo2 pXY)) := by
  have hsub := alg2Points_subset_prop1Points pXY
  have hach : ∀ P ∈ alg2Points pXY, IsFullAchievable pXY P :=
    fun P hP ↦ (prop1_achievable pXY).1 P (hsub hP)
  have hb := isBoundedSchemeSet_alg2Points pXY
  obtain ⟨hmin, hmax⟩ := isBoundedSchemeSet_min_max hb ⟨prop1RightPoint pXY, hb.2.1⟩
  refine ⟨hach, fun ε hε ↦ ?_, isBoundedSchemeSet_monotoneOn hb⟩
  obtain ⟨hach_ε, hle_G⟩ := upperConcaveEnvelope_fullAchievable pXY
    ⟨prop1RightPoint pXY, hb.2.1⟩ hach (by rwa [hmin, hmax])
  exact ⟨hach_ε, isBoundedSchemeSet_uce_le_of_dom hb (isBoundedSchemeSet_prop1Points pXY)
    (fun P hP ↦ ⟨P, hsub hP, rfl, le_rfl⟩) hε, hle_G⟩

end GreedySlopeScheme

/-! ### Non-Algorithmic Point Sets and Literal $x$-Coordinate Counterexample (`Remark 6`) -/

section NonAlgorithmicRemark6

variable {X Y : Type*}

/-- Closed-form non-algorithmic point $\tilde{P}_S$ with $x$-coordinate $I(X; Y) - I(Z; Y)$ and
$y$-coordinate given by the zero-leakage utility lower bound on $(Z, Y)$. -/
@[nolint defsWithUnderscore]
def nonAlgPoint [Fintype X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) (S : Finset X) : ℝ × ℝ :=
  let pZY := subsetZY pXY S
  (mutualInfo2 pXY - mutualInfo2 pZY, posPart (entropy2 (jointSnd pXY) -
    (1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun z : Option S ↦ condProbYX pZY y z) *
      min (entropy2 (jointFst pZY)) (log2 (Fintype.card Y : ℝ))))

/-- Definitional unfolding of `nonAlgPoint`. -/
lemma nonAlgPoint_def [Fintype X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) (S : Finset X) :
    nonAlgPoint pXY S = (mutualInfo2 pXY - mutualInfo2 (subsetZY pXY S),
      posPart (entropy2 (jointSnd pXY) -
        (1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty
            fun z : Option S ↦ condProbYX (subsetZY pXY S) y z) *
          min (entropy2 (jointFst (subsetZY pXY S))) (log2 (Fintype.card Y : ℝ)))) := by
  unfold nonAlgPoint; rfl

/-- Pointwise comparison between `nonAlgPoint` and `prop1Point`. -/
lemma nonAlgPoint_eq_fst_and_snd_le [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (pXY : PMF (X × Y)) (S : Finset X) :
    (nonAlgPoint pXY S).1 = (prop1Point pXY S).1 ∧
      (nonAlgPoint pXY S).2 ≤ (prop1Point pXY S).2 := by
  rw [nonAlgPoint_def, prop1Point_fst, prop1Point_snd]
  exact ⟨rfl, mutualInfo2_fullYU_prop1SubChannel_ge pXY S⟩

/-- Closed-form non-algorithmic leftmost point $\tilde{L}$ at $\epsilon = 0$. -/
@[nolint defsWithUnderscore]
def nonAlgLeftPoint [Fintype X] [Nonempty X] [Fintype Y] (pXY : PMF (X × Y)) : ℝ × ℝ :=
  (0, posPart (entropy2 (jointSnd pXY) -
    (1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x) *
      min (entropy2 (jointFst pXY)) (log2 (Fintype.card Y : ℝ))))

/-- Definitional unfolding of `nonAlgLeftPoint`. -/
lemma nonAlgLeftPoint_def [Fintype X] [Nonempty X] [Fintype Y] (pXY : PMF (X × Y)) :
    nonAlgLeftPoint pXY = (0, posPart (entropy2 (jointSnd pXY) -
      (1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x) *
        min (entropy2 (jointFst pXY)) (log2 (Fintype.card Y : ℝ)))) := by
  unfold nonAlgLeftPoint; rfl

/-- Pointwise comparison between `nonAlgLeftPoint` and `prop1LeftPoint`. -/
lemma nonAlgLeftPoint_eq_fst_and_snd_le [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (pXY : PMF (X × Y)) :
    (nonAlgLeftPoint pXY).1 = (prop1LeftPoint pXY).1 ∧
      (nonAlgLeftPoint pXY).2 ≤ (prop1LeftPoint pXY).2 := by
  rw [nonAlgLeftPoint_def, prop1LeftPoint_fst, prop1LeftPoint_snd]
  exact ⟨rfl, alg1Channel_utility_ge_closedForm pXY⟩

/-- Non-algorithmic point collection $\tilde{\mathcal{P}} = \{\tilde{P}_S \mid 1 \le |S| \le
|\mathcal{X}| - 2\} \cup \{\tilde{L}, R\}$. -/
@[nolint defsWithUnderscore]
def nonAlgPoints [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) : Finset (ℝ × ℝ) := by
  classical
  exact ((Finset.univ.powerset.filter fun S : Finset X ↦
      1 ≤ S.card ∧ S.card ≤ Fintype.card X - 2).image (nonAlgPoint pXY)) ∪
    {nonAlgLeftPoint pXY, prop1RightPoint pXY}

/-- Membership characterization for `nonAlgPoints pXY`. -/
@[simp] lemma mem_nonAlgPoints [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) (P : ℝ × ℝ) :
    P ∈ nonAlgPoints pXY ↔ P = nonAlgLeftPoint pXY ∨ P = prop1RightPoint pXY ∨
      ∃ S : Finset X, (1 ≤ S.card ∧ S.card ≤ Fintype.card X - 2) ∧ nonAlgPoint pXY S = P := by
  classical unfold nonAlgPoints
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset,
    Finset.subset_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  rw [or_comm, or_assoc]

/-- Non-algorithmic greedy point collection obtained along `alg2Subset`. -/
@[nolint defsWithUnderscore]
def alg2NonAlgPoints [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) : Finset (ℝ × ℝ) := by
  classical
  exact ((alg2ActiveIndices pXY).image fun k ↦ nonAlgPoint pXY (alg2Subset pXY k)) ∪
    {nonAlgLeftPoint pXY, prop1RightPoint pXY}

/-- Membership characterization for `alg2NonAlgPoints pXY`. -/
@[simp] lemma mem_alg2NonAlgPoints [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) (P : ℝ × ℝ) :
    P ∈ alg2NonAlgPoints pXY ↔ P = nonAlgLeftPoint pXY ∨ P = prop1RightPoint pXY ∨
      ∃ k ∈ alg2ActiveIndices pXY, nonAlgPoint pXY (alg2Subset pXY k) = P := by
  classical unfold alg2NonAlgPoints
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  rw [or_comm, or_assoc]

/-- Inclusion of `alg2NonAlgPoints pXY` in `nonAlgPoints pXY`. -/
lemma alg2NonAlgPoints_subset_nonAlgPoints [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) : alg2NonAlgPoints pXY ⊆ nonAlgPoints pXY := by
  intro P hP; rcases (mem_alg2NonAlgPoints pXY P).1 hP with rfl | rfl | ⟨k, hk, rfl⟩
  · simp
  · simp
  · obtain ⟨⟨hk1, hk2⟩, _⟩ := (mem_alg2ActiveIndices pXY k).1 hk
    have hcard := alg2Subset_card pXY (k := k) (by omega)
    exact (mem_nonAlgPoints pXY _).2 (Or.inr (Or.inr ⟨alg2Subset pXY k, ⟨by omega, by omega⟩, rfl⟩))

private lemma nonAlgPoints_dom_prop1Points [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (pXY : PMF (X × Y)) {P : ℝ × ℝ}
    (hP : P ∈ nonAlgPoints pXY) : ∃ Q ∈ prop1Points pXY, P.1 = Q.1 ∧ P.2 ≤ Q.2 := by
  rcases (mem_nonAlgPoints pXY P).1 hP with rfl | rfl | ⟨S, hS, rfl⟩
  · exact ⟨prop1LeftPoint pXY, by simp, nonAlgLeftPoint_eq_fst_and_snd_le pXY⟩
  · exact ⟨prop1RightPoint pXY, by simp, rfl, le_rfl⟩
  · exact ⟨prop1Point pXY S, (mem_prop1Points pXY _).2 (Or.inr (Or.inr ⟨S, hS, rfl⟩)),
      nonAlgPoint_eq_fst_and_snd_le pXY S⟩

private lemma isBoundedSchemeSet_nonAlgPoints [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] (pXY : PMF (X × Y)) :
    IsBoundedSchemeSet pXY (nonAlgPoints pXY) := by
  classical
  refine ⟨⟨nonAlgLeftPoint pXY, by simp, by rw [nonAlgLeftPoint_def]⟩, by simp, fun P hP ↦ ?_⟩
  obtain ⟨Q, hQ, h1, h2⟩ := nonAlgPoints_dom_prop1Points pXY hP
  have hbQ := (isBoundedSchemeSet_prop1Points pXY).2.2 Q hQ
  exact ⟨h1 ▸ hbQ.1, h2.trans hbQ.2⟩

/-- Non-algorithmic lower bound on $G_\epsilon(X, Y)$ via `nonAlgPoints pXY`, together with
envelope comparison against `prop1Points pXY` and monotonicity on $[0, I(X; Y)]$. -/
theorem nonAlgPoints_le_fullTradeoff [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (pXY : PMF (X × Y)) :
    (∀ ε ∈ Set.Icc 0 (mutualInfo2 pXY),
      upperConcaveEnvelope (nonAlgPoints pXY) ε ≤
        upperConcaveEnvelope (prop1Points pXY) ε ∧
      upperConcaveEnvelope (nonAlgPoints pXY) ε ≤ fullTradeoff pXY ε) ∧
      MonotoneOn (upperConcaveEnvelope (nonAlgPoints pXY)) (Set.Icc 0 (mutualInfo2 pXY)) := by
  have hb := isBoundedSchemeSet_nonAlgPoints pXY
  refine ⟨fun ε hε ↦ ?_, isBoundedSchemeSet_monotoneOn hb⟩
  have hle := isBoundedSchemeSet_uce_le_of_dom hb (isBoundedSchemeSet_prop1Points pXY)
    (fun _ hP ↦ nonAlgPoints_dom_prop1Points pXY hP) hε
  exact ⟨hle, hle.trans ((prop1_achievable pXY).2.1 ε hε).2⟩

/-- Non-algorithmic lower bound on $G_\epsilon(X, Y)$ via `alg2NonAlgPoints pXY` across
$\epsilon \in [0, I(X; Y)]$. -/
theorem alg2NonAlgPoints_le_fullTradeoff [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (pXY : PMF (X × Y)) :
    (∀ ε ∈ Set.Icc 0 (mutualInfo2 pXY),
      upperConcaveEnvelope (alg2NonAlgPoints pXY) ε ≤
        upperConcaveEnvelope (alg2Points pXY) ε ∧
      upperConcaveEnvelope (alg2NonAlgPoints pXY) ε ≤
        upperConcaveEnvelope (nonAlgPoints pXY) ε ∧
      upperConcaveEnvelope (alg2NonAlgPoints pXY) ε ≤ fullTradeoff pXY ε) ∧
      MonotoneOn (upperConcaveEnvelope (alg2NonAlgPoints pXY)) (Set.Icc 0 (mutualInfo2 pXY)) := by
  have hsub := alg2NonAlgPoints_subset_nonAlgPoints pXY
  have hb_non := isBoundedSchemeSet_nonAlgPoints pXY
  have hb : IsBoundedSchemeSet pXY (alg2NonAlgPoints pXY) :=
    ⟨⟨nonAlgLeftPoint pXY, by simp, by rw [nonAlgLeftPoint_def]⟩, by simp,
      fun P hP ↦ hb_non.2.2 P (hsub hP)⟩
  refine ⟨fun ε hε ↦ ?_, isBoundedSchemeSet_monotoneOn hb⟩
  have hle_alg2 := isBoundedSchemeSet_uce_le_of_dom hb (isBoundedSchemeSet_alg2Points pXY)
    (fun P hP ↦ by
      rcases (mem_alg2NonAlgPoints pXY P).1 hP with rfl | rfl | ⟨k, hk, rfl⟩
      · exact ⟨prop1LeftPoint pXY, by simp, nonAlgLeftPoint_eq_fst_and_snd_le pXY⟩
      · exact ⟨prop1RightPoint pXY, by simp, rfl, le_rfl⟩
      · exact ⟨prop1Point pXY (alg2Subset pXY k),
          (mem_alg2Points pXY _).2 (Or.inr (Or.inr ⟨k, hk, rfl⟩)),
          nonAlgPoint_eq_fst_and_snd_le pXY (alg2Subset pXY k)⟩) hε
  exact ⟨hle_alg2, isBoundedSchemeSet_uce_le_of_dom hb hb_non
    (fun P hP ↦ ⟨P, hsub hP, rfl, le_rfl⟩) hε,
    hle_alg2.trans ((alg2_achievable pXY).2.1 ε hε).2.2⟩

/-- Concrete joint distribution on `Fin 3 × Fin 2` with uniform $X \in \{0, 1, 2\}$ and
deterministic $Y = \mathbf{1}_{\{X = 2\}}$, refuting the literal $x$-coordinate
$I(X; Y) - I(X; Z)$ in the non-algorithmic point formula. -/
@[nolint defsWithUnderscore]
def rem6CounterJoint : PMF (Fin 3 × Fin 2) :=
  pmfOfReal (fun p ↦ if p = (0, 0) ∨ p = (1, 0) ∨ p = (2, 1) then (1 / 3 : ℝ) else 0)
    (fun p ↦ by split_ifs <;> norm_num)
    (by rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_three, Fin.sum_univ_two]; norm_num)

private lemma pmfReal_rem6CounterJoint (p : Fin 3 × Fin 2) :
    pmfReal rem6CounterJoint p =
      if p = (0, 0) ∨ p = (1, 0) ∨ p = (2, 1) then (1 / 3 : ℝ) else 0 := by
  unfold rem6CounterJoint; exact pmfReal_pmfOfReal _ _ _ p

private lemma pmfReal_jointFst_rem6CounterJoint (x : Fin 3) :
    pmfReal (jointFst rem6CounterJoint) x = 1 / 3 := by
  rw [pmfReal_jointFst, Fin.sum_univ_two, pmfReal_rem6CounterJoint, pmfReal_rem6CounterJoint]
  fin_cases x <;> norm_num

private lemma pmfReal_jointSnd_rem6CounterJoint :
    pmfReal (jointSnd rem6CounterJoint) 0 = 2 / 3 ∧
      pmfReal (jointSnd rem6CounterJoint) 1 = 1 / 3 :=
  ⟨by rw [pmfReal_jointSnd, Fin.sum_univ_three]; simp [pmfReal_rem6CounterJoint]; norm_num,
    by rw [pmfReal_jointSnd, Fin.sum_univ_three]; simp [pmfReal_rem6CounterJoint]⟩

private lemma condEntropy2_swap_rem6CounterJoint :
    condEntropy2 (rem6CounterJoint.map Prod.swap) = 0 := by
  rw [condEntropy2_eq_zero_iff]; intro x _
  refine ⟨if x = 2 then 1 else 0, (ENNReal.toReal_eq_toReal_iff'
    ((rem6CounterJoint.map Prod.swap).apply_ne_top _)
    ((jointSnd (rem6CounterJoint.map Prod.swap)).apply_ne_top _)).1 ?_⟩
  rw [← pmfReal_def, ← pmfReal_def, jointSnd_map_swap, pmfReal_jointFst_rem6CounterJoint]
  have hswap : rem6CounterJoint.map Prod.swap =
      rem6CounterJoint.map (Equiv.prodComm (Fin 3) (Fin 2)) := rfl
  rw [hswap, pmfReal_map_equiv]
  fin_cases x <;> simp [pmfReal_rem6CounterJoint]

/-- Counterexample showing that replacing $I(Z; Y)$ by the literal expression $I(X; Z)$ in the
non-algorithmic point formula shifts $\tilde{P}_{\{0\}}$ to $x = 0$ with strictly positive utility
$\frac{1}{2} H_b(1/3) > 0 = G_0(X, Y)$, violating $\mathrm{uce}_{[\tilde{\mathcal{P}}]}(0) \le
G_0(X, Y)$ under strictly positive marginals and $|\mathcal{X}'| = 1 = |\mathcal{X}| - 2$. -/
theorem remark6_literal_x_counterexample :
    let S : Finset (Fin 3) := {0}
    let pXZ : PMF (Fin 3 × Option S) := rem6CounterJoint.map fun p ↦ (p.1, subsetProj S p.1)
    let xLit : ℝ := mutualInfo2 rem6CounterJoint - mutualInfo2 pXZ
    let yLit : ℝ := (nonAlgPoint rem6CounterJoint S).2
    let P_lit : Finset (ℝ × ℝ) := by
      classical
      exact {(xLit, yLit), nonAlgLeftPoint rem6CounterJoint, prop1RightPoint rem6CounterJoint}
    (∀ x : Fin 3, 0 < pmfReal (jointFst rem6CounterJoint) x) ∧
      (∀ y : Fin 2, 0 < pmfReal (jointSnd rem6CounterJoint) y) ∧
      S.card = 1 ∧ S.card = Fintype.card (Fin 3) - 2 ∧
      fullTradeoff rem6CounterJoint 0 = 0 ∧ xLit = 0 ∧
      yLit = (1 / 2 : ℝ) * binEntropy2 (1 / 3 : ℝ) ∧ 0 < yLit ∧
      fullTradeoff rem6CounterJoint 0 < upperConcaveEnvelope P_lit 0 := by
  intro S pXZ xLit yLit P_lit
  have hx_pos : ∀ x : Fin 3, 0 < pmfReal (jointFst rem6CounterJoint) x := fun x ↦ by
    rw [pmfReal_jointFst_rem6CounterJoint]; norm_num
  have hy_pos : ∀ y : Fin 2, 0 < pmfReal (jointSnd rem6CounterJoint) y := fun y ↦ by
    obtain ⟨h0, h1⟩ := pmfReal_jointSnd_rem6CounterJoint; fin_cases y <;> simp [h0, h1]
  have hG0 : fullTradeoff rem6CounterJoint 0 = 0 := le_antisymm
    (by simpa [condEntropy2_swap_rem6CounterJoint] using
      fullTradeoff_le_add_condEntropy rem6CounterJoint le_rfl) (fullTradeoff_nonneg _ 0)
  have hHY : entropy2 (jointSnd rem6CounterJoint) = binEntropy2 (1 / 3 : ℝ) := by
    rw [entropy2_fin2, pmfReal_jointSnd_rem6CounterJoint.1,
      show (2 / 3 : ℝ) = 1 - 1 / 3 by norm_num, binEntropy2_one_sub]
  have hIXY : mutualInfo2 rem6CounterJoint = binEntropy2 (1 / 3 : ℝ) := by
    rw [mutualInfo2_eq_snd_sub_condEntropy_swap, condEntropy2_swap_rem6CounterJoint, sub_zero, hHY]
  let z₀ : S := ⟨0, Finset.mem_singleton_self 0⟩
  have hopt_mem : ∀ z : Option S, z = none ∨ z = some z₀ := by
    rintro (_ | ⟨x, hx⟩); · exact Or.inl rfl
    · right; cases Finset.mem_singleton.1 hx; rfl
  have hHZ : entropy2 (jointFst (subsetZY rem6CounterJoint S)) = binEntropy2 (1 / 3 : ℝ) := by
    let e : Option S ≃ Fin 2 := ⟨fun z ↦ match z with | some _ => 0 | none => 1,
      fun i ↦ if i = 0 then some z₀ else none,
      fun z ↦ by rcases hopt_mem z with rfl | rfl <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
    rw [← entropy2_map_equiv e (jointFst (subsetZY rem6CounterJoint S)), entropy2_fin2,
      pmfReal_map_equiv]
    change binEntropy2 (pmfReal (jointFst (subsetZY rem6CounterJoint S)) (some z₀)) = _
    rw [pmfReal_jointFst_subsetZY_some, pmfReal_jointFst_rem6CounterJoint]
  have hIXZ : mutualInfo2 pXZ = binEntropy2 (1 / 3 : ℝ) := by
    have hsnd_XZ : jointSnd pXZ = jointFst (subsetZY rem6CounterJoint S) := by
      dsimp only [pXZ]; rw [jointSnd_def, jointFst_def, subsetZY_def, PMF.map_comp, PMF.map_comp]
      rfl
    have hfst_XZ : jointFst pXZ = jointFst rem6CounterJoint := by
      dsimp only [pXZ]; rw [jointFst_def, jointFst_def, PMF.map_comp]; rfl
    have hpXZ : pXZ = (jointFst rem6CounterJoint).map fun x ↦ (x, subsetProj S x) := by
      dsimp only [pXZ]; rw [jointFst_def, PMF.map_comp]; rfl
    rw [mutualInfo2_def, hfst_XZ, hsnd_XZ, hpXZ,
      entropy2_map_left_inv _ _ Prod.fst fun _ ↦ rfl, hHZ]; ring
  have hxLit : xLit = 0 := by dsimp only [xLit]; rw [hIXY, hIXZ, sub_self]
  have hinf0 : (Finset.univ.inf' Finset.univ_nonempty
      fun z : Option S ↦ condProbYX (subsetZY rem6CounterJoint S) 0 z) = 1 / 2 := by
    have hc_some : condProbYX (subsetZY rem6CounterJoint S) 0 (some z₀) = 1 := by
      rw [condProbYX_subsetZY_some, condProbYX_apply, pmfReal_rem6CounterJoint,
        pmfReal_jointFst_rem6CounterJoint]; norm_num [z₀]
    have hc_none : condProbYX (subsetZY rem6CounterJoint S) 0 none = 1 / 2 := by
      rw [condProbYX_subsetZY_none, show (Finset.univ : Finset (Fin 3)) \ S = {1, 2} by decide,
        Finset.sum_pair (by decide), Finset.sum_pair (by decide), pmfReal_rem6CounterJoint,
        pmfReal_rem6CounterJoint, pmfReal_jointFst_rem6CounterJoint,
        pmfReal_jointFst_rem6CounterJoint]; norm_num
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ none)).trans_eq hc_none)
      (Finset.le_inf' Finset.univ_nonempty _ fun z _ ↦ ?_)
    rcases hopt_mem z with rfl | rfl <;> linarith
  have hinf1 : (Finset.univ.inf' Finset.univ_nonempty
      fun z : Option S ↦ condProbYX (subsetZY rem6CounterJoint S) 1 z) = 0 := by
    have hc_some : condProbYX (subsetZY rem6CounterJoint S) 1 (some z₀) = 0 := by
      rw [condProbYX_subsetZY_some, condProbYX_apply, pmfReal_rem6CounterJoint,
        pmfReal_jointFst_rem6CounterJoint]; norm_num [z₀]
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (some z₀))).trans_eq hc_some)
      (Finset.le_inf' Finset.univ_nonempty _ fun z _ ↦ condProbYX_nonneg _ _ z)
  have hyLit : yLit = (1 / 2 : ℝ) * binEntropy2 (1 / 3 : ℝ) := by
    dsimp only [yLit]; rw [nonAlgPoint_def]; dsimp only
    rw [hHZ, show log2 (Fintype.card (Fin 2) : ℝ) = 1 by simp, min_eq_left (binEntropy2_le_one _),
      Fin.sum_univ_two, hinf0, hinf1, add_zero, hHY,
      show binEntropy2 (1 / 3 : ℝ) - (1 - 1 / 2) * binEntropy2 (1 / 3 : ℝ) =
        (1 / 2 : ℝ) * binEntropy2 (1 / 3 : ℝ) by ring,
      posPart_of_nonneg (mul_nonneg (by norm_num) (binEntropy2_nonneg (by norm_num) (by norm_num)))]
  have hyLit_pos : 0 < yLit :=
    hyLit.symm ▸ mul_pos (by norm_num) (binEntropy2_pos (by norm_num) (by norm_num))
  have hle_uce := le_upperConcaveEnvelope_of_mem
    (show (xLit, yLit) ∈ P_lit by classical dsimp only [P_lit]; exact Finset.mem_insert_self _ _)
  dsimp only at hle_uce; rw [hxLit] at hle_uce
  exact ⟨hx_pos, hy_pos, by decide, by decide, hG0, hxLit, hyLit, hyLit_pos,
    hG0.symm ▸ hyLit_pos.trans_le hle_uce⟩

end NonAlgorithmicRemark6

end Papers.arxiv_2301_11754
