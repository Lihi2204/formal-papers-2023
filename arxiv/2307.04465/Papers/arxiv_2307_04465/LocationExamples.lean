module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Comăneci, "Tropical convexity in
   location problems", arXiv:2307.04465, https://arxiv.org/abs/2307.04465, DOI:
   https://doi.org/10.1007/s00186-024-00869-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04465.TropicalProjection
public import Papers.arxiv_2307_04465.LocationProblems

/-!
# Tropical Location Examples and Concrete Benchmark Verification

Formalization of Subsection 5.1 (`\label{subsec:examples}`, lines 902–1038) of Andrei Comăneci,
*Tropical convexity in location problems* (`arXiv:2307.04465v1`,
`main.tex`), building on
`Papers.arxiv_2307_04465.LocationProblems`:

1. **Tropical Fermat–Weber and Fréchet mean problems (Example `\label{eg:tropFW+Frechet}`,
   lines 934–942)**: `Papers.arxiv_2307_04465.tropFermatWeberObj`,
   `Papers.arxiv_2307_04465.tropFrechetObj`,
   `Papers.arxiv_2307_04465.exists_mem_maxTropHull_isMinOn_tropFermatWeber`, and
   `Papers.arxiv_2307_04465.exists_mem_maxTropHull_isMinOn_tropFrechet`.
2. **Tropical center and LP formulations (Example `\label{eg:tropCenter}`, lines 944–973)**:
   `Papers.arxiv_2307_04465.tropCenterObj`, `Papers.arxiv_2307_04465.IsTropCenterLPFeasible`,
   `Papers.arxiv_2307_04465.IsEquiTropCenterLPFeasible`,
   `Papers.arxiv_2307_04465.isTropCenterLPFeasible_iff_asymDist_le`,
   `Papers.arxiv_2307_04465.sum_sup'_le_equiTropCenterLP_obj`,
   `Papers.arxiv_2307_04465.eq_projTorusMk_sup'_of_equiTropCenterLP_eq`,
   `Papers.arxiv_2307_04465.isMinOn_tropCenterObj_projTorusMk_sup'`,
   `Papers.arxiv_2307_04465.eq_projTorusMk_sup'_of_isMinOn_tropCenterObj`, and
   `Papers.arxiv_2307_04465.projTorusMk_sup'_mem_maxTropHull`.
3. **Transportation problems and weighted simplex gauges (Example `\label{eg:transport}`,
   lines 975–989)**: `Papers.arxiv_2307_04465.weightedSimplexFWObj`,
   `Papers.arxiv_2307_04465.exists_mem_maxTropHull_isMinOn_weightedSimplexFW`, and
   `Papers.arxiv_2307_04465.isMinOn_weightedSimplexFWObj_smul_iff`.
4. **Locating tropical hyperplanes (lines 991–1002)**: `Papers.arxiv_2307_04465.secondSmallest`,
   `Papers.arxiv_2307_04465.maxHyperplaneDist`,
   `Papers.arxiv_2307_04465.isTriangStarQuasiconvex_maxHyperplaneDist`,
   `Papers.arxiv_2307_04465.maxHyperplaneDist_neg_comm`,
   `Papers.arxiv_2307_04465.maxHyperplaneDist_le_symmDist_of_mem_maxHyperplane`,
   `Papers.arxiv_2307_04465.tropPCAObj`, and `Papers.arxiv_2307_04465.tropLinearRegObj`.
5. **Concrete $3 \times 4$ matrix benchmark (lines 1011–1028)**:
   `Papers.arxiv_2307_04465.exampleVCols` and
   `Papers.arxiv_2307_04465.exampleV_locations_verified`, verifying the tropical center $(1,1,0)$,
   Fréchet minimizer $(1,1,0)$, median $(0,0,0)$, 6 Fermat–Weber hexagon vertices, and tropical
   linear regression ray $(\lambda, \lambda, 0)$ ($\lambda \le 1$).

## Source correspondence

Anchored to `main.tex` (`arXiv:2307.04465v1`, Subsection 5.1
`\label{subsec:examples}`, lines 902–1038):
* Example `\label{eg:tropFW+Frechet}` (lines 934–942): `tropFermatWeberObj`, `tropFrechetObj`,
  `exists_mem_maxTropHull_tropFermatWeber_le`, `exists_mem_maxTropHull_isMinOn_tropFermatWeber`,
  `exists_mem_maxTropHull_tropFrechet_le`, `exists_mem_maxTropHull_isMinOn_tropFrechet`.
* Example `\label{eg:tropCenter}` (lines 944–973): `tropCenterObj`, `IsTropCenterLPFeasible`,
  `IsEquiTropCenterLPFeasible`, `isTropCenterLPFeasible_iff_asymDist_le`,
  `sum_sup'_le_equiTropCenterLP_obj`, `eq_projTorusMk_sup'_of_equiTropCenterLP_eq`,
  `isMinOn_tropCenterObj_projTorusMk_sup'`, `eq_projTorusMk_sup'_of_isMinOn_tropCenterObj`,
  `projTorusMk_sup'_mem_maxTropHull`.
* Example `\label{eg:transport}` (lines 975–989): `weightedSimplexFWObj`,
  `isMinOn_weightedSimplexFWObj_smul_iff`, `exists_mem_maxTropHull_weightedSimplexFW_le`,
  `exists_mem_maxTropHull_isMinOn_weightedSimplexFW`.
* Locating tropical hyperplanes (lines 991–1002): `secondSmallest`, `maxHyperplaneDist`,
  `isTriangStarQuasiconvex_maxHyperplaneDist`, `maxHyperplaneDist_neg_comm`,
  `maxHyperplaneDist_le_symmDist_of_mem_maxHyperplane`, `tropPCAObj`, `tropLinearRegObj`,
  `exists_mem_maxTropHull_isMinOn_tropPCA`, `exists_mem_maxTropHull_isMinOn_tropLinearReg`.
* Concrete $3 \times 4$ matrix `V` (lines 1011–1028): `exampleVCols`,
  `exampleV_locations_verified`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_04465

open PaperLib.Tropical Convex

open scoped ENNReal NNReal

section Examples

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-! #### Example `\label{eg:tropFW+Frechet}`: Tropical Fermat–Weber and Fréchet Problems -/

/-- The tropical Fermat–Weber objective `∑ i, symmDist (v i) x` (Example
`\label{eg:tropFW+Frechet}`). -/
noncomputable def tropFermatWeberObj {m : ℕ} (v : Fin m → ProjTorus ι) (x : ProjTorus ι) : ℝ :=
  ∑ i, symmDist (v i) x

/-- Definitional expansion of `tropFermatWeberObj`. -/
theorem tropFermatWeberObj_def {m : ℕ} (v : Fin m → ProjTorus ι) (x : ProjTorus ι) :
    tropFermatWeberObj v x = ∑ i, symmDist (v i) x := by rfl

/-- The tropical Fréchet mean objective `∑ i, (symmDist (v i) x) ^ 2` (Example
`\label{eg:tropFW+Frechet}`). -/
noncomputable def tropFrechetObj {m : ℕ} (v : Fin m → ProjTorus ι) (x : ProjTorus ι) : ℝ :=
  ∑ i, (symmDist (v i) x) ^ 2

/-- Definitional expansion of `tropFrechetObj`. -/
theorem tropFrechetObj_def {m : ℕ} (v : Fin m → ProjTorus ι) (x : ProjTorus ι) :
    tropFrechetObj v x = ∑ i, (symmDist (v i) x) ^ 2 := by rfl

/-- Every point admits a point in `maxTropHull (Set.range v)` with no larger tropical
Fermat–Weber objective. -/
theorem exists_mem_maxTropHull_tropFermatWeber_le {m : ℕ} [NeZero m]
    (v : Fin m → ProjTorus ι) (x : ProjTorus ι) :
    ∃ xOpt ∈ maxTropHull (Set.range v), tropFermatWeberObj v xOpt ≤ tropFermatWeberObj v x := by
  simpa only [tropFermatWeberObj_def, locationObj_def] using
    exists_mem_maxTropHull_locationObj_le v (fun i ↦ isTriangStarQuasiconvex_symmDist (v i))
      (fun i z ↦ symmDist_nonneg (v i) z) strictMonoOn_sum_orthantNonneg.monotoneOn x

/-- If `tropFermatWeberObj v` attains a global minimum, it attains one inside
`maxTropHull (Set.range v)`. -/
theorem exists_mem_maxTropHull_isMinOn_tropFermatWeber {m : ℕ} [NeZero m]
    (v : Fin m → ProjTorus ι) {x : ProjTorus ι}
    (hx : IsMinOn (tropFermatWeberObj v) Set.univ x) :
    ∃ xOpt ∈ maxTropHull (Set.range v), IsMinOn (tropFermatWeberObj v) Set.univ xOpt := by
  have hx' : IsMinOn (locationObj (fun i ↦ symmDist (v i)) fun z ↦ ∑ i, z i) Set.univ x := by
    simpa only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
      locationObj_def, tropFermatWeberObj_def] using hx
  obtain ⟨xOpt, hxOpt, hmin⟩ :=
    exists_mem_maxTropHull_isMinOn_locationObj v (fun i ↦ isTriangStarQuasiconvex_symmDist (v i))
      (fun i z ↦ symmDist_nonneg (v i) z) strictMonoOn_sum_orthantNonneg.monotoneOn hx'
  refine ⟨xOpt, hxOpt, ?_⟩
  simpa only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
    locationObj_def, tropFermatWeberObj_def] using hmin

/-- Every point admits a point in `maxTropHull (Set.range v)` with no larger tropical Fréchet
objective. -/
theorem exists_mem_maxTropHull_tropFrechet_le {m : ℕ} [NeZero m]
    (v : Fin m → ProjTorus ι) (x : ProjTorus ι) :
    ∃ xOpt ∈ maxTropHull (Set.range v), tropFrechetObj v xOpt ≤ tropFrechetObj v x := by
  have hg : MonotoneOn (fun y : Fin m → ℝ ↦ ∑ i, (y i) ^ 2) (orthantNonneg (Fin m)) := by
    intro a ha b hb hab
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hai : 0 ≤ a i := mem_orthantNonneg_iff.mp ha i
    nlinarith [hab i]
  simpa only [tropFrechetObj_def, locationObj_def] using
    exists_mem_maxTropHull_locationObj_le v
      (f := fun i z ↦ symmDist (v i) z)
      (g := fun y : Fin m → ℝ ↦ ∑ i, (y i) ^ 2)
      (fun i ↦ isTriangStarQuasiconvex_symmDist (v i))
      (fun i z ↦ symmDist_nonneg (v i) z) hg x

/-- If `tropFrechetObj v` attains a global minimum, it attains one inside
`maxTropHull (Set.range v)`. -/
theorem exists_mem_maxTropHull_isMinOn_tropFrechet {m : ℕ} [NeZero m]
    (v : Fin m → ProjTorus ι) {x : ProjTorus ι}
    (hx : IsMinOn (tropFrechetObj v) Set.univ x) :
    ∃ xOpt ∈ maxTropHull (Set.range v), IsMinOn (tropFrechetObj v) Set.univ xOpt := by
  obtain ⟨xOpt, hxOpt_hull, hxOpt_le⟩ := exists_mem_maxTropHull_tropFrechet_le v x
  exact ⟨xOpt, hxOpt_hull, fun z hz ↦ hxOpt_le.trans (hx hz)⟩

/-! #### Example `\label{eg:tropCenter}`: Tropical Center and LP Formulations -/

/-- The tropical center objective `max_i asymDist (v i) x` (Example `\label{eg:tropCenter}`). -/
noncomputable def tropCenterObj {m : ℕ} [NeZero m] (v : Fin m → ProjTorus ι)
    (x : ProjTorus ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ asymDist (v i) x

/-- Definitional expansion of `tropCenterObj`. -/
theorem tropCenterObj_def {m : ℕ} [NeZero m] (v : Fin m → ProjTorus ι) (x : ProjTorus ι) :
    tropCenterObj v x = Finset.univ.sup' Finset.univ_nonempty fun i ↦ asymDist (v i) x := by rfl

/-- Feasibility predicate for linear program `\eqref{lp:trop_center}` (lines 950–956). -/
def IsTropCenterLPFeasible {m : ℕ} (v_lift : Fin m → ι → ℝ) (t : ℝ) (x : ι → ℝ) : Prop :=
  (∀ (i : Fin m) (j : ι), v_lift i j - x j ≤ t) ∧ ∑ j, x j = 0

/-- Feasibility predicate for the equivalent linear program `\eqref{lp:equi_trop_center}`
(lines 959–964). -/
def IsEquiTropCenterLPFeasible {m : ℕ} (v_lift : Fin m → ι → ℝ) (t : ℝ) (x : ι → ℝ) : Prop :=
  ∀ (i : Fin m) (j : ι), v_lift i j - x j ≤ t

/-- Equivalence between feasibility of `\eqref{lp:trop_center}` and the sublevel inequality
`asymDist (projTorusMk (v_lift i)) (projTorusMk x) ≤ (Fintype.card ι : ℝ) * t` for zero-sum
representatives `WithLp.toLp 2 (v_lift i) ∈ zeroSumSubmodule ι` and `∑ j, x j = 0`. -/
theorem isTropCenterLPFeasible_iff_asymDist_le {m : ℕ} {v_lift : Fin m → ι → ℝ}
    (hv_zero : ∀ i, WithLp.toLp 2 (v_lift i) ∈ zeroSumSubmodule ι) {t : ℝ} {x : ι → ℝ}
    (hx_zero : ∑ j, x j = 0) :
    IsTropCenterLPFeasible v_lift t x ↔
      ∀ i : Fin m,
        asymDist (projTorusMk (v_lift i)) (projTorusMk x) ≤ (Fintype.card ι : ℝ) * t := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hasym : ∀ i : Fin m,
      asymDist (projTorusMk (v_lift i)) (projTorusMk x) =
        -(Fintype.card ι : ℝ) * Finset.univ.inf' Finset.univ_nonempty (x - v_lift i) := by
    intro i
    have hvi0 : ∑ j, v_lift i j = 0 := by
      simpa using mem_zeroSumSubmodule_iff.mp (hv_zero i)
    rw [asymDist_projTorusMk, Finset.sum_sub_distrib, hx_zero, hvi0]
    ring
  simp only [IsTropCenterLPFeasible, hx_zero, and_true, hasym]
  refine forall_congr' fun i ↦ ?_
  constructor
  · intro h
    have hinf : -t ≤ Finset.univ.inf' Finset.univ_nonempty (x - v_lift i) := by
      refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
      have hj := h j
      simp only [Pi.sub_apply]
      linarith
    nlinarith
  · intro h j
    have hinf : -t ≤ Finset.univ.inf' Finset.univ_nonempty (x - v_lift i) := by nlinarith
    have hj := hinf.trans (Finset.inf'_le (x - v_lift i) (Finset.mem_univ j))
    simp only [Pi.sub_apply] at hj
    linarith

/-- Lower bound for `\eqref{lp:equi_trop_center}` (lines 966–970):
for any feasible `(t, x)`, `∑ j, (sup'_i v_lift i j) ≤ n * t + ∑ j, x j`. -/
theorem sum_sup'_le_equiTropCenterLP_obj {κ : Type*} [Fintype κ] {m : ℕ} [NeZero m]
    {v_lift : Fin m → κ → ℝ} {t : ℝ} {x : κ → ℝ}
    (hfeas : IsEquiTropCenterLPFeasible v_lift t x) :
    (∑ j : κ, Finset.univ.sup' Finset.univ_nonempty fun i ↦ v_lift i j) ≤
      (Fintype.card κ : ℝ) * t + ∑ j, x j := by
  set V : κ → ℝ := fun j ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ v_lift i j
  have hle : ∀ j : κ, V j ≤ t + x j := fun j ↦
    Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by linarith [hfeas i j]
  calc
    ∑ j : κ, V j ≤ ∑ j : κ, (t + x j) := Finset.sum_le_sum fun j _ ↦ hle j
    _ = (Fintype.card κ : ℝ) * t + ∑ j, x j := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Equality in `\eqref{lp:equi_trop_center}` forces `x = V - t • 1`, hence
`projTorusMk x = projTorusMk V` (line 969). -/
theorem eq_projTorusMk_sup'_of_equiTropCenterLP_eq {κ : Type*} [Fintype κ] {m : ℕ} [NeZero m]
    {v_lift : Fin m → κ → ℝ} {t : ℝ} {x : κ → ℝ}
    (hfeas : IsEquiTropCenterLPFeasible v_lift t x)
    (heq : (Fintype.card κ : ℝ) * t + ∑ j, x j =
      ∑ j : κ, Finset.univ.sup' Finset.univ_nonempty fun i ↦ v_lift i j) :
    projTorusMk x =
      projTorusMk (fun j : κ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ v_lift i j) := by
  set V : κ → ℝ := fun j ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ v_lift i j
  have hle : ∀ j ∈ Finset.univ, V j ≤ t + x j := fun j _ ↦
    Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by linarith [hfeas i j]
  have hsum : ∑ j ∈ Finset.univ, V j = ∑ j ∈ Finset.univ, (t + x j) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← heq]
  have hall := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
  refine projTorusMk_eq_iff.mpr ⟨-t, funext fun j ↦ ?_⟩
  have hj := hall j (Finset.mem_univ j)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  linarith

private lemma tropCenter_zeroSum_lift_feasible {m : ℕ} [NeZero m] {v_lift : Fin m → ι → ℝ}
    (hv_zero : ∀ i, WithLp.toLp 2 (v_lift i) ∈ zeroSumSubmodule ι) (z : ProjTorus ι) :
    ∃ (t : ℝ) (x : ι → ℝ),
      projTorusMk x = z ∧
      IsTropCenterLPFeasible v_lift t x ∧
      (Fintype.card ι : ℝ) * t + ∑ j, x j =
        tropCenterObj (fun i ↦ projTorusMk (v_lift i)) z := by
  obtain ⟨z_rep, rfl⟩ := projTorusMk_surjective z
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set c : ℝ := (∑ j, z_rep j) / (Fintype.card ι : ℝ)
  set x : ι → ℝ := z_rep - c • (1 : ι → ℝ)
  have hx_zero : ∑ j, x j = 0 := by
    simp only [x, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hn_pos.ne', sub_self]
  have hxz : projTorusMk x = projTorusMk z_rep := projTorusMk_sub_smul_one z_rep c
  set t : ℝ :=
    tropCenterObj (fun i ↦ projTorusMk (v_lift i)) (projTorusMk x) / (Fintype.card ι : ℝ)
  have hfeas : IsTropCenterLPFeasible v_lift t x := by
    refine (isTropCenterLPFeasible_iff_asymDist_le hv_zero hx_zero).mpr fun i ↦ ?_
    rw [mul_div_cancel₀ _ hn_pos.ne', tropCenterObj_def]
    exact Finset.le_sup' (fun i ↦ asymDist (projTorusMk (v_lift i)) (projTorusMk x))
      (Finset.mem_univ i)
  refine ⟨t, x, hxz, hfeas, ?_⟩
  rw [hx_zero, add_zero, mul_div_cancel₀ _ hn_pos.ne', hxz]

private lemma tropCenterObj_projTorusMk_sup'_le {m : ℕ} [NeZero m] {v_lift : Fin m → ι → ℝ}
    (hv_zero : ∀ i, WithLp.toLp 2 (v_lift i) ∈ zeroSumSubmodule ι) :
    tropCenterObj (fun i ↦ projTorusMk (v_lift i))
        (projTorusMk fun j ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ v_lift i j) ≤
      ∑ j : ι, Finset.univ.sup' Finset.univ_nonempty fun i ↦ v_lift i j := by
  set V : ι → ℝ := fun j ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ v_lift i j
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set tOpt : ℝ := (∑ j, V j) / (Fintype.card ι : ℝ)
  set xOpt : ι → ℝ := V - tOpt • (1 : ι → ℝ)
  have hxOpt_zero : ∑ j, xOpt j = 0 := by
    simp only [xOpt, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hn_pos.ne', sub_self]
  have hfeas_opt : IsTropCenterLPFeasible v_lift tOpt xOpt := by
    refine ⟨fun i j ↦ ?_, hxOpt_zero⟩
    have hv_le : v_lift i j ≤ V j := Finset.le_sup' (fun i ↦ v_lift i j) (Finset.mem_univ i)
    simp only [xOpt, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    linarith
  have hle_opt := (isTropCenterLPFeasible_iff_asymDist_le hv_zero hxOpt_zero).mp hfeas_opt
  rw [← projTorusMk_sub_smul_one V tOpt, tropCenterObj_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (hle_opt i).trans_eq ?_
  rw [mul_div_cancel₀ _ hn_pos.ne']

/-- Closed-form tropical center `V = ⋁_i v_i` for zero-sum representatives `v_lift`
(lines 967–972): `projTorusMk (fun j ↦ sup'_i v_lift i j)` is a global minimizer of
`tropCenterObj`. -/
theorem isMinOn_tropCenterObj_projTorusMk_sup' {m : ℕ} [NeZero m] {v_lift : Fin m → ι → ℝ}
    (hv_zero : ∀ i, WithLp.toLp 2 (v_lift i) ∈ zeroSumSubmodule ι) :
    IsMinOn (tropCenterObj fun i ↦ projTorusMk (v_lift i)) Set.univ
      (projTorusMk fun j ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ v_lift i j) := by
  intro z _
  obtain ⟨t, x, _, hfeas, heq⟩ := tropCenter_zeroSum_lift_feasible hv_zero z
  exact (tropCenterObj_projTorusMk_sup'_le hv_zero).trans
    ((sum_sup'_le_equiTropCenterLP_obj hfeas.1).trans_eq heq)

/-- Uniqueness of the tropical center in `ProjTorus ι` (line 969): any global minimizer of
`tropCenterObj` equals `projTorusMk (fun j ↦ sup'_i v_lift i j)`. -/
theorem eq_projTorusMk_sup'_of_isMinOn_tropCenterObj {m : ℕ} [NeZero m] {v_lift : Fin m → ι → ℝ}
    (hv_zero : ∀ i, WithLp.toLp 2 (v_lift i) ∈ zeroSumSubmodule ι) {z : ProjTorus ι}
    (hz : IsMinOn (tropCenterObj fun i ↦ projTorusMk (v_lift i)) Set.univ z) :
    z = projTorusMk (fun j : ι ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ v_lift i j) := by
  obtain ⟨t, x, rfl, hfeas, heq⟩ := tropCenter_zeroSum_lift_feasible hv_zero z
  have hlower := sum_sup'_le_equiTropCenterLP_obj hfeas.1
  have hle : tropCenterObj (fun i ↦ projTorusMk (v_lift i)) (projTorusMk x) ≤
      ∑ j : ι, Finset.univ.sup' Finset.univ_nonempty fun i ↦ v_lift i j :=
    (hz (Set.mem_univ _)).trans (tropCenterObj_projTorusMk_sup'_le hv_zero)
  have hupper : (Fintype.card ι : ℝ) * t + ∑ j, x j ≤
      ∑ j : ι, Finset.univ.sup' Finset.univ_nonempty fun i ↦ v_lift i j :=
    heq ▸ hle
  exact eq_projTorusMk_sup'_of_equiTropCenterLP_eq hfeas.1 (le_antisymm hupper hlower)

/-- Hull containment of the tropical center `projTorusMk (fun j ↦ sup'_i v_lift i j)`
(lines 971–972): follows immediately from Theorem `\label{th:locationTropConv}` and uniqueness. -/
theorem projTorusMk_sup'_mem_maxTropHull {m : ℕ} [NeZero m] {v_lift : Fin m → ι → ℝ}
    (hv_zero : ∀ i, WithLp.toLp 2 (v_lift i) ∈ zeroSumSubmodule ι) :
    projTorusMk (fun j : ι ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ v_lift i j) ∈
      maxTropHull (Set.range fun i ↦ projTorusMk (v_lift i)) := by
  set v : Fin m → ProjTorus ι := fun i ↦ projTorusMk (v_lift i)
  have hmin : IsMinOn (locationObj (fun i ↦ asymDist (v i)) fun z ↦
      Finset.univ.sup' Finset.univ_nonempty z) Set.univ
      (projTorusMk fun j ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ v_lift i j) := by
    simpa only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
      locationObj_def, ← tropCenterObj_def] using isMinOn_tropCenterObj_projTorusMk_sup' hv_zero
  obtain ⟨xOpt, hxOpt_hull, hxOpt_min⟩ :=
    exists_mem_maxTropHull_isMinOn_locationObj v
      (fun i ↦ (isStrictTriangStarQuasiconvex_asymDist (v i)).isTriangStarQuasiconvex)
      (fun i z ↦ asymDist_nonneg (v i) z)
      monotoneOn_sup'_orthantNonneg hmin
  have hxOpt_min' : IsMinOn (tropCenterObj v) Set.univ xOpt := by
    simpa only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
      tropCenterObj_def, ← locationObj_def] using hxOpt_min
  rwa [eq_projTorusMk_sup'_of_isMinOn_tropCenterObj hv_zero hxOpt_min'] at hxOpt_hull

/-! #### Example `\label{eg:transport}`: Transportation Problems and Simplex Gauges -/

/-- The weighted simplex gauge Fermat–Weber objective `∑ i, w i * simplexGauge lam (x - v i)`
(Example `\label{eg:transport}`, lines 975–989). -/
noncomputable def weightedSimplexFWObj {m : ℕ} (w : Fin m → ℝ) (lam : ι → ℝ)
    (v : Fin m → ProjTorus ι) (x : ProjTorus ι) : ℝ :=
  ∑ i, w i * simplexGauge lam (x - v i)

/-- Definitional expansion of `weightedSimplexFWObj`. -/
theorem weightedSimplexFWObj_def {m : ℕ} (w : Fin m → ℝ) (lam : ι → ℝ)
    (v : Fin m → ProjTorus ι) (x : ProjTorus ι) :
    weightedSimplexFWObj w lam v x = ∑ i, w i * simplexGauge lam (x - v i) := by rfl

/-- Rescaling all weights by a positive scalar preserves global minimizers of
`weightedSimplexFWObj` (line 981). -/
theorem isMinOn_weightedSimplexFWObj_smul_iff {m : ℕ} {c : ℝ} (hc : 0 < c) (w : Fin m → ℝ)
    (lam : ι → ℝ) (v : Fin m → ProjTorus ι) (x : ProjTorus ι) :
    IsMinOn (weightedSimplexFWObj (c • w) lam v) Set.univ x ↔
      IsMinOn (weightedSimplexFWObj w lam v) Set.univ x := by
  have hEq : ∀ z : ProjTorus ι,
      weightedSimplexFWObj (c • w) lam v z = c * weightedSimplexFWObj w lam v z := by
    intro z
    simp only [weightedSimplexFWObj_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left, hEq]
  exact ⟨fun h z ↦ le_of_mul_le_mul_left (h z) hc, fun h z ↦ mul_le_mul_of_nonneg_left (h z) hc.le⟩

/-- Hull containment of a minimizer for the weighted simplex gauge Fermat–Weber / transportation
problem. -/
theorem exists_mem_maxTropHull_weightedSimplexFW_le {m : ℕ} [NeZero m] {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (v : Fin m → ProjTorus ι) (x : ProjTorus ι) :
    ∃ xOpt ∈ maxTropHull (Set.range v),
      weightedSimplexFWObj w lam v xOpt ≤ weightedSimplexFWObj w lam v x := by
  simpa only [weightedSimplexFWObj_def, locationObj_def] using
    exists_mem_maxTropHull_locationObj_le v
      (fun i ↦ isTriangStarQuasiconvex_simplexGauge hlam (v i))
      (fun i z ↦ simplexGauge_nonneg hlam (z - v i))
      (monotoneOn_simplexGauge_coord hw) x

/-- If `weightedSimplexFWObj w lam v` attains a global minimum, it attains one inside
`maxTropHull (Set.range v)`. -/
theorem exists_mem_maxTropHull_isMinOn_weightedSimplexFW {m : ℕ} [NeZero m] {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (v : Fin m → ProjTorus ι) {x : ProjTorus ι}
    (hx : IsMinOn (weightedSimplexFWObj w lam v) Set.univ x) :
    ∃ xOpt ∈ maxTropHull (Set.range v),
      IsMinOn (weightedSimplexFWObj w lam v) Set.univ xOpt := by
  have hx' : IsMinOn (locationObj (fun i z ↦ simplexGauge lam (z - v i)) fun z ↦ ∑ i, w i * z i)
      Set.univ x := by
    simpa only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
      locationObj_def, weightedSimplexFWObj_def] using hx
  obtain ⟨xOpt, hxOpt, hmin⟩ :=
    exists_mem_maxTropHull_isMinOn_locationObj v
      (fun i ↦ isTriangStarQuasiconvex_simplexGauge hlam (v i))
      (fun i z ↦ simplexGauge_nonneg hlam (z - v i))
      (monotoneOn_simplexGauge_coord hw) hx'
  refine ⟨xOpt, hxOpt, ?_⟩
  simpa only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
    locationObj_def, weightedSimplexFWObj_def] using hmin

/-! #### Example: Locating Tropical Hyperplanes (`main.tex` lines 991–1002) -/

private lemma erase_univ_nonempty_of_nontrivial_aux {κ : Type*} [Fintype κ] [Nontrivial κ]
    [DecidableEq κ] (i : κ) :
    (Finset.univ.erase i).Nonempty := by
  rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  have hcard : 1 < Fintype.card κ := Fintype.one_lt_card
  omega

/-- Auxiliary nonemptiness of `Finset.univ.erase i` when `[Nontrivial κ]`. -/
lemma erase_univ_nonempty_of_nontrivial {κ : Type*} [Fintype κ] [Nontrivial κ]
    [DecidableEq κ] (i : κ) :
    (Finset.univ.erase i).Nonempty :=
  erase_univ_nonempty_of_nontrivial_aux i

/-- The second smallest coordinate `y_{(2)} = max_i min_{j ≠ i} y_j` of `y : κ → ℝ` when
`[Fintype κ] [Nontrivial κ]` (`2 ≤ Fintype.card κ`). -/
noncomputable def secondSmallest {κ : Type*} [Fintype κ] [Nontrivial κ] [DecidableEq κ]
    (y : κ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    (Finset.univ.erase i).inf' (erase_univ_nonempty_of_nontrivial i) y

/-- Definitional expansion of `secondSmallest`. -/
theorem secondSmallest_def {κ : Type*} [Fintype κ] [Nontrivial κ] [DecidableEq κ]
    (y : κ → ℝ) :
    secondSmallest y = Finset.univ.sup' Finset.univ_nonempty fun i ↦
      (Finset.univ.erase i).inf' (erase_univ_nonempty_of_nontrivial i) y := by rfl

/-- Monotonicity of `secondSmallest` on `κ → ℝ`. -/
theorem monotone_secondSmallest {κ : Type*} [Fintype κ] [Nontrivial κ] [DecidableEq κ] :
    Monotone (secondSmallest (κ := κ)) := by
  intro y z hyz
  rw [secondSmallest_def, secondSmallest_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  refine (Finset.le_inf' (erase_univ_nonempty_of_nontrivial i) _ fun j hj ↦ ?_).trans
    (Finset.le_sup'
      (f := fun k ↦ (Finset.univ.erase k).inf' (erase_univ_nonempty_of_nontrivial k) z)
      (Finset.mem_univ i))
  exact (Finset.inf'_le y hj).trans (hyz j)

/-- Distance `d_trop(a, H_x^{max}) = secondSmallest (canonCoord (x - a))`
from a point `a` to the `max`-tropical hyperplane with apex `x` (line 993). -/
noncomputable def maxHyperplaneDist {κ : Type*} [Fintype κ] [Nontrivial κ] [DecidableEq κ]
    (a x : ProjTorus κ) : ℝ :=
  secondSmallest (canonCoord (x - a))

/-- Definitional expansion of `maxHyperplaneDist`. -/
theorem maxHyperplaneDist_def {κ : Type*} [Fintype κ] [Nontrivial κ] [DecidableEq κ]
    (a x : ProjTorus κ) :
    maxHyperplaneDist a x = secondSmallest (canonCoord (x - a)) := by rfl

/-- Nonnegativity of `maxHyperplaneDist a x`. -/
theorem maxHyperplaneDist_nonneg {κ : Type*} [Fintype κ] [Nontrivial κ] [DecidableEq κ]
    (a x : ProjTorus κ) :
    0 ≤ maxHyperplaneDist a x := by
  rw [maxHyperplaneDist_def, secondSmallest_def]
  have : Nonempty κ := inferInstance
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  refine (Finset.le_inf' (erase_univ_nonempty_of_nontrivial i₀) _ fun j _ ↦
    canonCoord_nonneg (x - a) j).trans ?_
  exact Finset.le_sup'
    (f := fun i ↦ (Finset.univ.erase i).inf' (erase_univ_nonempty_of_nontrivial i)
      (canonCoord (x - a)))
    (Finset.mem_univ i₀)

/-- `x ↦ maxHyperplaneDist a x` is `△`-star-quasiconvex with kernel `a` (line 995). -/
theorem isTriangStarQuasiconvex_maxHyperplaneDist {κ : Type*} [Fintype κ] [Nontrivial κ]
    [DecidableEq κ] (a : ProjTorus κ) :
    IsTriangStarQuasiconvex a (maxHyperplaneDist a) :=
  isTriangStarQuasiconvex_iff.mpr
    ⟨secondSmallest, monotone_secondSmallest.monotoneOn _, fun x ↦ by
      rw [maxHyperplaneDist_def, canonLift_def]⟩

/-- Min/max tropical hyperplane duality `d_trop(a, H_x^{max}) = d_trop(-x, H_{-a}^{max})`
(line 1001). -/
theorem maxHyperplaneDist_neg_comm {κ : Type*} [Fintype κ] [Nontrivial κ] [DecidableEq κ]
    (a x : ProjTorus κ) :
    maxHyperplaneDist a x = maxHyperplaneDist (-x) (-a) := by
  rw [maxHyperplaneDist_def, maxHyperplaneDist_def, show -a - -x = x - a by abel]

/-- Characterization `maxHyperplaneDist a x = 0 ↔ x ∈ minHyperplane a`. -/
theorem maxHyperplaneDist_eq_zero_iff_mem_minHyperplane {κ : Type*} [Fintype κ] [Nontrivial κ]
    [DecidableEq κ] {a x : ProjTorus κ} :
    maxHyperplaneDist a x = 0 ↔ x ∈ minHyperplane a := by
  rw [maxHyperplaneDist_def, secondSmallest_def, mem_minHyperplane_iff]
  constructor
  · intro h0
    obtain ⟨i₁, hi₁⟩ := exists_canonCoord_eq_zero (x - a)
    have hle0 : (Finset.univ.erase i₁).inf' (erase_univ_nonempty_of_nontrivial i₁)
        (canonCoord (x - a)) ≤ 0 :=
      (Finset.le_sup'
        (f := fun i ↦ (Finset.univ.erase i).inf' (erase_univ_nonempty_of_nontrivial i)
          (canonCoord (x - a)))
        (Finset.mem_univ i₁)).trans_eq h0
    obtain ⟨i₂, hi₂_mem, hi₂_eq⟩ :=
      Finset.exists_mem_eq_inf' (erase_univ_nonempty_of_nontrivial i₁) (canonCoord (x - a))
    have hi₂_ne : i₂ ≠ i₁ := (Finset.mem_erase.mp hi₂_mem).1
    have hi₂_zero : canonCoord (x - a) i₂ = 0 :=
      le_antisymm (hi₂_eq ▸ hle0) (canonCoord_nonneg (x - a) i₂)
    exact ⟨i₁, i₂, hi₂_ne.symm, hi₁, hi₂_zero⟩
  · rintro ⟨i₁, i₂, hne, hi₁, hi₂⟩
    refine le_antisymm ?_ (maxHyperplaneDist_nonneg a x)
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    by_cases hii₁ : i = i₁
    · subst hii₁
      have hi₂_mem : i₂ ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
      exact (Finset.inf'_le (canonCoord (x - a)) hi₂_mem).trans_eq hi₂
    · have hi₁_mem : i₁ ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hii₁, Finset.mem_univ i₁⟩
      exact (Finset.inf'_le (canonCoord (x - a)) hi₁_mem).trans_eq hi₁

/-- Lower bound `maxHyperplaneDist a x ≤ symmDist a z` for every `z ∈ maxHyperplane x`
(line 993). -/
theorem maxHyperplaneDist_le_symmDist_of_mem_maxHyperplane {κ : Type*} [Fintype κ] [Nontrivial κ]
    [DecidableEq κ] {a x z : ProjTorus κ} (hz : z ∈ maxHyperplane x) :
    maxHyperplaneDist a x ≤ symmDist a z := by
  rw [mem_maxHyperplane_iff] at hz
  obtain ⟨i₁, i₂, hne, hz₁, hz₂⟩ := hz
  set u : κ → ℝ := canonCoord (x - a)
  set w : κ → ℝ := canonCoord (x - z)
  have haz : z - a = projTorusMk (u - w) := by
    calc
      z - a = (x - a) - (x - z) := by abel
      _ = projTorusMk u - projTorusMk w := by rw [projTorusMk_canonCoord, projTorusMk_canonCoord]
      _ = projTorusMk (u - w) := (map_sub projTorusMk u w).symm
  rw [symmDist_def, haz, lpGauge_top_projTorusMk, maxHyperplaneDist_def, secondSmallest_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  obtain ⟨i₀, hi₀⟩ := exists_canonCoord_eq_zero (x - a)
  have hmin_le : Finset.univ.inf' Finset.univ_nonempty (u - w) ≤ 0 := by
    have h := Finset.inf'_le (u - w) (Finset.mem_univ i₀)
    have hui₀ : u i₀ = 0 := hi₀
    have hwi₀ : 0 ≤ w i₀ := canonCoord_nonneg (x - z) i₀
    simp only [Pi.sub_apply, hui₀, zero_sub] at h
    linarith
  by_cases hii₁ : i = i₁
  · subst hii₁
    have hi₂_mem : i₂ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
    have hinf_le : (Finset.univ.erase i).inf' (erase_univ_nonempty_of_nontrivial i) u ≤ u i₂ :=
      Finset.inf'_le u hi₂_mem
    have hsup_ge : u i₂ ≤ Finset.univ.sup' Finset.univ_nonempty (u - w) := by
      have h := Finset.le_sup' (u - w) (Finset.mem_univ i₂)
      simp only [Pi.sub_apply, hz₂, sub_zero] at h
      exact h
    linarith
  · have hi₁_mem : i₁ ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hii₁, Finset.mem_univ i₁⟩
    have hinf_le : (Finset.univ.erase i).inf' (erase_univ_nonempty_of_nontrivial i) u ≤ u i₁ :=
      Finset.inf'_le u hi₁_mem
    have hsup_ge : u i₁ ≤ Finset.univ.sup' Finset.univ_nonempty (u - w) := by
      have h := Finset.le_sup' (u - w) (Finset.mem_univ i₁)
      simp only [Pi.sub_apply, hz₁, sub_zero] at h
      exact h
    linarith

/-- Tropical PCA objective (`L^1` hyperplane error, line 998):
`∑ i, maxHyperplaneDist (v i) x`. -/
noncomputable def tropPCAObj {κ : Type*} [Fintype κ] [Nontrivial κ] [DecidableEq κ] {m : ℕ}
    (v : Fin m → ProjTorus κ) (x : ProjTorus κ) : ℝ :=
  ∑ i, maxHyperplaneDist (v i) x

/-- Definitional expansion of `tropPCAObj`. -/
theorem tropPCAObj_def {κ : Type*} [Fintype κ] [Nontrivial κ] [DecidableEq κ] {m : ℕ}
    (v : Fin m → ProjTorus κ) (x : ProjTorus κ) :
    tropPCAObj v x = ∑ i, maxHyperplaneDist (v i) x := by rfl

/-- Tropical linear regression objective (`L^∞` hyperplane error, line 1000):
`max_i maxHyperplaneDist (v i) x`. -/
noncomputable def tropLinearRegObj {κ : Type*} [Fintype κ] [Nontrivial κ] [DecidableEq κ]
    {m : ℕ} [NeZero m] (v : Fin m → ProjTorus κ) (x : ProjTorus κ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ maxHyperplaneDist (v i) x

/-- Definitional expansion of `tropLinearRegObj`. -/
theorem tropLinearRegObj_def {κ : Type*} [Fintype κ] [Nontrivial κ] [DecidableEq κ]
    {m : ℕ} [NeZero m] (v : Fin m → ProjTorus κ) (x : ProjTorus κ) :
    tropLinearRegObj v x =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ maxHyperplaneDist (v i) x := by rfl

/-- Hull containment for tropical PCA (`L^1` hyperplane location, line 998). -/
theorem exists_mem_maxTropHull_tropPCA_le {κ : Type*} [Fintype κ] [Nontrivial κ] [DecidableEq κ]
    {m : ℕ} [NeZero m] (v : Fin m → ProjTorus κ) (x : ProjTorus κ) :
    ∃ xOpt ∈ maxTropHull (Set.range v), tropPCAObj v xOpt ≤ tropPCAObj v x := by
  simpa only [tropPCAObj_def, locationObj_def] using
    exists_mem_maxTropHull_locationObj_le v
      (fun i ↦ isTriangStarQuasiconvex_maxHyperplaneDist (v i))
      (fun i z ↦ maxHyperplaneDist_nonneg (v i) z)
      strictMonoOn_sum_orthantNonneg.monotoneOn x

/-- Global minimizer hull containment for tropical PCA. -/
theorem exists_mem_maxTropHull_isMinOn_tropPCA {κ : Type*} [Fintype κ] [Nontrivial κ]
    [DecidableEq κ] {m : ℕ} [NeZero m] (v : Fin m → ProjTorus κ) {x : ProjTorus κ}
    (hx : IsMinOn (tropPCAObj v) Set.univ x) :
    ∃ xOpt ∈ maxTropHull (Set.range v), IsMinOn (tropPCAObj v) Set.univ xOpt := by
  have hx' : IsMinOn (locationObj (fun i ↦ maxHyperplaneDist (v i)) fun z ↦ ∑ i, z i)
      Set.univ x := by
    simpa only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
      locationObj_def, tropPCAObj_def] using hx
  obtain ⟨xOpt, hxOpt, hmin⟩ :=
    exists_mem_maxTropHull_isMinOn_locationObj v
      (fun i ↦ isTriangStarQuasiconvex_maxHyperplaneDist (v i))
      (fun i z ↦ maxHyperplaneDist_nonneg (v i) z)
      strictMonoOn_sum_orthantNonneg.monotoneOn hx'
  refine ⟨xOpt, hxOpt, ?_⟩
  simpa only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
    locationObj_def, tropPCAObj_def] using hmin

/-- Hull containment for tropical linear regression (`L^∞` hyperplane location, line 1000). -/
theorem exists_mem_maxTropHull_tropLinearReg_le {κ : Type*} [Fintype κ] [Nontrivial κ]
    [DecidableEq κ] {m : ℕ} [NeZero m] (v : Fin m → ProjTorus κ) (x : ProjTorus κ) :
    ∃ xOpt ∈ maxTropHull (Set.range v), tropLinearRegObj v xOpt ≤ tropLinearRegObj v x := by
  simpa only [tropLinearRegObj_def, locationObj_def] using
    exists_mem_maxTropHull_locationObj_le v
      (fun i ↦ isTriangStarQuasiconvex_maxHyperplaneDist (v i))
      (fun i z ↦ maxHyperplaneDist_nonneg (v i) z)
      monotoneOn_sup'_orthantNonneg x

/-- Global minimizer hull containment for tropical linear regression. -/
theorem exists_mem_maxTropHull_isMinOn_tropLinearReg {κ : Type*} [Fintype κ] [Nontrivial κ]
    [DecidableEq κ] {m : ℕ} [NeZero m] (v : Fin m → ProjTorus κ) {x : ProjTorus κ}
    (hx : IsMinOn (tropLinearRegObj v) Set.univ x) :
    ∃ xOpt ∈ maxTropHull (Set.range v), IsMinOn (tropLinearRegObj v) Set.univ xOpt := by
  have hx' : IsMinOn (locationObj (fun i ↦ maxHyperplaneDist (v i)) fun z ↦
      Finset.univ.sup' Finset.univ_nonempty z) Set.univ x := by
    simpa only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
      locationObj_def, tropLinearRegObj_def] using hx
  obtain ⟨xOpt, hxOpt, hmin⟩ :=
    exists_mem_maxTropHull_isMinOn_locationObj v
      (fun i ↦ isTriangStarQuasiconvex_maxHyperplaneDist (v i))
      (fun i z ↦ maxHyperplaneDist_nonneg (v i) z)
      monotoneOn_sup'_orthantNonneg hx'
  refine ⟨xOpt, hxOpt, ?_⟩
  simpa only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
    locationObj_def, tropLinearRegObj_def] using hmin

/-! #### Concrete `3 × 4` Matrix Example `V` (`main.tex` lines 1011–1028) -/

/-- The four columns `(0,1,1), (1,0,1), (3,2,0), (2,3,0)` of the matrix `V` in
`main.tex` lines 1014–1018 on `ProjTorus (Fin 3)`. -/
def exampleVCols : Fin 4 → ProjTorus (Fin 3)
  | 0 => projTorusMk ![0, 1, 1]
  | 1 => projTorusMk ![1, 0, 1]
  | 2 => projTorusMk ![3, 2, 0]
  | 3 => projTorusMk ![2, 3, 0]

private lemma projTorusMk_fin3_eq_last_zero (x : ProjTorus (Fin 3)) :
    ∃ a b : ℝ, x = projTorusMk ![a, b, 0] := by
  obtain ⟨y, rfl⟩ := projTorusMk_surjective x
  refine ⟨y 0 - y 2, y 1 - y 2, projTorusMk_eq_iff.mpr ⟨y 2, funext fun i ↦ ?_⟩⟩
  fin_cases i <;> simp

private lemma canonCoord_fin3_ex {x : Fin 3 → ℝ} (h0 : ∀ i, 0 ≤ x i) {i₀ : Fin 3} (hi₀ : x i₀ = 0) :
    canonCoord (projTorusMk x) = x :=
  canonCoord_projTorusMk_eq_self (mem_orthantBoundary_iff.mpr ⟨h0, i₀, hi₀⟩)

private lemma inf'_fin3_eq (r₀ r₁ r₂ : ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (![r₀, r₁, r₂] : Fin 3 → ℝ) = min r₀ (min r₁ r₂) := by
  refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
  · have h0 := Finset.inf'_le (![r₀, r₁, r₂] : Fin 3 → ℝ) (Finset.mem_univ (0 : Fin 3))
    have h1 := Finset.inf'_le (![r₀, r₁, r₂] : Fin 3 → ℝ) (Finset.mem_univ (1 : Fin 3))
    have h2 := Finset.inf'_le (![r₀, r₁, r₂] : Fin 3 → ℝ) (Finset.mem_univ (2 : Fin 3))
    exact le_min h0 (le_min h1 h2)
  · fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)

private lemma sup'_fin3_eq (r₀ r₁ r₂ : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (![r₀, r₁, r₂] : Fin 3 → ℝ) = max r₀ (max r₁ r₂) := by
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
  · fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  · have h0 := Finset.le_sup' (![r₀, r₁, r₂] : Fin 3 → ℝ) (Finset.mem_univ (0 : Fin 3))
    have h1 := Finset.le_sup' (![r₀, r₁, r₂] : Fin 3 → ℝ) (Finset.mem_univ (1 : Fin 3))
    have h2 := Finset.le_sup' (![r₀, r₁, r₂] : Fin 3 → ℝ) (Finset.mem_univ (2 : Fin 3))
    exact max_le h0 (max_le h1 h2)

private lemma secondSmallest_fin3_eq (r₀ r₁ r₂ : ℝ) :
    secondSmallest (![r₀, r₁, r₂] : Fin 3 → ℝ) =
      max (min r₁ r₂) (max (min r₀ r₂) (min r₀ r₁)) := by
  have he0 : (Finset.univ.erase (0 : Fin 3)).inf'
      (erase_univ_nonempty_of_nontrivial (0 : Fin 3)) ![r₀, r₁, r₂] = min r₁ r₂ := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun j hj ↦ ?_)
    · exact le_min
        (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (1 : Fin 3)⟩))
        (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (2 : Fin 3)⟩))
    · fin_cases j
      · simp at hj
      · exact min_le_left _ _
      · exact min_le_right _ _
  have he1 : (Finset.univ.erase (1 : Fin 3)).inf'
      (erase_univ_nonempty_of_nontrivial (1 : Fin 3)) ![r₀, r₁, r₂] = min r₀ r₂ := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun j hj ↦ ?_)
    · exact le_min
        (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (0 : Fin 3)⟩))
        (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (2 : Fin 3)⟩))
    · fin_cases j
      · exact min_le_left _ _
      · simp at hj
      · exact min_le_right _ _
  have he2 : (Finset.univ.erase (2 : Fin 3)).inf'
      (erase_univ_nonempty_of_nontrivial (2 : Fin 3)) ![r₀, r₁, r₂] = min r₀ r₁ := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun j hj ↦ ?_)
    · exact le_min
        (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (0 : Fin 3)⟩))
        (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (1 : Fin 3)⟩))
    · fin_cases j
      · exact min_le_left _ _
      · exact min_le_right _ _
      · simp at hj
  rw [secondSmallest_def]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
  · fin_cases i
    · dsimp; rw [he0]; exact le_max_left _ _
    · dsimp; rw [he1]; exact (le_max_left _ _).trans (le_max_right _ _)
    · dsimp; rw [he2]; exact (le_max_right _ _).trans (le_max_right _ _)
  · have h0 := Finset.le_sup' (f := fun i ↦ (Finset.univ.erase i).inf'
      (erase_univ_nonempty_of_nontrivial i) ![r₀, r₁, r₂]) (Finset.mem_univ (0 : Fin 3))
    have h1 := Finset.le_sup' (f := fun i ↦ (Finset.univ.erase i).inf'
      (erase_univ_nonempty_of_nontrivial i) ![r₀, r₁, r₂]) (Finset.mem_univ (1 : Fin 3))
    have h2 := Finset.le_sup' (f := fun i ↦ (Finset.univ.erase i).inf'
      (erase_univ_nonempty_of_nontrivial i) ![r₀, r₁, r₂]) (Finset.mem_univ (2 : Fin 3))
    rw [he0] at h0; rw [he1] at h1; rw [he2] at h2
    exact max_le h0 (max_le h1 h2)

private lemma mem_maxTropHull_exampleVCols_of_hex (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha2 : a ≤ 2) (_hb2 : b ≤ 2)
    (hab1 : a ≤ b + 1) (hba1 : b ≤ a + 1) :
    projTorusMk ![a, b, 0] ∈ maxTropHull (Set.range exampleVCols) := by
  rw [mem_maxTropHull_iff_forall_exists_canonCoord_eq_zero]
  intro k
  fin_cases k
  · by_cases ha0 : a = 0
    · subst ha0
      refine ⟨exampleVCols 1, ⟨1, rfl⟩, ?_⟩
      have hsub : projTorusMk ![0, b, 0] - exampleVCols 1 = projTorusMk ![0, b + 1, 0] := by
        rw [show exampleVCols 1 = projTorusMk ![1, 0, 1] from rfl, ← map_sub]
        refine projTorusMk_eq_iff.mpr ⟨-1, funext fun j ↦ ?_⟩
        fin_cases j <;> simp
      dsimp
      rw [hsub, canonCoord_fin3_ex (fun j ↦ by fin_cases j <;> dsimp <;> linarith) (i₀ := 0) rfl]
      rfl
    · refine ⟨exampleVCols 2, ⟨2, rfl⟩, ?_⟩
      set m : ℝ := min (a - 3) (b - 2)
      have hm_le_a : m ≤ a - 3 := min_le_left _ _
      have hm_le_b : m ≤ b - 2 := min_le_right _ _
      have hsub : projTorusMk ![a, b, 0] - exampleVCols 2 =
          projTorusMk ![a - 3 - m, b - 2 - m, -m] := by
        rw [show exampleVCols 2 = projTorusMk ![3, 2, 0] from rfl, ← map_sub]
        refine projTorusMk_eq_iff.mpr ⟨m, funext fun j ↦ ?_⟩
        fin_cases j <;> simp
      rcases le_total (a - 3) (b - 2) with hle | hle
      · have h0 : a - 3 - m = 0 := by simp [m, min_eq_left hle]
        dsimp
        rw [hsub, canonCoord_fin3_ex (fun j ↦ by fin_cases j <;> dsimp <;> linarith) (i₀ := 0) h0]
        exact h0
      · have h1 : b - 2 - m = 0 := by simp [m, min_eq_right hle]
        dsimp
        rw [hsub, canonCoord_fin3_ex (fun j ↦ by fin_cases j <;> dsimp <;> linarith) (i₀ := 1) h1]
        dsimp; linarith
  · refine ⟨exampleVCols 3, ⟨3, rfl⟩, ?_⟩
    set m : ℝ := min (a - 2) (b - 3)
    have hm_le_a : m ≤ a - 2 := min_le_left _ _
    have hm_le_b : m ≤ b - 3 := min_le_right _ _
    have hsub : projTorusMk ![a, b, 0] - exampleVCols 3 =
        projTorusMk ![a - 2 - m, b - 3 - m, -m] := by
      rw [show exampleVCols 3 = projTorusMk ![2, 3, 0] from rfl, ← map_sub]
      refine projTorusMk_eq_iff.mpr ⟨m, funext fun j ↦ ?_⟩
      fin_cases j <;> simp
    rcases le_total (a - 2) (b - 3) with hle | hle
    · have h0 : a - 2 - m = 0 := by simp [m, min_eq_left hle]
      dsimp
      rw [hsub, canonCoord_fin3_ex (fun j ↦ by fin_cases j <;> dsimp <;> linarith) (i₀ := 0) h0]
      dsimp; linarith
    · have h1 : b - 3 - m = 0 := by simp [m, min_eq_right hle]
      dsimp
      rw [hsub, canonCoord_fin3_ex (fun j ↦ by fin_cases j <;> dsimp <;> linarith) (i₀ := 1) h1]
      exact h1
  · refine ⟨exampleVCols 0, ⟨0, rfl⟩, ?_⟩
    have hsub : projTorusMk ![a, b, 0] - exampleVCols 0 = projTorusMk ![a + 1, b, 0] := by
      rw [show exampleVCols 0 = projTorusMk ![0, 1, 1] from rfl, ← map_sub]
      refine projTorusMk_eq_iff.mpr ⟨-1, funext fun j ↦ ?_⟩
      fin_cases j <;> simp; ring
    dsimp
    rw [hsub, canonCoord_fin3_ex (fun j ↦ by fin_cases j <;> dsimp <;> linarith) (i₀ := 2) rfl]
    rfl

private lemma exampleVCols_symmDist_formulas (a b : ℝ) :
    symmDist (exampleVCols 0) (projTorusMk ![a, b, 0]) =
      max a (max (b - 1) (-1)) - min a (min (b - 1) (-1)) ∧
    symmDist (exampleVCols 1) (projTorusMk ![a, b, 0]) =
      max (a - 1) (max b (-1)) - min (a - 1) (min b (-1)) ∧
    symmDist (exampleVCols 2) (projTorusMk ![a, b, 0]) =
      max (a - 3) (max (b - 2) 0) - min (a - 3) (min (b - 2) 0) ∧
    symmDist (exampleVCols 3) (projTorusMk ![a, b, 0]) =
      max (a - 2) (max (b - 3) 0) - min (a - 2) (min (b - 3) 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show exampleVCols 0 = projTorusMk ![0, 1, 1] from rfl, symmDist_projTorusMk]
    have hv : (![a, b, 0] : Fin 3 → ℝ) - ![0, 1, 1] = ![a, b - 1, -1] := by
      ext j; fin_cases j <;> simp
    rw [hv, sup'_fin3_eq, inf'_fin3_eq]
  · rw [show exampleVCols 1 = projTorusMk ![1, 0, 1] from rfl, symmDist_projTorusMk]
    have hv : (![a, b, 0] : Fin 3 → ℝ) - ![1, 0, 1] = ![a - 1, b, -1] := by
      ext j; fin_cases j <;> simp
    rw [hv, sup'_fin3_eq, inf'_fin3_eq]
  · rw [show exampleVCols 2 = projTorusMk ![3, 2, 0] from rfl, symmDist_projTorusMk]
    have hv : (![a, b, 0] : Fin 3 → ℝ) - ![3, 2, 0] = ![a - 3, b - 2, 0] := by
      ext j; fin_cases j <;> simp
    rw [hv, sup'_fin3_eq, inf'_fin3_eq]
  · rw [show exampleVCols 3 = projTorusMk ![2, 3, 0] from rfl, symmDist_projTorusMk]
    have hv : (![a, b, 0] : Fin 3 → ℝ) - ![2, 3, 0] = ![a - 2, b - 3, 0] := by
      ext j; fin_cases j <;> simp
    rw [hv, sup'_fin3_eq, inf'_fin3_eq]

private lemma exampleVCols_asymDist_formulas (a b : ℝ) :
    asymDist (exampleVCols 0) (projTorusMk ![a, b, 0]) =
      (a + b - 2) - 3 * min a (min (b - 1) (-1)) ∧
    asymDist (exampleVCols 1) (projTorusMk ![a, b, 0]) =
      (a + b - 2) - 3 * min (a - 1) (min b (-1)) ∧
    asymDist (exampleVCols 2) (projTorusMk ![a, b, 0]) =
      (a + b - 5) - 3 * min (a - 3) (min (b - 2) 0) ∧
    asymDist (exampleVCols 3) (projTorusMk ![a, b, 0]) =
      (a + b - 5) - 3 * min (a - 2) (min (b - 3) 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show exampleVCols 0 = projTorusMk ![0, 1, 1] from rfl, asymDist_projTorusMk,
      Fin.sum_univ_three, Fintype.card_fin]
    have hv : (![a, b, 0] : Fin 3 → ℝ) - ![0, 1, 1] = ![a, b - 1, -1] := by
      ext j; fin_cases j <;> simp
    rw [hv, inf'_fin3_eq]; simp; ring
  · rw [show exampleVCols 1 = projTorusMk ![1, 0, 1] from rfl, asymDist_projTorusMk,
      Fin.sum_univ_three, Fintype.card_fin]
    have hv : (![a, b, 0] : Fin 3 → ℝ) - ![1, 0, 1] = ![a - 1, b, -1] := by
      ext j; fin_cases j <;> simp
    rw [hv, inf'_fin3_eq]; simp; ring
  · rw [show exampleVCols 2 = projTorusMk ![3, 2, 0] from rfl, asymDist_projTorusMk,
      Fin.sum_univ_three, Fintype.card_fin]
    have hv : (![a, b, 0] : Fin 3 → ℝ) - ![3, 2, 0] = ![a - 3, b - 2, 0] := by
      ext j; fin_cases j <;> simp
    rw [hv, inf'_fin3_eq]; simp; ring
  · rw [show exampleVCols 3 = projTorusMk ![2, 3, 0] from rfl, asymDist_projTorusMk,
      Fin.sum_univ_three, Fintype.card_fin]
    have hv : (![a, b, 0] : Fin 3 → ℝ) - ![2, 3, 0] = ![a - 2, b - 3, 0] := by
      ext j; fin_cases j <;> simp
    rw [hv, inf'_fin3_eq]; simp; ring

private lemma exampleV_outside :
    projTorusMk ![-1, -1, 0] ∉ maxTropHull (Set.range exampleVCols) := by
  rw [mem_maxTropHull_iff_forall_exists_canonCoord_eq_zero]
  push Not
  refine ⟨2, ?_⟩
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · have hsub : projTorusMk ![-1, -1, 0] - exampleVCols 0 = projTorusMk ![1, 0, 1] := by
      rw [show exampleVCols 0 = projTorusMk ![0, 1, 1] from rfl, ← map_sub]
      refine projTorusMk_eq_iff.mpr ⟨-2, funext fun j ↦ ?_⟩
      fin_cases j <;> simp <;> norm_num
    have hcc := canonCoord_fin3_ex (x := ![1, 0, 1]) (fun j ↦ by fin_cases j <;> norm_num)
      (i₀ := 1) rfl
    dsimp; rw [hsub, hcc]; norm_num
  · have hsub : projTorusMk ![-1, -1, 0] - exampleVCols 1 = projTorusMk ![0, 1, 1] := by
      rw [show exampleVCols 1 = projTorusMk ![1, 0, 1] from rfl, ← map_sub]
      refine projTorusMk_eq_iff.mpr ⟨-2, funext fun j ↦ ?_⟩
      fin_cases j <;> simp <;> norm_num
    have hcc := canonCoord_fin3_ex (x := ![0, 1, 1]) (fun j ↦ by fin_cases j <;> norm_num)
      (i₀ := 0) rfl
    dsimp; rw [hsub, hcc]; norm_num
  · have hsub : projTorusMk ![-1, -1, 0] - exampleVCols 2 = projTorusMk ![0, 1, 4] := by
      rw [show exampleVCols 2 = projTorusMk ![3, 2, 0] from rfl, ← map_sub]
      refine projTorusMk_eq_iff.mpr ⟨-4, funext fun j ↦ ?_⟩
      fin_cases j <;> simp <;> norm_num
    have hcc := canonCoord_fin3_ex (x := ![0, 1, 4]) (fun j ↦ by fin_cases j <;> norm_num)
      (i₀ := 0) rfl
    dsimp; rw [hsub, hcc]; norm_num
  · have hsub : projTorusMk ![-1, -1, 0] - exampleVCols 3 = projTorusMk ![1, 0, 4] := by
      rw [show exampleVCols 3 = projTorusMk ![2, 3, 0] from rfl, ← map_sub]
      refine projTorusMk_eq_iff.mpr ⟨-4, funext fun j ↦ ?_⟩
      fin_cases j <;> simp <;> norm_num
    have hcc := canonCoord_fin3_ex (x := ![1, 0, 4]) (fun j ↦ by fin_cases j <;> norm_num)
      (i₀ := 1) rfl
    dsimp; rw [hsub, hcc]; norm_num

private lemma exampleV_hull_hex :
    projTorusMk ![1, 1, 0] ∈ maxTropHull (Set.range exampleVCols) ∧
    projTorusMk ![0, 0, 0] ∈ maxTropHull (Set.range exampleVCols) ∧
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
      projTorusMk ![lam, lam, 0] ∈ maxTropHull (Set.range exampleVCols)) :=
  ⟨mem_maxTropHull_exampleVCols_of_hex 1 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   mem_maxTropHull_exampleVCols_of_hex 0 0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   fun lam h0 h1 ↦ mem_maxTropHull_exampleVCols_of_hex lam lam h0 h0 (by linarith) (by linarith)
      (by linarith) (by linarith)⟩

private lemma exampleV_center :
    let pCenter : ProjTorus (Fin 3) := projTorusMk ![1, 1, 0]
    IsMinOn (tropCenterObj exampleVCols) Set.univ pCenter ∧
      tropCenterObj exampleVCols pCenter = 3 ∧
      ∀ x, IsMinOn (tropCenterObj exampleVCols) Set.univ x → x = pCenter := by
  let pCenter : ProjTorus (Fin 3) := projTorusMk ![1, 1, 0]
  let vZero : Fin 4 → Fin 3 → ℝ :=
    ![![-2 / 3, 1 / 3, 1 / 3], ![1 / 3, -2 / 3, 1 / 3],
      ![4 / 3, 1 / 3, -5 / 3], ![1 / 3, 4 / 3, -5 / 3]]
  have hvZero_mem : ∀ i : Fin 4, WithLp.toLp 2 (vZero i) ∈ zeroSumSubmodule (Fin 3) := fun i ↦ by
    rw [mem_zeroSumSubmodule_iff, Fin.sum_univ_three]
    fin_cases i <;> simp [vZero] <;> norm_num
  have hvZero_proj : (fun i : Fin 4 ↦ projTorusMk (vZero i)) = exampleVCols := by
    ext i
    fin_cases i
    · refine projTorusMk_eq_iff.mpr ⟨-2 / 3, funext fun j ↦ ?_⟩
      fin_cases j <;> simp [vZero] <;> norm_num
    · refine projTorusMk_eq_iff.mpr ⟨-2 / 3, funext fun j ↦ ?_⟩
      fin_cases j <;> simp [vZero] <;> norm_num
    · refine projTorusMk_eq_iff.mpr ⟨-5 / 3, funext fun j ↦ ?_⟩
      fin_cases j <;> simp [vZero] <;> norm_num
    · refine projTorusMk_eq_iff.mpr ⟨-5 / 3, funext fun j ↦ ?_⟩
      fin_cases j <;> simp [vZero] <;> norm_num
  have hVsup :
      projTorusMk (fun j : Fin 3 ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ vZero i j) =
        pCenter := by
    have hvec : (fun j : Fin 3 ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ vZero i j) =
        ![4 / 3, 4 / 3, 1 / 3] := by
      ext j
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
      · fin_cases j <;> fin_cases i <;> simp [vZero] <;> norm_num
      · fin_cases j
        · exact (Finset.le_sup' (f := fun i ↦ vZero i 0) (Finset.mem_univ (2 : Fin 4))).trans_eq'
            (by simp [vZero])
        · exact (Finset.le_sup' (f := fun i ↦ vZero i 1) (Finset.mem_univ (3 : Fin 4))).trans_eq'
            (by simp [vZero])
        · exact (Finset.le_sup' (f := fun i ↦ vZero i 2) (Finset.mem_univ (0 : Fin 4))).trans_eq'
            (by simp [vZero])
    rw [hvec]
    exact projTorusMk_eq_iff.mpr ⟨1 / 3, funext fun j ↦ by fin_cases j <;> simp <;> norm_num⟩
  have hcenter_min : IsMinOn (tropCenterObj exampleVCols) Set.univ pCenter := by
    rw [← hvZero_proj, ← hVsup]
    exact isMinOn_tropCenterObj_projTorusMk_sup' hvZero_mem
  have hcenter_uniq : ∀ x, IsMinOn (tropCenterObj exampleVCols) Set.univ x → x = pCenter := by
    intro x hx
    rw [← hvZero_proj] at hx
    exact (eq_projTorusMk_sup'_of_isMinOn_tropCenterObj hvZero_mem hx).trans hVsup
  have hcenter_val : tropCenterObj exampleVCols pCenter = 3 := by
    obtain ⟨ha0, ha1, ha2, ha3⟩ := exampleVCols_asymDist_formulas 1 1
    rw [tropCenterObj_def]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
    · fin_cases i
      · dsimp [pCenter]; rw [ha0]; norm_num
      · dsimp [pCenter]; rw [ha1]; norm_num
      · dsimp [pCenter]; rw [ha2]; norm_num
      · dsimp [pCenter]; rw [ha3]; norm_num
    · have h0 := Finset.le_sup' (fun i ↦ asymDist (exampleVCols i) pCenter)
        (Finset.mem_univ (0 : Fin 4))
      dsimp [pCenter] at h0; rw [ha0] at h0; norm_num at h0; exact h0
  exact ⟨hcenter_min, hcenter_val, hcenter_uniq⟩

private lemma exampleV_diag_dists :
    symmDist (exampleVCols 0) (exampleVCols 2) = 4 ∧
      symmDist (exampleVCols 1) (exampleVCols 3) = 4 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h0, _, _, _⟩ := exampleVCols_symmDist_formulas 3 2
    rw [show exampleVCols 2 = projTorusMk ![3, 2, 0] from rfl, h0]
    norm_num
  · obtain ⟨_, h1, _, _⟩ := exampleVCols_symmDist_formulas 2 3
    rw [show exampleVCols 3 = projTorusMk ![2, 3, 0] from rfl, h1]
    norm_num

private lemma exampleV_fw_hex :
    tropFermatWeberObj exampleVCols (projTorusMk ![0, 0, 0]) = 8 ∧
    ∀ q ∈ ({projTorusMk ![2, 1, 0], projTorusMk ![1, 0, 0], projTorusMk ![0, 0, 0],
            projTorusMk ![0, 1, 0], projTorusMk ![1, 2, 0], projTorusMk ![2, 2, 0]} :
            Set (ProjTorus (Fin 3))),
      q ∈ maxTropHull (Set.range exampleVCols) ∧
        IsMinOn (tropFermatWeberObj exampleVCols) Set.univ q ∧
        tropFermatWeberObj exampleVCols q = 8 := by
  obtain ⟨hd02, hd13⟩ := exampleV_diag_dists
  have hfw_lb : ∀ x : ProjTorus (Fin 3), 8 ≤ tropFermatWeberObj exampleVCols x := by
    intro x
    rw [tropFermatWeberObj_def, Fin.sum_univ_four]
    have h02 : 4 ≤ symmDist (exampleVCols 0) x + symmDist (exampleVCols 2) x := by
      rw [← hd02, symmDist_comm (exampleVCols 2) x]; exact symmDist_triangle _ x _
    have h13 : 4 ≤ symmDist (exampleVCols 1) x + symmDist (exampleVCols 3) x := by
      rw [← hd13, symmDist_comm (exampleVCols 3) x]; exact symmDist_triangle _ x _
    linarith
  have hfw_vertex : ∀ a b : ℝ,
      (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 0) ∨
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 2) →
      tropFermatWeberObj exampleVCols (projTorusMk ![a, b, 0]) = 8 := by
    intro a b hcase
    obtain ⟨hs0, hs1, hs2, hs3⟩ := exampleVCols_symmDist_formulas a b
    rw [tropFermatWeberObj_def, Fin.sum_univ_four, hs0, hs1, hs2, hs3]
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  refine ⟨hfw_vertex 0 0 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
  · have hv := hfw_vertex 2 1 (Or.inl ⟨rfl, rfl⟩)
    exact ⟨mem_maxTropHull_exampleVCols_of_hex 2 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      fun z _ ↦ hv.le.trans (hfw_lb z), hv⟩
  · have hv := hfw_vertex 1 0 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    exact ⟨mem_maxTropHull_exampleVCols_of_hex 1 0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      fun z _ ↦ hv.le.trans (hfw_lb z), hv⟩
  · have hv := hfw_vertex 0 0 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    exact ⟨exampleV_hull_hex.2.1, fun z _ ↦ hv.le.trans (hfw_lb z), hv⟩
  · have hv := hfw_vertex 0 1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    exact ⟨mem_maxTropHull_exampleVCols_of_hex 0 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      fun z _ ↦ hv.le.trans (hfw_lb z), hv⟩
  · have hv := hfw_vertex 1 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    exact ⟨mem_maxTropHull_exampleVCols_of_hex 1 2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      fun z _ ↦ hv.le.trans (hfw_lb z), hv⟩
  · have hv := hfw_vertex 2 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
    exact ⟨mem_maxTropHull_exampleVCols_of_hex 2 2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      fun z _ ↦ hv.le.trans (hfw_lb z), hv⟩

private lemma exampleV_frechet :
    let pCenter : ProjTorus (Fin 3) := projTorusMk ![1, 1, 0]
    IsMinOn (tropFrechetObj exampleVCols) Set.univ pCenter ∧
      tropFrechetObj exampleVCols pCenter = 16 ∧
      ∀ x, IsMinOn (tropFrechetObj exampleVCols) Set.univ x → x = pCenter := by
  let pCenter : ProjTorus (Fin 3) := projTorusMk ![1, 1, 0]
  obtain ⟨hd02, hd13⟩ := exampleV_diag_dists
  have hfrechet_val : tropFrechetObj exampleVCols pCenter = 16 := by
    obtain ⟨hs0, hs1, hs2, hs3⟩ := exampleVCols_symmDist_formulas 1 1
    rw [tropFrechetObj_def, Fin.sum_univ_four, hs0, hs1, hs2, hs3]; norm_num
  have hfrechet_lb : ∀ x : ProjTorus (Fin 3), 16 ≤ tropFrechetObj exampleVCols x := by
    intro x
    rw [tropFrechetObj_def, Fin.sum_univ_four]
    have h02 : 4 ≤ symmDist (exampleVCols 0) x + symmDist (exampleVCols 2) x := by
      rw [← hd02, symmDist_comm (exampleVCols 2) x]; exact symmDist_triangle _ x _
    have h13 : 4 ≤ symmDist (exampleVCols 1) x + symmDist (exampleVCols 3) x := by
      rw [← hd13, symmDist_comm (exampleVCols 3) x]; exact symmDist_triangle _ x _
    nlinarith [sq_nonneg (symmDist (exampleVCols 0) x - symmDist (exampleVCols 2) x),
      sq_nonneg (symmDist (exampleVCols 1) x - symmDist (exampleVCols 3) x)]
  have hfrechet_uniq : ∀ x : ProjTorus (Fin 3),
      IsMinOn (tropFrechetObj exampleVCols) Set.univ x → x = pCenter := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := projTorusMk_fin3_eq_last_zero x
    have hle16 : tropFrechetObj exampleVCols (projTorusMk ![a, b, 0]) ≤ 16 :=
      hfrechet_val ▸ hx (Set.mem_univ pCenter)
    rw [tropFrechetObj_def, Fin.sum_univ_four] at hle16
    have h02 : 4 ≤ symmDist (exampleVCols 0) (projTorusMk ![a, b, 0]) +
        symmDist (exampleVCols 2) (projTorusMk ![a, b, 0]) := by
      rw [← hd02, symmDist_comm (exampleVCols 2) _]; exact symmDist_triangle _ _ _
    have h13 : 4 ≤ symmDist (exampleVCols 1) (projTorusMk ![a, b, 0]) +
        symmDist (exampleVCols 3) (projTorusMk ![a, b, 0]) := by
      rw [← hd13, symmDist_comm (exampleVCols 3) _]; exact symmDist_triangle _ _ _
    set d0 := symmDist (exampleVCols 0) (projTorusMk ![a, b, 0])
    set d1 := symmDist (exampleVCols 1) (projTorusMk ![a, b, 0])
    set d2 := symmDist (exampleVCols 2) (projTorusMk ![a, b, 0])
    set d3 := symmDist (exampleVCols 3) (projTorusMk ![a, b, 0])
    have h02_sq : 8 ≤ d0 ^ 2 + d2 ^ 2 := by nlinarith [h02, sq_nonneg (d0 - d2)]
    have h13_sq : 8 ≤ d1 ^ 2 + d3 ^ 2 := by nlinarith [h13, sq_nonneg (d1 - d3)]
    have h02_le : d0 ^ 2 + d2 ^ 2 ≤ 8 := by linarith
    have h13_le : d1 ^ 2 + d3 ^ 2 ≤ 8 := by linarith
    have hd02_eq : d0 = d2 := by nlinarith [sq_nonneg (d0 - d2)]
    have hd13_eq : d1 = d3 := by nlinarith [sq_nonneg (d1 - d3)]
    have hd0_ge : 2 ≤ d0 := by linarith
    have hd1_ge : 2 ≤ d1 := by linarith
    have hd0_le : d0 ≤ 2 := by nlinarith [sq_nonneg (d0 - 2)]
    have hd1_le : d1 ≤ 2 := by nlinarith [sq_nonneg (d1 - 2)]
    have hd0_eq : d0 = 2 := le_antisymm hd0_le hd0_ge
    have hd2_eq : d2 = 2 := hd02_eq.symm.trans hd0_eq
    have hd1_eq : d1 = 2 := le_antisymm hd1_le hd1_ge
    have hd3_eq : d3 = 2 := hd13_eq.symm.trans hd1_eq
    obtain ⟨hs0, hs1, hs2, hs3⟩ := exampleVCols_symmDist_formulas a b
    dsimp only [d0, d1, d2, d3] at hd0_eq hd1_eq hd2_eq hd3_eq
    rw [hs0] at hd0_eq; rw [hs1] at hd1_eq; rw [hs2] at hd2_eq; rw [hs3] at hd3_eq
    have ha1 : a = 1 := by
      have hmax0 : max a (max (b - 1) (-1)) ≤ 1 := by
        linarith [min_le_right a (min (b - 1) (-1)), min_le_right (b - 1) (-1)]
      have ha_le : a ≤ 1 := (max_le_iff.mp hmax0).1
      have hmin2 : -2 ≤ min (a - 3) (min (b - 2) 0) := by
        linarith [le_max_right (a - 3) (max (b - 2) 0), le_max_right (b - 2) 0]
      have ha_ge : 1 ≤ a := by linarith [(le_min_iff.mp hmin2).1]
      linarith
    have hb1 : b = 1 := by
      have hmax1 : max (a - 1) (max b (-1)) ≤ 1 := by
        linarith [min_le_right (a - 1) (min b (-1)), min_le_right b (-1)]
      have hb_le : b ≤ 1 := (max_le_iff.mp (max_le_iff.mp hmax1).2).1
      have hmin3 : -2 ≤ min (a - 2) (min (b - 3) 0) := by
        linarith [le_max_right (a - 2) (max (b - 3) 0), le_max_right (b - 3) 0]
      have hb_ge : 1 ≤ b := by linarith [(le_min_iff.mp (le_min_iff.mp hmin3).2).1]
      linarith
    subst ha1 hb1; rfl
  exact ⟨fun z _ ↦ hfrechet_val.le.trans (hfrechet_lb z), hfrechet_val, hfrechet_uniq⟩

private lemma exampleV_median :
    IsMinOn (weightedSimplexFWObj 1 1 exampleVCols) Set.univ (projTorusMk ![0, 0, 0]) ∧
      weightedSimplexFWObj 1 1 exampleVCols (projTorusMk ![0, 0, 0]) = 10 := by
  have hmed_val : weightedSimplexFWObj 1 1 exampleVCols (projTorusMk ![0, 0, 0]) = 10 := by
    obtain ⟨ha0, ha1, ha2, ha3⟩ := exampleVCols_asymDist_formulas 0 0
    simp only [weightedSimplexFWObj_def, Pi.one_apply, one_mul, ← asymDist_def,
      Fin.sum_univ_four, ha0, ha1, ha2, ha3]
    norm_num
  refine ⟨?_, hmed_val⟩
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left]
  intro x
  obtain ⟨a, b, rfl⟩ := projTorusMk_fin3_eq_last_zero x
  obtain ⟨ha0, ha1, ha2, ha3⟩ := exampleVCols_asymDist_formulas a b
  rw [hmed_val]
  simp only [weightedSimplexFWObj_def, Pi.one_apply, one_mul, ← asymDist_def, Fin.sum_univ_four]
  rw [ha0, ha1, ha2, ha3]
  have hm0a : min a (min (b - 1) (-1)) ≤ a := min_le_left _ _
  have hm0b : min a (min (b - 1) (-1)) ≤ b - 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hm0c : min a (min (b - 1) (-1)) ≤ -1 := (min_le_right _ _).trans (min_le_right _ _)
  have hm1a : min (a - 1) (min b (-1)) ≤ a - 1 := min_le_left _ _
  have hm1b : min (a - 1) (min b (-1)) ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hm1c : min (a - 1) (min b (-1)) ≤ -1 := (min_le_right _ _).trans (min_le_right _ _)
  have hm2a : min (a - 3) (min (b - 2) 0) ≤ a - 3 := min_le_left _ _
  have hm2b : min (a - 3) (min (b - 2) 0) ≤ b - 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm2c : min (a - 3) (min (b - 2) 0) ≤ 0 := (min_le_right _ _).trans (min_le_right _ _)
  have hm3a : min (a - 2) (min (b - 3) 0) ≤ a - 2 := min_le_left _ _
  have hm3b : min (a - 2) (min (b - 3) 0) ≤ b - 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hm3c : min (a - 2) (min (b - 3) 0) ≤ 0 := (min_le_right _ _).trans (min_le_right _ _)
  linarith

private lemma exampleV_linreg_formula (a b : ℝ) :
    maxHyperplaneDist (exampleVCols 0) (projTorusMk ![a, b, 0]) =
      max (min (b - 1) (-1)) (max (min a (-1)) (min a (b - 1))) - min a (min (b - 1) (-1)) ∧
    maxHyperplaneDist (exampleVCols 1) (projTorusMk ![a, b, 0]) =
      max (min b (-1)) (max (min (a - 1) (-1)) (min (a - 1) b)) - min (a - 1) (min b (-1)) ∧
    maxHyperplaneDist (exampleVCols 2) (projTorusMk ![a, b, 0]) =
      max (min (b - 2) 0) (max (min (a - 3) 0) (min (a - 3) (b - 2))) -
        min (a - 3) (min (b - 2) 0) ∧
    maxHyperplaneDist (exampleVCols 3) (projTorusMk ![a, b, 0]) =
      max (min (b - 3) 0) (max (min (a - 2) 0) (min (a - 2) (b - 3))) -
        min (a - 2) (min (b - 3) 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show exampleVCols 0 = projTorusMk ![0, 1, 1] from rfl, maxHyperplaneDist_def, ← map_sub]
    have hv : (![a, b, 0] : Fin 3 → ℝ) - ![0, 1, 1] = ![a, b - 1, -1] := by
      ext j; fin_cases j <;> simp
    rw [hv]
    have hcc : canonCoord (projTorusMk (![a, b - 1, -1] : Fin 3 → ℝ)) =
        ![a - min a (min (b - 1) (-1)), b - 1 - min a (min (b - 1) (-1)),
          -1 - min a (min (b - 1) (-1))] := by
      ext j; rw [canonCoord_projTorusMk, inf'_fin3_eq]; fin_cases j <;> simp
    rw [hcc, secondSmallest_fin3_eq]
    simp only [min_sub_sub_right, max_sub_sub_right]
  · rw [show exampleVCols 1 = projTorusMk ![1, 0, 1] from rfl, maxHyperplaneDist_def, ← map_sub]
    have hv : (![a, b, 0] : Fin 3 → ℝ) - ![1, 0, 1] = ![a - 1, b, -1] := by
      ext j; fin_cases j <;> simp
    rw [hv]
    have hcc : canonCoord (projTorusMk (![a - 1, b, -1] : Fin 3 → ℝ)) =
        ![a - 1 - min (a - 1) (min b (-1)), b - min (a - 1) (min b (-1)),
          -1 - min (a - 1) (min b (-1))] := by
      ext j; rw [canonCoord_projTorusMk, inf'_fin3_eq]; fin_cases j <;> simp
    rw [hcc, secondSmallest_fin3_eq]
    simp only [min_sub_sub_right, max_sub_sub_right]
  · rw [show exampleVCols 2 = projTorusMk ![3, 2, 0] from rfl, maxHyperplaneDist_def, ← map_sub]
    have hv : (![a, b, 0] : Fin 3 → ℝ) - ![3, 2, 0] = ![a - 3, b - 2, 0] := by
      ext j; fin_cases j <;> simp
    rw [hv]
    have hcc : canonCoord (projTorusMk (![a - 3, b - 2, 0] : Fin 3 → ℝ)) =
        ![a - 3 - min (a - 3) (min (b - 2) 0), b - 2 - min (a - 3) (min (b - 2) 0),
          0 - min (a - 3) (min (b - 2) 0)] := by
      ext j; rw [canonCoord_projTorusMk, inf'_fin3_eq]; fin_cases j <;> simp
    rw [hcc, secondSmallest_fin3_eq]
    simp only [min_sub_sub_right, max_sub_sub_right]
  · rw [show exampleVCols 3 = projTorusMk ![2, 3, 0] from rfl, maxHyperplaneDist_def, ← map_sub]
    have hv : (![a, b, 0] : Fin 3 → ℝ) - ![2, 3, 0] = ![a - 2, b - 3, 0] := by
      ext j; fin_cases j <;> simp
    rw [hv]
    have hcc : canonCoord (projTorusMk (![a - 2, b - 3, 0] : Fin 3 → ℝ)) =
        ![a - 2 - min (a - 2) (min (b - 3) 0), b - 3 - min (a - 2) (min (b - 3) 0),
          0 - min (a - 2) (min (b - 3) 0)] := by
      ext j; rw [canonCoord_projTorusMk, inf'_fin3_eq]; fin_cases j <;> simp
    rw [hcc, secondSmallest_fin3_eq]
    simp only [min_sub_sub_right, max_sub_sub_right]

private lemma exampleV_linreg_ray : ∀ lam : ℝ, lam ≤ 1 →
    IsMinOn (tropLinearRegObj exampleVCols) Set.univ (projTorusMk ![lam, lam, 0]) ∧
    tropLinearRegObj exampleVCols (projTorusMk ![lam, lam, 0]) = 1 := by
  have hlinreg_lb : ∀ x : ProjTorus (Fin 3), 1 ≤ tropLinearRegObj exampleVCols x := by
    intro x
    obtain ⟨a, b, rfl⟩ := projTorusMk_fin3_eq_last_zero x
    obtain ⟨h0, h1, h2, h3⟩ := exampleV_linreg_formula a b
    have hle0 : maxHyperplaneDist (exampleVCols 0) (projTorusMk ![a, b, 0]) ≤
        tropLinearRegObj exampleVCols (projTorusMk ![a, b, 0]) :=
      Finset.le_sup' (fun i ↦ maxHyperplaneDist (exampleVCols i) _) (Finset.mem_univ (0 : Fin 4))
    have hle1 : maxHyperplaneDist (exampleVCols 1) (projTorusMk ![a, b, 0]) ≤
        tropLinearRegObj exampleVCols (projTorusMk ![a, b, 0]) :=
      Finset.le_sup' (fun i ↦ maxHyperplaneDist (exampleVCols i) _) (Finset.mem_univ (1 : Fin 4))
    have hle2 : maxHyperplaneDist (exampleVCols 2) (projTorusMk ![a, b, 0]) ≤
        tropLinearRegObj exampleVCols (projTorusMk ![a, b, 0]) :=
      Finset.le_sup' (fun i ↦ maxHyperplaneDist (exampleVCols i) _) (Finset.mem_univ (2 : Fin 4))
    have hle3 : maxHyperplaneDist (exampleVCols 3) (projTorusMk ![a, b, 0]) ≤
        tropLinearRegObj exampleVCols (projTorusMk ![a, b, 0]) :=
      Finset.le_sup' (fun i ↦ maxHyperplaneDist (exampleVCols i) _) (Finset.mem_univ (3 : Fin 4))
    rw [h0] at hle0; rw [h1] at hle1; rw [h2] at hle2; rw [h3] at hle3
    rcases le_total a b with hab | hba
    · rcases le_total a 2 with ha2 | ha2
      · have hhi : a - 2 ≤ max (min (b - 2) 0) (max (min (a - 3) 0) (min (a - 3) (b - 2))) :=
          (le_min (by linarith) (by linarith)).trans (le_max_left _ _)
        have hlo : min (a - 3) (min (b - 2) 0) ≤ a - 3 := min_le_left _ _
        linarith
      · have hlo : min a (min (b - 1) (-1)) ≤ -1 := (min_le_right _ _).trans (min_le_right _ _)
        have hhi : (1 : ℝ) ≤ max (min (b - 1) (-1)) (max (min a (-1)) (min a (b - 1))) :=
          (le_min (by linarith) (by linarith)).trans ((le_max_right _ _).trans (le_max_right _ _))
        linarith
    · rcases le_total b 2 with hb2 | hb2
      · have hhi : b - 2 ≤ max (min (b - 3) 0) (max (min (a - 2) 0) (min (a - 2) (b - 3))) :=
          ((le_min (by linarith) (by linarith)).trans (le_max_left _ _)).trans (le_max_right _ _)
        have hlo : min (a - 2) (min (b - 3) 0) ≤ b - 3 :=
          (min_le_right _ _).trans (min_le_left _ _)
        linarith
      · have hlo : min (a - 1) (min b (-1)) ≤ -1 := (min_le_right _ _).trans (min_le_right _ _)
        have hhi : (1 : ℝ) ≤ max (min b (-1)) (max (min (a - 1) (-1)) (min (a - 1) b)) :=
          (le_min (by linarith) (by linarith)).trans ((le_max_right _ _).trans (le_max_right _ _))
        linarith
  intro lam hlam
  obtain ⟨h0, h1, h2, h3⟩ := exampleV_linreg_formula lam lam
  have hval2 : maxHyperplaneDist (exampleVCols 2) (projTorusMk ![lam, lam, 0]) = 1 := by
    rw [h2]
    have hmin : min (lam - 3) (min (lam - 2) 0) = lam - 3 :=
      min_eq_left (le_min (by linarith) (by linarith))
    have hmax : max (min (lam - 2) 0) (max (min (lam - 3) 0) (min (lam - 3) (lam - 2))) =
        lam - 2 := by
      rw [min_eq_left (by linarith : lam - 2 ≤ 0), min_eq_left (by linarith : lam - 3 ≤ 0),
        min_eq_left (by linarith : lam - 3 ≤ lam - 2)]
      exact max_eq_left (max_le (by linarith) (by linarith))
    rw [hmin, hmax]; ring
  have hval3 : maxHyperplaneDist (exampleVCols 3) (projTorusMk ![lam, lam, 0]) = 1 := by
    rw [h3]
    have hmin : min (lam - 2) (min (lam - 3) 0) = lam - 3 :=
      le_antisymm ((min_le_right _ _).trans (min_le_left _ _))
        (le_min (by linarith) (le_min le_rfl (by linarith)))
    have hmax : max (min (lam - 3) 0) (max (min (lam - 2) 0) (min (lam - 2) (lam - 3))) =
        lam - 2 := by
      rw [min_eq_left (by linarith : lam - 3 ≤ 0), min_eq_left (by linarith : lam - 2 ≤ 0),
        min_eq_right (by linarith : lam - 3 ≤ lam - 2)]
      rw [max_eq_left (by linarith : lam - 3 ≤ lam - 2)]
      exact max_eq_right (by linarith)
    rw [hmin, hmax]; ring
  have hval0 : maxHyperplaneDist (exampleVCols 0) (projTorusMk ![lam, lam, 0]) ≤ 1 := by
    rw [h0]
    set m := min lam (min (lam - 1) (-1))
    rcases le_total lam 0 with hle0 | hge0
    · have hm : m = lam - 1 :=
        le_antisymm ((min_le_right _ _).trans (min_le_left _ _))
          (le_min (by linarith) (le_min le_rfl (by linarith)))
      have hmax : max (min (lam - 1) (-1)) (max (min lam (-1)) (min lam (lam - 1))) =
          min lam (-1) := by
        rw [min_eq_left (by linarith : lam - 1 ≤ -1), min_eq_right (by linarith : lam - 1 ≤ lam)]
        rw [max_eq_left (le_min (by linarith) (by linarith))]
        exact max_eq_right (le_min (by linarith) (by linarith))
      rw [hm, hmax]
      linarith [min_le_left lam (-1)]
    · have hm : m = -1 :=
        le_antisymm ((min_le_right _ _).trans (min_le_right _ _))
          (le_min (by linarith) (le_min (by linarith) le_rfl))
      have hmax : max (min (lam - 1) (-1)) (max (min lam (-1)) (min lam (lam - 1))) =
          max (lam - 1) (-1) := by
        rw [min_eq_right (by linarith : -1 ≤ lam), min_eq_right (by linarith : lam - 1 ≤ lam)]
        rcases le_total (lam - 1) (-1) with h1' | h1'
        · rw [min_eq_left h1', max_eq_right h1', max_eq_left h1', max_eq_right h1']
        · rw [min_eq_right h1', max_eq_left h1', max_eq_right h1']
          exact max_eq_right h1'
      rw [hm, hmax]
      linarith [max_le (by linarith : lam - 1 ≤ 0) (by linarith : (-1 : ℝ) ≤ 0)]
  have hval1 : maxHyperplaneDist (exampleVCols 1) (projTorusMk ![lam, lam, 0]) ≤ 1 := by
    rw [h1]
    set m := min (lam - 1) (min lam (-1))
    rcases le_total lam 0 with hle0 | hge0
    · have hm : m = lam - 1 := min_eq_left (le_min (by linarith) (by linarith))
      have hmax : max (min lam (-1)) (max (min (lam - 1) (-1)) (min (lam - 1) lam)) =
          min lam (-1) := by
        rw [min_eq_left (by linarith : lam - 1 ≤ -1), min_eq_left (by linarith : lam - 1 ≤ lam)]
        rw [max_eq_left (by linarith : lam - 1 ≤ lam - 1)]
        exact max_eq_left (le_min (by linarith) (by linarith))
      rw [hm, hmax]
      linarith [min_le_left lam (-1)]
    · have hm : m = -1 :=
        le_antisymm ((min_le_right _ _).trans (min_le_right _ _))
          (le_min (by linarith) (le_min (by linarith) le_rfl))
      have hmax : max (min lam (-1)) (max (min (lam - 1) (-1)) (min (lam - 1) lam)) =
          max (lam - 1) (-1) := by
        rw [min_eq_right (by linarith : -1 ≤ lam), min_eq_left (by linarith : lam - 1 ≤ lam)]
        rcases le_total (lam - 1) (-1) with h1' | h1'
        · rw [min_eq_left h1', max_eq_right h1', max_self, max_eq_left h1']
        · rw [min_eq_right h1', max_eq_left h1', max_eq_right h1']
          exact max_eq_right h1'
      rw [hm, hmax]
      linarith [max_le (by linarith : lam - 1 ≤ 0) (by linarith : (-1 : ℝ) ≤ 0)]
  have hobj1 : tropLinearRegObj exampleVCols (projTorusMk ![lam, lam, 0]) = 1 := by
    rw [tropLinearRegObj_def]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
    · fin_cases i
      · exact hval0
      · exact hval1
      · exact hval2.le
      · exact hval3.le
    · exact hval2.symm.trans_le
        (Finset.le_sup' (fun i ↦ maxHyperplaneDist (exampleVCols i) _)
          (Finset.mem_univ (2 : Fin 4)))
  exact ⟨fun z _ ↦ hobj1.le.trans (hlinreg_lb z), hobj1⟩

/-- Verification of all optimal locations for the concrete `3 × 4` matrix `V` in
`main.tex` lines 1013–1028 and `tropical_locations.tex`. -/
theorem exampleV_locations_verified :
    let H := maxTropHull (Set.range exampleVCols)
    let pCenter : ProjTorus (Fin 3) := projTorusMk ![1, 1, 0]
    let pMedian : ProjTorus (Fin 3) := projTorusMk ![0, 0, 0]
    pCenter ∈ H ∧ pMedian ∈ H ∧
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → projTorusMk ![lam, lam, 0] ∈ H) ∧
    (IsMinOn (tropCenterObj exampleVCols) Set.univ pCenter ∧
      tropCenterObj exampleVCols pCenter = 3 ∧
      ∀ x, IsMinOn (tropCenterObj exampleVCols) Set.univ x → x = pCenter) ∧
    (IsMinOn (tropFrechetObj exampleVCols) Set.univ pCenter ∧
      tropFrechetObj exampleVCols pCenter = 16 ∧
      ∀ x, IsMinOn (tropFrechetObj exampleVCols) Set.univ x → x = pCenter) ∧
    (tropFermatWeberObj exampleVCols pMedian = 8 ∧
      ∀ q ∈ ({projTorusMk ![2, 1, 0], projTorusMk ![1, 0, 0], projTorusMk ![0, 0, 0],
              projTorusMk ![0, 1, 0], projTorusMk ![1, 2, 0], projTorusMk ![2, 2, 0]} :
              Set (ProjTorus (Fin 3))),
        q ∈ H ∧ IsMinOn (tropFermatWeberObj exampleVCols) Set.univ q ∧
          tropFermatWeberObj exampleVCols q = 8) ∧
    (IsMinOn (weightedSimplexFWObj 1 1 exampleVCols) Set.univ pMedian ∧
      weightedSimplexFWObj 1 1 exampleVCols pMedian = 10) ∧
    ((∀ lam : ℝ, lam ≤ 1 →
        IsMinOn (tropLinearRegObj exampleVCols) Set.univ (projTorusMk ![lam, lam, 0]) ∧
        tropLinearRegObj exampleVCols (projTorusMk ![lam, lam, 0]) = 1) ∧
      projTorusMk ![-1, -1, 0] ∉ H) :=
  ⟨exampleV_hull_hex.1, exampleV_hull_hex.2.1, exampleV_hull_hex.2.2,
    exampleV_center, exampleV_frechet, exampleV_fw_hex, exampleV_median,
    ⟨exampleV_linreg_ray, exampleV_outside⟩⟩

end Examples

end Papers.arxiv_2307_04465
